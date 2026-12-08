import { hashAuraDocument } from '../aura-proof-market-codec.mjs';
import { publishedYesBps } from './aura-moneyline.js';
import { sourceIdValid, sourceNames, validSourcePin } from './market-source-pin.js';

const GAMMA = 'https://gamma-api.polymarket.com/markets';
const CLOB = 'https://clob.polymarket.com/markets';
const KALSHI = 'https://api.elections.kalshi.com/trade-api/v2/markets';
const CUT = 8;

export const providers = {
  polymarket: { name: sourceNames.polymarket, list: GAMMA + '?closed=false&active=true&limit=30&order=volume24hr&ascending=false' },
  kalshi: { name: sourceNames.kalshi, list: KALSHI + '?status=open&limit=200&mve_filter=exclude' },
};

const hashHex = async value => Array.from(await hashAuraDocument(value), byte => byte.toString(16).padStart(2, '0')).join('');
const boundedText = (value, max) => value == null ? '' : typeof value === 'string' && value.length <= max ? value : null;
const date = value => typeof value === 'string' && Number.isFinite(Date.parse(value)) ? new Date(value).toISOString() : null;
const outcome = value => typeof value === 'string' ? value.toLowerCase() : '';
const slug = value => typeof value === 'string' && /^[a-z0-9][a-z0-9-]{0,199}$/.test(value) ? value : null;

export function sourceMarketUrl(source, id) {
  if (!sourceIdValid(source, id)) throw new TypeError('Use an exact supported market ID.');
  return (source === 'polymarket' ? GAMMA : KALSHI) + '/' + encodeURIComponent(id);
}

function array(value) {
  if (Array.isArray(value)) return value;
  try {
    const items = typeof value === 'string' && value.length < 1000 ? JSON.parse(value) : null;
    return Array.isArray(items) ? items : [];
  } catch { return []; }
}

// Current public prices are decimal strings in dollars on a one-dollar share.
// Keep basis points as integers and reject unknown encodings.
function bps(value) {
  const match = /^(0|1)(?:\.(\d{1,4}))?$/.exec(typeof value === 'string' ? value : '');
  if (!match) return null;
  const result = Number(match[1]) * 10000 + Number((match[2] ?? '').padEnd(4, '0'));
  return result <= 10000 ? result : null;
}

function binaryOutcomes(values) {
  return values.length === 2 && values.includes('yes') && values.includes('no');
}

function normalizePolymarket(raw) {
  const id = raw?.id;
  const title = boundedText(raw?.question, 600);
  const rule = boundedText(raw?.description, 15000);
  const source = boundedText(raw?.resolutionSource, 2000);
  const condition = boundedText(raw?.conditionId, 66);
  const labels = array(raw?.outcomes).map(outcome);
  if (!sourceIdValid('polymarket', id) || !title || !rule || source === null || !/^0x[0-9a-fA-F]{64}$/.test(condition) ||
      !binaryOutcomes(labels)) return null;
  const prices = array(raw.outcomePrices);
  const eventSlug = slug(raw.events?.[0]?.slug) ?? slug(raw.slug);
  return {
    id, title, closesAt: date(raw.endDate), sourceUpdatedAt: date(raw.updatedAt),
    venueUrl: eventSlug ? 'https://polymarket.com/event/' + eventSlug : null,
    status: raw.closed === true ? 'closed' : raw.active === true ? 'open' : 'pending',
    quote: { kind: 'indication', yesBps: bps(prices[labels.indexOf('yes')]), noBps: bps(prices[labels.indexOf('no')]) },
    terms: { title, rule, source, condition: condition.toLowerCase(), labels },
  };
}

function normalizeKalshi(raw) {
  const id = raw?.ticker;
  const title = boundedText(raw?.title, 600);
  const primary = boundedText(raw?.rules_primary, 15000);
  const secondary = boundedText(raw?.rules_secondary, 15000);
  const yes = boundedText(raw?.yes_sub_title, 1000);
  const no = boundedText(raw?.no_sub_title, 1000);
  if (!sourceIdValid('kalshi', id) || !title || !primary || [secondary, yes, no].includes(null) || raw.market_type !== 'binary') return null;
  return {
    id, title, closesAt: date(raw.close_time), sourceUpdatedAt: date(raw.updated_time),
    expectedResolutionAt: date(raw.expected_expiration_time), expiresAt: date(raw.latest_expiration_time),
    venueUrl: null,
    status: raw.status === 'active' ? 'open' : raw.status === 'finalized' ? 'closed' : 'pending',
    quote: { kind: 'book', yesBidBps: bps(raw.yes_bid_dollars), yesAskBps: bps(raw.yes_ask_dollars), lastBps: bps(raw.last_price_dollars) },
    terms: { title, primary, secondary, yes, no },
  };
}

const normalizers = { polymarket: normalizePolymarket, kalshi: normalizeKalshi };

async function pinned(source, market) {
  return hashHex(JSON.stringify({ version: 1, source, id: market.id, terms: market.terms }));
}

async function describeMarket(source, { terms, ...market }) {
  return {
    source, ...market, sourceUrl: sourceMarketUrl(source, market.id),
    marketPage: market.venueUrl ?? sourceMarketUrl(source, market.id),
    rulesSha256: await pinned(source, { id: market.id, terms }),
  };
}

export async function listSourceMarkets(source, raw) {
  const list = source === 'polymarket' ? raw : raw?.markets;
  if (!Array.isArray(list)) throw new Error('Unsupported market list.');
  const quoted = market => Number(publishedYesBps(source, market.quote) !== null);
  const observed = list.map(normalizers[source]).filter(market => market?.status === 'open')
    .sort((left, right) => quoted(right) - quoted(left)).slice(0, CUT);
  return Promise.all(observed.map(market => describeMarket(source, market)));
}

export class SourceEvidenceError extends Error {
  constructor(code) {
    super(code);
    this.code = code;
  }
}

export async function readOpenSourceMarket(source, id, getJson) {
  if (!sourceIdValid(source, id)) throw new SourceEvidenceError('invalid_pin');
  const detail = await getJson(sourceMarketUrl(source, id));
  const market = normalizers[source](source === 'kalshi' ? detail?.market : detail);
  if (!market || market.id !== id) throw new SourceEvidenceError('market_mismatch');
  if (market.status !== 'open') throw new SourceEvidenceError('market_closed');
  return describeMarket(source, market);
}

async function polymarketFinal(raw, market, getJson) {
  if (raw.closed !== true || raw.umaResolutionStatus !== 'resolved') throw new SourceEvidenceError('pending');
  const clobUrl = CLOB + '/' + market.terms.condition;
  const clob = await getJson(clobUrl);
  const labels = Array.isArray(clob?.tokens) ? clob.tokens.map(token => outcome(token.outcome)) : [];
  if (clob?.condition_id?.toLowerCase() !== market.terms.condition || clob.closed !== true ||
      !binaryOutcomes(labels) || clob.tokens.some(token => typeof token.winner !== 'boolean')) {
    throw new SourceEvidenceError('pending');
  }
  const winners = clob.tokens.filter(token => token.winner === true);
  if (winners.length !== 1) throw new SourceEvidenceError('pending');
  return { state: 'resolved', verdict: outcome(winners[0].outcome), resultUrl: clobUrl };
}

function kalshiFinal(raw) {
  if (raw.status !== 'finalized' || !['yes', 'no'].includes(raw.result) || !date(raw.settlement_ts)) {
    throw new SourceEvidenceError('pending');
  }
  return { state: 'finalized', verdict: raw.result, settlementTime: raw.settlement_ts };
}

export async function readSourceEvidence(pin, getJson) {
  if (!validSourcePin(pin)) throw new SourceEvidenceError('invalid_pin');
  const sourceUrl = sourceMarketUrl(pin.source, pin.id);
  const detail = await getJson(sourceUrl);
  const raw = pin.source === 'kalshi' ? detail?.market : detail;
  const market = normalizers[pin.source](raw);
  if (!market || market.id !== pin.id) throw new SourceEvidenceError('market_mismatch');
  if (await pinned(pin.source, market) !== pin.rulesSha256) throw new SourceEvidenceError('rules_changed');
  const final = pin.source === 'polymarket' ? await polymarketFinal(raw, market, getJson) : kalshiFinal(raw);
  const document = JSON.stringify({
    format: 'foundra-aura/prediction-market-result/v1', source: pin.source, id: pin.id,
    rulesSha256: pin.rulesSha256, sourceUrl, ...final,
  });
  return { verdict: final.verdict, document, evidenceSha256: await hashHex(document) };
}
