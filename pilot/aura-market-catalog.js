import { validSourcePin } from './market-source-pin.js';

const blockRuleFormat = 'foundra-aura/first-devnet-block/v1';

export const templates = [
  { id: 'block', category: 'On-chain', name: 'Solana activity', source: 'Finalized Solana devnet block',
    question: 'Will the first finalized Solana devnet block meet the transaction target?',
    target: 'Minimum transaction count', hint: 'For example, 25 transactions',
    rule: 'Use the first finalized block in the 64-slot window beginning at the cutoff. Count one first signature per transaction, including votes and failed transactions. Record the slot, parent slot, blockhash, and SHA-256 of the transaction signature list as a JSON array. Yes means the count meets or exceeds the minimum.' },
  { id: 'wallet', category: 'On-chain', name: 'Bitcoin wallet movement', source: 'Bitcoin blocks and the agreed address list',
    question: 'Will an address on the committed list spend Bitcoin?',
    target: 'Address-list digest, block-height interval, and minimum confirmations', hint: 'Pin the address set and inclusive start/end heights',
    rule: 'Use the exact address list committed at funding. Yes requires a transaction spending a matching previous output in the agreed block interval with the required confirmation count. Include the list bytes, transaction ID, input, previous output, and block proof. Later wallet labels do not change the list.' },
  { id: 'price', category: 'Markets', name: 'SOL price target', source: 'Pyth SOL/USD price feed',
    question: 'Will SOL meet the agreed price target?', target: 'USD threshold, UTC observation time, feed ID, and maximum staleness',
    hint: 'Pin the Pyth feed ID and exact UTC time',
    rule: 'Use the first signed price update at or after the observation time and within the maximum staleness window. Compare its price to the USD threshold using the update exponent. Include the signed update, feed ID, and publish time. Yes means at or above the threshold.' },
  { id: 'sports', category: 'Sports', name: 'Match winner', source: 'Official competition result',
    question: 'Will the selected team win the match?', target: 'Competition, fixture ID, selected team, and official result URL',
    hint: 'Name the exact fixture and whether overtime counts',
    rule: 'Use the official final result for the named fixture as published by the agreed source. Specify whether overtime or a shootout counts. Include an archived result with the fixture ID and retrieval time. A draw pays No unless the agreed terms state otherwise. A cancelled or unplayed fixture is Void.' },
  { id: 'weather', category: 'Weather', name: 'Daily high temperature', source: 'NOAA station daily summary',
    question: 'Will the station reach the agreed daily high?', target: 'Station ID, local date, temperature threshold, and unit',
    hint: 'Specify the NOAA station and local calendar day',
    rule: 'Use the first complete NOAA Daily Summaries record for the named station and local date. Compare TMAX to the threshold in the agreed unit. Include the exact source data and retrieval time. Missing or quality-flagged TMAX is Void.' },
  { id: 'cpi', category: 'Economy', name: 'Inflation release', source: 'U.S. Bureau of Labor Statistics CPI release',
    question: 'Will the announced CPI increase meet the threshold?', target: 'Release month, exact series or table, and percentage threshold',
    hint: 'For example, first published U.S. all-items CPI year-over-year figure',
    rule: 'Use the initial release for the specified month and the exact metric in the terms. Include the original source release and table entry. Compare the published figure directly with the threshold, with equality counting as Yes. Later revisions do not change the result.' },
  { id: 'custom', category: 'Custom', name: 'Custom challenge', source: 'Source you agree on',
    question: 'What will happen?', target: 'Exact evidence source, observation window, and outcome test',
    hint: 'Name the data source and explain exactly what proves Yes or No', rule: '' },
];

function transactionTarget(value) {
  const match = typeof value === 'string' && /^(0|[1-9][0-9]{0,9})(?:\s+transactions?)?$/i.exec(value);
  return match ? Number(match[1]) : null;
}

export function blockMarketQuestion(minimumTransactions) {
  return `Will the first finalized Solana devnet block in the 64-slot window starting at the cutoff include at least ${minimumTransactions} ${minimumTransactions === 1 ? 'transaction' : 'transactions'}?`;
}

export function previewBlockQuestion(target) {
  const minimum = transactionTarget(target.trim());
  return minimum === null ? templates[0].question : blockMarketQuestion(minimum);
}

export function readBlockTerms(document) {
  try {
    const terms = JSON.parse(typeof document === 'string' ? document :
      new TextDecoder('utf-8', { fatal: true }).decode(document));
    const threshold = transactionTarget(terms.target);
    return terms.version === 1 && terms.rule === templates[0].rule && terms.source === templates[0].source &&
      !terms.marketSource && terms.observation?.format === blockRuleFormat &&
      threshold !== null && terms.observation.minimumTransactions === threshold ? terms.observation : null;
  } catch { return null; }
}

export function parseXPostId(input) {
  const url = new URL(input.trim());
  if (url.protocol !== 'https:' || !['x.com', 'www.x.com', 'twitter.com', 'www.twitter.com'].includes(url.hostname) ||
      url.port || url.username || url.password) throw new Error('Use a public X post link.');
  const match = /^\/(?:[A-Za-z0-9_]{1,30}|i\/web)\/status\/(\d{5,22})(?:\/(?:photo|video)\/\d+)?\/?$/.exec(url.pathname);
  if (!match) throw new Error('Use a link to one specific X post.');
  return match[1];
}

export function draftFromPost(text) {
  const original = text.trim();
  if (!original || new TextEncoder().encode(original).length > 1500) {
    throw new Error('Paste up to 1,500 bytes of the relevant post text.');
  }
  const match = /\b(?:i[’']ll|i will|i)\s+bet\s+(?:you\b\s*)?/i.exec(original);
  const proposed = (match ? original.slice(match.index + match[0].length) : original).trim()
    .replace(/^[\s:,…–—-]+/, '').replace(/^that\s+/i, '').trim();
  if (!proposed) throw new Error('The post needs a prediction after the wager phrase.');
  const question = (proposed[0].toUpperCase() + proposed.slice(1)).replace(/[.!?]+$/, '') + '?';
  return { original, question };
}

export function marketTerms(template, question, target, xPost, marketSource, pricing) {
  const required = value => typeof value === 'string' && value.trim().length > 0;
  if (!template || !required(target)) throw new Error('Add the question and exact event or source details.');
  if (marketSource && !validSourcePin(marketSource)) throw new Error('Choose an exact supported market and rules hash.');
  const block = template.id === 'block' && !marketSource;
  const minimumTransactions = block ? transactionTarget(target.trim()) : null;
  if (block && minimumTransactions === null) throw new Error('Enter a whole transaction count, such as 25.');
  if (!block && !required(question)) throw new Error('Add the question and exact event or source details.');
  return JSON.stringify({ version: 1, question: block ? blockMarketQuestion(minimumTransactions) : question.trim(),
    source: template.source, target: target.trim(),
    rule: template.rule || target.trim(),
    unresolved: 'Refund both stakes if no two publishers agree on the same outcome and evidence before reporting closes.',
    ...(xPost ? { xPost } : {}),
    ...(block ? { observation: { format: blockRuleFormat, minimumTransactions } } : {}),
    ...(marketSource ? { marketSource: {
      version: 1, source: marketSource.source, id: marketSource.id, rulesSha256: marketSource.rulesSha256,
      ...(marketSource.schedule ? { schedule: marketSource.schedule } : {}),
    } } : {}),
    ...(pricing ? { pricing } : {}),
  });
}
