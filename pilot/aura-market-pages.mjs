import { readFile, writeFile } from 'node:fs/promises';
import { resolve } from 'node:path';
import { setTimeout as delay } from 'node:timers/promises';
import { fileURLToPath } from 'node:url';
import { createMarketFeedRoutes, marketFeedPaths } from './market-feed-routes.mjs';
import { retiredAuraLinkRoutes } from './aura-link-disabled.mjs';
import { upcomingEvidencePath, upcomingFeedPath } from './aura-upcoming-evidence-route.mjs';
import { offerQuotesPath } from './aura-offer-quotes.mjs';
import { devnetReporterRosterPath } from './aura-reporter-roster.mjs';
import { referencePricesPath } from './aura-coingecko.mjs';

const zone = 'foundraaura.com';
const hostname = `markets.${zone}`;
const project = 'foundra-aura-markets';
const target = `${project}.pages.dev`;

async function archiveVerifiedSettlement() {
  const route = createMarketFeedRoutes({ heliusApiKey: process.env.AURA_HELIUS_API_KEY });
  const example = JSON.parse(await readFile(new URL('./aura-market-example.json', import.meta.url), 'utf8'));
  const response = await route(new Request(`https://${target}/api/aura-feed`), async () => example);
  const feed = await response.json();
  if (!response.ok || feed.status !== 'fresh' || feed.markets?.length !== 1) {
    throw new Error('The release could not verify its archived Aura devnet settlement.');
  }
  await writeFile(new URL('../build/direct-site/markets/verified-settlement.json', import.meta.url),
    JSON.stringify({ ...feed, status: 'archived' }) + '\n');
  console.log(`Verified the archived devnet settlement at ${feed.observedAt}.`);
}

async function checkPagesSite() {
  const origin = `https://${target}`;
  const expectedOracleStyle = await readFile(new URL('./oracle/style.css', import.meta.url), 'utf8');
  const expectedRehearsal = await readFile(new URL('./oracle/rehearsal-proof.json', import.meta.url), 'utf8');
  const request = async path => {
    const response = await fetch(origin + path, { signal: AbortSignal.timeout(15_000), redirect: 'error' });
    if (!response.ok) throw new Error(`${path} returned HTTP ${response.status}.`);
    return response;
  };
  for (let attempt = 0; attempt < 6; attempt += 1) {
    try {
      const [page, aura, guide, board, oracleResponse, oracleStyle, rehearsalResponse] = await Promise.all([
        request('/markets/').then(response => response.text()),
        request('/api/aura-feed').then(response => response.json()),
        request('/methodology/agent-guide.json').then(response => response.json()),
        request('/api/aura-wagers').then(response => response.json()),
        request('/oracle/'),
        request('/oracle/style.css').then(response => response.text()),
        request('/oracle/rehearsal-proof.json'),
      ]);
      const [oracle, rehearsal] = await Promise.all([oracleResponse.text(), rehearsalResponse.text()]);
      if (!page.includes('id="wagers-title"') || !page.includes('id="picks-title"') || guide.format !== 'foundra-aura/agent-guide/v1' ||
          guide.network !== 'solana:devnet' ||
          aura.format !== 'foundra-aura/verified-market-feed/v1' || aura.network !== 'solana:devnet' ||
          !['fresh', 'archived'].includes(aura.status) || !aura.markets?.length ||
          board.format !== 'foundra-aura/wager-board/v1' || board.network !== 'solana:devnet' ||
          board.status !== 'fresh' || !Array.isArray(board.wagers) || guide.oracleExplorer !== '/oracle/' ||
          !page.includes('href="/oracle/"') || !oracle.includes('Verified historical record') ||
          !oracle.includes("id='evaluator-status'") || !oracle.includes('Finalized devnet deployment') ||
          !oracle.includes('/oracle/rehearsal-proof.json') || rehearsal !== expectedRehearsal ||
          !rehearsalResponse.headers.get('Content-Type')?.startsWith('application/json') ||
          !oracle.includes("href='/oracle/style.css'") ||
          !oracleResponse.headers.get('Content-Security-Policy')?.includes("script-src 'none'") ||
          oracleStyle !== expectedOracleStyle) {
        throw new Error('The desk or verified devnet export did not pass verification.');
      }
      console.log(`Verified the Aura terminal and feed endpoints at ${origin}/markets/.`);
      return;
    } catch (error) {
      if (attempt === 5) throw error;
      await delay(5_000);
    }
  }
}

async function configurePages(step) {
  const account = process.env.CLOUDFLARE_ACCOUNT_ID;
  const token = (process.env.CLOUDFLARE_API_TOKEN ?? '').trim().replace(/^Bearer\s+/i, '');
  if (!account || !token || /\s/.test(token)) throw new Error('Cloudflare account or Actions token is unavailable.');

  async function api(label, path, method = 'GET', body) {
    const response = await fetch('https://api.cloudflare.com/client/v4' + path, {
      method, headers: { Authorization: `Bearer ${token}`, 'Content-Type': 'application/json' },
      body: body === undefined ? undefined : JSON.stringify(body), redirect: 'error', signal: AbortSignal.timeout(20_000),
    });
    const data = await response.json().catch(() => null);
    if (!response.ok || data?.success !== true) {
      const codes = data?.errors?.map(item => Number(item.code)).filter(Number.isFinite) ?? [];
      throw new Error(`${label} returned HTTP ${response.status}, Cloudflare codes ${codes.join(', ') || 'unreported'}.`);
    }
    return data.result;
  }

  const projects = `/accounts/${account}/pages/projects`;
  const zones = await api('Aura zone lookup', `/zones?${new URLSearchParams({ name: zone, 'account.id': account })}`);
  if (zones.length !== 1 || zones[0].name !== zone || zones[0].status !== 'active' || zones[0].account.id !== account) {
    throw new Error('The active Aura zone did not match the deployment account.');
  }
  const dns = `/zones/${zones[0].id}/dns_records`;
  const readRecords = async () => {
    const records = await api('Markets DNS lookup', `${dns}?${new URLSearchParams({ 'name.exact': hostname })}`);
    if (records.some(record => record.name !== hostname || record.type !== 'CNAME' || record.content !== target)) {
      throw new Error('The markets hostname has an unexpected DNS record.');
    }
    return records;
  };

  await readRecords();
  if (step === 'prepare') {
    const list = await api('Pages project listing', projects);
    const current = list.find(item => item.name === project);
    if (!current) await api('Create Aura markets project', projects, 'POST', { name: project, production_branch: 'main' });
    else if (current.subdomain !== target || current.production_branch !== 'main') {
      throw new Error('The existing Aura project has an unexpected production target.');
    }
    console.log(`Pages project ready at ${target}.`);
    return;
  }

  const domainsPath = `${projects}/${project}/domains`;
  const domains = await api('Aura Pages domain lookup', domainsPath);
  if (!domains.some(domain => domain.name === hostname)) {
    await api('Attach markets custom domain', domainsPath, 'POST', { name: hostname });
  }
  if (!(await readRecords()).length) {
    await api('Create markets CNAME', dns, 'POST', { type: 'CNAME', name: hostname, content: target, ttl: 1, proxied: true });
  }
  if (!(await readRecords()).length) throw new Error('The markets CNAME is missing after attachment.');
  console.log(`Attached https://${hostname}/ to the Aura Pages project.`);
}

export function pagesWorkerRoutes() {
  return {
    version: 1,
    include: [upcomingEvidencePath, upcomingFeedPath, offerQuotesPath, devnetReporterRosterPath,
      referencePricesPath, ...marketFeedPaths, ...retiredAuraLinkRoutes],
    exclude: [],
  };
}

const invokedDirectly = process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url);
if (invokedDirectly) {
  const step = process.argv[2];
  if (step === 'routes') {
    await writeFile(new URL('../build/direct-site/_routes.json', import.meta.url), JSON.stringify(pagesWorkerRoutes()));
  } else if (step === 'verify') {
    await checkPagesSite();
  } else if (step === 'archive') {
    await archiveVerifiedSettlement();
  } else if (step === 'prepare' || step === 'attach') {
    await configurePages(step);
  } else {
    throw new Error('Select routes, archive, prepare, verify, or attach.');
  }
}
