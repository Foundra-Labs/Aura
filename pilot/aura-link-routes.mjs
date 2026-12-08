import { base64url, createRemoteJWKSet, customFetch, jwtVerify } from 'jose';

const hostedOrigin = 'https://markets.foundraaura.com';
const hostedIssuer = 'https://foundralink.com';
const clientId = 'foundra-aura';
const callbackPath = '/api/link/callback';
const flowCookie = '__Host-aura_link_flow';
const sessionCookie = '__Host-aura_link_session';
const lifetime = 300_000;
const tokenPattern = /^[A-Za-z0-9_-]{43}$/;
const encoder = new TextEncoder();
const decoder = new TextDecoder();
const headers = {
  'Cache-Control': 'no-store',
  'Referrer-Policy': 'no-referrer',
  'X-Content-Type-Options': 'nosniff',
};

export const auraLinkPaths = new Set(['/api/link/start', callbackPath, '/api/link/session', '/api/link/disconnect']);

function configuration(env, allowDevelopmentOrigins) {
  if (typeof env.AURA_LINK_SESSION_KEY !== 'string' || !tokenPattern.test(env.AURA_LINK_SESSION_KEY)) return;
  const bytes = base64url.decode(env.AURA_LINK_SESSION_KEY);
  if (bytes.length !== 32 || base64url.encode(bytes) !== env.AURA_LINK_SESSION_KEY) return;
  try {
    const origin = new URL(allowDevelopmentOrigins ? env.AURA_LINK_ORIGIN ?? hostedOrigin : hostedOrigin);
    const issuer = new URL(allowDevelopmentOrigins ? env.AURA_LINK_ISSUER ?? hostedIssuer : hostedIssuer);
    const isOrigin = url => url.href === url.origin + '/';
    const isLocal = url => url.protocol === 'http:' && url.port && ['localhost', '127.0.0.1'].includes(url.hostname);
    if (![origin, issuer].every(isOrigin) || origin.origin === issuer.origin) return;
    if (![origin, issuer].every(url => url.protocol === 'https:') &&
        !(allowDevelopmentOrigins && [origin, issuer].every(isLocal))) return;
    return {
      origin: origin.origin,
      issuer: issuer.origin,
      redirectUri: origin.origin + callbackPath,
      key: crypto.subtle.importKey('raw', bytes, 'AES-GCM', false, ['encrypt', 'decrypt']),
    };
  } catch {
    return undefined;
  }
}

function response(body, status = 200, extra = {}) {
  return Response.json(body, { status, headers: { ...headers, ...extra } });
}

function redirect(path, cookies) {
  const result = new Response(null, { status: 303, headers: { ...headers, Location: path } });
  for (const cookie of cookies) result.headers.append('Set-Cookie', cookie);
  return result;
}

function cookie(name, value, age) {
  return `${name}=${value}; Path=/; Max-Age=${age}; Secure; HttpOnly; SameSite=Lax`;
}

function readCookie(request, name) {
  const matches = (request.headers.get('Cookie') ?? '').split(';').map(item => item.trim())
    .filter(item => item.startsWith(name + '='));
  return matches.length === 1 ? matches[0].slice(name.length + 1) : '';
}

function randomToken() {
  return base64url.encode(crypto.getRandomValues(new Uint8Array(32)));
}

function aad(config, name) {
  return encoder.encode(JSON.stringify(['aura-link-v1', config.origin, config.issuer, name]));
}

async function seal(config, name, value) {
  const iv = crypto.getRandomValues(new Uint8Array(12));
  const encrypted = await crypto.subtle.encrypt(
    { name: 'AES-GCM', iv, additionalData: aad(config, name) },
    await config.key,
    encoder.encode(JSON.stringify(value)),
  );
  return base64url.encode(iv) + '.' + base64url.encode(new Uint8Array(encrypted));
}

async function open(config, request, name, time) {
  const sealed = readCookie(request, name);
  if (sealed.length > 2048 || !/^[A-Za-z0-9_-]{16}\.[A-Za-z0-9_-]+$/.test(sealed)) return;
  try {
    const [iv, encrypted] = sealed.split('.').map(base64url.decode);
    const data = JSON.parse(decoder.decode(await crypto.subtle.decrypt(
      { name: 'AES-GCM', iv, additionalData: aad(config, name) },
      await config.key,
      encrypted,
    )));
    if (Number.isSafeInteger(data.expiresAt) && time < data.expiresAt) return data;
  } catch {
    return undefined;
  }
}

async function start(config, time) {
  const flow = { state: randomToken(), nonce: randomToken(), verifier: randomToken(), expiresAt: time + lifetime };
  const challenge = base64url.encode(new Uint8Array(await crypto.subtle.digest('SHA-256', encoder.encode(flow.verifier))));
  const authorize = new URL('/auth', config.issuer);
  authorize.search = new URLSearchParams({
    client_id: clientId, redirect_uri: config.redirectUri, response_type: 'code', scope: 'openid',
    state: flow.state, nonce: flow.nonce, code_challenge: challenge, code_challenge_method: 'S256',
  });
  return redirect(authorize.href, [cookie(flowCookie, await seal(config, flowCookie, flow), lifetime / 1000)]);
}

async function callback(config, context, request, url) {
  const { fetcher, clock, publicKeys } = context;
  const clearFlow = cookie(flowCookie, '', 0);
  const finish = result => redirect('/markets/?link=' + result, [clearFlow]);
  const flow = await open(config, request, flowCookie, clock());
  const states = url.searchParams.getAll('state');
  if (!flow || states.length !== 1 || flow.state !== states[0]) return finish('unavailable');
  const issuers = url.searchParams.getAll('iss');
  if (issuers.length > 1 || (issuers.length && issuers[0] !== config.issuer)) return finish('unavailable');
  const codes = url.searchParams.getAll('code');
  const errors = url.searchParams.getAll('error');
  if (errors.length === 1 && errors[0] === 'access_denied' && !codes.length) return finish('declined');
  if (errors.length || codes.length !== 1 || !codes[0] || codes[0].length > 512) return finish('unavailable');
  try {
    const exchanged = await fetcher(new URL('/token', config.issuer), {
      method: 'POST',
      body: new URLSearchParams({
        grant_type: 'authorization_code', client_id: clientId, redirect_uri: config.redirectUri,
        code_verifier: flow.verifier, code: codes[0],
      }),
      redirect: 'manual',
      signal: AbortSignal.timeout(5000),
    });
    if (!exchanged.ok) return finish('unavailable');
    const { id_token: idToken } = await exchanged.json();
    if (typeof idToken !== 'string' || !idToken || idToken.length > 4096) return finish('unavailable');
    const { payload } = await jwtVerify(idToken, publicKeys, {
      issuer: config.issuer,
      audience: clientId,
      algorithms: ['RS256'],
      requiredClaims: ['iss', 'aud', 'sub', 'exp', 'iat', 'nonce'],
      currentDate: new Date(clock()),
      maxTokenAge: '5m',
    });
    if (payload.aud !== clientId || (payload.azp !== undefined && payload.azp !== clientId) || payload.nonce !== flow.nonce ||
        typeof payload.sub !== 'string' || !payload.sub || payload.sub.length > 255) return finish('unavailable');
    const now = clock();
    const expiresAt = Math.min(payload.exp * 1000, now + lifetime);
    const age = Math.floor((expiresAt - now) / 1000);
    if (age < 1) return finish('unavailable');
    const identity = await seal(config, sessionCookie, { subject: payload.sub, expiresAt });
    return redirect('/markets/', [clearFlow, cookie(sessionCookie, identity, age)]);
  } catch {
    return finish('unavailable');
  }
}

export function createAuraLinkRoute(env, { fetcher = fetch, clock = Date.now, allowDevelopmentOrigins = false } = {}) {
  const config = configuration(env, allowDevelopmentOrigins);
  const context = config && {
    fetcher, clock, publicKeys: createRemoteJWKSet(new URL('/jwks', config.issuer), { [customFetch]: fetcher }),
  };
  return async function linkRoute(request) {
    const url = new URL(request.url);
    const path = url.pathname;
    if (!auraLinkPaths.has(path)) return response({ error: 'LINK route unavailable.' }, 404);
    const method = path === '/api/link/disconnect' ? 'POST' : 'GET';
    if (request.method !== method) return response({ error: 'Method not allowed.' }, 405, { Allow: method });
    if (!config) {
      return path === '/api/link/session'
        ? response({ enabled: false, connected: false })
        : response({ error: 'LINK is unavailable.' }, 503);
    }
    if (url.origin !== config.origin) return response({ error: 'LINK origin is unavailable.' }, 403);
    if (path === '/api/link/session') {
      const identity = await open(config, request, sessionCookie, clock());
      return response(identity
        ? { enabled: true, connected: true, expiresAt: identity.expiresAt }
        : { enabled: true, connected: false });
    }
    if (path === '/api/link/disconnect') {
      if (request.headers.get('Origin') !== config.origin) return response({ error: 'LINK origin is unavailable.' }, 403);
      const result = new Response(null, { status: 204, headers });
      result.headers.append('Set-Cookie', cookie(sessionCookie, '', 0));
      result.headers.append('Set-Cookie', cookie(flowCookie, '', 0));
      return result;
    }
    return path === callbackPath ? callback(config, context, request, url) : start(config, clock());
  };
}
