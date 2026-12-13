import assert from 'node:assert/strict';
import { createHash, randomBytes } from 'node:crypto';
import { readFile } from 'node:fs/promises';
import { test } from 'node:test';
import { exportJWK, generateKeyPair, SignJWT } from 'jose';
import { createAuraLinkRoute } from './aura-link-routes.mjs';
import worker from './aura-market-worker.mjs';
import { directAssets } from './direct-assets.mjs';

const marketOrigin = 'https://markets.foundraaura.com';
const linkOrigin = 'https://foundralink.com';
const clientId = 'foundra-aura';
const callbackPath = '/api/link/callback';
const accessToken = 'test-private-access-token';
const now = Math.floor(Date.now() / 1000) * 1000;
const [{ publicKey, privateKey }, untrusted] = await Promise.all([generateKeyPair('RS256'), generateKeyPair('RS256')]);
const jwk = { ...await exportJWK(publicKey), kid: 'link-test', alg: 'RS256', use: 'sig' };

function activeCookie(response) {
  const cookies = response.headers.getSetCookie().filter(cookie => !/;\s*Max-Age=0(?:;|$)/i.test(cookie));
  assert.equal(cookies.length, 1);
  const [value, ...attributes] = cookies[0].split(';').map(part => part.trim().toLowerCase());
  assert.ok(attributes.includes('httponly'));
  assert.ok(attributes.includes('secure'));
  assert.ok(attributes.includes('samesite=lax'));
  assert.ok(!attributes.some(attribute => attribute.startsWith('domain=')));
  assert.ok(value.includes('='));
  return cookies[0].split(';')[0];
}

function privateResponse(response) {
  assert.equal(response.headers.get('cache-control'), 'no-store');
  assert.equal(response.headers.get('referrer-policy'), 'no-referrer');
}

function fixture(env = {}, { allowDevelopmentOrigins = false, tokenRedirect = false } = {}) {
  let clockTime = now;
  let token;
  const origin = env.AURA_LINK_ORIGIN ?? marketOrigin;
  const issuer = env.AURA_LINK_ISSUER ?? linkOrigin;
  const calls = [];
  const route = createAuraLinkRoute({
    AURA_LINK_SESSION_KEY: randomBytes(32).toString('base64url'), ...env,
  }, {
    clock: () => clockTime, allowDevelopmentOrigins,
    async fetcher(input, options) {
      const request = new Request(input, options);
      const address = new URL(request.url);
      assert.equal(address.origin, issuer);
      calls.push(address.pathname);
      if (address.pathname === '/jwks') {
        assert.equal(request.method, 'GET');
        return Response.json({ keys: [jwk] });
      }
      assert.equal(address.pathname, '/token');
      assert.equal(request.method, 'POST');
      assert.equal(request.redirect, 'manual');
      assert.match(request.headers.get('content-type'), /^application\/x-www-form-urlencoded\b/);
      const form = new URLSearchParams(await request.text());
      assert.equal(form.get('grant_type'), 'authorization_code');
      assert.equal(form.get('client_id'), clientId);
      assert.equal(form.get('redirect_uri'), origin + callbackPath);
      assert.equal(form.get('code'), 'fixture-code');
      assert.equal(createHash('sha256').update(form.get('code_verifier')).digest('base64url'), token.challenge);
      if (tokenRedirect) return Response.redirect('https://foreign.example/token', 307);
      return Response.json({ id_token: token.idToken, token_type: 'Bearer', access_token: accessToken, expires_in: 300 });
    },
  });

  async function request(path, { cookie, method = 'GET', requestOrigin } = {}) {
    const headers = new Headers();
    if (cookie) headers.set('cookie', cookie);
    if (requestOrigin) headers.set('origin', requestOrigin);
    const response = await route(new Request(origin + path, { method, headers }));
    privateResponse(response);
    return response;
  }

  async function start() {
    const response = await request('/api/link/start');
    assert.equal(response.status, 303);
    const target = new URL(response.headers.get('location'));
    assert.equal(target.origin, issuer);
    assert.equal(target.pathname, '/auth');
    const query = target.searchParams;
    assert.equal(query.get('client_id'), clientId);
    assert.equal(query.get('redirect_uri'), origin + callbackPath);
    assert.equal(query.get('response_type'), 'code');
    assert.equal(query.get('scope'), 'openid');
    assert.equal(query.get('code_challenge_method'), 'S256');
    for (const key of ['state', 'nonce']) {
      assert.match(query.get(key), /^[A-Za-z0-9_-]{22,128}$/);
    }
    assert.match(query.get('code_challenge'), /^[A-Za-z0-9_-]{43}$/);
    return {
      cookie: activeCookie(response),
      state: query.get('state'),
      nonce: query.get('nonce'),
      challenge: query.get('code_challenge'),
    };
  }

  async function callback(flow, { claims = {}, signingKey = privateKey, idToken, withIssuer = false } = {}) {
    const signed = idToken ?? await new SignJWT({
      iss: issuer, aud: clientId, sub: 'pairwise-fixture-subject',
      nonce: flow.nonce, iat: now / 1000, exp: now / 1000 + 45, ...claims,
    }).setProtectedHeader({ alg: 'RS256', kid: jwk.kid }).sign(signingKey);
    token = { idToken: signed, challenge: flow.challenge };
    const query = new URLSearchParams({ state: flow.state, code: 'fixture-code' });
    if (withIssuer) query.set('iss', issuer);
    return request(callbackPath + '?' + query, { cookie: flow.cookie });
  }

  return { calls, request, start, callback, advance: elapsed => { clockTime += elapsed; } };
}

test('LINK remains unavailable without a valid key', async () => {
  const configurations = [{ AURA_LINK_SESSION_KEY: undefined }, { AURA_LINK_SESSION_KEY: 'invalid' }];
  for (const config of configurations) {
    const target = fixture(config);
    const status = await target.request('/api/link/session');
    assert.equal(status.status, 200);
    assert.deepEqual(await status.json(), { enabled: false, connected: false });
    const start = await target.request('/api/link/start');
    const destination = start.headers.get('location');
    if (destination) assert.equal(new URL(destination, marketOrigin).origin, marketOrigin);
    assert.equal(start.headers.getSetCookie().length, 0);
    assert.deepEqual(target.calls, []);
  }
});

test('hosted LINK accepts only the canonical markets origin and uses the pinned issuer', async () => {
  const route = createAuraLinkRoute({
    AURA_LINK_SESSION_KEY: randomBytes(32).toString('base64url'),
    AURA_LINK_ORIGIN: 'https://markets.foundraaura.com.example.com',
    AURA_LINK_ISSUER: 'https://foundralink.com.example.com',
  });
  const start = await route(new Request(marketOrigin + '/api/link/start'));
  privateResponse(start);
  assert.equal(start.status, 303);
  const destination = new URL(start.headers.get('location'));
  assert.equal(destination.origin, linkOrigin);
  assert.equal(destination.searchParams.get('redirect_uri'), marketOrigin + callbackPath);
  const foreign = await route(new Request('https://foundraaura.com/api/link/start'));
  assert.equal(foreign.status, 403);
  assert.equal(foreign.headers.getSetCookie().length, 0);
});

test('the public Aura release omits LINK even when an old session key is bound', async () => {
  const page = await readFile(new URL('./aura-markets.html', import.meta.url), 'utf8');
  assert.doesNotMatch(page, /aura-link|Connect LINK|\/api\/link/i);
  assert.ok(directAssets.every(([route]) => !route.includes('aura-link')));

  const bindings = {
    AURA_LINK_SESSION_KEY: randomBytes(32).toString('base64url'),
    ASSETS: { fetch: () => assert.fail('Retired routes must not fall through to static assets.') },
  };
  for (const origin of [marketOrigin, 'https://foundra-aura-markets.pages.dev']) {
    for (const [path, method] of [
      ['/api/link', 'GET'], ['/api/link/session', 'GET'], ['/api/link/start', 'GET'],
      [callbackPath + '?code=fixture&state=fixture', 'GET'], ['/api/link/disconnect', 'POST'],
      ['/api/link/start/', 'GET'], ['/markets/aura-link-ui.js', 'GET'],
    ]) {
      const result = await worker.fetch(new Request(origin + path, { method }), bindings);
      assert.equal(result.status, 404);
      assert.equal(result.headers.get('cache-control'), 'no-store');
      assert.equal(result.headers.get('location'), null);
      assert.deepEqual(result.headers.getSetCookie(), []);
    }
  }
});

test('LINK validates state and discloses only a generic callback result', async () => {
  const target = fixture();
  const flow = await target.start();
  const second = await target.start();
  assert.notEqual(second.state, flow.state);
  assert.notEqual(second.nonce, flow.nonce);
  assert.notEqual(second.challenge, flow.challenge);
  assert.notEqual(second.cookie, flow.cookie);

  const wrongState = new URLSearchParams({ state: second.state, code: 'fixture-code' });
  const invalid = await target.request(callbackPath + '?' + wrongState, { cookie: flow.cookie });
  assert.equal(invalid.status, 303);
  assert.equal(invalid.headers.get('location'), '/markets/?link=unavailable');
  const missingCookie = await target.request(callbackPath + '?' + wrongState);
  assert.equal(missingCookie.headers.get('location'), '/markets/?link=unavailable');

  const query = new URLSearchParams({
    state: second.state, error: 'access_denied', error_description: 'private provider context',
  });
  const declined = await target.request(callbackPath + '?' + query, { cookie: second.cookie });
  assert.equal(declined.status, 303);
  assert.equal(declined.headers.get('location'), '/markets/?link=declined');
  assert.doesNotMatch(await declined.text(), /private provider context/);
  assert.deepEqual(target.calls, []);
});

test('LINK rejects a foreign or duplicate callback issuer before exchanging the code', async () => {
  const target = fixture();
  const flow = await target.start();
  for (const issuers of [['https://foreign.example'], [linkOrigin, linkOrigin]]) {
    const query = new URLSearchParams({ state: flow.state, code: 'fixture-code' });
    for (const issuer of issuers) query.append('iss', issuer);
    const result = await target.request(callbackPath + '?' + query, { cookie: flow.cookie });
    assert.equal(result.status, 303);
    assert.equal(result.headers.get('location'), '/markets/?link=unavailable');
  }
  assert.deepEqual(target.calls, []);
});

test('LINK rejects unverified or mismatched ID tokens', async t => {
  const failures = [
    ['signature', { signingKey: untrusted.privateKey }],
    ['issuer', { claims: { iss: 'https://foreign.example' } }],
    ['audience', { claims: { aud: 'foundra-control' } }],
    ['authorized party', { claims: { azp: 'foundra-control' } }],
    ['nonce', { claims: { nonce: 'different' } }],
    ['expiry', { claims: { exp: now / 1000 - 120 } }],
    ['subject', { claims: { sub: '' } }],
  ];
  for (const [name, token] of failures) {
    await t.test(name, async () => {
      const target = fixture();
      const result = await target.callback(await target.start(), token);
      assert.equal(result.status, 303);
      assert.equal(result.headers.get('location'), '/markets/?link=unavailable');
      assert.ok(result.headers.getSetCookie().every(cookie => /;\s*Max-Age=0(?:;|$)/i.test(cookie)));
      assert.ok(target.calls.includes('/token'));
      assert.ok(target.calls.includes('/jwks'));
    });
  }
});

test('LINK rejects an invalid token response without requesting a public key', async () => {
  for (const idToken of [{ invalid: true }, 'x'.repeat(100_000)]) {
    const target = fixture();
    const result = await target.callback(await target.start(), { idToken });
    assert.equal(result.status, 303);
    assert.equal(result.headers.get('location'), '/markets/?link=unavailable');
    assert.deepEqual(target.calls, ['/token']);
  }
});

test('LINK rejects a token endpoint redirect', async () => {
  const target = fixture({}, { tokenRedirect: true });
  const result = await target.callback(await target.start());
  assert.equal(result.headers.get('location'), '/markets/?link=unavailable');
  assert.deepEqual(target.calls, ['/token']);
});

test('LINK grants an expiring identity-only session and requires the Aura origin to disconnect', async () => {
  const target = fixture();
  const flow = await target.start();
  const response = await target.callback(flow, { withIssuer: true });
  assert.equal(response.status, 303);
  assert.equal(response.headers.get('location'), '/markets/');
  const session = activeCookie(response);
  assert.ok(!session.includes(accessToken));
  assert.ok(!session.includes('pairwise-fixture-subject'));

  const originalCalls = [...target.calls];
  const status = await target.request('/api/link/session', { cookie: session });
  assert.deepEqual(await status.json(), { enabled: true, connected: true, expiresAt: now + 45_000 });
  assert.deepEqual(target.calls, originalCalls);

  const cookieValue = session.indexOf('=') + 1;
  const replaceAt = cookieValue + 7;
  const tampered = session.slice(0, replaceAt) + (session[replaceAt] === 'A' ? 'B' : 'A') + session.slice(replaceAt + 1);
  const malformed = session.slice(0, session.indexOf('.') + 1) + 'A';
  const wrongPurpose = session.slice(0, cookieValue) + flow.cookie.slice(flow.cookie.indexOf('=') + 1);
  for (const cookie of [tampered, malformed, wrongPurpose]) {
    const status = await target.request('/api/link/session', { cookie });
    assert.equal(status.status, 200);
    assert.deepEqual(await status.json(), { enabled: true, connected: false });
  }

  const foreign = await target.request('/api/link/disconnect', {
    method: 'POST', cookie: session, requestOrigin: 'https://foreign.example',
  });
  assert.equal(foreign.status, 403);
  assert.equal(foreign.headers.getSetCookie().length, 0);
  assert.equal((await target.request('/api/link/disconnect', { method: 'POST', cookie: session })).status, 403);
  assert.equal((await target.request('/api/link/disconnect', { cookie: session })).status, 405);
  const disconnect = await target.request('/api/link/disconnect', {
    method: 'POST', cookie: session, requestOrigin: marketOrigin,
  });
  assert.equal(disconnect.status, 204);
  const cookieName = session.slice(0, cookieValue);
  assert.ok(disconnect.headers.getSetCookie().some(cookie => cookie.startsWith(cookieName + ';') && /Max-Age=0/i.test(cookie)));

  target.advance(46_000);
  const expired = await target.request('/api/link/session', { cookie: session });
  assert.deepEqual(await expired.json(), { enabled: true, connected: false });
});

test('LINK caps the app session at five minutes', async () => {
  const target = fixture();
  const response = await target.callback(await target.start(), { claims: { exp: now / 1000 + 600 } });
  assert.equal(response.status, 303);
  if (response.headers.get('location') === '/markets/') {
    const session = activeCookie(response);
    target.advance(300_001);
    const status = await target.request('/api/link/session', { cookie: session });
    assert.deepEqual(await status.json(), { enabled: true, connected: false });
  } else {
    assert.equal(response.headers.get('location'), '/markets/?link=unavailable');
    assert.ok(response.headers.getSetCookie().every(cookie => /;\s*Max-Age=0(?:;|$)/i.test(cookie)));
  }
});

test('LINK pairs explicitly configured loopback origins in development', async () => {
  const target = fixture({
    AURA_LINK_ORIGIN: 'http://localhost:3000',
    AURA_LINK_ISSUER: 'http://localhost:4173',
  }, { allowDevelopmentOrigins: true });
  const response = await target.request('/api/link/start');
  const login = new URL(response.headers.get('location'));
  assert.equal(login.origin, 'http://localhost:4173');
  assert.equal(login.searchParams.get('redirect_uri'), 'http://localhost:3000/api/link/callback');
});
