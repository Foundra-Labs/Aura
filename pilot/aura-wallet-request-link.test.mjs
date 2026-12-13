import assert from 'node:assert/strict';
import { test } from 'node:test';
import { makeWalletReplyLink, makeWalletRequestLink, readWalletRequestLink } from './aura-wallet-request-link.mjs';

const origin = 'https://markets.foundraaura.com';
const eventId = 'weather-us-ak-2026-12-16';
const requestId = '25d5575c-4cc3-4c45-b38d-355ce76e0cb4';
const address = '5YnTqV3vLh2c8tSiYS8ksZeKNRibUzCn5ybgT2ofQHQ9';
const request = `${origin}/markets/?event=${eventId}#walletRequest=${requestId}`;
const reply = `${origin}/markets/?event=${eventId}#walletReply=${requestId}&address=${address}`;

test('creates exact request and reply deep links and round-trips only their public fields', () => {
  assert.equal(makeWalletRequestLink(origin, { eventId, requestId, address, amount: '1000' }), request);
  assert.equal(makeWalletReplyLink(`${origin}/`, { eventId, requestId, address, publishers: [address] }), reply);
  assert.deepEqual(readWalletRequestLink(request, origin), { kind: 'request', eventId, requestId });
  assert.deepEqual(readWalletRequestLink(new URL(reply), origin), { kind: 'reply', eventId, requestId, address });
  const longest = 'a' + '-'.repeat(127);
  assert.equal(readWalletRequestLink(makeWalletRequestLink(origin, { eventId: longest, requestId }), origin).eventId, longest);
});

test('local HTTP is limited to canonical loopback origins', () => {
  for (const local of ['http://localhost:4175', 'http://127.0.0.1:5173', 'http://[::1]:3000']) {
    const url = makeWalletReplyLink(local, { eventId, requestId, address });
    assert.equal(new URL(url).origin, local);
    assert.deepEqual(readWalletRequestLink(url, local), { kind: 'reply', eventId, requestId, address });
  }
  for (const invalid of ['http://markets.foundraaura.com', 'http://localhost.other.example', 'http://0.0.0.0:4175',
    'https://user:pass@markets.foundraaura.com', `${origin}/markets/`, `${origin}/?token=secret`, `${origin}/#fragment`]) {
    assert.throws(() => makeWalletRequestLink(invalid, { eventId, requestId }), TypeError);
    assert.equal(readWalletRequestLink(request, invalid), null);
  }
});

test('rejects ordinary, cross-origin, credential-bearing, and noncanonical URLs', () => {
  for (const invalid of [undefined, '', '/markets/', 'not a URL', `${origin}/markets/`,
    `${origin}/markets/?event=${eventId}#create`, `${origin}/markets/?pick=${eventId}#picks`,
    request.replace(origin, 'https://market.foundraaura.com'), request.replace(origin, 'https://markets.foundraaura.com.example'),
    request.replace(origin, 'http://markets.foundraaura.com'), request.replace(origin, `${origin}:443`),
    request.replace('https://', 'https://alice@example.net@'), request.replace('https://', 'https://alice:secret@'),
    request.replace(origin, ''), request.replace('/markets/', '/markets'), request.replace('/markets/', '/markets/extra/'),
    request.replace('/markets/', '/other/../markets/'), request.replace('/markets/', '/%6darkets/'), ` ${request}`, `${reply}\n`]) {
    assert.equal(readWalletRequestLink(invalid, origin), null, String(invalid));
  }
});

test('rejects duplicated, injected, reordered, and encoded alternate parameters', () => {
  for (const invalid of [request.replace('?event=', '?x=1&event='), request.replace('#', `&event=${eventId}#`),
    `${request}&`, `${request}&walletRequest=${requestId}`, `${request}&address=${address}`,
    `${request}&walletReply=${requestId}`, `${reply}&address=${address}`, `${reply}&signature=fixture`,
    reply.replace('#', '&amount=1#'), reply.replace(`${requestId}&address=${address}`, `${requestId}%26address%3D${address}`),
    reply.replace(`#walletReply=${requestId}&address=${address}`, `#address=${address}&walletReply=${requestId}`),
    reply.replace('walletReply', 'wallet%52eply'), reply.replace('event=', 'ev%65nt='), reply.replace(eventId, `${eventId}%0A`),
    reply.replace(address, `${address}%20`), reply.replace(address, 'url%3Dhttps%3A%2F%2Fexample.org'),
    reply.replace(`&address=${address}`, ''), reply.replace(`&address=${address}`, '&address='),
    reply.replace(address, '0'.repeat(32))]) {
    assert.equal(readWalletRequestLink(invalid, origin), null, invalid);
  }
});

test('builders reject malformed identifiers and wallet address syntax', () => {
  for (const invalid of ['', '-bad', 'e A', 'CAPS', 'a?other', 'a#other', 'a'.repeat(129), `${eventId}\n`]) {
    assert.throws(() => makeWalletRequestLink(origin, { eventId: invalid, requestId }), TypeError);
  }
  for (const invalid of ['00000000-0000-0000-0000-000000000000', requestId.toUpperCase(),
    requestId.replace('-4c45-', '-5c45-'), requestId.replace('-b38d-', '-638d-'), `${requestId}\n`]) {
    assert.throws(() => makeWalletRequestLink(origin, { eventId, requestId: invalid }), TypeError);
    assert.equal(readWalletRequestLink(request.replace(requestId, invalid), origin), null);
  }
  for (const invalid of ['', '1'.repeat(31), '1'.repeat(45), `${address}\n`, '0OIl'.repeat(8), `${address}&x=1`]) {
    assert.throws(() => makeWalletReplyLink(origin, { eventId, requestId, address: invalid }), TypeError);
  }
});
