import assert from 'node:assert/strict';
import { test } from 'node:test';
import { predictionRequestAddress, predictionRequestDraft, predictionRequestSubject } from './aura-prediction-request.mjs';

const example = {
  question: 'Did this station reach its reference level?',
  source: 'https://water.example/observations?edition=final#table1',
  edition: 'Published edition 2',
  rule: 'Yes at or above 4.284 m. No below. Missing measurements stay unresolved.',
  replay: 'Read the height_m field, check station 8518750, and compare in millimeters.',
};

test('the proposal generates only a draft to the fixed Foundra recipient', () => {
  const replay = `${example.replay}\n&bcc=other@example.org`;
  const { body, mailto } = predictionRequestDraft({ ...example, replay });
  const draft = new URL(mailto);
  assert.equal(draft.protocol, 'mailto:');
  assert.equal(draft.pathname, predictionRequestAddress);
  assert.equal(draft.searchParams.get('subject'), predictionRequestSubject);
  assert.equal(draft.searchParams.get('body'), body);
  assert.ok(!draft.searchParams.has('bcc'));
  for (const value of Object.values({ ...example, replay })) assert.ok(body.includes(value));
});

test('private and unsupported source links cannot generate a request draft', () => {
  for (const source of [
    'javascript:alert(1)',
    'http://water.example',
    'https://localhost/record',
    'https://127.0.0.1/record',
    'https://water.local/record',
    'https://[::1]/record',
    'https://user:pass@water.example/record',
    'https://markets.foundraaura.com/markets/#invite=private',
  ]) {
    assert.throws(() => predictionRequestDraft({ ...example, source }), /public HTTPS source/);
  }
});

test('requests need a concrete edition, decision rule and replay instructions', () => {
  for (const fields of [
    { edition: '   ' },
    { rule: '' },
    { replay: 'no link' },
    { replay: 'x'.repeat(501) },
  ]) {
    assert.throws(() => predictionRequestDraft({ ...example, ...fields }), /must be between/);
  }
});
