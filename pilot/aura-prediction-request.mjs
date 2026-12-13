export const predictionRequestAddress = 'info@foundralabs.com';
export const predictionRequestSubject = 'Aura prediction proposal';

function requestField(value, min, max, label) {
  const text = typeof value === 'string' ? value.trim() : '';
  if (text.length < min || text.length > max || /[\u0000-\u0008\u000b\u000c\u000e-\u001f\u007f]/.test(text)) {
    throw new Error(`${label} must be between ${min} and ${max} characters.`);
  }
  return text;
}

export function predictionRequestDraft(fields) {
  const question = requestField(fields.question, 12, 160, 'The question');
  let source;
  try {
    source = new URL(requestField(fields.source, 9, 320, 'The source URL'));
    const hostname = source.hostname.replace(/\.$/, '');
    if (source.protocol !== 'https:' || source.username || source.password ||
        !hostname.includes('.') || /^\d+(?:\.\d+){3}$/.test(hostname) ||
        /\.(?:localhost|local|internal)$/.test(hostname) ||
        new URLSearchParams(source.hash.slice(1)).has('invite')) {
      throw new Error('Unusable evidence link');
    }
  } catch {
    throw new Error('Enter a public HTTPS source URL without credentials or an invite.');
  }
  const edition = requestField(fields.edition, 3, 140, 'The event or edition');
  const rule = requestField(fields.rule, 12, 320, 'The decision rule');
  const replay = requestField(fields.replay, 12, 500, 'The replay instructions');
  const body = [
    'Prediction for review',
    '',
    `Question: ${question}`,
    `Public source: ${source.href}`,
    `Event or edition: ${edition}`,
    '',
    'Decision rule',
    rule,
    '',
    'How to replay',
    replay,
  ].join('\r\n');
  return {
    body,
    mailto: `mailto:${predictionRequestAddress}?subject=${encodeURIComponent(predictionRequestSubject)}&body=${encodeURIComponent(body)}`,
  };
}
