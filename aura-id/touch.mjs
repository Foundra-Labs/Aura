import { KeyObject, createHash, createPublicKey, sign, verify } from 'node:crypto';

const profile = 'foundra-aura/id/devnet/v1';
const sha256 = text => createHash('sha256').update(text, 'utf8').digest('hex');

// Sort every object, including objects inside arrays. Never silently drop
// unsupported values or let a toJSON hook change what an attester signs.
export function canonical(value) {
  return encode(value, new Set());
}

function encode(value, path) {
  if (value === null || typeof value === 'boolean' || typeof value === 'string' || Number.isFinite(value)) {
    return JSON.stringify(value);
  }
  if (typeof value !== 'object' || path.has(value)) throw new Error('Expected acyclic JSON data.');
  const array = Array.isArray(value);
  const proto = Object.getPrototypeOf(value);
  if (!array && proto !== Object.prototype && proto !== null) throw new Error('Expected a plain JSON object.');
  const keys = Object.keys(value);
  if (Reflect.ownKeys(value).length !== keys.length + Number(array) ||
      (array && (keys.length !== value.length || keys.some((key, i) => key !== String(i))))) {
    throw new Error('Expected JSON fields or a dense JSON array.');
  }
  path.add(value);
  const entries = (array ? keys : keys.sort()).map(key => {
    const field = Object.getOwnPropertyDescriptor(value, key);
    if (!Object.hasOwn(field, 'value')) throw new Error('JSON fields cannot be accessors.');
    const item = encode(field.value, path);
    return array ? item : JSON.stringify(key) + ':' + item;
  });
  path.delete(value);
  return array ? '[' + entries.join(',') + ']' : '{' + entries.join(',') + '}';
}

function checkKey(key, type) {
  if (!(key instanceof KeyObject) || key.type !== type || key.asymmetricKeyType !== 'ec' ||
      key.asymmetricKeyDetails.namedCurve !== 'prime256v1') {
    throw new Error(`Expected a P-256 ${type} key.`);
  }
}

function unsignedProof(publicKey, event) {
  const eventHash = sha256(canonical(event));
  if (!event || typeof event.kind !== 'string' || !event.kind.trim() ||
      typeof event.registry !== 'string' || !event.registry.trim() ||
      !Number.isSafeInteger(event.timestamp) || event.timestamp < 0 || event.timestamp > 8640000000000 ||
      !Object.hasOwn(event, 'seq') || !Object.hasOwn(event, 'previous')) {
    throw new Error('Invalid Aura ID touch event.');
  }
  const timestamp = new Date(event.timestamp * 1000).toISOString();
  const proofId = 'proof_' + eventHash;
  const nonce = sha256(canonical([profile, event.registry, event.seq]));
  const payload = canonical({
    device_id_hash: sha256(event.registry),
    event_type: event.kind,
    metadata: { event_hash: eventHash, network: 'solana:devnet', profile },
    nonce,
    partner_id: 'foundra-aura-id',
    proof_id: proofId,
    timestamp,
  });
  return {
    algorithm: 'ECDSA_P256',
    canonical_payload: payload,
    nonce,
    payload_hash: sha256(payload),
    proof_id: proofId,
    public_key: publicKey.export({ type: 'spki', format: 'der' }).toString('base64'),
    signed_at: timestamp,
  };
}

export function issueTouch({ privateKey, event }) {
  checkKey(privateKey, 'private');
  const proof = unsignedProof(createPublicKey(privateKey), event);
  const signature = sign('sha256', Buffer.from(proof.canonical_payload), privateKey);
  return { ...proof, signature: signature.toString('base64') };
}

export function verifyTouch({ publicKey, event, envelope }) {
  checkKey(publicKey, 'public');
  const proof = unsignedProof(publicKey, event);
  const bytes = canonical(envelope);
  const signature = envelope?.signature;
  if (typeof signature !== 'string' || signature.length > 96 || bytes !== canonical({ ...proof, signature })) {
    throw new Error('Proof of Touch envelope does not match the event and trusted attester.');
  }
  const der = Buffer.from(signature, 'base64');
  if (der.toString('base64') !== signature || !verify('sha256', Buffer.from(proof.canonical_payload), publicKey, der)) {
    throw new Error('Invalid Proof of Touch signature.');
  }
  return true;
}

export function touchDigest(envelope) {
  return sha256(canonical(envelope));
}
