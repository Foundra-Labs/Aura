export const sourceScheduleFields = Object.freeze({
  closesAt: 'Source close (UTC)',
  expectedResolutionAt: 'Expected source resolution (UTC)',
  expiresAt: 'Latest source expiration (UTC)',
});

function isCanonicalDate(value) {
  return typeof value === 'string' && Number.isFinite(Date.parse(value)) &&
    new Date(value).toISOString() === value;
}

// Check the shape of a signed historical source reference without contacting its publisher.
export function validSourcePin(pin) {
  return pin?.version === 1 && typeof pin.source === 'string' && /^[a-z0-9][a-z0-9-]{0,63}$/u.test(pin.source) &&
    typeof pin.id === 'string' && /^[A-Za-z0-9][A-Za-z0-9_.-]{0,99}$/u.test(pin.id) &&
    typeof pin.rulesSha256 === 'string' && /^[a-f0-9]{64}$/u.test(pin.rulesSha256) &&
    (pin.schedule === undefined || (pin.schedule && typeof pin.schedule === 'object' &&
      !Array.isArray(pin.schedule) && Object.entries(pin.schedule).every(([key, value]) =>
        Object.hasOwn(sourceScheduleFields, key) && isCanonicalDate(value))));
}
