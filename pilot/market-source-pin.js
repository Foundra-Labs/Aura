export const sourceNames = Object.freeze({ polymarket: 'Polymarket', kalshi: 'Kalshi' });

export const venueScheduleFields = Object.freeze({
  closesAt: 'Venue close (UTC)',
  expectedResolutionAt: 'Expected venue resolution (UTC)',
  expiresAt: 'Latest venue expiration (UTC)',
});

function isCanonicalDate(value) {
  return typeof value === 'string' && Number.isFinite(Date.parse(value)) &&
    new Date(value).toISOString() === value;
}

export function venueSchedule(market) {
  return Object.fromEntries(Object.keys(venueScheduleFields)
    .filter(key => isCanonicalDate(market[key])).map(key => [key, market[key]]));
}

export function sourceIdValid(source, id) {
  return typeof id === 'string' && (
    (source === 'polymarket' && /^[0-9]{1,15}$/.test(id)) ||
    (source === 'kalshi' && /^[A-Z0-9][A-Z0-9_.-]{0,99}$/.test(id))
  );
}

export function validSourcePin(pin) {
  return pin?.version === 1 && sourceIdValid(pin.source, pin.id) &&
    typeof pin.rulesSha256 === 'string' && /^[a-f0-9]{64}$/.test(pin.rulesSha256) &&
    (pin.schedule === undefined || (pin.schedule && typeof pin.schedule === 'object' &&
      !Array.isArray(pin.schedule) && Object.entries(pin.schedule).every(([key, value]) =>
        Object.hasOwn(venueScheduleFields, key) && isCanonicalDate(value))));
}

export function sameVenueTerms(pin, market) {
  if (market.source !== pin.source || market.id !== pin.id || market.rulesSha256 !== pin.rulesSha256) return false;
  if (pin.schedule === undefined) return true;
  const schedule = venueSchedule(market);
  return Object.keys(venueScheduleFields).every(key => pin.schedule[key] === schedule[key]);
}
