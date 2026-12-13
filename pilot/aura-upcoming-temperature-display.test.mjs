import assert from 'node:assert/strict';
import { test } from 'node:test';
import { temperatureDisplay, temperatureRuleText, temperatureSideLabels } from './aura-temperature-display.mjs';
import { findUpcomingEvent } from './aura-upcoming-events.mjs';
import { upcomingTerms, upcomingTermsSha256 } from './aura-upcoming-evidence.mjs';
import { stateWeatherCities } from './aura-state-weather-cities.mjs';

test('shows Above or Below for all 50 state temperatures with the canonical threshold and date', async () => {
  const date = '2026-12-13';
  assert.deepEqual(temperatureSideLabels, { yes: 'Above', no: 'Below' });
  for (const city of stateWeatherCities) {
    const event = findUpcomingEvent(`weather-us-${city.state.toLowerCase()}-${date}`);
    const original = JSON.stringify(upcomingTerms(event));
    const fingerprint = await upcomingTermsSha256(event);
    const threshold = (event.ruleData.thresholdTenthsF / 10).toFixed(1).replace('-', '−') + ' °F';
    const display = {
      question: `Above or below ${threshold} at the ${city.city} reporting station on ${date}?`,
      threshold,
      note: `Exactly ${threshold} counts as Above.`,
    };
    assert.deepEqual(temperatureDisplay(event), display);
    assert.deepEqual(temperatureDisplay(JSON.parse(original)), display);
    assert.ok(temperatureRuleText(event).includes(`Above includes ${threshold}; Below is any lower reading.`));
    assert.equal(JSON.stringify(upcomingTerms(event)), original);
    assert.equal(await upcomingTermsSha256(event), fingerprint);
  }
});

test('preserves the Anchorage observation time and window while displaying signed Celsius thresholds', async () => {
  const fixed = findUpcomingEvent('anchorage-panc-temperature-2026-12-14');
  const rolling = findUpcomingEvent('panc-daily-2026-12-15');
  const fixedTerms = await upcomingTermsSha256(fixed);
  const rollingTerms = await upcomingTermsSha256(rolling);
  const note = 'Exactly −5.0 °C counts as Above.';
  assert.deepEqual(temperatureDisplay(fixed), {
    question: 'Above or below −5.0 °C at Anchorage airport, 11:53 a.m. AKST on December 14?',
    threshold: '−5.0 °C',
    note,
  });
  assert.deepEqual(temperatureDisplay(rolling), {
    question: 'Above or below −5.0 °C at Anchorage airport in the 20:50–20:59 UTC window on 2026-12-15?',
    threshold: '−5.0 °C',
    note,
  });
  assert.match(fixed.question, /at least/);
  assert.match(rolling.question, /at least/);
  for (const event of [fixed, rolling]) {
    assert.match(temperatureRuleText(event), /Above includes −5\.0 °C; Below is any lower reading/);
    assert.doesNotMatch(temperatureRuleText(event), /at least/);
  }
  assert.equal(await upcomingTermsSha256(fixed), fixedTerms);
  assert.equal(await upcomingTermsSha256(rolling), rollingTerms);
});

test('keeps Yes/No presentation for other markets and fails closed on inconsistent temperature rules', () => {
  assert.equal(temperatureDisplay(null), null);
  assert.equal(temperatureDisplay(findUpcomingEvent('space-kp-2026-12-13')), null);
  assert.equal(temperatureDisplay(findUpcomingEvent('liverpool-leeds-2026-12-12')), null);
  const event = findUpcomingEvent('weather-us-ak-2026-12-13');
  assert.equal(temperatureDisplay({ ...event, ruleData: { ...event.ruleData, thresholdTenthsF: 999 } }), null);
  assert.equal(temperatureDisplay({ ...event, ruleData: { ...event.ruleData, comparison: 'strictly greater' } }), null);
  assert.equal(temperatureDisplay({ ...event, question: event.question.replace('2026-12-13', '2026-12-14') }), null);
  assert.equal(temperatureDisplay({
    ...event,
    id: 'community-weather',
  }), null);
  const altered = {
    ...event,
    question: 'Will the Anchorage reporting station reach -0.3 °F on 2026-12-13?',
    ruleData: { ...event.ruleData, thresholdTenthsF: -3 },
  };
  assert.equal(temperatureDisplay(altered).threshold, '−0.3 °F');
});
