export const temperatureSideLabels = Object.freeze({ yes: 'Above', no: 'Below' });

function display(question, threshold) {
  return { question, threshold, note: `Exactly ${threshold} counts as Above.` };
}

function numberAtTenths(value) {
  return Number.isSafeInteger(value) ? (value / 10).toFixed(1) : null;
}

// Presentation only. Event terms and the signed Yes/No outcomes stay unchanged.
export function temperatureDisplay(event) {
  if (event?.category !== 'Weather' || typeof event.id !== 'string' || typeof event.question !== 'string') return null;
  const rule = event.ruleData;
  if (rule?.parserVersion === 'awc-city-metar-v1') {
    const id = /^weather-us-([a-z]{2})-(\d{4}-\d{2}-\d{2})$/.exec(event.id);
    const question = /^Will the (.+) reporting station reach (-?\d+\.\d) °F on (\d{4}-\d{2}-\d{2})\?$/.exec(event.question);
    const amount = numberAtTenths(rule.thresholdTenthsF);
    if (!id || !question || amount !== question[2] || id[2] !== question[3] ||
        rule.state !== id[1].toUpperCase() || rule.comparison !== 'greater or equal, before rounding') return null;
    const threshold = amount.replace('-', '−') + ' °F';
    return display(`Above or below ${threshold} at the ${question[1]} reporting station on ${question[3]}?`, threshold);
  }

  if (rule?.station !== 'PANC' || rule.comparison !== 'greater or equal') return null;
  const amount = numberAtTenths(rule.thresholdTenthsCelsius);
  if (amount === null) return null;
  const threshold = amount.replace('-', '−') + ' °C';
  if (rule.parserVersion === 'nws-panc-hourly-metar-tenths-v1' &&
      event.id === 'anchorage-panc-temperature-2026-12-14') {
    const question = /^Will Anchorage airport report at least ([−-]?\d+\.\d °C) at (.+)\?$/.exec(event.question);
    if (question?.[1].replace('-', '−') !== threshold) return null;
    return display(`Above or below ${threshold} at Anchorage airport, ${question[2]}?`, threshold);
  }
  if (rule.parserVersion === 'nws-panc-window-metar-tenths-v1') {
    const id = /^panc-daily-(\d{4}-\d{2}-\d{2})$/.exec(event.id);
    const question = /^Will Anchorage airport report at least ([−-]?\d+\.\d °C) in (the .+ window on (\d{4}-\d{2}-\d{2}))\?$/.exec(event.question);
    if (!id || !question || question[1].replace('-', '−') !== threshold || question[3] !== id[1]) return null;
    return display(`Above or below ${threshold} at Anchorage airport in ${question[2]}?`, threshold);
  }
  return null;
}

export function temperatureRuleText(event) {
  const display = temperatureDisplay(event);
  if (!display) return event.rule;
  const outcome = `Above includes ${display.threshold}; Below is any lower reading.`;
  switch (event.ruleData.parserVersion) {
    case 'awc-city-metar-v1':
      return event.rule.replace(/Yes at -?\d+\.\d °F or higher\. No below\./, outcome);
    case 'nws-panc-hourly-metar-tenths-v1':
      return event.rule.replace(/Yes if the air temperature in its single signed-tenths METAR remarks group is at least [−-]?\d+\.\d °C\. A lower reading resolves No\./,
        `Read the air temperature in its single signed-tenths METAR remarks group. ${outcome}`);
    default:
      return event.rule.replace(/Yes if the single eligible PANC METAR reports air temperature at least [−-]?\d+\.\d °C in its signed-tenths remarks group\. No if it reports less\./,
        `Use the air temperature in the single eligible PANC METAR’s signed-tenths remarks group. ${outcome}`);
  }
}
