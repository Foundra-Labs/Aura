import { stateWeatherCities } from './aura-state-weather-cities.mjs';
import { readCityMetar } from './aura-state-weather-source.mjs';

const cities = new Map(stateWeatherCities.map(city => [city.state.toLowerCase(), city]));
const stationIds = stateWeatherCities.map(city => city.station).join(',');
const endpoint = 'https://aviationweather.gov/api/data/metar';
const normalDirectory = 'https://www.ncei.noaa.gov/data/normals-monthly/1991-2020/access/';
const firstDay = '2026-12-13';
const dayMs = 86_400_000;
const isoDay = timestamp => new Date(timestamp).toISOString().slice(0, 10);

function weatherWindow(date) {
  if (!/^20\d{2}-\d{2}-\d{2}$/.test(date) || date < firstDay || !Number.isFinite(Date.parse(date)) ||
      isoDay(Date.parse(date)) !== date) return null;
  const from = `${date}T18:40:00Z`;
  const to = `${date}T18:59:59Z`;
  const sourceUrl = endpoint + '?' + new URLSearchParams({
    ids: stationIds, format: 'json', hours: '1', date: date.replaceAll('-', '') + '_1900',
  });
  return {
    sourceUrl, observationStart: from, observationEnd: to,
    closesAt: `${date}T18:20:00Z`, resolvesAfter: `${date}T19:15:00Z`, captureThrough: `${date}T23:59:59Z`,
  };
}

function buildCityEvent(city, date, window) {
  const { sourceUrl, observationStart, observationEnd, closesAt, resolvesAfter, captureThrough } = window;
  const month = Number(date.slice(5, 7)) - 1;
  const thresholdTenthsF = city.meanTenthsF[month];
  const threshold = (thresholdTenthsF / 10).toFixed(1);
  const ruleData = {
    parserVersion: 'awc-city-metar-v1', state: city.state, censusPlaceGeoid: city.censusPlaceGeoid,
    geography: city.geography, populationBenchmark: '2020 Decennial Census place population',
    station: city.station, stationName: city.stationName,
    observationStart, observationEnd, reportThrough: captureThrough,
    thresholdTenthsF, comparison: 'greater or equal, before rounding',
    thresholdSource: normalDirectory + city.normalStation + '.csv', thresholdSha256: city.normalSourceSha256,
    normalVariable: 'MLY-TAVG-NORMAL', normalPeriod: '1991–2020', normalQuality: city.normalQuality[month],
    archiveSelection: 'first valid capture of the exact NOAA AWC batch during the collection window',
    unavailable: 'unresolved',
  };
  return {
    id: `weather-us-${city.state.toLowerCase()}-${date}`,
    category: 'Weather',
    question: `Will the ${city.city} reporting station reach ${threshold} °F on ${date}?`,
    sourceLabel: `NOAA Aviation Weather Center · ${city.station}`,
    sourceUrl, closesAt, resolvesAfter, captureThrough,
    rule: `Use the single eligible routine ${city.station} METAR between 18:40 and 18:59 UTC. Yes at ${threshold} °F or higher. No below. The threshold is this station’s NOAA 1991–2020 monthly mean for the selected month. Compare before rounding the display. Missing or conflicting evidence stays unresolved.`,
    ruleData,
    replay(bytes, { capturedAt } = {}) {
      const reading = readCityMetar(bytes, ruleData, capturedAt);
      if (reading === null) return null;
      // Compare exact integers in fifths of a tenth °F after converting the signed-tenths °C value.
      const numerator = reading * 9 + 1600;
      return {
        verdict: numerator >= thresholdTenthsF * 5 ? 'yes' : 'no',
        displayValue: `${(numerator / 50).toFixed(1)} °F at ${city.station} · threshold ${threshold} °F`,
      };
    },
  };
}

export function findStateWeatherEvent(id) {
  if (typeof id !== 'string') return null;
  const [, state, date] = /^weather-us-([a-z]{2})-(20\d{2}-\d{2}-\d{2})$/.exec(id) ?? [];
  const city = cities.get(state);
  const window = city ? weatherWindow(date) : null;
  return window ? buildCityEvent(city, date, window) : null;
}

function eventsForDate(date) {
  const window = weatherWindow(date);
  return window ? stateWeatherCities.map(city => buildCityEvent(city, date, window)) : [];
}

export function stateWeatherPicks(now) {
  const today = isoDay(now);
  if (today < firstDay) return eventsForDate(firstDay);
  const date = now < Date.parse(`${today}T18:20:00Z`) ? today : isoDay(now + dayMs);
  return eventsForDate(date);
}

export function stateWeatherDue(now) {
  const date = isoDay(now);
  const window = weatherWindow(date);
  return window && now >= Date.parse(window.resolvesAfter) && now <= Date.parse(window.captureThrough)
    ? eventsForDate(date) : [];
}
