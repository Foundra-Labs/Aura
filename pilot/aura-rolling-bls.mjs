const calendarUrl = "https://www.bls.gov/schedule/news_release/cpi.htm";
const reuseUrl = "https://www.bls.gov/bls/linksite.htm";
const sourceUrl = "https://api.bls.gov/publicAPI/v2/timeseries/data/CUUR0000SA0";
const seriesId = "CUUR0000SA0";
const thresholdPercent = 3;
const approvedReleases = Object.freeze({
  "2027-01-13": Object.freeze({
    referencePeriod: "2026-12",
    releaseAt: "2027-01-13T13:30:00Z",
    calendarSha256: "03d8ae706002d30efe72ab92b71902a4a58d3f5b17a7fcc5b06eafc2a1ee752f",
  }),
});
const months = ["January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November", "December"];
const abbreviatedMonths = months.map((month) => month.slice(0, 3));
const calendarRow = /\s*<tr class="release-list-(?:odd|even)-row">\s*<td>([A-Za-z]+) (\d{4})<\/td>\s*<td>([A-Z][a-z]{2})\.? (\d{1,2}), (\d{4})<\/td>\s*<td>(\d{2}):(\d{2}) (AM|PM)<\/td>\s*<\/tr>\s*/y;
const eastern = new Intl.DateTimeFormat("en-US", {
  timeZone: "America/New_York",
  year: "numeric", month: "2-digit", day: "2-digit", hour: "2-digit", minute: "2-digit",
  hourCycle: "h23",
});

function boundedBytes(bytes, maxBytes) {
  if (!(bytes instanceof Uint8Array) || bytes.byteLength > maxBytes) {
    throw new Error("Expected bounded raw BLS source bytes.");
  }
  return bytes;
}

function iso(ms) {
  return new Date(ms).toISOString().replace(".000Z", "Z");
}

function scheduledUtc(year, month, day, hour, minute) {
  const wall = [year, month, day, hour, minute];
  const candidates = [4, 5].map((offset) => Date.UTC(year, month - 1, day, hour + offset, minute));
  const matches = candidates.filter((ms) => {
    const parts = Object.fromEntries(eastern.formatToParts(ms).map(({ type, value }) => [type, Number(value)]));
    return ["year", "month", "day", "hour", "minute"].every((field, index) => parts[field] === wall[index]);
  });
  if (matches.length !== 1) throw new Error("BLS Eastern release time is invalid or ambiguous.");
  return iso(matches[0]);
}

export async function blsScheduleCandidates(bytes) {
  const capture = Uint8Array.from(boundedBytes(bytes, 128 * 1024));
  const html = new TextDecoder("utf-8", { fatal: true }).decode(capture);
  const tables = [...html.matchAll(/<table class="release-list">([\s\S]*?)<\/table>/g)];
  const table = tables[0]?.[1];
  if (tables.length !== 1 ||
      !/<thead>\s*<tr>\s*<th>Reference Month<\/th>\s*<th>Release Date<\/th>\s*<th>Release Time<\/th>\s*<\/tr>\s*<\/thead>/.test(table)) {
    throw new Error("BLS CPI schedule table has changed or is ambiguous.");
  }
  const body = /<tbody>\s*([\s\S]*?)<\/tbody>/.exec(table)?.[1];
  if (!body) throw new Error("BLS CPI schedule has no release rows.");

  const calendarHash = new Uint8Array(await crypto.subtle.digest("SHA-256", capture));
  const calendarSha256 = Array.from(calendarHash, (byte) => byte.toString(16).padStart(2, "0")).join("");
  const candidates = [];
  const dates = new Set();
  const periods = new Set();
  const rows = new RegExp(calendarRow.source, "y");
  while (rows.lastIndex < body.length) {
    const row = rows.exec(body);
    if (!row) throw new Error("BLS CPI schedule row format has changed.");
    const [, referenceMonth, referenceYear, releaseMonth, day, year, hour, minute, halfDay] = row;
    const referenceMonthNumber = months.indexOf(referenceMonth) + 1;
    const releaseMonthNumber = abbreviatedMonths.indexOf(releaseMonth) + 1;
    if (!referenceMonthNumber || !releaseMonthNumber || Number(hour) < 1 || Number(hour) > 12 || Number(minute) > 59) {
      throw new Error("BLS schedule row has an invalid release or reference period.");
    }
    const referencePeriod = `${referenceYear}-${String(referenceMonthNumber).padStart(2, "0")}`;
    const releaseDate = `${year}-${String(releaseMonthNumber).padStart(2, "0")}-${day.padStart(2, "0")}`;
    const releaseAt = scheduledUtc(Number(year), releaseMonthNumber, Number(day),
      Number(hour) % 12 + (halfDay === "PM" ? 12 : 0), Number(minute));
    if (dates.has(releaseDate) || periods.has(referencePeriod) || releaseDate.slice(0, 7) <= referencePeriod) {
      throw new Error("BLS calendar has duplicate or inconsistent release dates or reference periods.");
    }
    dates.add(releaseDate);
    periods.add(referencePeriod);
    candidates.push({ releaseDate, referencePeriod, releaseAt, calendarSha256 });
  }
  return candidates;
}

function indexAt(data, year, period) {
  const matches = data.filter((row) => row?.year === year && row?.period === period);
  if (matches.length > 1) throw new Error("BLS CPI response duplicates a required month.");
  const row = matches[0];
  if (!row) return null;
  if (!Array.isArray(row.footnotes) || row.footnotes.some((note) => !note || typeof note !== "object" || Array.isArray(note))) {
    throw new Error("BLS CPI response has invalid observation footnotes.");
  }
  if (row.value === "-" || row.footnotes.some((note) => Object.keys(note).length > 0)) return null;
  if (typeof row.value !== "string" || !/^[1-9]\d{0,5}\.\d{3}$/.test(row.value)) {
    throw new Error("BLS CPI index is not a positive three-decimal value.");
  }
  return { text: row.value, milliIndex: BigInt(row.value.replace(".", "")) };
}

export function replayBlsCpiSeries(bytes, referencePeriod) {
  const scope = /^(\d{4})-(0[1-9]|1[0-2])$/.exec(referencePeriod);
  if (!scope) throw new Error("BLS CPI replay requires an exact reference month.");
  const source = boundedBytes(bytes, 16 * 1024);
  if (source.byteLength === 0) return null;

  const response = JSON.parse(new TextDecoder("utf-8", { fatal: true }).decode(source));
  if (typeof response?.status !== "string" || !Array.isArray(response.message)) {
    throw new Error("Malformed BLS API response.");
  }
  if (response.status !== "REQUEST_SUCCEEDED" || response.message.length !== 0) return null;

  const series = response.Results?.series;
  const data = series?.[0]?.data;
  if (!Array.isArray(series) || series.length !== 1 || series[0]?.seriesID !== seriesId ||
      !Array.isArray(data) || data.length > 48) {
    throw new Error("BLS response does not contain precisely the required CPI-U series.");
  }
  const [, year, month] = scope;
  const current = indexAt(data, year, `M${month}`);
  const prior = indexAt(data, String(Number(year) - 1), `M${month}`);
  if (!current || !prior) return null;

  const delta = current.milliIndex - prior.milliIndex;
  const verdict = delta * 100n >= prior.milliIndex * BigInt(thresholdPercent) ? "yes" : "no";
  const magnitude = delta < 0n ? -delta : delta;
  const hundredths = (magnitude * 10_000n + prior.milliIndex / 2n) / prior.milliIndex;
  const pct = `${delta < 0n ? "-" : ""}${hundredths / 100n}.${String(hundredths % 100n).padStart(2, "0")}`;
  return { verdict, displayValue: `≈${pct}% · CPI-U ${current.text} vs ${prior.text}` };
}

export function blsEventForDate(date) {
  if (typeof date !== "string" || !Object.hasOwn(approvedReleases, date)) return null;
  const { referencePeriod, releaseAt, calendarSha256 } = approvedReleases[date];
  const [year, month] = referencePeriod.split("-");
  const referenceMonth = months[Number(month) - 1];
  const releaseMs = Date.parse(releaseAt);
  const minute = 60_000;
  return Object.freeze({
    id: `bls-cpi-${date}`,
    category: "Economy",
    question: `Will the U.S. all-items CPI-U index for ${referenceMonth} ${year} be at least 3% higher than one year earlier?`,
    sourceLabel: "U.S. Bureau of Labor Statistics · U.S. city average, unadjusted all-items CPI-U",
    sourceUrl,
    closesAt: iso(releaseMs - 30 * minute),
    resolvesAfter: iso(releaseMs + 15 * minute),
    captureThrough: iso(releaseMs + 7 * 24 * 60 * minute),
    rule: "Compare the two exact BLS CPI-U index values before rounding. Yes if the index for the reference month is at least 103% of the index for the same month one year prior. Otherwise No. If either usable value is missing by the collection cutoff, the outcome remains unresolved.",
    ruleData: Object.freeze({
      version: "bls-cpi-u-exact-index-comparison/v1",
      seriesId,
      referencePeriod,
      previousYearPeriod: `${Number(year) - 1}-${month}`,
      thresholdPercent,
      calculation: "100 × (current index − year-prior index) ≥ 3 × year-prior index",
      sourceUrl,
      calendarUrl,
      calendarSha256,
      releaseAt,
      reuseUrl,
    }),
    replay: (bytes) => replayBlsCpiSeries(bytes, referencePeriod),
  });
}
