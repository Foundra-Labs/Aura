import assert from "node:assert/strict";
import test from "node:test";
import { blsEventForDate, blsScheduleCandidates, replayBlsCpiSeries } from "./aura-rolling-bls.mjs";

const encode = (value) => new TextEncoder().encode(value);
const event = blsEventForDate("2027-01-13");
const observation = (year, value, footnotes = [{}], period = "M12") => ({ year, value, footnotes, period });
const source = (data, seriesID = "CUUR0000SA0", status = "REQUEST_SUCCEEDED") =>
  encode(JSON.stringify({ status, message: [], Results: { series: [{ seriesID, data }] } }));
const baseline = observation("2025", "300.000");
const proposed = `<table class="release-list">
  <thead><tr><th>Reference Month</th><th>Release Date</th><th>Release Time</th></tr></thead>
  <tbody>
  <tr class="release-list-even-row"><td>December 2026</td><td>Jan. 13, 2027</td><td>08:30 AM</td></tr>
  <tr class="release-list-odd-row"><td>March 2027</td><td>Apr. 13, 2027</td><td>08:30 AM</td></tr>
  </tbody>
  </table>`;

test("the approved date locks reference period, source and collection window", () => {
  assert.equal(event.id, "bls-cpi-2027-01-13");
  assert.equal(event.ruleData.referencePeriod, "2026-12");
  assert.equal(event.ruleData.previousYearPeriod, "2025-12");
  assert.equal(event.closesAt, "2027-01-13T13:00:00Z");
  assert.equal(event.resolvesAfter, "2027-01-13T13:45:00Z");
  assert.equal(event.captureThrough, "2027-01-20T13:30:00Z");
  assert.equal(blsEventForDate("2027-04-13"), null);
  assert.equal(blsEventForDate("__proto__"), null);
});

test("the calendar converts Eastern offsets and only yields candidates", async () => {
  const candidates = await blsScheduleCandidates(encode(proposed));
  assert.deepEqual(candidates.map(({ releaseDate, referencePeriod, releaseAt }) => [releaseDate, referencePeriod, releaseAt]), [
    ["2027-01-13", "2026-12", "2027-01-13T13:30:00Z"],
    ["2027-04-13", "2027-03", "2027-04-13T12:30:00Z"],
  ]);
  assert.match(candidates[0].calendarSha256, /^[0-9a-f]{64}$/);
  assert.equal(candidates[0].calendarSha256, candidates[1].calendarSha256);
  assert.equal(blsEventForDate(candidates[1].releaseDate), null);
  await assert.rejects(blsScheduleCandidates(encode(proposed.replace("March 2027", "December 2026"))), /duplicate/);
  await assert.rejects(blsScheduleCandidates(encode(proposed.replace("Apr. 13", "Apr. 31"))), /invalid/);
});

test("the exact threshold is inclusive even when a smaller increase rounds to the same display", () => {
  assert.deepEqual(event.replay(source([observation("2026", "309.000"), baseline])), {
    verdict: "yes", displayValue: "≈3.00% · CPI-U 309.000 vs 300.000",
  });
  assert.deepEqual(event.replay(source([observation("2026", "308.999"), baseline])), {
    verdict: "no", displayValue: "≈3.00% · CPI-U 308.999 vs 300.000",
  });
  assert.deepEqual(event.replay(source([observation("2026", "299.000"), baseline])), {
    verdict: "no", displayValue: "≈-0.33% · CPI-U 299.000 vs 300.000",
  });
});

test("missing, unavailable, or qualified observations cannot settle", () => {
  assert.equal(event.replay(new Uint8Array()), null);
  assert.equal(event.replay(source([baseline])), null);
  assert.equal(event.replay(source([observation("2026", "-"), baseline])), null);
  assert.equal(event.replay(source([observation("2026", "320.000", [{ code: "P", text: "Preliminary" }]), baseline])), null);
  assert.equal(event.replay(source([], undefined, "REQUEST_NOT_PROCESSED")), null);
});

test("not even the same month twice, wrong series, wrong precision, or oversized data can settle", () => {
  assert.throws(() => event.replay(source([baseline, baseline])), /duplicates/);
  assert.throws(() => event.replay(source([baseline], "CUSR0000SA0")), /required CPI-U series/);
  assert.throws(() => event.replay(source([observation("2026", "309.00"), baseline])), /three-decimal/);
  assert.throws(() => event.replay(new Uint8Array(16 * 1024 + 1)), /bounded/);
  assert.throws(() => replayBlsCpiSeries(source([baseline]), "2026-13"), /exact reference month/);
});
