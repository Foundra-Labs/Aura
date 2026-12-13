import assert from "node:assert/strict";
import test from "node:test";
import { civicsEvent } from "./aura-upcoming-civics.mjs";

const { replay } = civicsEvent;
const encode = (source) => new TextEncoder().encode(source);
const matter = "<issue>S.Res. 100</issue><question>Motion &amp; resolution</question><result>Agreed to</result>";
const vote = (number, date, details = matter) => `<vote>
  <vote_number>${String(number).padStart(5, "0")}</vote_number>
  <vote_date>${date}</vote_date>
  ${details}
  <vote_tally><yeas>52</yeas><nays>48</nays></vote_tally>
  <title>Senate roll call</title>
</vote>`;
const index = (...votes) => `<?xml version="1.0" encoding="UTF-8"?>
<vote_summary>
  <congress>119</congress>
  <session>2</session>
  <congress_year>2026</congress_year>
  <votes>${votes.join("\n")}</votes>
</vote_summary>`;

test("the rule counts both inclusive boundary dates, excludes the later witness, and counts en bloc once", () => {
  const enBloc = `<en_bloc><matter>${matter}</matter><matter>${matter}</matter></en_bloc>`;
  const amendment = matter.replace("</question>", "<measure>S.Amdt. 42</measure></question>");
  const source = index(vote(4, "17-Dec"), vote(3, "16-Dec", enBloc), vote(2, "14-Dec", amendment), vote(1, "13-Dec"));
  assert.deepEqual(replay(encode(source)), { verdict: "yes", displayValue: "2 recorded roll-call votes" });
});

test("a full, later edition gives one or zero votes without a false positive", () => {
  const later = vote(2, "17-Dec");
  assert.deepEqual(replay(encode(index(later, vote(1, "15-Dec")))), {
    verdict: "no",
    displayValue: "1 recorded roll-call vote",
  });
  assert.deepEqual(replay(encode(index(later, vote(1, "13-Dec")))), {
    verdict: "no",
    displayValue: "0 recorded roll-call votes",
  });
});

test("an empty response or a complete but pre-window-cutoff edition cannot settle", () => {
  assert.equal(replay(new Uint8Array()), null);
  assert.equal(replay(encode(index(vote(2, "16-Dec"), vote(1, "14-Dec")))), null);
  assert.equal(replay(encode(index(vote(1, "10-Dec")))), null);
});

test("a wrong edition, malformed row, invalid day, duplicate, omission, or out-of-order date fails closed", () => {
  const source = index(vote(2, "17-Dec"), vote(1, "15-Dec"));
  const invalid = [
    source.replace("<session>2</session>", "<session>1</session>"),
    source.replace("</vote_date>", "</other_field>"),
    index(vote(2, "32-Dec"), vote(1, "15-Dec")),
    index(vote(2, "18-Dec"), vote(2, "17-Dec"), vote(1, "15-Dec")),
    index(vote(3, "17-Dec"), vote(1, "15-Dec")),
    index(vote(3, "17-Dec"), vote(2, "16-Dec")),
    index(vote(2, "17-Dec"), vote(1, "18-Dec")),
    `<!DOCTYPE vote_summary>${source}`,
  ];
  for (const bytes of invalid.map(encode)) assert.throws(() => replay(bytes), /Senate/);
  assert.throws(() => replay(new Uint8Array(2 * 1024 * 1024 + 1)), /bounded/);
});
