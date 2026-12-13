import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import test from "node:test";
import { treasuryOracleExamples } from "./aura-treasury-oracles.mjs";

const [debt, publicShare] = treasuryOracleExamples;
const original = await readFile(new URL(
  "../fixtures/aura-board-replay/treasury-debt-to-the-penny-2024-12-31.json",
  import.meta.url,
));

test("the pinned Treasury capture yields exact total dollars and the strict threshold verdict", async () => {
  assert.equal(debt.capturePath, "/markets/replay/treasury-debt-to-the-penny-2024-12-31.json");
  assert.equal(new URL(debt.sourceUrl).hostname, "api.fiscaldata.treasury.gov");
  assert.notEqual(debt.id, publicShare.id);
  assert.deepEqual(await debt.replay(original), {
    sha256: "bdd7d1dc2b771b704cb26ff583b5e4564a98b763fa605edab9e94a1497f52a7c",
    displayValue: "$36,218,605,311,689.91",
    verdict: "yes",
  });
});

test("a distinct rule calculates the share held by the public without rounding its verdict", async () => {
  assert.deepEqual(await publicShare.replay(original), {
    sha256: debt.sha256,
    displayValue: "79.62%",
    verdict: "no",
  });
});

test("the replay rejects same-length edits, truncation, and nonbinary input", async () => {
  const tampered = Buffer.from(original.toString().replace("36218605311689.91", "36208605311689.91"));
  assert.equal(tampered.byteLength, original.byteLength);
  for (const example of treasuryOracleExamples) {
    await assert.rejects(example.replay(tampered), /hash does not match/);
    await assert.rejects(example.replay(original.subarray(0, -1)), /original 850-byte/);
    await assert.rejects(example.replay(original.toString()), /original 850-byte/);
  }
});

test("replay parses the same bytes it hashes even if the caller mutates its input", async () => {
  const mutable = new Uint8Array(original);
  const pending = publicShare.replay(mutable);
  mutable.fill(0);
  assert.equal((await pending).verdict, "no");
});
