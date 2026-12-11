const recordDate = "2024-12-31";
const sourceUrl = "https://api.fiscaldata.treasury.gov/services/api/fiscal_service/v2/accounting/od/debt_to_penny?filter=record_date:eq:2024-12-31&fields=record_date,tot_pub_debt_out_amt,debt_held_public_amt,intragov_hold_amt&page%5Bsize%5D=1";
const capturePath = "/markets/replay/treasury-debt-to-the-penny-2024-12-31.json";
const sha256 = "bdd7d1dc2b771b704cb26ff583b5e4564a98b763fa605edab9e94a1497f52a7c";

function cents(value) {
  if (typeof value !== "string" || !/^(0|[1-9][0-9]{0,15})\.[0-9]{2}$/.test(value)) {
    throw new Error("Treasury amount must be a nonnegative dollar amount with exactly two decimals.");
  }
  return BigInt(value.replace(".", ""));
}

async function verifiedDebtRecord(bytes) {
  if (!(bytes instanceof Uint8Array) || bytes.byteLength !== 850) {
    throw new Error("Treasury capture must be the original 850-byte API response.");
  }
  const capture = Uint8Array.from(bytes);
  const digest = new Uint8Array(await crypto.subtle.digest("SHA-256", capture));
  const actualHash = Array.from(digest, (byte) => byte.toString(16).padStart(2, "0")).join("");
  if (actualHash !== sha256) throw new Error("Treasury capture hash does not match the published replay pin.");

  const json = JSON.parse(new TextDecoder("utf-8", { fatal: true }).decode(capture));
  const row = json.data?.[0];
  if (
    !Array.isArray(json.data) || json.data.length !== 1 || row?.record_date !== recordDate ||
    json.meta?.count !== 1 || json.meta["total-count"] !== 1 ||
    json.meta["total-pages"] !== 1 || json.links?.next !== null
  ) {
    throw new Error("Treasury capture does not contain exactly one record for the specified date.");
  }

  const total = cents(row.tot_pub_debt_out_amt);
  const heldByPublic = cents(row.debt_held_public_amt);
  const intragovernmental = cents(row.intragov_hold_amt);
  if (total === 0n || heldByPublic + intragovernmental !== total) {
    throw new Error("Treasury components do not add to the reported public debt total.");
  }
  return { sha256: actualHash, total, heldByPublic };
}

function usd(value) {
  const dollars = (value / 100n).toString().replace(/\B(?=(\d{3})+(?!\d))/g, ",");
  return `$${dollars}.${(value % 100n).toString().padStart(2, "0")}`;
}

const source = {
  category: "Economy",
  sourceLabel: "U.S. Treasury Fiscal Data · Debt to the Penny",
  sourceUrl,
  capturePath,
  sha256,
  observation: "Treasury record date December 31, 2024",
};

// Dataset definitions and provenance:
// https://fiscaldata.treasury.gov/datasets/debt-to-the-penny/debt-to-the-penny
export const treasuryOracleExamples = Object.freeze([
  Object.freeze({
    ...source,
    id: "treasury-debt-2024-12-31",
    title: "Did total U.S. public debt outstanding exceed $36.2 trillion on Dec. 31, 2024?",
    rule: "Yes if total public debt outstanding for Dec. 31, 2024 is strictly greater than $36,200,000,000,000.00. Otherwise No.",
    async replay(bytes) {
      const record = await verifiedDebtRecord(bytes);
      return {
        sha256: record.sha256,
        displayValue: usd(record.total),
        verdict: record.total > 3_620_000_000_000_000n ? "yes" : "no",
      };
    },
  }),
  Object.freeze({
    ...source,
    id: "treasury-public-held-share-2024-12-31",
    title: "Was at least 80% of U.S. public debt outstanding held by the public on Dec. 31, 2024?",
    rule: "Yes if debt held by the public × 100 is at least total public debt outstanding × 80 for Dec. 31, 2024. Otherwise No. Calculate the verdict before display rounding.",
    async replay(bytes) {
      const { sha256, total, heldByPublic } = await verifiedDebtRecord(bytes);
      const basisPoints = (heldByPublic * 10_000n + total / 2n) / total;
      return {
        sha256,
        displayValue: `${basisPoints / 100n}.${(basisPoints % 100n).toString().padStart(2, "0")}%`,
        verdict: heldByPublic * 100n >= total * 80n ? "yes" : "no",
      };
    },
  }),
]);
