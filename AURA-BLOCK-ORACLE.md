# Aura native block oracle

The Lean evaluator answers a transaction-count question over a 64-slot Solana window. The reader supplies the cutoff, the highest finalized slot it observed, the first block and its parent, the number of first transaction signatures in that block, and the agreed threshold. Votes and failed transactions count. Equality with the threshold yields Yes. [Lean source](Foundra/AuraBlockOracle.lean)

`validWindowExactly` proves the slot checks are equivalent to the inclusive mathematical window. The check requires the entire window to be finalized, and the selected block's parent to precede the cutoff. The other theorems characterize exactly when the evaluator returns Yes, returns No, or rejects an invalid window. The stateless LeanSVM instruction uses the same window and verdict functions as the Lean model.

Lean reports `propext` and `Quot.sound` for the window theorem and `propext` for the verdict and rejection theorems.

## Build and check

```sh
lake build Foundra.AuraBlockOracle
mkdir -p build
lake exe lean-svm build Foundra.AuraBlockOracle Foundra.AuraBlockOracle.evaluateEntrypoint -o build/aura-block-oracle.so --certify
```

Run the LiteSVM rehearsal after installing the test dependencies.

```sh
npm ci
npm run test:aura-block-oracle
```

The instruction takes zero accounts and six little-endian unsigned 64-bit words, in the order described above. It returns one little-endian u64 containing `1` for Yes or `2` for No. A malformed instruction or an invalid or incomplete window fails.

The test executes the compiled program in LiteSVM and feeds it both boundary cases and observations from the pinned devnet settlement fixture. The reader remains responsible for obtaining authentic finalized records and preserving the ordered signatures. Publisher operators verify their evidence independently and sign reports through the separate market program. The evaluator is a local candidate with its own ELF. [Market proof and deployment](AURA-PROOF-MARKET.md)

## Oracle Explorer

The [Oracle Explorer](https://markets.foundraaura.com/oracle/) renders a published devnet proof with the Lean evaluator and LeanSVM’s SHA-256 specification. The HTML shows the committed rule, observation window, original source, two report transactions, and finalized payout. The renderer validates the pinned artifact and recomputes its document hashes. The Aura replay verifier checks the underlying chain observations.

```sh
lake env lean --run AuraOracleExplorer.lean --self-test
lake env lean --run AuraOracleExplorer.lean pilot/aura-market-example.json > build/aura-oracle-explorer.html
npm run build:aura-oracle
npm run check:aura-oracle
npm run verify:aura-market-example -- --replay
```

The Node-only desk serves the checked-in HTML and CSS. `npm run build:aura-pages` regenerates them with the pinned Lean toolchain before assembling the Pages site. The standalone HTML above embeds its styles for offline viewing.

Running an oracle service requires separately operated publisher keys, independent source ingestion, and durable evidence storage. The explorer prototype covers one pinned published record.
