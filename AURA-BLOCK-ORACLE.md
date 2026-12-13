# Aura native block oracle

The Lean evaluator answers a transaction-count question over a 64-slot Solana window. The reader supplies the cutoff, the highest finalized slot it observed, the first block and its parent, the number of first transaction signatures in that block, and the agreed threshold. Votes and failed transactions count. Equality with the threshold yields Yes. [Lean source](Foundra/AuraBlockOracle.lean)

`validWindowExactly` proves the slot checks are equivalent to the inclusive mathematical window. The check requires the entire window to be finalized, and the selected block's parent to precede the cutoff. The other theorems characterize exactly when the evaluator returns Yes, returns No, or rejects an invalid window. The stateless LeanSVM instruction uses the same window and verdict functions as the Lean model.

Lean reports `propext` and `Quot.sound` for the window theorem and `propext` for the verdict and rejection theorems.

## Build and check

```sh
lake build Foundra.AuraBlockOracle
mkdir -p build
lake exe lean-svm build Foundra.AuraBlockOracle Foundra.AuraBlockOracle.evaluateEntrypoint -o build/aura-block-oracle.so --certify
lake env lean --run AuraOracleExplorer.lean --check-evaluator-elf build/aura-block-oracle.so
```

Run the LiteSVM rehearsal after installing the test dependencies.

```sh
npm ci
npm run test:aura-block-oracle
```

The instruction takes zero accounts and six little-endian unsigned 64-bit words, in the order described above. It returns one little-endian u64 containing `1` for Yes or `2` for No. A malformed instruction or an invalid or incomplete window fails.

The test executes the compiled program in LiteSVM and feeds it both boundary cases and observations from the pinned devnet settlement fixture. The reader obtains authentic finalized records and preserves the ordered signatures. Publisher operators verify their evidence independently and sign reports through the separate market program. [Market proof and deployment](AURA-PROOF-MARKET.md)

The same test runs the Lean publisher offline with four captured public devnet RPC results for slot `530790013`. The fixture keeps the finalized window and the block's ordered list of 13 signatures. The publisher and certified evaluator agree on Yes at threshold 1 and No at threshold 14. The Yes digest matches the funded rehearsal. The threshold-14 result is a separate test using the same source observations. Missing window data, duplicate signatures, and invalid parent linkage fail. Reordering signatures changes the evidence digest. [Minimal public fixture](fixtures/aura-block-530790013.json) · [Funded rehearsal proof](pilot/oracle/rehearsal-proof.json)

The evaluator deployment finalized on Solana devnet at slot `530789441`. Its deployed 904-byte ELF matches the certified build. An unsigned devnet simulation at slot `530789443` returned Yes in 131 compute units using the archived block observation. Aura’s earlier live wager was funded and settled through the separate market program. [Evaluator program](https://explorer.solana.com/address/HTYag1HWmKWD4u4qDNLq1a7rATF9BRm4r5NhA6vDasSg?cluster=devnet) · [Deployment transaction](https://explorer.solana.com/tx/4L5jLbRYgja4hvveURt54sXAUNiFxTW1LTV4jv3HsR52rvnbvPvhd4sGQFPtt3xuUbDquukexKrDNR6PiaYFS9zL?cluster=devnet) · [Oracle explorer](https://markets.foundraaura.com/oracle/)

## Oracle Explorer

The explorer includes the Foundra-operated devnet rehearsal with links to the finalized funding, three reports, and settlement. Download its proof and import it under **Open a saved proof bundle** in Aura Markets. To repeat the full transaction and evidence checks, run the release verifier with the bundled proof or an explicitly supplied file. It checks the deployed wager program, exact instructions and signer roles, and settled balance changes on devnet. The Lean publisher independently reproduces the original evidence bytes from finalized block data. [Oracle Explorer](https://markets.foundraaura.com/oracle/#publisher-rehearsal) · [Aura Markets verifier](https://markets.foundraaura.com/markets/#verify)

```sh
npm run verify:aura-rehearsal
npm run verify:aura-rehearsal -- path/to/rehearsal-proof.json
```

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

## Publisher observation runner

Build and run the read-only Lean publisher for a native Aura v3 block market. Obtain the original terms file and cutoff slot from the same funded market. Use an HTTPS devnet RPC endpoint in `AURA_PUBLISHER_RPC`.

```sh
lake exe aura-block-publisher terms.json CUTOFF_SLOT > observation.json
jq -j .document observation.json > evidence.json
```

The cutoff is part of the market record. The terms file carries the rule and transaction threshold. The runner checks devnet genesis, the finalized 64-slot window, the ordered block list, and the first block's parent and transaction signatures. It applies the Lean verdict rule and emits the exact compact evidence document used by the browser, with its SHA-256, the terms SHA-256, and the verdict.

Each publisher can run the observation independently and compare evidence digests before using the browser's reporting flow. The browser verifies the market's terms commitment and reporting state and submits the separately approved publisher signature. The runner reads the supplied RPC observations and does not hold a wallet or submit transactions. Preserve the exact evidence bytes when sharing them.

Use `--fixture FILE` or `--fixture -` to replay a `foundra-aura/devnet-rpc-fixture/v1` capture with matching method, params, and result records, including `getGenesisHash`. `npm run test:aura-block-publisher` checks native Yes and No output against the pinned historical RPC block and covers invalid observations. The earlier on-chain example committed a legacy evidence document for the same block.
