# Aura outcome reconciliation

## Decision

Lock the decision rule before a pick opens. If an authenticated source supplies valid evidence that meets the rule, the result stands even when it is unusual or most people picked the other side. The terms must state the source, the exact edition or observation window, the decision predicate, and the cutoff for admitting evidence.

For the current free board the collector saves the first valid capture in the stated window. For a missing or conflicting observation it may retry the same locked source within that window. The state becomes unresolved at the deadline if no valid evidence arrives. Each event specifies any correction or fallback in advance. Once a result is archived, any later publisher correction can be disclosed alongside the original evidence. It does not overwrite the verdict under the current first-valid-capture rules.

| What happened | What the rule does |
| --- | --- |
| A valid station reading is much higher or lower than expected | Apply the committed threshold to the reading. |
| The selected METAR's precise and rounded temperatures disagree outside the permitted rounding | Reject that capture and retry the locked source within the collection window. |
| Two eligible reports conflict, the source row is malformed, or the fixed window is incomplete | Leave the event unresolved until a qualifying capture arrives. |
| The deadline passes before the required evidence is available | Record an unresolved outcome. |

## Evidence-first dispute design

Two colluding reviewers can sign a false record. Reviewers who agree can also share the same faulty source. Their signatures establish who endorsed a record. An event should only settle through the evidence and verifier it committed to before the first pick.

1. Commit the permitted sources, evidence formats, cutoffs, deterministic verifier, and any correction or fallback order before opening. Where a source supplies a verifiable signature or an on-chain proof, check that proof against the committed identity or chain.
2. Let anyone publish or challenge a proposed outcome by supplying the original evidence, hashes, and a reproducible check against the same rule. Fix the challenge window and evidence deadline in advance. Use signatures as attributed attestations about particular records.
3. Accept a result only when admissible evidence produces a unique verdict under the locked rule. A conflict may be resolved through the committed correction or fallback procedure. If evidence still conflicts at the deadline, mark the outcome unresolved and apply any precommitted refund rule.

The archive endpoint checks the event terms, capture timestamp, source byte hash, and replayed verdict before serving a record. The free board and offline verifier independently replay the record. When a source supplies a publication or report time used by the rule, it must be at or before the recorded capture time. The original observation and capture time still depend on the publisher and collector. The hosted archive is mutable by its maintainers. Correction review and open challenges are proposed.

In the existing devnet contract, any two of three committed publisher keys can settle a wager by matching the verdict and evidence digest. The contract checks signer authority and agreement. It has no evidence replay, dissent veto, or challenge period. If no pair agrees by the report deadline, the contract refunds both stakes on close. [Aura contract and proof scope](AURA-PROOF-MARKET.md)

## Replay an Anchorage observation correction

Run the versioned package on macOS or Linux with Node.js 24 or later. npm downloads the package and its pinned dependencies. The replay then runs locally. [Public replay](https://markets.foundraaura.com/markets/#noaa-correction)

```sh
npm exec --yes --ignore-scripts --package=https://markets.foundraaura.com/markets/replay/aura-noaa-correction-v2.tgz -- aura-noaa-correction
```

With Node.js 24, dependencies installed via `npm ci`, and the certified ELF built via `npm run build:aura-proof-market`, run `npm run --silent verify:noaa-correction`. The offline command checks the ELF hash, funds four local LiteSVM markets with ephemeral wallets, and replays the two synthetic snapshots through Aura's collector, receipt verifier and reporting client. It prints the verdict, signed report digests, and both observed wallet balances before and after each close. Transaction signatures refer to the local simulation.

Both wallets fund against the same pinned terms before the script reads either snapshot. The locked PANC rule uses the first valid capture within the collection window and resolves Yes at −5.0 °C or above. The [synthetic original](fixtures/noaa-correction/original.json) reports −5.0 °C. The [synthetic correction](fixtures/noaa-correction/correction.json) reports −5.1 °C for the same observation.

| Rehearsal case | Close status | Yes wallet credit | No wallet credit |
| --- | --- | ---: | ---: |
| The original is archived and the later correction leaves that archive intact | Yes paid | 400,000 | 0 |
| The original is unavailable and the correction is the first valid capture at the inclusive deadline | No paid | 0 | 400,000 |
| Two reporters use different valid editions and the third abstains | No quorum, refunded | 120,000 | 280,000 |
| The only response finishes one millisecond after the collection deadline | No quorum, refunded | 120,000 | 280,000 |

Credits are in test lamports. The rehearsal checks retained rent and funding and closing fees separately. The fixture clock and response bodies are synthetic. In a live replay, the captured bytes and time depend on the collector. Proving which revision NOAA published first would require independent provenance. The compiled program applies publisher agreement to the signed verdicts and receipt hashes.

## Release cadence

Ship one new prediction category per feature release. Each new category gets a documented permitted source, an exact forward rule, a bounded evidence window, examples for both Yes and No, and tests for missing or conflicting evidence. The first new category is **Space weather**, with NOAA's estimated three-hour planetary Kp values. The 50-state expansion gives the existing Weather category broader coverage. Use the same criteria when evaluating the next category.
