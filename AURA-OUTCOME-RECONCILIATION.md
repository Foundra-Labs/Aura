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

## Decentralized review for a future release

Name three independently operated publishers in the terms along with the report deadline and a two-of-three threshold. Each publisher checks the locked rule, captures the authorized source, and reruns the same verifier. Each should sign a canonical record that includes the rule fingerprint, source edition, normalized observation, and outcome. Their raw evidence captures remain available with individual hashes and provenance. Canonicalization must define exactly which source fields can vary between equivalent captures.

Require two matching signatures over one decision record. Conflicting observations can reach consensus only through the rule's precommitted correction or fallback procedure. Where a record cannot reach quorum by the deadline, the outcome remains unresolved. For an escrow contract, make the refund rule explicit. The Aura devnet contract already demonstrates two matching reports and no-quorum refunds. The current free board uses the hosted public archive. Independent publisher operation, signed normalization and authority coordination would be a separate release. [Aura contract and proof scope](AURA-PROOF-MARKET.md)

## Release cadence

Ship one new prediction category per feature release. Each new category gets a documented permitted source, an exact forward rule, a bounded evidence window, examples for both Yes and No, and tests for missing or conflicting evidence. The first new category is **Space weather**, with NOAA's estimated three-hour planetary Kp values. The 50-state expansion gives the existing Weather category broader coverage. Use the same criteria when evaluating the next category.
