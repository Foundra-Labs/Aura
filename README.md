# Aura V11 · When five observers agree on the wrong score

**Foundra Labs LLC** · [MIT license](LICENSE) · [Cite this software](CITATION.cff) · [What the proofs cover](CLAIMS.md) · [Research findings](proof/five/README.md) · [Verification log](verification.log)

Five synthetic observers signed reports tied to different rescalings of the same incorrect scoreboard. The signatures were valid. In a local Solana replay, V10 paid the wrong side. V11 held all 8,365,440 lamports in escrow because the observations still fit two different winners.

Can more reports break that deadlock? A separate Lean model shows when they can. Open [the offline explorer](proof/five/explorer.html) from the extracted files to change the reports, or run the examples below.

## Solana devnet lab

[Read the white paper](devnet/site/Aura-V11-Whitepaper.pdf) · [Try the deployed classifier](https://markets.foundraaura.com/research/settlement/v11/) · [Verify the lab and seven transactions](devnet/README.md)

This companion tag adds a stateless implementation of both decision rules to the [research release](https://github.com/Foundra-Labs/Aura/releases/tag/aura-v11-reserve-research-v1). It accepts synthetic reports and returns classifications. It does not enroll observers or handle funds. The original payment tests below run in local banks.

## Try it with Node 24

No package installation, wallet or network connection is needed for these commands.

```sh
node examples/demo.mjs
node examples/check-headlines.mjs
node examples/check.mjs
```

| Synthetic case | 10 reports | 11 reports | 12 reports |
|---|---|---|---|
| Five false primary reports spanning all three groups, true result Yes | Can still be pending | Yes guaranteed | Yes guaranteed |
| Six Yes reports in two primary groups, every other report No, true result No | Can still be pending | Can still be pending | No guaranteed |

The reply counts are conditional guarantees. A particular set of reports can resolve earlier. Each anticipated absence requires one additional position fixed before observation.

## Reuse the decision logic

The [nine-seat simulator](proof/five/grid.mjs) and [reserve example](examples/reserve.mjs) use the same numeric codes. Zero means absent in the input and pending in the result. The other codes are 2 for Yes, 3 for No and 6 for Tie. An empty candidate list means no covered explanation fits.

```js
import { evaluate } from './proof/five/grid.mjs';
import { evaluateReserves } from './examples/reserve.mjs';

const primary = [3, 3, 2,  2, 3, 3,  3, 2, 0];
evaluate(primary);                          // Pending, both Yes and No fit
evaluateReserves(primary, [2, 2, 0]);        // Pending, 10 observations
evaluateReserves(primary, [2, 2, 2]);        // Yes, 11 observations
```

The nine-seat program also requires the sole compatible answer to be the only outcome with at least four votes. It can hold funds indefinitely. The reserve model has no vote veto and no payment path. It assumes a fixed roster in which either at most five reports anywhere are wrong, or all errors are confined to two primary groups and responding reserves are correct. These allowances cannot be added. The JavaScript example accepts only valid codes. It cannot verify identity, precommitment, actual source independence or the real score.

The [Lean reserve decoder and theorems](Foundra/AuraFiveReserve.lean) specify the general result. The example has a separate [exhaustive test](examples/check.mjs) against permitted failure sets for 12 seats. Only the nine-seat guard is implemented in the [local Solana program](Foundra/AuraFive.lean). Errors beyond the model can cause incorrect payment. **Use synthetic data only. Never fund the test identities.**

## Reproduce the research

Use Linux with Elan, Lean 4.36.0, Python 3.12 and Node 24 from the extracted root. With the pinned toolchain installed, replay works offline.

```sh
sha256sum -c SHA256SUMS
python3 -B proof/five/reproduce.py --replay
python3 -B examples/check-claims.py
```

For the full build, install Git and npm. The LeanSVM source is bundled. npm needs a populated cache or network access. Run both orders of payment twice in LiteSVM.

```sh
npm ci --ignore-scripts
python3 -B proof/five/reproduce.py --experiment
python3 -B examples/check-claims.py --rebuild
```

The original export contains 95 named proof terms. The supplemental check covers three more about ties. The checks cover the exported declarations, signed test evidence, exhaustive enumerations and matched local bank tests. The full build checks the pinned executable hashes. See [the scope of the proofs](proof/five/README.md) before using the results. They do not establish equivalence on every Solana runtime or unconditional real-world truth.

## Credit and contribute

Please cite **Foundra Labs LLC, Aura V11, reserve observers and settlement under correlated evidence**, version `aura-v11-devnet-lab-v1`. See [reuse, acknowledgments and source licenses](NOTICE.md). Visible credit is welcome. The MIT notice requirement is in [LICENSE](LICENSE).

Reproductions, counterexamples and ports are welcome in the [Aura issue tracker](https://github.com/Foundra-Labs/Aura/issues). Include the version, command, tool versions, expected result and actual result. Use synthetic reports and omit personal information, signing material and wallet credentials.
