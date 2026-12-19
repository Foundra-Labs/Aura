# Reuse and credit

Foundra Labs LLC maintains Aura. The Foundra portions of this release are offered under the [MIT license](LICENSE), which permits commercial use and modification. Include its copyright and permission notices in copies or substantial portions. Keep applicable third-party notices with the corresponding material.

## Suggested credit

> Based on Aura V11 by Foundra Labs LLC. Reserve observers and settlement under correlated evidence. Source at https://github.com/Foundra-Labs/Aura, version `aura-v11-reserve-research-v1`.

A public acknowledgment in a README, paper, acknowledgments page or credits screen is appreciated and optional. The [citation metadata](CITATION.cff) provides a machine-readable entry. Please identify your changes so readers can distinguish a derivative from the tested release. Reuse does not imply Foundra endorses a product or has verified it.

## Project and related work

Foundra developed the Aura research project with AI assistance in design exploration, programming, proofs, testing and documentation. The project credit identifies the source of this implementation. It makes no claim of exclusive authorship of the general mathematical methods.

The following references are useful for comparing the results.

- [Yang, *Secure message transmission in the general adversary model*, 2011, pp. 21, 29, 102](https://discovery.ucl.ac.uk/id/eprint/1334691/1/1334691.pdf) discusses when two possible failure sets can cover all message paths. In Aura, the corresponding question is whether the same reports could fit two different outcomes. Honest observation of an external event is an additional assumption.
- [Breidenbach et al., *Chainlink 2.0*, 2021, pp. 70–71 and 92](https://research.chain.link/whitepaper-v2.pdf) discusses supplementary reports and predesignated second-tier participants.
- [Park, Bastani and Kim, *ACon²*, section 4.1](https://arxiv.org/pdf/2211.09330v3) develops a set-based approach to oracle aggregation. Aura tests categorical outcomes against specified failure patterns.
- [Foundra, Aura V10](https://markets.foundraaura.com/research/settlement/findings/) describes the original nine-seat settlement design and the example that motivated V11.

## Third-party material

- [Percolator and LeanSVM source notices](aura-id/third-party/NOTICE.md) identify the adapted definitions in [PercolatorVote.lean](Foundra/PercolatorVote.lean). Each upstream license is included there.
- The Git bundle at `proof/independent/lean-svm.bundle` contains [LeanSVM](https://github.com/aeyakovenko/lean-svm/tree/b76768fa32c62ffe2e8287149e5814f7fe3cf041), distributed under [Apache 2.0](licenses/LeanSVM-Apache-2.0.txt). The bundle preserves the source and history for an offline build.
- The proof export includes Lean declarations. See the [Lean 4 license](licenses/Lean4-Apache-2.0.txt) and [toolchain acknowledgments](licenses/Lean4-third-party.txt). Install Lean separately.
- The [offline explorer](proof/five/explorer.html) embeds Manrope, copyright 2018 The Manrope Project Authors. The SIL Open Font License 1.1 is included in the HTML.
- Packages identified in [package-lock.json](package-lock.json) are installed separately for the bank experiments and carry their own licenses.
