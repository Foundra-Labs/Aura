# Aura V11 on Solana devnet

[Try the lab](https://markets.foundraaura.com/research/settlement/v11/) · [White paper](https://markets.foundraaura.com/research/settlement/v11/Aura-V11-Whitepaper.pdf) · [Research release](https://github.com/Foundra-Labs/Aura/releases/tag/aura-v11-reserve-research-v1) · [Program in Explorer](https://explorer.solana.com/address/E3gRw5bkAoQ2CntJy6hnBVHr2HZ6UGqbjH6LmCTUsAct?cluster=devnet)

This companion to the research release runs the nine-seat decision and three-reserve calculation in a stateless test program. Supply twelve synthetic outcomes in order AAA BBB CCC RRR. No wallet, keypair, deposit, identity enrollment or wagering account is needed. The program takes no instruction accounts and cannot pay a wager. It cannot check where a report came from, the independence of observers, the roster commitment or the truth of a score. The settlement and payment experiments remain local.

### Reproduce

Run from the extracted repository root with Node 24, npm, Python 3.12, Git, Elan and Lean 4.36.0 on Linux. The lab compiler source is bundled with the research release.

```sh
sha256sum -c SHA256SUMS
npm ci --ignore-scripts
node devnet/test.mjs
python3 -B devnet/rebuild.py
```

To check devnet, use these optional network commands. No signature is requested or submitted. Public RPC rate limits, outages and ledger resets can prevent a network check. Use the offline checks above to reproduce the decision logic independently.

```sh
node devnet/check-network.mjs
node devnet/check-network.mjs NNYYNNNY-YYY YYYYYYNNNNN- YYYYYYNNNNNN
node devnet/check-receipts.mjs
```

The first two commands verify the devnet genesis, upgradeable loader and program data against the SHA-256 of the 8,632-byte executable, then simulate with a zeroed signature and compare the results with the local reference. The final command fetches seven finalized transactions from [receipts.json](receipts.json) and checks each input, both outputs, fee, slot, compute use and balances. The checks rely on the RPC response. The devnet program can be upgraded and the code hash is checked before simulation. A release is a snapshot, with no guarantee of future network availability.

### Results

A dash indicates a missing report. Y, N and T mean Yes, No and Tie. The first column of outputs includes the four-vote condition. The reserve rule omits that condition.

| Ordered reports | Nine seats | With reserves |
|---|---|---|
| NNYYNNNY---- | Pending | Pending |
| NNYYNNNY-YYY | Pending | Yes |
| TTTNNYNYY--- | Pending | Tie |
| YNTYNTYYN--- | Yes | Yes |
| YYYYYYNNNNN- | Pending | Pending |
| YYYYYYNNNNNN | Pending | No |
| NNYNNYNNY--- | No | No |

The last row is deliberately outside the error model if Yes is true. Six false No reports span all three groups. A wrong decision is possible. See the [assumptions](../CLAIMS.md) and [proof of the bounds](../Foundra/AuraFiveReserve.lean).

### What is checked

- [primaryExact](../Foundra/AuraLab.lean) proves the primary function matches the reference decision and leaves the modeled state unchanged.
- [possibleExact and decideRowsExact](../Foundra/AuraLabReserve.lean) connect the fixed implementation to the separate reserve model for all twelve input words. The proof export is checked by the Lean kernel and lean4lean.
- The compiler checks lowering, optimization and refinement for this build. LiteSVM checks 12 examples, 2,048 reproducible samples and 16 invalid requests. The research release separately enumerates all 16,777,216 twelve-seat patterns in the reference model. These checks leave universal runtime equivalence open.

### Instruction format

Use a 760-byte zero-filled buffer with little-endian 64-bit words. Version 11 is at offset 0. Nine primary reports begin at 472 with stride 32. Reserves begin at 736 with stride 8. Other bytes are ignored. Values are 0 for absent, 2 for Yes, 3 for No, 6 for Tie. The return data contains three words for the primary decision, reserve decision and version. A returned zero means Pending. Some RPC implementations trim trailing zero bytes.
