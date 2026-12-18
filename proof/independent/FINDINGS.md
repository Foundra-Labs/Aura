# Settling a wager when both wallets are empty

*Foundra Aura   /   Solana technical note   /   V5 local prototype*

A Solana program can decide an unresolved wager even if neither bettor has a single lamport left. Aura V5 records the decision first and lets anyone deliver each refund separately.

In Aura V4, a single transaction records the decision and sends both payments. If an empty wallet receives less than Solana’s required minimum balance, the bank can reject the transaction. The wager then stays open, even when the other wallet could have been paid.

At funding, V5 asks each bettor to deposit one wallet minimum in addition to the stake. That reserve goes back to its owner in every outcome, including a loss. It makes even a small refund large enough to reach an empty wallet under the same rent schedule.

### One disputed wager, two settlement paths

The bettors put up 120,000 and 280,000 lamports. Two reviewers voted the same way but cited different evidence. With no matching pair at the deadline, both bettors were owed refunds. Both had emptied their wallets.

V4 rolled back. V5 finalized, then paid Yes 770,240 and No 930,240 lamports in separate transactions.

The amounts include each bettor’s own refundable reserve. Reversing the two payments produced the same final balances. A separate fee payer submitted the settlement transactions.

### What the experiment showed

Across 40 matched conditions, 14 V4 settlements rolled back on rent checks. V5 completed all 40 conditions in both orders, for 80 successful runs. These deliberately selected cases test a boundary. They cannot estimate how often a live wager would fail.

**Scope**  
The evidence combines Lean source proofs with local execution of two compiled Solana programs. A funded caller still has to submit the transactions. V5 is a local prototype.

## When rent blocked a refund

We ran 120 fresh LiteSVM banks with signature checks. Each V4 and V5 pair used the same stakes, deadlines, evidence and wallet balances at settlement. V5 also held two refundable reserves. A separate payer covered fees.

At slot 10, two publishers agreed on Yes. At slot 20, the bettors submitted two different No challenges. At slot 30, two reviewers selected different challenges. At slot 40, no two reviews matched on both verdict and evidence digest.

### The rent threshold

The minimum for a zero-data wallet was 650,240 lamports. We tested all nine stake pairs drawn from 650,239, 650,240 and 650,241, plus the smaller pair on page 1. Each wallet either retained the minimum or transferred its entire balance away before settlement.

| Wallets emptied | V4 completed | V4 rolled back | V5 Yes first | V5 No first |
| --- | ---: | ---: | ---: | ---: |
| Neither | 10 | 0 | 10 | 10 |
| Yes only | 6 | 4 | 10 | 10 |
| No only | 6 | 4 | 10 | 10 |
| Both | 4 | 6 | 10 | 10 |
| Total | 26 | 14 | 40 | 40 |

Each wallet state has ten cases. The V5 columns count completions. All 14 V4 failures returned InsufficientFundsForRent and preserved both market data and the three tracked balances.

### Following the funds

For the smaller pair, both bettors started settlement at zero. V4 retained 5,764,480 lamports in the market after the rejected close. V5 produced the balances below.

| V5 stage, in lamports | Yes wallet | No wallet | Market |
| --- | ---: | ---: | ---: |
| Decision recorded | 0 | 0 | 7,186,880 |
| Yes first | 770,240 | 0 | 6,416,640 |
| No first | 0 | 930,240 | 6,256,640 |
| Both paid, either order | 770,240 | 930,240 | 5,486,400 |

The two middle rows describe alternative paths. Each bank executed only one of them. The final market balance is the rent deposit retained for its permanent record.

## What the proof guarantees

The main theorem, Payment.bothOrders, composes three calls to the Lean source entrypoint. The first instruction sees only the market. Each later instruction sees the market and one original recipient. No bettor needs to sign any of the three instructions.

### Premises

The program owns a live, writable market with a recorded dispute. Both deadlines have arrived without a review quorum. Neither side has been paid. Escrow covers both stakes, two reserves and record rent. Inputs follow the Solana account layout.

Between instructions, the bank supplies the same market key, data and balance. Each release names the correct writable, empty, zero-data wallet. The proof uses one rent schedule, with the stored reserve at least the wallet minimum. These conditions are explicit in Opening and Repack.

### Result for either payment order

Let Y and N be the stakes, R the refundable reserve per side and E the market balance before the decision. Under those premises, finalization records a dispute refund and preserves E. Both release calls then succeed in either order, with these exact balances.

Yes credit = Y + R. No credit = N + R. Final market balance = E - Y - N - 2R.

After the first release, the other claim remains funded. After the second, both payment markers are set, the decision is unchanged and the market retains at least its rent minimum. The modeled rent checks pass in both modes. Separate lemmas reject a second release.

### How much must be reserved?

For an empty zero-data wallet, emptyRentIff proves that a positive credit passes the rent check exactly when it reaches the minimum. Either side could lose and get only its reserve. Under this policy, reserveLowerBound implies the two reserves must cover two minima.

| Funding beyond the stakes | V4 | V5 | Increase |
| --- | ---: | ---: | ---: |
| Refundable wallet reserves | 0 | 1,300,480 | 1,300,480 |
| Retained market rent | 5,364,480 | 5,486,400 | 121,920 |
| Total beyond stakes | 5,364,480 | 6,786,880 | 1,422,400 |

Amounts are in lamports, excluding fees. Yes covers the record rent shortfall in this experiment.

## How to reproduce the result

Start in a fresh extraction of the companion archive on Linux x86-64. We used Lean 4.36.0 with Elan, Git, Python 3.12, Node 24.22.3, npm 11.19.1 and LiteSVM 1.6.3. The first two commands work offline with the Lean toolchain installed. npm needs a registry or a populated cache.

```sh
sha256sum -c SHA256SUMS
python3 -B proof/independent/verify.py --replay
npm ci --ignore-scripts
python3 -B proof/independent/verify.py --experiment
```

The last command recompiles both programs, compares their hashes, regenerates the proof export, runs both checkers and all 13 program and keeper tests, then repeats the 120 runs. The resulting JSON must match the published measurements byte for byte.

### What to check

The verifier checks 31 named theorem bodies in an export of 3,636 declarations. The only axioms are propext, Classical.choice and Quot.sound. Both leanchecker-paranoid and lean4lean accepted the terms. Lean rejected two false conclusions, one adding a lamport to a refund and one omitting the second debit.

A clean build reproduced both programs. LeanSVM certified lowering, 181 optimization steps and refinement for the 16,096-byte V5 binary. Equivalence to the Lean model for every compiled execution on a Solana bank remains unproved.

### What remains outside the guarantee

Solana requires a funded submitter and transaction inclusion. Anyone can run the keeper. Named reviewers still determine which evidence they sign. No theorem establishes the truth of that evidence, eventual execution, or fully decentralized arbitration.

Rent can change. In a separate test the rate rose from 5,080 to 5,180 lamports per byte-year. The decision stood, the losing reserve transfer failed and the winner was paid separately. Both the wallet and record minima had risen. This test shows why the coverage premise matters.

### Evidence and references

Under proof/independent, see Sequence.lean and Bank.lean for the proofs, paired.mjs for the experiment and paired.json for all measurements. README.md lists pinned versions and licenses.

[LeanSVM compiler   /   aeyakovenko/lean-svm   /   b76768fa32c6](https://github.com/aeyakovenko/lean-svm/tree/b76768fa32c62ffe2e8287149e5814f7fe3cf041)

[Rent model   /   asymmetric-research/lean-svm   /   61170a60b7ce](https://github.com/asymmetric-research/lean-svm/blob/61170a60b7ce155b2c95f95a896d9043fab707d6/Svm/Spec/Txn/RentState.lean)

[LiteSVM   /   npm package   /   1.6.3](https://www.npmjs.com/package/litesvm/v/1.6.3)
