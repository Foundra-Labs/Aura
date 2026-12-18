"""Check the expanded Aura dispute theorem export and optional LiteSVM experiment."""
import argparse
import gzip
import json
import os
from pathlib import Path
import shutil
import tempfile

import fixture
import verify as v

HERE, ROOT = v.HERE, v.ROOT
PROOF = "440319cc2754a6d3a42e388bfda46366f15ccf86fd110a0704708cc6a0e324cb"
SIGNED = "8e76b96c8ccda21af72b4084db54906633668781c5ea0124a4667298c718ec8c"
VERDICTS = "b19da154b9f2cf42a9f502af98f0518de5cd9957dc0f5a0bc3c37e6826002e21"
WITNESS = "ca5d1d458ac666a24c570304a49980a4af79edfb5e4fbef5d871c540874037ec"
MODULES = "Outcomes Errors Construct ReviewWrites Ledger Delivery Resolution Example Truth OracleRule Boundary".split()
NAMES = """
Seal.Command.entry Seal.disputedBeforeDeadline Seal.disputedEntryIff Seal.uniqueReview Seal.repeatFinalize
Payment.invalidSide Payment.earlyRelease Payment.wrongRecipient Payment.repeatRelease
Payment.outcomeQuorum Payment.outcomeRefund Payment.outcomeTotal Payment.ValidReviews.quorum
Payment.outcomeExact Payment.outcomeBounds Payment.FundedResult.step Payment.Dispute.finalize Payment.disputedBothOrders
Payment.validReviewsEmpty Payment.ValidReviews.submit Payment.ValidReviews.evidence Payment.EvidenceHistory.valid
Payment.repackUnsigned Payment.repackProgram Payment.repack Payment.constructiveRefund
Ledger.failedSettlement Ledger.discardOutput Ledger.commitBalance Ledger.committedPayment
Payment.anyStartingBalance Payment.Transport.step Payment.settleAnyBalances
Payment.Pending.dispute Payment.decisionPartition Payment.resolveDispute Ledger.releaseThroughCommit
Payment.Example.actualDispute Payment.Example.silentRefund Payment.Example.observedSettlement
Payment.TwoComplete.sound Payment.soundQuorum Payment.completeOutcome Payment.correctOrRefund
Payment.exactRulingIff Payment.completePayout Payment.soundPayout Payment.wrongAwardImpossible
Payment.indistinguishableVerdicts Payment.indistinguishablePayouts
OracleRule.uniqueIff OracleRule.resultIff OracleRule.refundIff OracleRule.conflictRefund
OracleRule.checkedIff OracleRule.checkedAgrees OracleRule.checkedRefundIff
OracleRule.Sports.yesIff OracleRule.Sports.noIff OracleRule.Sports.noWrongAward
OracleRule.Block.yesIff OracleRule.Block.noIff OracleRule.Block.noWrongAward
OracleRule.approvedSettlement OracleRule.referenceRefund OracleRule.referenceConserved
""".split()
TARGETS = v.TARGETS + ["Foundra.AuraIndependentMarket." + n for n in NAMES]


def build(work, tools, proof, runtime):
    original = work / "original.ndjson"
    v.rebuild(work, tools, original, runtime)
    v.run(ROOT, "lake", "--no-cache", "build", "Foundra.AuraSportsOracle", "Foundra.AuraBlockOracle")
    v.digest(original, v.PROOF)
    runtime = runtime.resolve() if runtime else ROOT / ".lake/packages/asymmetric-svm"
    v.run(runtime, "lake", "--no-cache", "build", "Svm.Proof.Commit")
    lib = work / "lib"
    paths = [p / ".lake/build/lib/lean" for p in (ROOT, ROOT / ".lake/packages/lean-svm", runtime)]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [*paths, lib])))
    for name in MODULES:
        v.run(ROOT, tools / "lean", "--root=proof/independent", "-o", lib / (name + ".olean"),
              "proof/independent/" + name + ".lean", env=env)
    with proof.open("wb") as dest:
        v.run(ROOT, tools / "leanexport", "Boundary", "--", *TARGETS, env=env, stdout=dest)
    return env


def signed_test(work, env):
    capture = work / "signed.json"
    with capture.open("wb") as dest:
        v.run(ROOT, "node", "proof/independent/signed.mjs", env=env, stdout=dest)
    v.digest(capture, SIGNED)
    v.require(capture.read_bytes() == (HERE / "signed.json").read_bytes(), "Different signed result")
    print("Reproduced the fixed-receipt comparison and 10 reference-rule cases", flush=True)


def experiment(work):
    v.experiment(work)
    for name, checksum, args in [("verdicts", VERDICTS, []), ("silent", WITNESS, ["--witness"])]:
        observed = work / (name + ".json")
        with observed.open("wb") as dest:
            v.run(ROOT, "node", "proof/independent/verdicts.mjs", *args, stdout=dest)
        v.digest(observed, checksum)
        v.require(observed.read_bytes() == (HERE / observed.name).read_bytes(), "Different " + name)
    results = json.loads((work / "verdicts.json").read_bytes())
    print("Reproduced", results["banks"], "review and payout runs plus a separate witness capture")
    print("Ordered triples", results["counts"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runtime", type=Path, help="existing pinned Solana model checkout")
    parser.add_argument("--replay", action="store_true", help="use the release proof instead of building")
    parser.add_argument("--experiment", action="store_true", help="also run the signed LiteSVM tests")
    args = parser.parse_args()
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    os.environ["ELAN_TOOLCHAIN"] = (ROOT / "lean-toolchain").read_text().strip()
    tools = Path(v.output(ROOT, "lean", "--print-prefix")) / "bin"
    v.require(v.LEAN in v.output(ROOT, tools / "lean", "--version"), "Unexpected Lean toolchain")
    v.require(len(set(TARGETS)) == len(TARGETS) == 97, "Unexpected or duplicate target")
    v.digest(HERE / "signed.json", SIGNED)
    v.digest(HERE / "silent.json", WITNESS)
    v.digest(HERE / "verdicts.json", VERDICTS)
    example = (HERE / "Example.lean").read_text()
    section = example[example.index("private def word"):example.index("def schedule")]
    v.require(section.strip() == fixture.definition(HERE / "silent.json").strip(),
              "The Lean input table does not match the observed account bytes")
    with tempfile.TemporaryDirectory(prefix="aura-disputes-") as tmp:
        work = Path(tmp)
        proof = work / "disputes.ndjson"
        if args.replay:
            for name, (_, expected) in v.PROGRAMS.items():
                v.digest(ROOT / "build" / f"aura-{name}-market.so", expected)
            with gzip.open(HERE / "disputes.ndjson.gz", "rb") as src, proof.open("wb") as dest:
                shutil.copyfileobj(src, dest)
        else:
            env = build(work, tools, proof, args.runtime)
        v.verify(work, tools, proof, expected=PROOF, targets=TARGETS)
        if args.experiment:
            experiment(work)
            if not args.replay:
                signed_test(work, env)
            else:
                print("The live Lean evidence-rule test requires a source build. Omit --replay to include it.")
    print("Expanded dispute verification passed")


if __name__ == "__main__":
    main()
