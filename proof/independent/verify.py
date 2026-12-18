"""Rebuild Aura V5 and replay the proof terms with two Lean checkers."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
COMPILER = "b76768fa32c62ffe2e8287149e5814f7fe3cf041"
RUNTIME = "61170a60b7ce155b2c95f95a896d9043fab707d6"
PROOF = "30832c8a0da922ed5aed246de8985862106d52a45dd3b1860505b45c1fbbf000"
EXPERIMENT = "2315021ffdf3a2023f06f3425e3110e211584c0c95d8e90fe9de16fed352a5f9"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PROGRAMS = {
    "independent": ("AuraIndependentMarket", "1a90c756c404378d0b2904884770197e776a91b1c5b28aac5470f948863a2260"),
    "challenge": ("AuraChallengeMarket", "2c1762c6dca9fe862792a9acb48c26eff6e86936045293adfce8ddf4d169a238"),
}
TARGETS = ["Foundra.AuraIndependentMarket." + name for name in """
    refundExact reserveFloor conserved creditExact paymentExact rentExact
    Seal.disputedFinalize Seal.refundFinalize Seal.Sealed.noSecondFinalize Seal.oneAccount
    Payment.payExact Payment.Paid.noSecondPayment Payment.emptyWallet Payment.releaseFunded
    Payment.releaseBound Payment.Paid.noSecondRelease Payment.fundedAtSeal Payment.Paid.independent
    Payment.deliver Payment.emptyDelivery rentQuoteMatches belowMinimumRejected coveredTransition
    Payment.rentSafeRelease Payment.Wire.entry Payment.refundToEmpty
    emptyRentIff reserveLowerBound Payment.Backed.step Payment.Opening.finalize Payment.bothOrders
""".split()]


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(cwd, *args, **kw):
    subprocess.run(args, cwd=cwd, check=True, **kw)


def output(cwd, *args):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def digest(path, expected):
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    require(actual == expected, f"Digest mismatch for {path.name}, got {actual}")
    print(actual, path.name, flush=True)


def checkout(folder, name, url, revision):
    if not folder.exists():
        folder.parent.mkdir(parents=True, exist_ok=True)
        bundle = HERE / (name + ".bundle")
        if bundle.exists():
            run(ROOT, "git", "clone", "-qn", bundle, folder)
            run(folder, "git", "remote", "set-url", "origin", url)
        else:
            run(ROOT, "git", "init", "-q", folder)
            run(folder, "git", "remote", "add", "origin", url)
            run(folder, "git", "fetch", "--depth=1", "origin", revision)
        run(folder, "git", "checkout", "-q", "--detach", revision)
    require(output(folder, "git", "rev-parse", "HEAD") == revision, f"Wrong revision in {folder}")
    require(not output(folder, "git", "status", "--porcelain"), f"Modified dependency in {folder}")


def rebuild(work, tools, proof, runtime):
    packages = ROOT / ".lake/packages"
    compiler = packages / "lean-svm"
    checkout(compiler, "lean-svm", "https://github.com/aeyakovenko/lean-svm.git", COMPILER)
    run(ROOT, "lake", "--no-cache", "build", "Foundra.AuraIndependentSettlement")
    require(output(compiler, "git", "rev-parse", "HEAD") == COMPILER, "Compiler revision changed")
    for key, (name, expected) in PROGRAMS.items():
        module = "Foundra." + name
        elf = work / f"aura-{key}-market.so"
        run(ROOT, "lake", "--no-cache", "exe", "lean-svm", "build",
            module, module + ".entrypoint", "-o", elf, "--certify")
        digest(elf, expected)
    if runtime is None:
        runtime = packages / "asymmetric-svm"
    else:
        runtime = runtime.resolve()
        require(runtime.is_dir(), "Expected an existing runtime checkout")
    checkout(runtime, "asymmetric-svm", "https://github.com/asymmetric-research/lean-svm", RUNTIME)
    run(runtime, "lake", "--no-cache", "build", "Svm.Spec.Txn.RentState")
    paths = [p / ".lake/build/lib/lean" for p in (ROOT, compiler, runtime)]
    lib = work / "lib"
    lib.mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [*paths, lib])))
    run(ROOT, tools / "lean", "--root=proof/independent", "-o", lib / "Bank.olean",
        "proof/independent/Bank.lean", env=env)
    run(ROOT, tools / "lean", "--root=proof/independent", "-o", lib / "Sequence.olean",
        "proof/independent/Sequence.lean", env=env)
    # Check that the proof detects even a one-lamport overstatement.
    source = (HERE / "Bank.lean").read_text()
    anchor = " + (s.readU64 (field reserveOffset)).toNat ∧"
    require(source.count(anchor) == 1, "Cannot locate the refund amount for the negative control")
    wrong = work / "WrongCredit.lean"
    wrong.write_text(source.replace(anchor, anchor[:-1] + "+ 1 ∧"))
    check = subprocess.run([tools / "lean", wrong], cwd=work, env=env, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(check.returncode == 1 and "unsolved goals" in check.stdout and " + 1" in " ".join(check.stdout.split()),
            f"Unexpected negative control result {check.stdout}")
    print("Lean rejected the one-lamport overstatement in refundToEmpty", flush=True)
    source = (HERE / "Sequence.lean").read_text()
    anchor = "+ claim s side + claim s (1-side) ="
    require(source.count(anchor) == 1, "Missing final balance equality")
    wrong = work / "WrongBalance.lean"
    wrong.write_text(source.replace(anchor, "+ claim s side ="))
    check = subprocess.run([tools / "lean", wrong], cwd=work, env=env, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(check.returncode == 1 and "omega could not prove the goal" in check.stdout,
            f"Unexpected balance control result {check.stdout}")
    print("Lean rejected omission of the second debit in bothOrders", flush=True)
    with proof.open("wb") as f:
        run(ROOT, tools / "leanexport", "Sequence", "--", *TARGETS, env=env, stdout=f)


def verify(work, tools, proof, expected=PROOF, targets=TARGETS):
    digest(proof, expected)
    names = {0: ""}
    axioms, theorems = set(), set()
    with proof.open("rb") as data:
        require(json.loads(next(data))["meta"]["lean"]["githash"] == LEAN, "Wrong Lean export")
        for line in data:
            item = json.loads(line)
            if "in" in item:
                part = item.get("str") or item["num"]
                suffix = str(part.get("str", part.get("i")))
                prefix = names[part["pre"]]
                names[item["in"]] = prefix + "." + suffix if prefix else suffix
            elif "axiom" in item:
                axioms.add(names[item["axiom"]["name"]])
            elif "thm" in item and "value" in item["thm"]:
                theorems.add(names[item["thm"]["name"]])
    require(axioms == AXIOMS, f"Unexpected axiom set {axioms}")
    missing = set(targets) - theorems
    require(not missing, f"Missing proofs {missing}")
    print(f"{len(targets)} proof terms present. Axioms:", ", ".join(sorted(axioms)), flush=True)
    run(work, tools / "leanchecker-paranoid", "--from-export", proof)
    run(work, tools / "lean4lean", "--import", proof)


def experiment(work):
    # The JS harness independently checks each ELF digest before running it.
    digest(HERE / "paired.json", EXPERIMENT)
    run(ROOT, "node", "--test", "aura-independent.test.mjs", "pilot/aura-independent-keeper.test.mjs")
    result = work / "paired.json"
    with result.open("wb") as dest:
        run(ROOT, "node", "proof/independent/paired.mjs", stdout=dest)
    digest(result, EXPERIMENT)
    require(result.read_bytes() == (HERE / "paired.json").read_bytes(), "Different measurements")
    counts = json.loads(result.read_bytes())["counts"]
    print("Reproduced paired measurements", counts, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="check the archived proof and binaries only")
    parser.add_argument("--experiment", action="store_true", help="also test both packaged ELFs in LiteSVM")
    parser.add_argument("--runtime", type=Path, help="existing checkout of the pinned Solana model")
    parser.add_argument("--output", type=Path, help="save the verified raw proof export")
    args = parser.parse_args()
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    # Compile the rent model with the exact toolchain used for Aura and the export.
    os.environ["ELAN_TOOLCHAIN"] = (ROOT / "lean-toolchain").read_text().strip()
    tools = Path(output(ROOT, "lean", "--print-prefix")) / "bin"
    require(LEAN in output(ROOT, tools / "lean", "--version"), "Unexpected Lean version")
    with tempfile.TemporaryDirectory(prefix="aura-v5-") as tmp:
        work = Path(tmp)
        proof = work / "v5.ndjson"
        if args.replay:
            for key, (_, expected) in PROGRAMS.items():
                digest(ROOT / "build" / f"aura-{key}-market.so", expected)
            with gzip.open(HERE / "v5.ndjson.gz", "rb") as src, proof.open("wb") as dst:
                shutil.copyfileobj(src, dst)
        else:
            rebuild(work, tools, proof, args.runtime)
        verify(work, tools, proof)
        if args.experiment:
            experiment(work)
        if args.output:
            shutil.copyfile(proof, args.output)
    print("V5 settlement verification passed")


if __name__ == "__main__":
    main()
