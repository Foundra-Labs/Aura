"""Replay the supplemental proof, or re-export after the main source build."""
from pathlib import Path
import argparse
import gzip
import os
import shutil
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "proof/independent"))
import verify as v

MODULE = "Foundra.AuraFiveClaimChecks"
TARGETS = ["Foundra.AuraFive.ClaimChecks." + name for name in
           ("uniqueTieStillPending", "uniqueTieBlocksRelease", "sameReportsDifferentRules")]
EXPECTED = "47ffca4ba08a013840a524fcaa915339c29f42ad68753517ab42dc6a51bcef8b"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--rebuild", action="store_true", help="requires the main source build first")
    args = p.parse_args()
    os.environ["ELAN_TOOLCHAIN"] = (ROOT / "lean-toolchain").read_text().strip()
    tools = Path(v.output(ROOT, "lean", "--print-prefix")) / "bin"
    v.require(v.LEAN in v.output(ROOT, tools / "lean", "--version"), "Check Lean version")
    with tempfile.TemporaryDirectory(prefix="aura-claims-") as tmp:
        work = Path(tmp)
        proof = work / "claims.ndjson"
        if args.rebuild:
            v.run(ROOT, "lake", "--no-cache", "build", MODULE)
            with proof.open("wb") as dest:
                v.run(ROOT, "lake", "env", "leanexport", MODULE, "--", *TARGETS, stdout=dest)
        else:
            with gzip.open(ROOT / "examples/claims.ndjson.gz", "rb") as src, proof.open("wb") as dest:
                shutil.copyfileobj(src, dest)
        v.verify(work, tools, proof, EXPECTED, TARGETS)


if __name__ == "__main__":
    main()
