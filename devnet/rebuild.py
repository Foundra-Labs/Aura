"""Rebuild and check the stateless V11 lab from the tagged sources."""
from pathlib import Path
import os
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "proof/independent"))
import verify as v

os.environ["ELAN_TOOLCHAIN"] = (root / "lean-toolchain").read_text().strip()
binary = "135befd369c4f5bf3982ee925ad478f9bf74dd426d09c0e00261b690012c9b2c"
proof = "2e6e50d3edabd48fae6ad234f8d5c176ef4f04f1032f2a26a7419a8d4566a255"
targets = ["Foundra.AuraLab.primaryExact", "Foundra.AuraLabReserve.possibleExact",
           "Foundra.AuraLabReserve.decideRowsExact"]
tools = Path(v.output(root, "lean", "--print-prefix")) / "bin"
with tempfile.TemporaryDirectory(prefix="aura-lab-") as tmp:
    work = Path(tmp)
    compiler = root / ".lake/packages/lean-svm"
    v.checkout(compiler, "lean-svm", "https://github.com/aeyakovenko/lean-svm.git", v.COMPILER)
    v.run(root, "lake", "--no-cache", "build", "Foundra.AuraLab")
    elf = work / "aura-v11-lab.so"
    v.run(root, "lake", "--no-cache", "exe", "lean-svm", "build",
          "Foundra.AuraLab", "Foundra.AuraLab.entrypoint", "-o", elf, "--certify")
    v.digest(elf, binary)
    v.digest(root / "build" / elf.name, binary)
    export = work / "lab.ndjson"
    with export.open("wb") as dest:
        v.run(root, "lake", "env", "leanexport", "Foundra.AuraLab", "--", *targets, stdout=dest)
    v.verify(work, tools, export, proof, targets)
