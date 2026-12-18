"""Reproduce the score-gated program, Lean proof export and local bank runs."""
import argparse
import gzip
import os
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'independent'))
import verify as v

ROOT = v.ROOT
ELF = '29f08e8129a9bee325d2eb7e6b73039dab7fb60e4da4a89c208f233041648d39'
DATA = '79081ba3886189d6d4b55ba8e03636c63b2218154ee702d1d1fe4f2a78b0912f'
PROOF = '8da28e7a51347b408d74cb9b83435c33f0cac20951f7c9a5e1a6a3da6dcaf45b'
TARGETS = ['Foundra.AuraScoreRule.' + name for name in """
yesIff noIff refundIff exactDecision Agreed.truth noWrongAward correctCandidatePays
tieRefund fallbackCredits correctCredits safeCredits
""".split()] + ['Foundra.AuraScoreMarket.' + name for name in """
candidateFrame Auth.attestAuthorized Auth.conflictingScore Auth.stickyConflict
Safety.honestPreserved Safety.scoresSafe Safety.decisionSafe Safety.finalizeSafe Safety.releaseSafe
Safety.oneAccount Safety.Wire.entry Safety.finalizedPrediction Safety.paidPrediction Safety.falseConsensus
""".split()]


def rebuild(work, proof):
    compiler = ROOT / '.lake/packages/lean-svm'
    v.checkout(compiler, 'lean-svm', 'https://github.com/aeyakovenko/lean-svm', v.COMPILER)
    v.run(ROOT, 'lake', '--no-cache', 'build', 'Foundra.AuraScoreWire')
    v.require(v.output(compiler, 'git', 'rev-parse', 'HEAD') == v.COMPILER, 'Wrong compiler revision')
    program = 'Foundra.AuraScoreMarket'
    elf = work / 'aura-score-market.so'
    v.run(ROOT, 'lake', '--no-cache', 'exe', 'lean-svm', 'build',
          program, program + '.entrypoint', '-o', elf, '--certify')
    v.digest(elf, ELF)
    with proof.open('wb') as dest:
        v.run(ROOT, 'lake', 'env', 'leanexport', 'Foundra.AuraScoreWire', '--', *TARGETS, stdout=dest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true', help='check the archived export without building')
    parser.add_argument('--experiment', action='store_true', help='repeat both payment orders in LiteSVM twice')
    args = parser.parse_args()
    os.environ.setdefault('LEAN_NUM_THREADS', '3')
    os.environ['ELAN_TOOLCHAIN'] = (ROOT / 'lean-toolchain').read_text().strip()
    tools = Path(v.output(ROOT, 'lean', '--print-prefix')) / 'bin'
    v.require(v.LEAN in v.output(ROOT, tools / 'lean', '--version'), 'Unexpected Lean version')
    v.digest(ROOT / 'build/aura-score-market.so', ELF)
    v.digest(HERE / 'score.json', DATA)
    with tempfile.TemporaryDirectory(prefix='aura-score-') as tmp:
        work = Path(tmp)
        proof = work / 'score.ndjson'
        if args.replay:
            with gzip.open(HERE / 'score.ndjson.gz', 'rb') as src, proof.open('wb') as dest:
                shutil.copyfileobj(src, dest)
        else:
            rebuild(work, proof)
        v.verify(work, tools, proof, PROOF, TARGETS)
        if args.experiment:
            for i in range(2):
                out = work / f'run-{i+1}.json'
                with out.open('wb') as dest:
                    v.run(ROOT, 'node', 'proof/score/score.mjs', stdout=dest)
                v.digest(out, DATA)
                v.require(out.read_bytes() == (HERE / 'score.json').read_bytes(), 'Ledger results changed')
            print('Reproduced 44 bank runs and 366 rejected transactions twice.')
    print('Score verification passed.')


if __name__ == '__main__':
    main()
