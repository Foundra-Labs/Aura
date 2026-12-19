"""Reproduce the V11 settlement program, Lean proof export and local bank runs."""
import argparse
import gzip
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(1, str(HERE.parent / 'independent'))
import verify as v
import fixture

ROOT = v.ROOT
ELF = '3da7d517dcdc322da1b84c661df58311bad3c5b556e02ca0f5fdd9a0a9c05a33'
PRIOR = '84c6c15e1a99e88052469beb51e0a614256eda7445d597cd85466bd0013e3877'
EARNED = '018b1804966eb92354e6360310221933ebdeddae08c01b4d3fb63fc9b996a4d6'
DATA = 'c99583e5693c7d48460a0075d8c2f064e16159e2d5c1206e0223114ac553ab71'
WITNESS = 'acb7ac539a0926144ff6dec0d5fa0bb173054d0fce9808b4a68aece9a1ebc1c0'
SIGNED = '553fdcf8b57ed8e47fb74ec866f547efc135245a6a0196af6eff09ee928a67e1'
AUDIT = '6cf9206b99a43dcd8dfeccd0de500b43655d53a7538d07ae8af1f35cdfc313a2'
GRID = 'f54fcec5912f14c88bd5fc041eabb31ffee4c6f04c3bebc656c60c156da32b2b'
RESERVES = 'a14a16362d732fe21fab5692720bf91df3fefa6d4a486f0ea6704d2de9adacc1'
PROOF = 'bd2009ef1a70359366593f95ac97c9f2ca837027c261a6cd104433735c7e359b'
TARGETS = [
    'Foundra.AuraFive.Boundary.coversFive',
    'Foundra.AuraFive.Boundary.fiveSafe',
    'Foundra.AuraFive.Boundary.finalizeFive',
    'Foundra.AuraFive.Boundary.releaseFive',
    'Foundra.AuraFive.Boundary.mustWait',
    'Foundra.AuraFive.Boundary.fiveAgreeHold',
    'Foundra.AuraFive.Boundary.wrongRequiresSix',
    'Foundra.AuraFive.Boundary.extension',
    'Foundra.AuraFive.Boundary.deferredIff',
    'Foundra.AuraFive.Boundary.newlyDecided',
    'Foundra.AuraFive.Boundary.sharedExample',
    'Foundra.AuraFive.Boundary.mixedExample',
    'Foundra.AuraFive.Boundary.elevenThenTwelve',
    'Foundra.AuraFive.feasibleExact',
    'Foundra.AuraFive.guardStep',
    'Foundra.AuraFive.guardIff',
    'Foundra.AuraFive.guardReject',
    'Foundra.AuraFive.Model.correct',
    'Foundra.AuraFive.Model.scopeIff',
    'Foundra.AuraFive.Model.compatibleIff',
    'Foundra.AuraFive.Model.permittedCompatible',
    'Foundra.AuraFive.Model.pairedCorrect',
    'Foundra.AuraFive.Model.candidates',
    'Foundra.AuraFive.Model.resolvedOutcome',
    'Foundra.AuraFive.Model.acceptedIff',
    'Foundra.AuraFive.Model.auditIff',
    'Foundra.AuraFive.Model.sharedBlocked',
    'Foundra.AuraFive.Model.twoGroupsBlocked',
    'Foundra.AuraFive.Model.distributedSupport',
    'Foundra.AuraFive.Payment.sameRows',
    'Foundra.AuraFive.Payment.emptyDelivery',
    'Foundra.AuraFive.Payment.bothOrders',
    'Foundra.AuraFive.Reserve.unique',
    'Foundra.AuraFive.Reserve.safe',
    'Foundra.AuraFive.Reserve.sufficient',
    'Foundra.AuraFive.Reserve.ambiguity',
    'Foundra.AuraFive.Reserve.impossible',
    'Foundra.AuraFive.Reserve.solvableIff',
    'Foundra.AuraFive.Reserve.fullReports',
    'Foundra.AuraFive.Reserve.fiveOnly',
    'Foundra.AuraFive.Reserve.early',
    'Foundra.AuraFive.Reserve.earlySufficient',
    'Foundra.AuraFive.Reserve.tenAmbiguous',
    'Foundra.AuraFive.Reserve.earlyIff',
    'Foundra.AuraFive.Reserve.targetExamples',
    'Foundra.AuraFive.Sequence.bothOrders',
    'Foundra.AuraFive.Settlement.Covered.compatible',
    'Foundra.AuraFive.Settlement.approved',
    'Foundra.AuraFive.Settlement.rejectFinalize',
    'Foundra.AuraFive.Settlement.rejectRelease',
    'Foundra.AuraFive.Settlement.finalizeCorrect',
    'Foundra.AuraFive.Settlement.releaseCorrect',
    'Foundra.AuraFive.Settlement.exactPayment',
    'Foundra.AuraFive.Settlement.rejectFreeze',
    'Foundra.AuraFive.Settlement.freezeIff',
    'Foundra.AuraFive.Settlement.freezeCorrect',
    'Foundra.AuraFive.Settlement.outsideModel',
    'Foundra.AuraFive.Wire.inspectStep',
    'Foundra.AuraFive.Wire.finalizeEntry',
    'Foundra.AuraFive.Wire.releaseEntry',
    'Foundra.AuraFive.Wire.finalizeEq',
    'Foundra.AuraFive.Wire.releaseEq',
    'Foundra.AuraFive.Wire.finalizeIff',
    'Foundra.AuraFive.Wire.releaseIff',
    'Foundra.AuraFive.Wire.submitEntry',
    'Foundra.AuraFive.Wire.admitEntry',
    'Foundra.AuraFive.Wire.freezeEntry',
    'Foundra.AuraFive.Witness.funded',
    'Foundra.AuraFive.Witness.distinct',
    'Foundra.AuraFive.Witness.allPosted',
    'Foundra.AuraFive.Witness.normalized',
    'Foundra.AuraFive.Witness.late',
    'Foundra.AuraFive.Witness.audit',
    'Foundra.AuraFive.Witness.beforeLate',
    'Foundra.AuraFive.Witness.applicable',
    'Foundra.AuraFive.Witness.afterLate',
    'Foundra.AuraFive.Witness.falseReports',
    'Foundra.AuraFive.Witness.actualCredits',
    'Foundra.AuraProvenance.Submission.signedEntry',
    'Foundra.AuraProvenance.Submission.guarded',
    'Foundra.AuraProvenance.Message.exactDigest',
    'Foundra.AuraProvenance.Admission.admitIff',
    'Foundra.AuraProvenance.Admission.priorClaims',
    'Foundra.AuraProvenanceEarned.fourSeatCost',
    'Foundra.AuraProvenanceJournal.Proof.rejectCrossRole',
    'Foundra.AuraProvenanceJournal.Proof.rejectDuplicateHead',
    'Foundra.AuraProvenanceJournal.Proof.rejectDuplicateSample',
    'Foundra.AuraProvenanceTouch.verifiedBoth',
    'Foundra.AuraProvenance.Audit.approveIff',
    'Foundra.AuraProvenance.Audit.allExposed',
    'Foundra.AuraProvenanceIndependence.noPhysicalTest',
    'Foundra.AuraProvenanceIndependence.falseCertificate',
    'Foundra.AuraEarned.earnedInfluence',
    'Foundra.AuraObserveMarket.Sequence.bothOrders',
    'Foundra.AuraObserveLimit.solvableIff',
]


def rebuild(work, proof):
    compiler = ROOT / '.lake/packages/lean-svm'
    v.checkout(compiler, 'lean-svm', 'https://github.com/aeyakovenko/lean-svm.git', v.COMPILER)
    v.run(ROOT, 'lake', '--no-cache', 'build', 'Foundra.AuraFiveCheck')
    v.require(v.output(compiler, 'git', 'rev-parse', 'HEAD') == v.COMPILER, 'Wrong compiler revision')
    for program, name, expected in [('Foundra.AuraFive', 'five', ELF),
                                    ('Foundra.AuraEnforce', 'enforce', PRIOR),
                                    ('Foundra.AuraEarned', 'earned', EARNED)]:
        elf = work / f'aura-{name}.so'
        v.run(ROOT, 'lake', '--no-cache', 'exe', 'lean-svm', 'build',
              program, program + '.entrypoint', '-o', elf, '--certify')
        v.digest(elf, expected)
    with proof.open('wb') as dest:
        v.run(ROOT, 'lake', 'env', 'leanexport', 'Foundra.AuraFiveCheck', '--', *TARGETS, stdout=dest)


def exercise(work, name, tool, expected, *args):
    result = work / name
    with result.open('wb') as dest:
        v.run(ROOT, 'node', HERE / tool, *args, stdout=dest)
    v.digest(result, expected)
    v.require(result.read_bytes() == (HERE / name).read_bytes(), f'Unexpected {name} content')
    return json.loads(result.read_bytes())


def check_cases(audit):
    """Connect the Lean examples to signed inputs and the two actual program runs."""
    bank = json.loads((HERE / 'bank.json').read_bytes())
    grid = json.loads((HERE / 'grid.json').read_bytes())
    receipts = json.loads((HERE / 'receipts.json').read_bytes())
    indexes = audit['commonFrameSeats']
    v.require(indexes == [0,1,4,5,6], 'Common source seats changed')
    v.require((bank['v10ElfSha256'], bank['elfSha256'], bank['earnedElfSha256']) ==
              (PRIOR, ELF, EARNED), 'ELF identity mismatch')
    def code(score):
        if score is None:
            return 0
        return 2 if score[0] > score[1] else 3 if score[0] < score[1] else 6
    for name, key, vector, result in [
            ('late', 'afterLate', [3,2,2,3,2,2,3,2,2], 2),
            ('shared-source', 'v10Failure', [3,3,2,2,3,3,3,2,0], 1),
            ('five-four', 'fullSplit', [3,3,2,2,3,3,3,2,2], 1),
            ('mixed', 'mixedFive', [2,3,6,2,3,6,2,2,3], 2),
            ('two-groups', 'twoGroups', [3,3,3,3,3,3,2,2,2], 1),
            ('outside-model', 'outsideSix', [3,3,2,3,3,2,3,3,2], 3)]:
        example = grid['examples'][key]
        case = bank['results'][name]
        scores = []
        for i, vote in enumerate(vector):
            if not vote:
                scores.append(None)
                continue
            row = receipts['rows'][i]
            if name in ('shared-source', 'five-four') and i in indexes:
                row = receipts['shared'][indexes.index(i)]
            elif code(row['raw']['score']) != vote:
                row = receipts['other'][i][str(vote)]
            scores.append(row['raw']['score'])
        v.require(scores == case['scores'] and [code(s) for s in scores] ==
                  vector == case['votes'] == example['rows'] and
                  case['status'] == result == (example['v11']['result'] or 1),
                  f'Unexpected audit scenario {name}')
        if name in bank['controls']:
            prior = bank['controls'][name]
            v.require(prior['status'] == (example['v10']['result'] or 1)
                      and prior['scores'] == scores, f'Unexpected V10 result {name}')
    for name, prior in bank['controls'].items():
        case = bank['results'][name]
        v.require(all(case[k] == prior[k] for k in ('reviewEventSha256', 'journalSha256',
                  'marketSha256', 'world', 'scores', 'start')), f'Unmatched comparison {name}')
    print('Matched six Lean examples to signed disclosures and simulation results, plus five V10 controls.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true', help='use the archived proof without rebuilding')
    parser.add_argument('--experiment', action='store_true', help='repeat both payment orders in LiteSVM twice')
    args = parser.parse_args()
    os.environ.setdefault('LEAN_NUM_THREADS', '3')
    os.environ['ELAN_TOOLCHAIN'] = (ROOT / 'lean-toolchain').read_text().strip()
    tools = Path(v.output(ROOT, 'lean', '--print-prefix')) / 'bin'
    v.require(v.LEAN in v.output(ROOT, tools / 'lean', '--version'), 'Unexpected Lean version')
    v.digest(ROOT / 'build/aura-five.so', ELF)
    v.digest(ROOT / 'build/aura-enforce.so', PRIOR)
    v.digest(ROOT / 'build/aura-earned.so', EARNED)
    for item, expected in [('bank', DATA), ('witness', WITNESS), ('audit', AUDIT), ('receipts', SIGNED), ('grid', GRID),
                           ('reserve', RESERVES)]:
        v.digest(HERE / (item + '.json'), expected)
    source = (ROOT / 'Foundra/AuraFiveWitness.lean').read_text()
    for extract in [fixture.definition, fixture.roster]:
        v.require(source.count(extract(HERE / 'witness.json')) == 1, 'Lean fixture differs from bank snapshot')
    with tempfile.TemporaryDirectory(prefix='aura-five-') as tmp:
        work = Path(tmp)
        proof = work / 'five.ndjson'
        if args.replay:
            with gzip.open(HERE / 'five.ndjson.gz', 'rb') as src, proof.open('wb') as dest:
                shutil.copyfileobj(src, dest)
        else:
            rebuild(work, proof)
        v.verify(work, tools, proof, PROOF, TARGETS)
        audit = exercise(work, 'audit.json', 'receipts.mjs', AUDIT, '--witness', HERE / 'witness.json')
        check_cases(audit)
        grid = exercise(work, 'grid.json', 'grid.mjs', GRID)
        print('Checked', grid['grids'], 'simulator grids and', grid['v11']['compatibleWorlds'], 'compatible worlds.')
        reserve = exercise(work, 'reserve.json', 'reserve.mjs', RESERVES)
        counts = reserve['totals']
        print('Checked', counts['views'], 'reserve views and', counts['coveredWorlds'],
              'compatible worlds with', counts['wrongDecisions'], 'incorrect decisions.')
        print('Verified', audit['enrollments'], 'enrollments,', audit['observationReceipts'],
              'observations and', audit['compactEndorsements'], 'P-256 endorsements.')
        if args.experiment:
            for _ in range(2):
                results = exercise(work, 'bank.json', 'bank.mjs', DATA)
            exercise(work, 'witness.json', 'bank.mjs', WITNESS, '--witness')
            print('Reproduced', results['banks'], 'bank runs and',
                  sum(results['rejected'].values()), 'rejected transactions twice.')
    print('V11 verification passed.')


if __name__ == '__main__':
    main()
