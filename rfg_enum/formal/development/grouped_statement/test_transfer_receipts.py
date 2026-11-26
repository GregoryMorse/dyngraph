"""Reject stale, failing, weakened-kernel and overclaiming transfer evidence."""
from pathlib import Path
import argparse
import json
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--formal', type=Path, required=True)
args = parser.parse_args()
files = ['ProfileModels.lean', 'ProfilePackages.lean', 'ProfileEngine.lean',
    'ProfileEngineCorrectness.lean', 'ProfileEnginePublication.lean',
    'OrbitModels.lean', 'OrbitPackages.lean', 'EndpointModels.lean', 'EndpointPackages.lean',
    'TransferModels.lean', 'TransferPackages.lean', 'AuditTransfer.lean', 'InspectTransfer.lean',
    'build_transfer_fragment.py', 'transfer_statement_dependencies.json',
    'verify_transfer.py', 'validate_transfer_receipts.py']


def check(mutate=None):
    with tempfile.TemporaryDirectory(prefix='enum-transfer-receipts-') as directory:
        target = Path(directory)
        for name in files:
            shutil.copy2(root / name, target / name)
        shutil.copytree(root / 'transfer', target / 'transfer')
        if mutate:
            mutate(target)
        done = subprocess.run([sys.executable, str(target / 'validate_transfer_receipts.py'),
                               '--formal', str(args.formal)], capture_output=True, text=True, timeout=25)
        assert (done.returncode == 0) == (mutate is None), done.stdout + done.stderr


def edit(path, mutate):
    data = json.loads(path.read_text(encoding='utf-8'))
    mutate(data)
    path.write_text(json.dumps(data) + '\n', encoding='utf-8')


check()
check(lambda p: (p / 'TransferModels.lean').write_bytes((p / 'TransferModels.lean').read_bytes() + b'\n'))
check(lambda p: edit(p / 'transfer/COMPARISON.json', lambda d: d.update(success=False)))
check(lambda p: edit(p / 'transfer/COMPARISON.json', lambda d: d['commands'][0].update(exit_code=1)))
check(lambda p: (p / 'transfer/TransferChallenge.lean').write_bytes((p / 'transfer/TransferChallenge.lean').read_bytes() + b'\n'))
check(lambda p: edit(p / 'transfer/comparator.json', lambda d: d['permitted_axioms'].append('sorryAx')))
check(lambda p: edit(p / 'transfer/CONSTRAINED_IMPLEMENTATIONS.json', lambda d: d.pop(next(iter(d)))))
check(lambda p: edit(p / 'transfer/BUILD_REPORT.json', lambda d: d.update(whole_paper_complete=True)))
check(lambda p: edit(p / 'transfer/DATA_HOLE_AUDIT.json', lambda d: d.update(no_computational_holes=False)))
check(lambda p: edit(p / 'transfer/DATA_HOLE_AUDIT.json', lambda d: d.update(algorithm_no_count_or_choice_oracles=False)))
check(lambda p: edit(p / 'transfer/COMPARISON.json', lambda d: d['protected_comparator'].update(external_kernels={})))
check(lambda p: (p / 'verify_transfer.py').write_bytes((p / 'verify_transfer.py').read_bytes() + b'\n'))
check(lambda p: (p / 'transfer/KERNEL_REPLAY.txt').write_text('No kernel acceptance evidence.\n', encoding='utf-8'))
print('PASS: valid evidence accepted; twelve stale/failing/oracle/kernel/overclaiming mutations rejected.')
