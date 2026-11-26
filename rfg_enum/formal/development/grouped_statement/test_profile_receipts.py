"""Reject stale, failing and overclaiming profile-interface evidence."""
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
    'ProfileEngineCorrectness.lean', 'ProfileEnginePublication.lean', 'AuditProfile.lean',
    'build_profile_fragment.py', 'profile_statement_dependencies.json', 'validate_profile_receipts.py']

def check(mutate=None):
    with tempfile.TemporaryDirectory(prefix='enum-profile-receipts-') as directory:
        target = Path(directory)
        for name in files:
            shutil.copy2(root / name, target / name)
        shutil.copytree(root / 'profiles', target / 'profiles')
        if mutate:
            mutate(target)
        done = subprocess.run([sys.executable, str(target / 'validate_profile_receipts.py'),
                               '--formal', str(args.formal)], capture_output=True, text=True, timeout=25)
        assert (done.returncode == 0) == (mutate is None), done.stdout + done.stderr

def edit(path, mutate):
    data = json.loads(path.read_text(encoding='utf-8'))
    mutate(data)
    path.write_text(json.dumps(data) + '\n', encoding='utf-8')

check()
check(lambda p: (p / 'ProfileEngineCorrectness.lean').write_bytes((p / 'ProfileEngineCorrectness.lean').read_bytes() + b'\n'))
check(lambda p: edit(p / 'profiles/COMPARISON.json', lambda d: d.update(success=False)))
check(lambda p: edit(p / 'profiles/COMPARISON.json', lambda d: d['commands'][0].update(exit_code=1)))
check(lambda p: (p / 'profiles/ProfileChallenge.lean').write_bytes((p / 'profiles/ProfileChallenge.lean').read_bytes() + b'\n'))
check(lambda p: edit(p / 'profiles/comparator.json', lambda d: d['permitted_axioms'].append('sorryAx')))
check(lambda p: edit(p / 'profiles/CONSTRAINED_IMPLEMENTATIONS.json', lambda d: d.pop(next(iter(d)))))
check(lambda p: edit(p / 'profiles/BUILD_REPORT.json', lambda d: d.update(whole_paper_complete=True)))
check(lambda p: edit(p / 'profiles/DATA_HOLE_AUDIT.json', lambda d: d.update(no_computational_holes=False)))
print('PASS: valid evidence accepted; eight stale/failing/overclaiming mutations rejected.')
