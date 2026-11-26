"""Reject stale, failed and overclaimed uniform-algorithm receipts."""
from pathlib import Path
import json
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
manifest = json.loads((root / 'uniform/BUILD_REPORT.json').read_text())
files = set(manifest['inputs']) | {'AuditUniform.lean', 'validate_uniform_receipts.py'}
baseline_files = ['ExpandedChallenge.lean', 'comparator.json', 'CONSTRAINED_IMPLEMENTATIONS.json']

def check(mutate=None):
    with tempfile.TemporaryDirectory(prefix='enum-uniform-receipts-') as directory:
        target = Path(directory)
        for name in files:
            shutil.copy2(root / name, target / name)
        (target / 'expanded').mkdir()
        for name in baseline_files:
            shutil.copy2(root / 'expanded' / name, target / 'expanded' / name)
        shutil.copytree(root / 'uniform', target / 'uniform')
        if mutate:
            mutate(target)
        done = subprocess.run([sys.executable, str(target / 'validate_uniform_receipts.py')],
                              capture_output=True, text=True, timeout=25)
        assert (done.returncode == 0) == (mutate is None), done.stdout + done.stderr

def edit_json(path, mutate):
    value = json.loads(path.read_text())
    mutate(value)
    path.write_text(json.dumps(value) + '\n')

check()
check(lambda p: (p / 'ProgramPackages.lean').write_bytes((p / 'ProgramPackages.lean').read_bytes() + b'\n'))
check(lambda p: edit_json(p / 'uniform/COMPARISON.json', lambda d: d.update(success=False)))
check(lambda p: edit_json(p / 'uniform/PROGRAM_VERIFICATION.json', lambda d: d['checks'][0].update(exit_code=1)))
check(lambda p: (p / 'uniform/UniformChallenge.lean').write_bytes((p / 'uniform/UniformChallenge.lean').read_bytes() + b'\n'))
check(lambda p: edit_json(p / 'uniform/comparator.json', lambda d: d['permitted_axioms'].append('sorryAx')))
check(lambda p: edit_json(p / 'uniform/DATA_HOLE_AUDIT.json', lambda d: d.update(no_computational_holes=False)))
check(lambda p: edit_json(p / 'uniform/BUILD_REPORT.json', lambda d: d.update(whole_paper_complete=True)))
check(lambda p: (p / 'expanded/ExpandedChallenge.lean').write_bytes((p / 'expanded/ExpandedChallenge.lean').read_bytes() + b'\n'))
print('PASS: valid evidence accepted; eight stale/failing/overclaiming mutations rejected.')
