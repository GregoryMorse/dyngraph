"""Reject stale or misleading expanded-fragment receipts without Lean rebuilds."""
from pathlib import Path
import json
import shutil
import subprocess
import sys
import tempfile

root=Path(__file__).resolve().parent
manifest=json.loads((root/'expanded/BUILD_REPORT.json').read_text())
files=set(manifest['inputs']) | {'CountingPackages.lean','MathlibAdapter.lean','AuditExpanded.lean',
    'validate_expanded_receipts.py'}
def check(mutate=None):
    with tempfile.TemporaryDirectory(prefix='enum-expanded-receipts-') as directory:
        target=Path(directory)
        for name in files:
            shutil.copy2(root/name,target/name)
        shutil.copytree(root/'expanded',target/'expanded')
        if mutate:
            mutate(target)
        done=subprocess.run([sys.executable,str(target/'validate_expanded_receipts.py')],
            capture_output=True,text=True,timeout=25)
        assert (done.returncode==0)==(mutate is None),done.stdout+done.stderr
def edit_json(path,mutate):
    value=json.loads(path.read_text())
    mutate(value)
    path.write_text(json.dumps(value)+'\n')
check()
check(lambda p:(p/'TerminalPackages.lean').write_bytes((p/'TerminalPackages.lean').read_bytes()+b'\n'))
check(lambda p:edit_json(p/'expanded/COMPARISON.json',lambda d:d.update(success=False)))
check(lambda p:edit_json(p/'expanded/VERIFICATION.json',lambda d:d['checks'][0].update(exit_code=1)))
check(lambda p:(p/'expanded/ExpandedChallenge.lean').write_bytes((p/'expanded/ExpandedChallenge.lean').read_bytes()+b'\n'))
check(lambda p:edit_json(p/'expanded/comparator.json',lambda d:d['permitted_axioms'].append('sorryAx')))
check(lambda p:edit_json(p/'expanded/DATA_HOLE_AUDIT.json',lambda d:d.update(no_computational_holes=False)))
check(lambda p:edit_json(p/'expanded/CONSTRAINED_IMPLEMENTATIONS.json',lambda d:d.pop(next(iter(d)))))
check(lambda p:edit_json(p/'expanded/BUILD_REPORT.json',lambda d:d.update(whole_paper_complete=True)))
print('PASS: valid evidence accepted; eight stale/failing/overclaiming mutations rejected.')
