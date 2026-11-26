"""Small rejection controls for the retained exact-fragment receipts."""
from pathlib import Path
import json
import shutil
import subprocess
import sys
import tempfile

root=Path(__file__).resolve().parent
files=['CountingModels.lean','CountingPackages.lean','MathlibAdapter.lean',
       'GraphDefinitions.lean.txt','AuditGrouped.lean','validate_grouped_receipts.py']
def check(mutate=None):
    with tempfile.TemporaryDirectory(prefix='enum-grouped-receipts-') as temporary:
        target=Path(temporary)
        for name in files:
            shutil.copy2(root/name,target/name)
        shutil.copytree(root/'grouped',target/'grouped')
        if mutate:
            mutate(target)
        done=subprocess.run([sys.executable,str(target/'validate_grouped_receipts.py')],
                            capture_output=True,text=True,timeout=25)
        assert (done.returncode==0)==(mutate is None),done.stdout+done.stderr
def edit_json(path,mutate):
    data=json.loads(path.read_text())
    mutate(data)
    path.write_text(json.dumps(data)+'\n')
check()
check(lambda p:(p/'CountingPackages.lean').write_bytes((p/'CountingPackages.lean').read_bytes()+b'\n'))
check(lambda p:edit_json(p/'grouped/COMPARISON.json',lambda d:d.update(success=False)))
check(lambda p:edit_json(p/'grouped/VERIFICATION.json',lambda d:d['checks'][0].update(exit_code=1)))
check(lambda p:(p/'grouped/GroupedChallenge.lean').write_bytes((p/'grouped/GroupedChallenge.lean').read_bytes().replace(b'public import Mathlib.SetTheory.Cardinal.Finite',b'public import Solution')))
check(lambda p:edit_json(p/'grouped/comparator.json',lambda d:d['permitted_axioms'].append('sorryAx')))
check(lambda p:edit_json(p/'grouped/DATA_HOLE_AUDIT.json',lambda d:d.update(no_computational_holes=False)))
print('PASS: valid receipt set accepted; stale proof, failed comparison/compiler, hidden import, extra axiom and data-hole reports rejected.')
