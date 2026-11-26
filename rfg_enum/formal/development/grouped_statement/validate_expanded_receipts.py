"""Check exact partial-statement evidence without asserting whole-paper closure."""
from pathlib import Path
import hashlib
import json
import re

root=Path(__file__).resolve().parent
fragment=root/'expanded'
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def load(path):
    return json.loads(path.read_text(encoding='utf-8'))
build=load(fragment/'BUILD_REPORT.json')
config=load(fragment/'comparator.json')
comparison=load(fragment/'COMPARISON.json')
verification=load(fragment/'VERIFICATION.json')
extensions=load(fragment/'EXTENSION_VERIFICATION.json')
fans=load(fragment/'FAN_VERIFICATION.json')
data=load(fragment/'DATA_HOLE_AUDIT.json')
audit=load(fragment/'DATA_AUDIT_VERIFICATION.json')
claim=(fragment/'ExpandedChallenge.lean').read_bytes()
assert not build['whole_paper_complete'] and not comparison['whole_paper_interface_complete']
assert len(claim.splitlines())==build['lines']<=1000
assert len(claim)==build['bytes']<=102400
assert hashlib.sha256(claim).hexdigest()==build['sha256']
assert re.findall(r'(?m)^public import (\S+)',claim.decode())==[
    'Mathlib.SetTheory.Cardinal.Finite','Mathlib.Data.Nat.Choose.Sum']
assert len(config['theorem_names'])==build['packages']+build['supporting_theorems']==32
assert build['packages']==13 and build['supporting_theorems']==19
assert len(set(config['theorem_names']))==32
assert set(config['permitted_axioms'])=={'propext','Quot.sound','Classical.choice'}
constraints=load(fragment/'CONSTRAINED_IMPLEMENTATIONS.json')
assert set(config['definition_names'])==set(constraints) and len(constraints)==7
assert all(set(names)<=set(config['theorem_names']) and names for names in constraints.values())
for report in [comparison,verification,extensions,fans]:
    assert report['success']
    assert report['limits']['memory.max']!='max' and int(report['limits']['memory.max'])<=8*1024**3
    assert report['limits']['memory.swap.max']=='0'
assert all(row['exit_code']==0 for row in comparison['commands'])
for report in [extensions,fans]:
    for row in report['checks']:
        assert row['exit_code']==0
        assert digest(root/(row['module']+'.lean'))==row['sha256']
for row in verification['checks']:
    assert row['exit_code']==0
    assert digest(fragment/(row['module']+'.lean'))==row['source_sha256']
for name,sha in comparison['sources'].items():
    mapped={'ExpandedChallenge.lean':fragment/'ExpandedChallenge.lean',
            'ExpandedSolution.lean':fragment/'ExpandedSolution.lean',
            'expanded-comparator.json':fragment/'comparator.json'}
    assert digest(mapped.get(name,root/name))==sha,name
for name,sha in build['inputs'].items():
    assert digest(root/name)==sha,name
assert comparison['cli_source_sha256']=='55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b'
assert data['no_computational_holes'] and audit['exit_code']==0
assert any(n.endswith('.fanBlockMass') for n in data['checked_definitions'])
for name,sha in audit['sources'].items():
    assert digest(fragment/name if name=='ExpandedChallenge.lean' else root/name)==sha,name
replay=(fragment/'KERNEL_REPLAY.txt').read_text(encoding='utf-8')
for marker in ['nanoda kernel accepts the solution','Lean default kernel accepts the solution','Your solution is okay!']:
    assert marker in replay
for name in ['PopulationSums','WeightedPackages','ProtectedPackages','GeometryPackages','UEEPackages','TerminalPackages']:
    proof=(root/(name+'.lean')).read_text(encoding='utf-8')
    assert not re.search(r'\bsorry\b|sorryAx|Lean\.ofReduceBool|native_decide',proof),name
print('PASS: 13 hash-bound mathematical packages, 19 helpers and seven fully constrained representation definitions.')
print('Exact Comparator, Lean and NanoDa PASS. Whole-paper independent-interface closure remains OPEN.')
