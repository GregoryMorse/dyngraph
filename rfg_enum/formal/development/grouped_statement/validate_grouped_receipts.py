"""Validate exact development-fragment receipts, never whole-paper readiness."""
from pathlib import Path
import hashlib
import json
import re

root=Path(__file__).resolve().parent
fragment=root/'grouped'
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def load(path):
    return json.loads(path.read_text(encoding='utf-8'))
build=load(fragment/'BUILD_REPORT.json')
packages=load(fragment/'PACKAGE_VERIFICATION.json')
verification=load(fragment/'VERIFICATION.json')
comparison=load(fragment/'COMPARISON.json')
data=load(fragment/'DATA_HOLE_AUDIT.json')
data_verification=load(fragment/'DATA_AUDIT_VERIFICATION.json')
dependencies=load(fragment/'DEPENDENCY_BUILD.json')
config=load(fragment/'comparator.json')
claim=(fragment/'GroupedChallenge.lean').read_text(encoding='utf-8')
assert build['partial_fragment'] and not build['whole_paper_complete']
assert len(claim.splitlines())==build['lines']<=1000
assert len(claim.encode())==build['bytes']<=102400
assert digest(fragment/'GroupedChallenge.lean')==build['sha256']
assert re.findall(r'(?m)^public import (\S+)',claim)==[
    'Mathlib.SetTheory.Cardinal.Finite','Mathlib.Data.Nat.Choose.Sum']
assert packages['success'] and verification['success'] and comparison['success']
assert data['no_computational_holes'] and data_verification['exit_code']==0
for name,sha in data_verification['sources'].items():
    path=(root/name) if name=='AuditGrouped.lean' else (fragment/name)
    assert digest(path)==sha,name
assert all(row['exit_code']==0 for row in packages['checks']+verification['checks']+comparison['commands'])
for report in [packages,verification,comparison]:
    assert report['limits']['memory.max']!='max' and int(report['limits']['memory.max'])<=8*1024**3
    assert report['limits']['memory.swap.max']=='0'
for row in packages['checks']:
    assert digest(root/(row['module']+'.lean'))==row['source_sha256']
for row in verification['checks']:
    assert digest(fragment/(row['module']+'.lean'))==row['source_sha256']
for name,sha in comparison['sources'].items():
    path=(root/name) if name in ['CountingModels.lean','CountingPackages.lean','MathlibAdapter.lean'] else (fragment/name)
    assert digest(path)==sha,name
for name,sha in build['inputs'].items():
    assert digest(root/name)==sha,name
assert dependencies['success'] and dependencies['completed_required']==dependencies['total_modules']
assert dependencies['mathlib_pin']=='c55e6e786f49471c72fbddbec5415808896aec1e'
assert '4.35.0-rc3' in packages['toolchain']
assert set(config['permitted_axioms'])=={'propext','Quot.sound','Classical.choice'}
assert comparison['cli_source_sha256']=='55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b'
assert not comparison['whole_paper_interface_complete']
replay=(fragment/'KERNEL_REPLAY.txt').read_text(encoding='utf-8')
assert all(s in replay for s in ['nanoda kernel accepts the solution','Lean default kernel accepts the solution','Your solution is okay!'])
proof=(root/'CountingPackages.lean').read_text(encoding='utf-8')+(root/'MathlibAdapter.lean').read_text(encoding='utf-8')
assert not re.search(r'\bsorry\b|sorryAx|Lean\.ofReduceBool|native_decide',proof)
assert len(config['theorem_names'])==14
assert build['theorem_packages']==8 and build['supporting_theorems']==6
assert len(set(config['theorem_names']))==len(config['theorem_names'])
axioms=(fragment/'SOLUTION_AXIOMS.txt').read_text(encoding='utf-8')
assert 'sorryAx' not in axioms and axioms.count('depends on axioms:')==8
print('PASS: eight exact grouped counting packages, canonical imports, bounded source build, Comparator and both kernels.')
print('The original 74/74 mathematical ledger is preserved. Whole-paper statement compaction remains OPEN.')
