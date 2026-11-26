"""Validate the retained partial-interface receipts, not whole-paper readiness."""
from pathlib import Path
import hashlib
import json
import re

root=Path(__file__).resolve().parent
fragment=root/'recognition' if (root/'recognition').exists() else root/'recognizer-fragment'
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def read(name):
    return json.loads((fragment/name).read_text(encoding='utf-8'))
claim=(fragment/'Challenge.lean').read_text(encoding='utf-8')
solution=(fragment/'Solution.lean').read_text(encoding='utf-8')
config=read('comparator.json')
comparison=read('COMPARISON.json')
verification=read('VERIFICATION.json')
audit=read('DATA_HOLE_AUDIT.json')
summary=read('FRAGMENT_REPORT.json')
constraints=read('CONSTRAINED_IMPLEMENTATIONS.json')
assert len(claim.splitlines())<=1000 and len((fragment/'Challenge.lean').read_bytes())<=102400
assert re.findall(r'(?m)^(?:(?:public|meta) )*import (?:all )?(\S+)',claim)==['Init.Data.Rat.Lemmas','Init.Data.List.Sort.Basic']
assert 'ElectionOriginalBlockFiniteState' not in claim and 'electionSPExecutableNetworkState' not in claim
assert not re.search(r'\bsorry\b|sorryAx|Lean\.ofReduceBool|native_decide',solution)
assert config['theorem_names']==summary['selected_theorems']
assert len(config['theorem_names'])==len(set(config['theorem_names']))
assert set(config['permitted_axioms'])=={'propext','Quot.sound','Classical.choice'}
assert set(config)=={'challenge_module','solution_module','theorem_names','definition_names','permitted_axioms'}
assert config['definition_names']==[row['name'] for row in constraints['implementations']]
assert all(set(row['selected_constraints'])<=set(config['theorem_names']) for row in constraints['implementations'])
assert comparison['success'] and all(c['exit_code']==0 for c in comparison['commands'])
assert verification['exit_code']==0 and all(c['exit_code']==0 for c in verification['commands'])
assert '4.35.0-rc3' in verification['compiler']
assert '470d5ce1400764999581fd26d5d72b00d990b0f4' in verification['compiler']
assert comparison['cli_source_sha256']=='55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b'
for name,expected in comparison['sources'].items():
    assert digest(fragment/name)==expected,name
for name,expected in verification['source_sha256'].items():
    path=fragment/name
    assert digest(path)==expected,name
assert digest(fragment/'Challenge.lean')==summary['challenge_sha256']
assert audit['no_computational_holes']
for report in (verification,comparison):
    assert report['limits']['memory.max']!='max' and int(report['limits']['memory.max'])<=8*1024**3
    assert report['limits']['memory.swap.max']=='0'
    assert not report['whole_paper_interface_complete']
replay=(fragment/'KERNEL_REPLAY.txt').read_text()
assert all(s in replay for s in ('nanoda kernel accepts the solution','Lean default kernel accepts the solution','Your solution is okay!'))
axioms=(fragment/'SOLUTION_AXIOMS.txt').read_text()
assert 'sorryAx' not in axioms and 'Classical.choice' in axioms
assert not summary['whole_paper_interface_complete']
print('PASS: exact partial-recognition sources, all equations selected, no data holes, Comparator/default kernel/NanoDa receipts.')
print('Whole-paper independent interface remains OPEN; no submission readiness inferred.')
