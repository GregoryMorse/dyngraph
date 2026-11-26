"""Fail closed on unselected or unreviewed independent interface obligations."""
from pathlib import Path
import json
import re
import sys
root=Path(sys.argv[1]).resolve()
config=json.loads((root/'comparator.json').read_text())
ledger=json.loads((root/'CONSTRAINED_IMPLEMENTATIONS.json').read_text())
text=(root/'Challenge.lean').read_text(encoding='utf-8')
theorems={'ReducibleFlow.Formal.'+name for name in re.findall(r'(?m)^theorem ([\w.]+)\b',text)}
assert theorems == set(config['theorem_names']), 'Every Challenge theorem must be selected'
assert [row['name'] for row in ledger['implementations']] == config['definition_names']
for row in ledger['implementations']:
    assert row['selected_constraints'] and set(row['selected_constraints']) <= theorems, row['name']
    if row.get('Challenge_value_mode') == 'equationally_characterized':
        assert row.get('Challenge_has_a_concrete_value') is False
        assert row['mathematical_uniqueness'] and not row.get('order_deliberately_unspecified')
assert ledger.get('unconstrained_counting_functions',[]) == []
assert 'external_kernels' not in config, 'Only the trusted runner supplies its kernel'
assert len(text.splitlines())<=1000 and len(text.encode())<=100*1024
print(json.dumps({'selected_theorems':len(theorems),'reviewed_implementation_declarations':len(ledger['implementations']),
    'every_implementation_constraint_selected':True,'every_Challenge_theorem_selected':True,
    'semantic_and_kernel_checks_still_separate':True}))
