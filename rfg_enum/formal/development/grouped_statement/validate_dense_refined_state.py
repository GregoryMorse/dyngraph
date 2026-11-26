"""Validate the new representation proof evidence without claiming a final entry."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
PROFILE = ROOT/'dense_refined_state'
MODULES = ['DenseRefinedStateModels', 'DenseRefinedStatePackages', 'InspectDenseRefinedState']
PERMITTED = {'propext', 'Classical.choice', 'Quot.sound'}


def validate(compilation, audit):
    assert compilation['success'] is True
    assert compilation['modules'] == MODULES
    assert [row['module'] for row in compilation['checks']] == MODULES
    assert compilation['toolchain'].startswith('Lean (version 4.35.0-rc3,')
    limits = compilation['limits']
    assert 0 < int(limits['memory.max']) <= 8*1024**3
    assert limits['memory.swap.max'] == '0'
    assert 0 < int(limits['pids.max']) <= 64
    assert 0 < int(compilation['memory_peak']) <= int(limits['memory.max'])
    for row in compilation['checks']:
        assert row['exit_code'] == 0
        assert hashlib.sha256((ROOT/(row['module']+'.lean')).read_bytes()).hexdigest() == row['sha256']
    proofs = (ROOT/'DenseRefinedStatePackages.lean').read_text(encoding='utf-8')
    expected = ['ReducibleFlow.Statement.'+name for name in
        re.findall(r'(?m)^theorem (\w+)\b', proofs)]
    assert len(expected) == 21 and len(set(expected)) == 21
    assert audit['roots'] == expected
    assert audit['whole_paper_complete'] is False
    assert audit['permitted_axioms_only'] is True
    assert [row['name'] for row in audit['root_axioms']] == expected
    assert all(set(row['axioms']) <= PERMITTED for row in audit['root_axioms'])
    assert len(audit['declarations']) == len({row['name'] for row in audit['declarations']})
    forbidden = {'sorryAx', 'Lean.ofReduceBool'}
    assert not any(forbidden & set(row['dependencies']) for row in audit['declarations'])
    return {
        'source_compilation_and_dependency_audit_pass': True,
        'representation_theorem_roots': len(expected),
        'statement_data_declarations': len(audit['declarations']),
        'current_new_source_modules': MODULES,
        'memory_peak_bytes': int(compilation['memory_peak']),
        'full_recurrence_transport_proved': False,
        'independent_comparator_nanoda_replay': False,
        'whole_subject_size_improvement_measured': False,
        'registry_entry_complete': False,
        'release_root_migrated': False,
    }


if __name__ == '__main__':
    result = validate(json.loads((PROFILE/'COMPILATION.json').read_text(encoding='utf-8')),
        json.loads((PROFILE/'STATEMENT_DEPENDENCIES.json').read_text(encoding='utf-8')))
    (PROFILE/'VALIDATION.json').write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
    print(json.dumps(result, indent=2))
