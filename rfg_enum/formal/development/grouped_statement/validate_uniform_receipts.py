"""Check exact uniform-algorithm evidence; do not assert whole-paper closure."""
from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).resolve().parent
fragment = root / 'uniform'

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def load(path):
    return json.loads(path.read_text(encoding='utf-8'))

build = load(fragment / 'BUILD_REPORT.json')
config = load(fragment / 'comparator.json')
comparison = load(fragment / 'COMPARISON.json')
extension = load(fragment / 'PROGRAM_VERIFICATION.json')
data = load(fragment / 'DATA_HOLE_AUDIT.json')
audit = load(fragment / 'DATA_AUDIT_VERIFICATION.json')
claim = (fragment / 'UniformChallenge.lean').read_bytes()
assert not build['whole_paper_complete'] and not comparison['whole_paper_complete']
assert build['scalar_recurrence_replaced_by_explicit_uniform_program']
assert len(claim.splitlines()) == build['lines'] <= 1000
assert len(claim) == build['bytes'] <= 102400
assert hashlib.sha256(claim).hexdigest() == build['sha256']
assert digest(root / 'expanded/ExpandedChallenge.lean') == build['baseline_sha256']
assert re.findall(r'(?m)^public import (\S+)', claim.decode()) == [
    'Mathlib.SetTheory.Cardinal.Finite', 'Mathlib.Data.Nat.Choose.Sum']
baseline = load(root / 'expanded/comparator.json')
expected_names = [name.replace('.labeled_package', '.executable_labeled_package')
                  for name in baseline['theorem_names']]
assert config['theorem_names'] == expected_names and len(set(expected_names)) == 32
assert config['challenge_module'] == 'UniformChallenge'
assert config['solution_module'] == 'UniformSolution'
assert set(config['permitted_axioms']) == {'propext', 'Quot.sound', 'Classical.choice'}
assert config['definition_names'] == baseline['definition_names']
constraints = load(root / 'expanded/CONSTRAINED_IMPLEMENTATIONS.json')
assert set(config['definition_names']) == set(constraints) and len(constraints) == 7
assert all(set(names) <= set(expected_names) and names for names in constraints.values())
for report in [comparison, extension]:
    assert report['success']
    assert report['limits']['memory.max'] != 'max'
    assert int(report['limits']['memory.max']) <= 8 * 1024**3
    assert report['limits']['memory.swap.max'] == '0'
    assert int(report['limits']['pids.max']) <= 64
assert len(comparison['commands']) == 5
assert all(row['exit_code'] == 0 for row in comparison['commands'])
for row in extension['checks']:
    assert row['exit_code'] == 0
    assert digest(root / (row['module'] + '.lean')) == row['sha256']
for name, sha in comparison['sources'].items():
    mapped = {'UniformChallenge.lean': fragment / 'UniformChallenge.lean',
              'UniformSolution.lean': fragment / 'UniformSolution.lean',
              'uniform-comparator.json': fragment / 'comparator.json'}
    assert digest(mapped.get(name, root / name)) == sha, name
for name, sha in build['inputs'].items():
    assert digest(root / name) == sha, name
assert comparison['cli_source_sha256'] == '55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b'
assert data['no_computational_holes'] and audit['exit_code'] == 0
assert any(name.endswith('.programExpression') for name in data['checked_definitions'])
assert any(name.endswith('.programOperandValues') for name in data['checked_definitions'])
for name, sha in audit['sources'].items():
    path = fragment / name if name == 'UniformChallenge.lean' else root / name
    assert digest(path) == sha, name
replay = (fragment / 'KERNEL_REPLAY.txt').read_text(encoding='utf-8')
for marker in ['nanoda kernel accepts the solution', 'Lean default kernel accepts the solution',
               'Your solution is okay!']:
    assert marker in replay
for name in ['ProgramModels', 'ProgramPackages']:
    source = (root / (name + '.lean')).read_text(encoding='utf-8')
    assert not re.search(r'\bsorry\b|sorryAx|Lean\.ofReduceBool|native_decide', source), name
print('PASS: hash-bound uniform arithmetic algorithm, exact comparison, Lean and NanoDa.')
print('Whole-paper independent-interface closure remains OPEN.')
