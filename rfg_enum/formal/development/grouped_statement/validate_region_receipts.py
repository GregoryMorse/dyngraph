"""Validate the exact partial profile interface; never claim whole-paper closure."""
from pathlib import Path
import argparse
import hashlib
import json
import re

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--formal', type=Path, required=True)
args = parser.parse_args()
formal = args.formal.resolve()
fragment = root / 'regions'

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def load(path):
    return json.loads(path.read_text(encoding='utf-8'))

build = load(fragment / 'BUILD_REPORT.json')
comparison = load(fragment / 'COMPARISON.json')
config = load(fragment / 'comparator.json')
constraints = load(fragment / 'CONSTRAINED_IMPLEMENTATIONS.json')
assert not build['whole_paper_complete'] and not comparison['whole_paper_complete']
claim = (fragment / 'RegionChallenge.lean').read_bytes()
assert len(claim.splitlines()) == build['lines'] <= 1000
assert len(claim) == build['bytes'] <= 102400
assert hashlib.sha256(claim).hexdigest() == build['sha256']
assert re.findall(r'(?m)^public import (\S+)', claim.decode()) == [
    'Mathlib.SetTheory.Cardinal.Finite', 'Mathlib.Data.Nat.Choose.Sum']
assert config['challenge_module'] == 'RegionChallenge' and config['solution_module'] == 'RegionSolution'
assert len(config['theorem_names']) == len(set(config['theorem_names'])) == build['theorem_targets'] == 35
assert set(config['permitted_axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}
assert set(config['definition_names']) == set(constraints) and len(constraints) == 12
assert all(names and set(names) <= set(config['theorem_names']) for names in constraints.values())
assert sum(map(len, constraints.values())) == 13
for label in ['compiled_cycle_table_fixed', 'compiled_cycle_table_unique', 'compiled_cycle_table_header',
              'compiled_cycle_orbit_count', 'compiled_cycle_numerator_divisible',
              'compiled_endpoint_numerator_exact', 'compiled_endpoint_orbit_count']:
    assert 'ReducibleFlow.Statement.' + label in config['theorem_names']
assert comparison['success'] and len(comparison['commands']) == 5
assert all(row['exit_code'] == 0 for row in comparison['commands'])
assert comparison['cli_source_sha256'] == '55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b'
proof_reports = [load(fragment / name) for name in
    ['MODEL_VERIFICATION.json', 'ENGINE_VERIFICATION.json', 'PUBLICATION_VERIFICATION.json',
     'ORBIT_VERIFICATION.json', 'ENDPOINT_VERIFICATION.json']]
for report in [comparison, *proof_reports]:
    assert report['success']
    assert report['limits']['memory.max'] != 'max' and int(report['limits']['memory.max']) <= 8 * 1024**3
    assert report['limits']['memory.swap.max'] == '0' and int(report['limits']['pids.max']) <= 64
for report in proof_reports:
    for row in report['checks']:
        assert row['exit_code'] == 0
        assert sha(root / (row['module'] + '.lean')) == row['sha256']
for name, expected in comparison['sources'].items():
    mapped = {'RegionChallenge.lean': fragment / 'RegionChallenge.lean',
              'RegionSolution.lean': fragment / 'RegionSolution.lean',
              'region-comparator.json': fragment / 'comparator.json'}
    assert sha(mapped.get(name, root / name)) == expected, name
local = {'build_region_fragment.py', 'region_statement_dependencies.json',
         'ProfileModels.lean', 'ProfileEngine.lean', 'ProfileEnginePublication.lean',
         'OrbitModels.lean', 'OrbitPackages.lean', 'EndpointModels.lean', 'EndpointPackages.lean'}
for name, expected in build['inputs'].items():
    assert sha((root if name in local else formal) / name) == expected, name
data = load(fragment / 'DATA_HOLE_AUDIT.json')
audit = load(fragment / 'DATA_AUDIT_VERIFICATION.json')
assert data['no_computational_holes'] and audit['exit_code'] == 0
assert data['algorithm_no_count_or_choice_oracles'] and data['algorithm_data_constants_checked'] > 0
for name, expected in audit['sources'].items():
    assert sha(fragment / name if name == 'RegionChallenge.lean' else root / name) == expected
for label in ['cycleRun', 'cycleTransition', 'compiledCycleTable', 'compiledCycleNumerator',
              'compiledCycleFixed', 'coRun', 'compiledCo', 'compiledEndpointNumerator']:
    assert 'ReducibleFlow.Statement.' + label in data['checked_definitions']
replay = (fragment / 'KERNEL_REPLAY.txt').read_text(encoding='utf-8')
for marker in ['nanoda kernel accepts the solution', 'Lean default kernel accepts the solution',
               'Your solution is okay!']:
    assert marker in replay
for name in ['ProfileModels', 'ProfilePackages', 'ProfileEngine', 'ProfileEngineCorrectness', 'ProfileEnginePublication',
             'OrbitModels', 'OrbitPackages', 'EndpointModels', 'EndpointPackages']:
    assert not re.search(r'\bsorry\b|sorryAx|Lean\.ofReduceBool|native_decide',
                         (root / (name + '.lean')).read_text(encoding='utf-8'))
print('PASS: source-bound region/endpoint evaluator, 35 theorems and 12 fully constrained data constructors.')
print('Exact Comparator, Lean and NanoDa PASS; whole-paper interface remains OPEN.')
