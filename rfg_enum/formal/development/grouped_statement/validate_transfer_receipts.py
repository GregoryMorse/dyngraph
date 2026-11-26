"""Validate source-bound transfer evidence without claiming whole-paper closure."""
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
fragment = root / 'transfer'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path):
    return json.loads(path.read_text(encoding='utf-8'))


build = load(fragment / 'BUILD_REPORT.json')
comparison = load(fragment / 'COMPARISON.json')
config = load(fragment / 'comparator.json')
constraints = load(fragment / 'CONSTRAINED_IMPLEMENTATIONS.json')
claim = (fragment / 'TransferChallenge.lean').read_bytes()
assert not build['whole_paper_complete'] and not comparison['whole_paper_complete']
assert len(claim.splitlines()) == build['lines'] <= 1000
assert len(claim) == build['bytes'] <= 102400
assert hashlib.sha256(claim).hexdigest() == build['sha256']
assert re.findall(r'(?m)^public import (\S+)', claim.decode()) == [
    'Mathlib.SetTheory.Cardinal.Finite', 'Mathlib.Data.Nat.Choose.Sum']
assert config['challenge_module'] == 'TransferChallenge'
assert config['solution_module'] == 'TransferSolution'
assert len(config['theorem_names']) == len(set(config['theorem_names'])) == build['theorem_targets'] == 52
assert set(config['permitted_axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}
assert set(config['definition_names']) == set(constraints) and len(constraints) == 19
assert all(names and set(names) <= set(config['theorem_names']) for names in constraints.values())
assert sum(map(len, constraints.values())) == 20
for label in ['rotation_partition_injective', 'rotation_configuration_count',
              'rotation_configuration_no_header', 'rotation_configuration_fixed_header',
              'rotation_return_period', 'compiled_cycle_table_fixed',
              'compiled_cycle_table_unique', 'compiled_cycle_table_header',
              'compiled_cycle_orbit_count', 'compiled_cycle_numerator_divisible',
              'compiled_endpoint_numerator_exact', 'compiled_endpoint_orbit_count']:
    assert 'ReducibleFlow.Statement.' + label in config['theorem_names']
assert comparison['success'] and len(comparison['commands']) == 5
assert [row['executable'] for row in comparison['commands']] == [
    'lean', 'lean', 'leanexport', 'leanexport', 'lake']
assert all(row['exit_code'] == 0 for row in comparison['commands'])
assert comparison['cli_source_sha256'] == '55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b'
assert comparison['verifier_sha256'] == sha(root / 'verify_transfer.py')
protected = comparison['protected_comparator']
assert protected.keys() == config.keys() | {'external_kernels'}
assert all(protected[key] == value for key, value in config.items())
assert len(protected['external_kernels']['nanoda']) == 1
assert protected['external_kernels']['nanoda'][0].endswith('/bin/nanoda_bin')
assert re.fullmatch('[0-9a-f]{64}', comparison['nanoda_sha256'])
assert comparison['commands'][-1]['arguments'][0] == 'comparator'
assert any(arg.endswith('/protected-transfer-comparator.json')
           for arg in comparison['commands'][-1]['arguments'])
replay = (fragment / 'KERNEL_REPLAY.txt').read_text(encoding='utf-8')
for marker in ['nanoda kernel accepts the solution',
               'Lean default kernel accepts the solution', 'Your solution is okay!']:
    assert marker in replay

report_names = ['MODEL_VERIFICATION.json', 'ENGINE_VERIFICATION.json',
    'PUBLICATION_VERIFICATION.json', 'ORBIT_VERIFICATION.json',
    'ENDPOINT_VERIFICATION.json', 'TRANSFER_VERIFICATION.json']
proof_reports = [load(fragment / name) for name in report_names]
for report in [comparison, *proof_reports]:
    assert report['success']
    assert report['limits']['memory.max'] != 'max'
    assert int(report['limits']['memory.max']) <= 8 * 1024**3
    assert report['limits']['memory.swap.max'] == '0'
    assert int(report['limits']['pids.max']) <= 64
for report in proof_reports:
    for row in report['checks']:
        assert row['exit_code'] == 0
        assert sha(root / (row['module'] + '.lean')) == row['sha256']
for name, expected in comparison['sources'].items():
    mapped = {'TransferChallenge.lean': fragment / 'TransferChallenge.lean',
              'TransferSolution.lean': fragment / 'TransferSolution.lean',
              'transfer-comparator.json': fragment / 'comparator.json'}
    assert sha(mapped.get(name, root / name)) == expected, name
local = {'build_transfer_fragment.py', 'transfer_statement_dependencies.json',
    'ProfileModels.lean', 'ProfileEngine.lean', 'ProfileEnginePublication.lean',
    'OrbitModels.lean', 'OrbitPackages.lean', 'EndpointModels.lean', 'EndpointPackages.lean',
    'TransferModels.lean', 'TransferPackages.lean'}
for name, expected in build['inputs'].items():
    assert sha((root if name in local else formal) / name) == expected, name

data = load(fragment / 'DATA_HOLE_AUDIT.json')
audit = load(fragment / 'DATA_AUDIT_VERIFICATION.json')
assert data['no_computational_holes'] and audit['exit_code'] == 0
assert data['algorithm_no_count_or_choice_oracles']
assert data['algorithm_data_constants_checked'] > 0
for name, expected in audit['sources'].items():
    assert sha(fragment / name if name == 'TransferChallenge.lean' else root / name) == expected
for label in ['cycleRun', 'cycleTransition', 'compiledCycleTable', 'compiledCycleNumerator',
              'compiledCycleFixed', 'coRun', 'compiledCo', 'compiledEndpointNumerator',
              'rotationZero', 'rotationOne', 'rotationNext', 'rotationOrigin',
              'rotationStep', 'rotationReturnNext', 'rotationRegionReturn']:
    assert 'ReducibleFlow.Statement.' + label in data['checked_definitions']
for name in ['TransferModels', 'TransferPackages']:
    assert not re.search(r'\bsorry\b|sorryAx|Lean\.ofReduceBool|native_decide',
                         (root / (name + '.lean')).read_text(encoding='utf-8'))
print('PASS: 52 exact theorem targets and 19 fully field-constrained constructors.')
print('Comparator/default Lean/NanoDa and data-oracle audit PASS; whole-paper interface remains OPEN.')
