"""Validate exact-source evidence for the shared finite-sum development fragment."""
from pathlib import Path
import argparse
import hashlib
import json

ROOT = Path(__file__).resolve().parent
NANODA_SHA = '8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8'

def read_payload():
    directory = ROOT/'inventory'
    return {name: json.loads((directory/file).read_text(encoding='utf-8')) for name, file in
        [('build','BUILD_REPORT.json'), ('comparison','COMPARISON.json'),
         ('audit','DATA_AUDIT.json'), ('config','comparator.json'),
         ('constraints','CONSTRAINED_IMPLEMENTATIONS.json'), ('bridge','BRIDGE_VERIFICATION.json')]} | {
        'replay': (directory/'KERNEL_REPLAY.txt').read_text(encoding='utf-8')}

def validate(formal: Path, payload=None):
    payload = read_payload() if payload is None else payload
    build, comparison, audit, config, constraints, bridge = (
        payload[name] for name in ('build','comparison','audit','config','constraints','bridge'))
    claim = (ROOT/'inventory/InventoryChallenge.lean').read_bytes()
    sha = lambda data: hashlib.sha256(data).hexdigest()
    assert build['whole_paper_complete'] is False
    assert comparison['whole_paper_complete'] is False and bridge['whole_paper_complete'] is False
    assert build['sha256'] == sha(claim)
    assert build['lines'] == len(claim.splitlines()) <= 1000
    assert build['bytes'] == len(claim) <= 102400
    assert build['computational_definition_holes'] == 0
    for relative, expected in build['inputs'].items():
        assert not Path(relative).is_absolute() and '..' not in Path(relative).parts
        path = formal/relative
        if not path.is_file(): path = ROOT/relative
        assert sha(path.read_bytes()) == expected, ('Stale source', relative)
    assert config['challenge_module'] == 'InventoryChallenge' and config['solution_module'] == 'InventorySolution'
    assert set(config['permitted_axioms']) == {'propext','Classical.choice','Quot.sound'}
    assert len(config['definition_names']) == len(constraints) == build['fully_field_constrained_constructors'] == 10
    assert set(config['definition_names']) == set(constraints)
    assert all(name in config['theorem_names'] for values in constraints.values() for name in values)
    assert len(config['theorem_names']) == build['theorem_targets'] == 30
    required = ['inventory_table_fixed','inventory_table_unique','inventory_table_header',
        'inventory_orbit_count','inventory_numerator_divisible',
        'inventory_endpoint_numerator_exact','inventory_endpoint_orbit_count']
    assert {'ReducibleFlow.Statement.'+name for name in required} <= set(config['theorem_names'])
    assert comparison['success'] and bridge['success']
    assert comparison['verifier_sha256'] == sha((ROOT/'verify_inventory_fragment.py').read_bytes())
    assert bridge['verifier_sha256'] == sha((ROOT/'verify_inventory_algebra.py').read_bytes())
    assert comparison['nanoda_sha256'] == NANODA_SHA
    assert comparison['cli_source_sha256'] == '55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b'
    protected = comparison['protected_comparator']
    assert {key:value for key,value in protected.items() if key != 'external_kernels'} == config
    assert set(protected['external_kernels']) == {'nanoda'}
    assert len(protected['external_kernels']['nanoda']) == 1
    assert protected['external_kernels']['nanoda'][0].endswith('/bin/nanoda_bin')
    for report in (comparison, bridge):
        assert 0<int(report['limits']['memory.max']) <= 8*1024**3
        assert report['limits']['memory.swap.max'] == '0'
        assert 0<int(report['limits']['pids.max']) <= 64
        assert report['commands'] and all(row['exit_code'] == 0 for row in report['commands'])
        for name, digest in report['sources'].items():
            path = ROOT/'inventory'/name if name in ('InventoryChallenge.lean','InventorySolution.lean') else ROOT/name
            if name == 'inventory-comparator.json': path = ROOT/'inventory/comparator.json'
            assert sha(path.read_bytes()) == digest, ('Stale verified source', name)
    assert [row['executable'] for row in comparison['commands']] == [
        'lean','lean','lean','leanexport','leanexport','lake']
    assert audit['no_computational_holes']
    assert audit['no_graph_count_oracles_in_arithmetic_closure']
    assert audit['standard_finite_sum_domains_are_arithmetic']
    assert audit['new_executable_algorithm_claim'] is False
    assert audit['algorithm_data_constants_checked'] > 100
    assert audit['arithmetic_sum_occurrences_checked'] >= 2
    for marker in ('nanoda kernel accepts the solution', 'Lean default kernel accepts the solution',
                   'Your solution is okay!'):
        assert marker in payload['replay'], ('Missing kernel acceptance evidence', marker)
    return dict(success=True, whole_paper_complete=False, lines=build['lines'], bytes=build['bytes'],
                theorem_targets=30, fully_field_constrained_constructors=10,
                standard_mathematical_finite_sums=True, new_executable_algorithm_claim=False)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--formal', type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(validate(args.formal.resolve()), indent=2))
