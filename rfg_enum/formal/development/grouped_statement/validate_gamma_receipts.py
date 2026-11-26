"""Validate current exact-source evidence for the mathematical Gamma group."""
from pathlib import Path
import argparse
import hashlib
import json

ROOT = Path(__file__).resolve().parent
PERMITTED = {'propext', 'Quot.sound', 'Classical.choice'}
MODULES = ['GammaForestModels', 'GammaForestPackages', 'GammaInverseModels', 'GammaInversePackages',
    'GammaPhysicalModels', 'GammaPhysicalBridges', 'GammaPhysicalPackages', 'GammaBoundaryPackages',
    'InspectGammaPhysical']


def read_payload():
    directory = ROOT/'gamma'
    return {key: json.loads((directory/name).read_text(encoding='utf-8')) for key, name in {
        'build': 'BUILD_REPORT.json', 'config': 'comparator.json',
        'comparison': 'COMPARISON.json', 'audit': 'STATEMENT_DEPENDENCIES.json'}.items()} | {
        'replay': (directory/'KERNEL_REPLAY.txt').read_text(encoding='utf-8')}


def validate(formal, payload=None):
    payload = read_payload() if payload is None else payload
    build, config, comparison, audit = (payload[key] for key in ('build', 'config', 'comparison', 'audit'))
    sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
    directory = ROOT/'gamma'
    claim = directory/'GammaChallenge.lean'
    assert build['whole_paper_complete'] is False and comparison['whole_paper_complete'] is False
    assert build['sha256'] == sha(claim)
    assert build['lines'] == len(claim.read_bytes().splitlines()) <= 1000
    assert build['bytes'] == claim.stat().st_size <= 102400
    assert build['unconstrained_computational_definition_holes'] == 0
    assert config['challenge_module'] == 'GammaChallenge' and config['solution_module'] == 'GammaSolution'
    assert config['definition_names'] == []
    assert set(config['permitted_axioms']) == PERMITTED
    auxiliaries = {row['name'] for row in audit['declarations'] if row['kind'] == 'auxiliary_proof'}
    assert set(build['proposition_only_compiler_auxiliaries']) == auxiliaries
    expected = set(build['named_proposition_targets']) | auxiliaries
    assert len(config['theorem_names']) == build['theorem_targets'] == len(expected)
    assert set(config['theorem_names']) == expected
    assert {'ReducibleFlow.Statement.'+name for name in ('gamma_physical_package', 'gamma_unit_census',
        'gamma_empty_census', 'gamma_singleton_census', 'gamma_partition_word_length')} <= expected
    assert audit['permitted_axioms_only'] is True and audit['whole_paper_complete'] is False
    assert set(audit['roots']) == {row['name'] for row in audit['root_axioms']}
    assert set(audit['roots']) <= expected
    assert all(set(row['axioms']) <= PERMITTED for row in audit['root_axioms'])
    forbidden = ('Bareiss', 'CounterSourceTable', 'NumericReturnedGammaSomeCensus', 'NativeSomeFixedCount')
    assert not any(token in name for name in build['declarations'] for token in forbidden)
    for relative, digest in build['inputs'].items():
        assert not Path(relative).is_absolute() and '..' not in Path(relative).parts
        path = formal/relative
        if not path.is_file():
            path = ROOT/relative
        assert sha(path) == digest, ('Stale extraction source', relative)
    assert comparison['success'] is True
    assert comparison['verifier_sha256'] == sha(ROOT/'verify_gamma_fragment.py')
    assert comparison['cli_source_sha256'] == '55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b'
    assert comparison['nanoda_sha256'] == '8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8'
    protected = comparison['protected_comparator']
    assert {k: v for k, v in protected.items() if k != 'external_kernels'} == config
    assert set(protected['external_kernels']) == {'nanoda'}
    assert len(protected['external_kernels']['nanoda']) == 1
    assert protected['external_kernels']['nanoda'][0].endswith('/bin/nanoda_bin')
    assert 0 < int(comparison['limits']['memory.max']) <= 8*1024**3
    assert comparison['limits']['memory.swap.max'] == '0'
    assert 0 < int(comparison['limits']['pids.max']) <= 64
    assert [row['executable'] for row in comparison['commands']] == ['lean']*(len(MODULES)+2)+['leanexport']*2+['lake']
    assert all(row['exit_code'] == 0 for row in comparison['commands'])
    aliases = {'gamma-build-report.json': 'BUILD_REPORT.json', 'gamma-comparator.json': 'comparator.json'}
    assert set(comparison['sources']) == {name+'.lean' for name in MODULES+['GammaChallenge', 'GammaSolution']} | set(aliases)
    for name, digest in comparison['sources'].items():
        path = directory/aliases.get(name, name)
        if not path.is_file():
            path = ROOT/name
        assert sha(path) == digest, ('Stale checked source', name)
    for marker in ('nanoda kernel accepts the solution', 'Lean default kernel accepts the solution',
                   'Your solution is okay!'):
        assert marker in payload['replay'], marker
    return dict(success=True, whole_paper_complete=False, lines=build['lines'], bytes=build['bytes'],
        named_proposition_targets=len(build['named_proposition_targets']),
        proposition_only_compiler_auxiliaries=len(auxiliaries),
        unconstrained_computational_definition_holes=0, permitted_axioms_only=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--formal', type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(validate(args.formal.resolve()), indent=2))
