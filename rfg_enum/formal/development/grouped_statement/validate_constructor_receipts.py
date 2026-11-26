"""Validate exact-source Comparator, kernel and data-hole receipts for one profile.

These development profiles are not whole-paper releases or clean CI builds.
The validator refuses to turn a partial component into either claim.
"""
from pathlib import Path
import argparse
import hashlib
import json

ROOT = Path(__file__).resolve().parent
PERMITTED = {'propext', 'Quot.sound', 'Classical.choice'}
CLI_SHA = '55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b'
NANODA_SHA = '8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8'
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()


def read_payload(directory):
    names = {'build': 'BUILD_REPORT.json', 'config': 'comparator.json',
        'comparison': 'COMPARISON.json', 'audit': 'STATEMENT_DEPENDENCIES.json',
        'plan': 'VERIFICATION_PLAN.json', 'data': 'DATA_AUDIT.json'}
    return {key: json.loads((directory/name).read_text(encoding='utf-8'))
        for key, name in names.items()} | {
        'replay': (directory/'KERNEL_REPLAY.txt').read_text(encoding='utf-8')}


def validate(formal, directory, payload=None):
    payload = read_payload(directory) if payload is None else payload
    build, config, comparison, audit, plan, data = (payload[key] for key in
        ('build', 'config', 'comparison', 'audit', 'plan', 'data'))
    challenge, solution = config['challenge_module'], config['solution_module']
    claim = directory/(challenge+'.lean')
    assert build['whole_paper_complete'] is False and comparison['whole_paper_complete'] is False
    assert comparison['clean_release_build'] is False
    assert build['sha256'] == sha(claim)
    assert build['lines'] == len(claim.read_bytes().splitlines()) <= 1000
    assert build['bytes'] == claim.stat().st_size <= 102400
    assert build['unconstrained_computational_definition_holes'] == 0
    contracts = plan['constructor_contracts']
    assert contracts and set(config['definition_names']) == set(contracts)
    assert len(config['definition_names']) == len(contracts)
    for name, constraints in contracts.items():
        assert name in build['declarations'] and name in data['audit']['checked_definitions']
        assert constraints and len(constraints) == len(set(constraints))
        assert set(constraints) <= set(config['theorem_names'])
    assert set(config['permitted_axioms']) == PERMITTED
    auxiliaries = {row['name'] for row in audit['declarations'] if row['kind'] == 'auxiliary_proof'}
    assert set(build['proposition_only_compiler_auxiliaries']) == auxiliaries
    expected = set(build['named_proposition_targets']) | auxiliaries
    assert len(config['theorem_names']) == build['theorem_targets'] == len(expected)
    assert set(config['theorem_names']) == expected
    assert audit['permitted_axioms_only'] is True and audit['whole_paper_complete'] is False
    assert set(audit['roots']) == {row['name'] for row in audit['root_axioms']}
    kinds = {row['name']: row['kind'] for row in audit['declarations']}
    for name in audit['roots']:
        if name in expected:
            # Modern module exports may expose a proposition theorem as
            # axiomInfo until export/replay resolves its checked proof.
            # Its exact proposition is already a Comparator target.
            pass
        else:
            # Literal data constructors can be explicit audit roots too.
            # Their bodies remain in the Challenge and in its kernel-level
            # computational-hole audit; they are not proposition targets.
            assert kinds[name] == 'definition', (name, kinds[name])
            assert name in build['declarations']
            assert name in data['audit']['checked_definitions']
    assert all(set(row['axioms']) <= PERMITTED for row in audit['root_axioms'])
    for relative, digest in build['inputs'].items():
        assert not Path(relative).is_absolute() and '..' not in Path(relative).parts
        path = formal/relative
        if not path.is_file():
            path = ROOT/relative
        assert sha(path) == digest, ('Stale extraction source', relative)
    assert comparison['success'] is True and comparison['plan'] == plan
    assert comparison['verifier_sha256'] == sha(ROOT/'verify_constructor_interface.py')
    assert comparison['cli_source_sha256'] == CLI_SHA and comparison['nanoda_sha256'] == NANODA_SHA
    protected = comparison['protected_comparator']
    assert {k: v for k, v in protected.items() if k != 'external_kernels'} == config
    assert set(protected['external_kernels']) == {'nanoda'}
    assert len(protected['external_kernels']['nanoda']) == 1
    assert protected['external_kernels']['nanoda'][0].endswith('/bin/nanoda_bin')
    for limits in (comparison['limits'], data['limits']):
        assert limits['memory.max'] != 'max' and 0 < int(limits['memory.max']) <= 8*1024**3
        assert limits['memory.swap.max'] == '0'
        assert limits['pids.max'] != 'max' and 0 < int(limits['pids.max']) <= 64
    assert [row['executable'] for row in comparison['commands']] == \
        ['lean']*(len(plan['compile_modules'])+2)+['leanexport']*2+['lake']
    assert all(row['exit_code'] == 0 for row in comparison['commands'])
    prefix = plan['prefix']
    aliases = {prefix+'-build-report.json': 'BUILD_REPORT.json',
        prefix+'-comparator.json': 'comparator.json', prefix+'-plan.json': 'VERIFICATION_PLAN.json'}
    assert set(comparison['sources']) == \
        {name+'.lean' for name in plan['source_modules']+[challenge, solution]} | set(aliases)
    for name, digest in comparison['sources'].items():
        path = directory/aliases.get(name, name)
        if not path.is_file():
            path = ROOT/name
        assert sha(path) == digest, ('Stale checked source', name)
    for marker in ('nanoda kernel accepts the solution', 'Lean default kernel accepts the solution',
                   'Your solution is okay!'):
        assert marker in payload['replay'], marker
    assert data['success'] is True and data['audit']['module'] == challenge
    assert data['audit']['no_computational_holes'] is True
    assert data['challenge_sha256'] == sha(claim)
    assert data['comparison_sha256'] == sha(directory/'COMPARISON.json')
    assert data['verifier_sha256'] == sha(ROOT/'verify_challenge_audit.py')
    assert data['audit_source_sha256'] == sha(ROOT/'IndependentChallengeAudit.lean')
    assert len(data['commands']) == 2 and all(row['exit_code'] == 0 for row in data['commands'])
    inspection = ('module\npublic meta import IndependentChallengeAudit\nimport all '+challenge+
        '\n#audit_independent '+challenge+' to "'+prefix+'-data-audit.json"\n')
    assert data['inspection_sha256'] == hashlib.sha256(inspection.encode()).hexdigest()
    return dict(success=True, whole_paper_complete=False, clean_release_build=False,
        lines=build['lines'], bytes=build['bytes'], theorem_targets=build['theorem_targets'],
        no_computational_holes=True, permitted_axioms_only=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--formal', type=Path, required=True)
    parser.add_argument('--profile', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = json.dumps(validate(args.formal.resolve(), args.profile.resolve()), indent=2)+'\n'
    if args.output:
        args.output.write_text(result, encoding='utf-8')
    print(result, end='')
