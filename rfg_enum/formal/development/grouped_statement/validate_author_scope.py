"""Validate the explicit older-DP split and independently specified ports.

This is a development acceptance report, not registry approval or a claim
that all graph-family corollaries are already independently registered.
"""
from pathlib import Path
import hashlib
import json
import re

import build_author_scope as build
import build_implementation_boundary as fields
import build_linked_recurrence as linked
from validate_registry_scope import source_checks, limits_ok
from validate_specification_boundary import audit, bindings_ok

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'linked_recurrence'


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def validate():
    generated = read(ROOT / 'AUTHOR_SCOPE_BUILD.json')
    original = fields.fields('CoordinateStatisticsModels', 'CoordinateStatisticsSpecification')
    principal = fields.fields('AuthorScopeModels', 'RecurrenceElectionSpecification')
    support = fields.fields('AuthorScopeModels', 'LegacyDPStatisticsSpecification')
    assert len(original) == 24 and len(principal) == len(support) == 12
    assert not principal.keys() & support.keys()
    assert principal | support == original
    assert tuple(principal) == build.PRINCIPAL and tuple(support) == build.SUPPORT
    assert generated['source_sha256'] == sha(build.SOURCE)
    for name, text in build.render().items():
        assert (ROOT / name).read_bytes() == text.encode('utf-8')
        assert generated['outputs'][name] == sha(ROOT / name)
    names = ['AuthorScopeModels', 'InspectAuthorScope']
    source_checks(read(ROOT / 'AUTHOR_SCOPE_COMPLETE_COMPILATION.json'), names,
                  {name: ROOT / (name + '.lean') for name in names})
    # The projection proof passed before the inspector was extended with
    # three additional source prerequisites. Check that exact proof row,
    # without claiming the older inspector hash is today's inspector.
    projection = read(ROOT / 'AUTHOR_SCOPE_COMPILATION.json')
    limits_ok(projection)
    assert projection['success']
    row = projection['checks'][0]
    assert row['module'] == 'AuthorScopePackages' and row['exit_code'] == 0
    assert row['sha256'] == sha(ROOT / 'AuthorScopePackages.lean')
    for filename in ('AUTHOR_RECURRENCE_DEPENDENCIES.json', 'AUTHOR_SCOPE_RECONSTRUCTION.json'):
        audit(read(ROOT / filename))
    reconstruction = read(ROOT / 'AUTHOR_SCOPE_RECONSTRUCTION.json')
    assert reconstruction['roots'] == [
        'ReducibleFlow.Statement.author_statistics_scope_iff',
        'ReducibleFlow.Statement.legacy_dp_statistics_package']
    names = ['LinkedProducerBindings', 'InspectLinkedProducerBindings']
    source_checks(read(ROOT / 'LINKED_PRODUCER_COMPILATION.json'), names,
                  {name: ROOT / (name + '.lean') for name in names})
    assert bindings_ok(read(ROOT / 'LINKED_PRODUCER_BINDINGS.json')) == 2
    expected, ports = linked.prepare()
    assert read(OUT / 'PORT_DEPENDENCIES.json') == expected
    report = read(OUT / 'BUILD_REPORT.json')
    challenge = OUT / 'LinkedRecurrenceChallenge.lean'
    text = challenge.read_text(encoding='utf-8')
    assert (report['lines'], report['bytes'], report['sha256']) == (
        len(text.splitlines()), challenge.stat().st_size, sha(challenge))
    assert all(line.split()[-1].startswith(('Mathlib.', 'Init.'))
               for line in text.splitlines() if line.startswith('public import '))
    config = read(OUT / 'comparator.json')
    registered = {port['implementation'] for port in ports}
    assert set(config['definition_names']) == registered
    assert set(config['permitted_axioms']) == linked.PERMITTED
    targets = set(config['theorem_names'])
    rows = {row['name']: row for row in expected['declarations']}
    root_data = {name for name in expected['roots'] if rows[name]['kind'] == 'definition'}
    assert set(expected['roots']) - root_data <= targets
    assert root_data <= set(report['declarations'])
    for port in ports:
        assert {port['satisfaction'], port['uniqueness']} <= targets
    # Exact copies of all twelve field signatures, not a theorem checker
    # or a weakened package, must be present in the independent Challenge.
    start = text.index('structure RecurrenceElectionSpecification : Prop where\n')
    fragment = text[start:].split('\ntheorem ', 1)[0]
    for body in principal.values():
        assert body.strip() in fragment, body
    for name, digest in report['inputs'].items():
        path = FORMAL_SOURCE(name)
        assert sha(path) == digest, name
    preliminary = read(OUT / 'INITIAL_INTERFACE_COMPILATION_FAILURE.json')
    source_checks(preliminary, ['RegisteredChallengeAudit', 'LinkedRecurrenceRoot'],
        {name: ROOT / (name + '.lean') for name in ('RegisteredChallengeAudit', 'LinkedRecurrenceRoot')},
        passed_prefix_only=True)
    modules = ['LinkedRecurrenceChallenge', 'LinkedRecurrenceSolution', 'InspectLinkedRecurrenceData']
    source_checks(read(OUT / 'COMPILATION.json'), modules, {
        'LinkedRecurrenceChallenge': challenge,
        'LinkedRecurrenceSolution': OUT / 'LinkedRecurrenceSolution.lean',
        'InspectLinkedRecurrenceData': ROOT / 'InspectLinkedRecurrenceData.lean'})
    data = read(OUT / 'DATA_AUDIT.json')
    assert data['module'] == 'LinkedRecurrenceChallenge'
    assert data['no_unregistered_computational_holes'] is True
    assert set(data['registered_complete_value_holes']) == registered
    assert not registered & set(data['checked_definitions'])
    assert root_data <= set(data['checked_definitions'])
    rooted = ROOT / 'registry_rooted/RegistryRootedChallenge.lean'
    assert sha(rooted) == '6ab4efc385925519c4a1650d6aef1d7a2797ba311a26f1830a8d8782c9c15592'
    ledger = read(ROOT.parent.parent / 'proof_map.json')
    assert len(ledger) == 74 and all(row['status'] == 'closed' for row in ledger.values())
    native = ['AuthorScopeModels', 'AuthorScopePackages', 'InspectAuthorScope',
              'LinkedProducerBindings', 'InspectLinkedProducerBindings', 'LinkedRecurrenceRoot',
              'RegisteredChallengeAudit', 'InspectLinkedRecurrenceData']
    for name in native:
        source = (ROOT / (name + '.lean')).read_text(encoding='utf-8')
        assert source.startswith('module\n') and len(source.splitlines()) <= 10000
        assert not re.search(r'\b(?:sorry|admit)\b', source), name
    return dict(
        author_authorized_older_DP_support_split=True,
        exact_24_field_reconstruction_proved=True,
        unchanged_principal_fields=list(build.PRINCIPAL),
        retained_supporting_fields=list(build.SUPPORT),
        linked_ports_independent_and_completely_uniquely_specified=2,
        standalone_Challenge_and_Solution_compile_pass=True,
        exact_registered_ports_and_all_other_computed_bodies_audited=True,
        current_candidate=dict(lines=report['lines'], bytes=report['bytes'], sha256=sha(challenge)),
        within_Challenge_caps=report['lines'] <= 1000 and report['bytes'] <= 102400,
        rooted_interface_unchanged=True,
        original_74_closed_proof_obligations_retained=True,
        graph_family_corollary_principal_coverage_finalized=False,
        official_Comparator_Lean_NanoDa_pass=False,
        release_root_or_coverage_migrated=False,
        whole_paper_complete=False)


def FORMAL_SOURCE(relative):
    candidates = (ROOT / relative, ROOT.parent.parent / relative)
    return next(path for path in candidates if path.is_file())


if __name__ == '__main__':
    result = validate()
    output = json.dumps(result, indent=2) + '\n'
    (ROOT / 'AUTHOR_SCOPE_VALIDATION.json').write_bytes(output.encode('utf-8'))
    print(output, end='')
