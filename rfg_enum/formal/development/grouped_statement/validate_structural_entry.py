"""Bind the fitting structural entry to actual official and native evidence.

This is a local report validator, not a replacement proof checker. It never
promotes the unfinished elections interface, release coverage, CI or policy
approval. The two independent kernels and Comparator remain unmodified.
"""
from pathlib import Path
import hashlib
import json
import re

import build_structure_scope as scope
from build_explicit_interface import STRUCTURAL_RECORD_BODIES
from validate_specification_boundary import bindings_ok, audit
from validate_registry_scope import source_checks
from prune_proof_slot_helpers import spans

ROOT = Path(__file__).resolve().parent
DIRECTORY = ROOT / 'explicit_structural_ports'


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def validate():
    for name, text in scope.render().items():
        assert (ROOT / name).read_bytes() == text.encode(), name
    names = ['PublicationStructureModels', 'PublicationStructurePackages', 'InspectPublicationStructure']
    source_checks(read(ROOT / 'PUBLICATION_STRUCTURE_COMPILATION.json'), names,
                  {name: ROOT / (name + '.lean') for name in names})
    audit(read(ROOT / 'PUBLICATION_STRUCTURE_DEPENDENCIES.json'))
    audit(read(ROOT / 'STRUCTURAL_SUPPORTING_SCOPE.json'))
    assert set(scope.SUPPORT) == {'rootedStructure', 'decoratedOrbitTransfer', 'finiteNetworkRecognition'}
    boundary = read(ROOT / 'STRUCTURAL_DATA_PORTS.json')
    assert bindings_ok(boundary) == 8
    audit(read(ROOT / 'STRUCTURAL_DATA_CONSTRAINTS.json'))
    names = ['StructuralDataPackages', 'InspectStructuralDataPorts']
    source_checks(read(ROOT / 'STRUCTURAL_DATA_COMPILATION.json'), names,
                  {name: ROOT / (name + '.lean') for name in names})
    config = read(DIRECTORY / 'comparator.json')
    build = read(DIRECTORY / 'BUILD_REPORT.json')
    challenge = DIRECTORY / (config['challenge_module'] + '.lean')
    assert build['sha256'] == sha(challenge)
    assert build['lines'] == len(challenge.read_bytes().splitlines()) <= 1000
    assert build['bytes'] == challenge.stat().st_size <= 102400
    assert set(config['definition_names']) == {row['implementation'] for row in boundary['bindings']}
    assert set(config['theorem_names']) == {
        'ReducibleFlow.Statement.publication_structure_package',
        'ReducibleFlow.Statement.structural_data_package'}
    assert set(config['permitted_axioms']) == {'propext', 'Quot.sound', 'Classical.choice'}
    official = read(DIRECTORY / 'OFFICIAL_COMPARISON.json')
    assert official['success'] and not official['whole_paper_complete']
    assert not official['clean_release_build']
    assert len(official['commands']) == 5 and all(row['exit_code'] == 0 for row in official['commands'])
    assert official['commands'][-1]['executable'] == 'lake'
    assert set(official['protected_comparator']['external_kernels']) == {'nanoda'}
    assert official['verifier_sha256'] == sha(ROOT / 'verify_structural_data_interface.py')
    aliases = {
        'structural-data-20261106-comparator.json': DIRECTORY / 'comparator.json',
        'structural-data-20261106-build-report.json': DIRECTORY / 'BUILD_REPORT.json',
        'structural-data-20261106-plan.json': DIRECTORY / 'VERIFICATION_PLAN.json',
        'structural_data_ports.json': ROOT / 'STRUCTURAL_DATA_PORTS.json'}
    for name, digest in official['sources'].items():
        path = aliases.get(name)
        if path is None:
            path = next(path for path in (DIRECTORY / name, ROOT / name, ROOT.parent.parent / name)
                        if path.is_file())
        assert sha(path) == digest, name
    limits = official['limits']
    assert int(limits['memory.max']) <= 8 * 1024**3 and limits['memory.swap.max'] == '0'
    assert int(limits['pids.max']) <= 64 and int(official['memory_peak']) <= int(limits['memory.max'])
    names = ['MatchCacheControls', 'RecurrencePortLinks', 'InspectRecurrencePortLinks']
    source_checks(read(ROOT / 'RECURRENCE_PORT_LINK_COMPILATION.json'), names,
                  {name: ROOT / (name + '.lean') for name in names})
    audit(read(ROOT / 'RECURRENCE_PORT_CONSTRAINTS.json'))
    receipt = read(ROOT / 'CURRENT_INTERFACE_COMPILATION.json')
    names = ['RegisteredRecordChallengeAudit', 'InspectStructuralPorts',
             'PrincipalCoreChallenge', 'PrincipalCoreSolution', 'InspectPrincipalCore']
    paths = {name: ROOT / (name + '.lean') for name in names}
    paths.update({name: ROOT / 'principal_core' / (name + '.lean')
                  for name in ('PrincipalCoreChallenge', 'PrincipalCoreSolution')})
    source_checks(receipt, names, paths)
    data = read(DIRECTORY / 'DATA_AUDIT.json')
    assert data['no_unregistered_computational_holes']
    concrete = set(data['registered_concrete_records'])
    assert concrete == set(STRUCTURAL_RECORD_BODIES)
    assert set(data['registered_complete_value_holes']) | concrete == set(config['definition_names'])
    assert not set(data['registered_complete_value_holes']) & concrete
    assert len(data['registered_complete_value_holes']) == 5
    assert concrete <= set(data['checked_definitions'])
    binders = read(DIRECTORY / 'BINDER_AUDIT.json')['declarations']
    native = {row['name']: row for name in ('NATIVE_DECLARATION_BINDERS.json',
               'PUBLICATION_STRUCTURE_BINDERS.json', 'STRUCTURAL_DATA_BINDERS.json')
              for row in read(ROOT / name)['declarations']}
    assert {row['name'] for row in binders} == set(build['declarations'])
    for row in binders:
        assert row['canonical_type'] == native[row['name']]['canonical_type'], row['name']
        assert row['universe_parameters'] == native[row['name']]['universe_parameters'], row['name']
    # The reduction of the third entry does not change its twenty clauses.
    key = 'ReducibleFlow.Statement.RecurrenceCoreSpecification'
    original = spans((ROOT / 'explicit_core/CoreElectionChallenge.lean').read_text(encoding='utf-8'))[key][2]
    current = spans((ROOT / 'principal_core/PrincipalCoreChallenge.lean').read_text(encoding='utf-8'))[key][2]
    normalize = lambda text: re.sub(r'\s+', ' ', re.sub(r'→\s*', '→ ', text)).strip()
    assert normalize(original) == normalize(current)
    ledger = read(ROOT.parent.parent / 'proof_map.json')
    assert len(ledger) == 74 and all(row['status'] == 'closed' for row in ledger.values())
    assert sha(ROOT / 'registry_rooted/RegistryRootedChallenge.lean') == \
        '6ab4efc385925519c4a1650d6aef1d7a2797ba311a26f1830a8d8782c9c15592'
    return dict(structural_entry_lines=build['lines'], structural_entry_bytes=build['bytes'],
        structural_entry_official_Comparator_Lean_NanoDa_pass=True,
        explicit_unique_record_specifications=8, concrete_record_projections=3,
        original_eleven_field_contract_reconstructed=True,
        approved_supporting_groups=list(scope.SUPPORT),
        elections_twenty_principal_clauses_unchanged=True,
        elections_lines=read(ROOT / 'principal_core/BUILD_REPORT.json')['lines'],
        all_original_74_proofs_closed=True, rooted_entry_unchanged=True,
        step2_complete=False, whole_paper_release_ready=False,
        release_coverage_promoted=False, clean_CI_pass=False, registry_approval=False,
        inputs={name: sha(DIRECTORY / name) for name in (
            'StructuralPortsChallenge.lean', 'comparator.json', 'OFFICIAL_COMPARISON.json',
            'DATA_AUDIT.json', 'BINDER_AUDIT.json')})


if __name__ == '__main__':
    output = validate()
    (ROOT / 'STRUCTURAL_ENTRY_VALIDATION.json').write_bytes((json.dumps(output, indent=2) + '\n').encode())
    print(json.dumps(output, indent=2))
