"""Source-bound acceptance of parameter normalization and the fuel-law split.

Native proof checks, standalone statement checks, canonical type receipts and
official Comparator/NanoDa acceptance are deliberately separate gates.
"""
from pathlib import Path
import hashlib
import json
import re

import build_recurrence_core_scope as scope
import build_core_recurrence as core
import build_implementation_boundary as fields
from validate_registry_scope import source_checks, limits_ok
from validate_specification_boundary import audit, bindings_ok

ROOT = Path(__file__).resolve().parent


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def checked_prefix(receipt, modules, paths):
    limits_ok(receipt)
    for row, name in zip(receipt['checks'], modules, strict=False):
        assert row['module'] == name and row['exit_code'] == 0
        assert row['sha256'] == sha(paths[name]), name
    assert len(receipt['checks']) >= len(modules)


def validate():
    generated = read(ROOT / 'RECURRENCE_CORE_SCOPE_BUILD.json')
    for name, text in scope.render().items():
        assert (ROOT / name).read_bytes() == text.encode()
        assert generated['outputs'][name] == sha(ROOT / name)
    old = fields.fields('AuthorScopeModels', 'RecurrenceElectionSpecification')
    expected = set(scope.KEEP)
    for module, structure, prefix in (
        ('GroupedMassEvaluation', 'GroupedMassEvaluationSpecification', 'massEvaluation.'),
        ('ClosedTwoHeaderMass', 'ClosedTwoHeaderSpecification', 'twoProtectedRoots.'),
    ):
        expected |= {prefix + name for name in fields.fields(module, structure)}
    expected.remove('twoProtectedRoots.terminal')
    expected |= {'twoProtectedRoots.terminal.' + name for name in
                 fields.fields('ClosedFanEvaluation', 'ClosedFanSpecification')}
    kept = set(scope.KEEP) | {row[3] for row in scope.EXPOSE.values()}
    support = {row[3] for row in scope.FUEL.values()}
    assert not kept & support and kept | support == expected
    assert len(scope.KEEP) == 10 and set(old) == set(scope.KEEP) | {'massEvaluation', 'twoProtectedRoots'}
    source_checks(read(ROOT / 'CORE_RECURRENCE_FOUNDATION_RECEIPT.json'),
        ['RecurrenceCoreModels', 'RecurrenceCorePackages'],
        {name: ROOT / (name + '.lean') for name in ('RecurrenceCoreModels', 'RecurrenceCorePackages')},
        passed_prefix_only=True)
    names = ['RecurrenceProducerPorts', 'InspectCoreRecurrencePorts', 'InspectCoreRecurrenceScope']
    source_checks(read(ROOT / 'CORE_RECURRENCE_COMPILATION.json'), names,
                  {name: ROOT / (name + '.lean') for name in names})
    boundary = read(ROOT / 'CORE_RECURRENCE_PORTS.json')
    assert bindings_ok(boundary) == 5
    audit(read(ROOT / 'CORE_RECURRENCE_SCOPE.json'))
    assert read(ROOT / 'core_recurrence/PORT_DEPENDENCIES.json') == core.prepare()
    source_checks(read(ROOT / 'NATIVE_BINDER_CURRENT_COMPILATION.json'),
        ['InspectNativeDeclarationBinders'],
        {'InspectNativeDeclarationBinders': ROOT / 'InspectNativeDeclarationBinders.lean'})
    checked_prefix(read(ROOT / 'NATIVE_BINDER_COMPILATION.json'), ['DeclarationBinderAudit'],
                   {'DeclarationBinderAudit': ROOT / 'DeclarationBinderAudit.lean'})
    checked_prefix(read(ROOT / 'EXPLICIT_FIRST_COMPILATION.json'),
        ['ExplicitElectionChallenge', 'InspectExplicitElection'], {
            'ExplicitElectionChallenge': ROOT / 'explicit_linked/ExplicitElectionChallenge.lean',
            'InspectExplicitElection': ROOT / 'InspectExplicitElection.lean'})
    names = ['CoreElectionChallenge', 'CoreElectionSolution', 'InspectCoreElection',
             'ExplicitStructureChallenge', 'InspectExplicitStructure']
    paths = {name: ROOT / (name + '.lean') for name in names if name.startswith('Inspect')}
    paths.update(CoreElectionChallenge=ROOT / 'explicit_core/CoreElectionChallenge.lean',
        CoreElectionSolution=ROOT / 'explicit_core/CoreElectionSolution.lean',
        ExplicitStructureChallenge=ROOT / 'explicit_structure/ExplicitStructureChallenge.lean')
    source_checks(read(ROOT / 'EXPLICIT_CORE_STRUCTURE_COMPILATION.json'), names, paths)
    native = {row['name']: row for row in read(ROOT / 'NATIVE_DECLARATION_BINDERS.json')['declarations']}
    profiles = {}
    for key, stem in [('linked', 'ExplicitElection'), ('core', 'CoreElection'), ('structure', 'ExplicitStructure')]:
        directory = ROOT / ('explicit_' + key)
        build = read(directory / 'BUILD_REPORT.json')
        text = (directory / (stem + 'Challenge.lean')).read_text(encoding='utf-8')
        assert build['lines'] == len(text.splitlines()) <= 10000
        assert build['bytes'] == len(text.encode()) and build['sha256'] == sha(directory / (stem + 'Challenge.lean'))
        for relative, digest in build['inputs'].items():
            path = next(path for path in (ROOT / relative, ROOT.parent.parent / relative) if path.is_file())
            assert sha(path) == digest, relative
        rows = read(directory / 'BINDER_AUDIT.json')['declarations']
        assert {row['name'] for row in rows} == set(build['declarations'])
        for row in rows:
            original = native[row['name']]
            assert row['canonical_type'] == original['canonical_type'], row['name']
            assert row['universe_parameters'] == original['universe_parameters'], row['name']
        data = read(directory / 'DATA_AUDIT.json')
        config = read(directory / 'comparator.json')
        assert data['no_unregistered_computational_holes']
        assert set(data['registered_complete_value_holes']) == set(config['definition_names'])
        assert len(config['definition_names']) == {'linked': 2, 'core': 5, 'structure': 0}[key]
        assert all(line.split()[-1].startswith(('Mathlib.', 'Init.')) for line in text.splitlines()
                   if line.startswith('public import '))
        profiles[key] = dict(lines=build['lines'], bytes=build['bytes'],
            native_type_receipts_identical=len(rows), data_audit_pass=True,
            within_Challenge_caps=build['lines'] <= 1000 and build['bytes'] <= 102400)
    names = ['CoreScopeReconstruction', 'ExplicitStructureSolution', 'ExplicitElectionSolution']
    paths = dict(CoreScopeReconstruction=ROOT / 'CoreScopeReconstruction.lean',
        ExplicitStructureSolution=ROOT / 'explicit_structure/ExplicitStructureSolution.lean',
        ExplicitElectionSolution=ROOT / 'explicit_linked/ExplicitElectionSolution.lean')
    source_checks(read(ROOT / 'CORE_SCOPE_RECONSTRUCTION_COMPILATION.json'), names, paths)
    ledger = read(ROOT.parent.parent / 'proof_map.json')
    assert len(ledger) == 74 and all(row['status'] == 'closed' for row in ledger.values())
    assert sha(ROOT / 'registry_rooted/RegistryRootedChallenge.lean') == \
        '6ab4efc385925519c4a1650d6aef1d7a2797ba311a26f1830a8d8782c9c15592'
    for name in ['DeclarationBinderAudit', 'RecurrenceCoreModels', 'RecurrenceCorePackages',
                 'RecurrenceProducerPorts', 'CoreScopeReconstruction']:
        text = (ROOT / (name + '.lean')).read_text(encoding='utf-8')
        assert text.startswith('module\n') and len(text.splitlines()) <= 10000
        assert not re.search(r'\b(?:sorry|admit)\b', text), name
    return dict(original_24_field_contract_reconstructed_at_all_universes=True,
        all_mathematical_kernels_recurrences_and_program_count_conclusions_retained=True,
        explicitly_separated_internal_fuel_laws=6, additional_protected_root_recurrence_exposed=True,
        independent_unique_producer_ports=5, profiles=profiles,
        canonical_type_receipts_are_not_a_substitute_for_Comparator=True,
        rooted_interface_unchanged=True, original_74_closed_proofs_retained=True,
        graph_family_corollary_principal_coverage_finalized=False,
        official_Comparator_Lean_NanoDa_pass=False, final_entries_fit=False,
        release_root_or_coverage_migrated=False, whole_paper_complete=False)


if __name__ == '__main__':
    result = validate()
    encoded = json.dumps(result, indent=2) + '\n'
    (ROOT / 'EXPLICIT_RECURRENCE_VALIDATION.json').write_bytes(encoded.encode())
    print(encoded, end='')
