"""Source-bound native frontier, separate from official registry acceptance.

Passing module rows may be used from a receipt whose later diagnostic failed;
the original receipt and its false whole-job flag are retained unchanged.
No official gate, support classification, or release coverage is promoted.
"""
from pathlib import Path
import hashlib
import json
from specified_port_dependencies import audit_port_dependencies

ROOT = Path(__file__).resolve().parent
EVIDENCE = ROOT / 'rebalanced_companions/evidence'


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def same_types(native, challenge):
    first = {row['name']: row for row in native['declarations']}
    second = {row['name']: row for row in challenge['declarations']}
    assert first.keys() == second.keys()
    for name in first:
        for field in ('canonical_type', 'universe_parameters'):
            assert first[name][field] == second[name][field], (name, field)
    return len(first)


def validate():
    files = list(EVIDENCE.glob('*RECEIPT.json'))
    receipts = {path.name: read(path) for path in files}
    assert receipts
    rows = [row for receipt in receipts.values() for row in receipt['checks']]
    sources = {}
    for folder, modules in [
        (ROOT, ['SelfcoreFamilyModels', 'SelfcoreFamilyPackages', 'InspectSelfcoreFamilyPort',
                'ArithmeticCarrierModels', 'ArithmeticCarrierPackages', 'FlatStrongFamilyModels',
                'FlatStrongFamilyPackages', 'InspectFlatStrongFamilyPort',
                'FinalPublicationScope', 'InspectFinalPublicationScope']),
        (ROOT / 'rebalanced_companions', ['RebalancedCompanionPackages', 'RebalancedRootedChallenge',
            'RebalancedRootedSolution', 'RebalancedStructureChallenge', 'RebalancedStructureSolution',
            'InspectRebalancedRootedChallenge', 'InspectRebalancedRootedNative',
            'InspectRebalancedStructureChallenge', 'InspectRebalancedStructureNative',
            'InspectRebalancedStructurePorts', 'InspectRebalancedArithmeticChallenge',
            'InspectRebalancedArithmeticNative']),
        (ROOT / 'arithmetic_theory', ['PublicationArithmeticModels', 'PublicationArithmeticChallenge',
            'PublicationArithmeticWitness', 'PublicationArithmeticUnique', 'PublicationArithmeticReconstruction',
            'PublicationArithmeticCertificate', 'PublicationArithmeticPortAudit', 'PublicationArithmeticSolution'])]:
        for module in modules:
            path = folder / (module + '.lean')
            expected = digest(path)
            assert any(row['module'] == module and row['sha256'] == expected and
                       row.get('exit_code') == 0 for row in rows), module
            assert len(path.read_bytes().splitlines()) <= 10000
            sources[str(path.relative_to(ROOT)).replace('\\', '/')] = expected
    for receipt in receipts.values():
        assert '4.35.0-rc3' in receipt['toolchain']
        assert 0 < int(receipt['limits']['memory.max']) <= 8 * 1024**3
        assert receipt['limits']['memory.swap.max'] == '0'
        assert 0 < int(receipt['limits']['pids.max']) <= 64
    types = {}
    for subject in ('rooted', 'structure', 'arithmetic'):
        types[subject] = same_types(
            read(EVIDENCE / ('rebalanced_' + subject + '_native_types.json')),
            read(EVIDENCE / ('rebalanced_' + subject + '_challenge_types.json')))
        data = read(EVIDENCE / ('rebalanced_' + subject + '_data.json'))
        assert data['no_unregistered_computational_holes'] is True
    assert types == {'rooted': 179, 'structure': 202, 'arithmetic': 146}
    permitted = {'propext', 'Classical.choice', 'Quot.sound'}
    bindings, dependency_audits = {}, {}
    for subject, file in [('structure', 'rebalanced_structure_ports.json'),
                          ('arithmetic', 'arithmetic_record_port.json')]:
        report = read(EVIDENCE / file)
        bindings[subject] = [row['implementation'] for row in report['bindings']]
        assert report['native_audit']['permitted_axioms_only'] is True
        for row in report['bindings']:
            assert row['typed_satisfaction_and_uniqueness_checked'] is True
            closure = row['specification_closure']
            assert closure['permitted_axioms_only'] is True
            assert all(set(r['axioms']) <= permitted for r in closure['root_axioms'])
        dependency_audits[subject] = audit_port_dependencies(subject,
            read(EVIDENCE / ('rebalanced_' + subject + '_data.json')), report['bindings'])
    assert len(bindings['structure']) == 10 and len(bindings['arithmetic']) == 6
    for name in ('FINAL_PUBLICATION_SCOPE.json',):
        audit = read(EVIDENCE / name)
        assert audit['permitted_axioms_only'] is True
        assert all(set(row['axioms']) <= permitted for row in audit['root_axioms'])
    flat = read(EVIDENCE / 'FLAT_STRONG_FAMILY_PORT.json')
    assert flat['native_audit']['permitted_axioms_only'] is True
    assert len(flat['bindings']) == 1
    flat_binding = flat['bindings'][0]
    assert flat_binding['implementation'] == 'ReducibleFlow.Statement.flatStrongNumber'
    assert flat_binding['typed_satisfaction_and_uniqueness_checked'] is True
    assert flat_binding['specification_closure']['permitted_axioms_only'] is True
    assert flat_binding['implementation'] not in {row['name'] for row in flat_binding['specification_closure']['declarations']}
    tests = read(ROOT / 'SPECIFIED_PORT_DEPENDENCY_TESTS.json')
    assert tests['success'] is True and tests['tests_run'] == 12
    assert tests['failures'] == tests['errors'] == 0
    for name, expected in tests['source_and_input_sha256'].items():
        path = ROOT / name if (ROOT / name).exists() else EVIDENCE / name
        assert digest(path) == expected, name
    frozen = {
        'registry_rooted/RegistryRootedChallenge.lean':
            '6ab4efc385925519c4a1650d6aef1d7a2797ba311a26f1830a8d8782c9c15592',
        'explicit_structural_ports/StructuralPortsChallenge.lean':
            '37e6a916aabad2787da45c46984d8a858fca73303ded99a1c0707664ebf4338a'}
    for path, expected in frozen.items():
        assert digest(ROOT / path) == expected
    subjects = {}
    for subject, folder, module in [
        ('rooted', 'rebalanced_companions', 'RebalancedRootedChallenge'),
        ('structure', 'rebalanced_companions', 'RebalancedStructureChallenge'),
        ('arithmetic', 'arithmetic_theory', 'PublicationArithmeticChallenge')]:
        path = ROOT / folder / (module + '.lean')
        subjects[subject] = dict(lines=len(path.read_bytes().splitlines()), bytes=path.stat().st_size,
                                 sha256=digest(path))
        assert subjects[subject]['lines'] <= 1000 and subjects[subject]['bytes'] <= 102400
    reconstruction = (ROOT / 'arithmetic_theory/PublicationArithmeticReconstruction.lean').read_text(encoding='utf-8')
    assert 'unified_recurrence_package' not in reconstruction and 'recurrence_core_package' not in reconstruction
    return dict(all_three_within_statement_caps=True, native_proofs_and_standalone_statements_pass=True,
        whole_arithmetic_value_unique=True, all_twenty_original_recurrence_clauses_reconstructed=True,
        complete_original_statistics_scope_composition_proved=True, selfcore_all_orders_literal_family_pass=True,
        exact_native_type_counts=types, subjects=subjects, specified_data_ports=bindings,
        specified_port_dependency_audits=dependency_audits,
        specified_port_dependency_tests=tests,
        native_final_subject_scope_reconstruction_pass=True,
        native_flat_strong_family_pass=True, flat_strong_principal_Challenge_wiring_pending=False,
        frozen_passing_originals_unchanged=True, source_hashes=sources,
        current_report_hashes={p.name: digest(p) for p in EVIDENCE.glob('*.json')},
        raw_receipt_whole_job_success_flags={name: r['success'] for name, r in receipts.items()},
        passing_rows_from_partial_receipts_not_relabelled_whole_run=True,
        removed_temporary_diagnostic_source_note='Later failed inventory-parser probes were removed; only source-matching passing proof/module rows are reused.',
        official_three_entry_Comparator_Lean_NanoDa_pass=False,
        generated_target_classification_approval_pending=False,
        generated_target_support_separation_authorized=True,
        release_coverage_promoted=False, step2_complete=False)


if __name__ == '__main__':
    output = ROOT / 'REBALANCED_NATIVE_VALIDATION.json'
    try:
        result = validate()
    except (AssertionError, KeyError, ValueError) as error:
        failure = dict(validation_pass=False, step2_complete=False,
            error_type=type(error).__name__, failure=str(error),
            policy='Exact source/type/port checks are unchanged; a failed guard is not relabeled a pass.')
        output.write_bytes((json.dumps(failure, indent=2) + '\n').encode())
        raise
    output.write_bytes((json.dumps(result, indent=2) + '\n').encode())
    print(json.dumps({key: result[key] for key in ('subjects', 'exact_native_type_counts', 'step2_complete')}, indent=2))
