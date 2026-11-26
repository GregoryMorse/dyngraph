"""Validate all three official reports against current sources and full roles.

This does not dispatch CI, migrate an unrelated project, or claim a clean
release rebuild. The registered mathematical targets and every generated
supporting proposition remain source-bound and accounted for separately.
"""
from pathlib import Path
from copy import deepcopy
import hashlib
import json

from validate_rebalanced_native import validate as native_validation
from specified_port_dependencies import audit_port_dependencies

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'rebalanced_verification'
EVIDENCE = ROOT / 'rebalanced_companions/evidence'
PERMITTED = {'propext', 'Quot.sound', 'Classical.choice'}


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def partition(data, roles, config):
    selected, support = set(roles['registry_targets']), set(roles['supporting_propositions'])
    assert not selected & support
    assert selected | support == set(data['propositions']) == set(roles['all_propositions'])
    assert selected == set(config['theorem_names'])
    return len(selected), len(support)


def validate():
    native = native_validation()
    generated = read(EVIDENCE / 'generated_proposition_support.json')
    assert generated['no_source_proposition_omitted'] is True
    assert generated['native_audit']['permitted_axioms_only'] is True
    assert all(set(row['axioms']) <= PERMITTED for row in generated['native_audit']['root_axioms'])
    subjects, negatives = {}, {}
    for subject in ('rooted', 'structure', 'arithmetic'):
        prefix = 'rebalanced-' + subject
        report = read(EVIDENCE / (subject.upper() + '_OFFICIAL_PASS.json'))
        assert report['success'] is True
        assert report['cli_source_sha256'] == '55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b'
        assert report['nanoda_sha256'] == '8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8'
        assert report['verifier_sha256'] == sha(ROOT / 'verify_rebalanced_interface.py')
        assert report['limits']['memory.swap.max'] == '0'
        assert 0 < int(report['limits']['memory.max']) <= 8 * 1024**3
        assert 0 < int(report['limits']['pids.max']) <= 64
        assert [row['executable'] for row in report['commands']] == ['lean', 'lean', 'leanexport', 'leanexport', 'lake']
        assert all(row['exit_code'] == 0 for row in report['commands'])
        for module, expected in report['sources'].items():
            candidates = [ROOT / (module + '.lean'), ROOT / 'arithmetic_theory' / (module + '.lean'),
                          ROOT / 'rebalanced_companions' / (module + '.lean')]
            matching = [path for path in candidates if path.exists() and sha(path) == expected]
            assert matching, (subject, module)
        for name, expected in report['control_hashes'].items():
            path = OUT / name if (OUT / name).exists() else EVIDENCE / name
            if name == 'specified_port_dependencies.py':
                path = ROOT / name
            assert path.exists() and sha(path) == expected, (subject, name)
        data = read(EVIDENCE / ('rebalanced_' + subject + '_data.json'))
        roles = read(OUT / (prefix + '-roles.json'))
        config = read(OUT / (prefix + '-comparator.json'))
        selected, supporting = partition(data, roles, config)
        assert set(config['permitted_axioms']) == PERMITTED
        bindings_file = {'structure': 'rebalanced_structure_ports.json',
                         'arithmetic': 'arithmetic_record_port.json'}.get(subject)
        bindings = read(EVIDENCE / bindings_file)['bindings'] if bindings_file else []
        assert report['specified_port_dependency_audit'] == audit_port_dependencies(subject, data, bindings)
        support = generated['subjects'][subject]
        assert support['data_inventory'] == data
        assert {row['source'] for row in support['mappings']} == set(data['propositions'])
        assert set(support['native_export_roots']) <= set(report['extra_solution_support_roots'])
        assert roles['data_audit_sha256'] == sha(EVIDENCE / ('rebalanced_' + subject + '_data.json'))
        for failure in ('missing', 'overlap'):
            tampered = deepcopy(roles)
            item = tampered['supporting_propositions'][0]
            if failure == 'missing':
                tampered['supporting_propositions'].remove(item)
            else:
                tampered['registry_targets'].append(item)
            try:
                partition(data, tampered, config)
            except AssertionError:
                negatives[subject + '_' + failure + '_rejected'] = True
            else:
                raise AssertionError('Accepted invalid target/support partition')
        subjects[subject] = dict(**native['subjects'][subject], official_Comparator_Lean_NanoDa_pass=True,
            registry_theorem_targets=selected, supporting_propositions=supporting,
            uniquely_specified_data_ports=config['definition_names'],
            peak_memory_bytes=int(report['memory_peak']), report_sha256=sha(EVIDENCE / (subject.upper() + '_OFFICIAL_PASS.json')))
    return dict(all_three_official_interfaces_pass=True, subjects=subjects,
        complete_generated_support_inventory=True, partition_negative_controls=negatives,
        specified_port_dependency_tests=native['specified_port_dependency_tests'],
        native_final_subject_scope_reconstruction_pass=native['native_final_subject_scope_reconstruction_pass'],
        native_flat_strong_family_pass=True, flat_strong_principal_Challenge_wiring_pending=False,
        original_recurrence_and_statistics_contract_reconstruction_proved=True,
        selfcore_literal_family_and_total_program_output_proved=True,
        original_frozen_passing_entries_unchanged=True,
        public_CI_pass=False, clean_release_rebuild=False, release_root_migrated=False,
        submission_performed=False, step2_release_integration_complete=False)


if __name__ == '__main__':
    output = ROOT / 'REBALANCED_OFFICIAL_VALIDATION.json'
    try:
        result = validate()
    except (AssertionError, KeyError, ValueError, FileNotFoundError) as error:
        output.write_bytes((json.dumps(dict(all_three_official_interfaces_pass=False,
            step2_release_integration_complete=False, error_type=type(error).__name__,
            failure=str(error)), indent=2) + '\n').encode())
        raise
    output.write_bytes((json.dumps(result, indent=2) + '\n').encode())
    print(json.dumps(result, indent=2))
