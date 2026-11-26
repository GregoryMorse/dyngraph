"""Validate native evidence for the constrained named-implementation boundary.

This is not a Palomar fit/Comparator report. The rooted interface is frozen;
only a fully specified implementation may later be abstracted in a Challenge.
"""
from pathlib import Path
import argparse
import hashlib
import json
from validate_registry_scope import source_checks

ROOT = Path(__file__).resolve().parent
PERMITTED = {'propext', 'Quot.sound', 'Classical.choice'}


def read(name):
    return json.loads((ROOT / name).read_text(encoding='utf-8'))


def audit(report):
    assert report['permitted_axioms_only'] is True
    assert [row['name'] for row in report['root_axioms']] == report['roots']
    assert all(set(row['axioms']) <= PERMITTED for row in report['root_axioms'])
    names = [row['name'] for row in report['declarations']]
    assert len(names) == len(set(names))


def bindings_ok(report):
    native = report['native_audit']
    audit(native)
    bindings = report['bindings']
    assert bindings
    implementations = {row['implementation'] for row in bindings}
    assert len(implementations) == len(bindings)
    for row in bindings:
        assert row['typed_satisfaction_and_uniqueness_checked'] is True
        assert {row['implementation'], row['satisfaction'], row['uniqueness']} <= set(native['roots'])
        closure = row['specification_closure']
        audit(closure)
        assert closure['roots'] == [row['specification']]
        # A specification which just refers to the implementation, including
        # indirectly through an alias, is not an independent characterization.
        assert not implementations & {item['name'] for item in closure['declarations']}
        assert not implementations & set(row['implementation_type_dependencies'])
    assert set(report['principal_roots']) <= set(native['roots'])
    return len(bindings)


def validate():
    receipts = [
        ('PROOF_ERASED_COMPILATION.json', ['ProofErasedStatementAudit', 'InspectProofErasedPrincipal']),
        ('PROOF_ERASURE_CONTROLS_COMPILATION.json', ['ProofErasureAuditControls']),
        ('LEVEL_RECURRENCE_COMPILATION.json',
         ['LevelRecurrenceCharacterization', 'InspectLevelRecurrenceCharacterization']),
        ('SPECIFIED_LEVEL_VALUE_COMPILATION.json',
         ['SpecifiedValueStatementAudit', 'InspectSpecifiedLevelValue']),
    ]
    for filename, modules in receipts:
        source_checks(read(filename), modules, {name: ROOT / (name + '.lean') for name in modules})
    for old, current in [
        ('registry_scope_evidence/STRUCTURE_DEPENDENCIES.json', 'PROOF_ERASED_STRUCTURE_DEPENDENCIES.json'),
        ('coordinate_principal/STATEMENT_DEPENDENCIES.json', 'PROOF_ERASED_PRINCIPAL_DEPENDENCIES.json'),
    ]:
        before, after = read(old), read(current)
        audit(before)
        audit(after)
        assert before['roots'] == after['roots']
        assert before['root_axioms'] == after['root_axioms']
        previous = {row['name']: row for row in before['declarations']}
        present = {row['name']: row for row in after['declarations']}
        assert set(present) <= set(previous)
        assert all(previous[name]['kind'] != 'definition' for name in set(previous) - set(present))
        assert after['declaration_types_traversed_without_erasure'] is True
        assert after['nonproof_computation_erased'] is False
    controls = read('PROOF_ERASURE_CONTROL_ERASED.json')
    audit(controls)
    prefix = 'ReducibleFlow.Statement.erasureControl'
    control_names = {row['name'] for row in controls['declarations']}
    assert {prefix + name for name in ('Result', 'Data', 'Branch', 'Predicate')} <= control_names
    assert prefix + 'Data._proof_1' not in control_names
    recurrence = read('LEVEL_RECURRENCE_DEPENDENCIES.json')
    audit(recurrence)
    assert len(recurrence['roots']) == 4
    bindings = read('SPECIFIED_LEVEL_VALUE_DEPENDENCIES.json')
    count = bindings_ok(bindings)
    assert count == 1
    assert bindings['bindings'][0]['implementation'] == 'ReducibleFlow.Statement.populationTowerLevelValue'
    rooted = ROOT / 'registry_rooted/RegistryRootedChallenge.lean'
    assert hashlib.sha256(rooted.read_bytes()).hexdigest() == \
        '6ab4efc385925519c4a1650d6aef1d7a2797ba311a26f1830a8d8782c9c15592'
    return dict(
        native_compilation_and_full_original_proof_axiom_audit_pass=True,
        complete_level_recurrence_existence_uniqueness_and_characterization_proved=True,
        typed_named_value_bindings=count,
        specifications_independent_of_registered_implementation_values=True,
        original_principal_root_sets_and_axiom_sets_unchanged=True,
        proof_erasure_removed_no_computational_definitions=True,
        rooted_interface_unchanged=True,
        independent_named_Challenge_built=False,
        official_Comparator_Lean_NanoDa_pass=False,
        remaining_entries_fit=False, whole_paper_complete=False,
    )


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = validate()
    encoded = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_bytes(encoded.encode('utf-8'))
    print(encoded, end='')
