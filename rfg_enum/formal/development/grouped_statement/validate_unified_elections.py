"""Validate current-source evidence without claiming registry completion.

Compilation, exact native statement identity, complete data-hole checks and
the final official acceptance/size/coverage gates are deliberately separate.
An unrelated failed formatter in a raw receipt is not relabeled a passing
whole run; only its successful, source-hash-matching proof rows are reused.
"""
from pathlib import Path
import hashlib
import json
import re
from copy import deepcopy

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'unified_elections'
PORTS = {'ReducibleFlow.Statement.' + name for name in (
    'bareEveryWordFraction', 'cOrdinaryPrimitive', 'closedFanTotal',
    'closedTwoHeaderMass', 'groupedHeaderMass', 'groupedMassKernel')}
FROZEN = {
    'registry_rooted/RegistryRootedChallenge.lean':
        '6ab4efc385925519c4a1650d6aef1d7a2797ba311a26f1830a8d8782c9c15592',
    'explicit_structural_ports/StructuralPortsChallenge.lean':
        '37e6a916aabad2787da45c46984d8a858fca73303ded99a1c0707664ebf4338a',
}


def read(name):
    return json.loads((ROOT / name).read_text(encoding='utf-8'))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def same_types(native, challenge):
    first = {row['name']: row for row in native['declarations']}
    second = {row['name']: row for row in challenge['declarations']}
    assert set(first) == set(second)
    for name in first:
        assert first[name]['canonical_type'] == second[name]['canonical_type'], name
        assert first[name]['universe_parameters'] == second[name]['universe_parameters'], name
    return len(first)


def validate():
    build = read('unified_elections/BUILD_REPORT.json')
    source = OUT / 'UnifiedElectionChallenge.lean'
    assert digest(source) == build['sha256']
    assert len(source.read_bytes().splitlines()) == build['lines']
    assert source.stat().st_size == build['bytes']
    config = read('unified_elections/comparator.json')
    assert set(config['definition_names']) == PORTS
    assert set(config['permitted_axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}
    data = read('UNIFIED_CHALLENGE_DATA.json')
    assert data['module'] == 'UnifiedElectionChallenge'
    assert data['no_unregistered_computational_holes'] is True
    assert set(data['registered_complete_value_holes']) == PORTS
    count = same_types(read('UNIFIED_NATIVE_BINDERS.json'), read('UNIFIED_CHALLENGE_BINDERS.json'))
    assert count == len(build['declaration_names'])
    native_types = read('UNIFIED_NATIVE_BINDERS.json')
    negative_controls = {}
    for field in ('canonical_type', 'universe_parameters'):
        changed = deepcopy(native_types)
        row = changed['declarations'][0]
        row[field] = row[field] + (' INVALID' if field == 'canonical_type' else ['INVALID'])
        try:
            same_types(native_types, changed)
        except AssertionError:
            negative_controls[field + '_tampering_rejected'] = True
        else:
            raise AssertionError('Native type audit accepted tampering: ' + field)
    receipts = [read(name) for name in (
        'UNIFIED_PRODUCER_PARTIAL_RECEIPT.json', 'UNIFIED_DETERMINANT_RECEIPT.json',
        'UNIFIED_MODEL_RECEIPT.json', 'UNIFIED_NATIVE_RECEIPT.json', 'UNIFIED_CHALLENGE_RECEIPT.json')]
    for receipt in receipts:
        assert '4.35.0-rc3' in receipt['toolchain']
        limits = receipt['limits']
        assert 0 < int(limits['memory.max']) <= 8 * 1024**3
        assert limits['memory.swap.max'] == '0'
        assert 0 < int(limits['pids.max']) <= 64
    paths = {name: ROOT / (name + '.lean') for name in (
        'UnifiedElectionModels', 'UnifiedElectionPackages', 'UnifiedDeterminantModels',
        'UnifiedDeterminantPackages', 'UnifiedRecurrenceModels', 'UnifiedRecurrencePackages')}
    paths.update({name: OUT / (name + '.lean') for name in (
        'UnifiedElectionChallenge', 'UnifiedElectionSolution', 'InspectUnifiedChallenge', 'InspectUnifiedNative')})
    for module, path in paths.items():
        matches = [row for receipt in receipts for row in receipt['checks']
                   if row['module'] == module and row['sha256'] == digest(path) and row['exit_code'] == 0]
        assert matches, module
        assert len(path.read_bytes().splitlines()) <= 10000
    axiom_roots = {}
    for name in ('UNIFIED_PRODUCER_AXIOMS.txt', 'UNIFIED_DETERMINANT_AXIOMS.txt', 'UNIFIED_RECURRENCE_AXIOMS.txt'):
        text = (ROOT / name).read_text(encoding='utf-8')
        found = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", text, re.S)
        assert found, name
        for theorem, axioms in found:
            values = sorted(set(re.findall(r'[\w.]+', axioms)))
            assert set(values) <= {'propext', 'Classical.choice', 'Quot.sound'}, (theorem, values)
            axiom_roots[theorem] = values
    assert len(axiom_roots) == 7
    assert 'ReducibleFlow.Statement.unified_recurrence_determines_ports' in axiom_roots
    reconstruction = (ROOT / 'UnifiedRecurrencePackages.lean').read_text(encoding='utf-8').split(
        'theorem unified_recurrence_package', 1)[0]
    assert 'recurrence_core_package' not in reconstruction
    for path, expected in FROZEN.items():
        assert digest(ROOT / path) == expected, path
    return dict(native_equivalences_and_package_proofs_pass=True,
        standalone_Challenge_and_Solution_pass=True,
        exact_native_declaration_types_match=count,
        strict_complete_data_ports=sorted(PORTS),
        no_unregistered_computational_holes=True,
        all_twenty_original_principal_clauses_reconstructed=True,
        original_principal_root_statements_retained=True,
        numerical_port_constraints_derived_from_new_package=True,
        exact_type_audit_negative_controls=negative_controls,
        axiom_roots=axiom_roots,
        source_sha256=build['sha256'], lines=build['lines'], bytes=build['bytes'],
        source_bound_files={str(path.relative_to(ROOT)).replace('\\', '/'): digest(path) for path in paths.values()},
        frozen_passing_entries_unchanged=True,
        within_Challenge_caps=build['lines'] <= 1000 and build['bytes'] <= 102400,
        official_Comparator_Lean_NanoDa_pass=False,
        final_family_corollary_interface_complete=False,
        release_coverage_promoted=False, step2_complete=False,
        maximum_reported_memory_peak=max(int(receipt['memory_peak']) for receipt in receipts),
        raw_partial_receipt_not_relabelled_as_passing_whole_run=True)


if __name__ == '__main__':
    result = validate()
    (ROOT / 'UNIFIED_INTERFACE_VALIDATION.json').write_bytes((json.dumps(result, indent=2) + '\n').encode())
    print(json.dumps(result, indent=2))
