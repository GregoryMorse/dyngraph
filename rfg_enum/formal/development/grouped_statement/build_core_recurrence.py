"""Prune only the bodies of five completely specified implementation ports.

The principal core retains all contraction, kernel, terminal/fan and program
count conclusions. Its six internal fuel laws are retained in exact support.
"""
from pathlib import Path
import hashlib
import json
import subprocess
import sys
import argparse
import prepare_sigma_port_report as prerequisites
from validate_specification_boundary import bindings_ok

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'core_recurrence'


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def prepare(kernel=False):
    if kernel:
        from compose_kernel_ports import compose
        report = compose()
    else:
        report = read(ROOT / 'CORE_RECURRENCE_PORTS.json')
    assert bindings_ok(report) == (6 if kernel else 5)
    native = report['native_audit']
    rows = {row['name']: dict(row) for row in native['declarations']}
    for port in report['bindings']:
        rows[port['implementation']]['dependencies'] = port['implementation_type_dependencies']
    seen = set()

    def visit(name):
        if not name.startswith('ReducibleFlow.') or name in seen:
            return
        assert name in rows, name
        seen.add(name)
        for child in rows[name]['dependencies']:
            visit(child)

    for name in native['roots']:
        visit(name)
    main = dict(native, declarations=[row for name, row in rows.items() if name in seen])
    support = read(ROOT / 'registry_scope_evidence/SUPPORT_DEPENDENCIES.json')
    extras = [read(ROOT / 'registry_scope_evidence/PORT_PREREQUISITES.json'),
              read(ROOT / 'stock_characterized/SIGMA_SOURCE_DEPENDENCIES.json'),
              read(ROOT / 'AUTHOR_RECURRENCE_DEPENDENCIES.json')]
    # The new native inspector erases proof subterms. Reuse the full earlier
    # audited prerequisites when shared declarations occur in both reports;
    # add proof dependencies back, never remove a computed dependency.
    pool = {row['name']: row for item in (support, *extras) for row in item['declarations']}
    implementations = {port['implementation'] for port in report['bindings']}
    additions = []
    for index, row in enumerate(main['declarations']):
        if row['name'] in pool and row['name'] not in implementations:
            raw = pool[row['name']]
            assert row['source_module'] == raw['source_module'], row['name']
            assert set(row['dependencies']) <= set(raw['dependencies']), row['name']
            main['declarations'][index] = dict(raw)
            additions.append(row['name'])
    def without_bound_bodies(item):
        return dict(item, declarations=[row for row in item['declarations']
                                        if row['name'] not in implementations])
    support = without_bound_bodies(support)
    extras = [without_bound_bodies(item) for item in extras]
    extra_rules = {
        'ReducibleFlow.Formal.sccSetoid': ['ReducibleFlow.Formal.sameSCC_' + s
                                         for s in ('refl', 'symm', 'trans')],
        'ReducibleFlow.Formal.permutationOrbitSetoid': [
            'ReducibleFlow.Formal.same_permutation_orbit_' + s for s in ('refl', 'symm', 'trans')],
        'ReducibleFlow.Formal.finListing': ['ReducibleFlow.Formal.finRange_nodup'],
        'ReducibleFlow.Formal.numericCycleProfilePermutation': [
            'ReducibleFlow.Formal.numeric_cycle_profile_index_positive'],
        'ReducibleFlow.Formal.permutationOrbitRepresentative': [
            'ReducibleFlow.Formal.permutation_orbit_representative_exists'],
        'ReducibleFlow.Formal.cyclicAtlasOrbitIndexLabels': [
            'ReducibleFlow.Formal.cyclic_atlas_orbit_iff_index'],
        'ReducibleFlow.Statement.orbitProfile': [
            'ReducibleFlow.Statement.orbit_multiplicity_zero',
            'ReducibleFlow.Statement.orbit_multiplicity_outside'],
        'ReducibleFlow.Statement.twoRootMass': ['ReducibleFlow.Statement.finiteTwoRootGraphs'],
        'ReducibleFlow.Statement.compiledSomeElectionNumerator': ['ReducibleFlow.Statement.cycle_partition_finite'],
        'ReducibleFlow.Statement.bareEveryElectionNumerator': ['ReducibleFlow.Statement.cycle_partition_finite'],
    }
    rules = prerequisites.base.SOURCE_REQUIREMENTS
    assert not extra_rules.keys() & rules.keys()
    old_cover = list(rules['ReducibleFlow.Formal.listingFromCover'])
    rules['ReducibleFlow.Formal.listingFromCover'] = old_cover + ['ReducibleFlow.Formal.uniqueList_nodup']
    rules.update(extra_rules)
    try:
        derived = prerequisites.augment(main, support, extras)
    finally:
        for name in extra_rules:
            del rules[name]
        rules['ReducibleFlow.Formal.listingFromCover'] = old_cover
    derived['port_derivation']['literal_equivalence_proof_prerequisites'] = extra_rules
    derived['port_derivation']['proof_prerequisites_restored_from_full_audit'] = additions
    derived['named_port_derivation'] = dict(
        raw_Lean_report=False, body_substitution_only_at_registered_unique_ports=True,
        bindings=report['bindings'], principal_roots=report['principal_roots'],
        native_root_set_preserved=True,
        input_sha256=hashlib.sha256((ROOT / 'CORE_RECURRENCE_PORTS.json').read_bytes()).hexdigest())
    return derived


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--kernel', action='store_true')
    arguments = parser.parse_args()
    if arguments.kernel:
        OUT = ROOT / 'candidate_kernel'
    OUT.mkdir(exist_ok=True)
    derived = prepare(arguments.kernel)
    path = OUT / 'PORT_DEPENDENCIES.json'
    path.write_bytes((json.dumps(derived, indent=2) + '\n').encode())
    subprocess.run([sys.executable, str(ROOT / 'build_mathematical_interface.py'),
        '--formal', str(ROOT.parent.parent), '--report', str(path), '--output', str(OUT),
        '--challenge', 'CoreLiteralChallenge', '--solution', 'CoreLiteralSolution',
        '--proof-module', 'RecurrenceProducerPorts'], check=True)
    # Only the native declaration inventory is needed for the parameter
    # receipt generator. Do not retain an uncompiled literal rendering whose
    # five implementation bodies deliberately have pruned dependencies.
    inventory = read(OUT / 'BUILD_REPORT.json')
    inventory.update(control_source_retained=False, standalone_compilation_run=False,
        purpose='Native declaration inventory and size-only literal control; not passing verification evidence.')
    (OUT / 'INVENTORY.json').write_bytes((json.dumps(inventory, indent=2) + '\n').encode())
    assert OUT.resolve().is_relative_to(ROOT.resolve())
    for filename in ('CoreLiteralChallenge.lean', 'CoreLiteralSolution.lean', 'comparator.json', 'BUILD_REPORT.json'):
        target = OUT / filename
        assert target.is_file() and not target.is_symlink()
        target.unlink()
