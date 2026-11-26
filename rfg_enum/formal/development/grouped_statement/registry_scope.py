"""Authorized principal/support separation, retaining every original audit root.

Only explicitly classified implementation propositions move to support.
Unclassified roots stay principal. Existing inspectors and evidence are frozen.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
SOURCES = {
    'rooted': 'rooted_enumeration/STATEMENT_DEPENDENCIES.json',
    'structure': 'cardinal_structure_normalized/STATEMENT_DEPENDENCIES.json',
    'statistics': 'dense_statistics/STATEMENT_DEPENDENCIES.json',
}
ROOTED_SUPPORT = {
    'ReducibleFlow.Formal.'+name for name in (
        'rooted_iso_refl', 'rooted_iso_symm', 'rooted_iso_trans',
        'root_exit_iso_refl', 'root_exit_iso_symm', 'root_exit_iso_trans')
} | {'ReducibleFlow.Statement.cycle_vertex_positive'}
STRUCTURE_SUPPORT = {
    'ReducibleFlow.Formal.'+name for name in (
        'same_permutation_orbit_refl', 'same_permutation_orbit_symm', 'same_permutation_orbit_trans',
        'listSigma_nodup', 'mem_listSigma', 'election_mso_series_ENTIRE_three_boundary_cases',
        'election_mso_series_ENTIRE_two_pole_cases', 'election_sp_states_ENTIRE_swap_coordinate_twice')
}
STATISTICS_SUPPORT = {
    'ReducibleFlow.Statement.'+name for name in (
        'gamma_choice_finite', 'gamma_listing_finite', 'gamma_label_iso_finite', 'cycle_partition_finite',
        'finiteSomewhereGraphs', 'finitePartitions', 'grouped_mass_classes_finite',
        'grouped_mass_choices_finite', 'core_listing_finite', 'core_positions_finite',
        'recursive_signatures_finite', 'scalar_records_finite', 'scalar_four_rows_finite',
        'refined_escapes_finite', 'refined_degree_rows_finite', 'refined_fresh_rows_finite',
        'layer_regimes_finite', 'layer_assignments_finite', 'layer_configurations_finite',
        'layer_good_finite', 'layer_prefix_finite', 'layer_positions_finite', 'layer_assemblies_finite',
        'layer_rows_finite', 'focus_forests_finite', 'focus_images_finite', 'focus_assemblies_finite',
        'focus_shape_finite', 'focus_portals_finite')
} | {
    'ReducibleFlow.Formal.'+name for name in (
        'mem_uniqueList', 'uniqueList_nodup', 'subtypeVertices_complete', 'nodup_map_on',
        'mem_sorted_mass_values', 'sorted_mass_values_nodup', 'listProduct_nodup', 'mem_listProduct',
        'listSigma_nodup', 'mem_listSigma', 'sum_map_single_weight',
        'same_permutation_orbit_refl', 'same_permutation_orbit_symm', 'same_permutation_orbit_trans',
        'sameSCC_refl', 'sameSCC_symm', 'sameSCC_trans')
}
HELPERS = {'rooted': ROOTED_SUPPORT, 'structure': STRUCTURE_SUPPORT, 'statistics': STATISTICS_SUPPORT}


def proposition_helper(row, inputs):
    # Public theorem interfaces can appear as proposition-valued axioms
    # ("other") after Lean's module abstraction. The unchanged inspector
    # checks that these are Prop, and audits the full implementation axioms.
    # Additionally require the original declaration to be a theorem; never
    # classify an arbitrary opaque/computational declaration as a helper.
    assert row['kind'] in {'theorem', 'auxiliary_proof', 'other'}, (row['name'], row['kind'])
    relative = Path(row['source_module'].replace('.', '/')+'.lean')
    path = ROOT/relative
    if not path.is_file():
        path = ROOT.parent.parent/relative
    text = path.read_text(encoding='utf-8')
    short = row['name'].rsplit('.', 1)[1]
    pattern = r'(?m)^(?:@\[[^\n]*\]\s+)?(?:(?:public|private|protected)\s+)*(theorem|instance)\s+'+re.escape(short)+r'(?=\s|[:({])'
    hits = list(re.finditer(pattern, text))
    assert len(hits) == 1, ('Not a unique source proposition', row['name'], str(path))
    if hits[0][1] == 'instance':
        header = text[hits[0].end():].split(':=', 1)[0]
        assert re.search(r':\s*Finite\b', header), ('Not a Finite proposition instance', row['name'])
    inputs[path.relative_to(ROOT.parent.parent).as_posix()] = hashlib.sha256(path.read_bytes()).hexdigest()


def ordered_union(groups):
    return list(dict.fromkeys(name for group in groups for name in group))


def expected():
    entries = {}
    inputs = {}
    for identity, relative in SOURCES.items():
        path = ROOT/relative
        data = json.loads(path.read_text(encoding='utf-8'))
        assert data['permitted_axioms_only'] is True
        roots = data['roots']
        assert len(roots) == len(set(roots))
        assert HELPERS[identity] <= set(roots), (identity, HELPERS[identity]-set(roots))
        declarations = {row['name']: row for row in data['declarations']}
        for name in sorted(HELPERS[identity]):
            proposition_helper(declarations[name], inputs)
        principal = [name for name in roots if name not in HELPERS[identity]]
        support = [name for name in roots if name in HELPERS[identity]]
        assert set(principal).isdisjoint(support) and set(principal) | set(support) == set(roots)
        entries[identity] = dict(source_report=relative, original_roots=roots,
            principal_roots=principal, supporting_roots=support)
        inputs[relative] = hashlib.sha256(path.read_bytes()).hexdigest()
    main = ordered_union(entry['principal_roots'] for entry in entries.values())
    support = ordered_union(entry['supporting_roots'] for entry in entries.values())
    # A shared helper can be required by another principal statement. Keeping
    # such a dependency is allowed; no theorem/type is silently erased.
    assert set(main) | set(support) == set(ordered_union(entry['original_roots'] for entry in entries.values()))
    header = ('module\npublic meta import StatementDependencyAudit\n'
        'import all RegistryScopeSolutionRoot\nimport all FocusLayerPackages\n'
        'import all GammaDeterminantCaller\nset_option maxHeartbeats 0\n')
    def inspector(names, target):
        return (header+'#audit_statement [\n'+',\n'.join('  '+name for name in names)+
            '\n] to "'+target+'"\n').encode('utf-8')
    outputs = {'InspectRegistryPrincipal.lean': inspector(main, 'registry_principal_dependencies.json'),
        'InspectRegistrySupport.lean': inspector(support, 'registry_support_dependencies.json')}
    for identity, entry in entries.items():
        outputs['InspectRegistry'+identity.title()+'.lean'] = inspector(
            entry['principal_roots'], 'registry_'+identity+'_dependencies.json')
    inputs[Path(__file__).name] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    plan = dict(
        authorization='2026-11-05: user explicitly approved separating implementation-only helper statements into a complete verified supporting audit, preserving every principal claim and proof.',
        classification='Explicit finite/enumeration/equivalence/coordinate-control propositions only. Unclassified graph/algorithm claims and all data roots remain principal.',
        entries=entries, inputs=inputs, all_original_roots_preserved=True,
        principal_union_roots=main, supporting_union_roots=support,
        generated_sha256={name: hashlib.sha256(value).hexdigest() for name, value in outputs.items()},
        omitted_roots=[], verification_complete=False, registry_entry_complete=False)
    outputs['REGISTRY_SCOPE_PLAN.json'] = (json.dumps(plan, indent=2)+'\n').encode('utf-8')
    return outputs


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    outputs = expected()
    for name, value in outputs.items():
        path = ROOT/name
        if args.check:
            assert path.read_bytes() == value, name
        else:
            path.write_bytes(value)
    plan = json.loads(outputs['REGISTRY_SCOPE_PLAN.json'])
    print(json.dumps({'principal_union_roots': len(plan['principal_union_roots']),
        'support_union_roots': len(plan['supporting_union_roots']),
        'entries': {key: {'principal': len(entry['principal_roots']), 'support': len(entry['supporting_roots'])}
            for key, entry in plan['entries'].items()}, 'omitted_roots': 0}, indent=2))
