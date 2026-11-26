"""Retain audited proof-only source prerequisites in the literal port.

These are derived port manifests, not relabeled raw Lean audit reports.
Some Finite proofs disappear from kernel data closures but remain necessary
to elaborate the unchanged source expression. Their original proofs remain
in the complete supporting audit, and their types are still compared.
"""
from pathlib import Path
import argparse
import hashlib
import json

PERMITTED = {'propext', 'Classical.choice', 'Quot.sound'}
SOURCE_REQUIREMENTS = {
    'ReducibleFlow.Statement.gammaPartitionCensus': ['ReducibleFlow.Statement.gamma_choice_finite', 'ReducibleFlow.Statement.finitePartitionBlock'],
    'ReducibleFlow.Statement.gammaInverseSum': ['ReducibleFlow.Statement.finitePartitions'],
    'ReducibleFlow.Statement.gammaPhysicalCensus': ['ReducibleFlow.Statement.finiteSomewhereGraphs', 'ReducibleFlow.Statement.gammaOrbitFinite'],
    'ReducibleFlow.Statement.gammaDeterminant': ['ReducibleFlow.Statement.gamma_label_iso_finite'],
    'ReducibleFlow.Formal.electionSPSeriesNormalization': [
        'ReducibleFlow.Formal.election_mso_series_ENTIRE_three_boundary_cases',
        'ReducibleFlow.Formal.election_mso_series_ENTIRE_two_pole_cases'],
    'ReducibleFlow.Formal.mergePartition': ['ReducibleFlow.Formal.merge_group_equiv'],
    'ReducibleFlow.Formal.listingFromCover': ['ReducibleFlow.Formal.mem_uniqueList'],
    'ReducibleFlow.Formal.subtypeListing': ['ReducibleFlow.Formal.subtypeVertices_complete'],
    'ReducibleFlow.Formal.predicateListing': ['ReducibleFlow.Formal.predicateCandidates_complete'],
    'ReducibleFlow.Formal.sumListing': ['ReducibleFlow.Formal.nodup_map_on'],
    'ReducibleFlow.Formal.massValueClassListing': [
        'ReducibleFlow.Formal.sorted_mass_values_nodup', 'ReducibleFlow.Formal.nodup_map_on'],
    'ReducibleFlow.Formal.standaloneUnlabeledWordProfile': ['ReducibleFlow.Formal.nat_member_le_list_sum'],
    'ReducibleFlow.Formal.markedLevelChildBlock': ['ReducibleFlow.Formal.sameSCC_refl'],
    'ReducibleFlow.Statement.focusPortalMass': ['ReducibleFlow.Statement.focus_portals_finite'],
    'ReducibleFlow.Statement.layerKernel': ['ReducibleFlow.Statement.layer_configurations_finite'],
    'ReducibleFlow.Statement.layerRowKernel': ['ReducibleFlow.Statement.layer_rows_finite'],
    'ReducibleFlow.Statement.coreFrameProduct': ['ReducibleFlow.Statement.core_listing_finite'],
    'ReducibleFlow.Statement.corePopulationProduct': ['ReducibleFlow.Statement.core_listing_finite'],
    'ReducibleFlow.Statement.sShift': ['ReducibleFlow.Formal.RationalSeries'],
}


def audit_ok(report):
    assert report['permitted_axioms_only'] is True
    assert [row['name'] for row in report['root_axioms']] == report['roots']
    assert all(set(row['axioms']) <= PERMITTED for row in report['root_axioms'])


def augment(main, support, additional=()):
    audit_ok(main)
    rows = {row['name']: row for row in main['declarations']}
    assert len(rows) == len(main['declarations'])
    pool = {}
    for report in (support, *additional):
        audit_ok(report)
        assert len(report['declarations']) == len({row['name'] for row in report['declarations']})
        for row in report['declarations']:
            name = row['name']
            if name in pool:
                assert pool[name]['kind'] == row['kind'] and pool[name]['source_module'] == row['source_module']
                assert set(pool[name]['dependencies']) == set(row['dependencies'])
            else:
                pool[name] = row
    for name in rows.keys() & pool.keys():
        assert rows[name]['source_module'] == pool[name]['source_module'], name
        assert rows[name]['kind'] == pool[name]['kind'], name
        assert set(rows[name]['dependencies']) == set(pool[name]['dependencies']), name
    prerequisites = []
    for owner, required in SOURCE_REQUIREMENTS.items():
        if owner in rows or any(name.startswith(owner+'.') for name in rows):
            prerequisites.extend(required)
    added, queue = [], list(dict.fromkeys(prerequisites))
    while queue:
        name = queue.pop(0)
        if name in rows:
            continue
        assert name in pool, ('Unaudited source prerequisite', name)
        row = pool[name]
        rows[name] = row
        added.append(name)
        queue.extend(dependency for dependency in row['dependencies']
            if dependency.startswith('ReducibleFlow.') and dependency not in rows)
    result = dict(main, declarations=list(rows.values()))
    result['port_derivation'] = dict(
        raw_main_roots_preserved=True, raw_main_declarations_preserved=True,
        original_roots=main['roots'], added_source_dependencies=added,
        supporting_roots=support['roots'], raw_Lean_report=False,
        additional_audited_roots=[report['roots'] for report in additional],
        note='Only current audited supporting declarations supplement lexical source prerequisites; principal roots and all original data bodies remain unchanged.')
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('principal', type=Path)
    parser.add_argument('support', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--source-audit', type=Path, action='append', default=[])
    args = parser.parse_args()
    result = augment(json.loads(args.principal.read_text(encoding='utf-8')),
        json.loads(args.support.read_text(encoding='utf-8')),
        [json.loads(path.read_text(encoding='utf-8')) for path in args.source_audit])
    result['port_derivation']['input_sha256'] = {
        str(path.name): hashlib.sha256(path.read_bytes()).hexdigest()
        for path in (args.principal, args.support, *args.source_audit, Path(__file__))}
    args.output.write_bytes((json.dumps(result, indent=2)+'\n').encode('utf-8'))
    print(json.dumps(result['port_derivation']['added_source_dependencies'], indent=2))
