"""Versioned binding for actual maintained-history reachable child-cell freshness."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
# Preload an immutable ancestor to keep Python import nesting bounded.
# All original recursive products/equality guards still execute below.
import source_caller_root1_key_binding
import source_rebuild_existing_rows_binding
import source_rebuild_child_cell_freshness_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceHeapOccupancyExtension_dictionary', 'LNF.Reducible.DfsD3.sourceHeapOccupancyExtension_array', 'LNF.Reducible.DfsD3.sourceHeapOccupancyExtension_set', 'LNF.Reducible.DfsD3.maintainedHistory_childCellFreshDomain']
def products():
    name = 'REBUILD_CHILD_CELL_FRESHNESS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildChildFreshHistory'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Fixed-vertex rebuild dependency: BEFORE maintained storage, occupancy extension from the explicit baseline and reachable child-cell freshness, plus actual finite maintained history. Fresh child stores derive baseline freshness through actual allocation; deletions restrict reachable rows. Foreign mutations frame the child dictionary by actual owners/types. No desired AFTER freshness, unchanged-after assumption or SourceOuterMemory.',
        'closed_clause': 'Actual finite MaintainedBackendHistory preserves both occupancy extension from an explicit earlier heap and freshness of every cell reached by the child dictionary. All twelve history constructors are covered, including fresh child stores, child/interval/graph deletion, array/set mutation, graph stores and ownership-separated auxiliary writes/deletions.',
        'residual': 'Next sourceBackendSeed_childCellFreshDomain: initialize occupancy extension through actual setup and constructor/seed; use the existing constructor freshness theorem. Then derive sourceWholeRebuild_reachableChildCellsFresh from actual finite rebuild history and return allocation, combine scoped payload decoding and bind actual fixed-vertex caller graph/root enumeration. Semantic Jungle/parent/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_CHILD_FRESH_HISTORY_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild child fresh history binding changed')
    print('Child fresh history source binding passed; whole scopes partial.')
if __name__=='__main__':main()
