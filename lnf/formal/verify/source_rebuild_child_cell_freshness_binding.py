"""Versioned binding for actual constructor and insertion reachable child-cell freshness."""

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
import source_whole_rebuild_scoped_payloads_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceHeapOccupancyExtension_refl', 'LNF.Reducible.DfsD3.sourceHeapOccupancyExtension_allocate', 'LNF.Reducible.DfsD3.sourceHeapOccupancyExtension_replace', 'LNF.Reducible.DfsD3.sourceHeapOccupancyExtension_attribute', 'LNF.Reducible.DfsD3.sourceHeapOccupancyExtension_fresh', 'LNF.Reducible.DfsD3.sourceTreeConstructor_childCellFreshDomain', 'LNF.Reducible.DfsD3.sourceTreeAddNode_childCellFreshDomain']
def products():
    name = 'WHOLE_REBUILD_SCOPED_PAYLOADS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildChildCellFreshness'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Fixed-vertex rebuild dependency: BEFORE occupancy extension from the explicit input heap. Constructor uses its actual allocation/field-store sequence with no AFTER reads; node insertion additionally uses BEFORE maintained storage and reachable child-cell freshness. No arbitrary child dictionary replacement, desired AFTER freshness or SourceOuterMemory. Occupancy extension through complete setup/constructor/rebuild history remains to be composed.',
        'closed_clause': 'Actual Tree constructor establishes freshness of every child cell reached from its successor dictionary. Actual default Tree.add_node preserves this reachable-cell domain: the assigned node reaches its freshly allocated cell, retained dictionary entries preserve old freshness, and parent write/root-array append frame the successor dictionary by actual ownership/types. Occupancy extension follows actual allocation, replacement and attribute writes, transporting allocator freshness to an explicit earlier heap.',
        'residual': 'Next maintainedHistory_childCellFreshDomain: compose occupancy extension and reachable child freshness through actual maintained history, whose child stores allocate fresh arrays and whose foreign writes are separated by owners. Initialize occupancy through actual setup/seed and preserve return allocation; derive sourceWholeRebuild_reachableChildCellsFresh. Combine with scoped payload decoding and bind actual fixed-vertex caller graph/root enumeration. Semantic Jungle/parent/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_CHILD_CELL_FRESHNESS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild scoped child payloads binding changed')
    print('Child cell freshness source binding passed; whole scopes partial.')
if __name__=='__main__':main()
