"""Versioned binding for actual constructor and fresh node consistency."""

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
import source_caller_rebuild_virtual_root_parent_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.snapshotChildParentConsistency_freshNode', 'LNF.Reducible.DfsD3.snapshotUniqueChildLists_freshNode', 'LNF.Reducible.DfsD3.sourceTreeAddNode_childParentConsistency', 'LNF.Reducible.DfsD3.sourceTreeConstructor_childParentConsistency']
def products():
    name = 'CALLER_REBUILD_VIRTUAL_ROOT_PARENT_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceTreeNodeConsistency','SourceTreeConstructorConsistency'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Constructor uses actual SourceTreeConstructorRun. Fresh node uses BEFORE maintained storage, exact tree/root/pred/root_succ native reads and types, SnapshotDictionaryLists, old consistency/unique lists, missing child/parent keys and actual root row. This partial-row invariant permits not-yet-created vertices; it does not assume all vertex rows already exist.',
        'closed_clause': 'Actual Tree constructor yields the partial native child-list view, Python None parent dictionary, child/parent consistency and duplicate-free lists. Actual fresh-node allocation/row writes/root append preserve consistency and uniqueness from BEFORE snapshot rows and absence. Four roots; no desired AFTER invariant or SourceOuterMemory premise.',
        'residual': 'Next sourceTreeAddEdge_data: derive partial snapshot row transforms through actual virtual append or root removal/source append/parent write, using snapshotChildLists_remove/append and maintained storage. Then prove sourceTreeAddEdge_childParentConsistency and compose actual descent with visited/pending freshness. Semantic Jungle/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'TREE_CONSTRUCTOR_NODE_CONSISTENCY_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Tree constructor node consistency binding changed')
    print('Tree constructor node consistency source binding passed; whole scopes partial.')
if __name__=='__main__':main()
