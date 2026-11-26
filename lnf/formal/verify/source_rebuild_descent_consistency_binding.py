"""Versioned binding for actual descent child parent consistency."""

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
import source_tree_edge_consistency_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceTreeAddEdge_virtualRootRead', 'LNF.Reducible.DfsD3.sourceRebuildTuplePush_childData', 'LNF.Reducible.DfsD3.sourceRebuildDescend_childParentConsistency']
def products():
    name = 'TREE_EDGE_CONSISTENCY_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildDescentConsistency'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Actual SourceRebuildDescendRun over BEFORE maintained storage, exact root/succ/pred/root_succ reads and native types, partial child-list snapshot, root/parent rows, child/parent absence, old consistency/unique lists and privately owned stack. Node/edge allocation and native writes derive every intermediate row/field/type; final partial rows use actual extended dictionary order.',
        'closed_clause': 'Actual descent composes fresh-node and edge partial native payloads, consistency and uniqueness. The edge root is derived from its executed header and preserved constructor field. Both actual tuple pushes frame all child-list contents and parent dictionary data; stack separation follows ordinary indexed ownership. Three roots; no desired AFTER or SourceOuterMemory premise.',
        'residual': 'Next sourceTreeAddNode_childParentKeyDomain: derive equal child/parent missing-key domains and exact fresh-key extension from actual node data; bind constructed keys to actual visited values plus the sole fresh None pending child. Reuse sourceRebuildPrepare_visitedMembership and pending tuples/debt to derive unvisited scan child absence before whole-loop consistency. Semantic Jungle/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_DESCENT_CONSISTENCY_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild descent consistency binding changed')
    print('Rebuild descent consistency source binding passed; whole scopes partial.')
if __name__=='__main__':main()
