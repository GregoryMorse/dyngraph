"""Versioned binding for actual edge partial payloads and consistency."""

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
import source_tree_constructor_node_consistency_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.snapshotChildLists_rootAppendFrame', 'LNF.Reducible.DfsD3.treeAddCore_data', 'LNF.Reducible.DfsD3.sourceTreeAddEdge_data', 'LNF.Reducible.DfsD3.snapshotChildParentConsistency_addEdge', 'LNF.Reducible.DfsD3.snapshotUniqueChildLists_addEdge', 'LNF.Reducible.DfsD3.sourceTreeAddEdge_childParentConsistency']
def products():
    name = 'TREE_CONSTRUCTOR_NODE_CONSISTENCY_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceTreeEdgeData','SourceTreeEdgeConsistency'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Native default edge operation over BEFORE maintained storage, exact succ/pred/root_succ fields, parent/root-array types, partial SnapshotDictionaryLists and actual root/source rows. Consistency/uniqueness use BEFORE invariants; the old virtual-parent value is derived from execution. Partial rows allow vertices not yet constructed. First-occurrence remove requires duplicate-free lists.',
        'closed_clause': 'Actual default Tree.add_edge derives its unparented guard from the executed header and computes all partial child/parent payloads: virtual root_succ append preserves these rows; real root erase/source append/parent write changes exactly the derived rows and preserves dictionary order. Old consistency and duplicate-free lists imply new consistency and uniqueness for actual native outputs. Six roots; no AFTER invariant or SourceOuterMemory premise.',
        'residual': 'Next sourceRebuildDescend_childParentConsistency: compose actual fresh-node and edge data/invariants, then frame partial child/parent payloads through executed tuple pushes using passed arrayFrame/dictionaryFrame. Derive child/parent absence from actual visited/pending loop history before whole rebuild consistency. Semantic Jungle/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'TREE_EDGE_CONSISTENCY_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Tree edge consistency binding changed')
    print('Tree edge consistency source binding passed; whole scopes partial.')
if __name__=='__main__':main()
