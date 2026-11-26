"""Versioned binding for actual tree parent-to-child incidence preservation."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, ast, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, REPO, require, FROZEN, digest
# Preload an immutable ancestor to keep Python import nesting bounded.
# All original recursive products/equality guards still execute below.
import source_caller_root1_key_binding
import source_rebuild_existing_rows_binding
import source_caller_constructed_nontree_deletion_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.snapshotParentChildReverse_freshNode', 'LNF.Reducible.DfsD3.snapshotParentChildReverse_addEdge', 'LNF.Reducible.DfsD3.sourceTreeAddNode_parentChildReverse', 'LNF.Reducible.DfsD3.sourceTreeAddEdge_parentChildReverse']
def products():
    name = 'CALLER_CONSTRUCTED_NONTREE_DELETION_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceTreeParentChildReverse'] + list(json.loads(raw)['lean_modules_sha256'])
    dfsRaw=(REPO/'dfs.py').read_bytes()
    require(hashlib.sha256(dfsRaw).hexdigest()==FROZEN['dfs.py'],'Frozen DFS source changed')
    functions={n.name:n for n in ast.parse(dfsRaw).body if isinstance(n,ast.FunctionDef)}
    insertionNames=[a.arg for a in functions['do_inc_add_edge_dfs'].args.args]
    deletionNames=[a.arg for a in functions['do_dec_remove_edge_dfs'].args.args]
    require(insertionNames==['succ','dfs_tree','dfs_int','dfs_revint','x','y'],'Insertion parameter binding differs')
    require(deletionNames==['succ','pred','dfs_tree','dfs_int','dfs_revint','x','y'],'Deletion parameter binding differs')
    callerRaw=(REPO/'lnf/lnf_verify.py').read_bytes()
    require(hashlib.sha256(callerRaw).hexdigest()=='1bf2a30c04db4af315e9c05901ccf92c7c2f2f7c29ddaebc96556cdc3cd3a094','Frozen caller changed')
    timing=next(n for n in ast.parse(callerRaw).body if isinstance(n,ast.FunctionDef) and n.name=='timing_inc_dec_reducible_lnf')
    template=ast.parse('lambda x, y, root, succ, pred, data, _: dfs.do_inc_add_edge_dfs(succ, data[0], data[1], data[2], x, y)',mode='eval').body
    require(any(isinstance(n,ast.Lambda) and digest(n)==digest(template) for n in ast.walk(timing)),'Literal reducible DFS caller operands differ')
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'literal_insertion_parameters': insertionNames, 'literal_deletion_parameters': deletionNames,
        'literal_caller_lambda_ast_sha256': digest(template), 'literal_caller_source_sha256': hashlib.sha256(callerRaw).hexdigest(),
        'domain': 'SnapshotParentChildReverse requires every integer parent entry to have its child in the corresponding stored row. Fresh-node preservation assumes BEFORE reverse incidence, node-child absence and an existing root row. Edge preservation assumes BEFORE reverse incidence and existing root/source rows; it needs neither uniqueness nor desired parent outcome. Native wrappers retain existing indexed ownership, actual fields, typed payloads and actual run premises. This is preservation at construction primitives, not a completed legal-history invariant.',
        'closed_clause': 'Four roots establish reverse parent-to-child incidence for exact fresh-node and edge payload updates and their actual native Tree.add_node/Tree.add_edge runs. Fresh registration appends the new child at the virtual root; real edge adoption removes it there and appends at the source. Virtual-root edge calls preserve child/parent dictionaries. Native output views are derived from executed writes, with no AFTER premise.',
        'residual': 'Next sourceRebuildScan_parentChildReverse: combine current joint key-domain/child-parent views with reverse incidence and induct over actual scan constructors using the new native primitive results. Then derive seed base and prepare/while/whole-rebuild propagation before caller interpretation. Jungle/clock correspondence, timestamp ordering, acyclicity, sorted traversal, arbitrary legal histories, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'TREE_PARENT_CHILD_REVERSE_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Tree parent-child reverse binding changed')
    print('Tree parent-child reverse source binding passed; whole scopes partial.')
if __name__=='__main__':main()
