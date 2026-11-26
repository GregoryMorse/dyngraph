"""Versioned binding for actual caller constructed clock memory."""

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
import source_caller_constructed_outer_memory_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceDeletionLiteral_nativeNonTree_outerMemory', 'LNF.Reducible.DfsD3.sourceDeletionLiteral_nativeNonTree_frame', 'LNF.Reducible.DfsD3.sourceDeletionLiteral_nativeNonTree_allFields', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_constructedNonTreeGuardFrame']
def products():
    name = 'CALLER_CONSTRUCTED_OUTER_MEMORY_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceDeletionNativeNonTreeFrame', 'SourceCallerConstructedNonTreeDeletion'] + list(json.loads(raw)['lean_modules_sha256'])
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
        'domain': 'Generic source step uses BEFORE current outer reads and parent inequality, not a desired outcome. Constructed caller discharges those reads from actual root1 initialization, fixed covered vertices, chronological paired seed edges, finite native rebuild and returned tuple. Arbitrary deletion suffix is excluded by the actual guard. The decoded parent condition has not yet been identified with a paper Jungle across arbitrary legal histories.',
        'closed_clause': 'Actual literal deletion excludes its arbitrary suffix when the current decoded parent differs from source. Fresh visited allocation and inert definitions preserve SourceOuterMemory, semantic tree, every old object, all tree attributes and every subscript/alias read. Caller construction plus literal pred binding discharges the memory input and exposes the result for every actual non-tree deletion run. Four roots; no AFTER equality or SourceOuterMemory premise in the constructed caller theorem.',
        'residual': 'Next sourceTreeAddEdge_parentChildReverse: track parent-to-child incidence under the actual fresh-child edge append, then propagate through seed/scan/while using existing joint constructed-key views. Required to connect constructed HybridTree to a paper Jungle; one-direction GraphHierarchy does not suffice. All17 constructed-entry reads now derived, but arbitrary legal-history preservation and Jungle/clock correspondence remain open. Timestamp correspondence/order, time/window, acyclicity, sorted traversal, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_CONSTRUCTED_NONTREE_DELETION_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Caller constructed non-tree deletion binding changed')
    print('Caller constructed non-tree deletion source binding passed; whole scopes partial.')
if __name__=='__main__':main()
