"""Versioned binding for actual caller acyclicity and paper spans."""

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
import source_whole_rebuild_parent_acyclic_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.graphHierarchy_parentRank', 'LNF.Reducible.DfsD3.hybridParentRank_noBackPath', 'LNF.Reducible.DfsD3.hybridParentRank_rooted', 'LNF.Reducible.DfsD3.hybridRooted_paperSpans', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_constructedAcyclicHierarchy']
def products():
    name = 'WHOLE_REBUILD_PARENT_ACYCLIC_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceCallerAcyclicHierarchy'] + list(json.loads(raw)['lean_modules_sha256'])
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
        'domain': 'Actual root1 initialization, fixed covered vertices, chronological paired seed edges, literal source allocation and finite owned native rebuild. Native final rank is decoded through the same actual parent dictionary, tree label and indexed ownership. Rootedness uses the previously derived nil-only-virtual-root property. The exact paper parent map and its spans are conclusions; no desired AFTER reads, SourceOuterMemory, semantic rank, spans, Jungle or clock premise.',
        'closed_clause': 'Five roots decode the native strict parent rank on the actual caller hierarchy, exclude semantic return paths and derive root reachability by strong induction on that rank and the unique nil root. The exact paper parent map is constructed with tree.parent(some v)=some(parent v), and every real vertex is reached from None using LNF.parentEdge. The caller theorem jointly concludes bidirectional incidence, rank, no-return paths, rootedness and the paper spans clause.',
        'residual': 'Next sourceRebuildWhile_clockEntryBounds: track every present interval timestamp below the current native clock through actual assignments and increments, then derive parent_pre strictness and event uniqueness on the same caller layout. The constructed semantic rank is not the DFS pre clock. Jungle interval_valid, pre/post injectivity, laminarity, distinct events and ancestry_intervals remain open, as do sorted traversal, arbitrary legal histories, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_ACYCLIC_HIERARCHY_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Caller acyclic hierarchy binding changed')
    print('Caller acyclic hierarchy source binding passed; whole scopes partial.')
if __name__=='__main__':main()
