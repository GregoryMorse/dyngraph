"""Versioned binding for actual native while and whole rebuild parent entry ordering."""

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
import source_rebuild_scan_entry_order_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildParentVisited_freshNoOutgoing', 'LNF.Reducible.DfsD3.sourceRebuildNext_parentVisited', 'LNF.Reducible.DfsD3.sourceRebuildPop_parentVisited', 'LNF.Reducible.DfsD3.sourceRebuildExitClock_parentVisited', 'LNF.Reducible.DfsD3.sourceRebuildPrepare_parentVisited', 'LNF.Reducible.DfsD3.sourceRebuildDescend_parentVisited', 'LNF.Reducible.DfsD3.sourceRebuildScan_parentVisited', 'LNF.Reducible.DfsD3.sourceRebuildPendingKeyRows_freshGuard', 'LNF.Reducible.DfsD3.sourceRebuildWhile_parentEntryOrder', 'LNF.Reducible.DfsD3.sourceBackendSeed_noIntegerParents', 'LNF.Reducible.DfsD3.sourceBackendSeed_parentEntryFrontier', 'LNF.Reducible.DfsD3.sourceWholeRebuild_parentEntryOrder']
def products():
    name = 'REBUILD_SCAN_ENTRY_ORDER_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildParentVisited', 'SourceRebuildScanParentVisited', 'SourceRebuildWhileEntryOrder', 'SourceWholeRebuildEntryOrder'] + list(json.loads(raw)['lean_modules_sha256'])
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
        'domain': 'Actual SourceWholeRebuildRun with native order=None, BEFORE StorageLive and GraphCellRegistry. Intermediate native tree/dictionary/list rows, pending frontier, typed visited set, clock bounds, interval key domain and ordering are derived from actual seed and propagated through executed source steps. No desired AFTER ordering/reads, no whole-run oracle and no SourceOuterMemory premise. Ordering concerns actual integer parent edges whose endpoints have native entry rows; caller decoding and legal-history scope remain separate.',
        'closed_clause': 'Twelve roots propagate the actual visited-parent frontier through native iterator, pop, exit, preparation, descent and scan. Pending-row provenance and the executed unvisited guard derive fresh-preparation noOutgoing. Actual while induction preserves parent entry ordering, and composition with the empty seed and final tuple allocation closes entry ordering on the complete native rebuild.',
        'residual': 'Next sourceRedSeqRegistration_constructedParentStrict: compose sourceWholeRebuild_parentEntryOrder with actual caller hierarchy and constructed bounded clock-memory decoding; extract integer parent/entry reads and transfer strict inequality to paper vertices. Injectivity, laminarity, distinct events, ancestry_intervals, reverse correspondence, sorted ordering, arbitrary legal histories, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'WHOLE_REBUILD_ENTRY_ORDER_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Whole native rebuild entry ordering binding changed')
    print('Whole native rebuild entry ordering source binding passed; whole scopes partial.')
if __name__=='__main__':main()
