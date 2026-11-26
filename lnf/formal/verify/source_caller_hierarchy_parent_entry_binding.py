"""Versioned binding for hierarchy-derived native deletion entry and non-tree fields."""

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
import source_caller_seeded_history_reads_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.hierarchyMemory_semanticParentEntry', 'LNF.Reducible.DfsD3.sourceSemanticHierarchyCallsDomain_semanticDomain', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_seededHierarchyCalls_firstFiveGraphReads', 'LNF.Reducible.DfsD3.sourceCallerDeletionPrepareRun_hierarchyNonTree', 'LNF.Reducible.DfsD3.sourceDeletionWhole_hierarchyNonTree_fields', 'LNF.Reducible.DfsD3.sourceRedSeqDeletionBinderRun_hierarchyNonTree_fields']
def products():
    name = 'CALLER_SEEDED_HISTORY_READS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceCallerHierarchyParentEntry', 'SourceCallerHierarchyNonTreeFields', 'SourceCallerHierarchyDeletionBinderFields'] + list(json.loads(raw)['lean_modules_sha256'])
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
    guardTemplate = ast.parse('if dfs_tree.pred[y] != x: return').body[0]
    require(any(digest(n) == digest(guardTemplate) for n in functions['do_dec_remove_edge_dfs'].body), 'Literal non-tree return guard differs')
    callerFunctions = {n.name:n for n in ast.parse(callerRaw).body if isinstance(n,ast.FunctionDef)}
    removes = ast.parse('succ[a].remove(b); pred[b].remove(a)').body
    require([digest(n) for n in callerFunctions['_red_seq_rem'].body[:2]] == [digest(n) for n in removes], 'Paired removal order differs')
    callTemplate = ast.parse('dfs.do_dec_remove_edge_dfs(succ, pred, data[0][0], data[0][1], data[0][2], x, y)').body[0]
    require(any(digest(n) == digest(callTemplate) for n in callerFunctions['bind_dec_dfs_reducible_lnf'].body), 'Literal deletion binder operands differ')
    cleanupTemplate = ast.parse('''for n in (a, b):
    if n != root and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0:
        del succ[n]
        del pred[n]
        dfs.remove_node_dfs(d[0], d[1], d[2], n)
        remove_node_lnf(n, l[1], l[2])''').body[0]
    require(any(digest(n) == digest(cleanupTemplate) for n in callerFunctions['_red_seq_rem'].body), 'Literal root-protected deletion cleanup differs')
    oracleTemplate = ast.parse('base = adapt_offline_tarjan(do_tarjan_loops(pred, *dfs.do_dfs([root], succ, d[1])))').body[0]
    require(any(digest(n) == digest(oracleTemplate) for n in callerFunctions['_red_seq_check'].body), 'Offline check rebuild result binding differs')
    require(not any(isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store) and n.id == 'd' for n in ast.walk(callerFunctions['_red_seq_check'])), 'Offline check rebinds the live DFS tuple')
    returnTemplate = ast.parse('return dfs_tree, dfs_int, dfs_revint').body[0]
    require(digest(functions['do_dfs'].body[-1]) == digest(returnTemplate), 'Rebuild return tuple differs')
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'offline_check_binding_ast_sha256': digest(oracleTemplate), 'rebuild_return_ast_sha256': digest(returnTemplate), 'offline_check_rebinds_d': False,
        'literal_deletion_cleanup_ast_sha256': digest(cleanupTemplate),
        'literal_deletion_guard_ast_sha256': digest(guardTemplate), 'literal_paired_removal_ast_sha256': [digest(n) for n in removes], 'literal_deletion_binder_ast_sha256': digest(callTemplate),
        'literal_insertion_parameters': insertionNames, 'literal_deletion_parameters': deletionNames,
        'literal_caller_lambda_ast_sha256': digest(template), 'literal_caller_source_sha256': hashlib.sha256(callerRaw).hexdigest(),
        'domain': 'Fixed-vertex root1 constructor/registration/seed and actual mixed calls, with explicit per-deletion BEFORE HierarchyMemory and semantic parent correspondence. Early-return field preservation is generic in labels and needs only StorageLive plus HierarchyMemory/non-tree parent, not graph/clock memory or SourceOuterMemory. No desired AFTER premise. Production of live hierarchies and Configurations is unproved.',
        'closed_clause': 'Six roots derive native deletion parent fields/integer reads/non-tree guards from ordinary BEFORE hierarchy correspondence, convert actual mixed hierarchy histories to source semantic domains, and compose seeded graph/first-five current reads. Actual non-tree preparation skips capture, and actual whole DFS deletion preserves every original object and all owned tree/clock payloads using only BEFORE hierarchy memory and liveness. Both actual binder outcomes also preserve all tree/clock payloads, deriving skipped snapshot restoration and composing the actual LNF callback region frame.',
        'residual': 'Next sourceRedSeqDeletionRun_hierarchyNonTree_fields: transport ordinary hierarchy through actual paired graph removal using the non-set frame, compose the new actual binder field frame with semantic surviving incidence to derive skipped cleanup, and conclude all tree/interval/reverse fields unchanged for the complete accepted non-tree deletion. Do not require SourceOuterMemory or AFTER cleanup/read premises. Remaining R01 needs producing common-label live Configuration/HierarchyMemory witnesses through legal mixed calls, not only conditional domain conversion. Whole D3/snapshot_binding, D1/D2/accepted repair/caller/totality/native/physical/cost, sorted rebuild semantics, prepared/unapplied UF correction and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_HIERARCHY_PARENT_ENTRY_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Hierarchy parent entry binding changed')
    print('Caller hierarchy parent entry source binding passed; whole scopes partial.')
if __name__=='__main__':main()
