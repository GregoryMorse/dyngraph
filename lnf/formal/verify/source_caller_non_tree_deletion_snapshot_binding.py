"""Versioned binding for chronological non-tree deletion snapshot, next capture and registration/restore."""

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
import source_caller_non_tree_deletion_history_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.dfsSnapshotReads_treeClockFrames', 'LNF.Reducible.DfsD3.sourceRedSeqNonTreeDeletionHistory_snapshotData', 'LNF.Reducible.DfsD3.sourceRedSeqNonTreeDeletionHistory_nextCapture', 'LNF.Reducible.DfsD3.sourceRedSeqNonTreeDeletionHistory_nextRegistrationRestore_rowDomain']
def products():
    name = 'CALLER_NON_TREE_DELETION_HISTORY_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceCallerNonTreeDeletionSnapshot', 'SourceCallerNonTreeSnapshotRestore'] + list(json.loads(raw)['lean_modules_sha256'])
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
        'domain': 'Fixed vertices/addresses; ordinary initial joint caller storage, graph domain/reads, hierarchy and rooted Configuration, one initial six-field snapshot read representation, actual returned-true non-tree deletion history. Capture/registration/restore conclusions require those actual executions. Restored row references may relocate. No SourceOuterMemory, desired AFTER reads, unchanged AFTER state or offline/live Jungle substitution.',
        'closed_clause': 'Four roots derive ordinary six-field DfsSnapshotReads through tree/clock frames using initial backend owner registries; preserve one original payload through chronological actual non-tree deletions; bind the next actual capture and native tuple; and compose actual registrations/six-part restore to recover original data, exact restored child/interval key domains and native row references. No intermediate read or saved-content certificate is supplied.',
        'residual': 'Next sourceInitDfs_snapshotReads: derive the ordinary initial six-field snapshot representation and unique/complete key orders from actual constructor/clock payload lemmas; then sourceDfsRegistrationHistory_snapshotReads should construct updated payloads from actual default registration. Reuse native field/row ownership and keep the live caller distinct from offline rebuild. Initial hierarchy/all17 production for all legal mixed histories, whole D3/snapshot_binding, D1/D2/accepted repair/caller/totality/native physical/cost, sorted rebuild semantics, prepared/unapplied UF correction and both papers remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_NON_TREE_DELETION_SNAPSHOT_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Non-tree deletion snapshot binding changed')
    print('Caller non-tree deletion snapshot source binding passed; whole scopes partial.')
if __name__=='__main__':main()
