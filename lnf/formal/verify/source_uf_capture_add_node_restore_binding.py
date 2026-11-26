"""Versioned actual UF capture, complete registration and forest/link restore composition."""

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
import source_caller_d3_current_outer_binding as preceding
import source_uf_add_node_outer_snapshot_binding as ufPreceding
ROOTS = ['LNF.Reducible.DfsD3.sourceUfCapture_addNode_savedForest', 'LNF.Reducible.DfsD3.sourceUfCapture_addNode_restore_forest', 'LNF.Reducible.DfsD3.sourceUfCapture_addNode_operations_restore_forest']
def products():
    name = 'CALLER_D3_CURRENT_OUTER_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    ufName = 'UF_ADD_NODE_OUTER_SNAPSHOT_SOURCE_BINDING.json'
    ufRaw = (FORMAL / ufName).read_bytes()
    require(ufRaw == (json.dumps(ufPreceding.products(), indent=2) + '\n').encode(), 'UF source predecessor changed')
    modules = ['SourceUfCaptureAddNodeRestore', 'SourceUfAddNodeOperationsRestore'] + list(json.loads(raw)['lean_modules_sha256'])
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
    rootTemplate = ast.parse('def init_dfs_with_root(root):\n    d = dfs.init_dfs()\n    dfs.add_node_dfs(*d, root)\n    return d').body[0]
    stateTemplate = ast.parse('def _red_seq_state(root):\n    d = init_dfs_with_root(root)\n    l = init_with_root_lnf(root, init_lnf())\n    return {root:set()}, {root:set()}, d, l').body[0]
    require(digest(callerFunctions['init_dfs_with_root']) == digest(rootTemplate), 'Actual root constructor order differs')
    require(digest(callerFunctions['_red_seq_state']) == digest(stateTemplate), 'Actual caller initialization order differs')
    registrationTemplate = ast.parse('for n in (a, b):\n    if not n in succ:\n        succ[n] = set(); pred[n] = set()\n        dfs.add_node_dfs(d[0], d[1], d[2], n)\n        add_node_lnf(n, l[1], l[2])').body[0]
    require(digest(callerFunctions['_red_seq_add'].body[0]) == digest(registrationTemplate), 'Literal guarded caller registration loop differs')
    seedTemplate = ast.parse('succ[a].add(b); pred[b].add(a)').body
    require([digest(n) for n in callerFunctions['_red_seq_add'].body[1:3]] == [digest(n) for n in seedTemplate], 'Literal paired graph-add order differs')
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
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding',
        'shared_dependency': 'red:inline:dfs_d3',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest(), ufName: hashlib.sha256(ufRaw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'offline_check_binding_ast_sha256': digest(oracleTemplate), 'rebuild_return_ast_sha256': digest(returnTemplate), 'offline_check_rebinds_d': False,
        'literal_deletion_cleanup_ast_sha256': digest(cleanupTemplate),
        'literal_deletion_guard_ast_sha256': digest(guardTemplate), 'literal_paired_removal_ast_sha256': [digest(n) for n in removes], 'literal_deletion_binder_ast_sha256': digest(callTemplate),
        'literal_insertion_parameters': insertionNames, 'literal_deletion_parameters': deletionNames,
        'literal_caller_lambda_ast_sha256': digest(template), 'literal_caller_source_sha256': hashlib.sha256(callerRaw).hexdigest(),
        'literal_guarded_registration_ast_sha256': digest(registrationTemplate),
        'literal_root_constructor_ast_sha256': digest(rootTemplate),
        'literal_caller_constructor_ast_sha256': digest(stateTemplate),
        'literal_paired_seed_add_ast_sha256': [digest(n) for n in seedTemplate],
        'domain': 'Prepared UF correction, unchanged original source retained. Ordinary BEFORE maintained DFS/graph storage, predecessor registry, loop/self owners outside snapshot payload roles, lp attributes, forest ownership/complete dictionary and item typing. Actual complete capture and default-mode UF registration, then actual forest clear/update and saved-value loop. Saved contents, current registry/owners and forest/source separation are derived; no protected AFTER premise. This covers registration between capture and forest/link restore, not the complete rejection helper/caller.',
        'closed_clause': 'sourceUfCapture_addNode_savedForest derives protected original forest copy, saved parent/rank rows/list and native saved memory through actual capture and complete UF add_node. sourceUfCapture_addNode_restore_forest composes actual clear/update and native saved-value restore, recovering the exact original forest dictionary/order and parent/rank of every original forest item. sourceUfCapture_addNode_operations_restore_forest extends the result through intervening actual UF find/union operations using dictionary/array frames.',
        'residual': 'R01/D3/snapshot_binding remain partial. Next sourceUfCaller_registrationProbeSavedMemory: bind the actual endpoint registration guards and two endpoint source order; derive protected snapshot contents/owners from capture and complete add_node frames for each taken branch, without desired AFTER facts. Then extend through the actual DFS/sweep probe and full restore helper order. Compose remaining actual DFS/sweep/rebuild probes, complete helper ordering, candidate graph/fresh-key cleanup and direct/fallback/exception rejection control flow. D1/D2 adopting/tree-deleting representation, repair/caller correctness, totality, physical/cost/alias scope, sorted rebuild and both papers remain open. Correction prepared/unapplied; original rejection witness retained.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'UF_CAPTURE_ADD_NODE_RESTORE_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Non-tree deletion snapshot binding changed')
    print('Caller non-tree deletion snapshot source binding passed; whole scopes partial.')
if __name__=='__main__':main()
