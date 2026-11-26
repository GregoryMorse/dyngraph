"""Versioned actual UF registration, candidate edge and incremental DFS saved-input protection."""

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
import source_uf_registration_operations_restore_binding as preceding
import source_uf_add_node_outer_snapshot_binding as ufPreceding
ROOTS = ['LNF.Reducible.DfsD3.sourceCallerInsertionDfsRun_ufLinkFrame', 'LNF.Reducible.DfsD3.sourceUfCaller_registrationDfsProbeSavedMemory']
def products():
    name = 'UF_REGISTRATION_OPERATIONS_RESTORE_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    ufName = 'UF_ADD_NODE_OUTER_SNAPSHOT_SOURCE_BINDING.json'
    ufRaw = (FORMAL / ufName).read_bytes()
    require(ufRaw == (json.dumps(ufPreceding.products(), indent=2) + '\n').encode(), 'UF source predecessor changed')
    modules = ['SourceUfDfsLinkFrame', 'SourceUfRegistrationDfsProbe'] + list(json.loads(raw)['lean_modules_sha256'])
    originalUf=(REPO/'lnf/lnf_inc_unionfind.py').read_bytes()
    ufSource=(FORMAL/'corrected/uf_rejection_v1/lnf_inc_unionfind.py').read_bytes()
    require(hashlib.sha256(originalUf).hexdigest()=='6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50','Original UF source changed')
    require(hashlib.sha256(ufSource).hexdigest()=='9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96','Prepared UF correction changed')
    cls=next(n for n in ast.parse(ufSource).body if isinstance(n,ast.ClassDef) and n.name=='UFHybridLNF')
    insertion=next(n for n in cls.body if isinstance(n,ast.FunctionDef) and n.name=='insert_edge')
    registrationStatements=ast.parse('saved = _snapshot_uf_insertion(self)\nnewly_added = list(dict.fromkeys(n for n in (x, y) if n not in self.succ))\nhad_succ = x in self.succ and y in self.succ[x]\nhad_pred = y in self.pred and x in self.pred[y]\nfor n in newly_added: self.add_node(n)').body
    require([digest(n) for n in insertion.body[1:6]]==[digest(n) for n in registrationStatements],'Exact UF capture/guard/registration order changed')
    candidateStatements=ast.parse('self.succ[x].add(y)\nself.pred[y].add(x)\ndfs.do_inc_add_edge_dfs(self.succ, self.dfs_tree, self.dfs_int, self.dfs_revint, x, y)').body
    require([digest(n) for n in insertion.body[6:9]]==[digest(n) for n in candidateStatements],'Exact UF paired add/incremental DFS call order changed')
    reusedProofs=['SourceDfsSnapshotProbeStatements','SourceDfsSnapshotInsertionPending','SourceDfsSnapshotInsertionBody','SourceDfsSnapshotInsertionRun']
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
        'proof_roots': ROOTS, 'prepared_candidate_dfs_statements_ast_sha256': [digest(n) for n in candidateStatements], 'reused_insertion_proof_sources_sha256': {m: hashlib.sha256((FORMAL/('LNF/Reducible/'+m+'.lean')).read_bytes()).hexdigest() for m in reusedProofs}, 'prepared_uf_source_sha256': hashlib.sha256(ufSource).hexdigest(), 'original_uf_source_sha256': hashlib.sha256(originalUf).hexdigest(), 'prepared_registration_statements_ast_sha256': [digest(n) for n in registrationStatements],
        'offline_check_binding_ast_sha256': digest(oracleTemplate), 'rebuild_return_ast_sha256': digest(returnTemplate), 'offline_check_rebinds_d': False,
        'literal_deletion_cleanup_ast_sha256': digest(cleanupTemplate),
        'literal_deletion_guard_ast_sha256': digest(guardTemplate), 'literal_paired_removal_ast_sha256': [digest(n) for n in removes], 'literal_deletion_binder_ast_sha256': digest(callTemplate),
        'literal_insertion_parameters': insertionNames, 'literal_deletion_parameters': deletionNames,
        'literal_caller_lambda_ast_sha256': digest(template), 'literal_caller_source_sha256': hashlib.sha256(callerRaw).hexdigest(),
        'literal_guarded_registration_ast_sha256': digest(registrationTemplate),
        'literal_root_constructor_ast_sha256': digest(rootTemplate),
        'literal_caller_constructor_ast_sha256': digest(stateTemplate),
        'literal_paired_seed_add_ast_sha256': [digest(n) for n in seedTemplate],
        'domain': 'Prepared UF correction, unchanged original. Ordinary BEFORE maintained DFS/successor storage, predecessor registry, admissible loop/self roles, lp/forest ownership and original payload/item typing; actual complete capture/registration/paired add/DFS. Existing SourceCallerInsertionDfsRun retains explicit entry Jungle, graph and all17 read domain; deriving this UF-specific semantic entry domain and full self/operand binding remains open. No desired AFTER frame or SourceOuterMemory premise. Fixed-vertex paper scope retained.',
        'closed_clause': 'sourceCallerInsertionDfsRun_ufLinkFrame proves prepared UF link-list/row/outer-tuple roles90/91/92 survive complete actual incremental DFS, by reachable source statements and loop induction. sourceUfCaller_registrationDfsProbeSavedMemory composes original capture, exact selected registration, paired candidate edge insertion and actual DFS, deriving saved/outer memory, every native captured payload, original tuple/list/link-row contents, DFS tuple ownership and final caller storage.',
        'residual': 'R01/D3/snapshot_binding partial. Next sourceUfDryRunExtend_savedInputs: model actual dry-run worklist/branch/for-loop sequence, induct actual iterations, compose UF find and fresh-set mutation frames to preserve derived native and outer saved inputs. Then fallback/full-sweep/rebuild, full restore helper order, candidate graph/fresh-key cleanup, direct/fallback/exception rejection and UF-specific DFS entry Jungle/read/operand derivation. D1/D2, repair/caller, totality, physical/cost/aliases, sorted rebuild and both papers remain open. Correction prepared/unapplied; original kernel witness retained.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'UF_REGISTRATION_DFS_PROBE_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Non-tree deletion snapshot binding changed')
    print('Caller non-tree deletion snapshot source binding passed; whole scopes partial.')
if __name__=='__main__':main()
