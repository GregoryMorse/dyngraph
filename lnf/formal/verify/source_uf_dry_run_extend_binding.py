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
import source_uf_registration_dfs_probe_binding as preceding
import source_uf_add_node_outer_snapshot_binding as ufPreceding
ROOTS = ['LNF.Reducible.DfsD3.sourceUfDryRunExtend_dictionaryFrame', 'LNF.Reducible.DfsD3.sourceUfDryRunExtend_arrayFrame', 'LNF.Reducible.DfsD3.sourceUfDryRunExtend_payloadContents', 'LNF.Reducible.DfsD3.sourceUfDryRunExtend_savedInputs', 'LNF.Reducible.DfsD3.sourceUfCaller_registrationDfsDryRun_savedInputs']
def products():
    name = 'UF_REGISTRATION_DFS_PROBE_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    ufName = 'UF_ADD_NODE_OUTER_SNAPSHOT_SOURCE_BINDING.json'
    ufRaw = (FORMAL / ufName).read_bytes()
    require(ufRaw == (json.dumps(ufPreceding.products(), indent=2) + '\n').encode(), 'UF source predecessor changed')
    modules = ['SourceUfDryRunExtend'] + list(json.loads(raw)['lean_modules_sha256'])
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
    dryTemplate = ast.parse("def _dry_run_extend(self, head, seeds):\n    (body, worklist) = (set(), set(seeds))\n    while len(worklist) != 0:\n        v = worklist.pop()\n        rv = self.lp.find(v)\n        if rv == head or rv in body:\n            continue\n        if self.looptype.get(rv, NONHEADER) == REDUCIBLE:\n            return ('FOREIGN', None)\n        if not dfs.do_isAncestor(self.dfs_int, head, rv):\n            return ('ESCAPE', None)\n        body.add(rv)\n        for w in self.pred[rv]:\n            if w == rv or dfs.do_isBackEdge(self.dfs_tree, self.dfs_int, w, rv):\n                continue\n            worklist.add(w)\n    return ('OK', body)").body[0]
    dryActual = next(n for n in cls.body if isinstance(n,ast.FunctionDef) and n.name=='_dry_run_extend')
    require(digest(dryActual)==digest(dryTemplate),'Exact UF dry-run source order or guard changed')
    commonRaw=(REPO/'lnf/lnf_common.py').read_bytes()
    require(hashlib.sha256(commonRaw).hexdigest()=='8b4bc55d67b8b4599ff4395fb497c39974d113d9b39ede0708127ab524178f70','Frozen common constants changed')
    constants=ast.parse(commonRaw).body[1]
    require(isinstance(constants,ast.Assign) and ast.literal_eval(constants.value)==(0,1,2,3),'NONHEADER/REDUCIBLE constants changed')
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
        'proof_roots': ROOTS, 'prepared_dry_run_ast_sha256': digest(dryActual), 'dry_run_return_binding': 'OK returns body; FOREIGN and ESCAPE return None; body index is the actual internal fresh set', 'common_constants_source_sha256': hashlib.sha256(commonRaw).hexdigest(), 'prepared_candidate_dfs_statements_ast_sha256': [digest(n) for n in candidateStatements], 'reused_insertion_proof_sources_sha256': {m: hashlib.sha256((FORMAL/('LNF/Reducible/'+m+'.lean')).read_bytes()).hexdigest() for m in reusedProofs}, 'prepared_uf_source_sha256': hashlib.sha256(ufSource).hexdigest(), 'original_uf_source_sha256': hashlib.sha256(originalUf).hexdigest(), 'prepared_registration_statements_ast_sha256': [digest(n) for n in registrationStatements],
        'offline_check_binding_ast_sha256': digest(oracleTemplate), 'rebuild_return_ast_sha256': digest(returnTemplate), 'offline_check_rebinds_d': False,
        'literal_deletion_cleanup_ast_sha256': digest(cleanupTemplate),
        'literal_deletion_guard_ast_sha256': digest(guardTemplate), 'literal_paired_removal_ast_sha256': [digest(n) for n in removes], 'literal_deletion_binder_ast_sha256': digest(callTemplate),
        'literal_insertion_parameters': insertionNames, 'literal_deletion_parameters': deletionNames,
        'literal_caller_lambda_ast_sha256': digest(template), 'literal_caller_source_sha256': hashlib.sha256(callerRaw).hexdigest(),
        'literal_guarded_registration_ast_sha256': digest(registrationTemplate),
        'literal_root_constructor_ast_sha256': digest(rootTemplate),
        'literal_caller_constructor_ast_sha256': digest(stateTemplate),
        'literal_paired_seed_add_ast_sha256': [digest(n) for n in seedTemplate],
        'domain': 'Prepared UF correction, unchanged original; logical plain-integer native containers and finite normal runs. Original ordinary BEFORE maintained DFS/successor storage, predecessor registry, admissible loop/self roles, lp/forest ownership and original payload/item typing. Actual capture/selected registration/paired add/DFS/dry-run. Existing DFS adapter entry Jungle/graph/all17 read domain is explicit and not yet derived for UF; dry-run head/seeds caller dispatch and full self/operand/address binding remain open. No desired AFTER, protection oracle or SourceOuterMemory premise. Fixed-vertex paper scope retained.',
        'closed_clause': 'Actual _dry_run_extend source semantics cover fresh body/work sets, arbitrary present pop, potentially compressing lp.find, head/body skip, FOREIGN, ESCAPE, body add and exact self/back-edge predecessor scan. Five roots derive dictionary/array heap and owner frames, every native saved payload, saved memory/row registries, outer tuple/link-list/row ownership and contents; the final root composes the original capture/selected registration/paired add/actual DFS prefix with dry-run, for every finite normal outcome.',
        'residual': 'R01/D3/snapshot_binding partial. Next sourceUfDryRunExtend_restore_forest: compose original capture-derived forest/order/link coverage, complete prefix/dry-run saved inputs and existing clear/update plus saved-value loop to recover every original parent/rank without unchanged AFTER premises. Then bind exact insert_edge dry-run dispatch/head/seeds, fallback/full-sweep/rebuild probes, complete restore-helper order and candidate-edge/fresh-key cleanup/direct/fallback/exception rejection. UF-specific DFS entry Jungle/read/self/operand domain, D1/D2, repair/caller, totality, physical/cost/aliases, sorted rebuild and both papers remain open; correction prepared/unapplied, original kernel witness retained.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'UF_DRY_RUN_EXTEND_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Non-tree deletion snapshot binding changed')
    print('Caller non-tree deletion snapshot source binding passed; whole scopes partial.')
if __name__=='__main__':main()
