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
import source_uf_reject_cleanup_binding as preceding
import source_uf_add_node_outer_snapshot_binding as ufPreceding
ROOTS = ['LNF.Reducible.DfsD3.sourceUfDryReject_restorePrefix_savedInputs', 'LNF.Reducible.DfsD3.sourceUfDryReject_restorePrefix_storage', 'LNF.Reducible.DfsD3.sourceUfDryReject_restorePrefix_savedRowFrames', 'LNF.Reducible.DfsD3.sourceUfDryReject_restorePrefix_rowsDomain', 'LNF.Reducible.DfsD3.sourceUfDryReject_restorePrefix_childrenNormalized', 'LNF.Reducible.DfsD3.sourceUfDryReject_restoreChild_entryMemory', 'LNF.Reducible.DfsD3.sourceUfDryReject_interleave_intervalNormalization']
def products():
    name = 'UF_REJECT_CLEANUP_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    ufName = 'UF_ADD_NODE_OUTER_SNAPSHOT_SOURCE_BINDING.json'
    ufRaw = (FORMAL / ufName).read_bytes()
    require(ufRaw == (json.dumps(ufPreceding.products(), indent=2) + '\n').encode(), 'UF source predecessor changed')
    modules = ['SourceUfDryRejectPrefix', 'SourceUfDryRejectRows', 'SourceUfDryRejectChildEntry'] + list(json.loads(raw)['lean_modules_sha256'])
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
    rejectTemplate = ast.parse('def reject():\n    if not had_succ: self.succ[x].discard(y)\n    if not had_pred: self.pred[y].discard(x)\n    for n in reversed(newly_added):\n        del self.succ[n]; del self.pred[n]\n    _restore_uf_insertion(self, saved)\n    self.rejected_ops += 1\n    if not irreducible_is_error: return False\n    raise ValueError("Irreducible")').body[0]
    rejectActual = next(n for n in insertion.body if isinstance(n,ast.FunctionDef) and n.name=='reject')
    require(digest(rejectActual)==digest(rejectTemplate),'Exact prepared reject discard/cleanup/restore/counter/return order changed')
    # Lean cleanup covers the first three statements with newly_added=[];
    # counters/return/raise are guarded here but remain explicit proof gaps.
    reusedProofs=['SourceDfsSnapshotProbeStatements','SourceDfsSnapshotInsertionPending','SourceDfsSnapshotInsertionBody','SourceDfsSnapshotInsertionRun']
    dryTemplate = ast.parse("def _dry_run_extend(self, head, seeds):\n    (body, worklist) = (set(), set(seeds))\n    while len(worklist) != 0:\n        v = worklist.pop()\n        rv = self.lp.find(v)\n        if rv == head or rv in body:\n            continue\n        if self.looptype.get(rv, NONHEADER) == REDUCIBLE:\n            return ('FOREIGN', None)\n        if not dfs.do_isAncestor(self.dfs_int, head, rv):\n            return ('ESCAPE', None)\n        body.add(rv)\n        for w in self.pred[rv]:\n            if w == rv or dfs.do_isBackEdge(self.dfs_tree, self.dfs_int, w, rv):\n                continue\n            worklist.add(w)\n    return ('OK', body)").body[0]
    dryActual = next(n for n in cls.body if isinstance(n,ast.FunctionDef) and n.name=='_dry_run_extend')
    require(digest(dryActual)==digest(dryTemplate),'Exact UF dry-run source order or guard changed')
    commonRaw=(REPO/'lnf/lnf_common.py').read_bytes()
    require(hashlib.sha256(commonRaw).hexdigest()=='8b4bc55d67b8b4599ff4395fb497c39974d113d9b39ede0708127ab524178f70','Frozen common constants changed')
    constants=ast.parse(commonRaw).body[1]
    require(isinstance(constants,ast.Assign) and ast.literal_eval(constants.value)==(0,1,2,3),'NONHEADER/REDUCIBLE constants changed')
    dispatchTemplate=ast.parse('if x == y:\n    if self.looptype[x] == NONHEADER:\n        self.looptype[x] = SELF\n        self.loopcounts[0] += 1\n    self.work += 1\n    self._maybe_rebuild()\n    return True\nif self.dfs_tree.pred[y] == x:\n    return fallback()\nif dfs.do_isBackEdge(self.dfs_tree, self.dfs_int, x, y):\n    head = y\nelse:\n    hy = self.loopParent.get(y, 0)\n    hy_established = hy != 0 and self.looptype.get(hy, NONHEADER) == REDUCIBLE\n    if hy_established and (not dfs.do_isAncestor(self.dfs_int, hy, x)):\n        return reject()\n    is_cross = dfs.do_isCrossEdge(self.dfs_int, x, y)\n    if not is_cross or not hy_established:\n        self.work += 1\n        self._maybe_rebuild()\n        return True\n    head = hy\n(verdict, body) = self._dry_run_extend(head, {x})').body
    require([digest(n) for n in insertion.body[11:15]]==[digest(n) for n in dispatchTemplate], 'Exact dry-call dispatch or singleton argument changed')
    restoreTemplate=ast.parse('def _restore_uf_insertion(h, saved):\n    (tree, ints, rev, snap, child_rows, interval_rows, lp, forest, links, parents, parent_values, types, type_values, counts, count_values, work, last_size) = saved\n    (tsucc, tpred, roots, level, int_values, rev_values) = snap\n    (h.dfs_tree, h.dfs_int, h.dfs_revint) = (tree, ints, rev)\n    for (n, row) in child_rows.items():\n        row[:] = tsucc[n]\n    tree.succ.clear()\n    tree.succ.update(child_rows)\n    tree.pred.clear()\n    tree.pred.update(tpred)\n    tree.root_succ[:] = roots\n    if level is not None:\n        tree.level.clear()\n        tree.level.update(level)\n    for (n, row) in interval_rows.items():\n        row[:] = int_values[n]\n    ints.clear()\n    ints.update(interval_rows)\n    rev.clear()\n    rev.update(rev_values)\n    h.lp = lp\n    lp.djs_forest.clear()\n    lp.djs_forest.update(forest)\n    for (item, parent, rank) in links:\n        (item.parent, item.rank) = (parent, rank)\n    (h.loopParent, h.looptype, h.loopcounts) = (parents, types, counts)\n    parents.clear()\n    parents.update(parent_values)\n    types.clear()\n    types.update(type_values)\n    counts[:] = count_values\n    (h.work, h.last_size) = (work, last_size)').body[0]
    restoreActual=next(n for n in ast.parse(ufSource).body if isinstance(n,ast.FunctionDef) and n.name=='_restore_uf_insertion')
    require(digest(restoreActual)==digest(restoreTemplate),'Exact restore-helper order changed')
    dfsRaw=(REPO/'dfs.py').read_bytes()
    require(hashlib.sha256(dfsRaw).hexdigest()==FROZEN['dfs.py'],'Frozen DFS source changed')
    functions={n.name:n for n in ast.parse(dfsRaw).body if isinstance(n,ast.FunctionDef)}
    require(digest(functions['do_isCrossEdge'])==digest(ast.parse('def do_isCrossEdge(dfs_int, x, y):\n    return do_isBackCrossEdge(dfs_int, x, y) or do_isForwardCrossEdge(dfs_int, x, y)').body[0]), 'Exact cross helper changed: do_isCrossEdge')
    require(digest(functions['do_isBackCrossEdge'])==digest(ast.parse('def do_isBackCrossEdge(dfs_int, x, y):\n    return dfs_int[y][1] < dfs_int[x][0]').body[0]), 'Exact cross helper changed: do_isBackCrossEdge')
    require(digest(functions['do_isForwardCrossEdge'])==digest(ast.parse('def do_isForwardCrossEdge(dfs_int, x, y):\n    return dfs_int[x][1] < dfs_int[y][0]').body[0]), 'Exact cross helper changed: do_isForwardCrossEdge')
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
        'proof_roots': ROOTS, 'dry_call_dispatch_ast_sha256': [digest(n) for n in dispatchTemplate], 'restore_helper_ast_sha256': digest(restoreActual), 'prepared_dry_run_ast_sha256': digest(dryActual), 'dry_run_return_binding': 'OK returns body; FOREIGN and ESCAPE return None; body index is the actual internal fresh set', 'common_constants_source_sha256': hashlib.sha256(commonRaw).hexdigest(), 'prepared_candidate_dfs_statements_ast_sha256': [digest(n) for n in candidateStatements], 'reused_insertion_proof_sources_sha256': {m: hashlib.sha256((FORMAL/('LNF/Reducible/'+m+'.lean')).read_bytes()).hexdigest() for m in reusedProofs}, 'prepared_uf_source_sha256': hashlib.sha256(ufSource).hexdigest(), 'original_uf_source_sha256': hashlib.sha256(originalUf).hexdigest(), 'prepared_registration_statements_ast_sha256': [digest(n) for n in registrationStatements],
        'offline_check_binding_ast_sha256': digest(oracleTemplate), 'rebuild_return_ast_sha256': digest(returnTemplate), 'offline_check_rebinds_d': False,
        'literal_deletion_cleanup_ast_sha256': digest(cleanupTemplate),
        'literal_deletion_guard_ast_sha256': digest(guardTemplate), 'literal_paired_removal_ast_sha256': [digest(n) for n in removes], 'literal_deletion_binder_ast_sha256': digest(callTemplate),
        'literal_insertion_parameters': insertionNames, 'literal_deletion_parameters': deletionNames,
        'literal_caller_lambda_ast_sha256': digest(template), 'literal_caller_source_sha256': hashlib.sha256(callerRaw).hexdigest(),
        'literal_guarded_registration_ast_sha256': digest(registrationTemplate),
        'literal_root_constructor_ast_sha256': digest(rootTemplate),
        'literal_caller_constructor_ast_sha256': digest(stateTemplate),
        'literal_paired_seed_add_ast_sha256': [digest(n) for n in seedTemplate],
        'domain': 'Prepared unapplied correction; fixed-vertex scope with empty newly_added loop; finite normal native runs and independent recorded guard booleans. Original maintained graph/DFS storage, loop/self roles and exclusions, lp attributes distinct from self, forest role72, native payload/item typing; actual capture/registration/edge/DFS/dry-call/cleanup/restore-prefix and selected child-block/interleave/interval runs. Child target is the original children dictionary in the child-block root; literal helper receiver binding remains open. No AFTER storage/content certificate, desired reads, unchanged probe or SourceOuterMemory premise.',
        'closed_clause': 'Seven roots derive all seven saved-input clauses and the three restored self DFS references after actual rejection cleanup and restore prefix, plus current live/tree-field storage, captured owner retention, eight saved-row frames, original row domains and complete child-row/dictionary restoration with selections and key coverage derived. Actual child-block/interleave saved-memory protection derives interval normalization and captured selection without an interval-selection premise.',
        'residual': 'R01/D3/snapshot_binding partial. Next sourceUfDryReject_restoreInterval_dfsFields: compose derived interval normalization with original interval domains and the actual interval/reverse restores, retaining child/pred/root/enabled-level fields. Then forest/loop suffix and sourceUfDryReject_restoreHelper_observations; bind literal child receiver. Recorded guards/original membership, fixed-vertex newly_added emptiness and rejection counter/return remain open. Forest coverage, chronological DSU role71/entry, Jungle/graph/read/self/operand/semantic-node layout, fallback/rebuild/all rejection branches, D1/D2, repair/caller, totality, physical/cost and both papers remain open. Witness/proofs retained; correction prepared/unapplied.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'UF_DRY_REJECT_ROWS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Non-tree deletion snapshot binding changed')
    print('Caller non-tree deletion snapshot source binding passed; whole scopes partial.')
if __name__=='__main__':main()
