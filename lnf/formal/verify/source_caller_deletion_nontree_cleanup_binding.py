"""Versioned binding for complete accepted non-tree deletion including cleanup."""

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
import source_caller_deletion_nontree_binder_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceCallerNativeParent_semanticNonTree_survivingIncidence', 'LNF.Reducible.DfsD3.sourceRedSeqDeletionBinderRun_nonTree_graphFrame', 'LNF.Reducible.DfsD3.sourceRedSeqDeletionRun_currentNonTree']
def products():
    name = 'CALLER_DELETION_NONTREE_BINDER_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRedSeqDeletionNonTreeCleanup'] + list(json.loads(raw)['lean_modules_sha256'])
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
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'literal_deletion_cleanup_ast_sha256': digest(cleanupTemplate),
        'literal_deletion_guard_ast_sha256': digest(guardTemplate), 'literal_paired_removal_ast_sha256': [digest(n) for n in removes], 'literal_deletion_binder_ast_sha256': digest(callTemplate),
        'literal_insertion_parameters': insertionNames, 'literal_deletion_parameters': deletionNames,
        'literal_caller_lambda_ast_sha256': digest(template), 'literal_caller_source_sha256': hashlib.sha256(callerRaw).hexdigest(),
        'domain': 'Fixed semantic vertices. BEFORE joint caller memory, graph domain, five caller/layout address equalities, SourceOuterMemory, valid Configuration parent correspondence, parent-edge encoding in the semantic graph, and onlyRoot. Actual returned-true SourceRedSeqDeletionRun and computed non-tree parent inequality. Endpoint retention is derived from acyclic parent edges, actual paired removal and binder graph frame. BEFORE configuration/reads are explicit; their production through accepted histories is not proved.',
        'closed_clause': 'Three roots derive surviving native parent incidence directly from the BEFORE configuration and semantic non-tree inequality (including a root target), protect graph payload through the actual non-tree binder, and preserve the computed tree/clock through complete returned-true deletion including cleanup. Current semantic edges satisfy the exact removal formula; no AFTER or cleanup-retention oracle.',
        'residual': 'Next sourceRedSeqDeletionRun_currentNonTree_fields: specialize actual DFS existing-object protection and LNF owned tree/clock frames, compose removal and skipped cleanup to prove all original tree fields and native interval/reverse objects preserved, then review whole D3 domain against the exact paper statement. R01 acceptance still requires constructor/legal-history first five reads without assumed SourceOuterMemory; common fixed labels and accepted-repair Jungle/configuration validity remain open. Whole D3/snapshot_binding, D1/D2/repair/caller/totality/native/physical/cost, sorted rebuild, prepared/unapplied UF correction and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_DELETION_NONTREE_CLEANUP_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild interval ancestry binding changed')
    print('Caller accepted next deletion source binding passed; whole scopes partial.')
if __name__=='__main__':main()
