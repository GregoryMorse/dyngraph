"""Versioned binding for actual capture/probe/restore semantic outer rows."""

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
import source_capture_restore_current_memory_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.nativeIntegerSet_afterNativeEdit', 'LNF.Reducible.DfsD3.sourceCallerEdgeRun_integerSet', 'LNF.Reducible.DfsD3.graphSourceMemory_reordered', 'LNF.Reducible.DfsD3.dfsSnapshotReads_restoredOuterMemory_graph', 'LNF.Reducible.DfsD3.sourceCallerDeletionRollback_currentJungle']
def products():
    name = 'CAPTURE_RESTORE_CURRENT_MEMORY_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceCallerRollbackGraphMemory', 'SourceDfsRestoredOuterGraph', 'SourceCallerDeletionRollbackCurrentJungle'] + list(json.loads(raw)['lean_modules_sha256'])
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
        'domain': 'Fixed semantic vertices; ordinary BEFORE outer memory, caller storage, snapshot payload reads, Jungle parent/pre/post correspondence and constructor-derived disabled-level mode. Actual source remove, preparation, whole deletion, optional restore and reinsert runs discharge every AFTER helper input. New successor lists follow actual final set order; all real-vertex edge memberships, saved semantic tree and clock remain equal. Rejection/LNF decision control, actual next caller tuple evaluation and accepted-update legal-history propagation are separate.',
        'closed_clause': 'Five roots bind actual caller remove/classify/optional-capture/probe/optional-restore/reinsert to full current outer memory and the saved Jungle/clock. Both snapshot branches are covered. Native edits preserve integer-only set contents; final native enumeration is decoded into current semantic successors with exactly the original edge membership. All17 DFS reads, ownership, original literal bindings and both caller registries derive on the final heap, without assuming unchanged native set order or AFTER memory.',
        'residual': 'Next sourceCallerDeletionRollback_returnOperands: derive preservation of the actual whole-rebuild return tuple (private role14), then evaluate sourceDfsOuterCallEnvironment on the final heap for arbitrary next literal operands. Existing SourceCallerDfsTupleMemory protects role34, so it cannot discharge this role14 obligation unchanged. Reuse actual mutable-role exclusions; no physical layer is needed. Then compose insertion rollback/caller history. Whole D3/snapshot/LNF rejection/UF correction, sorted ordering, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_DELETION_ROLLBACK_CURRENT_JUNGLE_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild interval ancestry binding changed')
    print('Caller deletion rollback current Jungle source binding passed; whole scopes partial.')
if __name__=='__main__':main()
