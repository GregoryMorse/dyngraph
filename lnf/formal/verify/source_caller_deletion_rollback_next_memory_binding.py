"""Versioned binding for actual role14 rebuild tuple and next caller memory after deletion rollback."""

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
import source_caller_deletion_rollback_current_jungle_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.returnTuple_sourceDeletionSubtree_graphFrame', 'LNF.Reducible.DfsD3.returnTuple_sourceDeletionWhole_graphFrame', 'LNF.Reducible.DfsD3.sourceWholeRebuild_returnMemory', 'LNF.Reducible.DfsD3.sourceCallerDeletionRollback_returnOperands', 'LNF.Reducible.DfsD3.sourceCallerDeletionRollback_nextBindings', 'LNF.Reducible.DfsD3.sourceCallerDeletionRollback_nextMemory']
def products():
    name = 'CALLER_DELETION_ROLLBACK_CURRENT_JUNGLE_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceDfsRebuildReturnFrame', 'SourceCallerDeletionReturnOperands', 'SourceCallerDeletionRollbackNextMemory', 'SourceDfsGraphProbeFrame', 'SourceDfsGraphInsertionFrame', 'SourceDfsGraphDeletionFrame'] + list(json.loads(raw)['lean_modules_sha256'])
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
        'domain': 'Fixed semantic vertices; ordinary BEFORE caller storage, outer memory, saved snapshot reads, Jungle parent/pre/post correspondence, constructor-derived level mode and role14 tuple memory. The tuple premise derives from actual SourceWholeRebuildRun via sourceWholeRebuild_returnMemory; propagation through accepted updates and other caller paths remains separate. All final data, operand reads and environment bindings derive from actual source remove/preparation/deletion/optional-restore/reinsert runs. Final graph enumeration may change; edge membership is equal.',
        'closed_clause': 'Six roots derive the actual whole-rebuild role14 tuple, protect it through actual caller remove/prepare/deletion/optional-restore/reinsert, evaluate arbitrary next fixed-vertex operands on the final heap, and compose full next insertion/deletion outer memory with saved Jungle/clock and original edge membership. Both snapshot branches are covered; no desired AFTER memory, tuple contents or native set order is assumed.',
        'residual': 'Next sourceCallerInsertionRollback_nextMemory: protect the same role14 tuple through actual insertion using receiver/cursor ownership; compose graph add, capture, insertion probe, restore and graph remove with the existing saved-current-Jungle result, then evaluate the next literal environment. Next bind rejection/LNF decision control and chronological accepted-update history, without caller AFTER certificates. Whole D3/snapshot_binding, unapplied UF correction, sorted rebuild, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_DELETION_ROLLBACK_NEXT_MEMORY_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild interval ancestry binding changed')
    print('Caller deletion rollback next memory source binding passed; whole scopes partial.')
if __name__=='__main__':main()
