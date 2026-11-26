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
import source_capture_restore_outer_rows_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.graphSource_afterPayloadFrame', 'LNF.Reducible.DfsD3.sourceBackendHistory_disabledLevel', 'LNF.Reducible.DfsD3.dfsSnapshotReads_restoredLevelTyped', 'LNF.Reducible.DfsD3.dfsSnapshotReads_restoredOuterMemory', 'LNF.Reducible.DfsD3.sourceCaptureInsertionRestore_currentJungle', 'LNF.Reducible.DfsD3.sourceCaptureDeletionRestore_currentMemory']
def products():
    name = 'CAPTURE_RESTORE_OUTER_ROWS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceDfsRestoredOuterMemory', 'SourceDfsCaptureRestoreCurrentMemory'] + list(json.loads(raw)['lean_modules_sha256'])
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
        'domain': 'Fixed vertices, ordinary BEFORE outer memory, caller storage, snapshot payload reads and the constructor invariant that disabled depth has no level field. Actual finite snapshot, literal insertion or whole deletion, and restore runs discharge every AFTER helper input. The restored layout changes only child/interval row cells; tree/dictionary/parent/graph/clock operands, labels and original literal environment remain fixed. Full caller chronology, graph mutation/undo and later accepted-update histories are separate.',
        'closed_clause': 'Six roots assemble all17 restored outer reads, storage ownership, graph memory and literal bindings after actual capture/insertion-or-deletion-probe/restore. Fresh child/interval cells represent exactly the saved semantic tree and clock; insertion retains the same Jungle parent/pre/post correspondence. Both caller graph registries and graph payload frames derive from execution. Disabled level absence derives from actual constructor/history; enabled level typing derives from the saved payload and BEFORE level typing.',
        'residual': 'Next sourceCallerDeletionRollback_currentJungle: compose the existing actual remove/capture/probe/restore/reinsert fragment with restored current reads; derive the post-rollback graph view from native sets, reselecting semantic successor order when reinsertion changes it, and bind the next literal caller environment. Reuse insertion rollback counterparts. Whole D3/legal-history propagation, sorted ordering, snapshot/LNF rejection/caller and UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CAPTURE_RESTORE_CURRENT_MEMORY_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild interval ancestry binding changed')
    print('Capture/restore current memory source binding passed; whole scopes partial.')
if __name__=='__main__':main()
