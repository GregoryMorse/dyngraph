"""Versioned binding for actual caller graph-edit outer memory and pre-add insertion operands."""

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
import source_caller_insertion_return_operands_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceCallerEdgeRun_ownedTreeFrame', 'LNF.Reducible.DfsD3.sourceCallerEdgeRun_sameTreeClockOuter', 'LNF.Reducible.DfsD3.sourceCallerEdgeRun_outerMemory', 'LNF.Reducible.DfsD3.sourceCallerInsertionRollback_preAddOperands']
def products():
    name = 'CALLER_INSERTION_RETURN_OPERANDS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceCallerEdgeOuterMemory', 'SourceCallerInsertionPreAddOperands', 'SourceCallerGraphInputTransition', 'SourceDfsCallerEdgeData', 'SourceDfsCallerReadFrames', 'SourceDfsSnapshotInsertionRestore'] + list(json.loads(raw)['lean_modules_sha256'])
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
        'domain': 'Fixed semantic vertices; ordinary BEFORE joint caller memory, unique graph row domain, semantic outer memory, five caller/DFS address alignments and actual native graph edit. Insertion operand composition additionally uses BEFORE role14 tuple, saved Jungle parent/pre/post correspondence, predecessor address alignment and actual capture/probe/restore/withdraw. No intermediate or final semantic memory is assumed in the composed operand root. Arbitrary next Option endpoints must be specialized to registered real vertices by legal caller history.',
        'closed_clause': 'Four roots derive actual graph-edit owned-tree preservation, transport unchanged semantic tree/clock memory with current graph reads, and derive full probe-entry outer memory plus exact add/remove/discard edge membership from BEFORE caller memory/domain. The composed insertion rollback operand root now derives its intermediate probe memory from pre-add memory and yields final role14 tuple reads and evaluated next insertion/deletion bindings.',
        'residual': 'Next sourceCallerInsertionRollback_currentJungle: compose the new pre-add probe-entry memory with sourceCaptureInsertionRestore_currentJungle and actual withdrawal. Derive original graph membership by native add/remove cancellation under BEFORE successor/predecessor absence guards, then graphSourceMemory_reordered and dfsSnapshotReads_restoredOuterMemory_graph. Compose the existing evaluated final tuple bindings as sourceCallerInsertionRollback_nextMemory. Rejection/LNF control, chronological accepted-update propagation, whole D3/snapshot_binding, prepared/unapplied UF correction, sorted rebuild, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_EDGE_OUTER_MEMORY_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild interval ancestry binding changed')
    print('Caller edge outer memory source binding passed; whole scopes partial.')
if __name__=='__main__':main()
