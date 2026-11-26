"""Versioned binding for actual insertion role14 return tuple and evaluated next operands."""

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
import source_caller_deletion_rollback_next_memory_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.insertionReturn_sourceInsertionLiteral_graphFrame', 'LNF.Reducible.DfsD3.sourceCaptureInsertionRestore_returnOperands', 'LNF.Reducible.DfsD3.sourceCallerInsertionRollback_nextBindings']
def products():
    name = 'CALLER_DELETION_ROLLBACK_NEXT_MEMORY_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceDfsInsertionReturnFrame', 'SourceCallerInsertionReturnOperands', 'SourceDfsGraphProbeFrame', 'SourceDfsGraphInsertionFrame'] + list(json.loads(raw)['lean_modules_sha256'])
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
        'domain': 'Fixed semantic vertices; role14 tuple memory before caller graph add, actual add/capture/insertion/restore/withdraw runs, and ordinary maintained storage, semantic outer memory and Jungle parent/pre/post correspondence at probe entry after graph add. Deriving that intermediate probe-entry memory from pre-add memory is explicitly still open. Next endpoints are arbitrary Option vertices; legal caller history must restrict them to registered real vertices. This batch derives bindings only, not full next-call memory or edge cancellation.',
        'closed_clause': 'Three roots protect the actual role14 whole-rebuild return tuple through caller graph add, capture, actual insertion probe, restore and graph withdrawal; they derive final tuple operands and evaluate arbitrary next fixed-vertex insertion/deletion environment bindings. Source receiver/cursor ownership proves the insertion frame; no final tuple contents or environment is assumed.',
        'residual': 'Next sourceCallerEdgeRun_outerMemory: derive semantic probe-entry outer memory from BEFORE memory plus actual graph add, using sourceCallerEdgeRun_semanticGraphInputReads, graph domain and owned-tree/non-set transport. Then sourceCallerInsertionRollback_nextMemory composes saved restore rows/current Jungle, graph withdrawal membership cancellation and the now-proved tuple/bindings. Rejection/LNF decision control and chronological accepted-update history remain. Whole D3/snapshot_binding, unapplied UF correction, sorted rebuild, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_INSERTION_RETURN_OPERANDS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild interval ancestry binding changed')
    print('Caller insertion return operands source binding passed; whole scopes partial.')
if __name__=='__main__':main()
