"""Versioned binding for actual native pending-row entry ordering transitions."""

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
import source_rebuild_pending_entry_order_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildWhile_pendingEntryOrderHistory', 'LNF.Reducible.DfsD3.sourceWholeRebuild_pendingEntryOrderHistory']
def products():
    name = 'REBUILD_PENDING_ENTRY_ORDER_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildWhileEntryOrderRows', 'SourceWholeRebuildEntryOrderRows'] + list(json.loads(raw)['lean_modules_sha256'])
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
        'domain': 'Actual finite native order=None whole rebuild, fixed-vertex edge-update scope, BEFORE StorageLive and GraphCellRegistry. The derived while certificate is indexed by the exact executed source trace. Internal induction uses actual pending rows, key frontiers, uniqueness, entry ordering and clock bounds, all derived from seed/transitions. None-cursor tuples are unentered and exempt until preparation. No desired AFTER observations, Jungle or SourceOuterMemory premises; no termination claim.',
        'closed_clause': 'Two roots derive strict pending entry ordering throughout the exact actual native while and whole-rebuild trace. Each prepared active entry is later than every initialized suspended entry. Actual pop/preparation and scan compose with propagated clock bounds and derived pending-node uniqueness; deterministic same-state row identity aligns the actual frontier lists. The actual singleton seed has vacuous initial ordering.',
        'residual': 'Next sourceRebuildExitClock_orderedBrackets: define completed-interval laminarity plus exclusion of open entries from completed intervals. Derive preservation through actual exit using unfinished-post coverage, strict pending entry ordering and active-after position; fresh entry uses all old endpoints below its actual timestamp. Compose native prepare/scan/while/whole to derive interval_laminar. Ancestry_intervals, reverse correspondence, sorted ordering, arbitrary legal histories, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'WHOLE_REBUILD_ENTRY_ORDER_ROWS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Whole native pending entry order binding changed')
    print('Whole native pending entry order source binding passed; whole scopes partial.')
if __name__=='__main__':main()
