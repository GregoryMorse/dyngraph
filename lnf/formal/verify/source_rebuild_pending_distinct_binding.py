"""Versioned binding for actual native pending-node uniqueness transitions."""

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
import source_caller_constructed_events_distinct_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildPendingKeyRows_freshDistinct', 'LNF.Reducible.DfsD3.sourceRebuildPendingDistinct_append', 'LNF.Reducible.DfsD3.sourceRebuildPendingDistinct_pop', 'LNF.Reducible.DfsD3.sourceRebuildPendingDistinct_descend', 'LNF.Reducible.DfsD3.sourceRebuildSetupSeed_pendingDistinct', 'LNF.Reducible.DfsD3.sourceRebuildScan_pendingDistinctConstructedKeys', 'LNF.Reducible.DfsD3.sourceRebuildPendingStack_popPrepareDistinct']
def products():
    name = 'CALLER_CONSTRUCTED_EVENTS_DISTINCT_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildPendingDistinct', 'SourceRebuildScanPendingDistinct', 'SourceRebuildPopPendingDistinct'] + list(json.loads(raw)['lean_modules_sha256'])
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
        'domain': 'Native order=None rebuild, fixed-vertex scope. Actual owned pending tuples/cursors, BEFORE initialized visited rows, distinct stack and active-node exclusion for scan; fresh child exclusion is derived from the executed visited guard. Setup/seed needs BEFORE StorageLive. No desired AFTER uniqueness, unchanged AFTER heap or SourceOuterMemory premise. This batch supplies local seed/transition dependencies; whole-loop uniqueness is not yet derived.',
        'closed_clause': 'Seven roots derive fresh-child exclusion from initialized visited rows, distinct prefix and active-node exclusion on pop, and uniqueness of the two-row descent append. Actual setup/seed produce a singleton distinct stack. Executed native scan preserves uniqueness through skips, descent and exit together with the constructed-key frontier; executed pop/preparation retain the exact distinct prefix.',
        'residual': 'Next sourceRebuildPendingStack_rows_eq: derive equality of row lists from two pending-stack observations on the same actual heap using equal encoded tuple addresses and deterministic tuple reads. Use it to identify the prepared prefix in constructedKeys_pop with popPrepareDistinct, then carry pending uniqueness through the actual while frontier and combine existing unfinished-post coverage for bracket induction. Interval_laminar, ancestry_intervals, reverse correspondence, sorted ordering, arbitrary legal histories, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_PENDING_DISTINCT_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Native pending distinct binding changed')
    print('Native pending distinct source binding passed; whole scopes partial.')
if __name__=='__main__':main()
