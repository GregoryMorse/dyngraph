"""Versioned binding for actual native and caller entry/post event disjointness."""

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
import source_caller_constructed_post_injective_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceIntervalEventsDistinct_ofFrames', 'LNF.Reducible.DfsD3.sourceRebuildEnterClock_eventsDistinct', 'LNF.Reducible.DfsD3.sourceRebuildExitClock_eventsDistinct', 'LNF.Reducible.DfsD3.sourceRebuildPrepare_eventsDistinct', 'LNF.Reducible.DfsD3.sourceRebuildScan_eventsDistinct', 'LNF.Reducible.DfsD3.sourceRebuildWhile_eventsDistinct', 'LNF.Reducible.DfsD3.sourceBackendSeed_eventsDistinct', 'LNF.Reducible.DfsD3.sourceWholeRebuild_eventsDistinct', 'LNF.Reducible.DfsD3.clockEventMemory_eventsDistinct', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_constructedEventsDistinct']
def products():
    name = 'CALLER_CONSTRUCTED_POST_INJECTIVE_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildEventsDistinct', 'SourceRebuildScanEventsDistinct', 'SourceRebuildWhileEventsDistinct', 'SourceWholeRebuildEventsDistinct', 'SourceCallerConstructedEventsDistinct'] + list(json.loads(raw)['lean_modules_sha256'])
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
        'domain': 'Actual root1 caller initialization, fixed covered vertex registration, chronological seed edges, source allocation and native order=None rebuild. BEFORE StorageLive, injective Option-vertex labels (virtual0/root1) and coverage. Native entry/post disjointness and clock bounds are derived from empty seed and propagated through executed operations; changed and preserved observations concern actual cells. No desired AFTER reads, Jungle or SourceOuterMemory premise. All decoded fields refer to the same AFTER heap. Arbitrary legal edge-update histories remain open.',
        'closed_clause': 'Ten roots exclude every entry/post collision through actual fresh entry and exit writes using BEFORE timestamp bounds and native observation frames. Actual preparation, complete native scan/while, empty seed and final allocation derive whole event disjointness. Caller decoding closes paper events_distinct on the same certificate retaining interval_valid, pre_injective, post_injective, parent_strict and spans: six Jungle clauses in construction scope.',
        'residual': 'Next sourceRebuildPendingKeyRows_freshDistinct: extract prior initialized/visited rows and fresh unvisited provenance to exclude each prior node. Then derive native pending-node uniqueness and open-clock-row correspondence through actual seed/pop/prepare/descent/exit; these are necessary bracket dependencies for interval_laminar and ancestry_intervals. Laminarity, ancestry_intervals, reverse correspondence, sorted ordering, arbitrary legal histories, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_CONSTRUCTED_EVENTS_DISTINCT_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Constructed caller events_distinct binding changed')
    print('Constructed caller events_distinct source binding passed; whole scopes partial.')
if __name__=='__main__':main()
