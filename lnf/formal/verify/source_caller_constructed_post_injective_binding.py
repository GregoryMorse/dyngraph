"""Versioned binding for actual native post injectivity and caller post_injective."""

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
import source_caller_constructed_pre_injective_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceIntervalPostAt_below', 'LNF.Reducible.DfsD3.sourceIntervalPostInjective_ofFrames', 'LNF.Reducible.DfsD3.sourceRebuildExitClock_nodePostAt_iff', 'LNF.Reducible.DfsD3.sourceRebuildExitClock_otherPostAt_iff', 'LNF.Reducible.DfsD3.sourceRebuildExitClock_postInjective', 'LNF.Reducible.DfsD3.sourceRebuildNext_postAt_iff', 'LNF.Reducible.DfsD3.sourceRebuildPop_postAt_iff', 'LNF.Reducible.DfsD3.sourceRebuildAllocation_postAt_iff', 'LNF.Reducible.DfsD3.sourceRebuildEnterClock_noNodePost', 'LNF.Reducible.DfsD3.sourceRebuildEnterClock_otherPostAt_iff', 'LNF.Reducible.DfsD3.sourceRebuildEnterClock_postInjective', 'LNF.Reducible.DfsD3.sourceRebuildPrepare_postInjective', 'LNF.Reducible.DfsD3.sourceRebuildDescend_postAt_iff', 'LNF.Reducible.DfsD3.sourceRebuildScan_postInjective', 'LNF.Reducible.DfsD3.sourceRebuildWhile_postInjective', 'LNF.Reducible.DfsD3.sourceBackendSeed_postInjective', 'LNF.Reducible.DfsD3.sourceWholeRebuild_postInjective', 'LNF.Reducible.DfsD3.clockEventMemory_postInjective', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_constructedPostInjective']
def products():
    name = 'CALLER_CONSTRUCTED_PRE_INJECTIVE_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildPostInjective', 'SourceRebuildScanPostInjective', 'SourceRebuildWhilePostInjective', 'SourceWholeRebuildPostInjective', 'SourceCallerConstructedPostInjective'] + list(json.loads(raw)['lean_modules_sha256'])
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
        'domain': 'Actual root1 caller initialization, fixed covered vertex registration, chronological seed edges, actual source allocation and native order=None rebuild. BEFORE StorageLive, injective Option-vertex labels (virtual0/root1) and coverage. Native post injectivity and payload bounds are derived from empty seed and propagated through actual transitions; clock ownership supplies distinct interval cells. No desired AFTER rows, Jungle or SourceOuterMemory premise. All decoded fields refer to the same AFTER heap. Construction scope; arbitrary legal edge-update histories remain open.',
        'closed_clause': 'Nineteen roots derive exact exit post=time, separate distinct nodes by interval-cell ownership, and exclude post collisions using BEFORE clock bounds. Fresh entries have no post and preserve other posts. Actual preparation, iterator/pop/descent/allocation frames, complete native scan/while and empty seed derive whole post injectivity. Caller decoding closes paper post_injective on the same certificate retaining pre_injective, parent_strict, spans and interval_valid.',
        'residual': 'Next sourceRebuildExitClock_eventsDistinct: define native entry/post disjointness, use preserved entry observations and BEFORE entry-below-time for the new exit; other posts use ownership frames and prior disjointness. Fresh entry uses old post-below-time and noNodePost. Propagate through preparation/native scan/while/empty seed and decode caller events_distinct. Laminarity, ancestry_intervals, reverse correspondence, sorted ordering, arbitrary legal histories, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_CONSTRUCTED_POST_INJECTIVE_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Constructed caller post_injective binding changed')
    print('Constructed caller post_injective source binding passed; whole scopes partial.')
if __name__=='__main__':main()
