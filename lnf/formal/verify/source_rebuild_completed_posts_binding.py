"""Versioned binding for actual native while and caller completed interval payloads."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_pending_posts_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in [
    'sourceRebuildEnterClock_unfinishedOther', 'sourceRebuildPrepare_pendingPostConservation',
    'sourceRebuildPop_unfinishedPost', 'sourceRebuildPop_intervalPayloadShape',
    'sourceRebuildWhile_completedPosts', 'sourceBackendSeed_noUnfinishedPosts',
    'sourceWholeRebuild_noUnfinishedPosts', 'sourceWholeRebuild_completedIntervalPayloads',
    'sourceRedSeqRegistration_wholeRebuildCompletedIntervals']]
def products():
    name = 'REBUILD_PENDING_POSTS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceWholeRebuildCompletedPosts', 'SourceRebuildCompletedPosts', 'SourceWholeRebuildPendingStack'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Actual finite default/native while: BEFORE maintained backend storage, actual pending tuple/cursor representation, successor-field binding, interval payload shape and unfinished-post coverage by actual pending rows. Generic preparation covers native or sorted iterator allocation, but completed while/whole/caller results are native only. Actual empty backend clock, chronological setup and seed derive initial shape, pending rows and vacuous unfinished coverage; whole requires only BEFORE liveness/graph registry and actual run. Caller composes actual initialization, registration, chronological seed edges and singleton source allocation, with injective root1/virtual0 labels and fixed vertex coverage. No desired AFTER reads, completed-post premise, SourceOuterMemory, semantic tree certificate or unchanged-state premise.',
        'closed_clause': 'Actual fresh preparation protects every other interval key/payload through visited insertion, owned interval allocation/key write, reverse write and iterator allocation; its new unfinished row belongs to the active node. Resume is the actual identity branch. Owned private-stack pop preserves interval payloads and maps coverage through the actual last-row decomposition. Induction of actual finite while composes pop/prepare/scan/tail, and executed stack length zero excludes all unfinished posts. Empty clock construction derives initial no-unfinished coverage; actual setup binds the initial pending tuple. Return allocation protects loop completion. Optional integer shape plus no-unfinished result yields two integer slots for every resulting interval row. Actual fixed-vertex caller derives an owned completed interval row for each real vertex from existing registration/seed/source/whole proofs.',
        'residual': 'Next sourceRebuildDescend_childParentRows: reuse sourceTreeAddNode_rowKey and actual default edge parent dictionary write; protect child key/owner and parent binding through both executed tuple pushes. Then pending provenance and while induction derive native child/parent row domains for actual visited nodes. Two integer interval slots do not prove timestamp order, reverse-interval exactness, DFS/Jungle/parent/clock semantic correspondence, sorted traversal or remaining12. Whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_COMPLETED_POSTS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild completed posts binding changed')
    print('Rebuild completed posts source binding passed; whole scopes partial.')
if __name__=='__main__':main()
