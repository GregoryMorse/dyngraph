"""Versioned binding for actual existing pending tuple protection."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_pending_frontier_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceTreeAddNode_existingTupleFrame', 'LNF.Reducible.DfsD3.sourceTreeAddEdge_existingTupleFrame', 'LNF.Reducible.DfsD3.sourceRebuildTuplePush_existingTupleFrame', 'LNF.Reducible.DfsD3.sourceRebuildDescend_existingTupleFrame', 'LNF.Reducible.DfsD3.sourceRebuildPop_existingTupleFrame', 'LNF.Reducible.DfsD3.sourceRebuildNativeNext_existingTupleFrame']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_PENDING_FRONTIER_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildTupleProtection', 'SourceRebuildPendingFrontier', 'SourceRebuildCursorProtection', 'SourceRebuildPrivateStack', 'SourceRebuildTupleContinuation', 'SourceDfsTreeCore', 'SourceRebuildRowOutcome', 'SourceRebuildExhaustionCoverage', 'SourceRebuildVisitedEvolution', 'SourceRebuildSemanticNext', 'SourceCallerWholeRebuildGraph', 'SourceCallerSeedEdges', 'SourceCallerRegisteredSeedLayout', 'SourceWholeRebuildGraph', 'SourceDfsRebuildRun', 'SourceRebuildTraversalGraph', 'SourceRebuildDescentGraph', 'SourceCallerRebuildContinuation', 'SourceRebuildSetupContinuation', 'SourceRebuildRootScanContinuation', 'SourceRebuildPrepareStack', 'SourceRebuildPrivateStack', 'SourceRebuildVirtualParent', 'SourceRebuildChildPop', 'SourceRebuildTupleContinuation', 'SourceRebuildFirstRootDescent', 'SourceRebuildRootScan', 'SourceRebuildFirstRootPop', 'SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual tree-node allocation, virtual/real tree-edge updates, tuple pushes, complete descent, stack pop and native next. Ordinary BEFORE maintained storage, typed private12 pending tuple, private2 stack ownership; edge/descent use actual BEFORE succ-field receiver binding. Native-next uses BEFORE private11 cursor owner and two-slot contents. No AFTER state/frame or SourceOuterMemory premise, replay or new physical layer. Fixed-vertex edge-update scope; existing logical iterator erasure.',
        'closed_clause': 'Existing private12 pending tuple ownership and payload survive actual tree-node allocation/child-parent writes, both tree-edge branches and fresh tuple push. Composition derives identical tuple ownership/payload after complete descent. Actual stack pop and native cursor advance preserve old tuple payload by private12/private2/private11 role separation. These frames apply to arbitrary prior pending tuple contents, not just the newly pushed parent/child pair.',
        'residual': 'Next sourceRebuildPrepare_existingTupleFrame: use audited sourceRebuildEnterClock_arrayContents and actual allocation frames to protect pending tuple owner/payload through fresh/resume preparation. Then compose native-next, exit-clock and descent frames by induction on actual sourceRebuildScan and sourceRebuildWhile for the pending frontier and sourceWholeRebuild_realRowCoverage. Jungle/parent/clock correspondence, sorted traversal, remaining12, whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_TUPLE_PROTECTION_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild tuple protection binding changed')
    print('Rebuild tuple protection source binding passed; whole scopes partial.')
if __name__=='__main__':main()
