"""Versioned binding for actual preparation and scan pending tuple protection."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_tuple_protection_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildEnterClock_existingTupleFrame', 'LNF.Reducible.DfsD3.sourceRebuildPre_existingTupleFrame', 'LNF.Reducible.DfsD3.sourceRebuildPrepare_existingTupleFrame', 'LNF.Reducible.DfsD3.sourceRebuildExitClock_existingTupleFrame', 'LNF.Reducible.DfsD3.sourceRebuildScan_existingTupleFrame']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_TUPLE_PROTECTION_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildScanTupleFrame', 'SourceRebuildPrepareStack', 'SourceRebuildTupleProtection', 'SourceRebuildPendingFrontier', 'SourceRebuildCursorProtection', 'SourceRebuildPrivateStack', 'SourceRebuildTupleContinuation', 'SourceDfsTreeCore', 'SourceRebuildRowOutcome', 'SourceRebuildExhaustionCoverage', 'SourceRebuildVisitedEvolution', 'SourceRebuildSemanticNext', 'SourceCallerWholeRebuildGraph', 'SourceCallerSeedEdges', 'SourceCallerRegisteredSeedLayout', 'SourceWholeRebuildGraph', 'SourceDfsRebuildRun', 'SourceRebuildTraversalGraph', 'SourceRebuildDescentGraph', 'SourceCallerRebuildContinuation', 'SourceRebuildSetupContinuation', 'SourceRebuildRootScanContinuation', 'SourceRebuildPrepareStack', 'SourceRebuildPrivateStack', 'SourceRebuildVirtualParent', 'SourceRebuildChildPop', 'SourceRebuildTupleContinuation', 'SourceRebuildFirstRootDescent', 'SourceRebuildRootScan', 'SourceRebuildFirstRootPop', 'SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual entry clocks, native/sorted iterator allocation, fresh/resume preparation, exit clocks and arbitrary finite native scans. Ordinary BEFORE typed private12 pending tuple and owner. Exit/scan also BEFORE maintained backend storage; scan uses private2 stack owner, typed private11 active cursor and actual BEFORE succ-field receiver binding. No desired AFTER state/frame or SourceOuterMemory, replay or new physical layer. Fixed-vertex edge-update scope; finite normal execution, not termination.',
        'closed_clause': 'Actual entry clocks and iterator allocations preserve existing private12 tuple contents and ownership; actual fresh/resume preparation composes these frames. Actual exit-clock interval mutation is separated from private12 tuple ownership and reverse dictionary write protects arrays. Induction on the complete actual finite native scan derives identical old tuple payload and ownership through arbitrary skips, child descent and exhaustion, transporting maintained storage and the succ field through actual next histories.',
        'residual': 'Next sourceRebuildPendingStack_pop: define the pending stack with actual private12 tuple contents and native cursor states; use arrayPopLast reversed-list decomposition and role separation to derive the popped node/pre and surviving prefix from BEFORE invariant. Then establish cursor distinctness and pending frontier through actual preparation/scan/while, compose source enumeration/exhaustion for sourceWholeRebuild_realRowCoverage. Jungle/parent/clock correspondence, sorted traversal, remaining12, whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_SCAN_TUPLE_FRAME_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild scan tuple frame binding changed')
    print('Rebuild scan tuple frame source binding passed; whole scopes partial.')
if __name__=='__main__':main()
