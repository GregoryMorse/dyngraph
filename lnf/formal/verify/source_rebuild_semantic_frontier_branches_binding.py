"""Versioned binding for actual preparation and scan pending tuple protection."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_semantic_frontier_steps_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildPrepare_resumeActiveFrontier', 'LNF.Reducible.DfsD3.sourceRebuildRootScan_semanticFrontier']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_SEMANTIC_FRONTIER_STEPS_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildSemanticFrontierBranches', 'SourceRebuildSemanticFrontierSteps', 'SourceRebuildRootDebtConservation', 'SourceRebuildPendingDebtConservation', 'SourceRebuildSemanticPendingScan', 'SourceRebuildSemanticPendingNext', 'SourceRebuildSemanticPendingPreparation', 'SourceRebuildSemanticPendingPop', 'SourceRebuildSemanticPreparation', 'SourceRebuildPendingSemanticSuffix', 'SourceRebuildSemanticSuffix', 'SourceRebuildSuffixDebt', 'SourceWholeRebuildPendingStack', 'SourceRebuildPendingLoop', 'SourceRebuildPendingPreparation', 'SourceRebuildPendingStack', 'SourceRebuildScanTupleFrame', 'SourceRebuildPrepareStack', 'SourceRebuildTupleProtection', 'SourceRebuildPendingFrontier', 'SourceRebuildCursorProtection', 'SourceRebuildPrivateStack', 'SourceRebuildTupleContinuation', 'SourceDfsTreeCore', 'SourceRebuildRowOutcome', 'SourceRebuildExhaustionCoverage', 'SourceRebuildVisitedEvolution', 'SourceRebuildSemanticNext', 'SourceCallerWholeRebuildGraph', 'SourceCallerSeedEdges', 'SourceCallerRegisteredSeedLayout', 'SourceWholeRebuildGraph', 'SourceDfsRebuildRun', 'SourceRebuildTraversalGraph', 'SourceRebuildDescentGraph', 'SourceCallerRebuildContinuation', 'SourceRebuildSetupContinuation', 'SourceRebuildRootScanContinuation', 'SourceRebuildPrepareStack', 'SourceRebuildPrivateStack', 'SourceRebuildVirtualParent', 'SourceRebuildChildPop', 'SourceRebuildTupleContinuation', 'SourceRebuildFirstRootDescent', 'SourceRebuildRootScan', 'SourceRebuildFirstRootPop', 'SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Resume: BEFORE private11 cursor with actual semantic receiver/index payload and frontier over remaining rows plus popped reference row; actual resume preparation. Virtual-root scan: BEFORE maintained storage/GraphInputReads, private8 real-label source-list array, pending rows, private11 root cursor, typed visited set, successor field and active root frontier; actual native scan. Fixed-vertex scope; no desired AFTER frontier, unchanged-state premise or SourceOuterMemory.',
        'closed_clause': 'Actual resume constructor forces prepared cursor, time and heap identity; saved popped cursor debt is decoded through injective semantic labels and actual two-slot payload, yielding active frontier. Actual virtual-root native scan converts active frontier into pending frontier through exact root scan obligation conservation and executed visited-set frame.',
        'residual': 'Next sourceRebuildPrepare_rootFreshActiveFrontier: derive actual root cursor ownership/payload through clock/pre allocation, discharge popped None obligation by visited insertion, exclude new real parent via label injectivity. Then semantic pending-row shape preservation and actual while frontier induction; bind actual setup/caller root/private8/real source-list, whole real-row coverage. Jungle/parent/clock, sorted traversal, remaining12, whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_SEMANTIC_FRONTIER_BRANCHES_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild semantic frontier branches binding changed')
    print('Rebuild semantic frontier branches source binding passed; whole scopes partial.')
if __name__=='__main__':main()
