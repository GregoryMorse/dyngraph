"""Versioned binding for actual preparation and scan pending tuple protection."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_semantic_root_entry_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildSemanticPendingRow_popFrame', 'LNF.Reducible.DfsD3.sourceRebuildSemanticPendingRows_pop', 'LNF.Reducible.DfsD3.sourceRebuildSemanticPendingRows_prepare', 'LNF.Reducible.DfsD3.sourceRebuildSemanticPendingRows_nativeNext']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_SEMANTIC_ROOT_ENTRY_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildSemanticPendingRows', 'SourceRebuildSemanticRootEntry', 'SourceRebuildSemanticFrontierBranches', 'SourceRebuildSemanticFrontierSteps', 'SourceRebuildRootDebtConservation', 'SourceRebuildPendingDebtConservation', 'SourceRebuildSemanticPendingScan', 'SourceRebuildSemanticPendingNext', 'SourceRebuildSemanticPendingPreparation', 'SourceRebuildSemanticPendingPop', 'SourceRebuildSemanticPreparation', 'SourceRebuildPendingSemanticSuffix', 'SourceRebuildSemanticSuffix', 'SourceRebuildSuffixDebt', 'SourceWholeRebuildPendingStack', 'SourceRebuildPendingLoop', 'SourceRebuildPendingPreparation', 'SourceRebuildPendingStack', 'SourceRebuildScanTupleFrame', 'SourceRebuildPrepareStack', 'SourceRebuildTupleProtection', 'SourceRebuildPendingFrontier', 'SourceRebuildCursorProtection', 'SourceRebuildPrivateStack', 'SourceRebuildTupleContinuation', 'SourceDfsTreeCore', 'SourceRebuildRowOutcome', 'SourceRebuildExhaustionCoverage', 'SourceRebuildVisitedEvolution', 'SourceRebuildSemanticNext', 'SourceCallerWholeRebuildGraph', 'SourceCallerSeedEdges', 'SourceCallerRegisteredSeedLayout', 'SourceWholeRebuildGraph', 'SourceDfsRebuildRun', 'SourceRebuildTraversalGraph', 'SourceRebuildDescentGraph', 'SourceCallerRebuildContinuation', 'SourceRebuildSetupContinuation', 'SourceRebuildRootScanContinuation', 'SourceRebuildPrepareStack', 'SourceRebuildPrivateStack', 'SourceRebuildVirtualParent', 'SourceRebuildChildPop', 'SourceRebuildTupleContinuation', 'SourceRebuildFirstRootDescent', 'SourceRebuildRootScan', 'SourceRebuildFirstRootPop', 'SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'BEFORE semantic pending rows: each actual row label identifies an Option semantic node; None or actual private11 cursor payload with semantic receiver/index. Pop additionally BEFORE owned/native pending stack and actual pop/unpack. Preparation actual native fresh/resume run. Next actual native yield/done with BEFORE active typed cursor; arbitrary saved/active aliasing allowed. Fixed-vertex scope; no desired AFTER shape, reads, coverage or SourceOuterMemory.',
        'closed_clause': 'Semantic pending row/rows definitions bind labels and cursor receivers to heap payloads. Actual pop preserves row shape in both directions, decodes popped row and preserves remaining prefix. Actual preparation preserves saved cursor ownership/payload. Actual native next preserves row shape including saved cursors aliasing active cursor: payload equality identifies semantic receiver, while index follows actual advance or done.',
        'residual': 'Next sourceRebuildSemanticPendingRows_descend and sourceRebuildSemanticPendingRows_exitClock: derive existing-cursor frames using actual maintained storage/private11 arrays, tree-node/edge updates and tuple pushes; append parent semantic cursor row and child semantic None row with actual decoded child. Then real/root scan semantic row-shape induction, actual while frontier induction, actual setup/caller binding and whole real-row coverage. Jungle/parent/clock, sorted traversal, remaining12, whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_SEMANTIC_PENDING_ROWS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild semantic pending rows binding changed')
    print('Rebuild semantic pending rows source binding passed; whole scopes partial.')
if __name__=='__main__':main()
