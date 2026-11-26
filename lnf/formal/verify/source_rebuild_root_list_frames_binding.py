"""Versioned binding for actual preparation and scan pending tuple protection."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_semantic_row_scans_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildPrepare_rootListFrame', 'LNF.Reducible.DfsD3.sourceRebuildScan_rootListFrame']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_SEMANTIC_ROW_SCANS_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildRootListFrames', 'SourceRebuildSemanticRowScans', 'SourceRebuildSemanticRowTransitions', 'SourceRebuildSemanticPendingRows', 'SourceRebuildSemanticRootEntry', 'SourceRebuildSemanticFrontierBranches', 'SourceRebuildSemanticFrontierSteps', 'SourceRebuildRootDebtConservation', 'SourceRebuildPendingDebtConservation', 'SourceRebuildSemanticPendingScan', 'SourceRebuildSemanticPendingNext', 'SourceRebuildSemanticPendingPreparation', 'SourceRebuildSemanticPendingPop', 'SourceRebuildSemanticPreparation', 'SourceRebuildPendingSemanticSuffix', 'SourceRebuildSemanticSuffix', 'SourceRebuildSuffixDebt', 'SourceWholeRebuildPendingStack', 'SourceRebuildPendingLoop', 'SourceRebuildPendingPreparation', 'SourceRebuildPendingStack', 'SourceRebuildScanTupleFrame', 'SourceRebuildPrepareStack', 'SourceRebuildTupleProtection', 'SourceRebuildPendingFrontier', 'SourceRebuildCursorProtection', 'SourceRebuildPrivateStack', 'SourceRebuildTupleContinuation', 'SourceDfsTreeCore', 'SourceRebuildRowOutcome', 'SourceRebuildExhaustionCoverage', 'SourceRebuildVisitedEvolution', 'SourceRebuildSemanticNext', 'SourceCallerWholeRebuildGraph', 'SourceCallerSeedEdges', 'SourceCallerRegisteredSeedLayout', 'SourceWholeRebuildGraph', 'SourceDfsRebuildRun', 'SourceRebuildTraversalGraph', 'SourceRebuildDescentGraph', 'SourceCallerRebuildContinuation', 'SourceRebuildSetupContinuation', 'SourceRebuildRootScanContinuation', 'SourceRebuildPrepareStack', 'SourceRebuildPrivateStack', 'SourceRebuildVirtualParent', 'SourceRebuildChildPop', 'SourceRebuildTupleContinuation', 'SourceRebuildFirstRootDescent', 'SourceRebuildRootScan', 'SourceRebuildFirstRootPop', 'SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'BEFORE maintained storage, private8 source-list array and actual native preparation. Scan additionally owned private2 stack, private11 typed active cursor and actual successor field. Fixed-vertex scope; native actual finite scan. Source-list contents are derived AFTER, no unchanged-state/desired AFTER premise or SourceOuterMemory.',
        'closed_clause': 'Actual preparation protects source-list arrays through visited insertion, interval/reverse clock writes and native cursor allocation; ownership follows actual maintained history. Actual scan induction protects root-list through iterator advancement, real/virtual tree mutation and parent/child tuple pushes, or exit timestamp writes. Original role guards separate private8 list from private11 cursor/private2 stack and maintained tree/clock cells.',
        'residual': 'Necessary finite dependency of sourceRebuildWhile_semanticFrontier: its recursive step must carry the actual root-list contents to decode virtual-root children and type the next scan. Next prove actual while induction using executed pop source-list frame, rootList prepare/scan frames, graph/visited/attribute history, semantic popped row, fresh real/root or resume frontier, and scan frontier/shape joined by row uniqueness. Then actual setup/caller binding and whole real-row coverage. Jungle/parent/clock, sorted traversal, remaining12, whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_ROOT_LIST_FRAMES_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild root list frames binding changed')
    print('Rebuild root list frames source binding passed; whole scopes partial.')
if __name__=='__main__':main()
