"""Versioned binding for actual preparation and scan pending tuple protection."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_semantic_pending_preparation_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildSemanticPendingDebt_nativeNext', 'LNF.Reducible.DfsD3.sourceRebuildSemanticPendingDebt_nativeSkip']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_SEMANTIC_PENDING_PREPARATION_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildSemanticPendingNext', 'SourceRebuildSemanticPendingPreparation', 'SourceRebuildSemanticPendingPop', 'SourceRebuildSemanticPreparation', 'SourceRebuildPendingSemanticSuffix', 'SourceRebuildSemanticSuffix', 'SourceRebuildSuffixDebt', 'SourceWholeRebuildPendingStack', 'SourceRebuildPendingLoop', 'SourceRebuildPendingPreparation', 'SourceRebuildPendingStack', 'SourceRebuildScanTupleFrame', 'SourceRebuildPrepareStack', 'SourceRebuildTupleProtection', 'SourceRebuildPendingFrontier', 'SourceRebuildCursorProtection', 'SourceRebuildPrivateStack', 'SourceRebuildTupleContinuation', 'SourceDfsTreeCore', 'SourceRebuildRowOutcome', 'SourceRebuildExhaustionCoverage', 'SourceRebuildVisitedEvolution', 'SourceRebuildSemanticNext', 'SourceCallerWholeRebuildGraph', 'SourceCallerSeedEdges', 'SourceCallerRegisteredSeedLayout', 'SourceWholeRebuildGraph', 'SourceDfsRebuildRun', 'SourceRebuildTraversalGraph', 'SourceRebuildDescentGraph', 'SourceCallerRebuildContinuation', 'SourceRebuildSetupContinuation', 'SourceRebuildRootScanContinuation', 'SourceRebuildPrepareStack', 'SourceRebuildPrivateStack', 'SourceRebuildVirtualParent', 'SourceRebuildChildPop', 'SourceRebuildTupleContinuation', 'SourceRebuildFirstRootDescent', 'SourceRebuildRootScan', 'SourceRebuildFirstRootPop', 'SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual finite native yield, BEFORE GraphInputReads, actual source-list array contents, active cursor two-slot array and typed visited set. Arbitrary semantic pending row, including virtual root source-list or real-node row; no saved-cursor validity or address separation premise, aliasing permitted. Skip adds the executed AFTER visited=true guard, not a desired AFTER frame or coverage premise. Fixed-vertex edge-update scope; no SourceOuterMemory.',
        'closed_clause': 'Actual native yield partitions BEFORE semantic pending debt into AFTER remaining debt or BEFORE debt on a saved cursor aliasing the active cursor for exactly the yielded child. Derives graph/source-list semantic iterable contents from BEFORE reads, actual cursor advancement and visited-set frame; distinct cursor contents frame and aliased receiver/index are recovered from actual payloads. Actual visited skip preserves all semantic pending debt exactly, since consumed debt contradicts its executed visited=true guard. No invented unchanged AFTER state.',
        'residual': 'Next sourceRebuildSemanticPendingDebt_scanOutcome: compose native-next/skip partition with actual pending semantic suffix outcome and descent private-cursor/visited frames; derive conservation of obligations in saved rows plus yielded-child/current suffix through arbitrary actual finite scan. Then actual while frontier preservation, root0/allsources binding and sourceWholeRebuild_realRowCoverage. Jungle/parent/clock correspondence, sorted traversal, remaining12, whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_SEMANTIC_PENDING_NEXT_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild semantic pending next binding changed')
    print('Rebuild semantic pending next source binding passed; whole scopes partial.')
if __name__=='__main__':main()
