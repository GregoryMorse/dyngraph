"""Versioned binding for actual setup/seed and caller real-vertex visitation."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_while_root_debt_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildSetupSeed_whileRootCoverage', 'LNF.Reducible.DfsD3.sourceWholeRebuild_rootCoverage', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_wholeRebuildRealCoverage']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_WHILE_ROOT_DEBT_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerRebuildRealCoverage', 'SourceRebuildSetupSeedRootCoverage', 'SourceRebuildWhileRootDebt', 'SourceRebuildWhileSemanticFrontier', 'SourceRebuildRootListFrames', 'SourceRebuildSemanticRowScans', 'SourceRebuildSemanticRowTransitions', 'SourceRebuildSemanticPendingRows', 'SourceRebuildSemanticRootEntry', 'SourceRebuildSemanticFrontierBranches', 'SourceRebuildSemanticFrontierSteps', 'SourceRebuildRootDebtConservation', 'SourceRebuildPendingDebtConservation', 'SourceRebuildSemanticPendingScan', 'SourceRebuildSemanticPendingNext', 'SourceRebuildSemanticPendingPreparation', 'SourceRebuildSemanticPendingPop', 'SourceRebuildSemanticPreparation', 'SourceRebuildPendingSemanticSuffix', 'SourceRebuildSemanticSuffix', 'SourceRebuildSuffixDebt', 'SourceWholeRebuildPendingStack', 'SourceRebuildPendingLoop', 'SourceRebuildPendingPreparation', 'SourceRebuildPendingStack', 'SourceRebuildScanTupleFrame', 'SourceRebuildPrepareStack', 'SourceRebuildTupleProtection', 'SourceRebuildPendingFrontier', 'SourceRebuildCursorProtection', 'SourceRebuildPrivateStack', 'SourceRebuildTupleContinuation', 'SourceDfsTreeCore', 'SourceRebuildRowOutcome', 'SourceRebuildExhaustionCoverage', 'SourceRebuildVisitedEvolution', 'SourceRebuildSemanticNext', 'SourceCallerWholeRebuildGraph', 'SourceCallerSeedEdges', 'SourceCallerRegisteredSeedLayout', 'SourceWholeRebuildGraph', 'SourceDfsRebuildRun', 'SourceRebuildTraversalGraph', 'SourceRebuildDescentGraph', 'SourceCallerRebuildContinuation', 'SourceRebuildSetupContinuation', 'SourceRebuildRootScanContinuation', 'SourceRebuildPrepareStack', 'SourceRebuildPrivateStack', 'SourceRebuildVirtualParent', 'SourceRebuildChildPop', 'SourceRebuildTupleContinuation', 'SourceRebuildFirstRootDescent', 'SourceRebuildRootScan', 'SourceRebuildFirstRootPop', 'SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'BEFORE live heap, graph-cell registry, semantic graph reads, virtual label zero and actual typed source list/graph dictionary with real-label concatenation. Actual setup, default seed and finite native while, or whole rebuild including return allocation. Caller theorem derives these domains from actual initialization, registration, chronological seed edges and singleton source allocation, injective labels with root1/virtual0 and fixed vertex coverage. No AFTER reads/coverage or SourceOuterMemory premises.',
        'closed_clause': 'Actual setup/seed first pop derives root-zero label, None pre, empty stack and actual root-list contents. Actual fresh root preparation derives owned native zero-index cursor; actual histories carry storage/graph/list/visited/fields into the proven scan/while coverage theorem. Whole rebuild return allocation preserves root visitation. Actual caller initialization/registration/seed keys and singleton source allocation derive real-label enumeration and membership for every in-scope real vertex; therefore every real vertex is visited after actual finite whole rebuild.',
        'residual': 'Visitation is not whole native tree/interval correctness. Next sourceRebuildWhile_visitedIntervalDomain derives interval references and allocated two-slot row shape from actual visited insertion/OwnedArrayStoreRun and transports domain through preparation/scan/tail. Entry rows initially contain None exit; exit completion requires executed exits/pending obligations, not assumed integer posts. Tree child/parent row domains need actual descent/pending provenance. Jungle/parent/clock semantic correspondence, sorted traversal, remaining12, whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_REBUILD_REAL_COVERAGE_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Caller rebuild real coverage binding changed')
    print('Caller rebuild real coverage source binding passed; whole scopes partial.')
if __name__=='__main__':main()
