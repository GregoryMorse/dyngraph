"""Versioned binding for actual finite while root debt and root scan coverage."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_while_semantic_frontier_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildWhile_rootDebtClosure', 'LNF.Reducible.DfsD3.sourceRebuildRootScan_rootDebtCoverage', 'LNF.Reducible.DfsD3.sourceRebuildRootScanWhile_rootCoverage']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_WHILE_SEMANTIC_FRONTIER_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildWhileRootDebt', 'SourceRebuildWhileSemanticFrontier', 'SourceRebuildRootListFrames', 'SourceRebuildSemanticRowScans', 'SourceRebuildSemanticRowTransitions', 'SourceRebuildSemanticPendingRows', 'SourceRebuildSemanticRootEntry', 'SourceRebuildSemanticFrontierBranches', 'SourceRebuildSemanticFrontierSteps', 'SourceRebuildRootDebtConservation', 'SourceRebuildPendingDebtConservation', 'SourceRebuildSemanticPendingScan', 'SourceRebuildSemanticPendingNext', 'SourceRebuildSemanticPendingPreparation', 'SourceRebuildSemanticPendingPop', 'SourceRebuildSemanticPreparation', 'SourceRebuildPendingSemanticSuffix', 'SourceRebuildSemanticSuffix', 'SourceRebuildSuffixDebt', 'SourceWholeRebuildPendingStack', 'SourceRebuildPendingLoop', 'SourceRebuildPendingPreparation', 'SourceRebuildPendingStack', 'SourceRebuildScanTupleFrame', 'SourceRebuildPrepareStack', 'SourceRebuildTupleProtection', 'SourceRebuildPendingFrontier', 'SourceRebuildCursorProtection', 'SourceRebuildPrivateStack', 'SourceRebuildTupleContinuation', 'SourceDfsTreeCore', 'SourceRebuildRowOutcome', 'SourceRebuildExhaustionCoverage', 'SourceRebuildVisitedEvolution', 'SourceRebuildSemanticNext', 'SourceCallerWholeRebuildGraph', 'SourceCallerSeedEdges', 'SourceCallerRegisteredSeedLayout', 'SourceWholeRebuildGraph', 'SourceDfsRebuildRun', 'SourceRebuildTraversalGraph', 'SourceRebuildDescentGraph', 'SourceCallerRebuildContinuation', 'SourceRebuildSetupContinuation', 'SourceRebuildRootScanContinuation', 'SourceRebuildPrepareStack', 'SourceRebuildPrivateStack', 'SourceRebuildVirtualParent', 'SourceRebuildChildPop', 'SourceRebuildTupleContinuation', 'SourceRebuildFirstRootDescent', 'SourceRebuildRootScan', 'SourceRebuildFirstRootPop', 'SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'BEFORE maintained storage, semantic graph reads, virtual label zero, private8 real-label root-list array, owned typed visited set, native pending stack with semantic row shape, actual successor field and actual finite native executions. While debt closure additionally requires BEFORE root debts; root-scan coverage derives them from BEFORE actual private11 cursor payload [reference allsources,integer zero] and actual root scan. Fixed-vertex scope, no desired AFTER premise or SourceOuterMemory.',
        'closed_clause': 'Actual while induction discharges all saved unvisited root-label obligations at executed empty-stack exit. Pop transports and partitions debts; fresh preparation discharges the entered label and preserves other debts; resumed cursor exposes its suffix; real/virtual native scan conserves debts, and actual row uniqueness joins semantic shape. Actual root scan from zero derives obligations for every unvisited root-list label without a coverage premise. Composing that scan with actual while proves all root-list labels visited.',
        'residual': 'Next sourceRebuildSetupSeed_whileRootCoverage binds actual setup/seed first pop, fresh virtual-root preparation and native zero-index cursor to the root scan/while theorem; caller registration/seed enumeration binds root-list membership to every in-scope real vertex. No assumed root-debt coverage at initial setup: root obligations arise from actual fresh root preparation/first scan. Whole graph-row coverage, Jungle/parent/clock, sorted traversal, remaining12, whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_WHILE_ROOT_DEBT_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild while root debt binding changed')
    print('Rebuild while root debt source binding passed; whole scopes partial.')
if __name__=='__main__':main()
