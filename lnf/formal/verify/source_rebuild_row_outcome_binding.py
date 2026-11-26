"""Versioned binding for actual finite native traversal semantic graph preservation."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_whole_rebuild_graph_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildScan_timeCases', 'LNF.Reducible.DfsD3.sourceRebuildScan_nativeZeroRowOutcome', 'LNF.Reducible.DfsD3.sourceRebuildPreScan_nativeRowOutcome_tailVisited', 'LNF.Reducible.DfsD3.sourceRebuildPrepare_freshTailVisited']
def products():
    predecessors = {}
    for name, checker in [('CALLER_WHOLE_REBUILD_GRAPH_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildRowOutcome', 'SourceRebuildExhaustionCoverage', 'SourceRebuildVisitedEvolution', 'SourceRebuildSemanticNext', 'SourceCallerWholeRebuildGraph', 'SourceCallerSeedEdges', 'SourceCallerRegisteredSeedLayout', 'SourceWholeRebuildGraph', 'SourceDfsRebuildRun', 'SourceRebuildTraversalGraph', 'SourceRebuildDescentGraph', 'SourceCallerRebuildContinuation', 'SourceRebuildSetupContinuation', 'SourceRebuildRootScanContinuation', 'SourceRebuildPrepareStack', 'SourceRebuildPrivateStack', 'SourceRebuildVirtualParent', 'SourceRebuildChildPop', 'SourceRebuildTupleContinuation', 'SourceRebuildFirstRootDescent', 'SourceRebuildRootScan', 'SourceRebuildFirstRootPop', 'SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual scan/prepare/finite while-tail executions and ordinary BEFORE typed visited set. Native real-row outcome uses BEFORE GraphInputReads and an actual zero cursor; pre-scan composition also uses label none=0. Fresh entry/tail visitation allows native/sorted mode. No AFTER membership/coverage/time premise, SourceOuterMemory, replay or physical layer. Fixed-vertex edge-update scope; no global stack-frontier, tree/interval row coverage or termination claim.',
        'closed_clause': 'Actual scan induction derives exactly unchanged time or plus one. Native zero-row scan either exits at time+1 with all semantic successors visited, or returns unchanged time after actual descent to an unvisited semantic child. Actual native iterator plus scan and finite while tail preserve completed-row visitation. Actual fresh preparation, scan set frame and finite while tail derive final visitation of the entered node and retention of all previous visited values.',
        'residual': 'Next sourceRebuildDescend_privateCursor: derive protection of the suspended private11 parent cursor through actual tree-node, tree-edge and tuple pushes using ownership separation and actual storage; then prove stack-frontier invariant and global source enumeration coverage. Whole sourceWholeRebuild_realRowCoverage remains open. Jungle/parent/clock correspondence, sorted traversal, remaining12, whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_ROW_OUTCOME_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild row outcome binding changed')
    print('Rebuild row outcome source binding passed; whole scopes partial.')
if __name__=='__main__':main()
