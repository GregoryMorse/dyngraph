"""Versioned binding for actual finite native traversal semantic graph preservation."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_row_outcome_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceTreeAddNode_privateCursor', 'LNF.Reducible.DfsD3.sourceTreeAddEdge_privateCursor', 'LNF.Reducible.DfsD3.sourceRebuildTuplePush_privateCursor', 'LNF.Reducible.DfsD3.sourceRebuildDescend_privateCursor']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_ROW_OUTCOME_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildCursorProtection', 'SourceRebuildPrivateStack', 'SourceRebuildTupleContinuation', 'SourceDfsTreeCore', 'SourceRebuildRowOutcome', 'SourceRebuildExhaustionCoverage', 'SourceRebuildVisitedEvolution', 'SourceRebuildSemanticNext', 'SourceCallerWholeRebuildGraph', 'SourceCallerSeedEdges', 'SourceCallerRegisteredSeedLayout', 'SourceWholeRebuildGraph', 'SourceDfsRebuildRun', 'SourceRebuildTraversalGraph', 'SourceRebuildDescentGraph', 'SourceCallerRebuildContinuation', 'SourceRebuildSetupContinuation', 'SourceRebuildRootScanContinuation', 'SourceRebuildPrepareStack', 'SourceRebuildPrivateStack', 'SourceRebuildVirtualParent', 'SourceRebuildChildPop', 'SourceRebuildTupleContinuation', 'SourceRebuildFirstRootDescent', 'SourceRebuildRootScan', 'SourceRebuildFirstRootPop', 'SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual tree-node/edge/tuple-push/descent runs. Ordinary BEFORE maintained backend storage, typed private11 cursor and private2 stack ownership; edge/descent also BEFORE succ field equal to the maintained children address. This BEFORE receiver binding is necessary since role ownership alone does not identify the child dictionary address. No AFTER cursor/owner or frame premise, SourceOuterMemory, replay or physical layer. Fixed-vertex edge-update scope; no global frontier/coverage or termination claim.',
        'closed_clause': 'Actual tree-node allocation, child/parent stores and root append preserve private11 cursor ownership/payload. Both virtual and real actual tree-edge branches protect cursor through owned child-array removal/append and parent write. Actual tuple push protects cursor by cursor/stack role separation and fresh allocation. Composition derives identical cursor payload and private11 ownership after complete actual descent, transporting the succ field and stack ownership through actual histories.',
        'residual': 'Next sourceRebuildPre_nativeCursorOwned: derive private11 cursor ownership from actual native iterator allocation, then formulate and prove the stack-frontier invariant using pending parent row suffixes, child None tuples and visited membership. Global sourceWholeRebuild_realRowCoverage remains open. Jungle/parent/clock correspondence, sorted traversal, remaining12, whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_CURSOR_PROTECTION_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild cursor protection binding changed')
    print('Rebuild cursor protection source binding passed; whole scopes partial.')
if __name__=='__main__':main()
