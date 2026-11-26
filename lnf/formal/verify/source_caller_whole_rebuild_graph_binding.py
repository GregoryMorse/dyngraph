"""Versioned binding for actual finite native traversal semantic graph preservation."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_whole_rebuild_graph_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRedSeqRegistration_sourcedGraphInputReads', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_wholeRebuildGraphReads']
def products():
    predecessors = {}
    for name, checker in [('WHOLE_REBUILD_GRAPH_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerWholeRebuildGraph', 'SourceCallerSeedEdges', 'SourceCallerRegisteredSeedLayout', 'SourceWholeRebuildGraph', 'SourceDfsRebuildRun', 'SourceRebuildTraversalGraph', 'SourceRebuildDescentGraph', 'SourceCallerRebuildContinuation', 'SourceRebuildSetupContinuation', 'SourceRebuildRootScanContinuation', 'SourceRebuildPrepareStack', 'SourceRebuildPrivateStack', 'SourceRebuildVirtualParent', 'SourceRebuildChildPop', 'SourceRebuildTupleContinuation', 'SourceRebuildFirstRootDescent', 'SourceRebuildRootScan', 'SourceRebuildFirstRootPop', 'SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual root1 constructor, arbitrary integer registration list, chronological paired seed edges, literal private7 source argument [1], and complete finite native SourceWholeRebuildRun. Input: origin StorageLive, injective Option V label and real-node registration/root1 coverage. Semantic graph layout/cell addresses, successor lists, sourced and AFTER graph reads are derived existentially. No AFTER certificate, SourceOuterMemory, replay or physical layer. Fixed-vertex edge-update scope; no sorted-loop, termination, tree/interval row completeness or Jungle/timestamp correctness claim.',
        'closed_clause': 'Reuse actual registration/seed graph binding to derive graph dictionary/cell/set reads and exact semantic edge membership. Fresh source-argument allocation preserves those reads. Actual chronological input-domain proof derives live and graph registry. Compose complete native rebuild read preservation to obtain identical sourced and AFTER graph reads and exact seed-edge membership for the same derived layout.',
        'residual': 'Next sourceWholeRebuild_realRowCoverage: use actual native scan exhaustion/whole-row lemmas and semantic source enumeration to derive tree/interval row coverage through the finite while, without AFTER coverage premises. Jungle/parent/clock correspondence, sorted traversal, remaining12, whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_WHOLE_REBUILD_GRAPH_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Caller whole rebuild graph binding changed')
    print('Caller whole rebuild graph source binding passed; whole scopes partial.')
if __name__=='__main__':main()
