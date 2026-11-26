"""Versioned binding for actual rebuild descent semantic graph preservation."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_rebuild_continuation_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.graphPayloadFrame_semanticGraphReads', 'LNF.Reducible.DfsD3.sourceTreeAddEdge_semanticGraphReads', 'LNF.Reducible.DfsD3.sourceRebuildTuplePush_semanticGraphReads', 'LNF.Reducible.DfsD3.sourceRebuildDescend_semanticGraphReads']
def products():
    predecessors = {}
    for name, checker in [('CALLER_REBUILD_CONTINUATION_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildDescentGraph', 'SourceCallerRebuildContinuation', 'SourceRebuildSetupContinuation', 'SourceRebuildRootScanContinuation', 'SourceRebuildPrepareStack', 'SourceRebuildPrivateStack', 'SourceRebuildVirtualParent', 'SourceRebuildChildPop', 'SourceRebuildTupleContinuation', 'SourceRebuildFirstRootDescent', 'SourceRebuildRootScan', 'SourceRebuildFirstRootPop', 'SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Arbitrary semantic node type/root/successor lists and BEFORE GraphInputReads. Payload transport uses BEFORE GraphCellRegistry plus actual protected-region frame. Actual default tree edge/descent uses BEFORE MaintainedBackendStorage for the same graph dictionary; tuple push uses BEFORE live/graph registry. Arbitrary parent/child/cursor; both real and virtual tree edges. No desired AFTER graph reads, SourceOuterMemory, caller oracle, finite replay or physical layer. Fixed-vertex edge-update scope.',
        'closed_clause': 'Graph payload frames derive semantic dictionary, cell and set reads using actual registry ownership. Actual default tree edges preserve semantic graph reads through array remove/append and the derived parent-dictionary write, including virtual branches. Actual tuple pushes preserve them through fresh allocation and array append. Actual rebuild descent composes node-add payload frame, default edge preservation and both tuple pushes to derive the same semantic graph reads AFTER.',
        'residual': 'Next sourceRebuildEnterClock_semanticGraphReads and sourceRebuildExitClock_semanticGraphReads: BEFORE maintained storage/semantic graph reads and private visited owner for entry; compose visited graph frame, interval store and reverse-write frames, derive visited-owner persistence, then iterator allocation/preparation and actual scan/while semantic preservation. Complete semantic-node/Jungle/parent/clock invariants, chronological graph/caller/address layout, remaining12, whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_DESCENT_GRAPH_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild descent graph binding changed')
    print('Rebuild descent graph source binding passed; whole scopes partial.')
if __name__=='__main__':main()
