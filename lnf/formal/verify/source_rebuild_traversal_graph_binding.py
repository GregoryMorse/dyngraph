"""Versioned binding for actual finite native traversal semantic graph preservation."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_descent_graph_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.maintainedHistory_existingOwner', 'LNF.Reducible.DfsD3.sourceRebuildEnterClock_semanticGraphReads', 'LNF.Reducible.DfsD3.sourceRebuildExitClock_semanticGraphReads', 'LNF.Reducible.DfsD3.sourceRebuildPre_semanticGraphReads', 'LNF.Reducible.DfsD3.sourceRebuildPrepare_semanticGraphReads', 'LNF.Reducible.DfsD3.sourceRebuildScan_semanticGraphReads', 'LNF.Reducible.DfsD3.sourceRebuildWhile_semanticGraphReads']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_DESCENT_GRAPH_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildTraversalGraph', 'SourceRebuildDescentGraph', 'SourceCallerRebuildContinuation', 'SourceRebuildSetupContinuation', 'SourceRebuildRootScanContinuation', 'SourceRebuildPrepareStack', 'SourceRebuildPrivateStack', 'SourceRebuildVirtualParent', 'SourceRebuildChildPop', 'SourceRebuildTupleContinuation', 'SourceRebuildFirstRootDescent', 'SourceRebuildRootScan', 'SourceRebuildFirstRootPop', 'SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Arbitrary semantic node/root/successor lists and BEFORE GraphInputReads. Actual clock/preparation/scan/finite while use ordinary BEFORE MaintainedBackendStorage for the same graph dictionary; entry/preparation/while also use BEFORE privateVisitedRole ownership. No desired AFTER graph reads or ownership, SourceOuterMemory, whole-run certificate, replay or physical layer. Native scan/while only; iterator allocation/preparation also preserves reads in sorted mode. Fixed-vertex edge-update scope.',
        'closed_clause': 'Actual maintained history preserves existing owners by freshness and unchanged mutation owner maps. Actual entry visited insertion, interval store and reverse write preserve semantic graph reads. Actual exit slot/reverse write and native/sorted iterator allocation preserve them. Actual fresh/resume preparation composes those frames. Induction on actual native scan and complete finite native while derives identical AFTER semantic graph reads, transporting private visited ownership through actual preparation and scan histories.',
        'residual': 'Next sourceWholeRebuild_semanticGraphReads: actual setup derives protected semantic reads, visited private3 owner and ordinary registry/live; actual backend seed private frame preserves them; compose complete finite native while and fresh return tuple. Then bind chronological caller/semantic-node address layout and derive Jungle/parent/clock correspondence, remaining12, whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_TRAVERSAL_GRAPH_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild traversal graph binding changed')
    print('Rebuild traversal graph source binding passed; whole scopes partial.')
if __name__=='__main__':main()
