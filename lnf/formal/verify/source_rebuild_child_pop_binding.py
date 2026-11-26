"""Versioned binding for actual child pop and next while preparation."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_tuple_continuation_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildPrepare_noneTime', 'LNF.Reducible.DfsD3.sourceRebuildParentChildPush_popChild', 'LNF.Reducible.DfsD3.sourceRebuildParentChildPush_popDictionary', 'LNF.Reducible.DfsD3.sourceRebuildParentChildPush_whileChild']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_TUPLE_CONTINUATION_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildChildPop', 'SourceRebuildTupleContinuation', 'SourceRebuildFirstRootDescent', 'SourceRebuildRootScan', 'SourceRebuildFirstRootPop', 'SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Two actual consecutive SourceRebuildTuplePushRun parent-cursor and child-None operations, followed by actual arrayPopLast/readSubscript or actual finite SourceRebuildWhileRun. Pop/while composition starts from a typed empty BEFORE stack; dictionary result starts from a typed BEFORE dictionary. Arbitrary nodes, cursor, time and ordering mode. No desired AFTER reads, SourceOuterMemory or physical layer. Fixed-vertex edge-update scope; no whole traversal assertion.',
        'closed_clause': 'Actual preparation of a None pre-value takes the fresh branch and increments time by one. Actual parent/child pushes and pop derive observed child node and None pre-value, protect the parent tuple and leave exactly its reference on the stack. Actual pushes and pop preserve every BEFORE dictionary payload and its subscript reads. The actual next while cannot be done with a two-element stack; its head prepares the derived child/None at time+1 and binds the actual scan and remaining while tail, without AFTER premises.',
        'residual': 'Next sourceRebuildFirstDescend_parentAndStack: compose actual tree-node/virtual-edge frames protecting an empty BEFORE private stack and deriving parent[1]=integer0 from constructor virtual_root/add_node assignment; virtual-root edge append is not a parent assignment. Then compose child pop/while head with the first-descent theorem and carry semantic-node/Jungle/parent/clock invariants through the actual while. Remaining12, chronological graph/caller/address layout, whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_CHILD_POP_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild child pop binding changed')
    print('Rebuild child pop source binding passed; whole scopes partial.')
if __name__=='__main__':main()
