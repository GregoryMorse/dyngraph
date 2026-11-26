"""Versioned binding for actual virtual-root parent assignment."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_child_pop_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceTreeAddNode_parentWrites', 'LNF.Reducible.DfsD3.sourceTreeAddEdge_virtualMutation', 'LNF.Reducible.DfsD3.sourceRebuildDescend_virtualParentWrites']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_CHILD_POP_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildVirtualParent', 'SourceRebuildChildPop', 'SourceRebuildTupleContinuation', 'SourceRebuildFirstRootDescent', 'SourceRebuildRootScan', 'SourceRebuildFirstRootPop', 'SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual default SourceDefaultTreeAddNodeRun, SourceDefaultTreeAddEdgeRun and SourceRebuildDescendRun. Ordinary BEFORE virtual_root integer and pred dictionary-reference reads, with source equal to that virtual root for the edge/descent result. Arbitrary child and cursor; no desired AFTER reads, SourceOuterMemory, traversal certificate or physical layer. Fixed-vertex edge-update scope. Constructor/history derivation of these BEFORE reads remains a separate composition obligation.',
        'closed_clause': 'Actual fresh child allocation preserves existing Tree attributes. Actual add_node parent-field read is bound to the BEFORE pred address; its dictionary write derives the child parent value from BEFORE virtual_root, and root-list append protects the written dictionary and virtual_root read. Actual edge headers bind their root argument to that value, ruling out the real-return branch when source is the virtual root; the remaining branch is an actual array append. Composing add_node, edge append and both actual tuple pushes derives exact final dictionary typing, child parent entry and its subscript read.',
        'residual': 'Next sourceRebuildFirstDescend_parentAndStack: derive empty private stack protection through actual prepare/next/tree-node/virtual-edge mutations and constructor/history BEFORE virtual_root0/pred field reads; combine this parent-write result with the actual first-descent, two-push and child-pop/while lemmas. Complete semantic-node/Jungle/parent/clock while invariants, remaining12, chronological graph/caller/address layout, whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_VIRTUAL_PARENT_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild virtual parent binding changed')
    print('Rebuild virtual parent source binding passed; whole scopes partial.')
if __name__=='__main__':main()
