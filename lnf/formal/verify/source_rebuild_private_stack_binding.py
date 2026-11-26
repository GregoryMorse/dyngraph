"""Versioned binding for actual private-stack protection and child continuation."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_virtual_parent_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceTreeAddNode_privateStack', 'LNF.Reducible.DfsD3.sourceTreeAddEdge_virtualPrivateStack', 'LNF.Reducible.DfsD3.sourceRebuildDescend_virtualParentAndStack', 'LNF.Reducible.DfsD3.sourceRebuildDescend_virtualChildWhile']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_VIRTUAL_PARENT_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildPrivateStack', 'SourceRebuildVirtualParent', 'SourceRebuildChildPop', 'SourceRebuildTupleContinuation', 'SourceRebuildFirstRootDescent', 'SourceRebuildRootScan', 'SourceRebuildFirstRootPop', 'SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'BEFORE MaintainedBackendStorage, private2 stack ownership and typed stack contents, with actual default add_node/virtual-root edge/descent and finite next while. Composed descent uses empty BEFORE stack and BEFORE virtual_root integer/pred reference reads. Arbitrary child, parent cursor, time and traversal ordering. No desired AFTER reads, SourceOuterMemory or physical layer. Constructor/setup/preparation/native-next derivation of these BEFORE facts remains an explicit composition obligation. Fixed-vertex edge-update scope.',
        'closed_clause': 'Actual add_node allocation protects old private stack ownership/contents; dictionary writes frame its array. Produced child/parent storage identifies the appended child-list owner, deriving role separation from private2 stack and protecting its contents. Actual virtual-root edge resolves root_succ ownership from Tree field provenance and separates its appended array from the stack. Composing actual tree mutations, parent write and two pushes derives exact final parent entry and parent-cursor/child-None tuples/stack order. Composing with actual next while derives child preparation at time+1, remaining parent tuple/stack and actual scan/tail.',
        'residual': 'Next sourceRebuildPrepare_privateStack and sourceRebuildNativeNext_emptyStack: derive protected stack ownership/empty contents through actual enter-clock, iterator allocation and native cursor advance, with separation derived from cursor/empty-stack shapes. Then bind actual constructor/setup/seed/pop BEFORE storage/root/parent/stack facts and compose sourceRebuildFirstDescend_parentAndStack/child while. Complete semantic-node/Jungle/parent/clock while invariants, remaining12, chronological graph/caller/address layout, whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_PRIVATE_STACK_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild private stack binding changed')
    print('Rebuild private stack source binding passed; whole scopes partial.')
if __name__=='__main__':main()
