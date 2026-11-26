"""Versioned binding for actual tuple-push stack continuations."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_first_root_descent_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildTuplePush_contents', 'LNF.Reducible.DfsD3.sourceRebuildTuplePush_arrayFrame', 'LNF.Reducible.DfsD3.sourceRebuildTuplePush_dictionaryFrame', 'LNF.Reducible.DfsD3.sourceRebuildParentChildPush_contents']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_FIRST_ROOT_DESCENT_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildTupleContinuation', 'SourceRebuildFirstRootDescent', 'SourceRebuildRootScan', 'SourceRebuildFirstRootPop', 'SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual SourceRebuildTuplePushRun allocation of logical immutable two-slot tuple arrays and append to a typed BEFORE stack. Two actual consecutive pushes start from an empty BEFORE stack, with arbitrary parent, child and parent cursor values. Array frames use only BEFORE typing and address separation from the changed stack; dictionary frames derive separation from object kinds. No desired AFTER premise, SourceOuterMemory, physical layer or whole traversal assertion. Fixed-vertex edge-update scope remains unchanged.',
        'closed_clause': 'Actual fresh tuple allocation preserves the existing stack; append yields the extended stack, private12 tuple ownership and exact node/pre payload without overwriting the tuple. Actual pushes preserve existing arrays at other stack addresses and all dictionaries. Composing actual parent-cursor and child-None pushes from an empty stack derives the two tuple payloads and ordered parent/child stack, with both tuples separate from the stack; the second allocation/append preserves the first tuple.',
        'residual': 'Next sourceRebuildParentChildPush_popChild: derive child node/None and remaining parent-cursor stack from actual pop. Then sourceRebuildFirstDescend_parentAndStack must derive empty-stack protection through actual prepare/next/tree-node/virtual-edge operations and actual parent[1]=integer0 from constructor-derived virtual_root and add_node assignment. Complete while semantic-node/Jungle/parent/clock, remaining12, chronological graph/caller/address layout, whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_TUPLE_CONTINUATION_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild tuple continuation binding changed')
    print('Rebuild tuple continuation source binding passed; whole scopes partial.')
if __name__=='__main__':main()
