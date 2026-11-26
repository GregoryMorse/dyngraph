"""Versioned binding for actual preparation and native-next stack protection."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_private_stack_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildEnterClock_privateStack', 'LNF.Reducible.DfsD3.sourceRebuildPre_privateStack', 'LNF.Reducible.DfsD3.sourceRebuildPrepare_privateStack', 'LNF.Reducible.DfsD3.sourceRebuildNativeNext_emptyStack', 'LNF.Reducible.DfsD3.sourceRebuildRootPrepare_nextEmptyStack']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_PRIVATE_STACK_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildPrepareStack', 'SourceRebuildPrivateStack', 'SourceRebuildVirtualParent', 'SourceRebuildChildPop', 'SourceRebuildTupleContinuation', 'SourceRebuildFirstRootDescent', 'SourceRebuildRootScan', 'SourceRebuildFirstRootPop', 'SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual enter-clock, native/sorted iterator allocation and fresh/resume preparation, with BEFORE private2 stack ownership and typed stack array. Native-next frame uses BEFORE empty stack and two-slot cursor typing, deriving their separation from shapes. Root prepare/next composition uses only BEFORE stack ownership/empty payload and source-array typing, deriving the cursor from actual native virtual0 fresh preparation. Arbitrary time/result/local index. No desired AFTER reads, SourceOuterMemory, physical layer or whole traversal certificate; fixed-vertex edge-update scope.',
        'closed_clause': 'Actual visited insertion separates its set from the stack array; fresh interval allocation preserves the old stack owner and contents, and dictionary stores preserve arrays. Actual iterator allocations protect old stack owner/contents; fresh/resume preparation composes these frames. A two-slot native cursor cannot alias an empty stack; actual cursor advancement protects the stack. Composing actual virtual0 None preparation and native-next derives time+1, protected private2 stack ownership and empty next heap stack, with cursor typing derived from actual allocation.',
        'residual': 'Next sourceRebuildRootScan_firstRealRoot_parentAndStack: from BEFORE maintained storage, private2 empty stack, virtual_root0/pred reads, integer1-prefixed sources/cursor and exact initial virtual0 visited membership, use actual scan observations/guards, next stack frame and maintained-history field frames to compose actual first descent parent/tuples/stack; bind actual child while. Then derive those BEFORE facts through actual constructor/setup/seed/pop/preparation, without AFTER premises. Complete semantic-node/Jungle/parent/clock while invariants, remaining12, chronological graph/caller/address layout, whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_PREPARE_STACK_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild prepare stack binding changed')
    print('Rebuild prepare stack source binding passed; whole scopes partial.')
if __name__=='__main__':main()
