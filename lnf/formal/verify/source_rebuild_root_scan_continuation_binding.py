"""Versioned binding for actual first root scan parent/stack and child continuation."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_prepare_stack_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildRootScan_firstRealRoot_context', 'LNF.Reducible.DfsD3.sourceRebuildRootScan_firstRealRoot_parentAndStack', 'LNF.Reducible.DfsD3.sourceRebuildRootScan_firstRealRoot_childWhile']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_PREPARE_STACK_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildRootScanContinuation', 'SourceRebuildPrepareStack', 'SourceRebuildPrivateStack', 'SourceRebuildVirtualParent', 'SourceRebuildChildPop', 'SourceRebuildTupleContinuation', 'SourceRebuildFirstRootDescent', 'SourceRebuildRootScan', 'SourceRebuildFirstRootPop', 'SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual normal native root0 scan at zero stored cursor index, over an integer1-prefixed source array, with BEFORE maintained storage, private2 empty stack, virtual_root0/pred reads, cursor typing and visited membership exactly integer0. The child-while composition includes the actual remaining finite while at scan time. Arbitrary rest of sources, scan local index and time. No desired AFTER reads, SourceOuterMemory or physical layer; fixed-vertex edge-update scope. Constructor/setup/seed/pop/preparation derivation of these BEFORE facts remains a separate obligation.',
        'closed_clause': 'Actual first root scan cannot skip integer1 or exhaust the nonempty zero-index source row. Its actual next operation derives the intermediate descent storage, protected private2 empty stack and Tree virtual_root/pred reads. Composing actual first descent derives parent[1]=integer0 and the parent0/cursor plus child1/None tuples in stack order, at unchanged scan time. Composing the actual remaining while derives child1 fresh preparation at time+1, protected remaining parent tuple/stack, actual child scan and actual while tail.',
        'residual': 'Next sourceRebuildSetupSeed_whileFirstRootContinuation: reuse sourceRebuildSetupSeed_maintained, sourceBackendSeed_attributes, sourceRebuildSetupSeed_firstPopRoot and first visited/preparation frames to derive all current BEFORE storage/root/pred/stack/cursor/visited facts from actual setup/root0 seed/first pop/preparation, then apply this scan/child-while composition. Bind actual root1 constructor/registration/seed/source argument thereafter. Complete semantic-node/Jungle/parent/clock while invariants, remaining12, chronological graph/caller/address layout, whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_ROOT_SCAN_CONTINUATION_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild root scan continuation binding changed')
    print('Rebuild root scan continuation source binding passed; whole scopes partial.')
if __name__=='__main__':main()
