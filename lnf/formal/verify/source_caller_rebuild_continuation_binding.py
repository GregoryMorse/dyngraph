"""Versioned binding for actual caller-to-rebuild first-root continuation."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_setup_continuation_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRedSeqRegistration_rebuildInputDomain', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_rebuildFirstRootContinuation']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_SETUP_CONTINUATION_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerRebuildContinuation', 'SourceRebuildSetupContinuation', 'SourceRebuildRootScanContinuation', 'SourceRebuildPrepareStack', 'SourceRebuildPrivateStack', 'SourceRebuildVirtualParent', 'SourceRebuildChildPop', 'SourceRebuildTupleContinuation', 'SourceRebuildFirstRootDescent', 'SourceRebuildRootScan', 'SourceRebuildFirstRootPop', 'SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Ordinary origin StorageLive; actual root1 SourceRedSeqStateRun, arbitrary integer registration loop, actual labelled seed-edge loop, fresh private7 literal [integer1] source argument, actual rebuild setup/default root0 seed/finite native while. No sourced live/registry/type, desired AFTER tree reads, semantic labels or SourceOuterMemory premises. Fixed-vertex edge-update scope; no general totality or sorted traversal claim.',
        'closed_clause': 'Actual caller constructor/registration/seed derives caller storage and graph domain. Fresh source argument allocation derives native sourced live/graph registry, literal source payload and typed graph dictionary. Composing the actual setup/seed/first-root continuation derives parent[1]=0, popped parent0/cursor tuple, singleton parent stack, actual child1 fresh preparation at time3, actual child scan and remaining while tail.',
        'residual': 'Next sourceRebuildDescend_semanticGraphReads: BEFORE maintained storage and semantic GraphInputReads plus actual descend; compose actual tree-node/edge role frames and tuple-push allocation/array frames to protect graph dictionary/cells/sets and derive AFTER semantic graph reads. Then complete scan/while semantic-node/Jungle/parent/clock invariants and chronological graph/caller/address layout. Remaining12, whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_REBUILD_CONTINUATION_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Caller rebuild continuation binding changed')
    print('Caller rebuild continuation source binding passed; whole scopes partial.')
if __name__=='__main__':main()
