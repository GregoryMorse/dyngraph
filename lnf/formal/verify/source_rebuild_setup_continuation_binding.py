"""Versioned binding for actual setup/seed first-root continuation."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_root_scan_continuation_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildSetupSeed_stackOwner', 'LNF.Reducible.DfsD3.sourceRebuildSetupSeed_whileFirstRootContinuation']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_ROOT_SCAN_CONTINUATION_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildSetupContinuation', 'SourceRebuildRootScanContinuation', 'SourceRebuildPrepareStack', 'SourceRebuildPrivateStack', 'SourceRebuildVirtualParent', 'SourceRebuildChildPop', 'SourceRebuildTupleContinuation', 'SourceRebuildFirstRootDescent', 'SourceRebuildRootScan', 'SourceRebuildFirstRootPop', 'SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Ordinary BEFORE StorageLive, GraphCellRegistry and typed literal [integer1] source array and graph dictionary; actual setup, root0/default backend seed and finite native while from time1. No stack/root/pred/cursor/visited AFTER observations are premises. Fixed-vertex edge-update scope. Actual caller constructor/registration/seed/source-argument binding is next.',
        'closed_clause': 'Actual setup private2 stack ownership is protected through backend seed. Actual first pop derives virtual0/None and empty stack. Seed constructor attributes and maintained pop/preparation frames derive root0/pred reads and storage. Preparation derives empty private2 stack, exact virtual0 visited membership and native root cursor. Composing actual first scan and while derives parent[1]=0, popped parent0/cursor tuple, singleton parent stack, actual fresh child1 preparation at time3, actual child scan and remaining while tail.',
        'residual': 'Next sourceRedSeqRegistration_rebuildFirstRootContinuation: derive BEFORE live/graph registry and source/dictionary typing from actual root1 constructor, registration, seed edges and literal source-argument allocation, then apply sourceRebuildSetupSeed_whileFirstRootContinuation. Complete semantic-node/Jungle/parent/clock while invariants, remaining12, chronological graph/caller/address layout, whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_SETUP_CONTINUATION_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild setup continuation binding changed')
    print('Rebuild setup continuation source binding passed; whole scopes partial.')
if __name__=='__main__':main()
