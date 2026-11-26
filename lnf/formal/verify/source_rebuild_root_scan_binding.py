"""Versioned binding for actual native root scanning and constructor/registration first-root scope."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_first_root_pop_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildRootNext_arrayContents', 'LNF.Reducible.DfsD3.sourceRebuildRootNext_realMember', 'LNF.Reducible.DfsD3.sourceRebuildRootScan_realChild', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_rebuildFirstRootScope']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_FIRST_ROOT_POP_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildRootScan', 'SourceRebuildFirstRootPop', 'SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual native root iterator/scan and actual root1 constructor, semantic-label registration, seed edges, singleton-root source allocation, setup, literal root0/default backend seed and finite normal while. Ordinary BEFORE storage live and injective real-root1/virtual0 labels only in the composed theorem. Native scan premises use BEFORE source/cursor typing and real preimages derived by audited enumeration. No desired AFTER reads or SourceOuterMemory. Fixed-vertex edge scope; first root scan only, not whole traversal or caller continuation.',
        'closed_clause': 'Real-only root-list payload and reference-containing native cursor derive source/cursor separation without a supplied nonalias premise. Actual native advancement preserves allsources. Actual next yields a real label occurring in the original root list. Induction over actual skip/child/exhausted root scan derives either its literal exit-time increment or a real-member descent with observed unvisited guard. Composing actual constructor/registration/seed enumeration and actual first while head binds descended candidates exactly within registered nodes or the real root, with the actual remaining while tail.',
        'residual': 'Next sourceRebuildSetupSeed_firstVisitedRoot: derive empty visited payload/ownership from actual setup, protect through backend seed and initial pop, and derive visited membership exactly virtual0 after actual fresh preparation. Compose zero-index source observation and literal singleton-root prefix to prove first actual root scan descends specifically to real root1, not merely an arbitrary scoped candidate. Then actual while reachable Jungle/parent/clock correspondence and chronological caller/semantic-node address layout. Remaining12, whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_ROOT_SCAN_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild root scan binding changed')
    print('Rebuild root scan source binding passed; whole scopes partial.')
if __name__=='__main__':main()
