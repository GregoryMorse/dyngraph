"""Versioned binding for actual initial visited membership and literal first root descent."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_root_scan_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildSetupSeed_emptyVisited', 'LNF.Reducible.DfsD3.sourceRebuildSetupSeed_firstVisitedRoot', 'LNF.Reducible.DfsD3.sourceRebuildRootScan_firstRealRoot', 'LNF.Reducible.DfsD3.sourceRebuildSetupSeed_whileFirstDescends', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_rebuildFirstRootDescends']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_ROOT_SCAN_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildFirstRootDescent', 'SourceRebuildRootScan', 'SourceRebuildFirstRootPop', 'SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual root1 constructor, arbitrary actual registration and seed-edge history, literal singleton integer1 source argument allocation, setup, root0 default backend seed and finite normal native while. Ordinary BEFORE storage live only in the composed theorem; source-array/dictionary typing is derived. Actual setup derives empty visited typing/ownership, protected through actual seed/pop. No desired AFTER reads, SourceOuterMemory or physical layer. Fixed-vertex scope. This literal first descent does not require injective semantic labels, and does not assert full traversal/semantic correctness.',
        'closed_clause': 'Actual setup creates empty visited and private visited ownership; backend seed private frames protect it. Actual stack pop preserves sets; actual fresh preparation membership is exactly integer0. Actual native scan at zero cursor over a literal integer1-prefixed root list cannot skip or exhaust: its observed first candidate is1 and initially unvisited. It descends from virtual0 to real-root literal1 at unchanged scan time, preserving visited payload through descent. Composing actual constructor/registration/seed/source-argument/setup/backend-seed/first while head yields that actual descent and remaining while tail from time2 without AFTER premises.',
        'residual': 'Next sourceRebuildFirstDescend_parentAndStack: derive the actual parent[1]=integer0 write and parent-cursor/child-None stack continuations through actual tree-node/edge/tuple pushes, using existing constructor field reads and dictionary/array frames; bind the next actual pop/preparation of real root1. Then carry source semantic-node, reachable Jungle/parent/clock invariants through the actual while. Remaining12, chronological graph/caller/address layout, whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_FIRST_ROOT_DESCENT_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild first root descent binding changed')
    print('Rebuild first root descent source binding passed; whole scopes partial.')
if __name__=='__main__':main()
