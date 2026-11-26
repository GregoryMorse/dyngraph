"""Versioned binding for actual rebuild setup, tree seed and fresh root preparation."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_root_enumeration_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildEnterClock_arrayContents', 'LNF.Reducible.DfsD3.sourceRebuildRootPre_realCursor', 'LNF.Reducible.DfsD3.sourceRebuildRootPrepare_realCursor', 'LNF.Reducible.DfsD3.sourceRebuildRootPrepare_nextRealLabel', 'LNF.Reducible.DfsD3.sourceRebuildSetup_rootListOwned', 'LNF.Reducible.DfsD3.sourceBackendSeed_privateArrayContents', 'LNF.Reducible.DfsD3.sourceRebuildSetupSeed_rootPrepareContents']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_ROOT_ENUMERATION_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual source setup, literal root0 default tree/clock seed and fresh native root preparation. Ordinary BEFORE storage live and source-array/dictionary typing; setup derives private root-list ownership. Entry-clock array protection derives separation from actual object kinds. No SourceOuterMemory, desired AFTER reads or physical layer. Fixed-vertex edge scope. Prepared-next decoding assumes the already-proved real preimages of the BEFORE root-list payload. Actual initial stack pop and complete caller/while continuation are not yet bound.',
        'closed_clause': 'Actual entry-clock visit/interval/reverse writes preserve every existing array payload. Actual virtual-root native pre allocates cursor [reference allsources, integer0] and preserves allsources. Fresh actual root preparation derives exact time increment and those cursor/root-list reads; its next yield has a real semantic label. Actual setup derives private root-list ownership and live storage; audited constructor private frames and clock allocations protect its payload through actual backend seed. Composing setup/seed/preparation derives cursor and complete concatenated source-list payload without AFTER premises.',
        'residual': 'Next sourceRebuildSetupSeed_firstPopRoot: derive actual setup stack tuple contents/ownership, preserve through backend seed with existing private frames, and reduce the actual first pop to virtual root0 and pre=None while protecting allsources; compose preparation and root decoding. Then actual while traversal reachable Jungle/parent/clock and chronological caller/semantic-node address layout. Remaining12, whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_ROOT_PREPARATION_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild root preparation binding changed')
    print('Rebuild root preparation source binding passed; whole scopes partial.')
if __name__=='__main__':main()
