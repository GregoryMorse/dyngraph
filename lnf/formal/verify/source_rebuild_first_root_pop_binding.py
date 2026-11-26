"""Versioned binding for actual initial rebuild stack pop and first native while head."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_root_preparation_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildSetup_initialStack', 'LNF.Reducible.DfsD3.sourceBackendSeed_privateFrame', 'LNF.Reducible.DfsD3.sourceRebuildSetupSeed_initialStack', 'LNF.Reducible.DfsD3.sourceRebuildSetupSeed_firstPopRoot', 'LNF.Reducible.DfsD3.sourceRebuildSetupSeed_whileFirstRoot']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_ROOT_PREPARATION_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildFirstRootPop', 'SourceRebuildRootPreparation', 'SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsClockConstruction', 'SourceDfsTreeConstructor', 'SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual setup, literal root0 default tree/clock seed and finite normal native while run from time1. Ordinary BEFORE storage live and source-array/dictionary typing only; setup derives tuple/stack contents, roles and separation. The actual first pop/unpack derives node0/pre=None. No desired AFTER reads, SourceOuterMemory or physical layer. Fixed-vertex edge-update scope. Full traversal/semantic correspondence and caller continuation remain open.',
        'closed_clause': 'Actual setup produces the initial tuple [integer0,None] and singleton reference stack with distinct tuple/stack/allsources addresses. Actual backend tree/clock seed derives live storage and protects private payloads/owners; initial tuple and stack contents persist. Literal first pop empties the stack, unpacks node0/pre=None and preserves the complete concatenated allsources payload. Actual finite normal native while from time1 cannot finish immediately: its first head prepares virtual root at time2, creates the zero-index allsources cursor, and continues through the actual root scan and remaining while tail.',
        'residual': 'Next sourceRebuildRootScan_realChild: preserve real-valued allsources through actual native cursor advancement by deriving cursor/source separation from their payload kinds; induct actual skip/child/exhausted scan and decode every descended root candidate to a real semantic node. Compose actual constructor/registration/seed root enumeration with the first actual while head. Then reachable Jungle/parent/clock and chronological graph/caller/semantic-node address layout. Remaining12, whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_FIRST_ROOT_POP_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild first root pop binding changed')
    print('Rebuild first root pop source binding passed; whole scopes partial.')
if __name__=='__main__':main()
