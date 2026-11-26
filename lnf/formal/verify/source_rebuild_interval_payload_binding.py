"""Versioned binding for actual native interval payload shape and caller composition."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_interval_domain_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in [
    'sourceTreeAddNode_existingIntervalPayloadFrame', 'sourceTreeAddEdge_existingIntervalPayloadFrame',
    'sourceRebuildTuplePush_existingIntervalPayloadFrame', 'sourceRebuildDescend_existingIntervalPayloadFrame',
    'arraySet_sourceIntervalPayload', 'sourceRebuildNext_intervalPayloadShape',
    'sourceRebuildDescend_intervalPayloadShape', 'sourceRebuildExitClock_intervalPayloadShape',
    'sourceRebuildScan_intervalPayloadShape', 'sourceRebuildEnterClock_intervalPayloadShape',
    'sourceRebuildPrepare_intervalPayloadShape', 'sourceRebuildWhile_intervalPayloadShape',
    'sourceBackendSeed_intervalPayloadShape', 'sourceWholeRebuild_intervalPayloadShape',
    'sourceRedSeqRegistration_wholeRebuildIntervalPayloads']]
def products():
    name = 'REBUILD_INTERVAL_DOMAIN_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceWholeRebuildIntervalPayloads', 'SourceRebuildIntervalPayloadLoop',
               'SourceRebuildIntervalPayloadShape', 'SourceRebuildIntervalPayloadFrames'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Actual finite native/default preparation, scan, while and whole rebuild; scan/while begin with maintained backend storage, actual private-stack ownership, actual successor-field binding and BEFORE payload shape. SourceBackendSeed empty clock derives payload shape; actual setup/default seed derive storage/stack/field. Whole rebuild return allocation frames contents. Caller combines prior audited real visitation/reference domains from actual initialization, registration, chronological seed edges and singleton source allocation with injective root1/virtual0 labels and fixed vertex coverage. No AFTER payload, completed post, SourceOuterMemory or semantic tree certificate.',
        'closed_clause': 'Actual descent preserves existing interval-list payloads through tree node/edge effects and tuple pushes by ownership. Any actual arraySet at slot1 with an integer preserves two-slot integer-entry/optional-integer-exit shape, including a receiver alias. Actual native next, descent and exit compose scan shape. Actual entry allocates its two-slot row; old keys and arrays survive visited insertion, allocation, key update and reverse writes. Private stack ownership protects interval rows during actual pop. Actual while induction preserves all current interval payloads. Empty clock construction supplies initial shape; actual whole rebuild including return allocation derives the shape without a BEFORE oracle. Actual caller composition yields an owned two-slot row with integer entry and optional integer exit for every in-scope real vertex.',
        'residual': 'Optional integer exit still permits None. Next sourceRebuildScan_pendingPostConservation ties unfinished interval posts to actual active/pending rows, inducting actual scan branches and tuple pushes; native cursor ownership protects interval payloads during advance, actual exit closes its node and ownership separates other labels. Compose actual while stack completion to eliminate None. Native child/parent row domains need descent/pending provenance. Jungle/parent/clock semantic correspondence, sorted traversal, remaining12, whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_INTERVAL_PAYLOAD_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild interval payload binding changed')
    print('Rebuild interval payload source binding passed; whole scopes partial.')
if __name__=='__main__':main()
