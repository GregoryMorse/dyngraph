"""Versioned binding for actual caller constructed clock rows."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
# Preload an immutable ancestor to keep Python import nesting bounded.
# All original recursive products/equality guards still execute below.
import source_caller_root1_key_binding
import source_rebuild_existing_rows_binding
import source_caller_constructed_graph_hierarchy_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceWholeRebuild_virtualVisited', 'LNF.Reducible.DfsD3.sourceWholeRebuild_virtualCompletedInterval', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_constructedClockRows']
def products():
    name = 'CALLER_CONSTRUCTED_GRAPH_HIERARCHY_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceWholeRebuildVirtualInterval', 'SourceCallerConstructedClockRows'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Actual finite native-order SourceWholeRebuildRun; caller composition uses actual initialization, registration, chronological paired seed edges and source argument allocation, BEFORE origin live, injective labels, root1/virtual0 and fixed finite vertex coverage. Completed clock payloads are Int; Nat bounds and reverse-clock semantics are separate obligations.',
        'closed_clause': 'Actual first-root entry visits virtual label zero; visited membership survives the native loop and return allocation. Completed virtual and real intervals compose into one Option V clock layout with actual dictionary reads, interval-list owners, two-Int payloads and timestamp storage. Three roots; no desired AFTER or SourceOuterMemory premises.',
        'residual': 'Next sourceRebuildWhile_timeMonotone: induct on the actual while run, compose prepare time cases and sourceRebuildScan_timeCases, and carry nonnegative time from the initial clock. Then derive nonnegative interval payloads for Nat projection. Reverse-clock decoding/correspondence, semantic Jungle, reverse incidence, acyclicity, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_CONSTRUCTED_CLOCK_ROWS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Caller constructed clock rows binding changed')
    print('Caller constructed clock rows source binding passed; whole scopes partial.')
if __name__=='__main__':main()
