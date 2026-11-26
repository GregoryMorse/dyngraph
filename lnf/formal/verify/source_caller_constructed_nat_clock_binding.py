"""Versioned binding for actual caller Nat clock rows."""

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
import source_rebuild_time_bounds_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.arraySet_sourceIntervalPayloadNonnegative', 'LNF.Reducible.DfsD3.sourceRebuildNext_intervalPayloadNonnegative', 'LNF.Reducible.DfsD3.sourceRebuildDescend_intervalPayloadNonnegative', 'LNF.Reducible.DfsD3.sourceRebuildExitClock_intervalPayloadNonnegative', 'LNF.Reducible.DfsD3.sourceRebuildScan_intervalPayloadNonnegative', 'LNF.Reducible.DfsD3.sourceRebuildEnterClock_intervalPayloadNonnegative', 'LNF.Reducible.DfsD3.sourceRebuildPrepare_intervalPayloadNonnegative', 'LNF.Reducible.DfsD3.sourceRebuildWhile_intervalPayloadNonnegative', 'LNF.Reducible.DfsD3.sourceBackendSeed_intervalPayloadNonnegative', 'LNF.Reducible.DfsD3.sourceWholeRebuild_intervalPayloadNonnegative', 'LNF.Reducible.DfsD3.sourceWholeRebuild_completedNatPayloads', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_constructedNatClockRows']
def products():
    name = 'REBUILD_TIME_BOUNDS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildIntervalNonnegativeScan', 'SourceRebuildIntervalNonnegativeLoop', 'SourceWholeRebuildNatPayloads', 'SourceCallerConstructedNatClockRows'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Actual finite rebuild on live registered graph storage; scan/while preserve a BEFORE nonnegative-payload invariant and nonnegative input time, with actual ownership/child-field reads. Whole rebuild discharges those premises from empty seed/time one. Caller uses actual initialization/registration/chronological paired seed edges, injective labels, root1/virtual0 and fixed finite vertex coverage.',
        'closed_clause': 'Actual interval entry, cursor/descend/exit, prepare and finite while preserve nonnegative starts and optional posts. Empty seed plus initial time one derives the whole invariant; executed completed-post conservation removes None and converts actual Int payloads to Nat. Caller composition supplies owned two-Nat rows for every Option V vertex, including virtual root. No desired AFTER or SourceOuterMemory premises.',
        'residual': 'Next sourceRebuildEnterClock_reverseNodeLabels: show actual reverse dictionary writes preserve decoded labels given the executed semantic node, then compose prepare/scan/while with existing semantic pending rows and empty reverse seed. Derive full reverse reads including absence for ClockEventMemory. Semantic Jungle, reverse incidence, acyclicity, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_CONSTRUCTED_NAT_CLOCK_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Caller Nat clock rows binding changed')
    print('Caller Nat clock rows source binding passed; whole scopes partial.')
if __name__=='__main__':main()
