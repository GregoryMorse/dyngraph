"""Versioned binding for actual visited/pending and whole-caller row domains of native row domains."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
# Preload an immutable ancestor to keep Python import nesting bounded.
# All original recursive products/equality guards still execute below.
import source_caller_root1_key_binding
import source_rebuild_scan_tree_rows_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in [
    'sourceRebuildPrepare_visitedTreeRowDomain', 'sourceRebuildScan_visitedTreeRowDomain',
    'sourceRebuildDescend_newTreeRowDomain', 'sourceRebuildScan_pendingTreeRowDomain',
    'sourceRebuildWhile_visitedTreeRowDomain', 'sourceWholeRebuild_visitedTreeRowDomain',
    'sourceRedSeqRegistration_wholeRebuildTreeRows']]
def products():
    name = 'REBUILD_SCAN_TREE_ROWS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildVisitedTreeRows', 'SourceWholeRebuildTreeRows', 'SourceWholeRebuildPendingStack', 'SourceWholeRebuildIntervalDomain'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Real-node row domains require label different from virtual zero. Actual native while carries BEFORE visited/pending row provenance and actual owned tuple/cursor stack. Whole rebuild derives those premises from executed empty visited initialization and the singleton virtual-root tuple, which has no real-row obligation. Fixed-vertex caller: actual state initialization root1, registration loop, chronological seed edges, source argument allocation and whole native rebuild; injective Option V labels with virtual0 and complete registered/root coverage. No desired AFTER reads, SourceOuterMemory, oracle, semantic tree certificate or assumed unchanged after-state. Sorted scan conservation exists; whole coverage here uses actual native traversal.',
        'closed_clause': 'Preparation derives visited real rows using actual membership expansion and transported pending-node domain. Actual scan preserves visited values and their row domains; descent derives new child row. Native scan carries real pending-row domains through skips, parent/child pushes and exit. Finite while induction obtains the popped node from actual tuple decomposition, transports prior pending/visited domains and composes preparation and scan. Whole rebuild initializes visited domain vacuously from actual empty set and pending domain from actual virtual-root singleton; return allocation protects derived rows. Chronological fixed-vertex caller coverage and injective labels derive child-key and typed integer-parent row domains for every real vertex, without BEFORE caller row-domain premises.',
        'residual': 'Next sourceRedSeqRegistration_wholeRebuildNativeRows: compose actual maintained storage and sourceRebuildTreeRowDomain_ownedReads with these row domains and passed completed interval payloads to derive all native caller child/parent/interval reads; then bind semantic node/address layout and review whole R01. Timestamp order/reverse exactness, Jungle/parent/clock semantic correspondence, sorted traversal, remaining12, whole D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_VISITED_TREE_ROWS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild visited tree rows binding changed')
    print('Rebuild visited tree rows source binding passed; whole scopes partial.')
if __name__=='__main__':main()
