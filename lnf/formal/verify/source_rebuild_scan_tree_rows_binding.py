"""Versioned binding for actual scan/while preservation of native row domains."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
# Preload an immutable ancestor to keep Python import nesting bounded.
# All original recursive products/equality guards still execute below.
import source_caller_root1_key_binding
import source_rebuild_prepare_tree_rows_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in [
    'sourceRebuildArrayMutation_treeRowDomain', 'sourceRebuildNext_treeRowDomain',
    'sourceRebuildExitClock_treeRowDomain', 'sourceRebuildScan_treeRowDomain',
    'sourceRebuildPop_treeRowDomain', 'sourceRebuildWhile_treeRowDomain']]
def products():
    name = 'REBUILD_PREPARE_TREE_ROWS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildScanTreeRows'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'BEFORE maintained backend storage and existing child-key/integer-parent row domain; actual source next, clock exit, scan, pop or finite while execution. Array mutation protects dictionary and attribute objects by their types; no cursor-owner/stack-owner premise is required for these row-domain results. Applies to native and sorted logical traversal modes, without stable sorting or physical iterator claims. No desired AFTER reads, SourceOuterMemory, oracle, semantic tree certificate or assumed unchanged after-state. Fixed-vertex edge-update scope inherited; whole seed/visited/caller provenance remains residual.',
        'closed_clause': 'Actual array mutation preserves child dictionary lookup and typed parent dictionary entries/attribute. Actual next uses native cursor array advancement or literal no-write branches. Actual clock exit composes slot mutation with the ownership-derived reverse-write tree frame. Actual scan induction composes next frames, recursive skips, existing-row descent preservation (including equal child) and exhausted clock exit. Actual pop and prepare/scan compose by induction over the finite executed while to preserve every existing row domain.',
        'residual': 'Next sourceRebuildPrepare_visitedTreeRowDomain: BEFORE all visited rows plus current pending node row, actual preparation -> AFTER visited row domain, using exact visited membership expansion. Actual scan preserves visited membership while descent derives new child rows; pending-row domain plus actual seed/root must compose through actual while to derive whole caller row domains. Timestamp order/reverse exactness, Jungle/parent/clock semantic correspondence, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_SCAN_TREE_ROWS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild scan tree rows binding changed')
    print('Rebuild scan tree rows source binding passed; whole scopes partial.')
if __name__=='__main__':main()
