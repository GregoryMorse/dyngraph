"""Versioned binding for actual scan pending rows and constructed key frontier."""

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
import source_rebuild_pending_key_rows_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildScan_pendingConstructedKeys']
def products():
    name = 'REBUILD_PENDING_KEY_ROWS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildScanPendingKeys'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Actual finite native-mode SourceRebuildScanRun with BEFORE maintained storage, partial row views/types, closed constructed-key frontier, equal child/parent keys, concrete pending stack whose earlier rows are initialized/visited, actual owned typed cursor and native visited contents including root and active node. No SourceOuterMemory, child absence premise or assumed whole-run certificate. Sorted scan frontier proof remains preserved separately.',
        'closed_clause': 'One induction on actual native scan jointly derives the concrete resulting pending stack and exact child/parent native row frontier. Exhaustion leaves earlier initialized visited rows with no pending child. Descent uses its false visited guard to derive freshness and appends a visited initialized parent followed by the sole unvisited None child. Final child/parent views, native visited contents, equal row key domains and pending key agree with those actual rows. One root; no desired AFTER frontier/stack premise.',
        'residual': 'Next sourceRebuildWhile_constructedKeys: compose the joint scan/stack result with actual pop/preparation by induction on actual while, seeded by constructor/root tuple. Derive root/source row existence from frontier and popped-row provenance; preserve native root_succ array type through actual operations as the finite necessary dependency of next-iteration reads. Then derive whole construction freshness and child/parent consistency. Semantic Jungle/clock correspondence, timestamp order/reverse exactness, sorted traversal order, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_SCAN_PENDING_KEYS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild scan pending keys binding changed')
    print('Rebuild scan pending keys source binding passed; whole scopes partial.')
if __name__=='__main__':main()
