"""Versioned binding for whole actual native while constructed key frontier."""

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
import source_rebuild_scan_pending_keys_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.maintainedHistory_nativeArrayShape', 'LNF.Reducible.DfsD3.sourceRebuildNativeHeader_history', 'LNF.Reducible.DfsD3.sourceRebuildWhile_constructedKeys']
def products():
    name = 'REBUILD_SCAN_PENDING_KEYS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildNativeArrayShape', 'SourceRebuildWhileConstructedKeys'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Actual finite native SourceRebuildWhileRun, BEFORE maintained storage and header reads/types, partial child/parent views with equal keys, actual pending stack and initialized/sole-pending key rows, visited owner/type, constructed-key frontier, and root visited or pending. Fixed-vertex edge-update scope; no SourceOuterMemory or assumed coverage, termination, semantic Jungle or unchanged AFTER state.',
        'closed_clause': 'Whole finite actual native while derives child/parent native views, equal key domains and a closed constructed-key frontier at its executed empty-stack guard. Each popped node and root row exists by the current frontier and concrete row provenance; actual pop/preparation/scan jointly transport pending rows and visited membership. Native root_succ array type is derived through actual maintained operations. Three roots; no desired AFTER premises.',
        'residual': 'Next sourceRebuildSeed_constructedKeys: reuse actual constructor key-domain result and concrete initial root/None tuple with empty visited set to discharge the while BEFORE frontier, pending rows and root debt; compose actual whole rebuild. Then induct actual loop for child/parent consistency using guard-derived freshness. Semantic Jungle/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_WHILE_CONSTRUCTED_KEYS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild while constructed keys binding changed')
    print('Rebuild while constructed keys source binding passed; whole scopes partial.')
if __name__=='__main__':main()
