"""Versioned binding for actual pending key rows pop and preparation."""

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
import source_rebuild_scan_constructed_keys_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildPendingKeyRows_pop', 'LNF.Reducible.DfsD3.sourceRebuildStackPop_ownedTreeFrame', 'LNF.Reducible.DfsD3.sourceRebuildPendingStack_constructedKeys_pop']
def products():
    name = 'REBUILD_SCAN_CONSTRUCTED_KEYS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildPendingKeyRows'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Actual native-mode stack pop and SourceRebuildPrepareRun with BEFORE maintained native storage, partial child/parent/root row contents, concrete pending stack, visited ownership/set, constructed-key frontier and a sole unentered key bound to the final None tuple. Earlier rows are initialized and visited. Initial virtual-root None tuple is allowed. No SourceOuterMemory or assumed whole-run certificate.',
        'closed_clause': 'The sole unentered key is bound to the actual last None tuple; every earlier row is initialized and visited. Actual stack pop derives the pre-dependent pending key and protects all tree objects. Actual pop/prepare composes executed tuple/cursor protection, native payload frames and visited membership to derive a closed constructed-key frontier, initialized/visited remaining rows, visited active node and actual produced native cursor. Three roots; no desired AFTER row/frontier/cursor premise.',
        'residual': 'Next sourceRebuildScan_pendingConstructedKeys: jointly derive the actual pushed parent/child rows and constructed-key frontier from scan induction. Preserve earlier initialized visited rows; bind descent child to the sole final None tuple and exhaustion to no pending child. Compose with the new pop/prepare bridge and actual constructor/root seed; induct on actual while for whole construction freshness and consistency. Semantic Jungle/clock correspondence, timestamp order/reverse exactness, sorted traversal order, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_PENDING_KEY_ROWS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild pending key rows binding changed')
    print('Rebuild pending key rows source binding passed; whole scopes partial.')
if __name__=='__main__':main()
