"""Versioned binding for actual scan constructed key frontier."""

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
import source_rebuild_constructed_keys_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildRowContents_ownedTreeFrame', 'LNF.Reducible.DfsD3.sourceRebuildNext_treeSetFrames', 'LNF.Reducible.DfsD3.sourceRebuildExitClock_treeSetFrames', 'LNF.Reducible.DfsD3.sourceRebuildScan_constructedKeys']
def products():
    name = 'REBUILD_CONSTRUCTED_KEYS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildScanConstructedKeys'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Actual finite SourceRebuildScanRun in native or sorted mode; BEFORE maintained native storage, partial child-list/parent/root row contents, closed constructed-key frontier, equal missing-key domains, visited native set containing the virtual root and private stack ownership. Cursor ownership is conditional on native mode; sorted steps are read-only. No SourceOuterMemory, desired AFTER frame/domain, semantic child oracle or termination assumption.',
        'closed_clause': 'Actual next/cursor and exit-clock steps frame every old tree object and visited set. Native row contents transport through those derived frames. Induction on actual scan proves either unchanged child/parent rows and visited contents on exhaustion, or one unvisited pending child with executed extended row domains and equal child/parent keys on descent. Virtual root visited membership plus the actual false guard derives nonvirtuality and freshness; no separate child absence or nonvirtual child premise. Four roots.',
        'residual': 'Next sourceRebuildPendingStack_constructedKeys_pop: bind the sole fresh None pending child to the actual last stack row and earlier initialized rows to visited membership. Compose actual stack pop and preparation with scan branch results; induct on actual while to derive whole construction freshness and consistency. Semantic Jungle/clock correspondence, timestamp order/reverse exactness, sorted traversal order, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_SCAN_CONSTRUCTED_KEYS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild scan constructed keys binding changed')
    print('Rebuild scan constructed keys source binding passed; whole scopes partial.')
if __name__=='__main__':main()
