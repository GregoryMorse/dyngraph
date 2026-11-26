"""Versioned binding for actual preparation and descent constructed key frontier."""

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
import source_rebuild_prepare_tree_data_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildPrepare_constructedKeys', 'LNF.Reducible.DfsD3.sourceRebuildConstructedKeys_unvisitedAbsent', 'LNF.Reducible.DfsD3.sourceRebuildDescend_constructedKeys']
def products():
    name = 'REBUILD_PREPARE_TREE_DATA_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildConstructedKeys'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Actual preparation/descent runs with BEFORE maintained native storage and partial row views/types. Preparation uses the BEFORE constructed-key frontier whose pending node is conditional on the actual pre value, visited ownership and pred read. Descent uses a closed BEFORE frontier, equal child/parent missing-key domains, actual false visited guard and semantic nonvirtual-child fact; actual root/source rows and stack ownership remain explicit. Whole pending-stack reachability is not assumed proved.',
        'closed_clause': 'Actual preparation consumes the sole pending unentered key through its exact visited-membership change while preserving native child/parent payloads. The actual false visited guard plus nonvirtual child derives both child/parent row absence. Actual descent uses those derived absences, extends both native row domains, preserves visited contents and produces precisely one pending child key. Three roots; no explicit child/parent absence or desired AFTER frontier in the descent theorem.',
        'residual': 'Next sourceRebuildScan_constructedKeys: preserve the closed frontier through actual next/cursor and exit-clock frames, then compose derived guard freshness and actual descent. Bind the sole fresh None pending child to the actual last stack row, preserve earlier initialized visited rows and pop/prepare the frontier; induct on actual while for whole construction consistency. Semantic Jungle/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_CONSTRUCTED_KEYS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild constructed keys binding changed')
    print('Rebuild constructed keys source binding passed; whole scopes partial.')
if __name__=='__main__':main()
