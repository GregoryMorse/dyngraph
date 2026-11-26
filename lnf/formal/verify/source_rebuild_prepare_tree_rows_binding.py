"""Versioned binding for actual preparation preservation of native row domains."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
# Preload an immutable ancestor to keep Python import nesting bounded.
# All original recursive products/equality guards still execute below.
import source_caller_root1_key_binding
import source_rebuild_existing_rows_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in [
    'sourceRebuildVisitedInsert_treeRowDomain', 'sourceRebuildTreeRowDomain_treeFrame',
    'sourceRebuildEnterClock_treeRowDomain', 'sourceRebuildPrepare_treeRowDomain']]
def products():
    name = 'REBUILD_EXISTING_ROWS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildPrepareTreeRows', 'SourceNodeClockTreeFrames'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'BEFORE maintained backend storage and an existing native child-key/integer-parent row domain; actual visited insertion, clock entry and preparation including native or sorted iterator allocation and resume. The generic tree-frame transport is a helper; application frames are derived from actual operations. No desired AFTER reads, SourceOuterMemory, semantic certificate or unchanged-state premise. Fixed-vertex edge-update scope inherited; seed/visited/caller provenance remains residual.',
        'closed_clause': 'Actual visited-set insertion preserves typed dictionaries and attributes by object separation. Owned tree frame transports the child lookup, parent dictionary typing/entry and parent attribute. Actual interval store and reverse write derive tree frames from current receiver ownership. Actual preparation composes these steps with fresh iterator allocation, or the literal resume branch, preserving every existing row domain for arbitrary candidate.',
        'residual': 'Next sourceRebuildScan_treeRowDomain: derive actual native-next, exit-clock and pop row frames, compose scan skip/descend/exhausted branches; actual descent also establishes new child rows. Pending and visited induction with actual seed root must derive whole caller row domains. Timestamp order/reverse exactness, Jungle/parent/clock semantic correspondence, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_PREPARE_TREE_ROWS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild prepare tree rows binding changed')
    print('Rebuild prepare tree rows source binding passed; whole scopes partial.')
if __name__=='__main__':main()
