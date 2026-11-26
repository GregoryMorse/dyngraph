"""Versioned binding for actual native scan unfinished-post conservation."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_interval_payload_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in [
    'sourceRebuildNativeNext_unfinishedPost', 'sourceRebuildDescend_unfinishedPost',
    'sourceRebuildExitClock_unfinishedPost', 'sourceRebuildExitClock_postClosed',
    'sourceRebuildScan_pendingPostConservation']]
def products():
    name = 'REBUILD_INTERVAL_PAYLOAD_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildPendingPosts', 'SourceRebuildPendingLoop', 'SourceRebuildPendingPreparation'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Actual finite native/default scan. BEFORE maintained storage, actual pending-stack representation, owned and typed native cursor, actual successor-field binding, interval payload shape and unfinished-post coverage by the active node or actual pending rows. No desired AFTER state, completed-post premise, SourceOuterMemory, semantic tree certificate or unchanged-state premise. Fixed-vertex caller edge-update scope remains inherited and whole caller/while composition is still residual.',
        'closed_clause': 'Owned native cursor advance preserves unfinished interval rows backwards. Actual descent protects existing interval dictionary and payloads through executed tree methods and tuple pushes. Actual exit preserves unfinished rows for other labels by ownership separation and removes its own unfinished post by the executed integer slot write and reverse write. Induction over actual scan skip/child/exhausted branches derives an actual final pending-stack representation and coverage of every unfinished interval row by those final rows. The child branch binds the active node to its executed parent tuple push; exhausted excludes the exited node rather than assuming an unchanged AFTER heap.',
        'residual': 'Next sourceRebuildPrepare_pendingPostConservation: fresh entry derives active-node-or-old-pending coverage from actual visited insertion, interval store and reverse write; resume frames identity. Then private-stack pop partitions actual rows and preserves interval dictionary/payloads; sourceRebuildWhile_pendingPostConservation inducts pop/prepare/scan/tail, with executed empty-stack done guard eliminating None. Whole setup/seed and return/caller composition must derive initial coverage. Native child/parent domains, Jungle/parent/clock semantic correspondence, sorted traversal, remaining12, whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_PENDING_POSTS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild pending posts binding changed')
    print('Rebuild pending posts source binding passed; whole scopes partial.')
if __name__=='__main__':main()
