"""Versioned binding for complete literal UF registration key-domain preservations."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from source_dfs_d3_binding import FORMAL, require
import source_dfs_restore_row_domains_binding as dfs
import source_uf_add_node_memory_binding as caller
ROOTS = ['LNF.Reducible.DfsD3.sourceDfsSnapshot_registrationRestore_rowDomain']
def products():
    predecessors = {}
    for name, checker in [('DFS_RESTORE_ROW_DOMAINS_SOURCE_BINDING.json', dfs), ('UF_ADD_NODE_MEMORY_SOURCE_BINDING.json', caller)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceDfsSnapshotRegistrationRestore']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Ordinary BEFORE maintained backend storage and native DfsSnapshotReads, actual six-field capture, finite chronological default SourceAddNodeDfsRun registrations, then actual six-part restore. No supplied probed saved-memory/contents/depth or desired AFTER domain/read/frame. Graph/caller scope is not inferred from the registration list.',
        'closed_clause': 'Native capture derives saved-source memory and contents. Induction over actual registrations derives private saved-payload/owner protection, maintained storage and tree-attribute frame; depth mode and restore inputs follow through these exact heaps. Restore derives original native six-field reads plus exact key-presence domains and array-backed row references, permitting changed row addresses.',
        'residual': 'R01 exact graph-synchronized fixed-vertex edge-update caller/domain and semantic-node/address binding remains open. Reuse full edge-deletion capture/restore proof; do not require unrelated node removal API. All17 Jungle/clock/root/bindings/callbacks, UF do_dfs/rebuild/shared rejection/cleanup and snapshot caller remain partial; D1/D2/repair/totality/physical/cost separate. Correction prepared/unapplied. User revoked turn limits/review pauses; preserve passive counts.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'DFS_SNAPSHOT_REGISTRATION_RESTORE_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'DFS capture-registration-restore binding changed')
    print('Actual DFS capture-registration-restore binding passed; whole scopes partial.')
if __name__=='__main__':main()
