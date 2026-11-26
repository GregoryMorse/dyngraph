"""Versioned binding for complete literal UF registration key-domain preservations."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from source_dfs_d3_binding import FORMAL, require
import source_dfs_init_key_domain_binding as dfs
import source_dfs_old_row_keys_binding as caller
ROOTS = ['LNF.Reducible.DfsD3.sourceAddNodeDfs_rowKeyDomain', 'LNF.Reducible.DfsD3.SourceDfsRegistrationHistory', 'LNF.Reducible.DfsD3.sourceDfsRegistrationHistory_rowKeyDomain', 'LNF.Reducible.DfsD3.sourceInitDfs_registrationRowKeyDomain']
def products():
    predecessors = {}
    for name, checker in [('DFS_INIT_KEY_DOMAIN_SOURCE_BINDING.json', dfs), ('DFS_OLD_ROW_KEYS_SOURCE_BINDING.json', caller)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceDfsRegistrationDomains', 'SourceDfsInitRegistrationDomains']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Complete default SourceAddNodeDfsRun transports explicit BEFORE registered-vertex domains; SourceDfsRegistrationHistory consists solely of actual default calls. Final constructor composition starts from NativeGraphInputReads and actual SourceInitDfsRun, with graph input preceding initialization; no supplied live/storage/row-domain certificate.',
        'closed_clause': 'Fresh and other-key source lookups give exact child/interval domains {0} union node::vertices; induction derives those domains through chronological registration calls and maintained storage projections. Literal constructor composition derives singleton initial domains and storage from native reads.',
        'residual': 'Graph synchronization and exact caller embedding, deletion/interleaved snapshot restore, UF do_dfs/rebuild, reference/row reads and all17 Jungle/clock/root/bindings; snapshot_binding next, D1/D2/repair/totality/physical/cost separate. No whole closure; correction prepared/unapplied.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'DFS_REGISTRATION_DOMAINS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'DFS registration domain binding changed')
    print('Actual DFS registration-history domain binding passed; whole scopes partial.')
if __name__=='__main__':main()
