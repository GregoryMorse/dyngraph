"""Versioned binding for complete literal UF registration key-domain preservations."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from source_dfs_d3_binding import FORMAL, require
import source_dfs_init_binding as dfs
import source_uf_registration_key_coverage_binding as caller
ROOTS = ['LNF.Reducible.DfsD3.sourceInitDfs_rowKeyDomain', 'LNF.Reducible.DfsD3.sourceInitDfs_emptyGraphs_keyCoverage']
def products():
    predecessors = {}
    for name, checker in [('DFS_INIT_SOURCE_BINDING.json', dfs), ('UF_REGISTRATION_KEY_COVERAGE_SOURCE_BINDING.json', caller)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceDfsInitRowKeyDomain', 'SourceDfsEmptyGraphKeyCoverage']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual SourceInitDfsRun in default literal Tree(0) domain; second theorem then allocates two fresh empty graph dictionaries in explicit successor/predecessor order. No BEFORE coverage/live/current row certificate.',
        'closed_clause': 'Initializer child/interval key presence iff key=0; following native empty graph allocations establishes graph successor/predecessor domain equality and DFS domains equal graph domain union virtual0. Constructor and clock payloads plus existing-object allocation frames derive all reads.',
        'residual': 'Exact caller initialization ordering (some callers allocate graph dictionaries before init_dfs), subsequent actual legal-history registration/deletion/restore domains and distinct UF do_dfs constructor/rebuild path; all17 Jungle/clock/root/bindings, enabled APIs and snapshot/D1/D2/repair/totality/physical/cost scopes remain partial. Correction prepared/unapplied.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'DFS_INIT_KEY_DOMAIN_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'DFS seed domain binding changed')
    print('Literal DFS seed key-domain binding passed; whole scopes partial.')
if __name__=='__main__':main()
