"""Versioned binding for complete literal UF registration key-domain preservations."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from source_dfs_d3_binding import FORMAL, require
import source_dfs_registration_domains_binding as dfs
import source_dfs_restore_target_binding as caller
ROOTS = ['LNF.Reducible.DfsD3.sourceDfsRestore_rowKeyDomain', 'LNF.Reducible.DfsD3.sourceDfsRestore_rowReferences', 'LNF.Reducible.DfsD3.sourceInitDfs_registrationOuterReads']
def products():
    predecessors = {}
    for name, checker in [('DFS_REGISTRATION_DOMAINS_SOURCE_BINDING.json', dfs), ('DFS_RESTORE_TARGET_SOURCE_BINDING.json', caller)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceDfsRestoreRowDomains', 'SourceDfsRegistrationOuterReads']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Restore: actual six-part SourceDfsRestoreRun with ordinary BEFORE maintained storage, saved-source memory/contents, native unique complete key orders and depth mode. Registration: NativeGraphInputReads followed by literal SourceInitDfsRun and chronological actual default add_node_dfs calls. No desired current reads, SourceOuterMemory or AFTER frame.',
        'closed_clause': 'Actual restore derives child/interval key domains exactly from captured data and present array-backed row references, allowing changed target addresses. Constructor plus actual registration history derives childField/parentField/parentTyped and child/interval row references for registered keys union virtual0; all storage and domains derive from native initialization.',
        'residual': 'R01 full scope UNMET: bind graph-synchronized actual caller domain, legal deletion/interleaved capture-probe-restore history, and evolving semantic node/address layout. Separate UF do_dfs/rebuild, all17 Jungle/clock/root/bindings and enabled callbacks remain open; snapshot_binding next, D1/D2/repair/totality/physical/cost separate. Correction prepared/unapplied. R01 3/3 turns exhausted: checkpoint then review pause, no extension.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'DFS_RESTORE_ROW_DOMAINS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'DFS restore row domain binding changed')
    print('Actual DFS restore and registration reads binding passed; whole scopes partial.')
if __name__=='__main__':main()
