"""Versioned binding for actual insertion startup dictionary preservation."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_rollback_row_domains_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.treeRemoveWrite_registryDictionaryFrame', 'LNF.Reducible.DfsD3.treeAddWrite_registryDictionaryFrame', 'LNF.Reducible.DfsD3.sourceOuterStart_registryDictionaryFrame']
def products():
    predecessors = {}
    for name, checker in [('CALLER_ROLLBACK_ROW_DOMAINS_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceDfsRegistryDictionaryFrame', 'SourceDfsOuterStart', 'SourceDfsReparentChildren']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual TreeRemoveWriteRun and TreeAddWriteRun with a BEFORE typed owned dictionary whose role differs from parent and level dictionaries; actual SourceOuterStartRun with BEFORE CallerGraphStorage, GraphInputReads and ordinary SourceOuterReads. SourceOuterMemory is derived internally. Fixed-vertex edge-update scope; no desired AFTER premises or inverse native-key-to-semantic-label assumption.',
        'closed_clause': 'Actual tree removal/addition preserves every protected dictionary object through child-array mutation and role-separated parent/level writes. Actual insertion startup preserves entire child and interval dictionary objects through fresh visited allocation, window allocation and reparenting, hence every native entry and absent key.',
        'residual': 'Pending entry and literal body dictionary preservation, accepted/probe chronological caller key coverage and semantic-node address layout, reachable cleanup incidence, all17 reads, whole R01/D3/snapshot_binding, UF constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open or partial. Correction prepared/unapplied.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'DFS_REGISTRY_DICTIONARY_FRAME_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Registry dictionary-frame binding changed')
    print('Actual startup dictionary-frame binding passed; whole scopes partial.')
if __name__=='__main__':main()
