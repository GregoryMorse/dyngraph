"""Versioned binding for actual literal tail, suffix loop and whole insertion dictionary preservation."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_dfs_entry_dictionary_frame_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceLiteralTail_registryDictionaryFrame', 'LNF.Reducible.DfsD3.sourceInitializedEffect_registryDictionaryFrame', 'LNF.Reducible.DfsD3.sourceSuffixRun_registryDictionaryFrame', 'LNF.Reducible.DfsD3.sourceLiteralBodyRun_registryDictionaryFrame', 'LNF.Reducible.DfsD3.sourceLiteralHybridCall_registryDictionaryFrame', 'LNF.Reducible.DfsD3.sourceInsertionLiteral_registryDictionaryFrame']
def products():
    predecessors = {}
    for name, checker in [('DFS_ENTRY_DICTIONARY_FRAME_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceDfsSuffixDictionaryFrame', 'SourceDfsLiteralBody', 'SourceDfsLiteralCall', 'SourceDfsOuterJungle']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual SourceLiteralTailRun/SourceInitializedEffectRun at a projected current prefix with a BEFORE typed owned dictionary role distinct from reverse/parent/level/private-window roles. Actual suffix Reach and literal-body Reach use initial maintained storage and loop memory, actual parent/different/ancestor guard facts. Actual literal call uses BEFORE callee metadata. Whole SourceInsertionLiteralRun uses BEFORE CallerGraphStorage, GraphInputReads, ordinary SourceOuterReads and Jungle parent/pre/post bindings; derives SourceOuterMemory internally. Fixed-vertex edge-update scope; no desired AFTER premises or inverse native-label coverage.',
        'closed_clause': 'Actual select/advance, optional exit timestamp/pop, graph reparent/window widen and fresh push preserve protected native dictionaries. Actual initialized effects and suffix/literal-body Reach induction derive entire child and interval dictionary equality using existing prefix projection and maintained histories. Fresh stack startup composes with actual literal call. Whole actual insertion early-return and active-call branches preserve the entire child/interval dictionaries, hence every native entry and absent key, with no semantic-label coverage restriction.',
        'residual': 'Concrete caller adapter and chronological native-key coverage composition remain necessary for whole R01 first-five reads; registration/accepted deletion/cleanup incidence and semantic-node address layout remain partial. All17 reads, whole D3/snapshot_binding, UF constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open or partial. Correction prepared/unapplied.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'DFS_SUFFIX_DICTIONARY_FRAME_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Suffix dictionary-frame binding changed')
    print('Actual suffix/whole insertion dictionary-frame binding passed; whole scopes partial.')
if __name__=='__main__':main()
