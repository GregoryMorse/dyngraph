"""Versioned binding for actual caller constructor DFS/graph domains."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_constructor_row_domains_binding as dfs
import source_insertion_caller_binding as caller
import source_deletion_caller_binding as deletion
ROOTS = ['LNF.Reducible.DfsD3.sourceInsertionLiteral_semanticRowReads', 'LNF.Reducible.DfsD3.sourceCallerInsertionDfsRun_endpointRows', 'LNF.Reducible.DfsD3.sourceInsertionLiteral_graphDomainRows']
def products():
    predecessors = {}
    for name, checker in [('CALLER_CONSTRUCTOR_ROW_DOMAINS_SOURCE_BINDING.json', dfs), ('INSERTION_CALLER_SOURCE_BINDING.json', caller), ('DELETION_CALLER_SOURCE_BINDING.json', deletion)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerInsertionSemanticRows', 'SourceDfsLiteralCall', 'SourceDfsJointOuter']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Fixed-vertex edge insertion: actual SourceInsertionLiteralRun with BEFORE CallerGraphStorage, GraphInputReads, ordinary SourceOuterReads and Jungle parent/event representation. No SourceOuterMemory or desired AFTER premise. Native graph-domain composition additionally uses explicit BEFORE key-to-semantic-label coverage; endpoint adapter uses only actual SourceCallerInsertionDfsRun.',
        'closed_clause': 'Actual insertion preserves first-five native reads at every semantic label through both literal return and active call, derived from caller storage and ordinary BEFORE reads. Exact caller source/target labels yield endpoint references. Existing actual insertion graph frame transports BEFORE native-key/semantic-label coverage into AFTER graph-plus-virtual0 row references.',
        'residual': 'Constructor/legal-history derivation and transport of inverse native-key/semantic-label coverage, complete fixed-vertex caller capture/probe/restore and reachable cleanup incidence remain open. All-key absence equality is not inferred from semantic reads. Whole R01 first-five and all17, snapshot_binding, UF constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain partial; correction prepared/unapplied.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_INSERTION_SEMANTIC_ROWS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Insertion semantic-row binding changed')
    print('Actual insertion semantic/native rows binding passed; whole scopes partial.')
if __name__=='__main__':main()
