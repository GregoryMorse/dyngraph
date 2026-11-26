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
ROOTS = ['LNF.Reducible.DfsD3.sourceCallerInsertionRegisterLoop_existingKeys', 'LNF.Reducible.DfsD3.sourceCallerEdgeRun_keyCoverage', 'LNF.Reducible.DfsD3.sourceCaller_fixedVertex_insertionEntry_keyCoverage', 'LNF.Reducible.DfsD3.sourceCallerInsertionCleanupLoop_nonisolated', 'LNF.Reducible.DfsD3.sourceCallerDeletionCleanupLoop_nonisolated']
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
    modules = ['SourceCallerFixedVertexEntry']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual registration loop with native BEFORE endpoint key presence; actual graph-set edge add/remove; actual insertion/deletion cleanup with BEFORE native incident-edge witnesses or protected root. SourceJointCallerMemory and inductive BEFORE coverage are explicit. Constructor coverage is already proved. No desired AFTER domain, SourceOuterMemory or blanket existing-key-to-nonisolation inference.',
        'closed_clause': 'Actual registration fresh branch is refuted by dictionary typing and native key presence, so already registered endpoints skip. Actual graph-set edge edits preserve every child/interval/graph dictionary object and transport virtual0-aware coverage. Native incident edge contradicts empty successor/predecessor rows required by cleanup, while protected root refutes guard directly; induction on actual loops derives identity. Composed actual register/add entry retains coverage.',
        'residual': 'Whole caller probe/adoption/deletion/restore key-domain preservation and reachable-history derivation of native cleanup incidence remain open. Existing registration alone cannot rule out isolated-vertex cleanup. Semantic-node/address join and whole R01 first-five remain partial. All17, snapshot_binding, UF constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/physical/cost/both-paper final gates separate; correction prepared/unapplied.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_FIXED_VERTEX_ENTRY_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Fixed-vertex entry binding changed')
    print('Actual fixed-vertex entry/cleanup binding passed; whole scopes partial.')
if __name__=='__main__':main()
