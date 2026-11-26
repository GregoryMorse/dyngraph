"""Versioned binding for complete literal UF registration key-domain preservations."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_dfs_snapshot_registration_restore_binding as dfs
import source_dfs_d3_binding as caller
ROOTS = ['LNF.Reducible.DfsD3.sourceDeletionWhole_nonTree_rowReads', 'LNF.Reducible.DfsD3.sourceInitDfs_registrationNonTree_outerReads']
def products():
    predecessors = {}
    for name, checker in [('DFS_SNAPSHOT_REGISTRATION_RESTORE_SOURCE_BINDING.json', dfs), ('DFS_D3_SOURCE_BINDING.json', caller)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceDfsNonTreeRowReads']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual SourceDeletionWholeRun with native BEFORE parent-field/target-parent reads and parent != source guard, under maintained storage. Constructor composition derives storage and five reads from native graph input, literal init_dfs and actual default registrations; guard parent read is ordinary source input. Fixed-vertex EDGE deletion, no vertex-removal API or unchanged AFTER premise.',
        'closed_clause': 'Literal non-tree guard refutes the active deletion constructor and derives existing-object frame from fresh visited-set allocation. Maintained native ownership/liveness derives child/interval typing, so every lookup including absent keys is unchanged. Composing actual initializer/registration history derives childField/parentField/parentTyped and registered-plus-virtual0 child/interval references after deletion.',
        'residual': 'Full R01 actual caller semantic-node/address-domain join: reuse complete-call graph-domain/default-field proofs and bind DFS row key coverage to graph vertices through fixed-vertex edge updates. Full deletion capture/restore data proof already exists. All17 Jungle/clock/root/bindings, callbacks, UF rebuild/rejection/snapshot caller remain partial; D1/D2/repair/totality/physical/cost separate. Correction prepared/unapplied; no whole promotion.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'DFS_NON_TREE_ROW_READS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'DFS non-tree row binding changed')
    print('Actual DFS non-tree deletion row reads binding passed; whole scopes partial.')
if __name__=='__main__':main()
