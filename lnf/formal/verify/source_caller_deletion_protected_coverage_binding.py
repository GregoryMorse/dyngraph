"""Versioned binding for actual protected normal non-tree deletion composition."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_deletion_key_coverage_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceCallerRemoval_survivingIncidence', 'sourceRedSeqDeletionRun_nonTree_protectedCleanup_keyCoverage']]
def products():
    predecessors = {}
    for name, checker in [('CALLER_DELETION_KEY_COVERAGE_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerDeletionProtectedCoverage', 'SourceCallerDeletionKeyCoverage', 'SourceCallerGraphDomainEdge', 'SourceCallerFixedVertexEntry', 'SourceRedSeqDeletionCaller']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual paired native edge removal followed by actual returnedNone deletion binder and actual root-protected cleanup, the concrete accepted deletion constructor body. BEFORE joint memory, unique native graph rows, ordinary child field/snapshot reads, literal target-parent lookup distinct from source and three-part key coverage. Each endpoint is the protected root or has BEFORE incident membership distinct from the removed successor/predecessor pair. Fixed-vertex EDGE scope. No AFTER retention/coverage/reads, SourceOuterMemory input or assumed unchanged after-state.',
        'closed_clause': 'Actual paired removal derives retained incident membership and dictionary references from BEFORE surviving incidence and unique graph receivers. Actual binder graph payload frame transports this evidence to cleanup; actual cleanup guards are refuted by protected root or nonempty incident row, deriving final heap equality to binder output. Literal parent guard and ordinary reads transport through actual edge-set removal. Normal non-tree binder coverage composes with removal and derived cleanup equality to preserve child/interval key domains equal to graph keys union virtual zero and paired graph dictionary keys.',
        'residual': 'BEFORE surviving endpoint incidence still needs derivation from chronological Jungle/native semantic-node/address bindings; it is an explicit ordinary input here, not a proved legal-history invariant. Tree-edge deletion, unprotected/isolation-removal cases, fresh registration and chronological graph/caller layout remain necessary for R01 first-five reads. All17 reads, whole D3/snapshot_binding, UF constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain partial. Correction prepared/unapplied.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_DELETION_PROTECTED_COVERAGE_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Protected deletion coverage binding changed')
    print('Actual protected non-tree deletion coverage binding passed; whole scopes partial.')
if __name__=='__main__':main()
