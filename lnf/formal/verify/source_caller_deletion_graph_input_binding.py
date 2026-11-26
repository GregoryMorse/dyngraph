"""Versioned binding for whole protected deletion graph-input reconstruction."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_graph_input_transition_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceRedSeqDeletionRun_caught_semanticGraphInputReads', 'sourceRedSeqDeletionRun_protected_semanticGraphInputReads']]
def products():
    predecessors = {}
    for name, checker in [('CALLER_GRAPH_INPUT_TRANSITION_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerDeletionGraphInput', 'SourceCallerGraphInputTransition', 'SourceRedSeqDeletionCaller', 'SourceCallerMixedRowDomains', 'SourceCallerGraphDomainEdge', 'SourceDfsGraphInputTags']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'BEFORE joint memory, distinct successor/predecessor dictionaries, graph domain and GraphInputReads at the actual successor dictionary; actual whole deletion at real semantic source/target labels. Caught root additionally excludes returned true. Whole protected root additionally uses SourceProtectedDeletionDomain: accepted-only BEFORE native uniqueness, literal parent field/read and non-tree guard, and surviving incidence excluding the removed edge. No desired AFTER memory/domain/reads/frame, SourceOuterMemory, inverse-label preimage or restored set-order premise.',
        'closed_clause': 'For every caught whole deletion, actual restore/reinsert/crosscheck recovers graph dictionary references and all owned set membership; whole-call results derive AFTER memory/domain. Reconstruct actual current successor enumeration through BEFORE real semantic preimages and prove every GraphInputReads clause with unchanged semantic edge membership. Compose accepted protected removal/binder/cleanup and all caught outcomes into whole protected deletion graph reads: returned true removes exactly the requested semantic edge; every caught outcome preserves semantic edge membership. Native enumeration order is reconstructed, never assumed unchanged.',
        'residual': 'Next whole fixed-vertex insertion semantic graph-input transition, including rejection, accepted, callback-error and false-positive diagnostic outcomes. Chronological graph/parent/label/address/root binding and BEFORE scope production remain open; arbitrary multi-vertex seed, tree-edge/isolation, remaining12 reads and whole R01/D3/snapshot_binding remain partial. UF correction prepared/unapplied; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open. Logical native set semantics only; no physical allocation/hash/ABI or driver continuation/existence claim.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_DELETION_GRAPH_INPUT_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Deletion graph input binding changed')
    print('Deletion graph input source binding passed; whole scopes partial.')
if __name__=='__main__':main()
