"""Versioned binding for actual graph-input enumeration transition and protected deletion."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_semantic_deletion_scope_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceCallerEdgeRun_semanticGraphInputReads', 'sourceRedSeqDeletionBinderRun_graphInputReads', 'sourceRedSeqDeletionRun_protectedCleanup_semanticGraphInputReads']]
def products():
    predecessors = {}
    for name, checker in [('CALLER_SEMANTIC_DELETION_SCOPE_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerGraphInputTransition', 'SourceCallerSemanticDeletionScope', 'SourceCallerGraphDomainEdge', 'SourceDfsGraphInputTags', 'SourceDfsNativeGraphSets', 'SourceRedSeqDeletionBinder', 'SourceCallerDeletionProtectedCoverage']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual paired native edge edit at two real semantic vertices, with BEFORE joint memory, graph domain and ordinary GraphInputReads at the successor dictionary address. Deletion binder graph-read composition uses BEFORE literal child-field and snapshot reads and actual binder run, all binder outcomes. Protected normal deletion sequence additionally uses BEFORE surviving incidence excluding the removed edge and actual paired remove, binder returnedNone and endpoint cleanup. Native uniqueness comes from graph domain. No AFTER read/frame, inverse-label preimage, SourceOuterMemory or set-order premise. Logical native set semantics retain every permitted changed-set permutation.',
        'closed_clause': 'Derive real semantic preimages for every integer in actual AFTER typed graph sets using all-integer edit membership and BEFORE encoded successor lists. Induct the current native enumeration to construct exact successor lists and all GraphInputReads clauses, with exact add/remove/discard semantic membership for every real pair. Actual binder graph frames preserve encoded lists and graph references, with separation derived from existing ownership. Compose actual removal with normal binder and cleanup skip derived from surviving incidence, producing actual AFTER GraphInputReads and exact semantic edge removal. No insertion-order equality or full graph inverse-label assumption is used.',
        'residual': 'Next reconstruct graph reads through caught restore/reinsert/crosscheck using audited membership recovery and actual typed set enumeration, then compose whole protected deletion outcomes. Whole insertion graph transitions and chronological graph/parent/label/address/root binding/scope production remain open; arbitrary multi-vertex seed, tree-edge/isolation, remaining12 reads and whole R01/D3/snapshot_binding are partial. UF correction prepared/unapplied; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open. These roots prove logical set execution, not physical allocation/hash/ABI or driver continuation/existence.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_GRAPH_INPUT_TRANSITION_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Graph input transition binding changed')
    print('Graph input transition source binding passed; whole scopes partial.')
if __name__=='__main__':main()
