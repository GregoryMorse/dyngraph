"""Versioned binding for event-indexed chronological mixed caller graph binding."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_insertion_graph_input_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceSemanticFixedVertexCallsDomain_completeCalls', 'sourceRedSeqCompleteCallsHistory_semanticGraphInputReads', 'sourceRedSeqStateRun_semanticCalls_firstFiveGraphReads']]
def products():
    predecessors = {}
    for name, checker in [('CALLER_INSERTION_GRAPH_INPUT_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerChronologicalGraphInput', 'SourceCallerInsertionGraphInput', 'SourceCallerDeletionGraphInput', 'SourceCallerMixedRowDomains', 'SourceCallerCompleteGraphHistory', 'SourceCallerConstructorAttributes', 'SourceCallerConstructorDictionaryTypes']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'BEFORE joint memory, distinct graph dictionaries, graph domain and ordinary GraphInputReads at successor dictionary. SourceSemanticFixedVertexCallsDomain stores actual sequential whole calls at explicit semantic endpoint labels and ordinary BEFORE native insertion read/absence/retention or protected deletion guards, indexed by a Type-valued event list. No intermediate AFTER memory/domain/graph-read premise. Constructor specialization derives initial memory/domain/nonalias/first-five fields from actual live root1 SourceRedSeqStateRun, retaining initial ordinary GraphInputReads/address/virtualLabel0 and the actual event-indexed native scope. Constructor scope is singleton root1; arbitrary multi-vertex seed is not proved.',
        'closed_clause': 'Induct the single event-indexed actual-call scope to derive current memory/domain internally, reconstruct every intermediate graph enumeration with whole insertion/deletion results and produce exact semantic edge trace for the same ordered source/target/outcome event list. The scope also constructs an actual complete caller history and its existing BEFORE-only native certificate. Compose graph trace/current GraphInputReads with actual constructor and complete history first-five field/row-reference result. SourceSemanticCallerEvent is Type-valued: separate certificates indexed only by proof-irrelevant Prop history were rejected as inadequate chronological binding. Error/diagnostic histories remain actual logical call sequences, not a claim that the driver continues after errors.',
        'residual': 'Next derive the event-indexed native scope from semantic BEFORE Jungle guards and chronological semantic edge relation, using internally reconstructed graph reads: sourceSemanticJungleCallsDomain_nativeScope. Actual chronological parent/Jungle correspondence, node/address/root binding and arbitrary multi-vertex seed remain necessary; only current graph reads and first-five reference fields are closed in the stated domain. Remaining12 reads, R01/domain review, whole D3/snapshot_binding, UF correction prepared/unapplied, D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open. Logical native sets only; no physical or driver continuation/existence claim.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_CHRONOLOGICAL_GRAPH_INPUT_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Chronological graph input binding changed')
    print('Chronological graph input source binding passed; whole scopes partial.')
if __name__=='__main__':main()
