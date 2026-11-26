"""Versioned binding for whole protected deletion and mixed actual caller first-five reads."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_deletion_graph_frame_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceRedSeqDeletionRun_protected_keyCoverageGraphFrame', 'sourceRedSeqCompleteCallsHistory_fixedVertex_keyCoverageGraphFrame', 'sourceRedSeqCompleteCallsHistory_fixedVertex_semanticRowReferences', 'sourceRedSeqCompleteCallsHistory_fixedVertex_firstFiveReads', 'sourceRedSeqStateRun_fixedVertexCompleteCalls_firstFiveReads']]
def products():
    predecessors = {}
    for name, checker in [('CALLER_DELETION_GRAPH_FRAME_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerMixedRowDomains', 'SourceCallerDeletionGraphFrame', 'SourceCallerRollbackRowDomains', 'SourceCallerCompleteGraphHistory', 'SourceCallerDefaultFieldHistory', 'SourceCallerDictionaryTypeHistory', 'SourceCallerConstructorRowDomains']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Existing actual SourceRedSeqCompleteCallsHistory, with BEFORE-only SourceFixedVertexCompleteCallsDomain. Insertions require native endpoint reads, absent-edge queries and root-or-incident witnesses. Deletions require unique rows, literal native non-tree parent guard and surviving endpoint incidence only when the actual call returns true; caught outcomes require no such guard. Induction starts from ordinary BEFORE joint memory, graph domain, nonalias and native coverage. Semantic row composition uses BEFORE GraphInputReads bound to the graph successor dictionary and virtual label0; first-five also uses literal BEFORE child/parent reads and parent dictionary type. Constructor wrapper derives memory/domain/nonalias/coverage/fields/type from actual root1 initialization and origin liveness. No AFTER certificate field, desired read/frame or SourceOuterMemory.',
        'closed_clause': 'Whole actual deletion call cases compose protected normal non-tree removal/binder/cleanup with caught restore/reinsert/crosscheck snapshot domains and exact graph dictionary frames, covering every modeled outcome. Induction over existing actual mixed calls derives current joint memory, graph domain, native three-part coverage and exact graph dictionary objects without AFTER premises. Native graph frames transport BEFORE semantic label presence; current coverage and ownership registries produce actual child/interval references and key-indexed roles for every Option-vertex. Existing complete-call attribute and dictionary-type results yield all first-five current reads. Actual constructor wrapper discharges initial memory/fields/types/coverage/domain/nonalias internally, while retaining the semantic graph binding and scope certificate explicitly.',
        'residual': 'Chronological production of BEFORE native scope certificates and semantic graph/parent/label/address/root bindings remains open, as does arbitrary multi-vertex seed initialization: actual root1 constructor creates its singleton graph only. Tree-edge/isolation and remaining12 reads, whole R01/D3/snapshot_binding, UF constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain partial. Actual diagnostic/error histories are conditional executions; driver catch/continuation/existence is not proved. Original UF rejection refuted; correction prepared/unapplied.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_MIXED_ROW_DOMAINS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Mixed row domains binding changed')
    print('Mixed row domains source binding passed; whole scopes partial.')
if __name__=='__main__':main()
