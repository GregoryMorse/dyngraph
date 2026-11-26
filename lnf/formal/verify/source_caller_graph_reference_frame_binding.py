"""Versioned binding for actual graph dictionary frames and chronological semantic first-five reads."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_complete_key_coverage_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceRedSeqInsertionRun_fixedVertex_graphDictionaryFrame', 'sourceRedSeqInsertionCallsHistory_fixedVertex_graphDictionaryFrame', 'sourceRedSeqInsertionCallsHistory_fixedVertex_semanticRowReferences', 'sourceRedSeqInsertionCallsHistory_fixedVertex_firstFiveReads']]
def products():
    predecessors = {}
    for name, checker in [('CALLER_COMPLETE_KEY_COVERAGE_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerGraphReferenceFrame', 'SourceCallerCompleteKeyCoverage', 'SourceCallerRejectedKeyCoverage', 'SourceCallerWholeDictionaryTypes', 'SourceCallerCompleteAttributeFrames', 'SourceDfsGraphInputTags']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual fixed-vertex absent-edge insertion runs in every outcome, with ordinary BEFORE joint memory, source/target native references and absence queries, native key coverage and root/incident witnesses. Chronological results use the existing actual SourceRedSeqInsertionCallsHistory and its BEFORE-only SourceFixedVertexInsertionCallsDomain scope certificate. Semantic rows additionally bind BEFORE GraphInputReads successor dictionary address and virtual label0. First-five result uses ordinary BEFORE literal child/parent field reads and parent dictionary type. No AFTER frame/reads or SourceOuterMemory premise, inverse native-label assumption, preserved row-cell address assumption, semantic payload equality or diagnostic catch/continue claim.',
        'closed_clause': 'Whole actual insertion calls preserve native successor/predecessor dictionary objects: derive registration skip from current keys, compose entry/probe/apply or restore/crosscheck or rollback/withdraw frames, and derive rejected cleanup skip from restored incident membership. Induction transports frames across scoped actual histories. Ordinary BEFORE semantic label presence, including virtual label0, thereby yields AFTER native graph presence; audited key coverage plus current child/interval registries derive actual AFTER row references and exact key-indexed owner roles. Actual attribute frames and dictionary-type preservation compose with chosen current row-cell functions, deriving all first-five current reads for every semantic Option-vertex. Restored row addresses may change.',
        'residual': 'BEFORE scope-certificate and chronological semantic graph/parent/label/address/root encoding production remains open. First-five composition still has ordinary BEFORE literal field/type/coverage/graph bindings; existing constructor proofs provide fields/types/initial coverage but arbitrary multi-vertex seed construction is not closed. Mixed deletion history, tree-edge/isolation and the remaining12 reads, whole R01/D3/snapshot_binding, UF constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain partial. Original UF rejection refuted; correction prepared/unapplied.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_GRAPH_REFERENCE_FRAME_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Graph reference frame binding changed')
    print('Graph reference frame source binding passed; whole scopes partial.')
if __name__=='__main__':main()
