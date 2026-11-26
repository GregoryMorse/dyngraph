"""Versioned binding for protected deletion graph dictionaries and non-tree row domains."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_graph_reference_frame_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceRedSeqDeletionRun_protectedCleanup_graphDictionaryFrame', 'sourceRedSeqDeletionRun_nonTree_protectedCleanup_rowDomainGraphFrame']]
def products():
    predecessors = {}
    for name, checker in [('CALLER_GRAPH_REFERENCE_FRAME_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerDeletionGraphFrame', 'SourceCallerGraphReferenceFrame', 'SourceCallerDeletionProtectedCoverage', 'SourceCallerDeletionKeyCoverage', 'SourceRedSeqDeletionBinder', 'SourceCallerGraphDomainEdge']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual fixed-vertex deletion component sequence: paired native edge removal, normal binder returning None, and actual endpoint cleanup. Ordinary BEFORE joint memory, unique native graph rows, literal child-field and saved snapshot reads; every non-root endpoint has a native surviving incidence excluding the removed edge. Graph-only frame requires neither parent guard nor BEFORE row coverage. Companion row-domain result additionally uses literal BEFORE parent lookup different from source and native three-part key coverage. No desired AFTER reads/frame, unchanged after-state assumption or SourceOuterMemory.',
        'closed_clause': 'Derive surviving endpoint incidence through actual paired removal, transport its dictionary and set reads through the actual binder graph frame, and force actual cleanup to skip endpoint erasure. Compose removal and binder frames to preserve entire successor and predecessor dictionary objects. Independently compose the audited non-tree key-coverage root, deriving AFTER child/interval domains equal graph domain union virtual key0, paired graph dictionary domains, and exact graph dictionary objects. Set contents may change; child/interval row addresses may change.',
        'residual': 'Whole actual call outcome wrapper and mixed insertion/deletion chronological graph/semantic-row binding are next. BEFORE scope-certificate and chronological semantic graph/parent/label/address/root encoding production remains open; arbitrary seed construction, tree-edge/isolation and remaining12 reads, whole R01/D3/snapshot_binding, UF constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain partial. Original UF rejection refuted; correction prepared/unapplied.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_DELETION_GRAPH_FRAME_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Deletion graph frame binding changed')
    print('Deletion graph frame source binding passed; whole scopes partial.')
if __name__=='__main__':main()
