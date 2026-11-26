"""Versioned binding for all-outcome fixed-vertex insertion and scoped actual-call history coverage."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_rejected_key_coverage_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceRedSeqInsertionRun_fixedVertex_falsePositiveKeyCoverage', 'sourceRedSeqInsertionRun_fixedVertex_keyCoverage', 'sourceRedSeqInsertionRun_semantic_keyCoverage', 'sourceRedSeqInsertionCallsHistory_fixedVertex_keyCoverage', 'sourceRedSeqStateRun_fixedVertexInsertionCalls_keyCoverage']]
def products():
    predecessors = {}
    for name, checker in [('CALLER_REJECTED_KEY_COVERAGE_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerCompleteKeyCoverage', 'SourceCallerRejectedKeyCoverage', 'SourceRedSeqInsertionProbe', 'SourceCrosscheckInsertionControl', 'SourceCallerRoot1KeyHistory', 'SourceCallerConstructorRowDomains']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual fixed-vertex SourceRedSeqInsertionRun including falsePositive diagnostics. Diagnostic coverage uses BEFORE joint memory, endpoint native presence and three-part row coverage. Generic all-outcome coverage uses BEFORE endpoint references/absence and root-or-incident witnesses. Semantic wrapper derives those from ordinary BEFORE graph dictionary address/GraphInputReads, reciprocal native domain, Jungle edge encoding/unique real root/root label1 and a single source native absence query. Chronological theorem uses the EXISTING SourceRedSeqInsertionCallsHistory and SourceFixedVertexInsertionCallsDomain certificates over its actual steps: only each BEFORE endpoint reference, absent-edge queries and root-or-incident witnesses, never coverage or AFTER data. Initial coverage is supplied once or derived from actual singleton constructor. No SourceOuterMemory, desired AFTER reads/frame or inverse native-label coverage; no assertion that Python catches diagnostics and continues.',
        'closed_clause': 'Actual false-positive probe/restore/crosscheck supplies the same snapshot data and graph frames, deriving child/interval row domains even when copied row addresses change. Compose actual registration skip, edge entry and diagnostic frames for three-part native coverage. Together with prior normal outcomes this covers every actual insertion outcome and binds to semantic endpoint labels. Induction over the actual source-call history propagates joint memory and coverage without any per-step coverage premise; actual constructor supplies initial coverage in the constructor composition.',
        'residual': 'Chronological production of BEFORE semantic graph/parent/label/address/root encoding and scoped history certificates is open. Constructor composition starts the actual singleton graph and does not prove arbitrary multi-vertex seed construction. Need graph dictionary frame through whole fixed-vertex calls/history, then semantic label presence to native typed row reads; field/current-row composition remains partial. Deletion tree-edge/isolation, all17 reads and whole R01/D3/snapshot_binding, UF constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain partial. Original UF rejection refuted; correction prepared/unapplied.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_COMPLETE_KEY_COVERAGE_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Complete key coverage binding changed')
    print('Complete key coverage source binding passed; whole scopes partial.')
if __name__=='__main__':main()
