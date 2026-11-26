"""Versioned binding for fixed-vertex rejected insertion and semantic normal outcome coverage."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_registration_key_coverage_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceRedSeqInsertionRollbackRun_retainedIncidence', 'sourceRedSeqInsertionRun_fixedVertex_rejectedKeyCoverage', 'sourceCallerNativeParent_rootOrIncident', 'sourceRedSeqInsertionRun_fixedVertex_normalKeyCoverage', 'sourceRedSeqInsertionRun_semantic_normalKeyCoverage']]
def products():
    predecessors = {}
    for name, checker in [('CALLER_REGISTRATION_KEY_COVERAGE_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerRejectedKeyCoverage', 'SourceCallerInsertionKeyCoverage', 'SourceCallerNativeParentIncidence', 'SourceCallerRollbackRowDomains', 'SourceInsertionCallerGraphRecovery', 'SourceCallerFixedVertexEntry']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Fixed-vertex absent-edge insertion using actual SourceRedSeqInsertionRun/rollback/cleanup. Generic rejected and normal coverage assumes BEFORE joint memory, native source successor/target predecessor references, both actual absence queries, three-part native row coverage and BEFORE root/incident witnesses. Semantic normal coverage derives references, predecessor absence and incident witnesses from BEFORE reciprocal graph domain, GraphInputReads with exact successor dictionary address, semantic Jungle-parent edge encoding, unique real root and root label1, and a single native source-edge absence query. Normal outcomes include returned true/false and irreducibleError; falsePositive diagnostics excluded. No desired AFTER domain, retained AFTER incidence, SourceOuterMemory, inverse-label coverage or unchanged heap assumption.',
        'closed_clause': 'Absent-edge native add/rollback recovers every old owned graph-set membership; actual graph dictionaries frame, deriving surviving endpoint incidence. BEFORE key presence forces actual registration to skip. Actual snapshot restore recovers child/interval row domains without preserving row addresses; compose edge and rollback dictionary frames for native coverage. Derived surviving incidence refutes actual cleanup deletion. Jungle parents supply BEFORE native incoming incidence, root label protects root. Actual reciprocal rows and typed predecessor sets derive the second native absence query from the source absence query. Compose returned true/false and apply-error coverage and bind directly to actual semantic endpoint labels.',
        'residual': 'Actual falsePositive diagnostic branch coverage and all-outcome chronological native coverage remain open. BEFORE graph/semantic-parent/label/address/root binding production/preservation remains separate; semantic parent encoding and unique root are explicit BEFORE inputs. Deletion tree-edge/isolation, all17 reads and whole R01/D3/snapshot_binding, UF constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain partial. Original UF rejection is refuted; correction prepared/unapplied.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_REJECTED_KEY_COVERAGE_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rejected key coverage binding changed')
    print('Rejected key coverage source binding passed; whole scopes partial.')
if __name__=='__main__':main()
