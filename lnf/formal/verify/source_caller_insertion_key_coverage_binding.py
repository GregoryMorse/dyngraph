"""Versioned binding for actual insertion native-key coverage composition."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_insertion_registry_frame_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceRedSeqInsertionProbeRun_keyCoverage', 'sourceRedSeqInsertionRun_fixedVertex_acceptedKeyCoverage']]
def products():
    predecessors = {}
    for name, checker in [('CALLER_INSERTION_REGISTRY_FRAME_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerInsertionKeyCoverage', 'SourceCallerInsertionRegistryFrame', 'SourceCallerFixedVertexEntry', 'SourceRedSeqInsertionProbe', 'SourceRedSeqInsertionCaller']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual SourceRedSeqInsertionProbeRun with BEFORE SourceJointCallerMemory, ordinary DfsSnapshotReads and native-key coverage invariant; either verdict. Actual whole SourceRedSeqInsertionRun with BEFORE joint memory, native-key coverage, both endpoints already present in graph successors and outcome returned true or irreducibleError. Fixed-vertex edge-update scope. No desired AFTER coverage, SourceOuterMemory input, inverse native-label coverage or equality between independent probe and apply executions.',
        'closed_clause': 'Actual insertion probe preserves child and interval row key domains equal to native graph keys union virtual zero, and paired native successor/predecessor key presence. Whole fixed-vertex accepted/apply-error insertion preserves the same three-part coverage by actual registration skip, edge-set dictionary frames, probe graph payload frames and independent apply outside-region frames. Exact dictionary equality is composed against BEFORE coverage, with no inferred callback idempotence.',
        'residual': 'Rejected cleanup and false-positive restore branches excluded from this new whole-call lemma. Fresh registration, in-scope accepted deletion and cleanup incidence, chronological graph/caller/semantic-node address layout remain necessary for R01 first-five reads. All17 reads, whole D3/snapshot_binding, UF constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open or partial. Correction prepared/unapplied.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_INSERTION_KEY_COVERAGE_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Caller insertion key-coverage binding changed')
    print('Actual caller insertion key-coverage binding passed; whole scopes partial.')
if __name__=='__main__':main()
