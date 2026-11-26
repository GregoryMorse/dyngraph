"""Versioned binding for actual normal non-tree deletion binder coverage."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_insertion_key_coverage_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceCallerDeletionPrepareRun_existingFrame', 'sourceRedSeqDeletionBinderRun_nonTree_keyCoverage']]
def products():
    predecessors = {}
    for name, checker in [('CALLER_INSERTION_KEY_COVERAGE_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerDeletionKeyCoverage', 'SourceRedSeqDeletionBinder', 'SourceDfsNonTreeRowReads', 'SourceDfsCallerMovedCapture', 'SourceLnfDeletionFields']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual SourceCallerDeletionPrepareRun, either prepare constructor. Actual SourceRedSeqDeletionBinderRun returnedNone branch with BEFORE joint memory, ordinary child field and DfsSnapshotReads, literal parent-field/target-parent lookup with parent distinct from source, and BEFORE three-part native-key coverage. Fixed-vertex EDGE scope. No desired AFTER coverage/reads, SourceOuterMemory input or assumed unchanged after-state.',
        'closed_clause': 'Actual skipped/captured preparation preserves every existing heap object, including actual subtree traversal and snapshot allocation. BEFORE tree and parent dictionary reads transport to actual DFS probe; actual non-tree parent guard derives all native child/interval row lookup frames. Actual LNF deletion callback frame and graph payload frames compose to preserve child/interval keys equal to graph successor keys union virtual zero, and paired native successor/predecessor key presence through the normal binder.',
        'residual': 'Whole edge-removal prefix and cleanup composition remain open; this binder result ends before cleanup and excludes tree-edge and rethrow branches. Existing caught-deletion proofs preserved. Fresh registration, cleanup incidence, chronological graph/caller/semantic-node address layout remain necessary for R01 first-five reads. All17 reads, whole D3/snapshot_binding, UF constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain partial. Correction prepared/unapplied.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_DELETION_KEY_COVERAGE_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Caller deletion key-coverage binding changed')
    print('Actual non-tree deletion binder coverage binding passed; whole scopes partial.')
if __name__=='__main__':main()
