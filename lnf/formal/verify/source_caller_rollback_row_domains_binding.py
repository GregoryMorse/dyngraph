"""Versioned binding for actual caller constructor DFS/graph domains."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_insertion_semantic_rows_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRedSeqInsertionRollbackRun_rowDomains', 'LNF.Reducible.DfsD3.sourceRedSeqInsertionRollbackRun_rowReferences', 'LNF.Reducible.DfsD3.sourceRedSeqDeletionRun_caught_rowDomains', 'LNF.Reducible.DfsD3.sourceRedSeqDeletionRun_caught_rowReferences', 'LNF.Reducible.DfsD3.sourceRedSeqStateRun_caughtDeletionCalls_keyCoverage', 'LNF.Reducible.DfsD3.sourceRedSeqStateRun_caughtDeletionCalls_outerReads']
def products():
    predecessors = {}
    for name, checker in [('CALLER_INSERTION_SEMANTIC_ROWS_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerRollbackRowDomains']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual insertion rollback prefix through withdrawal, and complete caught deletion including reinsert/enabled crosscheck; actual BEFORE caller storage and snapshot payload reads are carried by the literal source relations. SourceCaughtDeletionCalls restricts existing complete root1 deletion calls by observable outcome != returned true. No desired AFTER read/interface or SourceOuterMemory premise. Fixed-vertex edge-update scope; existence/driver exception continuation not inferred.',
        'closed_clause': 'Actual saved-data restore preserves ALL child/interval key domains including absent keys, and derives array-backed AFTER row references with captured values, allowing changed row addresses. Caught deletion has the same domains through its complete branch. Induction on actual caught-deletion calls transports domains and graph dictionary contents; actual root1 constructor supplies initial graph-plus-virtual0 coverage. Existing complete-call default-field and parent-type proofs plus native registries derive the first-five current reads for this branch-only history.',
        'residual': 'Whole R01 still requires accepted/probe insertion and deletion key coverage, chronological native-key/semantic-node layout and reachable cleanup incidence. Actual insertion startup/body dictionary preservation is the next finite dependency; semantic reads alone do not give inverse native-key coverage. All17, whole D3/snapshot_binding, UF constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost/both-paper completion remain partial; correction prepared/unapplied.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_ROLLBACK_ROW_DOMAINS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rollback row-domain binding changed')
    print('Actual rollback domains and caught-history reads binding passed; whole scopes partial.')
if __name__=='__main__':main()
