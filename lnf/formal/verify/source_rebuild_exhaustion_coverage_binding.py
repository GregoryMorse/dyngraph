"""Versioned binding for actual native scan exhaustion and source-created whole-row coverage."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_semantic_next_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildNativeNext_rowObservation', 'LNF.Reducible.DfsD3.sourceRebuildScan_nativeExhaustionCoverage', 'LNF.Reducible.DfsD3.sourceRebuildScan_nativeZeroWholeRow', 'LNF.Reducible.DfsD3.sourceRebuildPreScan_nativeWholeRow']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_SEMANTIC_NEXT_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Fixed-vertex real-node native order-none traversal. Ordinary BEFORE GraphInputReads, native cursor/source row typing and visited-set typing; actual NextRun, ScanRun and PreRun. Whole-row constructor composition also injective layout virtual label0. Conclusion is a universal branch disjunction, not an assumed AFTER outcome or unchanged heap. No SourceOuterMemory or supplied separation/coverage premise. Coverage is for actual exhaustion of this scan; resumed cursors alone cover the remaining suffix.',
        'closed_clause': 'Actual next derives nonnegative cursor index and exact row-index yield or exhausted length bound. Actual scan induction across visited skips derives either actual descent time unchanged, or visited-set value preservation and true visited membership for every integer successor at or beyond the starting cursor index. Actual exit clock and cursor mutation preserve the visited set by object types. Index-zero specialization covers every semantic successor, and composition with actual native iterator allocation derives index-zero and AFTER coverage from ordinary BEFORE reads.',
        'residual': 'Next sourceRebuildEnterClock_visitedMembership: unfold actual rebuildVisitedInsert, derive updated visited membership and set typing; compose actual interval allocation and reverse dictionary-write set frames. Extend actual prepare/descent/while invariant with visited monotonicity, reachable Jungle parent/clock semantics and chronological caller address layout. Root source-value semantics and sorted traversal remain open. Remaining12, whole R01/domain review/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_EXHAUSTION_COVERAGE_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild exhaustion coverage binding changed')
    print('Rebuild exhaustion coverage source binding passed; whole scopes partial.')
if __name__=='__main__':main()
