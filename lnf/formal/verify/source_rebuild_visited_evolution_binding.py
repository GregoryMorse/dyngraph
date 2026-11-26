"""Versioned binding for actual rebuild visited membership and loop monotonicity."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_exhaustion_coverage_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.rebuildVisitedInsert_membership', 'LNF.Reducible.DfsD3.sourceRebuildEnterClock_visitedMembership', 'LNF.Reducible.DfsD3.sourceRebuildPrepare_visitedMembership', 'LNF.Reducible.DfsD3.sourceRebuildDescend_visitedFrame', 'LNF.Reducible.DfsD3.sourceRebuildScan_visitedFrame', 'LNF.Reducible.DfsD3.sourceRebuildWhile_visitedMonotone']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_EXHAUSTION_COVERAGE_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual SourceRebuildEnterClockRun requires no desired BEFORE/AFTER memory certificate: set typing is derived from successful visit. Prepare/while use ordinary BEFORE visited-set typing only. Actual source operations with arbitrary graph/order/node addresses; allocation and primitive object types derive separation. Native and sorted preparation/scan branches are included for visited evolution only; sorted traversal correctness is not asserted. Fixed-vertex paper scope unchanged; no SourceOuterMemory, desired AFTER premise or physical allocator layer.',
        'closed_clause': 'Successful actual visitedInsert derives BEFORE/AFTER set payloads and membership exactly inserted value or old membership. Actual entry-clock composes interval allocation/dictionary assignment/reverse write object frames and retains that exact rule. Actual prepare derives visited membership exactly old membership or the current node on literal pre=None, plus its exact time increment. Actual tree-node/edge descent and tuple pushes preserve sets; actual scan preserves every existing set. Induction over actual while pop/prepare/scan/tail derives AFTER visited-set typing and monotonicity for all old values.',
        'residual': 'Next sourceRedSeqRegistration_rootEnumerationLabels: compose audited actual registration/seed key coverage and source setup coverage; use semantic real-node registration labels and root1/virtual0 binding to derive semantic real preimages for actual virtual-root allsources integers, then decode root iteration. Bind the source-list argument from actual caller allocation rather than a desired AFTER semantic row. Complete reachable Jungle parent/clock traversal and chronological caller/address layout. Remaining12, whole R01/domain review/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_VISITED_EVOLUTION_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild visited evolution binding changed')
    print('Rebuild visited evolution source binding passed; whole scopes partial.')
if __name__=='__main__':main()
