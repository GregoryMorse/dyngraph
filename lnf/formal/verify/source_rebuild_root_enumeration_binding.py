"""Versioned binding for actual registration, source argument allocation and root enumeration."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_visited_evolution_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRedSeqRegistration_seedRealKeys', 'LNF.Reducible.DfsD3.sourceRebuildSetup_rootListContents', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_rootEnumerationLabels', 'LNF.Reducible.DfsD3.sourceRebuildNativeRootNext_realLabel']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_VISITED_EVOLUTION_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildRootEnumeration', 'SourceRebuildVisitedEvolution', 'SourceDeletionTreeSetFrames', 'SourceDfsPrivatePrimitives', 'SourceDfsRebuildPrimitives', 'SourceDfsStorageOwnership', 'SourceDfsTreeNodeRuns', 'SourceDfsTreeEdgeHistory', 'SourceRebuildExhaustionCoverage', 'SourceDeletionSetFrames', 'SourceDfsNativeGraphSets', 'SourceDfsTreeFieldHistory', 'SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual root1 initialization, semantic real-label registration list and actual seed-edge history; BEFORE storage live, injective labels with real root1 and virtual0. Actual singleton-root source-array allocation followed by actual setup, without desired AFTER contents or SourceOuterMemory. Fixed-vertex scope. This binds source argument preparation and native root iterator decoding, not whole caller continuation or sorted traversal correctness.',
        'closed_clause': 'Actual registration/seed dictionary key order is exactly registered semantic nodes or real root. Actual setup derives the complete concatenated root-list payload. Composing actual singleton-root allocation derives real semantic preimages for every allsources value, exact registration/root label coverage, and exclusion of virtual zero. Actual native root iterator yields a real semantic node label at any local index, using the audited iterator decoder.',
        'residual': 'Next sourceRebuildRootPrepare_realCursor: derive the actual virtual-root native cursor and preserve the source-created allsources contents through seed and entry operations; compose root decoding with chronological traversal invariants using existing allocation/object frames. Complete reachable Jungle parent/clock correspondence and chronological caller/semantic-node address layout. Remaining12, whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_ROOT_ENUMERATION_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild root enumeration binding changed')
    print('Rebuild root enumeration source binding passed; whole scopes partial.')
if __name__=='__main__':main()
