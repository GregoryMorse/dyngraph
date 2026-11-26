"""Versioned binding for actual native rebuild next and real scan descent."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_semantic_sources_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.arrayMutation_semanticGraphReads', 'LNF.Reducible.DfsD3.sourceRebuildNativeNext_semanticGraphReads', 'LNF.Reducible.DfsD3.sourceRebuildNativeNext_semanticChild', 'LNF.Reducible.DfsD3.sourceRebuildNativeNext_cursorContents', 'LNF.Reducible.DfsD3.sourceRebuildScan_nativeSemanticChild']
def products():
    predecessors = {}
    for name, checker in [('REBUILD_SEMANTIC_SOURCES_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildSemanticNext', 'SourceDfsHeapMutation', 'SourceDfsClockTimestamps', 'SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Fixed-vertex edge-update semantic node scope; ordinary BEFORE GraphInputReads and native cursor array [reference to real node graph cell,integer index], actual order-none NextRun/ScanRun. No SourceOuterMemory, supplied address-separation or unchanged AFTER-state certificate. Cursor representation is logical, not a physical Python iterator claim. The scan theorem does not assert all successors were visited on exhaustion.',
        'closed_clause': 'Actual array mutation preserves semantic graph dictionary/reference/set reads by object types. Actual native next preserves those reads, decodes yielded integers to real semantic successors using the audited decoder and realChildren, and derives exact cursor source/index contents (index+1 on yield, unchanged on done). Induction over actual scan skips derives either exit time+1 or an actual descent into a real successor with an observed false visited guard; no desired AFTER premise.',
        'residual': 'Next sourceRebuildScan_nativeExhaustionCoverage: derive indexed consumed-prefix and exhausted-suffix coverage from actual native yields and visited guards, using exact cursor contents and graph frames; establish visited-set evolution through actual descent/clock/while before reachable Jungle correspondence. Root source-value semantic coverage and sorted traversal remain open. Bind complete chronological graph/caller/semantic address layout and review whole R01/D3/snapshot_binding; remaining12, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_SEMANTIC_NEXT_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild semantic next binding changed')
    print('Rebuild semantic next source binding passed; whole scopes partial.')
if __name__=='__main__':main()
