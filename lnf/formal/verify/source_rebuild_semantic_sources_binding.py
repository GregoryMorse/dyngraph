"""Versioned binding for actual rebuild setup graph reads and successor branches."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_seed_key_order_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceRebuildSetup_semanticGraphReads', 'sourceRebuildSuccessorsRun_semanticRows', 'sourceRebuildSetup_rootSuccessorsCoverage', 'sourceRebuildPreRun_nativeSemanticCursor']]
def products():
    predecessors = {}
    for name, checker in [('CALLER_SEED_KEY_ORDER_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceRebuildSemanticSources', 'SourceCallerSeedKeyOrder', 'SourceSelectorLabelPrimitives', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl', 'SourceDeletionIteratorDecoding']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Ordinary BEFORE GraphInputReads over Option V and actual SourceRebuildSetupRun, with no graph/setup address separation premise; actual allocation frames derive it. Actual real-node SourceRebuildSuccessorsRun at injective semantic labels with virtual label0 derives row and receiver. Actual root-node branch after setup uses StorageLive/key enumeration ordinary BEFORE property and derives source/key coverage. Actual native SourceRebuildPreRun at order none derives fresh iterator cursor and preserves graph reads. Sorted mode, full scan invariants and semantic-only allsources values remain separate.',
        'closed_clause': 'Actual five setup allocations preserve all original semantic graph dictionary/reference/set reads. Injectivity and virtual0 force real successor branch, whose actual receiver/value list equals semantic graph cell and encoded successor list. Actual virtual-root branch after setup yields allsources with integer membership exactly original sources or native graph keys, reusing audited setup content theorem. Actual native iterator creation derives cursor payload [graph-cell reference,0] and unchanged semantic graph reads from fresh allocation; sorted branch cannot occur in order-none scope.',
        'residual': 'Next sourceRebuildNativeNext_semanticChild: reuse sourceRebuildNativeNext_decoded, real row read and GraphInputReads.realChildren to decode each actual yielded child; derive cursor index/source-field preservation from arraySet and compose SourceRebuildScanRun skip/child visited branches. Bind root source-value semantic coverage, actual visited/parent/clock traversal invariant and reachable Jungle correspondence; then complete caller/domain review. Remaining12, whole R01/D3/snapshot_binding open. UF correction prepared/unapplied; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_SEMANTIC_SOURCES_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild semantic sources binding changed')
    print('Rebuild semantic sources source binding passed; whole scopes partial.')
if __name__=='__main__':main()
