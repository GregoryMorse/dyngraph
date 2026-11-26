"""Versioned binding for actual seed key enumeration and DFS source coverage."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_seed_edges_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceCallerInsertionRegisterRun_keyOrder', 'sourceCallerInsertionRegisterLoop_keyOrder', 'sourceCallerSeedEdges_keyOrder', 'sourceRedSeqStateRegistration_seedKeyOrder', 'sourceRebuildSetup_allsourcesKeyCoverage']]
def products():
    predecessors = {}
    for name, checker in [('CALLER_SEED_EDGES_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerSeedKeyOrder', 'SourceCallerSeedEdges', 'SourceCallerRegisteredSeedLayout', 'SourceCallerFreshGraphSetData', 'SourceCallerOuterRegistration', 'SourceDfsHeapMutation', 'SourceDfsRebuildSetup', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual dictionary-write order in graph cell stores, actual caller registration and graph-only seed edge stages at fixed addresses. Single/loop registration starts ordinary BEFORE memory/nonalias and dictionary key enumeration property; root1 constructor specialization derives it from actual singleton dictionary and composes actual registrations and seed writes. Actual SourceRebuildSetupRun begins StorageLive and ordinary key-order invariant and derives produced allsources content including source list/filter/concatenation. No desired AFTER order/read, SourceOuterMemory, source-state correctness oracle, physical dictionary implementation or complete caller theorem.',
        'closed_clause': 'Dictionary writes preserve enumeration coverage by retaining old order for an existing key or appending a fresh key. Actual graph cell allocation/store and registration tail derive successor key order; induct registration and preserve complete dictionary through chronological graph adds. Actual root1 constructor specialization derives final order membership exactly root1 or registration-list membership. Actual do_dfs setup preserves the freshly concatenated allsources array through tuple/stack/visited allocations and derives integer membership exactly original source-list membership or native graph-key presence. Registration repeats and arbitrary source-list values are allowed; key uniqueness and semantic-only source values are not asserted.',
        'residual': 'Next sourceRebuildSetup_semanticGraphReads: derive semantic graph cell/reference preservation through actual setup allocations, compose allsources coverage and project SourceRebuildSuccessorsRun/SourceRebuildPreRun real rows and virtual-root sources. Then actual scan/visited/parent/clock traversal invariant and reachable Jungle correspondence; bind graph stages to complete caller/source setup. Whole R01/domain review/D3/snapshot_binding and remaining12 reads remain open. UF correction prepared/unapplied; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_SEED_KEY_ORDER_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Seed key order binding changed')
    print('Seed key order source binding passed; whole scopes partial.')
if __name__=='__main__':main()
