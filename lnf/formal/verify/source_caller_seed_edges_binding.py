"""Versioned binding for chronological paired graph seed stages."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_registered_seed_layout_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceCallerSeedEdges_memoryDomain', 'sourceCallerSeedEdges_graphInputReads', 'sourceRedSeqStateRegistration_seedGraphInputReads']]
def products():
    predecessors = {}
    for name, checker in [('CALLER_REGISTERED_SEED_LAYOUT_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerSeedEdges', 'SourceCallerRegisteredSeedLayout', 'SourceCallerGraphInputTransition', 'SourceCallerGraphDomainEdge', 'SourceCallerGraphDomainRegister', 'SourceDfsCallerGraphStorage', 'SourceDfsRebuildSetup', 'SourceDfsRebuildControl']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Finite chronological list of real semantic endpoint pairs, each witnessed by actual SourceCallerEdgeRun .add at a fixed injective label map and fixed successor/predecessor dictionary addresses. BEFORE memory/domain and GraphInputReads for generic induction; root1 constructor-plus-registration specialization derives them from StorageLive origin, actual registration and semantic real-label coverage by list or1. These are paired graph-write stages only, not complete DFS/LNF caller runs. No intermediate AFTER read or frame premise, SourceOuterMemory, desired semantic result or fixed set order.',
        'closed_clause': 'Induct actual seed graph-add stages, derive every intermediate current memory/domain and successor enumeration internally via existing head transition. Final semantic edge membership is precisely seed-list membership union original edge relation, independent of repeated edges. Compose actual root1 constructor and registration with derived empty GraphInputReads to obtain actual final semantic graph layout, exact seed-list edge relation and current memory/domain.',
        'residual': 'Next sourceRedSeqStateRegistration_seedKeyOrder: actual dictionary key enumeration must exactly cover native graph keys and covered real semantic labels before binding dfs.do_dfs allsources filter/concatenation. Derive constructor singleton order and registration dictionary-write order, then preserve through actual graph-only seed stages. Existing SourceRebuildSetupRun/sourceRebuildSetup_registry are reusable; require actual DFS/header traversal and reachable Jungle/parent correspondence, and bind graph stages to complete caller/source setup. Seed writes alone are not complete caller correctness. Remaining12 reads, whole R01/domain review/D3/snapshot_binding; UF correction prepared/unapplied; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_SEED_EDGES_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Seed edges binding changed')
    print('Seed edges source binding passed; whole scopes partial.')
if __name__=='__main__':main()
