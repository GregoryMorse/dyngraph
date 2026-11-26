"""Versioned binding for registered native keys and semantic row layout."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_registered_seed_graph_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceCallerInsertionRegisterRun_graphKeys', 'sourceCallerInsertionRegisterLoop_graphKeys', 'sourceRedSeqStateRegistration_graphKeys', 'sourceRedSeqStateRegistration_graphInputReads', 'sourceRedSeqStateRegistration_fixedVertex_firstFiveReads']]
def products():
    predecessors = {}
    for name, checker in [('CALLER_REGISTERED_SEED_GRAPH_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerRegisteredSeedLayout', 'SourceCallerRegisteredSeedGraph', 'SourceCallerGraphDomain', 'SourceCallerGraphDomainRegister', 'SourceCallerRegistrationKeyCoverage', 'SourceCallerMixedRowDomains', 'SourceCallerTreeAttributeFrames', 'SourceCallerEndpointDictionaryTypes', 'SourceDfsGraphCopy', 'SourceDfsGraphInputTags']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual single-node/finite registration from ordinary BEFORE SourceJointCallerMemory and distinct graph dictionaries; constructor specialization derives these from StorageLive origin and actual root1 constructor. Semantic layout accepts an injective label map Option V to Int and coverage of every real label by registration list or root1. The fixed-vertex first-five composition additionally label none0 and actual complete-call history carrying existing native legal BEFORE guards. Graph cells and registered GraphInputReads are derived outputs. No AFTER frame/read or SourceOuterMemory premise. This finite graph seed permits isolated registered vertices and does not establish paper Jungle reachability/parent correspondence.',
        'closed_clause': 'Actual registration key set is original keys plus registered node; induct actual present/fresh loop to exact original keys union list. Root1 constructor specialization gives exact root1 union registration-list keys. Derive current registry and choose actual graph row addresses for all covered real labels, derive empty GraphInputReads using audited registration empty contents. Derive registered Tree attribute reads, parent dictionary type, three key domains and graph domain, then compose existing native guarded fixed-vertex complete-call history to all first-five field/row-reference clauses, with the semantic label map fixed and no assumed registered graph reads.',
        'residual': 'Next sourceCallerSeedEdges_graphInputReads: bind actual chronological seed edge updates to derived registered graph layout, using sourceCallerEdgeRun_semanticGraphInputReads and memory/domain induction; then bind actual DFS/header traversal to reachable Jungle/parent correspondence before paper caller closure. Registration may leave isolated vertices, so first-five native legal-history support is not whole R01/D3. Semantic root1/virtual0 exact address scope, remaining12 reads, full caller invariants and whole domain review remain open. Snapshot_binding next; UF correction prepared/unapplied; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_REGISTERED_SEED_LAYOUT_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Registered seed layout binding changed')
    print('Registered seed layout source binding passed; whole scopes partial.')
if __name__=='__main__':main()
