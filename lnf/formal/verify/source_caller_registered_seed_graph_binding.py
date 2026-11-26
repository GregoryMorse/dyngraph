"""Versioned binding for actual registered empty seed graph rows."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_semantic_guard_production_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceCallerInsertionRegisterRun_emptyGraph', 'sourceCallerInsertionRegisterLoop_emptyGraph', 'sourceRedSeqStateRegistration_emptyGraph']]
def products():
    predecessors = {}
    for name, checker in [('CALLER_SEMANTIC_GUARD_PRODUCTION_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerRegisteredSeedGraph', 'SourceCallerSemanticGuardProduction', 'SourceCallerFreshGraphSetData', 'SourceCallerOuterRegistration', 'SourceCallerInsertionNodes', 'SourceCallerGraphDomain', 'SourceCallerRootGraph', 'SourceRedSeqStateConstructor']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Ordinary BEFORE SourceJointCallerMemory, distinct successor/predecessor dictionaries and empty contents for every referenced graph row; actual single-node or finite registration loop. Constructor specialization derives all these premises from StorageLive origin and actual root1 constructor, then actual registration. Nodes may repeat. No AFTER read or contents premise, SourceOuterMemory, enumeration order or semantic Jungle identification.',
        'closed_clause': 'Actual registration allocates empty successor/predecessor rows at its node, preserves dictionary queries at every other key and protects every old graph set by ownership. Induct actual present/fresh registration branches with derived current memory. Compose root1 singleton empty graph constructor with the actual registration loop to derive every resulting referenced successor/predecessor row empty.',
        'residual': 'Next sourceCallerInsertionRegisterLoop_graphKeys: induct actual registration and derive final native key presence exactly from original keys or registration-list membership. Use typed registry to obtain actual semantic-node row references and derive empty GraphInputReads. Registered empty rows alone do not establish a multi-vertex Jungle; actual seed edge construction and DFS/header walk still required. Chronological Jungle/parent correspondence, remaining12 reads, whole R01/domain review/D3/snapshot_binding remain open. UF correction prepared/unapplied; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_REGISTERED_SEED_GRAPH_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Registered seed graph binding changed')
    print('Registered seed graph source binding passed; whole scopes partial.')
if __name__=='__main__':main()
