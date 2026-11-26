"""Versioned binding for actual caller constructor DFS/graph domains."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_dfs_init_key_domain_binding as dfs
import source_joint_caller_constructor_binding as caller
ROOTS = ['LNF.Reducible.DfsD3.sourceCallerAddNodeDfs_rowKeyDomain', 'LNF.Reducible.DfsD3.sourceCallerInitDfsRoot_rowKeyDomain', 'LNF.Reducible.DfsD3.sourceRedSeqStateRun_keyCoverage']
def products():
    predecessors = {}
    for name, checker in [('DFS_INIT_KEY_DOMAIN_SOURCE_BINDING.json', dfs), ('JOINT_CALLER_CONSTRUCTOR_SOURCE_BINDING.json', caller)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerConstructorRowDomains']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual SourceRedSeqStateRun with StorageLive BEFORE only: init_dfs, DFS return tuple, root registration, LNF root initialization, successor/predecessor singleton literals, outer tuple. Root is arbitrary Int; DFS keys include virtual0. Graph-independent BackendStorageCore is derived from actual initialization, no dummy graph/desired AFTER/SourceOuterMemory premise.',
        'closed_clause': 'Graph-independent actual add_node_dfs transports child/interval presence iff registered key or prior presence, including absent keys. Actual init_dfs_with_root derives precisely virtual0 or root. Actual _red_seq_state chronology preserves those dictionaries through LNF initialization and native graph/tuple allocations and derives DFS keys = graph keys union virtual0 and paired graph domains.',
        'residual': 'Whole R01 actual legal-history fixed-vertex caller edge-update domain and semantic-node/address join remain open. Constructor is now bound. Existing caller graph-domain/default-field proofs must compose with actual DFS key preservation through probes/restore and cleanup. All17 Jungle/clock/root/bindings/callbacks, UF constructor/rebuild/rejection/snapshot cleanup, D1/D2/repair/caller/totality/physical/cost/both-paper completion remain partial; correction prepared/unapplied.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_CONSTRUCTOR_ROW_DOMAINS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Caller constructor row domain binding changed')
    print('Actual caller constructor row domains binding passed; whole scopes partial.')
if __name__=='__main__':main()
