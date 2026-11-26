"""Versioned binding for complete literal UF registration key-domain preservations."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from source_dfs_d3_binding import FORMAL, require
import source_uf_registration_graph_keys_binding as dfs
import source_uf_add_node_memory_binding as caller
ROOTS = ['LNF.Reducible.DfsD3.sourceUfAddNode_keyCoverage']
def products():
    predecessors = {}
    for name, checker in [('UF_REGISTRATION_GRAPH_KEYS_SOURCE_BINDING.json', dfs), ('UF_ADD_NODE_MEMORY_SOURCE_BINDING.json', caller)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    module = FORMAL / 'LNF/Reducible/SourceUfRegistrationKeyCoverage.lean'
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors, 'lean_module': 'SourceUfRegistrationKeyCoverage',
        'lean_module_sha256': hashlib.sha256(module.read_bytes()).hexdigest(), 'proof_roots': ROOTS,
        'domain': 'BEFORE maintained backend/successor registry and predecessor registry with distinct dictionary addresses; loop parent/type receiver roles distinct from graphDictionaryRole, childDictionary and intervalDictionary; BEFORE DFS child/interval domains equal graph domain union virtual0 and successor/predecessor domains agree; native lp attributes/forest read and forest owner72; actual complete SourceUfAddNodeRun in existing default DFS domain.',
        'closed_clause': 'Complete actual UF registration preserves successor/predecessor domain equality and child/interval key domains equal to graph keys union virtual0. Derives AFTER coverage from BEFORE invariant using the proved graph/DFS all-key transitions, with new-node and other-key cases; no AFTER key/read/frame supplied.',
        'residual': 'Constructor/legal-history establishment of BEFORE coverage, including literal init_dfs singleton seed and distinct UF do_dfs rebuild path; all17 Jungle/clock/root/bindings and enabled callbacks; snapshot shared rejection and D1/D2/repair/totality/physical/cost gates open. Original correction prepared/unapplied.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'UF_REGISTRATION_KEY_COVERAGE_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'UF row transition binding changed')
    print('Complete UF registration key-domain preservation binding passed; whole scopes partial.')
if __name__=='__main__':main()
