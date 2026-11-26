"""Versioned binding for the complete registration other-key preservation clause."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from source_dfs_d3_binding import FORMAL, require
import source_dfs_registered_row_keys_binding as rows
import source_dfs_node_tree_binding as methods
ROOTS = ['LNF.Reducible.DfsD3.sourceTreeAddNode_oldRowKey', 'LNF.Reducible.DfsD3.sourceAddNodeDfs_oldRowKeys']
def products():
    predecessors = {}
    for name, checker in [('DFS_REGISTERED_ROW_KEYS_SOURCE_BINDING.json', rows), ('DFS_NODE_TREE_SOURCE_BINDING.json', methods)]:
        raw = (FORMAL / name).read_bytes()
        require(raw == checker.products(), 'Preceding binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    module = FORMAL / 'LNF/Reducible/SourceDfsOldRowKeys.lean'
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'checked_predecessors_sha256': predecessors,
        'lean_module': 'SourceDfsOldRowKeys',
        'lean_module_sha256': hashlib.sha256(module.read_bytes()).hexdigest(),
        'proof_roots': ROOTS,
        'domain': 'BEFORE MaintainedBackendStorage (constructor/history-derived by prior roots); actual SourceDefaultTreeAddNodeRun or SourceAddNodeDfsRun. Default source flags. No desired AFTER key/read/frame premise.',
        'closed_clause': 'Every other child/interval key lookup, including absence, is unchanged through complete default Tree.add_node/add_node_dfs. Uses allocation freshness, exact native different-key store semantics and source-derived parent/virtual-edge/reverse/array frames.',
        'residual': 'Legal caller vertex key coverage and complete UF registration tail binding remain open; restore/re-registration may change addresses. Whole all17/Jungle/clock/root/current-binding and enabled-callback domains open. Snapshot binding, D1/D2, repair, totality and physical/cost separate.',
        'whole_D3_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser = argparse.ArgumentParser(); parser.add_argument('--write', action='store_true'); args = parser.parse_args()
    output = products(); path = FORMAL / 'DFS_OLD_ROW_KEYS_SOURCE_BINDING.json'
    if args.write: path.write_bytes(output)
    else: require(path.read_bytes() == output, 'Row binding changed')
    print('Complete registration other-key binding passed; whole D3 remains partial.')
if __name__ == '__main__': main()
