"""Versioned binding for the constructor/source-method current row-reference clause."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from source_dfs_d3_binding import FORMAL, require
import source_dfs_legal_outer_fields_binding as fields
import source_dfs_edge_node_binding as methods
ROOTS = ['LNF.Reducible.DfsD3.sourceDfsRowAddress', 'LNF.Reducible.DfsD3.sourceDfsLegalHistory_rowRegistry']
def products():
    predecessors = {}
    for name, checker in [('DFS_LEGAL_OUTER_FIELDS_SOURCE_BINDING.json', fields), ('DFS_EDGE_NODE_SOURCE_BINDING.json', methods)]:
        raw = (FORMAL / name).read_bytes()
        require(raw == checker.products(), 'Preceding binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    module = FORMAL / 'LNF/Reducible/SourceDfsLegalHistoryRows.lean'
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'checked_predecessors_sha256': predecessors,
        'lean_module': 'SourceDfsLegalHistoryRows',
        'lean_module_sha256': hashlib.sha256(module.read_bytes()).hexdigest(),
        'proof_roots': ROOTS,
        'domain': 'Actual SourceInitDfsRun on tagged native graph input; SourceBackendMethodHistory including Tree/DFS node and edge calls, primitive steps and interleaved source restores. Default flags. No current registry/read or SourceOuterMemory premise.',
        'closed_clause': 'Current optional child/interval address maps, exact read equality (including deleted-key absence), child list typing and per-key row ownership derived from constructor and source method history.',
        'residual': 'Current legal caller vertex key coverage and embedding all caller paths remain open; row addresses can change under copy/re-registration. Interval payload/clock, Jungle/root/current bindings and enabled callbacks remain open. Snapshot binding, D1/D2, repair, totality and physical/cost separate.',
        'whole_D3_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser = argparse.ArgumentParser(); parser.add_argument('--write', action='store_true'); args = parser.parse_args()
    output = products(); path = FORMAL / 'DFS_LEGAL_ROWS_SOURCE_BINDING.json'
    if args.write: path.write_bytes(output)
    else: require(path.read_bytes() == output, 'Row binding changed')
    print('Constructor/source-method row binding passed; whole D3 remains partial.')
if __name__ == '__main__': main()
