"""Versioned binding for the finite constructor/history field-read clause."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from source_dfs_d3_binding import FORMAL, require
import source_dfs_data_binding as data
import source_dfs_init_binding as init
ROOT = 'LNF.Reducible.DfsD3.sourceDfsLegalHistory_outerFieldReads'
def products():
    predecessors = {}
    for name, checker in [('DFS_DATA_SOURCE_BINDING.json', data), ('DFS_INIT_SOURCE_BINDING.json', init)]:
        raw = (FORMAL / name).read_bytes()
        require(raw == checker.products(), 'Preceding binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    module = FORMAL / 'LNF/Reducible/SourceDfsLegalHistoryOuterFields.lean'
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'checked_predecessors_sha256': predecessors,
        'lean_module': 'SourceDfsLegalHistoryOuterFields',
        'lean_module_sha256': hashlib.sha256(module.read_bytes()).hexdigest(),
        'proof_roots': [ROOT],
        'domain': 'Actual SourceBackendSeedRun; JointBackendHistory (including copy/restore primitives); then MaintainedBackendHistory. Both depth modes. No current field-read/type or SourceOuterMemory premise.',
        'closed_clause': 'Current succ and pred constructor references and parent dictionary typing, derived using existing inductive native history frames.',
        'residual': 'Every legal caller path must still be embedded into these histories, including interleaved restore paths. Remaining all17 row/Jungle/clock/root/current-binding clauses and enabled callbacks remain open. Snapshot binding, D1/D2, repair, totality and physical/cost gates separate.',
        'whole_D3_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser = argparse.ArgumentParser(); parser.add_argument('--write', action='store_true'); args = parser.parse_args()
    output = products(); path = FORMAL / 'DFS_LEGAL_OUTER_FIELDS_SOURCE_BINDING.json'
    if args.write: path.write_bytes(output)
    else: require(path.read_bytes() == output, 'Finite field binding changed')
    print('Finite constructor/history field binding passed; whole D3 remains partial.')
if __name__ == '__main__': main()
