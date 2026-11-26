"""Versioned binding for actual optional timestamp, entry startup and pending-entry dictionary preservation."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_dfs_registry_dictionary_frame_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.optionalTimestamp_registryDictionaryFrame', 'LNF.Reducible.DfsD3.sourceEntryStart_registryDictionaryFrame', 'LNF.Reducible.DfsD3.sourcePendingEntry_registryDictionaryFrame']
def products():
    predecessors = {}
    for name, checker in [('DFS_REGISTRY_DICTIONARY_FRAME_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceDfsEntryDictionaryFrame', 'SourceDfsPendingTreeEntry', 'SourceDfsLoopClockBranches', 'SourceSelectorPrivateDataFrames']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual OptionalTimestampRun protects a BEFORE typed owned dictionary with role != reverseDictionary. Actual SourceEntryStartRun additionally uses current SourceLoopMemory and actual frame/node reads at a nonempty projected prefix. Actual SourcePendingEntryRun uses current maintained backend storage and loop memory, dictionary role distinct from reverse/parent/level dictionaries. These step invariants are derived in the existing literal-prefix projection; no AFTER reads, SourceOuterMemory or inverse native-label coverage supplied. Fixed-vertex edge-update scope.',
        'closed_clause': 'Optional actual timestamp writes preserve arbitrary protected native dictionary objects through interval-array and reverse-dictionary writes. Actual entry startup composes visited-set, optional timestamp and mode-attribute effects. Actual pending-entry tree and graph branches preserve every protected dictionary object, including absent keys, through entry startup, mutable child clearing, fresh child/graph copies and children-attribute storage. In particular the child and interval dictionaries have the required distinct roles.',
        'residual': 'Actual literal tail/initialized effect/Reach body frames, accepted/probe chronological caller key coverage, semantic-node address layout and reachable cleanup incidence remain necessary for whole R01 first-five reads. All17 reads, whole D3/snapshot_binding, UF constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open or partial. Correction prepared/unapplied.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'DFS_ENTRY_DICTIONARY_FRAME_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Entry dictionary-frame binding changed')
    print('Actual entry dictionary-frame binding passed; whole scopes partial.')
if __name__=='__main__':main()
