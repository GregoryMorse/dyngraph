"""Versioned binding for actual whole-caller native rows and child-cell layout of native row domains."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
# Preload an immutable ancestor to keep Python import nesting bounded.
# All original recursive products/equality guards still execute below.
import source_caller_root1_key_binding
import source_rebuild_visited_tree_rows_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in [
    'sourceWholeRebuild_nativeStorageFields', 'sourceRedSeqRegistration_wholeRebuildNativeRows',
    'sourceRebuildTreeRowDomains_childMemory', 'sourceRedSeqRegistration_wholeRebuildChildMemory']]
def products():
    name = 'REBUILD_VISITED_TREE_ROWS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceWholeRebuildNativeRows', 'SourceWholeRebuildCompletedPosts'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Existing fixed-vertex chronological caller domain: actual state initialization root1, registration, seed edges, source argument allocation and finite native whole rebuild; injective Option V labels with virtual0 and complete registered/root real-vertex coverage. General storage/field result accepts BEFORE liveness and graph registry only. Generic child-layout helper accepts established BEFORE native row domains; whole caller derives them from actual execution. No desired AFTER read/frame/layout, SourceOuterMemory, semantic Jungle certificate or oracle.',
        'closed_clause': 'Whole rebuild derives maintained native storage and actual successor attribute from setup, constructor seed, executed while history and fresh return allocation. Every caller real vertex has an owned native child array, parent attribute and integer-parent lookup, plus an owned completed two-integer interval row. ChildLayout addresses and native child values are selected from those proved reads on the same resulting heap; ownership, dictionary typing, attribute, labels and arrays compose into ChildMemory. These are native representations, not semantic Jungle children/parent/clock correspondence.',
        'residual': 'Next sourceRebuildChildPayloadLabelDomain: derive child-array values encoded by real vertex labels through actual scan/descent using semantic graph reads and actual cursor provenance; compose semantic parent-label provenance and chronology into GraphHierarchy and clock layout/event correspondence. Exact R01 review remains partial: native reads/ownership and actual ChildLayout now exist, semantic decoding/parent/Jungle correspondence remain open. Timestamp order/reverse exactness, sorted traversal, remaining12, whole D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'WHOLE_REBUILD_NATIVE_ROWS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Whole rebuild native rows binding changed')
    print('Whole rebuild native rows source binding passed; whole scopes partial.')
if __name__=='__main__':main()
