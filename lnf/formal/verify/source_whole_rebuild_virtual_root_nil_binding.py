"""Versioned binding for actual scans and whole native rebuild virtual-root nil."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
# Preload an immutable ancestor to keep Python import nesting bounded.
# All original recursive products/equality guards still execute below.
import source_caller_root1_key_binding
import source_rebuild_existing_rows_binding
import source_caller_rebuild_decoded_row_layout_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildVirtualRootNil_allocate', 'LNF.Reducible.DfsD3.sourceRebuildVirtualRootNil_treeFrame', 'LNF.Reducible.DfsD3.sourceRebuildVirtualRootNil_array', 'LNF.Reducible.DfsD3.sourceRebuildVisitedInsert_virtualRootNil', 'LNF.Reducible.DfsD3.sourceRebuildEnterClock_virtualRootNil', 'LNF.Reducible.DfsD3.sourceRebuildPrepare_virtualRootNil', 'LNF.Reducible.DfsD3.sourceRebuildNext_virtualRootNil', 'LNF.Reducible.DfsD3.sourceRebuildExitClock_virtualRootNil', 'LNF.Reducible.DfsD3.sourceRebuildDescend_virtualRootNil', 'LNF.Reducible.DfsD3.sourceRebuildScan_virtualRootNil', 'LNF.Reducible.DfsD3.sourceRebuildRootScan_virtualRootNil', 'LNF.Reducible.DfsD3.sourceRebuildWhile_virtualRootNil', 'LNF.Reducible.DfsD3.sourceTreeConstructor_virtualRootNil', 'LNF.Reducible.DfsD3.sourceBackendSeed_virtualRootNil', 'LNF.Reducible.DfsD3.sourceWholeRebuild_virtualRootNil']
def products():
    name = 'CALLER_REBUILD_DECODED_ROW_LAYOUT_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildVirtualRootNilFrames','SourceRebuildScanVirtualRootNil','SourceWholeRebuildVirtualRootNil'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Fixed-vertex native rebuild order=None. Whole theorem uses BEFORE live storage, actual graph registry/GraphInputReads over injective Option V labels with virtual0, typed source/graph dictionaries and real root enumeration. While uses actual visited/pending rows and cursor provenance. Root/real scans derive child nonzero from executed native iterator contents. Constructor and actual writes preserve Python None distinctly from integer0 parents. This proves the stored virtual row, without Jungle/clock semantics.',
        'closed_clause': 'Actual native root/real scans derive every descended child as a real vertex from executed cursor contents, and therefore preserve the virtual-zero Python None parent entry. Actual pop/prepare/clock/iterator frames and popped semantic pending rows compose finite while preservation. Actual Tree/clock constructor seed initializes the entry; whole native rebuild and return allocation retain it. Fifteen roots; no AFTER nil/frame/child-domain oracle or SourceOuterMemory premise.',
        'residual': 'Next sourceRedSeqRegistration_wholeRebuildVirtualRootParentRead: reuse actual caller root-list/graph derivation from passed parent-label binding, invoke whole virtual-root nil, and use ParentDictionaryView lookup/field uniqueness to expose actual pred[0]=Python None. Then derive child/parent consistency from executed construction/descent before GraphHierarchy. Semantic Jungle/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'WHOLE_REBUILD_VIRTUAL_ROOT_NIL_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Whole rebuild virtual root nil binding changed')
    print('Whole rebuild virtual root nil source binding passed; whole scopes partial.')
if __name__=='__main__':main()
