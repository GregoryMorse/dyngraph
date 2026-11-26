"""Versioned binding for actual decoded row layout and old parent entry preservation."""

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
import source_caller_rebuild_decoded_parents_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRedSeqRegistration_wholeRebuildDecodedRowLayout', 'LNF.Reducible.DfsD3.sourceRebuildTuplePush_oldParentEntry', 'LNF.Reducible.DfsD3.sourceRebuildDescend_oldParentEntry']
def products():
    name = 'CALLER_REBUILD_DECODED_PARENTS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceCallerRebuildDecodedRowLayout','SourceRebuildOldParentEntry'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Native rebuild order=None; BEFORE live storage, injective Option V labels (virtual0/root1), actual fixed-vertex coverage, initializer/registration/chronological seed edges/source argument/whole run. Joint layout witnesses are derived from executed storage/row domains. Integer pre/post values are not claimed ordered or equal to a paper clock. Old-parent preservation uses actual BEFORE maintained storage/parent view, different candidate/child keys and actual push/descent; it does not yet prove all loop children avoid virtual0.',
        'closed_clause': 'Actual fixed-vertex caller registration/chronological seeds/native whole rebuild produce a joint graph/child/parent/interval address layout with common labels. The graph is owned/typed and its real edge membership equals the chronological seed list; child arrays decode to real lists and are fresh relative to sourced input; parent rows decode to real-or-virtual values; interval cells contain two actual integers. Actual tuple pushes and descent at a different child key preserve arbitrary old parent entries, including Python None, and dictionary address. Three roots; no desired AFTER reads or SourceOuterMemory.',
        'residual': 'Next sourceRebuildScan_virtualRootNil: preserve actual BEFORE parent view entry0=Python None through native root/real scans. Use sourceRebuildDescend_oldParentEntry after deriving child nonzero from actual root-list or graph cursor contents and injective virtual0 labels; frame next/exit clocks by actual dictionary/attribute writes. Compose with semantic pending-row while induction and actual constructor seed to prove whole virtual-root nil. Child/parent consistency and semantic Jungle/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_REBUILD_DECODED_ROW_LAYOUT_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Caller decoded row layout binding changed')
    print('Caller decoded row layout source binding passed; whole scopes partial.')
if __name__=='__main__':main()
