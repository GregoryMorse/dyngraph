"""Bind entry memory through actual UF operations and restore prefix."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse,hashlib,json,re
from pathlib import Path
import source_uf_capture_saved_memory_binding as preceding
from lnf_formal_layout import formal_root
F = formal_root()
def sha(data):return hashlib.sha256(data).hexdigest()
def products():
    previous=(F/'UF_CAPTURE_SAVED_MEMORY_SOURCE_BINDING.json').read_bytes()
    assert previous==(json.dumps(preceding.products(),indent=2)+'\n').encode(),'Previous binding differs'
    source=(F/'corrected/uf_rejection_v1/lnf_inc_unionfind.py').read_bytes()
    module='SourceUfRestoreEntryMemory';data=(F/'LNF/Reducible'/(module+'.lean')).read_bytes()
    roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^(?:structure|def|inductive|theorem)\s+(\w+)',data.decode(),re.M)]
    assert len(roots)==16
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding',
      'preceding_binding_sha256':sha(previous),'prepared_source_sha256':sha(source),
      'lean_module':module,'lean_module_sha256':sha(data),'proof_roots':roots,
      'closed_clause':'sourceUfCapture_operations_prefix_entryMemory derives current DFS TreeFieldRegistry, full UfInsertionSavedMemory and unchanged owners from ordinary BEFORE maintained storage, actual seventeen-field capture, finite UF find/ordered-union and literal restore prefix. Scalar-write histories are produced from actual source runs; no desired AFTER or whole-run rollback premise.',
      'domain':'Normal finite UF compression parent writes, ordered parent/rank writes and dfs_tree/dfs_int/dfs_revint prefix writes. These names have no DFS pointer-field role; container type exclusion preserves saved dictionaries/arrays and roles. Arbitrary receiver aliasing with the tree is handled explicitly.',
      'whole_snapshot_binding_closed':False,'whole_D3_closed':False,'physical_native_refinement_complete':False,
      'residual':'Derive old child row receiver owners and frame interval inputs through child restoration; compose both row blocks through pred/root/level. Registration/DFS/rebuild probe; full17 helper/caller/graph/fresh keys/forest/loop/scheduler; wholeD3/domain/D1/D2/repair/totality/native/physical/cost.'}

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--write',action='store_true');args=p.parse_args()
    data=(json.dumps(products(),indent=2)+'\n').encode();path=F/'UF_RESTORE_ENTRY_MEMORY_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:assert path.read_bytes()==data
    print('Prior bindings preserved; actual UF/prefix entry memory bound.')
if __name__=='__main__':main()
