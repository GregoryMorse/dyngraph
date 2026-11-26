"""Bind child restore entry memory and interval input protection."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse,hashlib,json,re
from pathlib import Path
import source_uf_restore_entry_memory_binding as preceding
from lnf_formal_layout import formal_root
F = formal_root()
def sha(data):return hashlib.sha256(data).hexdigest()
def products():
    previous=(F/'UF_RESTORE_ENTRY_MEMORY_SOURCE_BINDING.json').read_bytes()
    assert previous==(json.dumps(preceding.products(),indent=2)+'\n').encode(),'Previous binding differs'
    source=(F/'corrected/uf_rejection_v1/lnf_inc_unionfind.py').read_bytes()
    module='SourceUfChildRestoreEntry';data=(F/'LNF/Reducible'/(module+'.lean')).read_bytes()
    roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^(?:structure|def|inductive|theorem)\s+(\w+)',data.decode(),re.M)]
    assert len(roots)==6
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding',
      'preceding_binding_sha256':sha(previous),'prepared_source_sha256':sha(source),
      'lean_module':module,'lean_module_sha256':sha(data),'proof_roots':roots,
      'closed_clause':'sourceUfCapture_prefix_restoreChild_entryMemory derives current tree registry, full saved memory, owner equality and exact preserved saved interval dictionary/arrays after actual child slice loop and child dictionary clear/update. Old row receiver childList roles are derived from ordinary BEFORE ChildCellRegistry and actual captured selection. Loop induction applies existing native slice private frames; no unchanged AFTER premise.',
      'domain':'Ordinary BEFORE maintained storage/payload, actual finite seventeen-field capture, UF find/ordered-union, literal prefix and child restore. Row records select native captured subscript reads with BEFORE-indexed values. No general registration/DFS/rebuild probe coverage is claimed.',
      'whole_snapshot_binding_closed':False,'whole_D3_closed':False,'physical_native_refinement_complete':False,
      'residual':'Compose both row blocks; derive interval target typing through child/interleave and final preserved child dictionary/rows through interval restore using ordinary owner separation. Registration/DFS/rebuild probe; full17 helper/caller/graph/fresh keys/forest/loop/scheduler; wholeD3/domain/D1/D2/repair/totality/native/physical/cost.'}

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--write',action='store_true');args=p.parse_args()
    data=(json.dumps(products(),indent=2)+'\n').encode();path=F/'UF_CHILD_RESTORE_ENTRY_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:assert path.read_bytes()==data
    print('Prior bindings preserved; child restore interval inputs and memory bound.')
if __name__=='__main__':main()
