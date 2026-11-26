"""Bind capture-derived ownership to the preserved seventeen-field capture."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse,hashlib,json,re
from pathlib import Path
import source_uf_restore_interleave_binding as preceding
from lnf_formal_layout import formal_root
F = formal_root()
def sha(data):return hashlib.sha256(data).hexdigest()
def products():
    previous=(F/'UF_RESTORE_INTERLEAVE_SOURCE_BINDING.json').read_bytes()
    assert previous==(json.dumps(preceding.products(),indent=2)+'\n').encode(),'Previous binding differs'
    source=(F/'corrected/uf_rejection_v1/lnf_inc_unionfind.py').read_bytes()
    module='SourceUfCaptureSavedMemory';data=(F/'LNF/Reducible'/(module+'.lean')).read_bytes()
    roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^(?:structure|def|inductive|theorem)\s+(\w+)',data.decode(),re.M)]
    assert len(roots)==5
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding',
      'preceding_binding_sha256':sha(previous),'prepared_source_sha256':sha(source),
      'lean_module':module,'lean_module_sha256':sha(data),'proof_roots':roots,
      'closed_clause':'Actual UF link tuple allocation/append and complete seventeen-field capture produce maintained histories. Ordinary BEFORE MaintainedBackendStorage plus actual capture derive saved DFS private ownership and both shallow old-row dictionaries private30 ownership; no correct AFTER premise.',
      'domain':'Finite normal SourceUfInsertionCaptureRun over the preserved logical native heap model; actual fresh allocations and mutation steps. MaintainedBackendStorage is an ordinary BEFORE representation invariant, not a capture outcome certificate.',
      'whole_snapshot_binding_closed':False,'whole_D3_closed':False,'physical_native_refinement_complete':False,
      'residual':'Transport captured memory through actual operations/prefix/child restore, derive current registry/row entry conditions and compose both old-row blocks. Registration/DFS/rebuild probe; full17 helper/caller/graph/fresh keys/forest/loop/scheduler; wholeD3/domain/D1/D2/repair/totality/native/physical/cost.'}
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--write',action='store_true');args=p.parse_args()
    data=(json.dumps(products(),indent=2)+'\n').encode();path=F/'UF_CAPTURE_SAVED_MEMORY_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:assert path.read_bytes()==data
    print('Prior bindings preserved; actual capture-derived saved ownership bound.')
if __name__=='__main__':main()
