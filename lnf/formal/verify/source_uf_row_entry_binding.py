"""Bind actual UF-operation preservation and captured old-row restore."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json, re
from pathlib import Path
import source_uf_old_rows_binding as preceding
from lnf_formal_layout import formal_root
F = formal_root()
MODULES=['SourceUfRowEntryFrames','SourceUfRowsOperationsRestore']
def sha(data): return hashlib.sha256(data).hexdigest()
def products():
    previous=(F/'UF_OLD_ROWS_SOURCE_BINDING.json').read_bytes()
    assert previous==(json.dumps(preceding.products(),indent=2)+'\n').encode(), 'Previous binding differs'
    modules={}; roots=[]
    for module in MODULES:
        data=(F/'LNF/Reducible'/(module+'.lean')).read_bytes()
        public=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^(?:structure|def|inductive|theorem)\s+(\w+)',data.decode(),re.M)]
        modules[module]={'sha256':sha(data),'proof_roots':public};roots.extend(public)
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding',
        'preceding_binding_sha256':sha(previous),'modules':modules,'proof_roots':roots,
        'source_semantics':'Prior frozen binding chain preserves original/prepared helper, actual DisjointSet find compression/ordered union and literal slice/clear/update blocks.',
        'closed_clause':'Actual shallow dictionary allocations derive target/saved separation. Arbitrary finite actual find/ordered-union steps frame dictionary and copied-array objects. Capture->operations->both original row restore blocks recovers old contents, references and native key order without supplied saved-protection/target-type/separation or correct AFTER certificate.',
        'domain':'Normal finite SourceUfOperationsRun plus actual17 capture, ordinary BEFORE payload reads, actual native saved-row selections and complete old key iteration. This is the UF-operation subphase, not the entire caller probe.',
        'whole_snapshot_binding_closed':False,'whole_D3_closed':False,'physical_native_refinement_complete':False,
        'residual':'Bind actual tuple/rebind/interleaved restore prefixes and full registration/DFS/rebuild probe, entire17 helper/caller/graph/fresh keys/loop/scheduler, whole D3/domain, D1/D2/accepted repair/totality/native/physical/cost.'}
def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--write',action='store_true');args=parser.parse_args()
    data=(json.dumps(products(),indent=2)+'\n').encode();path=F/'UF_ROW_ENTRY_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:assert path.read_bytes()==data
    print('Previous bindings preserved; actual UF-operation row-entry frames and restore bound.')
if __name__=='__main__': main()
