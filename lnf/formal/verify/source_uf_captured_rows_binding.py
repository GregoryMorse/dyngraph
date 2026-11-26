"""Bind fresh-copy and saved-row domains derived from literal capture."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse,hashlib,json,re
from pathlib import Path
import source_uf_saved_rows_binding as preceding
from lnf_formal_layout import formal_root
F = formal_root()
MODULES=['SourceUfCapturedRowFreshness','SourceUfCapturedRowsDomain']
def sha(data):return hashlib.sha256(data).hexdigest()
def products():
    previous=(F/'UF_SAVED_ROWS_SOURCE_BINDING.json').read_bytes()
    assert previous==(json.dumps(preceding.products(),indent=2)+'\n').encode(),'Preceding row-restore binding differs'
    sources={};roots=[]
    for module in MODULES:
        data=(F/'LNF/Reducible'/(module+'.lean')).read_bytes()
        public=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^(?:structure|def|inductive|theorem)\s+(\w+)',data.decode(),re.M)]
        sources[module]={'sha256':sha(data),'proof_roots':public};roots.extend(public)
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','preceding_binding_sha256':sha(previous),
        'modules':sources,'proof_roots':roots,
        'source_helper':'unchanged prepared _snapshot_uf_insertion and _restore_uf_insertion, frozen by preceding chain',
        'closed_clause':'Actual copy-loop allocation/store induction proves every saved deep row fresh relative to original objects; frames carry this through six-field and17-slot capture. Actual native original-reference and copied-reference selections plus BEFORE payload values derive original reads, saved source values and target/source separation for both child and interval rows.',
        'domain':'Normal finite capture; existing ordinary BEFORE payload and native completeness/Nodup. Row records select actual captured dictionary/subscript reads and values indexed by BEFORE data. No desired AFTER memory/owner or restored-output certificate.',
        'whole_snapshot_binding_closed':False,'whole_D3_closed':False,'physical_native_refinement_complete':False,
        'residual':'Bind saved domains through full actual registration/probe and restore prefixes; entire17 restore identity/order/loop/UF/scheduler, graph/fresh keys, shared reject/caller; D3 legal domains, D1/D2/accepted repair,totality/physical/native/cost.'}
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--write',action='store_true');args=p.parse_args()
    data=(json.dumps(products(),indent=2)+'\n').encode();path=F/'UF_CAPTURED_ROWS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:assert path.read_bytes()==data
    print('Previous bindings preserved; capture-derived fresh row restore domains bound.')
if __name__=='__main__':main()
