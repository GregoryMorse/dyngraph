"""Bind source-derived saved payloads of the prepared UF insertion capture."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse,hashlib,json,re
from pathlib import Path
import source_uf_insertion_binding as preceding
from lnf_formal_layout import formal_root
F = formal_root()
def sha(data):return hashlib.sha256(data).hexdigest()
def products():
    previous=(F/'UF_INSERTION_SOURCE_BINDING.json').read_bytes()
    assert previous==(json.dumps(preceding.products(),indent=2)+'\n').encode(),'Preceding17-slot binding differs'
    module='SourceUfInsertionValues';data=(F/'LNF/Reducible'/(module+'.lean')).read_bytes()
    roots=['LNF.Reducible.DfsD3.'+name for name in re.findall(r'^(?:structure|def|inductive|theorem)\s+(\w+)',data.decode(),re.M)]
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','preceding_binding_sha256':sha(previous),
        'lean_module':module,'lean_module_sha256':sha(data),'proof_roots':roots,
        'source_helper':'prepared _snapshot_uf_insertion unchanged, bound through preceding templates/source hashes',
        'closed_clause':'All non-link saved payloads from ordinary BEFORE data through SAME literal17 capture: six-field DFS contents/tuple, shallow child/interval row refs, forest item refs, loop parent/type dictionaries, count list; all absent keys/native key order retained.',
        'before_domain':'UfInsertionPayloadReads is native BEFORE dictionary/list data plus existing DfsSnapshotReads with explicit native completeness/Nodup. No correct returned snapshot or desired AFTER premise.',
        'normal_execution_only':True,'whole_snapshot_binding_closed':False,'whole_D3_closed':False,
        'physical_native_refinement_complete':False,
        'residual':'Saved payload protection through complete registration/probe; literal old row/alias restore, original forest/order, loop/scheduler; graph/fresh keys and both shared reject/caller modes; D3 legal domains, D1/D2, accepted repair, totality/physical/native/cost.'}
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--write',action='store_true');args=p.parse_args()
    data=(json.dumps(products(),indent=2)+'\n').encode();path=F/'UF_INSERTION_VALUES_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:assert path.read_bytes()==data
    print('Prior binding chain preserved; all prepared capture saved payloads bound.')
if __name__=='__main__':main()
