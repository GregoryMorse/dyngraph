"""Bind literal prepared17 capture and its forest-wide saved-link dependency."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse,hashlib,json,re
from pathlib import Path
import source_uf_links_binding as preceding
from lnf_formal_layout import formal_root
F = formal_root()
MODULES=['SourceUfInsertionCapture','SourceUfInsertionLinks']
def sha(data):return hashlib.sha256(data).hexdigest()
def products():
    previous=(F/'UF_LINKS_SOURCE_BINDING.json').read_bytes()
    assert previous==(json.dumps(preceding.products(),indent=2)+'\n').encode(),'Previous saved-link binding differs'
    sources={};roots=[]
    for module in MODULES:
        data=(F/'LNF/Reducible'/(module+'.lean')).read_bytes()
        names=re.findall(r'^(?:structure|def|inductive|theorem)\s+(\w+)',data.decode(),re.M)
        public=['LNF.Reducible.DfsD3.'+name for name in names]
        sources[module]={'sha256':sha(data),'proof_roots':public};roots.extend(public)
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding',
        'preceding_binding_sha256':sha(previous),'modules':sources,'proof_roots':roots,
        'source_helper':'prepared uf_rejection_v1 _snapshot_uf_insertion, frozen by preceding whole-source/helper binding',
        'closed_clause':'Literal17-slot capture derives every retained original target from BEFORE reads and frames every existing object. Saved UF list/rows, original item identity/parent/rank, original forest references and native key coverage derive through the full capture. Actual restore after finite find/ordered-union operations derives every original item parent/rank.',
        'before_domain':'Ordinary self/tree/lp object typing for old-target reads. Original forest dictionary with complete native key enumeration and original item object presence for forest-wide restoration; successful actual capture reads supply parent/rank values. No correct saved/AFTER state premise.',
        'whole_snapshot_binding_closed':False,'whole_D3_closed':False,'normal_execution_only':True,
        'physical_native_refinement_complete':False,
        'residual':'All other saved payloads from BEFORE inputs; full literal restore of old DFS rows/aliases, forest identity/order, loop/scheduler; makeSet/new keys and graph cleanup; caller/shared reject/error modes; D3 full domain, D1/D2/accepted repair, totality, physical/native and cost.'}
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--write',action='store_true');args=p.parse_args()
    data=(json.dumps(products(),indent=2)+'\n').encode();path=F/'UF_INSERTION_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:assert path.read_bytes()==data
    print('Previous bindings preserved; literal17 capture and forest restoration bound.')
if __name__=='__main__':main()
