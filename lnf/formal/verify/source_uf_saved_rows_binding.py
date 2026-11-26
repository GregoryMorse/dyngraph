"""Bind literal old-row slice restoration; capture/caller domain remains partial."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse,hashlib,json,re
from pathlib import Path
import source_uf_insertion_values_binding as preceding
from lnf_formal_layout import formal_root
F = formal_root()
def sha(data):return hashlib.sha256(data).hexdigest()
def products():
    previous=(F/'UF_INSERTION_VALUES_SOURCE_BINDING.json').read_bytes()
    assert previous==(json.dumps(preceding.products(),indent=2)+'\n').encode(),'Preceding saved-payload binding differs'
    module='SourceUfSavedRowsRestore';data=(F/'LNF/Reducible'/(module+'.lean')).read_bytes()
    roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^(?:structure|def|inductive|theorem)\s+(\w+)',data.decode(),re.M)]
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','preceding_binding_sha256':sha(previous),
        'lean_module':module,'lean_module_sha256':sha(data),'proof_roots':roots,
        'source_helper':'prepared _restore_uf_insertion child_rows.items and interval_rows.items slices; whole immutable template/source bound by preceding chain',
        'closed_clause':'Actual dictionary read/saved subscript/slice fold restores every original row object to original contents, including repeated aliases. Alias consistency derives from original BEFORE array reads. Actual dictionary frames and native complete-key iteration derive coverage of all entries.',
        'domain':'Finite normal loop; original row reads and saved source-array contents; old-row dictionary key completeness; explicit old-target versus saved-source separation. No unchanged after-state or desired output premise.',
        'whole_snapshot_binding_closed':False,'whole_D3_closed':False,'physical_native_refinement_complete':False,
        'residual':'Derive entire saved-row domain/separation from literal capture; protect saved data through actual registration/probe; complete original row/forest/loop/scheduler/graph/shared rejection/caller composition; totality/native/physical/cost/D1/D2.'}
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--write',action='store_true');args=p.parse_args()
    data=(json.dumps(products(),indent=2)+'\n').encode();path=F/'UF_SAVED_ROWS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:assert path.read_bytes()==data
    print('Prior bindings preserved; native old-row slice restore/coverage bound.')
if __name__=='__main__':main()
