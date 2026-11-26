"""Bind native pred/root/optional-level interleaved restoration."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse,ast,hashlib,json,re
from pathlib import Path
import source_uf_restore_prefix_binding as preceding
from lnf_formal_layout import formal_root
F = formal_root()
def sha(data):return hashlib.sha256(data).hexdigest()
def products():
    previous=(F/'UF_RESTORE_PREFIX_SOURCE_BINDING.json').read_bytes()
    assert previous==(json.dumps(preceding.products(),indent=2)+'\n').encode(),'Previous binding differs'
    source=(F/'corrected/uf_rejection_v1/lnf_inc_unionfind.py').read_bytes()
    helper=next(n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef) and n.name=='_restore_uf_insertion')
    template='''tree.pred.clear(); tree.pred.update(tpred)
tree.root_succ[:] = roots
if level is not None: tree.level.clear(); tree.level.update(level)
'''
    expected=ast.parse(template).body
    dump=lambda nodes:'\n'.join(ast.dump(n,include_attributes=False) for n in nodes)
    assert dump(helper.body[6:10])==dump(expected),'Prepared interleave differs'
    module='SourceUfRestoreInterleave';data=(F/'LNF/Reducible'/(module+'.lean')).read_bytes()
    roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^(?:structure|def|inductive|theorem)\s+(\w+)',data.decode(),re.M)]
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding',
      'preceding_binding_sha256':sha(previous),'prepared_source_sha256':sha(source),
      'interleave_ast_sha256':sha(dump(helper.body[6:10]).encode()),
      'lean_module':module,'lean_module_sha256':sha(data),'proof_roots':roots,
      'closed_clause':'Actual pred clear/update, root slice and optional-level clear/update preserve restored child arrays and saved interval dictionary/arrays. Native field-owner reads derive root/child/private separation; saved private memory is framed by actual nonprivate receiver roles.',
      'domain':'Finite normal interleave; ordinary current TreeFieldRegistry, child array contents/childList owners, saved dictionary private30 and copied interval arrays private34. These are entry representation conditions, not correct AFTER outputs; full entry invariant composition remains open.',
      'whole_snapshot_binding_closed':False,'whole_D3_closed':False,'physical_native_refinement_complete':False,
      'residual':'Compose capture-derived owners, prefix, child block and interleave with interval block; registration/DFS/rebuild probe and full17 helper/caller/graph/fresh keys/forest/loop/scheduler; wholeD3/domain/D1/D2/repair/totality/native/physical/cost.'}
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--write',action='store_true');args=p.parse_args()
    data=(json.dumps(products(),indent=2)+'\n').encode();path=F/'UF_RESTORE_INTERLEAVE_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:assert path.read_bytes()==data
    print('Prior bindings preserved; native pred/root/optional-level interleave bound.')
if __name__=='__main__':main()
