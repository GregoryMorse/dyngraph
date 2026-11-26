"""Bind literal prepared tuple unpack and three DFS-reference rebinds."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse,ast,hashlib,json,re
from pathlib import Path
import source_uf_row_entry_binding as preceding
from lnf_formal_layout import formal_root
F = formal_root()
def sha(data):return hashlib.sha256(data).hexdigest()
def products():
    previous=(F/'UF_ROW_ENTRY_SOURCE_BINDING.json').read_bytes()
    assert previous==(json.dumps(preceding.products(),indent=2)+'\n').encode(),'Previous binding differs'
    source=(F/'corrected/uf_rejection_v1/lnf_inc_unionfind.py').read_bytes()
    helper=next(n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef) and n.name=='_restore_uf_insertion')
    template='''(tree, ints, rev, snap, child_rows, interval_rows, lp, forest, links,
 parents, parent_values, types, type_values, counts, count_values,
 work, last_size) = saved
tsucc, tpred, roots, level, int_values, rev_values = snap
h.dfs_tree, h.dfs_int, h.dfs_revint = tree, ints, rev
'''
    expected=ast.parse(template).body
    dump=lambda nodes:'\n'.join(ast.dump(n,include_attributes=False) for n in nodes)
    assert dump(helper.body[:3])==dump(expected),'Prepared restore prefix differs'
    module='SourceUfRestorePrefix';data=(F/'LNF/Reducible'/(module+'.lean')).read_bytes()
    roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^(?:structure|def|inductive|theorem)\s+(\w+)',data.decode(),re.M)]
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','preceding_binding_sha256':sha(previous),
      'prepared_source_sha256':sha(source),'prefix_ast_sha256':sha(dump(helper.body[:3]).encode()),
      'lean_module':module,'lean_module_sha256':sha(data),'proof_roots':roots,
      'closed_clause':'Actual array/arity unpack reads derive the captured17/six lists through finite actual UF operations; literal three DFS assignments bind original references and frame saved dictionaries/arrays, including child-row inputs.',
      'domain':'Normal exact-arity unpack plus native ordered attribute stores; local values selected from current tuple reads. Actual capture and finite UF operation run derive original tuple values; no correct AFTER state supplied.',
      'whole_snapshot_binding_closed':False,'whole_D3_closed':False,'physical_native_refinement_complete':False,
      'residual':'Child block composition and pred/root/optional-level interleave before interval block, full registration/DFS/rebuild probe, entire17 helper/caller/graph/fresh keys/forest/loop/scheduler, wholeD3/domain/D1/D2/repair/totality/native/physical/cost.'}
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--write',action='store_true');args=p.parse_args()
    data=(json.dumps(products(),indent=2)+'\n').encode();path=F/'UF_RESTORE_PREFIX_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:assert path.read_bytes()==data
    print('Prior bindings preserved; literal tuple unpack and DFS-reference prefix bound.')
if __name__=='__main__':main()
