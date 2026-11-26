"""Bind literal two-row restore composition."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse,ast,hashlib,json,re
from pathlib import Path
import source_uf_child_restore_entry_binding as preceding
from lnf_formal_layout import formal_root
F = formal_root()
def sha(data):return hashlib.sha256(data).hexdigest()
def products():
    previous=(F/'UF_CHILD_RESTORE_ENTRY_SOURCE_BINDING.json').read_bytes()
    assert previous==(json.dumps(preceding.products(),indent=2)+'\n').encode(),'Previous binding differs'
    source=(F/'corrected/uf_rejection_v1/lnf_inc_unionfind.py').read_bytes()
    helper=next(n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef) and n.name=='_restore_uf_insertion')
    template="""(tree, ints, rev, snap, child_rows, interval_rows, lp, forest, links,
 parents, parent_values, types, type_values, counts, count_values, work, last_size) = saved
tsucc, tpred, roots, level, int_values, rev_values = snap
h.dfs_tree, h.dfs_int, h.dfs_revint = tree, ints, rev
for n, row in child_rows.items(): row[:] = tsucc[n]
tree.succ.clear(); tree.succ.update(child_rows)
tree.pred.clear(); tree.pred.update(tpred)
tree.root_succ[:] = roots
if level is not None: tree.level.clear(); tree.level.update(level)
for n, row in interval_rows.items(): row[:] = int_values[n]
ints.clear(); ints.update(interval_rows)
"""
    dump=lambda nodes:'\n'.join(ast.dump(n,include_attributes=False) for n in nodes)
    assert dump(helper.body[:13])==dump(ast.parse(template).body),'Prepared two-row sequence differs'
    module='SourceUfTwoRows';data=(F/'LNF/Reducible'/(module+'.lean')).read_bytes()
    roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^(?:structure|def|inductive|theorem)\s+(\w+)',data.decode(),re.M)]
    assert len(roots)==9
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding',
      'preceding_binding_sha256':sha(previous),'prepared_source_sha256':sha(source),
      'lean_module':module,'lean_module_sha256':sha(data),'proof_roots':roots,
      'two_row_sequence_ast_sha256':sha(dump(helper.body[:13]).encode()),
      'closed_clause':'sourceUfInsertionRestore_twoRows composes actual seventeen-field capture, UF operations, prefix, child slice/clear-update, pred/root/level and interval slice/clear-update. Final child and interval dictionaries equal BEFORE objects exactly (including ordered keys and row references); every original row referenced by either dictionary has its original array values. All intermediate registry, saved-object protection, receiver ownership and separation facts are derived.',
      'domain':'Finite normal source runs; ordinary BEFORE MaintainedBackendStorage, payload reads, native dictionary key completeness and row selections from actual captured subscript reads. Complete per-key outcomes quantify all old references, not only selected rows. Registration/DFS/rebuild probe phases are outside this theorem.',
      'whole_snapshot_binding_closed':False,'whole_D3_closed':False,'physical_native_refinement_complete':False,
      'residual':'Compose pred/root/level results and reverse clear/update with the two restored row families, then entire17 helper and actual caller. Registration/DFS/rebuild probe; graph/fresh keys/forest/loop/scheduler; wholeD3/domain/D1/D2/repair/totality/native/physical/cost.'}

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--write',action='store_true');args=p.parse_args()
    data=(json.dumps(products(),indent=2)+'\n').encode();path=F/'UF_TWO_ROWS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:assert path.read_bytes()==data
    print('Prior bindings preserved; literal two-row sequence and complete old-row outcomes bound.')
if __name__=='__main__':main()
