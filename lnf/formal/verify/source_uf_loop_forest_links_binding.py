"""Bind final original forest/item fields and helper receivers."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse,ast,hashlib,json,re
from pathlib import Path
import source_uf_loop_dfs_frames_binding as preceding
from lnf_formal_layout import formal_root
F = formal_root()
def sha(data):return hashlib.sha256(data).hexdigest()
def products():
    previous=(F/'UF_LOOP_DFS_FRAMES_SOURCE_BINDING.json').read_bytes()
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
rev.clear(); rev.update(rev_values)
h.lp = lp
lp.djs_forest.clear(); lp.djs_forest.update(forest)
for item, parent, rank in links: item.parent, item.rank = parent, rank
h.loopParent, h.looptype, h.loopcounts = parents, types, counts
parents.clear(); parents.update(parent_values)
types.clear(); types.update(type_values)
counts[:] = count_values
h.work, h.last_size = work, last_size
"""
    dump=lambda nodes:'\n'.join(ast.dump(n,include_attributes=False) for n in nodes)
    assert dump(helper.body)==dump(ast.parse(template).body),'Prepared forest/link sequence differs'
    snapshot=next(n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef) and n.name=='_snapshot_uf_insertion')
    snapshot_template="""tree, ints, rev = h.dfs_tree, h.dfs_int, h.dfs_revint
return (tree, ints, rev, _snapshot_dfs(tree, ints, rev),
 dict(tree.succ), dict(ints), h.lp, dict(h.lp.djs_forest),
 [(item, item.parent, item.rank) for item in h.lp.djs_forest.values()],
 h.loopParent, dict(h.loopParent), h.looptype, dict(h.looptype),
 h.loopcounts, list(h.loopcounts), h.work, h.last_size)
"""
    assert dump(snapshot.body)==dump(ast.parse(snapshot_template).body),'Prepared seventeen-field capture differs'
    modules=['SourceUfLoopForestLinks','SourceUfHelperReferences'];bindings=[];roots=[]
    for module in modules:
        data=(F/'LNF/Reducible'/(module+'.lean')).read_bytes()
        names=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^(?:structure|def|inductive|theorem)\s+(\w+)',data.decode(),re.M)]
        bindings.append({'lean_module':module,'lean_module_sha256':sha(data),'proof_roots':names});roots.extend(names)
    assert len(roots)==6
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding',
      'preceding_binding_sha256':sha(previous),'prepared_source_sha256':sha(source),
      'lean_modules':bindings,'proof_roots':roots,
      'complete_restore_sequence_ast_sha256':sha(dump(helper.body).encode()),
      'outer_capture_ast_sha256':sha(dump(snapshot.body).encode()),
      'closed_clause':'sourceUfInsertionRestore_loopForestLinks derives final original forest dictionary and native order, original h.lp and original parent/rank observations for every captured old forest item. Original loop-target aliases use already-proved loop rollback; other dictionary cases use native tail frames. Complete forest-key capture derives each old parent read, which supplies item attribute typing to sourceUfLoopRestore_parentRankFrame. sourceUfParent_readAttribute derives the native parent field from the actual DS parent read. sourceUfInsertionRestore_dfsReferences carries all three literal restored h.dfs_* references through actual DFS/forest/link/loop suffix; sourceUfInsertionRestore_forestReference binds final original lp.djs_forest. sourceUfDfsForestLoop_pointerFrame composes actual suffix transitions. No desired AFTER or unchanged-state oracle.',
      'domain':'Finite normal prepared capture, SourceUfOperationsRun probe and exact helper prefix/child/interleave/interval/reverse/forest/link/loop runs. Whole forest/items clause uses ordinary BEFORE maintained DFS storage/payload, lp typing, forest private72 role, existing original items, forest/child/interval key completeness and actual row selections. DFS references need only actual runs; forest reference additionally needs BEFORE lp attribute typing. Arbitrary registration/DFS/sweep/rebuild probe paths and shared rejection caller are not yet composed with this UF-operation probe domain.',
      'whole_snapshot_binding_closed':False,'whole_D3_closed':False,'physical_native_refinement_complete':False,
      'residual':'Next sourceUfCapture_restore_namedFieldFrame: preserve arbitrary excluded native fields, including Boolean use_depth and absent disabled level, from ordinary BEFORE tree attributes through actual complete runs. Then whole original UF item objects/attribute order; constructor and actual registration/DFS/sweep/rebuild probe/caller binding; graph membership/fresh-key rollback. UF_D3_CLOSURE_PATH.md records finite dependencies and all17 SourceOuterReads residuals. Whole D3/legal caller domain, D1/D2, accepted repair, totality/native/physical/cost remain separate.'}



def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--write',action='store_true');args=p.parse_args()
    data=(json.dumps(products(),indent=2)+'\n').encode();path=F/'UF_LOOP_FOREST_LINKS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:assert path.read_bytes()==data
    print('Prior bindings preserved; final forest/item fields and helper receiver clauses bound.')
if __name__=='__main__':main()
