"""Bind DFS output retention through the literal UF forest/link suffix."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse,ast,hashlib,json,re
from pathlib import Path
import source_uf_forest_links_binding as preceding
from lnf_formal_layout import formal_root
F = formal_root()
def sha(data):return hashlib.sha256(data).hexdigest()
def products():
    previous=(F/'UF_FOREST_LINKS_SOURCE_BINDING.json').read_bytes()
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
"""
    dump=lambda nodes:'\n'.join(ast.dump(n,include_attributes=False) for n in nodes)
    assert dump(helper.body[:19])==dump(ast.parse(template).body),'Prepared forest/link sequence differs'
    snapshot=next(n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef) and n.name=='_snapshot_uf_insertion')
    snapshot_template="""tree, ints, rev = h.dfs_tree, h.dfs_int, h.dfs_revint
return (tree, ints, rev, _snapshot_dfs(tree, ints, rev),
 dict(tree.succ), dict(ints), h.lp, dict(h.lp.djs_forest),
 [(item, item.parent, item.rank) for item in h.lp.djs_forest.values()],
 h.loopParent, dict(h.loopParent), h.looptype, dict(h.looptype),
 h.loopcounts, list(h.loopcounts), h.work, h.last_size)
"""
    assert dump(snapshot.body)==dump(ast.parse(snapshot_template).body),'Prepared seventeen-field capture differs'
    modules=['SourceUfForestDfsFrames'];bindings=[];roots=[]
    for module in modules:
        data=(F/'LNF/Reducible'/(module+'.lean')).read_bytes()
        names=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^(?:structure|def|inductive|theorem)\s+(\w+)',data.decode(),re.M)]
        bindings.append({'lean_module':module,'lean_module_sha256':sha(data),'proof_roots':names});roots.extend(names)
    assert len(roots)==5
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding',
      'preceding_binding_sha256':sha(previous),'prepared_source_sha256':sha(source),
      'lean_modules':bindings,'proof_roots':roots,
      'forest_dfs_frames_sequence_ast_sha256':sha(dump(helper.body[:19]).encode()),
      'outer_capture_ast_sha256':sha(dump(snapshot.body).encode()),
      'closed_clause':'sourceUfInsertionRestore_forestLinks_dfsFrames derives exact retention of pred/root/enabled-level payloads, ordered reverse dictionary, both original child/interval dictionaries and every original referenced row through literal h.lp assignment, original forest clear/update and arbitrary saved-value parent/rank restore loop. Current forest/DFS receiver separation derives from ordinary BEFORE forest private72 and maintained DFS roles transported through actual capture/UF/prefix/row/interleave/reverse operations. Actual outer unpack and original forest field bind the receiver. Array and dictionary frames and named pointer frames follow actual writes; no desired AFTER or unchanged contents premise. Reuses sourceUfInsertionRestore_dfsFields and forestReceiver; existing forestLinks supplies complementary forest/item-parent-rank rollback.',
      'domain':'Finite normal exact source runs; ordinary BEFORE maintained DFS storage/payload, original lp attribute typing and original forest ownership private72 as assigned by the DSU constructor; captured row selections and native child/interval key completeness. Enabled level payload only; full disabled/depth mode remains open. Constructor-to-actual-caller domain binding is still required; no execution existence or termination theorem.',
      'whole_snapshot_binding_closed':False,'whole_D3_closed':False,'physical_native_refinement_complete':False,
      'residual':'Next sourceUfInsertionRestore_forestOuterMemory: derive parent/type/count copied payload and seventeen-tuple protection through actual capture/UF/DFS/forest/link suffix, using existing saved-values, private frames and ordinary original forest role. Then actual final loop dictionaries/counts/work/last_size helper steps, whole UF item objects, caller/depth-mode/disabled-level/wholeD3/domain/registration/DFS/rebuild/graph/fresh keys/D1/D2/repair/totality/native/physical/cost.'}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--write',action='store_true');args=p.parse_args()
    data=(json.dumps(products(),indent=2)+'\n').encode();path=F/'UF_FOREST_DFS_FRAMES_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:assert path.read_bytes()==data
    print('Prior bindings preserved; DFS contents retained through literal forest/link suffix.')
if __name__=='__main__':main()
