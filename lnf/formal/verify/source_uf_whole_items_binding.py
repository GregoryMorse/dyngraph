"""Bind depth-mode/absence and whole original native UF items."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse,ast,hashlib,json,re
from pathlib import Path
import source_uf_loop_forest_links_binding as preceding
from lnf_formal_layout import formal_root
F = formal_root()
def sha(data):return hashlib.sha256(data).hexdigest()
def products():
    previous=(F/'UF_LOOP_FOREST_LINKS_SOURCE_BINDING.json').read_bytes()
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
    modules=['SourceUfDepthMode','SourceUfItemOrder','SourceUfItemFrames','SourceUfWholeItems'];bindings=[];roots=[]
    for module in modules:
        data=(F/'LNF/Reducible'/(module+'.lean')).read_bytes()
        names=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^(?:structure|def|inductive|theorem)\s+(\w+)',data.decode(),re.M)]
        bindings.append({'lean_module':module,'lean_module_sha256':sha(data),'proof_roots':names});roots.extend(names)
    assert len(roots)==10
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding',
      'preceding_binding_sha256':sha(previous),'prepared_source_sha256':sha(source),
      'lean_modules':bindings,'proof_roots':roots,
      'complete_restore_sequence_ast_sha256':sha(dump(helper.body).encode()),
      'outer_capture_ast_sha256':sha(dump(snapshot.body).encode()),
      'closed_clause':'sourceUfCapture_restore_namedFieldFrame derives arbitrary excluded original field reads, including absence, through actual complete modeled helper path. Original succ pointer supplies attribute typing without a field-present oracle. sourceUfInsertionRestore_depthMode preserves true/false use_depth and original level absence. sourceUfOperations_itemShape and sourceUfRestoreValuesLoop_itemShape induct on actual UF and saved-link loops: writes overwrite present parent/rank, preserve native attribute order and field presence. sourceUfCapture_restore_itemFrame preserves original order and all other fields through complete helper; sourceUfLoopRestore_attributeOther proves literal tail heap-object frame. sourceUfInsertionRestore_wholeItems combines those frames with capture-derived parent/rank rollback to restore entire original native UF attribute object, including arbitrary other fields and order. sourceUfRank_readAttribute binds actual rank/native read. No desired AFTER or unchanged-state oracle.',
      'domain':'Finite normal prepared capture, SourceUfOperationsRun probe and exact helper prefix/child/interleave/interval/reverse/forest/link/loop runs. Named/depth frames need ordinary BEFORE succ pointer; depth specialization additionally original Boolean read. Whole item result retains ordinary BEFORE maintained DFS storage/payload, lp typing, forest private72 role, existing items, forest/child/interval key completeness and actual row selections; each observed original item is an attribute object distinct from self. Parent/rank presence derives actual complete capture, not an AFTER premise. BEFORE item/self separation and full constructor/caller representation are not yet specialized. Registration/DFS/sweep/rebuild probes and shared rejection caller remain uncomposed.',
      'whole_snapshot_binding_closed':False,'whole_D3_closed':False,'physical_native_refinement_complete':False,
      'residual':'Next sourceOfflineDsuItemRun_existingFrame: actual fresh allocation and three literal item constructor writes preserve every originally defined native object, then compose makeSet forest insertion for registration saved-memory protection. Continue actual constructor/registration/DFS/sweep/rebuild/shared rejection caller and graph/fresh-key rollback. Whole D3/all17 legal caller domain, D1/D2, accepted repair, totality/native/physical/cost remain separate.'}



def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--write',action='store_true');args=p.parse_args()
    data=(json.dumps(products(),indent=2)+'\n').encode();path=F/'UF_WHOLE_ITEMS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:assert path.read_bytes()==data
    print('Prior bindings preserved; depth-mode/absence and whole native UF item clauses bound.')
if __name__=='__main__':main()
