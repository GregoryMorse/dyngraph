"""Bind captured helper inputs through the literal UF/DFS/forest/link sequence."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse,ast,hashlib,json,re
from pathlib import Path
import source_uf_forest_dfs_frames_binding as preceding
from lnf_formal_layout import formal_root
F = formal_root()
def sha(data):return hashlib.sha256(data).hexdigest()
def products():
    previous=(F/'UF_FOREST_DFS_FRAMES_SOURCE_BINDING.json').read_bytes()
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
    modules=['SourceUfForestOuterMemory'];bindings=[];roots=[]
    for module in modules:
        data=(F/'LNF/Reducible'/(module+'.lean')).read_bytes()
        names=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^(?:structure|def|inductive|theorem)\s+(\w+)',data.decode(),re.M)]
        bindings.append({'lean_module':module,'lean_module_sha256':sha(data),'proof_roots':names});roots.extend(names)
    assert len(roots)==4
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding',
      'preceding_binding_sha256':sha(previous),'prepared_source_sha256':sha(source),
      'lean_modules':bindings,'proof_roots':roots,
      'forest_outer_memory_sequence_ast_sha256':sha(dump(helper.body[:19]).encode()),
      'outer_capture_ast_sha256':sha(dump(snapshot.body).encode()),
      'closed_clause':'sourceUfInsertionRestore_forestOuterMemory derives original captured parentValues/typeValues ordered dictionaries, countValues array and literal seventeen-value outer tuple at actual forest/link exit, together with all outer saved-container and link-row owners. sourceUfInsertionRestore_dfsPrivateFrame derives the complete DFS tail private frame and current owner transport. sourceUfRestoreValuesLoop_owners and sourceUfForestSuffix_owners follow actual parent/rank attribute writes. Original forest private72 and actual capture-derived saved private30 roles distinguish forest clear/update from saved dictionaries; actual array/container frames protect count copy/tuple. No protected saved-input, desired AFTER or unchanged receiver premise.',
      'domain':'Finite normal exact capture and UF/prefix/child/interleave/interval/reverse/forest/link source runs; ordinary BEFORE maintained DFS storage/payload, original lp attribute typing and forest ownership private72; captured child/interval selections. No native key-completeness or existing-old-item premise is needed for this saved-input bridge. Original constructor-to-actual-caller representation binding remains open; no execution existence/termination theorem.',
      'whole_snapshot_binding_closed':False,'whole_D3_closed':False,'physical_native_refinement_complete':False,
      'residual':'Next sourceUfInsertionRestore_loopFields: bind actual last helper steps to outer locals9-16, restore original loop dictionaries/count contents and work/last_size; derive saved-copy separation from actual fresh capture. Compose with all established DFS and forest/link outputs, then whole UF item objects and exact caller/domain/depth-mode/disabled-level/wholeD3/registration/DFS/rebuild/graph/fresh keys/D1/D2/repair/totality/native/physical/cost review.'}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--write',action='store_true');args=p.parse_args()
    data=(json.dumps(products(),indent=2)+'\n').encode();path=F/'UF_FOREST_OUTER_MEMORY_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:assert path.read_bytes()==data
    print('Prior bindings preserved; helper copies and tuple retained through literal forest/link suffix.')
if __name__=='__main__':main()
