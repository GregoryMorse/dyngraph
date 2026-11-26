"""Bind final-tail DFS container and auxiliary receiver preservation."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse,ast,hashlib,json,re
from pathlib import Path
import source_uf_loop_dictionaries_binding as preceding
from lnf_formal_layout import formal_root
F = formal_root()
def sha(data):return hashlib.sha256(data).hexdigest()
def products():
    previous=(F/'UF_LOOP_DICTIONARIES_SOURCE_BINDING.json').read_bytes()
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
    modules=['SourceUfLoopFrames','SourceUfLoopDfsContainers','SourceUfLoopDfsFrames'];bindings=[];roots=[]
    for module in modules:
        data=(F/'LNF/Reducible'/(module+'.lean')).read_bytes()
        names=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^(?:structure|def|inductive|theorem)\s+(\w+)',data.decode(),re.M)]
        bindings.append({'lean_module':module,'lean_module_sha256':sha(data),'proof_roots':names});roots.extend(names)
    assert len(roots)==7
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding',
      'preceding_binding_sha256':sha(previous),'prepared_source_sha256':sha(source),
      'lean_modules':bindings,'proof_roots':roots,
      'complete_restore_sequence_ast_sha256':sha(dump(helper.body).encode()),
      'outer_capture_ast_sha256':sha(dump(snapshot.body).encode()),
      'closed_clause':'sourceUfInsertionRestore_loopDfsContainers derives final original child and interval dictionaries with native key order, every captured old child/interval row object, and reverse dictionary through actual full helper runs. sourceUfInsertionRestore_loopDfsFrames derives original pred/root/enabled-level receiver identity and saved contents. sourceUfCapture_restore_pointerFrame composes actual capture existing-object frames, UF/prefix named-field histories, DFS attribute frames, forest/link and final-loop pointer frames. Native final-tail named-field, dictionary, array and attribute-type frames are proved. Aliases with original loop dictionaries/count array use their already-proved original rollback and ordinary BEFORE native object reads; other cases use literal native frames. No desired AFTER result or receiver-separation oracle is assumed.',
      'domain':'Finite normal exact capture/UF/prefix/child/interleave/interval/reverse/forest/link/final-loop runs; ordinary BEFORE maintained DFS storage/payload, original lp attribute typing, forest private72 representation role, child/interval key completeness and captured row selections. The generic pointer history only needs actual runs, an ordinary BEFORE pointer read and exclusion of the literal written names; it permits observed receiver/self alias. No original loop-target nonalias premise. Constructor/actual caller representation and execution existence/termination remain open.',
      'whole_snapshot_binding_closed':False,'whole_D3_closed':False,'physical_native_refinement_complete':False,
      'residual':'Next sourceUfInsertionRestore_loopForestLinks: retain original forest dictionary, h.lp and every captured old item parent/rank through actual final tail. Use original loop-dictionary rollback for forest aliases, native dictionary frames otherwise; derive item attribute typing from actual restored parent read and use named-field frames for parent/rank. Then whole UF item objects, all named helper references, exact caller/domain/depth-mode/disabled-level/wholeD3/registration/DFS/rebuild/graph/fresh keys/D1/D2/repair/totality/native/physical/cost review.'}



def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--write',action='store_true');args=p.parse_args()
    data=(json.dumps(products(),indent=2)+'\n').encode();path=F/'UF_LOOP_DFS_FRAMES_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:assert path.read_bytes()==data
    print('Prior bindings preserved; final-tail DFS container and auxiliary receiver clauses bound.')
if __name__=='__main__':main()
