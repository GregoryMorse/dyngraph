"""Bind alias-aware loop dictionary rollback and final helper references."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse,ast,hashlib,json,re
from pathlib import Path
import source_uf_loop_counts_binding as preceding
from lnf_formal_layout import formal_root
F = formal_root()
def sha(data):return hashlib.sha256(data).hexdigest()
def products():
    previous=(F/'UF_LOOP_COUNTS_SOURCE_BINDING.json').read_bytes()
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
    modules=['SourceUfLoopDictionaries','SourceUfLoopReferences'];bindings=[];roots=[]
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
      'closed_clause':'sourceUfInsertionCapture_loopDictionariesFresh derives original BEFORE absence of both saved loop dictionary addresses from actual fresh allocation and existing-object capture frames. sourceUfInsertionRestore_loopDictionaries derives exact final original loopParent/looptype dictionary contents and native order through full actual capture/UF/DFS/forest/link/loop runs, binding actual outer locals9-12. Saved-copy/original-target separation is derived, and original target alias is permitted: ordinary BEFORE native dictionary reads imply equal payload and order. sourceUfCapture_operations_restoreLoop_references derives all three final original loopParent/looptype/loopcounts pointers from capture, actual probe unpack and final helper run. sourceUfLoopRestore_pointerFrame preserves other pointer observations through actual literal writes/dictionary restores/count slice even if observed receiver aliases self. No desired AFTER, protected saved input or current-receiver separation oracle.',
      'domain':'Finite normal exact capture/UF/prefix/child/interleave/interval/reverse/forest/link/final-loop source runs; ordinary BEFORE maintained DFS storage/payload, original lp attribute typing and forest private72 representation role; captured row selections. No extra BEFORE loop-target nonalias premise, native key-completeness or existing-item premise for loop dictionary rollback. Reference binding only needs actual capture, operations, probe unpack and final loop run. Exact caller/constructor representation, execution existence and termination remain open.',
      'whole_snapshot_binding_closed':False,'whole_D3_closed':False,'physical_native_refinement_complete':False,
      'residual':'Next sourceUfInsertionRestore_loopDfsFrames: retain established DFS, forest/item-parent-rank and helper outputs through final loop tail. For dictionary aliases use proved final original loop contents plus BEFORE object equality; otherwise actual address frames. For array alias with counts use final original counts and BEFORE object equality; otherwise literal slice-other/container frames. Bind pred/root/enabled-level receivers from actual named field history. Then all named helper references/whole UF items and exact caller/domain/depth-mode/disabled-level/wholeD3/registration/DFS/rebuild/graph/fresh keys/D1/D2/repair/totality/native/physical/cost review.'}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--write',action='store_true');args=p.parse_args()
    data=(json.dumps(products(),indent=2)+'\n').encode();path=F/'UF_LOOP_DICTIONARIES_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:assert path.read_bytes()==data
    print('Prior bindings preserved; alias-aware loop dictionaries and final references bound.')
if __name__=='__main__':main()
