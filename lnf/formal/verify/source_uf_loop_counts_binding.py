"""Bind actual final loop-reference/dictionary/count/scheduler restore statements."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse,ast,hashlib,json,re
from pathlib import Path
import source_uf_forest_outer_memory_binding as preceding
from lnf_formal_layout import formal_root
F = formal_root()
def sha(data):return hashlib.sha256(data).hexdigest()
def products():
    previous=(F/'UF_FOREST_OUTER_MEMORY_SOURCE_BINDING.json').read_bytes()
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
    modules=['SourceUfLoopCounts'];bindings=[];roots=[]
    for module in modules:
        data=(F/'LNF/Reducible'/(module+'.lean')).read_bytes()
        names=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^(?:structure|def|inductive|theorem)\s+(\w+)',data.decode(),re.M)]
        bindings.append({'lean_module':module,'lean_module_sha256':sha(data),'proof_roots':names});roots.extend(names)
    assert len(roots)==3
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding',
      'preceding_binding_sha256':sha(previous),'prepared_source_sha256':sha(source),
      'lean_modules':bindings,'proof_roots':roots,
      'complete_restore_sequence_ast_sha256':sha(dump(helper.body).encode()),
      'outer_capture_ast_sha256':sha(dump(snapshot.body).encode()),
      'closed_clause':'SourceUfLoopRestoreRun binds actual outer locals9-16, three loop-reference attribute assignments, both literal loop dictionary clear/update transitions, count slice and work/last_size assignments. sourceUfInsertionRestore_loopCountsAndSchedule derives original count array contents and captured work/last_size at final exit from the complete actual capture/UF/DFS/forest/link/loop sequence. Actual probe tuple unpack derives all outer local values. Capture-derived count copy remains protected by native array frames through reference writes and both dictionaries; actual slice establishes count payload, literal scalar writes establish scheduler values. No protected saved-input, desired AFTER or unchanged before-tail contents premise.',
      'domain':'Finite normal exact capture and UF/prefix/child/interleave/interval/reverse/forest/link/final-loop source runs; ordinary BEFORE maintained DFS storage/payload, original lp attribute typing and forest private72 role; captured child/interval selections. Key-completeness and existing-old-item premises are not required for this count/scheduler bridge. Whole caller and constructor representation/domain binding remain open; source model includes actual dictionary transitions but their original payload equality is not yet certified here.',
      'whole_snapshot_binding_closed':False,'whole_D3_closed':False,'physical_native_refinement_complete':False,
      'residual':'Next sourceUfInsertionRestore_loopDictionaries: derive every saved-copy/original-target separation from actual fresh capture, restore both loop dictionaries with literal clear/update, account for any original-target alias using ordinary BEFORE payload equality. Retain all established DFS/forest/link/helper outputs through final tail, then whole UF item objects and exact caller/domain/depth-mode/disabled-level/wholeD3/registration/DFS/rebuild/graph/fresh keys/D1/D2/repair/totality/native/physical/cost review.'}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--write',action='store_true');args=p.parse_args()
    data=(json.dumps(products(),indent=2)+'\n').encode();path=F/'UF_LOOP_COUNTS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:assert path.read_bytes()==data
    print('Prior bindings preserved; full literal helper and final count/scheduler outcomes bound.')
if __name__=='__main__':main()
