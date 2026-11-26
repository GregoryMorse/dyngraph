from pathlib import Path
import sys,json,hashlib
F=Path(__file__).resolve().parent.parent; R=F.parent.parent; sys.path[:0]=[str(R/'lnf'),str(R)]
from lnf_inc_unionfind import UFHybridLNF
h=UFHybridLNF(1,rebuild_factor=1000000)
for v in [4,2,3,5]: h.add_node(v)
steps=[]
for x,y in [(1,4),(4,2),(2,3),(1,5),(5,2),(1,2)]:
 accepted=h.insert_edge(x,y,irreducible_is_error=False); assert accepted; steps.append({'edge':[x,y],'accepted':accepted,'parents':dict(h.dfs_tree.pred)})
def observe():
 return {'succ':{str(k):sorted(v) for k,v in h.succ.items()},'pred':{str(k):sorted(v) for k,v in h.pred.items()},'tree_parents':{str(k):v for k,v in h.dfs_tree.pred.items()},'tree_children':{str(k):list(v) for k,v in h.dfs_tree.succ.items()},'root_children':list(h.dfs_tree.root_succ),'intervals':{str(k):list(v) for k,v in h.dfs_int.items()},'reverse':{str(k):v for k,v in h.dfs_revint.items()},'loop_parents':{str(k):v for k,v in h.loopParent.items()}}
before=observe(); old_tree_id=id(h.dfs_tree)
result=h.insert_edge(3,5,irreducible_is_error=False)
after=observe(); differences={k:{'before':before[k],'after':after[k]} for k in before if before[k]!=after[k]}
value={'schema_version':1,'claim_id':'red:inline:snapshot_binding','scope':'One finite actual-source rejection replay; not a universal proof and not yet kernel-verified','python':sys.version,'source_sha256':{n:hashlib.sha256((R/n).read_bytes()).hexdigest() for n in ['dfs.py','graph.py','lnf/lnf_inc_unionfind.py']},'root':1,'registered_nodes':[4,2,3,5],'rebuild_factor':1000000,'accepted_prefix':steps,'rejected_candidate':[3,5],'actual_return':result,'tree_object_identity_preserved':id(h.dfs_tree)==old_tree_id,'graph_values_preserved':before['succ']==after['succ'] and before['pred']==after['pred'],'dfs_values_preserved':all(before[k]==after[k] for k in ['tree_parents','tree_children','root_children','intervals','reverse']),'differences':differences,'before':before,'after':after}
(F/'.lake/lnf_checkin_20261009_uf_rejection_witness.json').write_text(json.dumps(value,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:v for k,v in value.items() if k not in ['before','after','accepted_prefix','differences']},indent=2)); print('DIFFERENT_FIELDS',list(differences)); print('PARENT_2',before['tree_parents'].get('2'),'->',after['tree_parents'].get('2'))
