from pathlib import Path
import ast,copy,hashlib,json,sys,types

# Replay only the unchanged source functions used by the finite Lean witness.
# This is finite source evidence, not a replacement for kernel verification.
repo=Path(__file__).resolve().parents[3]
def digest(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def selected_functions(path,names,namespace):
 text=path.read_text(encoding='utf-8'); tree=ast.parse(text)
 selected=[copy.deepcopy(node) for node in tree.body if isinstance(node,ast.FunctionDef) and node.name in names]
 assert {node.name for node in selected}==set(names)
 exec(compile(ast.Module(body=selected,type_ignores=[]),str(path),'exec'),namespace)
 return {node.name:{'line':node.lineno,'end_line':node.end_lineno} for node in selected}

common=repo/'lnf/lnf_common.py'
tree=ast.parse(common.read_text(encoding='utf-8'))
constants=[copy.deepcopy(node) for node in tree.body if isinstance(node,ast.Assign) and
 any(isinstance(target,ast.Tuple) and {name.id for name in target.elts if isinstance(name,ast.Name)}==
 {'NONHEADER','REDUCIBLE','IRREDUCIBLE','SELF'} for target in node.targets)]
assert len(constants)==1
namespace={}
exec(compile(ast.Module(body=constants,type_ignores=[]),str(common),'exec'),namespace)

dfs_path=repo/'dfs.py'; dfs_namespace={}
dfs_functions=selected_functions(dfs_path,{'range_subsetof','do_isAncestor','do_isBackEdge'},dfs_namespace)
namespace['dfs']=types.SimpleNamespace(**{name:dfs_namespace[name] for name in dfs_functions})
red_path=repo/'lnf/lnf_red.py'
red_functions=selected_functions(red_path,{'_make_overlay','_rehang_repair','_commit_overlay'},namespace)

calls=[]
class CountedPredecessors(dict):
 def __getitem__(self,target):
  frame=sys._getframe(1); values=super().__getitem__(target)
  calls.append({'target':target,'degree':len(values),'caller':frame.f_code.co_name,'line':frame.f_lineno})
  return values

# u=1,a=2,c=3,b=4,z=5, virtual root=0.
pred=CountedPredecessors({1:set(),2:{1},3:{2,4},4:{5},5:{3}})
tree=types.SimpleNamespace(pred={0:None,1:0,2:1,3:2,4:5,5:3},virtual_root=0)
intervals={0:(0,11),1:(1,10),2:(2,9),3:(3,8),4:(5,6),5:(4,7)}
headers={0:0,1:0,2:0,3:0,4:3,5:3}
looptypes={node:namespace['NONHEADER'] for node in headers}; looptypes[3]=namespace['REDUCIBLE']
counts=[0,1,0]
original_headers=dict(headers); original_types=dict(looptypes)
overlay=namespace['_make_overlay'](pred,tree,intervals,headers)
demotions=namespace['_rehang_repair']({4},overlay,pred,tree,intervals,headers,looptypes)
assert demotions==[]
seed_calls=[call for call in calls if call['caller']=='_rehang_repair']
assert [call['target'] for call in seed_calls]==[4,3,5,3,2,1]
assert [call['degree'] for call in seed_calls]==[1,2,1,2,1,0]
assert sum(call['degree'] for call in seed_calls)==7
assert headers==original_headers and looptypes==original_types
namespace['_commit_overlay'](overlay,demotions,pred,counts,headers,looptypes)
assert headers==original_headers and looptypes==original_types and counts==[0,1,0]
assert sum(len(values) for values in pred.values())==5
result={
 'scope':'Single exact finite replay of unchanged source factory, repair and commit; full physical/Python refinement remains unfinished.',
 'vertex_mapping':{'u':1,'a':2,'c':3,'b':4,'z':5,'virtual_root':0},
 'old_edges':[[1,2],[2,3],[3,4],[3,5],[5,4],[4,3]],
 'current_edges':[[source,target] for target,values in pred.items() for source in sorted(values)],
 'deleted_tree_edge':[3,4],'old_tree_parents':{'0':None,'1':0,'2':1,'3':2,'4':3,'5':3},
 'current_tree_parents':tree.pred,'current_intervals':intervals,'moved':[4],
 'initial_headers':original_headers,'initial_types':original_types,'actual_demotions':demotions,
 'final_headers':headers,'final_types':looptypes,'final_counts':counts,
 'all_predecessor_reads':calls,'seed_scan_calls':seed_calls,
 'n':5,'m':5,'candidate_sequence':[4,3,5,3,2,1],'candidate_count':6,'seed_degree_total':7,
 'candidate_count_bound_n_false':True,'seed_degree_bound_m_false':True,
 'matches_kernel_candidate_and_degree_results':True,
 'functions':{'dfs':dfs_functions,'reducible':red_functions},
 'source_sha256':{str(path.relative_to(repo)).replace('\\','/'):digest(path) for path in [dfs_path,red_path,common]},
 'lean_source_sha256':{name:digest(repo/'lnf/formal'/name) for name in
  ['LNF/ParentDepth.lean','LNF/Reducible/DepthCosts.lean','LNF/Reducible/SeedScanCostWitnessData.lean','LNF/Reducible/SeedScanCostWitness.lean']}
}
target=Path(__file__).with_suffix('.json')
assert not target.exists(),target
target.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
print('Finite unchanged-source replay matched Lean: K=[b,c,z,c,a,u], |K|=6>n=5, seed degree=7>m=5; accepted repair/commit preserved the correct forest.')
