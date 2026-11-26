"""One immutable-source AST replay of the checked five-vertex query fixture.
This is finite implementation evidence, not a general refinement proof.
Instrumentation observes queries and pops; original state/control stays intact.
"""
from pathlib import Path
from types import SimpleNamespace
import ast,hashlib,json
repo=Path(__file__).resolve().parents[3]
red=repo/'lnf/lnf_red.py'; dfs_file=repo/'dfs.py'
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def function_module(path,names):
 tree=ast.parse(path.read_text(encoding='utf-8'),filename=str(path))
 selected=[node for node in tree.body if isinstance(node,ast.FunctionDef) and node.name in names]
 assert {node.name for node in selected}==set(names)
 return ast.Module(body=selected,type_ignores=[])
queries=[]; labels={1:'u',2:'a',3:'c',4:'b',5:'z'}
def record_query(phase,head,seeds):
 queries.append({'phase':phase,'head':labels[head],'seeds':[labels[v] for v in sorted(seeds)],'pops':[],'body':[],'outcome':'seedless' if not seeds else 'pending'})
def record_pop(head,node):
 assert queries and queries[-1]['head']==labels[head]
 queries[-1]['pops'].append(labels[node])
class Observe(ast.NodeTransformer):
 def __init__(self): self.query_sites=0; self.pop_sites=0
 def add_query(self,body,phase,head):
  positions=[i for i,s in enumerate(body) if isinstance(s,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='b' for t in s.targets)]
  assert len(positions)==2
  event=ast.Expr(value=ast.Call(func=ast.Name(id='_record_query',ctx=ast.Load()),args=[ast.Constant(phase),ast.Name(id=head,ctx=ast.Load()),ast.Name(id='b',ctx=ast.Load())],keywords=[]))
  body.insert(positions[-1]+1,event); self.query_sites+=1
 def visit_For(self,node):
  self.generic_visit(node)
  if isinstance(node.target,ast.Name) and node.target.id=='m': self.add_query(node.body,'recompute','m')
  return node
 def visit_While(self,node):
  self.generic_visit(node)
  if any(isinstance(item,ast.Name) and item.id=='seen_heads' for item in ast.walk(node.test)): self.add_query(node.body,'walk','h2')
  return node
 def visit_Assign(self,node):
  if any(isinstance(t,ast.Name) and t.id=='v' for t in node.targets) and isinstance(node.value,ast.Call) and isinstance(node.value.func,ast.Attribute) and isinstance(node.value.func.value,ast.Name) and node.value.func.value.id=='worklist' and node.value.func.attr=='pop':
   self.pop_sites+=1
   event=ast.Expr(value=ast.Call(func=ast.Name(id='_record_pop',ctx=ast.Load()),args=[ast.Name(id='head',ctx=ast.Load()),ast.Name(id='v',ctx=ast.Load())],keywords=[]))
   return [node,event]
  return node
module=function_module(red,['_make_overlay','_rehang_repair']); observe=Observe(); module=observe.visit(module); ast.fix_missing_locations(module)
assert observe.query_sites==2 and observe.pop_sites==1
helpers={}; helper_ast=function_module(dfs_file,['do_isAncestor','do_isBackEdge','range_subsetof']);ast.fix_missing_locations(helper_ast)
exec(compile(helper_ast,str(dfs_file),'exec'),helpers)
namespace={'dfs':SimpleNamespace(**{k:v for k,v in helpers.items() if k!='__builtins__'}),'REDUCIBLE':1,'_record_query':record_query,'_record_pop':record_pop}
exec(compile(module,str(red),'exec'),namespace)
intervals={0:[0,11],1:[1,10],2:[2,9],3:[3,8],5:[4,7],4:[5,6]}
parents={1:0,2:1,3:2,5:3,4:5}; tree=SimpleNamespace(pred=parents)
pred={1:set(),2:{1},3:{2,4},4:{5},5:{3}}
headers={0:0,1:0,2:0,3:0,4:3,5:3}; types={node:(1 if node==3 else 0) for node in headers}
old_headers=dict(headers); old_types=dict(types)
overlay=namespace['_make_overlay'](pred,tree,intervals,headers)
collapse=overlay[4]
def observed_collapse(head,seeds):
 assert queries[-1]['head']==labels[head] and queries[-1]['outcome']=='pending'
 result=collapse(head,seeds)
 queries[-1]['outcome']='rejected' if result is None else 'collected'
 queries[-1]['body']=list(queries[-1]['pops']) if result is None else [labels[v] for v in sorted(result)]
 return result
observed=(overlay[0],overlay[1],overlay[2],overlay[3],observed_collapse)
demotions=namespace['_rehang_repair']({4},observed,pred,tree,intervals,headers,types)
assert demotions==[] and headers==old_headers and types==old_types
expected=[('b',[]),('c',['b','z']),('z',[]),('c',[]),('a',[]),('u',[])]
assert [(q['head'],q['body']) for q in queries]==expected
assert [q['outcome'] for q in queries]==['seedless','collected','seedless','seedless','seedless','seedless']
ids={name:node for node,name in labels.items()}
seed_degree=sum(len(pred[ids[q['head']]]) for q in queries)
body_degree=sum(len(pred[ids[node]]) for q in queries for node in q['body'])
assert seed_degree==7 and body_degree==2 and sum(q['head']=='c' for q in queries)==2
result={'evidence_kind':'single finite immutable-source AST replay; not universal refinement','source_sha256':{str(red.relative_to(repo)):sha(red),str(dfs_file.relative_to(repo)):sha(dfs_file)},
 'kernel_witness':'LNF.Reducible.repeatedQueryBodyRows_value / repeatedQueryBodies_not_header_function / repeatedQueryBodies_charges',
 'instrumented_query_sites':2,'instrumented_pop_sites':1,'original_helpers_used':['do_isAncestor','do_isBackEdge','range_subsetof'],
 'original_query_order_and_control_preserved':True,'queries':queries,'seed_degree':seed_degree,'body_degree':body_degree,'demotions':demotions,
 'committed_state_arrays_unchanged_before_commit':True,'same_header_distinct_bodies':True,'same_header_c_occurrences':2}
out=Path(__file__).with_suffix('.json');assert not out.exists(),out
out.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
print(json.dumps({'rows':expected,'seed_degree':seed_degree,'body_degree':body_degree,'same_c_header_two_distinct_body_rows':True,'source_arrays_unchanged':True,'evidence_file':str(out)},ensure_ascii=False))
