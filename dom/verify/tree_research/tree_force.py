import sys
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[3]))
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parent))
import dominators as D, graph
# vertices: r=1 a=2 m=3 f=4 e1=5 e2=6 c=7 g=8 y=9
r,a,m,f,e1,e2,c,g,y = 1,2,3,4,5,6,7,8,9
Gp = [(r,a),(a,m),(a,f),(f,e1),(f,e2),(m,e1),(m,e2),(e1,c),(e2,c),(r,g),(g,m),(a,y)] + [(y,v) for v in (a,m,c,e1,e2,f,g)]
edges = Gp + [(r,y)]
succ = {v:set() for v in range(1,10)}; pred = {v:set() for v in range(1,10)}
dom_tree, jsucc = D.init_dom(1)
for u,v in edges:
  succ[u].add(v); pred[v].add(u); D.inc_dom_sreedhar_gao_lee(succ, dom_tree, jsucc, u, v)
D.check_dom(1, succ, dom_tree, jsucc)
print('old idoms', {v: dom_tree.pred[v] for v in range(2,10)})
ORDER = [a, m, e1, e2, c, f, e1, e2, g, m, c, y]
def chain(u):
  s=[]
  while u: s.append(u); u = dom_tree.pred.get(u)
  return s
orig = D.do_dec_dom_sreedhar_gao_lee
def forced(succ, pred, dom_tree, jsucc, dfs_tree, dfs_int, le, x, yy, method):
  if x is not None and x != dom_tree.pred[yy]: jsucc[x].remove(yy)
  z = dom_tree.pred[yy]
  A = {w for w in {yy} | D.compute_idf(dom_tree, jsucc, [yy]) if dom_tree.level[w] == dom_tree.level[yy]}
  print('z', z, 'A', sorted(A))
  changes = set(A); pseudo, monitor, changed = {}, {}, set()
  for w in A:
    for p in pred[w]:
      if p in A and p != w: monitor.setdefault(p, set()).add(w)
  true = D.tarjan_doms(1, succ)
  order = list(ORDER)
  step = 0
  while changes:
    w = order.pop(0) if order and order[0] in changes else min(changes)
    if order and w != (ORDER[step] if step < len(ORDER) else None): pass
    changes.discard(w); step += 1
    dt = None
    for p in pred[w]:
      d = p
      if d in A and d not in changed: continue
      dt = d if dt is None else dom_tree.lca(dt, d)
    old = chain(w)
    if dt is not None and (dt != dom_tree.pred[w] or w not in changed):
      changed.add(w); moved = dt != dom_tree.pred[w]
      if moved: dom_tree.remove_edge(dom_tree.pred[w], w); dom_tree.add_edge(dt, w)
      for zz in (A if moved else (w,)):
        if not dom_tree.isAncestor(zz, w): continue
        if zz in monitor:
          changes |= {q for q in monitor[zz] if q not in changed or dom_tree.lca(dom_tree.pred[q], zz) not in {zz, dom_tree.pred[q]}}
    new = chain(w)
    mono = set(new) <= set(old) if w in changed and len(old) else None
    # RED check for all resolved
    reds = []
    for q in A & changed:
      ds = [p for p in pred[q] if not (p in A and p not in changed)]
      if not ds: continue
      com = set.intersection(*[set(chain(d)) for d in ds]); lca = next(u for u in chain(ds[0]) if u in com)
      if lca not in chain(dom_tree.pred[q]): reds.append(q)
    print('pop', w, 'par->', dom_tree.pred[w], 'chain', new, 'RED-violated', reds, 'changes', sorted(changes))
  for w in A:
    if dom_tree.pred[w] != true.pred[w]: print('WRONG idom', w, dom_tree.pred[w], 'true', true.pred[w])
D.do_dec_dom_sreedhar_gao_lee = forced
succ[r].remove(y); pred[y].remove(r)
D.dec_dom_sreedhar_gao_lee(succ, pred, dom_tree, jsucc, None, None, None, r, y, D.METHOD_TREE_SGL)
print('final', {v: dom_tree.pred[v] for v in range(2,10)})
