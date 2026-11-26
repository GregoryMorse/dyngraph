import sys, random, collections
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[3]))
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parent))
import dominators as D
sys.setrecursionlimit(100000)
STATS = collections.Counter()
def instance_from_edges(V, E, r, delx, dely):
  succ = {v: set() for v in V}; pred = {v: set() for v in V}
  dt, js = D.init_dom(r)
  for a, b in E:
    succ[a].add(b); pred[b].add(a); D.inc_dom_sreedhar_gao_lee(succ, dt, js, a, b)
  if any(dt.pred.get(v) is None for v in V if v != r): return None
  succ[delx].discard(dely); pred[dely].discard(delx)
  true = D.tarjan_doms(r, succ)
  if dely not in true.pred: return None
  if delx != dt.pred[dely]: js[delx].discard(dely)
  z = dt.pred[dely]
  if z is None: return None
  A = frozenset(w for w in {dely} | D.compute_idf(dt, js, [dely]) if dt.level[w] == dt.level[dely])
  old = dict(dt.pred)
  pseudo = {}
  def calc(a, pd):
    nx = a if a in A else pd
    for b in dt.succ[a]: calc(b, nx)
    if pd is not None: pseudo[a] = pd
  calc(z, None)
  monitor = {}
  for w in A:
    for p in pred[w]:
      q = pseudo.get(p, p)
      if q != w and q in A: monitor.setdefault(q, set()).add(w)
  return dict(succ=succ, pred=pred, old=old, A=A, z=z, pseudo=pseudo, monitor=monitor, true=dict(true.pred), r=r)
def explore(I, cap_states=400000):
  A, old, pred, pseudo, monitor = I['A'], I['old'], I['pred'], I['pseudo'], I['monitor']
  Al = sorted(A)
  def parent(par, u): return par[u] if u in A else old[u]
  def chain(par, u):
    s = []
    while u is not None:
      s.append(u); u = parent(par, u)
      if len(s) > 10000: return None
    return s
  def lca(par, a, b):
    ca = chain(par, a); sb = set(chain(par, b))
    for u in ca:
      if u in sb: return u
  def step(state, w):
    par, changed, changes = dict(state[0]), set(state[1]), set(state[2])
    changes.discard(w); dt = None
    for p in pred[w]:
      d = p if p not in pseudo or pseudo[p] in changed else pseudo[p]
      if d in A and d not in changed: continue
      dt = d if dt is None else lca(par, dt, d)
    if dt is not None and (dt != par[w] or w not in changed):
      changed.add(w); moved = dt != par[w]
      if moved:
        par[w] = dt
        if chain(par, w) is None: return 'CYCLE'
      def isanc(zz, ww):  # ww ancestor-or-self of zz
        return ww in chain(par, zz)
      for zz in (Al if moved else [w]):
        if not isanc(zz, w): continue
        if zz in monitor:
          changes |= {q for q in monitor[zz] if q not in changed or lca(par, par[q], zz) not in {zz, par[q]}}
    return (tuple(sorted(par.items())), frozenset(changed), frozenset(changes))
  init = (tuple(sorted((a, old[a]) for a in A)), frozenset(), frozenset(A))
  # iterative DFS with colors for cycle detection and longest path
  color = {}; longest = {}
  stack = [(init, None)]
  order = []
  succs = {}
  while stack:
    s, it = stack.pop()
    if it is None:
      if s in color: continue
      color[s] = 1
      if len(color) > cap_states: return 'CAP'
      nxt = []
      for w in sorted(s[2]):
        t = step(s, w)
        if t == 'CYCLE': return 'PTRCYCLE'
        nxt.append(t)
      succs[s] = nxt
      stack.append((s, 'post'))
      for t in nxt:
        if color.get(t) == 1: return 'STATECYCLE'
        if t not in color: stack.append((t, None))
    else:
      color[s] = 2
      if not succs[s]:
        par = dict(s[0])
        ok = all(par[a] == I['true'][a] for a in A if s[1] and a in s[1]) and all(a in s[1] or True for a in A)
        wrong = [a for a in A if (par[a] if a in s[1] else None) != I['true'].get(a) and a in s[1]]
        unres = [a for a in A if a not in s[1]]
        if wrong or unres: STATS['WRONG_TERMINAL'] += 1
        longest[s] = 0
      else:
        longest[s] = 1 + max(longest[t] for t in succs[s])
  return longest[init], len(color), len(A)
def hand():
  r,a,m,f,e1,e2,c,g,y = 1,2,3,4,5,6,7,8,9
  E = [(r,a),(a,m),(a,f),(f,e1),(f,e2),(m,e1),(m,e2),(e1,c),(e2,c),(r,g),(g,m),(a,y)] + [(y,v) for v in (a,m,c,e1,e2,f,g)] + [(r,y)]
  return instance_from_edges(range(1,10), E, 1, r, y)
if __name__ == '__main__':
  I = hand(); print('hand instance:', explore(I), dict(STATS))
