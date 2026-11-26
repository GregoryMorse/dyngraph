import sys, random, collections
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[3]))
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parent))
from tree_mc import instance_from_edges
V = collections.Counter(); EX = {}
def check(I, cap=150000):
  A, old, pred, pseudo, monitor, true = I['A'], I['old'], I['pred'], I['pseudo'], I['monitor'], I['true']
  Al = sorted(A)
  def parent(par, u): return par[u] if u in A else old[u]
  def chain(par, u):
    s = []
    while u is not None:
      s.append(u); u = parent(par, u)
    return s
  def lca(par, a, b):
    sb = set(chain(par, b))
    for u in chain(par, a):
      if u in sb: return u
  def ds_of(par, changed, w):
    out = []
    for p in pred[w]:
      d = p if p not in pseudo or pseudo[p] in changed else pseudo[p]
      if d in A and d not in changed: continue
      out.append(d)
    return out
  def tgt(par, changed, w):
    dt = None
    for d in ds_of(par, changed, w):
      dt = d if dt is None else lca(par, dt, d)
    return dt
  def step(state, w):
    par, changed, changes, H = dict(state[0]), set(state[1]), set(state[2]), dict(state[3])
    changes.discard(w); dt = tgt(par, changed, w)
    if dt is not None and (dt != par[w] or w not in changed):
      changed.add(w); moved = dt != par[w]
      if moved: par[w] = dt
      for zz in (Al if moved else [w]):
        if w not in chain(par, zz): continue
        if zz in monitor:
          changes |= {q for q in monitor[zz] if q not in changed or lca(par, par[q], zz) not in {zz, par[q]}}
    if dt is not None:
      new = frozenset(chain(par, w))
      if w in H:
        if not new <= H[w]: V['S2_fail'] += 1; EX.setdefault('S2', (state, w))
        elif new == H[w] and dt != dict(state[0])[w]: V['S2_moved_eq'] += 1
      H[w] = new
    return (tuple(sorted(par.items())), frozenset(changed), frozenset(changes), tuple(sorted(H.items(), key=lambda kv: kv[0])))
  init = (tuple(sorted((a, old[a]) for a in A)), frozenset(), frozenset(A), ())
  seen = {init}; todo = [init]
  while todo:
    s = todo.pop()
    par, ch, wl, H = dict(s[0]), s[1], s[2], dict(s[3])
    V['states'] += 1
    for a in H:
      if not set(chain(par, a)) <= H[a]: V['S1_fail'] += 1; EX.setdefault('S1', (s, a))
      t = tgt(par, ch, a)
      if not ({a} | set(chain(par, t))) <= H[a]: V['S1psi_fail'] += 1; EX.setdefault('S1psi', (s, a))
    for w in sorted(wl):
      t = step(s, w)
      if t not in seen:
        seen.add(t); todo.append(t)
      if len(seen) > cap: V['CAP'] += 1; return
if __name__ == '__main__':
  from tree_deep import motif
  for k in (2, 3):
    for j in range(1, k + 1):
      for s in range(25):
        rng = random.Random(s)
        Vs, E = motif(k, j, rng.randint(0, 2) if s else 0, rng)
        I = instance_from_edges(Vs, E, 1, 1, 2)
        if I is None: continue
        V['instances'] += 1
        check(I)
  print(dict(V))
  for k, v in EX.items(): print(k, v)
