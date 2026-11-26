import sys, random, collections
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[3]))
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parent))
from tree_mc import instance_from_edges
V = collections.Counter(); EX = {}
def check(I, cap=100000):
  A, old, pred, pseudo, monitor, true, succ = I['A'], I['old'], I['pred'], I['pseudo'], I['monitor'], I['true'], I['succ']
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
      if p not in old and p != I['r']: continue
      d = p if p not in pseudo or pseudo[p] in changed else pseudo[p]
      if d in A and d not in changed: continue
      out.append(d)
    return out
  def tgt(par, changed, w):
    dt = None
    for d in ds_of(par, changed, w):
      dt = d if dt is None else lca(par, dt, d)
    return dt
  tdom = {}
  for v in list(old) + [I['r']]:
    s = []; u = v
    while u is not None: s.append(u); u = true.get(u)
    tdom[v] = set(s)
  def step(state, w):
    par, changed, changes, H = dict(state[0]), set(state[1]), set(state[2]), dict(state[3])
    changes.discard(w); dt = tgt(par, changed, w); moved = False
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
        if not new <= H[w]: V['S2_fail'] += 1
        elif moved and new == H[w]: V['S2_strict_fail'] += 1
      H[w] = new
    return (tuple(sorted(par.items())), frozenset(changed), frozenset(changes), tuple(sorted(H.items(), key=lambda kv: kv[0])))
  init = (tuple(sorted((a, old[a]) for a in A)), frozenset(), frozenset(A), ())
  seen = {init}; todo = [init]; nst = 0
  while todo:
    s = todo.pop(); nst += 1
    par, ch, wl, H = dict(s[0]), s[1], s[2], dict(s[3])
    V['states'] += 1
    resolved = set(H)
    for a in resolved:
      ca = chain(par, a)
      if not set(ca) <= H[a]: V['S1_fail'] += 1
      t = tgt(par, ch, a)
      Fo = {a} | set(chain(par, t))
      if not Fo <= H[a]: V['S1psi_fail'] += 1
      if not tdom[a] <= set(ca): V['K3_fail'] += 1
      if t != par[a] and a not in wl: V['unstable_unlisted'] += 1
      if t in [x for x in A] and a in chain(par, t): V['NC_fail'] += 1
      internal = any(b != a and b in resolved and a in chain(par, b) for b in A)
      if internal:
        if not Fo <= set(ca): V['R1_fail'] += 1; EX.setdefault('R1', (s, a))
        else: V['R1_ok'] += 1
    if not wl:
      if any(a not in resolved or par[a] != true[a] for a in A): V['WRONG'] += 1
    for w in sorted(wl):
      t = step(s, w)
      if t not in seen:
        seen.add(t); todo.append(t)
      if len(seen) > cap: V['CAP'] += 1; return
if __name__ == '__main__':
  from tree_mc_run import hub, rnd
  mode, n, k, extra = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
  for s in range(n):
    rng = random.Random(s); random.seed(s)
    Vs, E, r, (x, y) = hub(k, extra, rng) if mode == 'hub' else rnd(k, rng)
    I = instance_from_edges(Vs, E, r, x, y)
    if I is None or len(I['A']) < 3: continue
    V['instances'] += 1
    check(I)
  print(mode, dict(V))
  for k2, v in EX.items(): print(k2, v)
