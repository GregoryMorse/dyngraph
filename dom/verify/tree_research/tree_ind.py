# Inductiveness check: phase-2 (all affected resolved) states = all acyclic par assignments.
import sys, random, collections, itertools
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[3]))
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parent))
from tree_mc import instance_from_edges
V = collections.Counter(); EX = {}
def run(I, invs):
  A, old, pred, true, r, succ = I['A'], I['old'], I['pred'], I['true'], I['r'], I['succ']
  Al = sorted(A); nodes = sorted(set(old) | {r})
  def parent(par, u): return par[u] if u in A else old[u]
  def chain(par, u):
    s = []; seen = set()
    while u is not None:
      if u in seen: return None
      seen.add(u); s.append(u); u = parent(par, u)
    return s
  def lca(par, a, b):
    sb = set(chain(par, b))
    for u in chain(par, a):
      if u in sb: return u
  def ds(w): return [p for p in pred[w] if p in old or p == r]
  def tgt(par, w):
    dt = None
    for d in ds(w): dt = d if dt is None else lca(par, dt, d)
    return dt
  tdom = {}
  for v in nodes:
    s = []; u = v
    while u is not None: s.append(u); u = true.get(u)
    tdom[v] = set(s)
  # block membership: B(a) = old subtree of a
  def oldchain(u):
    s = []
    while u is not None: s.append(u); u = old.get(u)
    return s
  def inv(par):
    ch = {}
    for u in nodes:
      c = chain(par, u)
      if c is None: return None
      ch[u] = c
    T = {a: tgt(par, a) for a in Al}
    res = {}
    res['K3'] = all(tdom[v] <= set(ch[v]) for v in nodes)
    res['NC'] = all(a not in ch[T[a]] for a in Al)
    internal = {u for u in Al if any(b != u and u in ch[b] for b in Al)}
    red = {u for u in Al if set(ch[T[u]]) <= set(ch[u])}
    res['R1'] = internal <= red
    res['R2'] = all(u in red for a in Al for u in ch[T[a]] if u in A)
    ok = True
    for w in nodes:
      anc = set(ch[w]) - {w}
      sub = [u for u in nodes if w in ch[u] and u != w]
      if not sub: continue
      allowed = set(nodes) - anc
      st, seen = [w], {w}
      while st:
        a = st.pop()
        for b in succ[a]:
          if b in allowed and b not in seen: seen.add(b); st.append(b)
      if not all(u in seen for u in sub): ok = False; break
    res['W'] = ok
    ds_ok = True
    for w in nodes:
      sub = {u for u in nodes if w in ch[u]}
      for x in sub:
        if not (tdom[x] - sub) <= tdom[w]: ds_ok = False; break
      if not ds_ok: break
    res['DS'] = ds_ok
    ncp = True
    for a in Al:
      sub = {u for u in nodes if a in ch[u]}
      st, seen, ok = [r], {r}, False
      while st and not ok:
        q = st.pop()
        for b in succ[q]:
          if b == a: ok = True; break
          if b not in sub and b not in seen: seen.add(b); st.append(b)
      if not ok: ncp = False; break
    res['NCP'] = ncp
    blk = set()
    for a in Al:
      for v in nodes:
        if a in oldchain(v): blk.add(v)
    res['STAT'] = all(par[a] in ch[s] for a in Al for s in ds(a) if s not in blk)
    res['ND'] = all(not (T[a] != par[a] and par[a] in ch[T[a]]) for a in Al)
    return res
  choices = {a: [v for v in nodes if v != a and a not in oldchain(v)] + [v for v in nodes if v != a and a in oldchain(v) and False] for a in Al}
  # par(a) may be any node except inside its own block (blocks rigid) -- include all nodes not in B(a)
  for combo in itertools.product(*[choices[a] for a in Al]):
    par = dict(zip(Al, combo))
    R = inv(par)
    if R is None: continue
    if not all(R[k] for k in invs): continue
    V['inv_states'] += 1
    for w in Al:
      t = tgt(par, w)
      if t is None or t == par[w]: continue
      p2 = dict(par); p2[w] = t
      R2 = inv(p2)
      if R2 is None: V['CTI_cycle'] += 1; EX.setdefault('cycle', (par, w)); continue
      for k in invs:
        if not R2[k]:
          V['CTI_' + k] += 1; EX.setdefault(k, (sorted(par.items()), w, t, sorted(I['A']), {a: sorted(ds(a)) for a in Al}, old, true))
if __name__ == '__main__':
  from tree_mc_run import hub, rnd
  invs = sys.argv[1].split(',')
  mode, n, k, extra = sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
  for s in range(n):
    rng = random.Random(s); random.seed(s)
    Vs, E, r, (x, y) = hub(k, extra, rng) if mode == 'hub' else rnd(k, rng)
    I = instance_from_edges(Vs, E, r, x, y)
    if I is None or not (3 <= len(I['A']) <= 5) or len(I['old']) > 8: continue
    V['instances'] += 1
    run(I, invs)
  print(dict(V))
  for k2, v in EX.items(): print(k2, v)
