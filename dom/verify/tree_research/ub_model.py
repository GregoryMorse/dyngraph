# Shared TREE model: explicit state exploration over all pop orders, with ghost snapshots.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import sys, random, collections
from tree_mc import instance_from_edges
class M:
  def __init__(s, I):
    s.I = I; s.A = I['A']; s.old = I['old']; s.pred = I['pred']; s.pseudo = I['pseudo']
    s.monitor = I['monitor']; s.true = I['true']; s.r = I['r']; s.succ = I['succ']; s.Al = sorted(s.A)
    s.nodes = sorted(set(s.old) | {s.r})
    s.tdom = {}
    for v in s.nodes:
      c = []; u = v
      while u is not None: c.append(u); u = s.true.get(u)
      s.tdom[v] = set(c)
    s.block = {}
    for v in s.nodes:
      u = v
      while u is not None:
        if u in s.A: s.block[v] = u; break
        u = s.old.get(u)
  def parent(s, par, u): return par[u] if u in s.A else s.old[u]
  def chain(s, par, u):
    c = []
    while u is not None:
      c.append(u); u = s.parent(par, u)
      if len(c) > 500: return None
    return c
  def lca(s, par, a, b):
    sb = set(s.chain(par, b))
    for u in s.chain(par, a):
      if u in sb: return u
  def D(s, par, chg, w):
    out = []
    for p in s.pred[w]:
      if p not in s.old and p != s.r: continue
      d = p if p not in s.pseudo or s.pseudo[p] in chg else s.pseudo[p]
      if d in s.A and d not in chg: continue
      out.append(d)
    return out
  def tgt(s, par, chg, w):
    t = None
    for d in s.D(par, chg, w): t = d if t is None else s.lca(par, t, d)
    return t
  def step(s, st, w):
    par, chg, wl, H = dict(st[0]), set(st[1]), set(st[2]), dict(st[3])
    wl.discard(w); t = s.tgt(par, chg, w); info = None
    if t is not None and (t != par[w] or w not in chg):
      first = w not in chg
      chg.add(w); moved = t != par[w]; old = par[w]
      if moved: par[w] = t
      for zz in (s.Al if moved else [w]):
        if w not in s.chain(par, zz): continue
        if zz in s.monitor:
          wl |= {q for q in s.monitor[zz] if q not in chg or s.lca(par, par[q], zz) not in {zz, par[q]}}
      H[w] = frozenset(s.chain(par, w))
      info = (first, moved, old, t)
    return (tuple(sorted(par.items())), frozenset(chg), frozenset(wl), tuple(sorted(H.items()))), info
  def init(s):
    return (tuple(sorted((a, s.old[a]) for a in s.A)), frozenset(), frozenset(s.A), ())
  def explore(s, visit_state=None, visit_trans=None, cap=150000):
    i0 = s.init(); seen = {i0}; todo = [i0]
    while todo:
      st = todo.pop()
      if visit_state: visit_state(st)
      for w in sorted(st[2]):
        nt, info = s.step(st, w)
        if visit_trans: visit_trans(st, w, nt, info)
        if nt not in seen:
          seen.add(nt); todo.append(nt)
          if len(seen) > cap: return 'CAP'
def instances(kind, N, k=7, extra=0, start=0):
  from tree_mc_run import hub, rnd
  from tree_deep import motif
  if kind == 'motif':
    for kk in (2, 3):
      for j in range(1, kk + 1):
        for sd in range(25):
          rng = random.Random(sd)
          Vs, E = motif(kk, j, rng.randint(0, 2) if sd else 0, rng)
          I = instance_from_edges(Vs, E, 1, 1, 2)
          if I: yield I
    return
  for sd in range(start, start + N):
    rng = random.Random(sd); random.seed(sd)
    Vs, E, r, (x, y) = hub(k, extra, rng) if kind == 'hub' else rnd(k, rng)
    I = instance_from_edges(Vs, E, r, x, y)
    if I is None or len(I['A']) < 3: continue
    yield I
