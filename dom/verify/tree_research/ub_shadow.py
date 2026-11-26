# Set-based shadow: S(w) := {w} | meet of S(d) over images d, recomputed at every pop of w (same images as
# TREE).  S(static u in block c) = S(c) | old path c..u; S(top u) = old chain; S(unresolved block) = all.
# SB1: chain(v) <= S(v).  SB2: every repeat act strictly shrinks S(w).  SB3: kappa(v) vs |S(v)|.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import collections
from ub_model import M, instances
from ub_laws import gen, hand11
C = collections.Counter(); EX = {}
def run(m, tag, cap=60000):
  ALL = frozenset(m.nodes)
  oldch = {v: frozenset(m.chain({a: m.old[a] for a in m.A}, v)) for v in m.nodes}
  def Sx(S, chg, u):
    c = m.block.get(u)
    if c is None: return oldch[u]
    if c not in chg: return ALL
    return S[c] | (oldch[u] - oldch[c])
  i0 = m.init(); s0 = (i0[0], i0[1], i0[2], ()); seen = {s0}; todo = [s0]
  while todo:
    st = todo.pop(); par, chg = dict(st[0]), st[1]; S = dict(st[3])
    for v in chg:
      if not frozenset(m.chain(par, v)) <= S[v]: C['SB1_fail'] += 1; EX.setdefault('SB1', (tag, st[0], v))
    for w in sorted(st[2]):
      nt, info = m.step((st[0], st[1], st[2], ()), w)
      ds = m.D(par, chg, w); S2 = S
      if ds:
        new = frozenset({w}) | frozenset.intersection(*[Sx(S, chg, d) for d in ds])
        old = S.get(w, ALL)
        if not new <= old: C['S_notmono'] += 1
        if info is not None and w in chg and not new < old: C['SB2_fail'] += 1; EX.setdefault('SB2', (tag, st[0], w))
        S2 = dict(S); S2[w] = new
        if info is not None and new != frozenset(m.chain(dict(nt[0]), w)): C['act_neq'] += 1
      ns = (nt[0], nt[1], nt[2], tuple(sorted(S2.items())))
      if ns not in seen:
        seen.add(ns); todo.append(ns)
        if len(seen) > cap: C['cap'] += 1; return
  C['inst'] += 1; C['states'] += len(seen)
if __name__ == '__main__':
  if sys.argv[1] == 'hand11': run(M(hand11()), 'hand11')
  elif sys.argv[1] == 'families':
    for kind in ('motif', 'rnd', 'hub'):
      for i, I in enumerate(instances(kind, 300, 7, 0 if kind == 'rnd' else 5)): run(M(I), (kind, i))
  else:
    for j, (I, tag) in enumerate(gen(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))):
      run(M(I), tag)
      if j % 20 == 19: print(dict(C), flush=True)
  print(dict(C)); print({k: str(v)[:700] for k, v in EX.items()})
