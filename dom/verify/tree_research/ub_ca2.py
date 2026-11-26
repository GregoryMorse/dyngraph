# Depth laws.  kappa(u) = depth of u right after its last act (ghost).  S1C: depth(u) <= kappa(u) always.
# SIDE_DEEPER: a sideways move to a target at least as deep as the old parent.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import collections
from ub_model import M, instances
from ub_laws import gen, hand11, want
C = collections.Counter(); EX = {}
def run(m, tag, cap=60000):
  i0 = m.init(); s0 = (i0[0], i0[1], i0[2], ()); seen = {s0}; todo = [s0]
  while todo:
    st = todo.pop(); par, chg = dict(st[0]), st[1]; kap = dict(st[3])
    dep = {u: len(m.chain(par, u)) for u in m.Al}
    for u, k in kap.items():
      if dep[u] > k: C['S1C_fail'] += 1; EX.setdefault('S1C', (tag, st[0], sorted(st[2]), kap, u))
    for w in sorted(st[2]):
      kd, t = want(m, par, chg, w)
      nt, info = m.step((st[0], st[1], st[2], ()), w)
      k2 = kap
      if info is not None:
        if kd == 'side':
          C['side'] += 1
          if len(m.chain(par, t)) >= len(m.chain(par, par[w])): C['SIDE_DEEPER'] += 1; EX.setdefault('SD', (tag, st[0], w, t))
        k2 = dict(kap); k2[w] = len(m.chain(dict(nt[0]), w))
      ns = (nt[0], nt[1], nt[2], tuple(sorted(k2.items())))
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
