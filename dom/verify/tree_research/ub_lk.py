# LK (listed => key(t(v)) <= key(par v)) on reachable states with the first-resolution order ghost, plus a
# census of deepening events (t(v) moves strictly down its chain at an act of another vertex).
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import collections
from ub_model import M
import ub_hu
from ub_laws import want
C = collections.Counter(); EX = {}
def explore(m, tag, cap=80000):
  od = {}
  for v in m.nodes:
    k = 0; u = v
    while u is not None: k += 1; u = m.old[u]
    od[v] = k
  i0 = m.init(); s0 = (i0[0], i0[1], i0[2], ()); seen = {s0}; todo = [s0]
  while todo:
    s = todo.pop(); par = dict(s[0]); chg = s[1]; wl = s[2]; order = s[3]
    rk = {a: i + 1 for i, a in enumerate(order)}
    def key(u):
      b = m.block.get(u); return (0 if b is None else rk[b], od[u])
    T0 = {}
    for v in chg:
      t = m.tgt(par, chg, v); T0[v] = t
      if v in wl and not key(t) <= key(par[v]): C['LK_fail'] += 1; EX.setdefault('LK', (tag, s[0], order, sorted(wl), v, t))
    for h in sorted(wl):
      nt, info = m.step((s[0], s[1], s[2], ()), h)
      o2 = order + ((h,) if info is not None and info[0] else ())
      if info is not None:
        npar = dict(nt[0])
        for v in chg:
          if v == h: continue
          t1 = m.tgt(npar, nt[1], v)
          if t1 != T0[v] and T0[v] in m.chain(npar, t1):
            a0, _ = want(m, par, chg, v); a1, _ = want(m, npar, nt[1], v)
            C[('deep', a0, a1, 'L' if v in nt[2] else '-')] += 1
      ns = (nt[0], nt[1], nt[2], o2)
      if ns not in seen:
        seen.add(ns); todo.append(ns)
        if len(seen) > cap: C['cap'] += 1; return
  C['inst'] += 1; C['states'] += len(seen)
if __name__ == '__main__':
  for j, (I, tag) in enumerate(ub_hu.source(sys.argv)):
    explore(M(I), tag)
    if j % 50 == 49: print(j + 1, dict(C), flush=True)
  print(dict(C)); print({k: str(v)[:800] for k, v in EX.items()})
