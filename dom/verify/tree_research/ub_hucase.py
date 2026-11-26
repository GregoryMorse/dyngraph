# Census of the open HIST-UP induction cases on reachable transitions (ghost G as in ub_hu.py).
#   A : v down-wanting, all images in X = liveSub(h), par v outside X, t_h outside Sub(par v)  (gather-exit)
#   A': v side-wanting, all images in X, par v outside X
#   B : v side-wanting, images split by X, h side-moves and deepens t(v)
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import collections
from ub_model import M
import ub_hu
C = collections.Counter(); EX = {}
def explore(m, tag, cap=80000):
  i0 = m.init(); s0 = (i0[0], i0[1], i0[2], ()); seen = {s0}; todo = [s0]
  while todo:
    s = todo.pop(); par = dict(s[0]); G = dict(s[3]); chg = s[1]
    T0 = {v: m.tgt(par, chg, v) for v in chg}
    for h in sorted(s[2]):
      nt, info = m.step((s[0], s[1], s[2], ()), h)
      npar = dict(nt[0])
      if info is not None and not info[0] and info[1]:
        th = info[3]; ph = info[2]; side_h = th not in m.chain(par, ph)
        X = {u for u in m.nodes if h in m.chain(npar, u)}
        for v in chg:
          if v == h or v in X: continue
          P = par[v]
          if P in X: continue
          ims = m.D(par, chg, v); n = sum(d in X for d in ims)
          if n == 0: continue
          t = T0[v]; inSubP = P in m.chain(par, t); tside = not inSubP and t not in m.chain(par, P)
          t1 = m.tgt(npar, nt[1], v)
          if n == len(ims):
            if inSubP and t != P and P not in m.chain(npar, th): C['A'] += 1; EX.setdefault('A', (tag, s[0], h, th, v))
            if tside:
              C['Aprime'] += 1
              ok = set(m.chain(npar, t1)) <= (G[v] | frozenset(m.chain(npar, P))) or P in m.chain(npar, t1)
              C['Aprime_ok' if ok else 'Aprime_BAD'] += 1; EX.setdefault('Aprime', (tag, s[0], h, th, v))
          elif tside and side_h and t1 != t and t in m.chain(npar, t1):
            C['B'] += 1; EX.setdefault('B', (tag, s[0], h, th, v))
      G2 = {}
      for a in nt[1]:
        cur = frozenset(m.chain(npar, npar[a]))
        G2[a] = cur if (info is not None and a == h) else G.get(a, frozenset()) | cur
      ns = (nt[0], nt[1], nt[2], tuple(sorted(G2.items())))
      if ns not in seen:
        seen.add(ns); todo.append(ns)
        if len(seen) > cap: C['cap'] += 1; return
  C['inst'] += 1
if __name__ == '__main__':
  for j, (I, tag) in enumerate(ub_hu.source(sys.argv)):
    explore(M(I), tag)
    if j % 25 == 24: print(j + 1, dict(C), flush=True)
  print(dict(C)); print({k: str(v)[:600] for k, v in EX.items()})
