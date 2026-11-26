# KEY order: key(u) = (rank of u's block, old depth), rank = first-resolution index (top T = 0).
# Every parent edge of every reachable tree goes from smaller to larger key (HOrd), so keys order the union
# of all ancestor relations of a run.  Tests:
#   KEY: every repeat move v: P -> t has key(t) < key(P)     (=> parents of v never repeat => <= n-1 moves)
#   SK : every resolved v has t(v) in Sub(par v) or key(t(v)) < key(par v)       (state form)
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import collections
from ub_model import M
import ub_hu
C = collections.Counter(); EX = {}
def explore(m, tag, cap=80000):
  od = {}
  for v in m.nodes:
    k = 0; u = v
    while u is not None: k += 1; u = m.old[u]
    od[v] = k
  i0 = m.init(); s0 = (i0[0], i0[1], i0[2], ()); seen = {s0}; todo = [s0]
  while todo:
    s = todo.pop(); par = dict(s[0]); chg = s[1]; order = s[3]
    rk = {a: i + 1 for i, a in enumerate(order)}
    def key(u):
      b = m.block.get(u)
      return (0 if b is None else rk[b], od[u])
    for v in chg:
      t = m.tgt(par, chg, v)
      if t is None or par[v] in m.chain(par, t): continue
      C['pre'] += 1
      if not key(t) < key(par[v]): C['SK_fail'] += 1; EX.setdefault('SK', (tag, s[0], order, v, t))
    for w in sorted(s[2]):
      nt, info = m.step((s[0], s[1], s[2], ()), w)
      if info is not None and not info[0] and info[1]:
        C['rep'] += 1
        if not key(info[3]) < key(info[2]): C['KEY_fail'] += 1; EX.setdefault('KEY', (tag, s[0], order, w, info))
      o2 = order + ((w,) if info is not None and info[0] else ())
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
