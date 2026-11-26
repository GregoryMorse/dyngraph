# NO-REVERSAL per run: if x was a strict ancestor of y at some time of a run, y is never later a strict
# ancestor of x.  Exhaustive over all pop orders with a ghost of the ancestor pairs seen so far.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import collections
from ub_model import M
from ub_hu import source
C = collections.Counter(); EX = {}
def pairs(m, st):
  par = dict(st[0]); chg = st[1]; out = set()
  for a in m.Al:
    if a not in chg: continue
    for u in m.nodes:
      ch = m.chain(par, u)
      if a in ch:
        for x in ch[ch.index(a) + 1:]: out.add((x, u))
  return frozenset(out)
def explore(m, tag, cap=60000):
  i0 = m.init(); s0 = (i0[0], i0[1], i0[2], pairs(m, i0)); seen = {s0}; todo = [s0]
  while todo:
    s = todo.pop()
    for w in sorted(s[2]):
      nt, info = m.step((s[0], s[1], s[2], ()), w)
      if info is None: continue
      P = pairs(m, nt)
      rev = [(x, y) for (x, y) in P if (y, x) in s[3]]
      if rev: C['REV'] += 1; EX.setdefault('REV', (tag, s[0], w, info, rev[:3]))
      ns = (nt[0], nt[1], nt[2], s[3] | P)
      if ns not in seen:
        seen.add(ns); todo.append(ns)
        if len(seen) > cap: C['cap'] += 1; return
  C['inst'] += 1; C['states'] += len(seen)
if __name__ == '__main__':
  for I, tag in source(sys.argv): explore(M(I), tag)
  print(dict(C)); print({k: str(v)[:800] for k, v in EX.items()})
