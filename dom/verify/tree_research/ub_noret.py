# NO-RETURN along runs: if x was in Sub(P) (descendant-or-self) and later is not, it never re-enters Sub(P).
# Exhaustive with a ghost of the (x, P) pairs that have left.  Visible vertices only.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import collections
from ub_model import M
import ub_hu
C = collections.Counter(); EX = {}
def inpairs(m, st):
  par = dict(st[0]); chg = st[1]; out = set()
  for u in m.nodes:
    if m.block.get(u) is not None and m.block[u] not in chg: continue
    for y in m.chain(par, u): out.add((u, y))
  return frozenset(out)
def explore(m, tag, cap=60000):
  i0 = m.init(); s0 = (i0[0], i0[1], i0[2], (inpairs(m, i0), frozenset())); seen = {s0}; todo = [s0]
  while todo:
    s = todo.pop(); was, left = s[3]
    for w in sorted(s[2]):
      nt, info = m.step((s[0], s[1], s[2], ()), w)
      if info is None: continue
      now = inpairs(m, nt)
      back = now & left
      if back: C['RETURN'] += 1; EX.setdefault('RET', (tag, s[0], w, info, sorted(back)[:4]))
      ns = (nt[0], nt[1], nt[2], (was | now, left | (was - now)))
      if ns not in seen:
        seen.add(ns); todo.append(ns)
        if len(seen) > cap: C['cap'] += 1; return
  C['inst'] += 1; C['states'] += len(seen)
if __name__ == '__main__':
  for I, tag in ub_hu.source(sys.argv): explore(M(I), tag)
  print(dict(C)); print({k: str(v)[:900] for k, v in EX.items()})
