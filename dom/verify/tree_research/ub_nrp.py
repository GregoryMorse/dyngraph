# NO-REPEAT-PARENT: along every run, a vertex never acts to a parent it already had at an earlier act
# (first resolution included).  If true, every vertex acts at most n times.  Exhaustive with a ghost of the
# parent history of each vertex.  Also reports the max number of acts of a single vertex.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import collections
from ub_model import M
import ub_hu
C = collections.Counter(); EX = {}
def explore(m, tag, cap=150000):
  i0 = m.init(); s0 = (i0[0], i0[1], i0[2], ()); seen = {s0}; todo = [s0]
  while todo:
    s = todo.pop(); H = dict(s[3])
    for w in sorted(s[2]):
      nt, info = m.step((s[0], s[1], s[2], ()), w)
      H2 = H
      if info is not None:
        t = info[3]; hist = H.get(w, ())
        if t in hist: C['REPEAT'] += 1; EX.setdefault('REP', (tag, s[0], w, info, hist))
        H2 = dict(H); H2[w] = hist + (t,)
        C['maxacts1'] = max(C['maxacts1'], len(H2[w]))
      ns = (nt[0], nt[1], nt[2], tuple(sorted(H2.items())))
      if ns not in seen:
        seen.add(ns); todo.append(ns)
        if len(seen) > cap: C['cap'] += 1; return
  C['inst'] += 1; C['states'] += len(seen)
if __name__ == '__main__':
  if sys.argv[1] == 'ctr':
    from ub_ctr1 import inst, PRED
    P2 = dict(PRED); P2[11] = [2, 5, 9]
    for p, tag in ((PRED, 'ctr1'), (P2, 'ctr2')): explore(M(inst(p)), tag, 400000)
  else:
    for I, tag in ub_hu.source(sys.argv): explore(M(I), tag)
  print(dict(C)); print({k: str(v)[:800] for k, v in EX.items()})
