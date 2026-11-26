# H-ORD: with the first-resolution order as ghost history, is par(a) always in the static top or in the
# block of an affected vertex resolved strictly before a?  (That would make every reachable tree acyclic.)
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import collections
from ub_model import M, instances
from ub_laws import gen, hand11
C = collections.Counter(); EX = {}
def run(m, tag, cap=40000):
  i0 = m.init(); s0 = (i0[0], i0[1], i0[2], ()); seen = {s0}; todo = [s0]
  while todo:
    st = todo.pop()
    par, order = dict(st[0]), st[3]; rank = {a: i for i, a in enumerate(order)}
    for a in order:
      p = par[a]; b = m.block.get(p)
      if b is not None and b in m.A and not (b in rank and rank[b] < rank[a]):
        C['HORD_FAIL'] += 1; EX.setdefault('HORD', (tag, st[0], order, a)); break
      # ANCH-CH: some image of a in the top or in an earlier block has par a on its chain
      early = [d for d in m.D(par, st[1], a) if m.block.get(d) is None or rank.get(m.block[d], 1e9) < rank[a]]
      if not any(p in m.chain(par, d) for d in early):
        C['ANCHCH_FAIL_' + ('L' if a in st[2] else '-')] += 1; EX.setdefault('ANCHCH', (tag, st[0], order, sorted(st[2]), a))
    for w in sorted(st[2]):
      nt, info = m.step((st[0], st[1], st[2], ()), w)
      no = order + ((w,) if w not in st[1] and w in nt[1] else ())
      ns = (nt[0], nt[1], nt[2], no)
      if ns not in seen:
        seen.add(ns); todo.append(ns)
        if len(seen) > cap: C['cap'] += 1; return
  C['inst'] += 1; C['states'] += len(seen)
if __name__ == '__main__':
  if sys.argv[1] == 'hand11': run(M(hand11()), 'hand11')
  elif sys.argv[1] == 'families':
    for kind in ('motif', 'rnd', 'hub'):
      for i, I in enumerate(instances(kind, 300, 7, 0 if kind == 'rnd' else 5)): run(M(I), (kind, i))
  print(dict(C)); print(EX)
