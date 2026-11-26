# CA(v) = common ancestors of v's images = chain(t(v)) (all vertices if v has no image).  Does CA(v) only
# shrink along transitions?  With the ghost CAlast(v) = CA(v) at v's last act: is |CA| strictly smaller at the
# next act (NET-CARD), or a strict subset (NET-SUB)?
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import collections
from ub_model import M, instances
from ub_laws import gen, hand11
C = collections.Counter(); EX = {}
def CA(m, par, chg, v):
  t = m.tgt(par, chg, v)
  return frozenset(m.nodes) if t is None else frozenset(m.chain(par, t))
def run(m, tag, cap=60000):
  i0 = m.init(); s0 = (i0[0], i0[1], i0[2], ()); seen = {s0}; todo = [s0]
  while todo:
    st = todo.pop(); par, chg = dict(st[0]), st[1]; last = dict(st[3])
    ca = {v: CA(m, par, chg, v) for v in m.Al}
    for w in sorted(st[2]):
      nt, info = m.step((st[0], st[1], st[2], ()), w)
      npar, nchg = dict(nt[0]), nt[1]
      nca = {v: CA(m, npar, nchg, v) for v in m.Al}
      if info is not None:
        for v in m.Al:
          if not nca[v] <= ca[v]: C['CA_grow'] += 1; EX.setdefault('GROW', (tag, st[0], sorted(chg), w, v))
          if len(nca[v]) > len(ca[v]): C['CA_card_grow'] += 1
        if w in last:
          if not ca[w] < last[w]: C['NET_SUB_fail'] += 1
          if not len(ca[w]) < len(last[w]): C['NET_CARD_fail'] += 1; EX.setdefault('NETC', (tag, st[0], w))
        last2 = dict(last); last2[w] = ca[w]
      else: last2 = last
      ns = (nt[0], nt[1], nt[2], tuple(sorted(last2.items())))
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
  print(dict(C)); print({k: str(v)[:600] for k, v in EX.items()})
