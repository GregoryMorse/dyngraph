# Measures against the TRUE new dominator tree D' at every repeat act (w moves p -> t):
#   TD_lt: depth'(t) < depth'(p)      TD_le: depth'(t) <= depth'(p)
#   TANC : t is a true ancestor-or-self of p
#   LOCAL: every resolved a has idom'(a) dom' par_S(a)   (= K3 + DS)
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import collections
from ub_model import M, instances
from ub_laws import gen, hand11
C = collections.Counter(); EX = {}
def run(m, tag, cap=60000):
  dep = {v: len(m.tdom[v]) for v in m.nodes}
  def trans(st, w, nt, info):
    if info is None: return
    first, moved, old, t = info
    par = dict(nt[0])
    for a in nt[1]:
      if m.true[a] not in m.tdom[par[a]]: C['LOCAL_fail'] += 1; EX.setdefault('LOCAL', (tag, st, w))
    if first: return
    C['repeat'] += 1
    if not dep[t] < dep[old]: C['TD_lt_fail'] += 1; EX.setdefault('TDLT', (tag, st[0], w, old, t))
    if not dep[t] <= dep[old]: C['TD_le_fail'] += 1
    if old not in m.tdom or t not in m.tdom[old]: C['TANC_fail'] += 1
  r = m.explore(visit_trans=trans, cap=cap)
  if r == 'CAP': C['cap'] += 1
  C['inst'] += 1
if __name__ == '__main__':
  if sys.argv[1] == 'hand11': run(M(hand11()), 'hand11')
  elif sys.argv[1] == 'families':
    for kind in ('motif', 'rnd', 'hub'):
      for i, I in enumerate(instances(kind, 300, 7, 0 if kind == 'rnd' else 5)): run(M(I), (kind, i))
  else:
    for j, (I, tag) in enumerate(gen(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))): run(M(I), tag)
  print(dict(C)); print({k: str(v)[:700] for k, v in EX.items()})
