# Occurrence census of the open TreeNET cases on reachable transitions (act of a resolved w that moves):
# bystander v resolved, v not in X = liveSub(w) after the act, par v not in X.
#   (a) all of v's images in X           -> (want before, want after, listed after)
#   (b) images on both sides, t(v) strictly deeper after the act ("deepening")
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import collections
from ub_model import M, instances
from ub_laws import gen, hand11, want
C = collections.Counter(); EX = {}
def run(m, tag, cap=60000):
  def trans(st, w, nt, info):
    if info is None: return
    first, moved, old, t = info
    if first or not moved: return
    par, chg = dict(st[0]), st[1]; npar, nchg, nwl = dict(nt[0]), nt[1], nt[2]
    X = {u for u in m.nodes if w in m.chain(npar, u)}
    for v in chg:
      if v == w or v in X or npar[v] in X: continue
      ims = m.D(npar, nchg, v); n = sum(d in X for d in ims)
      if n == 0: continue
      a0, t0 = want(m, par, chg, v); a1, t1 = want(m, npar, nchg, v)
      if n == len(ims):
        C[('a', a0, a1, 'L' if v in nwl else '-')] += 1
        EX.setdefault(('a', a0, a1), (tag, st[0], sorted(st[2]), w, t, v))
      else:
        deeper = t1 != t0 and t0 in m.chain(npar, t1)
        if deeper:
          C[('b', a0, a1, 'L' if v in nwl else '-')] += 1
          EX.setdefault(('b', a0, a1), (tag, st[0], sorted(st[2]), w, t, v))
  r = m.explore(visit_trans=trans, cap=cap)
  C['inst'] += 1
  if r == 'CAP': C['cap'] += 1
if __name__ == '__main__':
  if sys.argv[1] == 'hand11': run(M(hand11()), 'hand11')
  elif sys.argv[1] == 'families':
    for kind in ('motif', 'rnd', 'hub'):
      for i, I in enumerate(instances(kind, 300, 7, 0 if kind == 'rnd' else 5)): run(M(I), (kind, i))
  elif sys.argv[1] == 'flat':
    from ub_flat import flat
    for I, tag in flat(int(sys.argv[2]), int(sys.argv[3])): run(M(I), tag)
  for k, v in sorted(C.items(), key=str): print(k, v)
  for k, v in EX.items(): print(k, str(v)[:500])
