# Want transitions of bystanders v (resolved, v != w) across an act of w, split by the rehang case:
# vX = v in liveSub(w); img = none/some/all of v's images in liveSub(w) after the act.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import collections
from ub_model import M, instances
from ub_cyc import graph
from ub_laws import gen, hand11, want
C = collections.Counter()
def run(m, tag):
  try: root, adj = graph(m, cap=60000)
  except RecursionError: C['cap'] += 1; return
  for k, outs in adj.items():
    par, chg = dict(k[0]), k[1]
    for w, nk in outs:
      if nk[0] == k[0] and nk[1] == k[1]: continue
      npar, nchg, nwl = dict(nk[0]), nk[1], nk[2]
      X = {u for u in m.nodes if w in m.chain(npar, u)}
      for v in chg:
        if v == w: continue
        a0, _ = want(m, par, chg, v); a1, _ = want(m, npar, nchg, v)
        if a0 == a1 and a0 in ('stable',): continue
        ims = m.D(npar, nchg, v); n = sum(d in X for d in ims)
        img = 'none' if n == 0 else ('all' if n == len(ims) else 'some')
        C[(a0, a1, 'vX' if v in X else 'vO', img, 'L' if v in nwl else '-')] += 1
if __name__ == '__main__':
  if sys.argv[1] == 'hand11': run(M(hand11()), 'hand11')
  else:
    for kind in ('motif', 'rnd', 'hub'):
      for i, I in enumerate(instances(kind, 300, 7, 0 if kind == 'rnd' else 5)): run(M(I), (kind, i))
  for k, v in sorted(C.items(), key=str): print(k, v)
