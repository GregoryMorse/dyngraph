# Statistics of every move w: p -> t in terms of the TRUE dominator tree.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import collections
from ub_model import M, instances
from ub_cyc import graph
from ub_laws import gen, hand11, want
C = collections.Counter()
def tdepth(m, x): return len(m.tdom[x])
def run(m):
  try: root, adj = graph(m, cap=60000)
  except RecursionError: return
  C['inst'] += 1
  for k, outs in adj.items():
    par, chg = dict(k[0]), k[1]
    for w, nk in outs:
      if w not in chg: continue
      kd, t = want(m, par, chg, w)
      if kd not in ('up', 'side'): continue
      p = par[w]
      C[(kd, 'tdepth', (tdepth(m, t) > tdepth(m, p)) - (tdepth(m, t) < tdepth(m, p)))] += 1
      # is the true idom of w on chain(t)? (it must be, by K3) ; is t a true-tree ancestor of p?
      C[(kd, 't_trueanc_of_p', t in m.tdom[p])] += 1
      C[(kd, 'p_trueanc_of_t', p in m.tdom[t])] += 1
if __name__ == '__main__':
  run(M(hand11()))
  for I, tag in gen('motif', 40, 9): run(M(I))
  for kind in ('motif', 'rnd', 'hub'):
    for I in instances(kind, 300, 7, 0 if kind == 'rnd' else 5): run(M(I))
  for k, v in sorted(C.items(), key=str): print(k, v)
