# Search for a linear potential: collect feature deltas of every act transition, then LP for weights c
# with c . delta <= -1 on all of them.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import collections, numpy as np
from scipy.optimize import linprog
from ub_model import M, instances
from ub_cyc import graph
from ub_laws import gen, hand11, want
NAMES = ['ch', 'F', 'cupF', 'capF', 'npre', 'ndown', 'nunres', 'pre_FmCh', 'pre_ChmF', 'post_FmCh', 'post_ch',
         'pre_ch', 'pre_F', 'static_ch', 'side_ch', 'side_F', 'up_ch', 'up_F', 'down_F', 'nside', 'nup']
def feats(m, k):
  par, chg = dict(k[0]), k[1]; f = dict.fromkeys(NAMES, 0)
  for a in m.Al:
    if a not in chg: f['nunres'] += 1; continue
    kd, t = want(m, par, chg, a); ch = set(m.chain(par, a)); F = {a} | set(m.chain(par, t))
    f['ch'] += len(ch); f['F'] += len(F); f['cupF'] += len(ch | F); f['capF'] += len(ch & F)
    if kd in ('up', 'side'):
      f['npre'] += 1; f['pre_FmCh'] += len(F - ch); f['pre_ChmF'] += len(ch - F); f['pre_ch'] += len(ch); f['pre_F'] += len(F)
      f['n' + kd] += 1; f[kd + '_ch'] += len(ch); f[kd + '_F'] += len(F)
    else:
      f['post_FmCh'] += len(F - ch); f['post_ch'] += len(ch)
      if kd == 'down': f['ndown'] += 1; f['down_F'] += len(F)
  for v in m.nodes:
    if v in m.block and m.block[v] != v and m.block[v] in chg: f['static_ch'] += len(m.chain(par, v))
  return np.array([f[x] for x in NAMES])
D = set()
def run(m):
  try: root, adj = graph(m, cap=60000)
  except RecursionError: return
  cache = {}
  def F(k):
    if k not in cache: cache[k] = feats(m, k)
    return cache[k]
  for k, outs in adj.items():
    for w, nk in outs:
      if nk[0] == k[0] and nk[1] == k[1]: continue
      D.add(tuple(F(nk) - F(k)))
if __name__ == '__main__':
  run(M(hand11()))
  for I, tag in gen('motif', int(sys.argv[1]), int(sys.argv[2])): run(M(I))
  for kind in ('motif', 'hub'):
    for I in instances(kind, 60, 7, 5): run(M(I))
  A = np.array(sorted(D), dtype=float); print('distinct deltas', len(A))
  use = [int(x) for x in sys.argv[3].split(',')] if len(sys.argv) > 3 else list(range(len(NAMES)))
  res = linprog(np.zeros(len(use)), A_ub=A[:, use], b_ub=-np.ones(len(A)), bounds=[(-50, 50)] * len(use), method='highs')
  print(res.status, res.message)
  if res.status == 0: print({NAMES[i]: round(c, 3) for i, c in zip(use, res.x)})
  np.save('ub_lp_deltas.npy', A)
