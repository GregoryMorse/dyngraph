# Dissect sum|V| tie transitions on an extended-motif instance.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
from ub_model import M
from ub_cyc import graph
from ub_laws import gen, Vsum, want
mode, seed, it = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
for I, tag in gen(mode, it + 1, seed):
  if tag[2] != it: continue
  m = M(I); root, adj = graph(m, cap=60000)
  print('A', m.Al, 'old', m.old, 'true', {a: m.true[a] for a in m.Al})
  print('pred', {a: sorted(m.pred[a]) for a in m.Al})
  shown = 0
  for k, outs in adj.items():
    v0 = Vsum(m, k); par, chg = dict(k[0]), k[1]
    for w, nk in outs:
      if nk[0] == k[0] and nk[1] == k[1]: continue
      if Vsum(m, nk) != v0 or shown >= 3: continue
      shown += 1; p2, c2 = dict(nk[0]), nk[1]
      print('--- pop', w, 'par', par, 'chg', sorted(chg), 'wl', sorted(k[2]))
      for a in m.Al:
        k0, t0 = want(m, par, chg, a); k1, t1 = want(m, p2, c2, a)
        ch0, ch1 = m.chain(par, a), m.chain(p2, a)
        if (k0, t0, ch0) != (k1, t1, ch1):
          print('   ', a, 'chain', ch0, '->', ch1, 'want', k0, t0, '->', k1, t1, 'listed', a in k[2], '->', a in nk[2])
  break
