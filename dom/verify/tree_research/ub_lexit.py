# LCA-EXIT along random runs.  For a fixed vertex set I and times tau0 <= s, with P = lca_tau0(I):
#   either lca_s(I) is in Sub_s(P), or beta_s(lca_s(I)) < beta_tau0(P).
# Families of I: 'img' = each resolved a's image set at its last act (GI, which implies TreeNET);
#                'pair' = all pairs of visible vertices.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import random, collections, itertools
from ub_model import M
from ub_sim import graphs
C = collections.Counter(); EX = {}
def sim(m, tag, rng, runs, pairs):
  od = {}
  for v in m.nodes:
    k = 0; u = v
    while u is not None: k += 1; u = m.old[u]
    od[v] = k
  z = m.I['z']
  for r in range(runs):
    st = m.init(); kap = {}; hist = []   # hist: list of (frozenset I, P, beta(P)) snapshots to watch
    last = {}
    def beta(u):
      c = m.block.get(u)
      return od[u] if c is None else kap.get(c, od[z] + 1) + od[u] - od[c]
    steps = 0
    while st[2] and steps < 400:
      steps += 1
      par, chg = dict(st[0]), st[1]
      vis = [u for u in m.nodes if m.block.get(u) is None or m.block[u] in chg]
      if pairs:
        for x, y in itertools.combinations(vis, 2):
          hist.append((frozenset((x, y)), m.lca(par, x, y), beta(m.lca(par, x, y))))
      # check all watched sets
      for (I, P, bP) in hist:
        l = m.lca(par, *I) if len(I) == 2 else None
        if l is None:
          it = iter(I); l = next(it)
          for d in it: l = m.lca(par, l, d)
        if P in m.chain(par, l): continue
        C['chk'] += 1
        if not beta(l) < bP:
          C['LE_fail'] += 1; EX.setdefault('LE', (tag, st[0], sorted(I), P, bP, l, beta(l)))
      w = rng.choice(sorted(st[2]))
      t = m.tgt(par, chg, w)
      nst, info = m.step(st, w)
      if info is not None:
        D = frozenset(m.D(par, chg, w))
        kap[w] = beta(t) + 1
        if not pairs: hist.append((D, t, beta(t)))
      st = (nst[0], nst[1], nst[2], ())
      if len(hist) > 4000: hist = hist[-4000:]
    C['runs'] += 1
if __name__ == '__main__':
  rng = random.Random(int(sys.argv[2]) + 11); pairs = sys.argv[4] == 'pair'
  for j, (I, tag) in enumerate(graphs(int(sys.argv[1]), int(sys.argv[2]))):
    if len(I['old']) > 18: continue
    sim(M(I), tag, rng, int(sys.argv[3]), pairs)
  print(dict(C)); print({k: str(v)[:700] for k, v in EX.items()})
