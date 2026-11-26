# Deepening census along random runs (case (b) of HANDOFF 4.4.2): w side-moves p -> t, q = lca(p, t);
# bystander v (resolved, v and par v outside X) has images in X and outside; t(v) drops from q to b.
# Records where par v sits (between q and b / = q / elsewhere), listing, and the label margins.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import random, collections, os
from ub_model import M
from ub_sim import graphs
from ub_laws import want
C = collections.Counter(); EX = {}
def sim(m, tag, rng, runs):
  od = {}
  for v in m.nodes:
    k = 0; u = v
    while u is not None: k += 1; u = m.old[u]
    od[v] = k
  z = m.I['z']
  for r in range(runs):
    st = m.init(); kap = {}
    def beta(u):
      c = m.block.get(u)
      return od[u] if c is None else kap.get(c, od[z] + 1) + od[u] - od[c]
    steps = 0
    while st[2] and steps < 600:
      steps += 1; par, chg = dict(st[0]), st[1]
      w = rng.choice(sorted(st[2])); t = m.tgt(par, chg, w)
      nst, info = m.step(st, w)
      if info is not None and not info[0] and info[1]:
        p = par[w]; npar, nchg, nwl = dict(nst[0]), nst[1], nst[2]
        if p not in m.chain(par, t):     # side move
          q = m.lca(par, p, t); X = {u for u in m.nodes if w in m.chain(npar, u)}
          for v in chg:
            if v == w or v in X or npar[v] in X: continue
            ims = m.D(npar, nchg, v); n = sum(d in X for d in ims)
            if n == 0 or n == len(ims): continue
            t0 = m.tgt(par, chg, v); t1 = m.tgt(npar, nchg, v)
            if t1 == t0 or t0 not in m.chain(npar, t1): continue
            pv = par[v]; cb = m.chain(npar, t1)
            pos = 'between' if pv in cb and pv != t1 and pv != t0 and t0 in m.chain(npar, pv) else ('q' if pv == t0 else ('b' if pv == t1 else ('belowb' if t1 in m.chain(npar, pv) else 'else')))
            a1, _ = want(m, npar, nchg, v)
            kk = kap[v]
            C[(pos, a1, 'L' if v in nwl else '-', 'k-b=%d' % min(3, kk - 1 - beta(t1)))] += 1
            EX.setdefault((pos, a1), (tag, st[0], w, t, v, kk, beta(t1), beta(t0)))
        kap[w] = beta(t) + 1
      elif info is not None: kap[w] = beta(t) + 1
      st = (nst[0], nst[1], nst[2], ())
    C['runs'] += 1
if __name__ == '__main__':
  rng = random.Random(int(sys.argv[2]) + 17)
  for j, (I, tag) in enumerate(graphs(int(sys.argv[1]), int(sys.argv[2]))):
    sim(M(I), tag, rng, int(sys.argv[3]))
  for k, v in sorted(C.items(), key=str): print(k, v)
  for k, v in EX.items(): print(k, str(v)[:600])
