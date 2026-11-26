# Per-vertex forms behind LCA-EXIT, along random runs:
#   NETNOW : at every repeat move of w (p -> t):  beta_now(t) < beta_now(p)
#   VDROP' : y strict ancestor of u at tau0, not an ancestor at s >= tau0  =>  beta_s(par_s u) < beta_tau0(y)
#            (tracked as: for each (u, y), the minimum beta_tau0(y) over the times y was a strict ancestor)
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import random, collections, os
from ub_model import M
from ub_sim import graphs
C = collections.Counter(); EX = {}
def sim(m, tag, rng, runs):
  od = {}
  for v in m.nodes:
    k = 0; u = v
    while u is not None: k += 1; u = m.old[u]
    od[v] = k
  z = m.I['z']
  for r in range(runs):
    st = m.init(); kap = {}; seenanc = {}   # (u, y) -> min label of y while y was a strict ancestor of u
    def beta(u):
      c = m.block.get(u)
      return od[u] if c is None else kap.get(c, od[z] + 1) + od[u] - od[c]
    steps = 0
    while st[2] and steps < 600:
      steps += 1
      par, chg = dict(st[0]), st[1]
      for u in m.nodes:
        if m.block.get(u) is not None and m.block[u] not in chg: continue
        ch = m.chain(par, u); cs = set(ch[1:])
        for y in ch[1:]:
          b = beta(y); k = (u, y)
          if k not in seenanc or b < seenanc[k]: seenanc[k] = b
        if len(ch) > 1:
          bp = beta(ch[1])
          for (uu, y), b in list(seenanc.items()):
            if uu == u and y not in cs:
              C['vchk'] += 1
              if not bp < b: C['VDROP_fail'] += 1; EX.setdefault('VDROP', (tag, st[0], u, y, b, bp))
      w = rng.choice(sorted(st[2]))
      t = m.tgt(par, chg, w)
      nst, info = m.step(st, w)
      if info is not None:
        if w in chg and t != par[w]:
          C['rep'] += 1
          if not beta(t) < beta(par[w]): C['NETNOW_fail'] += 1; EX.setdefault('NETNOW', (tag, st[0], w, t))
        kap[w] = beta(t) + 1
      st = (nst[0], nst[1], nst[2], ())
    C['runs'] += 1
if __name__ == '__main__':
  rng = random.Random(int(sys.argv[2]) + 13)
  for j, (I, tag) in enumerate(graphs(int(sys.argv[1]), int(sys.argv[2]))):
    if len(I['old']) > int(os.environ.get('NMAX', 20)): continue
    sim(M(I), tag, rng, int(sys.argv[3]))
  print(dict(C)); print({k: str(v)[:900] for k, v in EX.items()})
