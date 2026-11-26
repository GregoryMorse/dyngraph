# Random pop-order simulation on larger graphs.  Along each run: LISTP, down-wanting listed / popped, NET
# (kappa strictly drops at repeat acts), BETA, tree cycles, total acts vs m*n, terminal correctness.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import random, collections
from ub_model import M
from ub_laws import want
from tree_mc import instance_from_edges
C = collections.Counter(); EX = {}
import os; ADV = bool(os.environ.get('ADV'))
def graphs(N, seed):
  rng = random.Random(seed)
  for it in range(N):
    n = rng.randint(14, 30); V = list(range(1, n + 1))
    E = {(1, 2)} | {(1, v) for v in rng.sample(V[2:], rng.randint(1, 3))}
    for v in V[1:]:
      for p in rng.sample([u for u in V[1:] if u != v], rng.randint(1, rng.choice((2, 3, 4)))): E.add((p, v))
    if rng.random() < 0.5:   # nest: a chain of dominators in front of part of the graph
      for v in rng.sample(V[2:], n // 4): E.add((1, v))
    I = instance_from_edges(V, sorted(E), 1, 1, 2)
    if I is None or len(I['A']) < 5: continue
    yield I, ('sim', seed, it)
def sim(m, tag, rng, runs):
  od = {}
  for v in m.nodes:
    k = 0; u = v
    while u is not None: k += 1; u = m.old[u]
    od[v] = k
  z = m.I['z']; mn = len(m.Al) * len(m.nodes)
  for r in range(runs):
    st = m.init(); kap = {}; acts = 0
    def beta(u):
      c = m.block.get(u)
      return od[u] if c is None else kap.get(c, od[z] + 1) + od[u] - od[c]
    while st[2]:
      par, chg, wl = dict(st[0]), st[1], st[2]
      for a in chg:
        kd, t = want(m, par, chg, a)
        if kd in ('up', 'side') and a not in wl: C['LISTP_fail'] += 1
        if kd == 'down' and a in wl: C['DOWN_listed'] += 1; EX.setdefault('DOWNL', (tag, st[0], sorted(wl), a))
        if beta(a) < beta(par[a]) + 1: C['BETA_fail'] += 1
      if ADV and rng.random() < 0.8:   # greedy lookahead towards down-wanting / side-wanting vertices
        best = None
        for c in sorted(wl):
          s2, _ = m.step(st, c); p2, c2, l2 = dict(s2[0]), s2[1], s2[2]
          if m.chain(p2, c) is None: best = (10**9, c); break
          sc = rng.random()
          for a in c2:
            k2, _ = want(m, p2, c2, a)
            sc += (1000 if a in l2 else 10) * (k2 == 'down') + (k2 == 'side')
          if best is None or sc > best[0]: best = (sc, c)
        w = best[1]
      else: w = rng.choice(sorted(wl))
      kd, t = want(m, par, chg, w)
      nst, info = m.step(st, w)
      if info is not None:
        acts += 1
        if kd == 'down': C['DOWNMOVE'] += 1
        if m.chain(dict(nst[0]), w) is None: C['CYCLE'] += 1; EX.setdefault('CYC', tag); break
        nk = beta(t) + 1
        if w in kap and not nk < kap[w]: C['NET_fail'] += 1; EX.setdefault('NET', (tag, st[0], w))
        kap[w] = nk
      st = (nst[0], nst[1], nst[2], ())
      if acts > 4 * mn: C['RUNAWAY'] += 1; break
    C['runs'] += 1; C['acts'] += acts
    C['max_acts_over_mn_x100'] = max(C['max_acts_over_mn_x100'], acts * 100 // mn)
    if any(dict(st[0])[a] != m.true[a] for a in m.Al): C['WRONG'] += 1; EX.setdefault('WRONG', tag)
if __name__ == '__main__':
  rng = random.Random(int(sys.argv[2]) + 7)
  for j, (I, tag) in enumerate(graphs(int(sys.argv[1]), int(sys.argv[2]))):
    sim(M(I), tag, rng, int(sys.argv[3]))
    if j % 50 == 49: print(j + 1, dict(C), flush=True)
  print(dict(C)); print({k: str(v)[:600] for k, v in EX.items()})
