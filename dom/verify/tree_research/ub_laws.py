# Candidate laws on full reachable state graphs: LIST' (up/side-wanting => listed), V-sum strictly
# decreasing, no down moves, no tree cycles, terminal correctness, no infinite pop order.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import sys, random, collections
from ub_model import M, instances
from ub_cyc import graph, find_cycle
from tree_mc import instance_from_edges
C = collections.Counter(); EX = {}
def Vsum(m, k):
  par, chg = dict(k[0]), k[1]; s = 0; allv = set(m.nodes)
  for a in m.Al:
    if a not in chg: s += len(allv); continue
    t = m.tgt(par, chg, a); ch = set(m.chain(par, a))
    if t is None: s += len(ch); continue
    if par[a] in m.chain(par, t): s += len(ch)          # stable or down-wanting
    else: s += len(ch | {a} | set(m.chain(par, t)))
  return s
def want(m, par, chg, a):
  t = m.tgt(par, chg, a)
  if t is None or a not in chg: return None, t
  if t == par[a]: return 'stable', t
  if par[a] in m.chain(par, t): return 'down', t
  return ('up' if t in m.chain(par, par[a]) else 'side'), t
def law(m, tag):
  try: root, adj = graph(m, cap=60000)
  except RecursionError: C['cap'] += 1; return
  except TypeError: C['TREECYCLE'] += 1; EX.setdefault('TREECYCLE', tag); return
  C['inst'] += 1; C['states'] += len(adj)
  for k, outs in adj.items():
    par, chg, wl = dict(k[0]), k[1], k[2]
    for a in m.Al:
      kd, t = want(m, par, chg, a)
      if kd in ('up', 'side') and a not in wl: C['LISTP_fail'] += 1; EX.setdefault('LISTP', (tag, k, a))
      if kd == 'down': C['downstates'] += 1
      if kd == 'down' and a in wl: C['DOWN_listed'] += 1; EX.setdefault('DOWNL', (tag, k, a))
    v0 = Vsum(m, k)
    for w, nk in outs:
      if nk[0] == k[0] and nk[1] == k[1]: continue
      kd, t = want(m, par, chg, w)
      if kd == 'down': C['DOWNMOVE'] += 1; EX.setdefault('DOWN', (tag, k, w))
      v1 = Vsum(m, nk)
      if v1 >= v0: C['V_notdec'] += 1; EX.setdefault('V', (tag, k, w))
      if v1 > v0: C['V_inc'] += 1
  term = [k for k, v in adj.items() if not v]
  if any(any(dict(k[0])[a] != m.true[a] for a in m.Al) for k in term): C['WRONG'] += 1; EX.setdefault('WRONG', tag)
  if find_cycle(adj, root): C['POPCYCLE'] += 1; EX.setdefault('POPCYCLE', tag); return
  # longest run, counted in act steps (state-changing pops); the state graph is a DAG here
  memo = {}
  order = []; seen = set(); stack = [(root, False)]
  while stack:
    k, done = stack.pop()
    if done: order.append(k); continue
    if k in seen: continue
    seen.add(k); stack.append((k, True))
    for _, nk in adj[k]:
      if nk not in seen: stack.append((nk, False))
  for k in order:
    memo[k] = max([memo[nk] + (0 if (nk[0] == k[0] and nk[1] == k[1]) else 1) for _, nk in adj[k]] or [0])
  acts, mn = memo[root], len(m.Al) * len(m.nodes)
  C['max_acts'] = max(C['max_acts'], acts); C['max_acts_over_mn_x100'] = max(C['max_acts_over_mn_x100'], acts * 100 // mn)
  if acts > mn: C['ACTS_GT_MN'] += 1; EX.setdefault('ACTS', (tag, acts, mn))
def gen(mode, N, seed0):
  base = list(instances('motif', 0)); rng = random.Random(seed0)
  for it in range(N):
    if mode == 'motif':
      I0 = rng.choice(base); pred = {a: set(ps) for a, ps in I0['pred'].items()}
      Vs = sorted(pred); n = max(Vs)
      E = {(p, a) for a, ps in pred.items() for p in ps} | {(1, 2)}
      for j in range(rng.randint(1, 3)):
        v = n + 1 + j; others = [u for u in Vs if u != 1]
        for p in rng.sample(others, min(len(others), rng.randint(2, 3))): E.add((p, v))
        if rng.random() < 0.5: E.add((v, rng.choice(others)))
        Vs = Vs + [v]
      I = instance_from_edges(sorted(Vs), sorted(E), 1, 1, 2)
    else:
      import graph as G
      random.seed(seed0 * 100000 + it); nn = rng.randint(9, 12)
      E = G.random_digraph(nn, False); Vs = sorted({1} | {a for e in E for a in e})
      x, y = rng.choice(E); I = instance_from_edges(Vs, E, 1, x, y)
    if I is None or len(I['A']) < 3: continue
    yield I, (mode, seed0, it)
HAND11 = {2: [3], 3: [1, 2], 4: [2, 3], 5: [2, 4, 10], 6: [2, 3], 7: [2, 5, 6], 8: [2, 5, 6], 9: [2, 7, 8], 10: [1, 2], 11: [9, 2]}
def hand11():
  E = sorted({(p, a) for a, ps in HAND11.items() for p in ps} | {(1, 2)})
  return instance_from_edges(list(range(1, 12)), E, 1, 1, 2)
if __name__ == '__main__':
  if sys.argv[1] == 'hand11':
    law(M(hand11()), 'hand11'); print(dict(C)); sys.exit()
  if sys.argv[1] == 'families':
    for kind in ('motif', 'rnd', 'hub'):
      for i, I in enumerate(instances(kind, 300, 7, 0 if kind == 'rnd' else 5)):
        law(M(I), (kind, i))
    print(dict(C))
    for k, v in EX.items(): print(k, str(v)[:400])
    sys.exit()
  for j, (I, tag) in enumerate(gen(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))):
    law(M(I), tag)
    if j % 20 == 19: print(dict(C), flush=True)
  print(dict(C))
  for k, v in EX.items(): print(k, str(v)[:400])
