import sys, random, collections
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[3]))
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parent))
from tree_mc import instance_from_edges, explore, STATS
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[3]))
import graph
R = collections.Counter(); worst = [0, None]
def hub(k, extra, rng):
  r, y = 1, 2; S = list(range(3, k + 3))
  E = {(r, y)} | {(y, v) for v in rng.sample(S, rng.randint(max(1, k - 2), k))}
  for v in rng.sample(S, rng.randint(1, 2)): E.add((r, v))
  for _ in range(extra):
    a, b = rng.choice(S), rng.choice(S)
    if a != b: E.add((a, b))
  E.add((rng.choice(S), y))
  return [r, y] + S, sorted(E), r, (r, y)
def rnd(n, rng):
  E = graph.random_digraph(n, False)
  V = sorted({1} | {a for e in E for a in e})
  return V, E, 1, rng.choice(E)
if __name__ == '__main__':
  mode, n, k, extra = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
  for s in range(n):
    rng = random.Random(s); random.seed(s)
    V, E, r, (x, y) = hub(k, extra, rng) if mode == 'hub' else rnd(k, rng)
    I = instance_from_edges(V, E, r, x, y)
    if I is None or len(I['A']) < 3: continue
    res = explore(I, 300000)
    if isinstance(res, str): R[res] += 1; print('!!', res, 'seed', s); continue
    L, ns, m = res
    R['instances'] += 1; R['A=%d' % m] += 1
    if L > worst[0]: worst = [L, (s, m, ns)]
    if L > m * m: R['pops>m^2'] += 1
    if L > m * (m + 1): R['pops>m(m+1)'] += 1
  print(dict(R), 'WRONG_TERMINAL', STATS['WRONG_TERMINAL'], 'longest', worst)
