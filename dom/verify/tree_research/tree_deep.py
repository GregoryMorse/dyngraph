import sys, random, collections
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[3]))
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parent))
from tree_mc import instance_from_edges
def motif(k, j, extra, rng):
  # r=1, y=2, a_1..a_k, m, f, e1, e2, c, g
  r, y = 1, 2; nxt = 3
  a = list(range(nxt, nxt + k)); nxt += k
  m, f, e1, e2, c, g = range(nxt, nxt + 6)
  V = [r, y] + a + [m, f, e1, e2, c, g]
  E = {(r, a[0])} | {(a[i], a[i+1]) for i in range(k - 1)} | {(a[-1], m), (a[j-1], f), (f, e1), (f, e2), (m, e1), (m, e2), (e1, c), (e2, c), (r, g), (g, m), (a[0], y), (r, y)}
  E |= {(y, v) for v in V if v not in (r, y)}
  S = [v for v in V if v not in (r, y)]
  for _ in range(extra):
    u, v = rng.choice(S), rng.choice(S)
    if u != v: E.add((u, v))
  return V, sorted(E)
