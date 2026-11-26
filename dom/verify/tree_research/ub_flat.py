# Targeted search: flat old dominator trees (every idom = root 1) over dense random cycles, delete (1,2).
# Runs ub_laws.law (LISTP, down listed/moved, cycles, termination, correctness) and the ub_beta checks.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import random
import ub_laws, ub_beta
from ub_model import M
from tree_mc import instance_from_edges
def flat(N, seed):
  rng = random.Random(seed)
  for it in range(N):
    n = rng.randint(8, 11); V = list(range(1, n + 1))
    E = {(1, 2)} | {(1, v) for v in rng.sample(V[2:], rng.randint(1, 2))}
    for v in V[1:]:
      for p in rng.sample([u for u in V[1:] if u != v], rng.randint(1, 3)): E.add((p, v))
    I = instance_from_edges(V, sorted(E), 1, 1, 2)
    if I is None or len(I['A']) < 4 or I['z'] != 1: continue
    yield I, ('flat', seed, it)
if __name__ == '__main__':
  for j, (I, tag) in enumerate(flat(int(sys.argv[1]), int(sys.argv[2]))):
    m = M(I); ub_laws.law(m, tag); ub_beta.run(m, tag)
    if j % 20 == 19: print(dict(ub_laws.C), dict(ub_beta.C), flush=True)
  print(dict(ub_laws.C)); print(dict(ub_beta.C))
  for k, v in list(ub_laws.EX.items()) + list(ub_beta.EX.items()):
    if k not in ('V',): print(k, str(v)[:600])
