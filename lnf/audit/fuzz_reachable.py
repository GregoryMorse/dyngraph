"""Fuzz inc/dec Havlak LNF in the clean model: every intermediate graph state
keeps all nodes-with-edges reachable from root 1. Adds: (a,b) with a reachable.
Removes: random order, but only edges whose removal preserves reachability
(isolated nodes get pruned as in the harness)."""
import sys, random
_root = str(__import__("pathlib").Path(__file__).resolve().parents[2])
sys.path.insert(0, _root)
sys.path.insert(0, __import__("os").path.join(_root, "lnf"))
import graph, dfs
import importlib, os
lnf = importlib.import_module(os.environ.get("LNF_MODULE", "lnf"))
from order_test import run_sequence

ROOT = 1

def reachable(succ, frm=ROOT):
  seen, stack = {frm}, [frm]
  while stack:
    x = stack.pop()
    for y in succ.get(x, ()):  # succ values are sets
      if y not in seen: seen.add(y); stack.append(y)
  return seen

def gen_adds(nodes, nedges, rng):
  succ = {ROOT: set()}
  adds = []
  avail = [ROOT]
  next_node = 2
  while len(adds) < nedges:
    a = rng.choice(avail)
    # choose target: new node (while budget) or existing
    if next_node <= nodes and rng.random() < 0.4:
      b = next_node; next_node += 1
      succ[b] = set()
      avail.append(b)
    else:
      b = rng.choice(avail)
    if b in succ[a]: continue
    succ[a].add(b)
    adds.append((a, b))
  return adds

def gen_rems(adds, rng):
  succ = {}
  for a, b in adds:
    succ.setdefault(a, set()).add(b); succ.setdefault(b, set())
  edges = list(adds)
  rems = []
  while edges:
    rng.shuffle(edges)
    picked = None
    for i, (a, b) in enumerate(edges):
      succ[a].remove(b)
      # after removal + pruning isolated, all nodes with any edge must be reachable
      pred_cnt = {}
      for x in succ:
        for y in succ[x]: pred_cnt[y] = pred_cnt.get(y, 0) + 1
      seen = reachable(succ)
      ok = all((x in seen) or (len(succ[x]) == 0 and pred_cnt.get(x, 0) == 0) for x in succ)
      if ok:
        picked = i
        break
      succ[a].add(b)
    if picked is None:
      # no reachability-preserving removal; fall back to most recently added
      a, b = edges[-1]
      succ[a].remove(b)
      picked = len(edges) - 1
    rems.append(edges.pop(picked))
  return rems

if __name__ == "__main__":
  seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
  iters = int(sys.argv[2]) if len(sys.argv) > 2 else 300
  nodes = int(sys.argv[3]) if len(sys.argv) > 3 else 8
  nedges = int(sys.argv[4]) if len(sys.argv) > 4 else 14
  rng = random.Random(seed)
  fails = 0
  for it in range(iters):
    adds = gen_adds(nodes, nedges, rng)
    rems = gen_rems(adds, rng)
    r = run_sequence(adds, rems)
    if r:
      fails += 1
      print(f"FAIL iter={it}")
      print("  adds:", adds)
      print("  rems:", rems)
      print("  fail:", {k: v for k, v in r.items() if k not in ('expected','actual')})
      print("  expected:", r.get("expected"))
      print("  actual:  ", r.get("actual"))
      if fails >= 3: break
  print(f"done: {fails} fails / {iters} iters (seed={seed}, n={nodes}, e={nedges})")
