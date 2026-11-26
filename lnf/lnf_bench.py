"""SPECLNF.md M5 benchmarks: per-operation cost of dynamic LNF maintenance.

Replays identical operation sequences through two implementations -- the frozen
pre-audit root lnf.py ("old") and this package via lnf_all ("new", with the M5(a)
dec-reparent fast path) -- timing the LNF call of every operation, bucketed by the
branch it exercises. Also samples the offline recompute cost (do_dfs + new_algo_loops)
as the from-scratch baseline. Run: python lnf_bench.py [sizes...]
"""
import os as _os, sys as _sys
_HERE = _os.path.dirname(_os.path.abspath(__file__))
for _p in (_HERE, _os.path.dirname(_HERE)):
  if _p not in _sys.path: _sys.path.insert(0, _p)
del _os, _sys, _HERE, _p
import importlib, inspect, random, time
import dfs
import lnf_verify
import lnf_irred
from lnf_offline import new_algo_loops

ROOT = 1

def gen_sequence(n, nedges, seed):
  rng = random.Random(seed)
  adds = lnf_verify.random_reachable_adds(ROOT, n, nedges, rng)
  rems = lnf_verify.random_reachable_removal_order(ROOT, adds, rng)
  return adds, rems

def replay(mod, adds, rems, sample_offline=0, use_hints=True):
  has_cur_edge = use_hints and "cur_edge" in inspect.signature(mod.dec_havlak_lnf).parameters
  succ, pred = {ROOT: set()}, {ROOT: set()}
  d = mod.init_dfs_with_root(ROOT)
  l = mod.init_with_root_lnf(ROOT, mod.init_lnf())
  times = {"inc": [], "dec": [], "dec_repar": [], "offline": []}
  for a, b in adds:
    for nd in (a, b):
      if not nd in succ:
        succ[nd] = set(); pred[nd] = set()
        dfs.add_node_dfs(d[0], d[1], d[2], nd)
        mod.add_node_lnf(nd, l[1], l[2])
    succ[a].add(b); pred[b].add(a)
    dfs.do_inc_add_edge_dfs(succ, d[0], d[1], d[2], a, b)
    t0 = time.perf_counter()
    mod.inc_havlak_lnf(a, b, succ, pred, d[0], d[1], l[0], l[1], l[2], l[3])
    times["inc"].append(time.perf_counter() - t0)
  for i, (a, b) in enumerate(rems):
    cur_edge = dfs.do_classify_edge(d[0], d[1], a, b)
    irr = l[0][2] > 0
    succ[a].remove(b); pred[b].remove(a)
    t0 = time.perf_counter()
    moved = d[0].subTree(b) if has_cur_edge and cur_edge == dfs.TREE_EDGE else None
    dfs.do_dec_remove_edge_dfs(succ, pred, d[0], d[1], d[2], a, b)
    if has_cur_edge:
      mod.dec_havlak_lnf(a, b, cur_edge == dfs.FORWARD_EDGE, succ, pred, d[0], d[1], l[0], l[1], l[2], l[3], cur_edge=cur_edge, moved=moved)
    else:
      mod.dec_havlak_lnf(a, b, cur_edge == dfs.FORWARD_EDGE, succ, pred, d[0], d[1], l[0], l[1], l[2], l[3])
    dt = time.perf_counter() - t0
    times["dec"].append(dt)
    #bucket: deletions that trigger the dec reparent branch with irreducibles present
    if irr and cur_edge in (dfs.TREE_EDGE, dfs.FORWARD_CROSS_EDGE): times["dec_repar"].append(dt)
    if sample_offline and i % sample_offline == 0:
      t0 = time.perf_counter()
      new_algo_loops(succ, dfs.do_dfs([ROOT], succ, d[1])[1])
      times["offline"].append(time.perf_counter() - t0)
    for nd in (a, b):
      if nd != ROOT and nd in succ and len(pred[nd]) == 0 and len(succ[nd]) == 0:
        del succ[nd]; del pred[nd]
        dfs.remove_node_dfs(d[0], d[1], d[2], nd)
        mod.remove_node_lnf(nd, l[1], l[2])
  return times

def us(ts): return "%8.1f us (max %8.1f, n=%5d)" % (1e6 * sum(ts) / max(len(ts), 1), 1e6 * max(ts, default=0), len(ts)) if ts else "       -"

def bench_random(sizes, seeds=(0, 1, 2)):
  old = importlib.import_module("lnf")  #frozen pre-audit root
  new = importlib.import_module("lnf_all")
  for n in sizes:
    agg = {m: {k: [] for k in ("inc", "dec", "dec_repar", "offline")} for m in ("old", "new")}
    lnf_irred.reparent_stats.update(fast=0, slow=0, scanned=0)
    for seed in seeds:
      adds, rems = gen_sequence(n, 3 * n, seed)
      for name, mod in (("old", old), ("new", new)):
        t = replay(mod, adds, rems, sample_offline=10 if name == "new" else 0)
        for k in agg[name]: agg[name][k] += t[k]
    print("n=%d (%d edges x %d seeds)" % (n, 3 * n, len(seeds)))
    for k in ("inc", "dec", "dec_repar", "offline"):
      print("  %-10s old %s | new %s" % (k, us(agg["old"][k]), us(agg["new"][k])))
    print("  reparent_stats (new): %s" % lnf_irred.reparent_stats)

def generate_quadratic_counter_example(k):
  #Ramalingam, "Identifying Loops In Almost Linear Time": Havlak quadratic family
  gsucc = {1: [2]}
  for i in range(2, k + 2):
    gsucc[i] = [i + 1, 2 * k + 3 - i] if 2 * k + 3 != i else [i + 1]
  for i in range(k + 2, 2 * k + 2):
    gsucc[i] = [i + 1]
  for i in range(2 * k + 2, 3 * k + 2):
    gsucc[i] = [i + 1, 2 * (2 * k + 2) - i - 1]
  gsucc[3 * k + 2] = []
  return gsucc

def bench_ramalingam(ks):
  new = importlib.import_module("lnf_all")
  for k in ks:
    gsucc = generate_quadratic_counter_example(k)
    adds = [(a, b) for a in sorted(gsucc) for b in gsucc[a]]
    t0 = time.perf_counter()
    times = replay(new, adds, [])
    total = time.perf_counter() - t0
    print("ramalingam k=%4d (n=%5d): dynamic insert total %7.3f s, mean %s" % (k, 3 * k + 2, total, us(times["inc"])))

def bench_leaf_removal(sizes, rounds=200):
  #SPECLNF.md M5(a) adversary: wide star + one irreducible region; removing the tree
  #edge to a leaf makes dec's reparent top = lca land at the virtual root, so the
  #legacy scan visits the whole jungle while the moved set is the single leaf.
  new = importlib.import_module("lnf_all")
  for n in sizes:
    row = {}
    for name, mod, hints in (("nohints", new, False), ("hints", new, True)): #clean ablation: same implementation, candidate hints off/on
      succ, pred = {ROOT: set()}, {ROOT: set()}
      d = mod.init_dfs_with_root(ROOT)
      l = mod.init_with_root_lnf(ROOT, mod.init_lnf())
      def add(a, b):
        for nd in (a, b):
          if not nd in succ:
            succ[nd] = set(); pred[nd] = set()
            dfs.add_node_dfs(d[0], d[1], d[2], nd)
            mod.add_node_lnf(nd, l[1], l[2])
        succ[a].add(b); pred[b].add(a)
        dfs.do_inc_add_edge_dfs(succ, d[0], d[1], d[2], a, b)
        mod.inc_havlak_lnf(a, b, succ, pred, d[0], d[1], l[0], l[1], l[2], l[3])
      for a, b in [(1, 2), (2, 3), (3, 4), (4, 3), (2, 4)]: add(a, b)  #irreducible {3,4}
      for i in range(5, n + 5): add(1, i)
      assert l[0][2] > 0
      leaf, ts = n + 4, []
      for _ in range(rounds):
        succ[1].remove(leaf); pred[leaf].remove(1)
        cur_edge = dfs.TREE_EDGE
        moved = d[0].subTree(leaf)
        dfs.do_dec_remove_edge_dfs(succ, pred, d[0], d[1], d[2], 1, leaf)
        t0 = time.perf_counter()
        if hints: mod.dec_havlak_lnf(1, leaf, False, succ, pred, d[0], d[1], l[0], l[1], l[2], l[3], cur_edge=cur_edge, moved=moved)
        else: mod.dec_havlak_lnf(1, leaf, False, succ, pred, d[0], d[1], l[0], l[1], l[2], l[3])
        ts.append(time.perf_counter() - t0)
        del succ[leaf]; del pred[leaf]
        dfs.remove_node_dfs(d[0], d[1], d[2], leaf)
        mod.remove_node_lnf(leaf, l[1], l[2])
        add(1, leaf)
      row[name] = ts
    print("leaf-removal n=%5d: dec LNF no-hints %s | hints %s" % (n, us(row["nohints"]), us(row["hints"])))

if __name__ == "__main__":
  sizes = [int(s) for s in __import__("sys").argv[1:]] or [50, 100, 200, 400]
  print("== random reachable sequences (adds then arbitrary-order removes) ==")
  bench_random(sizes)
  print("== leaf tree-edge removal adversary (reparent top = virtual root) ==")
  bench_leaf_removal([400, 1600, 6400, 25600])
  print("== Ramalingam quadratic family (incremental build) ==")
  bench_ramalingam([100, 200, 400, 800])
