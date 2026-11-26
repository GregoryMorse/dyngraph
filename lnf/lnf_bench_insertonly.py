"""Isolates the ONE regime where lnf_inc_unionfind.py's fast path could plausibly
beat lnf_red.py asymptotically: a FIXED vertex set (skeleton already built,
untimed) with only additional back/cross/forward edge insertions timed -- no
new vertices, no deletions. lnf_bench_compare.py's bench() mixes vertex growth
in with everything else; vertex growth forces >=1 dfs-tree-edge insertion per
new vertex, which UFHybridLNF.insert_edge unconditionally routes to a full
O(n+m) rebuild (module docstring point 2/'tree-edge/re-hang' branch) -- so ANY
workload that grows the vertex set inherits a rebuild for every single vertex,
independent of delete_prob, and that alone reproduces Theta(n^2) total cost
(same order as recomputing from scratch after every insertion). That is not a
union-find problem, it's a vertex-discovery problem, and mixing it in was
answering a different question than 'is this incremental fast path
asymptotically good.' This file removes that confound.
"""
import os as _os, sys as _sys
_HERE = _os.path.dirname(_os.path.abspath(__file__))
for _p in (_HERE, _os.path.dirname(_HERE)):
  if _p not in _sys.path: _sys.path.insert(0, _p)
del _os, _sys, _HERE, _p
import time, random
import dfs
import lnf_offline
from lnf_common import init_lnf, add_node_lnf
import lnf_red
import lnf_inc_unionfind

def _reachable_from(succ, root):
  seen, stack = {root}, [root]
  while len(stack) != 0:
    x = stack.pop()
    for y in succ[x]:
      if not y in seen: seen.add(y); stack.append(y)
  return seen

def _reducible_with(succ, pred, root, a, b):
  succ2 = {k: set(v) for k, v in succ.items()}
  pred2 = {k: set(v) for k, v in pred.items()}
  succ2[a].add(b); pred2[b].add(a)
  dfs_tree, dfs_int, dfs_revint = dfs.do_dfs([root], succ2)
  return lnf_offline.do_tarjan_is_reducible(pred2, dfs_tree, dfs_int, dfs_revint)

def gen_skeleton(root, n, seed):
  #pure tree: each new vertex attaches under a uniformly random EXISTING vertex.
  #A tree has no back/cross/forward edges at all, so it's trivially reducible;
  #this is the untimed, shared starting state every implementation is seeded
  #with identically.
  rng = random.Random(seed)
  succ, pred = {root: set()}, {root: set()}
  ops = []
  for nxt in range(2, n + 1):
    a = rng.choice(sorted(succ))
    succ[a].add(nxt); succ[nxt] = set()
    pred[nxt] = {a}; pred.setdefault(a, set())
    ops.append(("add", a, nxt))
  return ops, succ, pred

def gen_extra_edges(root, succ, pred, count, seed):
  #additional edges among the ALREADY-FIXED vertex set only -- no new vertices --
  #each kept reducible via the offline oracle (untimed generation side).
  rng = random.Random(seed)
  succ = {k: set(v) for k, v in succ.items()}
  pred = {k: set(v) for k, v in pred.items()}
  verts = sorted(succ)
  ops = []
  tries = 0
  while len(ops) < count and tries < count * 50:
    tries += 1
    a = rng.choice(verts); b = rng.choice(verts)
    if a == b or b in succ[a]: continue
    if not _reducible_with(succ, pred, root, a, b): continue
    succ[a].add(b); pred[b].add(a)
    ops.append(("add", a, b))
  return ops

# ---- lnf_red driver (reuses the same convention as lnf_bench_compare.py) ----
def _red_init(root):
  d = dfs.init_dfs(); dfs.add_node_dfs(*d, root)
  loopcounts, loopheaders, looptypes, loopentries = init_lnf()
  add_node_lnf(root, loopheaders, looptypes)
  return {root: set()}, {root: set()}, d, [loopcounts, loopheaders, looptypes]
def _red_add_vertex(state, a, b):
  succ, pred, d, l = state
  succ[b] = set(); pred[b] = set()
  dfs.add_node_dfs(d[0], d[1], d[2], b)
  add_node_lnf(b, l[1], l[2])
  succ[a].add(b); pred[b].add(a)
  dfs.do_inc_add_edge_dfs(succ, d[0], d[1], d[2], a, b)
  lnf_red.do_inc_reducible_tarjan_lnf(a, b, pred, d[0], d[1], l[0], l[1], l[2])
def _red_add_edge(state, a, b):
  succ, pred, d, l = state
  succ[a].add(b); pred[b].add(a)
  dfs.do_inc_add_edge_dfs(succ, d[0], d[1], d[2], a, b)
  lnf_red.do_inc_reducible_tarjan_lnf(a, b, pred, d[0], d[1], l[0], l[1], l[2])

def run_one(n, extra_count, seed, rebuild_factor=8):
  skel_ops, skel_succ, skel_pred = gen_skeleton(1, n, seed)
  extra_ops = gen_extra_edges(1, skel_succ, skel_pred, extra_count, seed + 999999)

  #seed lnf_red with the skeleton, untimed
  st = _red_init(1)
  for _, a, b in skel_ops: _red_add_vertex(st, a, b)
  t0 = time.perf_counter()
  for _, a, b in extra_ops: _red_add_edge(st, a, b)
  t_red = time.perf_counter() - t0

  #seed UFHybridLNF with the skeleton, untimed
  h = lnf_inc_unionfind.UFHybridLNF(1, rebuild_factor=rebuild_factor)
  for _, a, b in skel_ops: h.insert_edge(a, b)
  fast0, fb0, reb0 = h.fast_path_ops, h.fallback_ops, h.rebuilds
  t0 = time.perf_counter()
  for _, a, b in extra_ops: h.insert_edge(a, b)
  t_uf = time.perf_counter() - t0
  fast = h.fast_path_ops - fast0; fb = h.fallback_ops - fb0; reb = h.rebuilds - reb0

  #naive baseline: full offline recompute from scratch after EVERY extra edge
  #(the trivial non-incremental algorithm; if UF doesn't clear this bar on the
  #extra-edges-only phase, it isn't winning against anything)
  succ = {k: set(v) for k, v in skel_succ.items()}
  pred = {k: set(v) for k, v in skel_pred.items()}
  t0 = time.perf_counter()
  for _, a, b in extra_ops:
    succ[a].add(b); pred[b].add(a)
    dfs_tree, dfs_int, dfs_revint = dfs.do_dfs([1], succ)
    lnf_offline.do_tarjan_loops(pred, dfs_tree, dfs_int, dfs_revint)
  t_naive = time.perf_counter() - t0

  return len(extra_ops), t_red, t_uf, t_naive, fast, fb, reb

def bench(sizes=(20, 40, 80, 160, 320, 640), extra_factor=2.0, seeds=3, rebuild_factor=8):
  #extra_factor: extra edges added = extra_factor * n (so the fixed-vertex-set
  #edge-insertion phase scales WITH n, letting us see per-op cost trend)
  print(f"{'n':>5} {'extra':>6} {'red(s)':>9} {'uf(s)':>9} {'naive(s)':>9} {'fast':>6} {'fb':>5} {'reb':>4} {'uf/red':>7} {'uf_us/op':>9} {'red_us/op':>9}")
  results = []
  for n in sizes:
    extra_count = max(1, int(extra_factor * n))
    tot_extra = tot_red = tot_uf = tot_naive = tot_fast = tot_fb = tot_reb = 0
    for s in range(seeds):
      nextra, t_red, t_uf, t_naive, fast, fb, reb = run_one(n, extra_count, seed=1000 * n + s, rebuild_factor=rebuild_factor)
      tot_extra += nextra; tot_red += t_red; tot_uf += t_uf; tot_naive += t_naive
      tot_fast += fast; tot_fb += fb; tot_reb += reb
    uf_us = 1e6 * tot_uf / max(1, tot_extra)
    red_us = 1e6 * tot_red / max(1, tot_extra)
    results.append((n, tot_extra, tot_red, tot_uf, tot_naive, tot_fast, tot_fb, tot_reb))
    print(f"{n:>5} {tot_extra:>6} {tot_red:>9.4f} {tot_uf:>9.4f} {tot_naive:>9.4f} {tot_fast:>6} {tot_fb:>5} {tot_reb:>4} {tot_uf/tot_red:>7.3f} {uf_us:>9.2f} {red_us:>9.2f}")
  return results

if __name__ == "__main__":
  bench()
