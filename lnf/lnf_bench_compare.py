"""Timing comparison: lnf_red.py (DFS-tree-anchored Havlak, reducible-only path)
vs. lnf_dom.py (dominator-tree-anchored, this package's new construction) vs.
lnf_inc_unionfind.py's UFHybridLNF (budgeted union-find hybrid), driven through
byte-identical random reachable-model operation sequences.

Candidate (add/remove) sequences are generated from a plain reference succ/pred
mirror that no implementation ever touches -- so all three replay the exact same
proposals regardless of their own internal accept/reject timing, and any drift
between them (there should be none; all three are independently oracle-verified
to agree on every accept/reject decision) would show up as a wall-clock-irrelevant
correctness bug, not a benchmark artifact. Each implementation is driven through
its own NATIVE single-call idiom (not lnf_verify.py's probe-then-commit wrapper),
because that is how a real consumer would actually use each library.
"""
import os as _os, sys as _sys
_HERE = _os.path.dirname(_os.path.abspath(__file__))
for _p in (_HERE, _os.path.dirname(_HERE)):
  if _p not in _sys.path: _sys.path.insert(0, _p)
del _os, _sys, _HERE, _p
import time, random
import dfs
import dominators
import lnf_offline
from lnf_common import init_lnf, add_node_lnf, remove_node_lnf
import lnf_red
import lnf_dom
import lnf_inc_unionfind

def _reachable_from(succ, root):
  seen, stack = {root}, [root]
  while len(stack) != 0:
    x = stack.pop()
    for y in succ[x]:
      if not y in seen: seen.add(y); stack.append(y)
  return seen

def _reducible_with(succ, pred, root, a, b):
  #One-time (untimed) generation-side oracle check: the three drivers below all
  #use each implementation's COMMITTING single-call API (irreducible_is_error's
  #default True), which raises on a rejection rather than reporting one -- so the
  #reference sequence must only ever propose edges that keep the graph reducible.
  succ2 = {k: set(v) for k, v in succ.items()}
  pred2 = {k: set(v) for k, v in pred.items()}
  succ2.setdefault(a, set()); succ2.setdefault(b, set())
  pred2.setdefault(a, set()); pred2.setdefault(b, set())
  succ2[a].add(b); pred2[b].add(a)
  dfs_tree, dfs_int, dfs_revint = dfs.do_dfs([root], succ2)
  return lnf_offline.do_tarjan_is_reducible(pred2, dfs_tree, dfs_int, dfs_revint)

def gen_ops(root, maxnodes, steps, seed, add_prob=0.6):
  #Pure reference generator (SPECLNF reachable model): every candidate edge keeps
  #every node reachable from root AND keeps the graph reducible; removal
  #candidates keep the reachable invariant too (deletion never breaks
  #reducibility for these algorithms, so no oracle check is needed there).
  #Never calls into any of the three implementations -- output is a plain list of
  #("add"|"rem", a, b) tuples, replayed identically against all three below.
  rng = random.Random(seed)
  succ, pred = {root: set()}, {root: set()}
  next_node = 2
  ops = []
  for _ in range(steps):
    edges = [(a, b) for a in succ for b in succ[a]]
    if len(edges) == 0 or rng.random() < add_prob:
      seen, ab = _reachable_from(succ, root), None
      for _try in range(30):
        a = rng.choice(sorted(seen))
        b = next_node if (next_node <= maxnodes and rng.random() < 0.3) else rng.choice(sorted(succ))
        if (not b in succ or not b in succ[a]) and _reducible_with(succ, pred, root, a, b): ab = (a, b); break
      if ab is None: continue
      a, b = ab
      for n in (a, b):
        if not n in succ: succ[n] = set(); pred[n] = set()
      is_new = b == next_node
      succ[a].add(b); pred[b].add(a)
      if is_new: next_node += 1
      ops.append(("add", a, b))
    else:
      rng.shuffle(edges)
      picked = None
      for a, b in edges:
        succ[a].remove(b); pred[b].remove(a)
        seen = _reachable_from(succ, root)
        if all(x in seen or (len(succ[x]) == 0 and len(pred[x]) == 0) for x in succ): picked = (a, b); break
        succ[a].add(b); pred[b].add(a)
      if picked is None: continue
      a, b = picked
      for n in (a, b): #node pruning for isolated non-root vertices, mirroring the three impls
        if n != root and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0:
          del succ[n]; del pred[n]
      ops.append(("rem", a, b))
  return ops

# ---- lnf_red.py driver (DFS-tree Havlak, reducible-only entry points) ----
def _red_init(root):
  d = dfs.init_dfs(); dfs.add_node_dfs(*d, root)
  loopcounts, loopheaders, looptypes, loopentries = init_lnf()
  add_node_lnf(root, loopheaders, looptypes)
  return {root: set()}, {root: set()}, d, [loopcounts, loopheaders, looptypes]
def _red_add(state, a, b):
  succ, pred, d, l = state
  for n in (a, b):
    if not n in succ:
      succ[n] = set(); pred[n] = set()
      dfs.add_node_dfs(d[0], d[1], d[2], n)
      add_node_lnf(n, l[1], l[2])
  succ[a].add(b); pred[b].add(a)
  dfs.do_inc_add_edge_dfs(succ, d[0], d[1], d[2], a, b)
  lnf_red.do_inc_reducible_tarjan_lnf(a, b, pred, d[0], d[1], l[0], l[1], l[2])
def _red_rem(root, state, a, b):
  succ, pred, d, l = state
  cur_edge = dfs.do_classify_edge(d[0], d[1], a, b)
  moved = d[0].subTree(b) if cur_edge == dfs.TREE_EDGE else None
  succ[a].remove(b); pred[b].remove(a)
  dfs.do_dec_remove_edge_dfs(succ, pred, d[0], d[1], d[2], a, b)
  lnf_red.do_dec_reducible_tarjan_lnf(a, b, cur_edge == dfs.FORWARD_EDGE, pred, d[0], d[1], l[0], l[1], l[2], moved=moved)
  for n in (a, b):
    if n != root and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0:
      del succ[n]; del pred[n]
      dfs.remove_node_dfs(d[0], d[1], d[2], n)
      remove_node_lnf(n, l[1], l[2])

# ---- lnf_dom.py driver ----
def _dom_init(root):
  return {root: set()}, {root: set()}, lnf_dom.init_dom_lnf(root)
def _dom_add(state, a, b):
  succ, pred, l = state
  dom_tree, jsucc, dfs_tree, dfs_int, dfs_revint, loopcounts, loopheaders, looptypes = l
  for n in (a, b):
    if not n in succ: succ[n] = set(); pred[n] = set()
  succ[a].add(b); pred[b].add(a)
  lnf_dom.inc_dom_lnf(succ, pred, dom_tree, jsucc, dfs_tree, dfs_int, dfs_revint, loopcounts, loopheaders, looptypes, a, b)
def _dom_rem(root, state, a, b):
  succ, pred, l = state
  dom_tree, jsucc, dfs_tree, dfs_int, dfs_revint, loopcounts, loopheaders, looptypes = l
  succ[a].remove(b); pred[b].remove(a)
  orphaned = lnf_dom.dec_dom_lnf(succ, pred, dom_tree, jsucc, dfs_tree, dfs_int, dfs_revint, loopcounts, loopheaders, looptypes, a, b)
  for n in orphaned: lnf_dom.remove_node_dom_lnf(n, loopheaders, looptypes)
  for n in (a, b):
    if n != root and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0:
      del succ[n]; del pred[n]
      if n in dom_tree.pred: dom_tree.remove_node(n); jsucc.pop(n, None)
      dfs.remove_node_dfs(dfs_tree, dfs_int, dfs_revint, n)

# ---- dominators-only driver (no LNF at all): isolates the pure dominator-tree
# ---- maintenance cost, to check whether lnf_dom.py's bundled (dom+LNF) cost beats
# ---- the realistic alternative of maintaining a separate dominator tree AND a
# ---- separate lnf_red.py instance side by side (the actual choice facing a
# ---- consumer -- e.g. SSA construction -- that needs a dominator tree anyway).
def _domonly_init(root):
  dom_tree, jsucc = dominators.init_dom(root)
  dfs_tree, dfs_int, dfs_revint = dfs.init_dfs()
  dfs.add_node_dfs(dfs_tree, dfs_int, dfs_revint, root)
  return {root: set()}, {root: set()}, dom_tree, jsucc, dfs_tree, dfs_int, dfs_revint
def _domonly_add(state, a, b):
  succ, pred, dom_tree, jsucc, dfs_tree, dfs_int, dfs_revint = state
  for n in (a, b):
    if not n in succ: succ[n] = set(); pred[n] = set()
  succ[a].add(b); pred[b].add(a)
  for n in (a, b):
    if n not in dfs_int: dfs.add_node_dfs(dfs_tree, dfs_int, dfs_revint, n)
  dfs.do_inc_add_edge_dfs(succ, dfs_tree, dfs_int, dfs_revint, a, b)
  dominators.inc_dom_sreedhar_gao_lee(succ, dom_tree, jsucc, a, b)
def _domonly_rem(root, state, a, b):
  succ, pred, dom_tree, jsucc, dfs_tree, dfs_int, dfs_revint = state
  succ[a].remove(b); pred[b].remove(a)
  dfs.do_dec_remove_edge_dfs(succ, pred, dfs_tree, dfs_int, dfs_revint, a, b)
  dominators.dec_dom_sreedhar_gao_lee(succ, pred, dom_tree, jsucc, dfs_tree, dfs_int, {}, a, b, dominators.METHOD_LNF)
  for n in (a, b):
    if n != root and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0:
      del succ[n]; del pred[n]
      if n in dom_tree.pred: dom_tree.remove_node(n); jsucc.pop(n, None)
      dfs.remove_node_dfs(dfs_tree, dfs_int, dfs_revint, n)

# ---- lnf_inc_unionfind.py driver ----
def _uf_add(h, a, b):
  h.insert_edge(a, b)
def _uf_rem(root, h, a, b):
  h.succ[a].discard(b); h.pred[b].discard(a)
  h.delete_edge(a, b)
  for n in (a, b):
    if n != root and n in h.succ and len(h.pred[n]) == 0 and len(h.succ[n]) == 0:
      h.remove_node(n)

def run_one(root, maxnodes, steps, seed, rebuild_factor=8, add_prob=0.6):
  ops = gen_ops(root, maxnodes, steps, seed, add_prob=add_prob)
  #lnf_red
  st = _red_init(root)
  t0 = time.perf_counter()
  for op, a, b in ops:
    if op == "add": _red_add(st, a, b)
    else: _red_rem(root, st, a, b)
  t_red = time.perf_counter() - t0
  #lnf_dom
  st = _dom_init(root)
  t0 = time.perf_counter()
  for op, a, b in ops:
    if op == "add": _dom_add(st, a, b)
    else: _dom_rem(root, st, a, b)
  t_dom = time.perf_counter() - t0
  #dominators-only (no LNF)
  st = _domonly_init(root)
  t0 = time.perf_counter()
  for op, a, b in ops:
    if op == "add": _domonly_add(st, a, b)
    else: _domonly_rem(root, st, a, b)
  t_domonly = time.perf_counter() - t0
  #lnf_inc_unionfind
  h = lnf_inc_unionfind.UFHybridLNF(root, rebuild_factor=rebuild_factor)
  t0 = time.perf_counter()
  for op, a, b in ops:
    if op == "add": _uf_add(h, a, b)
    else: _uf_rem(root, h, a, b)
  t_uf = time.perf_counter() - t0
  return len(ops), t_red, t_dom, t_domonly, t_uf, h.rebuilds

def bench(sizes=(20, 40, 80, 160, 320), steps_per_size=4000, seeds=3, rebuild_factor=8, add_prob=0.6):
  print(f"{'n':>5} {'ops':>6} {'red(s)':>9} {'dom(s)':>9} {'domonly(s)':>10} {'uf(s)':>9} {'rebuilds':>9} {'dom/red':>8} {'uf/red':>7} {'dom/(domonly+red)':>18}")
  results = []
  for n in sizes:
    tot_ops = tot_red = tot_dom = tot_domonly = tot_uf = tot_reb = 0
    for s in range(seeds):
      nops, t_red, t_dom, t_domonly, t_uf, rebuilds = run_one(1, n, steps_per_size, seed=1000 * n + s, rebuild_factor=rebuild_factor, add_prob=add_prob)
      tot_ops += nops; tot_red += t_red; tot_dom += t_dom; tot_domonly += t_domonly; tot_uf += t_uf; tot_reb += rebuilds
    row = (n, tot_ops, tot_red, tot_dom, tot_domonly, tot_uf, tot_reb)
    results.append(row)
    print(f"{n:>5} {tot_ops:>6} {tot_red:>9.4f} {tot_dom:>9.4f} {tot_domonly:>10.4f} {tot_uf:>9.4f} {tot_reb:>9} {tot_dom/tot_red:>8.3f} {tot_uf/tot_red:>7.3f} {tot_dom/(tot_domonly+tot_red):>18.3f}")
  return results

if __name__ == "__main__":
  bench()
