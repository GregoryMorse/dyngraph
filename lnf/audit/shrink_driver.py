import sys, random, copy
_root = str(__import__("pathlib").Path(__file__).resolve().parents[2])
sys.path.insert(0, _root)
sys.path.insert(0, __import__("os").path.join(_root, "lnf"))
import graph, dfs
import importlib, os
import lnf_verify as _lv
lnf = importlib.import_module(os.environ.get("LNF_MODULE", "lnf_all"))

ROOT = 1

def _parents(d):
  return {v: d[0].pred.get(v) for v in d[1] if v != d[0].virtual_root}

def _check_d2(p0, p1, M, tag):
  #Contract D2 (paper): every changed-parent vertex lies in the contractual
  #subtree (post-repair T(y) for an adopting insertion, pre-deletion T(y) for a
  #tree deletion); non-restructuring updates change no parent (D3)
  changed = {v for v in p1 if p0.get(v) != p1[v]}
  if M is None:
    assert not changed, ("D2/D3 violation", tag, changed)
  else:
    assert changed <= set(M), ("D2 violation", tag, changed, M)

def replay(edges, mode="irr", fixed_vertices=None, check_d2=False):
  """Replay the verification harness on an explicit edge list.
  Returns None if all ok, else failure info dict.
  fixed_vertices=n replays on the FIXED labeled vertex set {1..n}: every
  vertex is initialized up front and never removed, so the run is literally
  the update sequence on that labeled set (empty graph included).
  check_d2 verifies the DFS layer's change summary (Contract D2/D3) around
  every operation."""
  pred, succ = {ROOT: set()}, {ROOT: set()}
  d = lnf.init_dfs_with_root(ROOT)
  l = lnf.init_with_root_lnf(ROOT, lnf.init_lnf())
  if fixed_vertices is not None:
    for n in range(1, fixed_vertices + 1):
      if n == ROOT: continue
      succ[n] = set(); pred[n] = set()
      dfs.add_node_dfs(d[0], d[1], d[2], n)
      lnf.add_node_lnf(n, l[1], l[2])
  def offline():
    dfs.do_dfs([ROOT], succ, d[1])
    if mode == "irr":
      return lnf.adapt_offline_havlak(lnf.new_algo_loops(succ, d[1]))
    else:
      return lnf.adapt_offline_tarjan(lnf.do_tarjan_loops(pred, d[0], d[1], d[2]))
  def compare(base):
    cur = (l[0], l[1], l[2], l[3])
    if mode == "irr":
      return (list(base[0]), base[1], base[2], base[3]) == (list(cur[0]), cur[1], cur[2], cur[3])
    else:
      return base[0] == list(cur[0]) and base[1] == cur[1] and base[2] == cur[2]
  edges = list(edges)
  for i, (a, b) in enumerate(edges):
    for n in (a, b):
      if n not in succ:
        succ[n] = set(); pred[n] = set()
        dfs.add_node_dfs(d[0], d[1], d[2], n)
        lnf.add_node_lnf(n, l[1], l[2])
    p0 = _parents(d) if check_d2 else None
    succ[a].add(b); pred[b].add(a)
    if mode == "red":
      isred = lnf.check_is_reducible(a, b, ROOT, succ, pred, (d[0], d[1], d[2]))
      try:
        incred = lnf.inc_is_reducible(a, b, succ, pred, d[0], d[1], d[2], l[0], l[1], l[2], l[3])
      except Exception as e:
        return {"op": ("add-inccheck-exc", a, b), "i": i, "err": repr(e), "succ": {x: sorted(y) for x, y in succ.items()}}
      if incred != isred:
        return {"op": ("add-cond", a, b), "i": i, "offline_red": isred, "inc_red": incred, "succ": {x: sorted(y) for x, y in succ.items()}}
      if not isred:
        succ[a].remove(b); pred[b].remove(a)
        lnf.dec_is_reducible(a, b, succ, pred, d[0], d[1], d[2], l[0], l[1], l[2], l[3])
        if not lnf.check_is_reducible(a, b, ROOT, succ, pred, (d[0], d[1], d[2])):
          return {"op": ("rem-cond", a, b), "i": i, "succ": {x: sorted(y) for x, y in succ.items()}}
        if check_d2: _check_d2(p0, _parents(d), None, ("rejected-add", a, b))
        continue
      dfs.do_inc_add_edge_dfs(succ, d[0], d[1], d[2], a, b)
      if check_d2:
        p1 = _parents(d)
        adopted = d[0].pred.get(b) == a and p0.get(b) != a
        _check_d2(p0, p1, set(d[0].subTree(b)) if adopted else None, ("add", a, b))
      lnf.do_inc_reducible_tarjan_lnf(a, b, pred, d[0], d[1], l[0], l[1], l[2])
    else:
      dfs.do_inc_add_edge_dfs(succ, d[0], d[1], d[2], a, b)
      if check_d2:
        #D3' on the GENERAL pipeline: the contract check is LNF-independent
        #(parents only) and runs on every accepted operation, including
        #tree-adopting insertions that create irreducibility -- exactly the
        #updates the reducible pipeline rejects and therefore never exercises
        p1 = _parents(d)
        adopted = d[0].pred.get(b) == a and p0.get(b) != a
        _check_d2(p0, p1, set(d[0].subTree(b)) if adopted else None, ("add", a, b))
      try:
        lnf.inc_havlak_lnf(a, b, succ, pred, d[0], d[1], l[0], l[1], l[2], l[3])
      except Exception as e:
        return {"op": ("add-exc", a, b), "i": i, "err": repr(e), "succ": {x: sorted(y) for x, y in succ.items()}}
    try:
      base = offline()
    except ValueError as e:
      #reducible mode: the offline oracle raising Irreducible after an ACCEPTED add
      #means the probe failed to reject an irreducibility-inducing insertion
      return {"op": ("add-oracle-exc", a, b), "i": i, "err": repr(e), "succ": {x: sorted(y) for x, y in succ.items()}}
    if not compare(base):
      return {"op": ("add", a, b), "i": i, "succ": {x: sorted(y) for x, y in succ.items()},
              "expected": base, "actual": (list(l[0]), dict(l[1]), dict(l[2]), dict(l[3]))}
  rem = list(edges)
  ri = 0
  while rem:
    a, b = rem.pop()
    if b not in succ.get(a, set()): continue
    pre_irr = l[0][2]
    p0 = _parents(d) if check_d2 else None
    moved0 = None
    if check_d2:
      moved0 = set(d[0].subTree(b)) if dfs.do_classify_edge(d[0], d[1], a, b) == dfs.TREE_EDGE else None
    succ[a].remove(b); pred[b].remove(a)
    try:
      if mode == "irr":
        lnf.bind_dec_dfs_lnf(a, b, ROOT, succ, pred, ((d[0], d[1], d[2]), l), None)
      else:
        try:
          lnf.bind_dec_dfs_reducible_lnf(a, b, ROOT, succ, pred, ((d[0], d[1], d[2]), l), None)
        except ValueError:
          #deletion-side rejection: the DFS repair would leave the jungle-relative
          #graph irreducible; edge and jungle are restored -- not a failure. The
          #rejection is additionally cross-checked as NECESSARY against the
          #independent offline verdict on the repaired jungle (false positive =>
          #failure), addressing deletion-rejection under-testing
          succ[a].add(b); pred[b].add(a)
          try:
            _lv._crosscheck_rejected_rem(succ, pred, d, a, b)
          except ValueError as e2:
            return {"op": ("rem-false-positive", a, b), "i": ri, "err": repr(e2), "succ": {x: sorted(y) for x, y in succ.items()}}
          continue
      if check_d2:
        _check_d2(p0, _parents(d), moved0, ("rem", a, b))
    except AssertionError:
      raise
    except Exception as e:
      return {"op": ("rem-exc", a, b), "i": ri, "err": repr(e), "succ": {x: sorted(y) for x, y in succ.items()}}
    for n in (a, b):
      if fixed_vertices is not None: continue
      if n != ROOT and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0 and (n != a or a != b):
        if len(succ[n]) == 0 and len(pred[n]) == 0:
          del succ[n]; del pred[n]
          dfs.remove_node_dfs(d[0], d[1], d[2], n)
          lnf.remove_node_lnf(n, l[1], l[2])
    try:
      base = offline()
    except ValueError as e:
      return {"op": ("rem-oracle-exc", a, b), "i": ri, "err": repr(e), "succ": {x: sorted(y) for x, y in succ.items()}}
    if not compare(base):
      return {"op": ("rem", a, b), "i": ri, "pre_irr": pre_irr, "succ": {x: sorted(y) for x, y in succ.items()}, "remaining": list(rem),
              "expected": base, "actual": (list(l[0]), dict(l[1]), dict(l[2]), dict(l[3]))}
    ri += 1
  return None

def gen_edges(seed, nodes, connected, iterations=100):
  random.seed(seed)
  out = []
  for _ in range(iterations):
    out.append(graph.random_digraph(nodes, connected))
  return out

def shrink(edges, mode):
  """delta-debug: try removing edges from the list while failure persists."""
  cur = list(edges)
  assert replay(cur, mode) is not None
  changed = True
  while changed:
    changed = False
    for i in range(len(cur)):
      cand = cur[:i] + cur[i+1:]
      if replay(cand, mode) is not None:
        cur = cand; changed = True; break
  return cur

if __name__ == "__main__":
  mode = sys.argv[1] if len(sys.argv) > 1 else "irr"
  connected = sys.argv[2] == "1" if len(sys.argv) > 2 else False
  nodes = int(sys.argv[3]) if len(sys.argv) > 3 else 10
  seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
  onlyirrpath = len(sys.argv) > 5 and sys.argv[5] == "irrpath"
  found = 0
  for it, edges in enumerate(gen_edges(seed, nodes, connected)):
    fail = replay(edges, mode)
    if fail is not None and onlyirrpath and not fail.get("pre_irr"):
      continue
    if fail is not None:
      print(f"iteration {it}: FAIL {fail['op']} (edges={len(edges)})")
      small = shrink(edges, mode)
      res = replay(small, mode)
      print("  minimal edges:", small)
      print("  failure:", {k: v for k, v in res.items() if k not in ("expected", "actual")})
      if "expected" in res:
        print("  expected:", res["expected"])
        print("  actual:  ", res["actual"])
      found += 1
      if found >= 3: break
