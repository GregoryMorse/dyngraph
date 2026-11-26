import sys, random, itertools
_root = str(__import__("pathlib").Path(__file__).resolve().parents[2])
sys.path.insert(0, _root)
sys.path.insert(0, __import__("os").path.join(_root, "lnf"))
import graph, dfs
import importlib, os
lnf = importlib.import_module(os.environ.get("LNF_MODULE", "lnf"))

ROOT = 1

def run_sequence(adds, rems, mode="irr", verbose=False):
  """Add edges in `adds` order, then remove in `rems` order; compare after every op.
  Returns None or failure info."""
  pred, succ = {ROOT: set()}, {ROOT: set()}
  d = lnf.init_dfs_with_root(ROOT)
  l = lnf.init_with_root_lnf(ROOT, lnf.init_lnf())
  def offline():
    dfs.do_dfs([ROOT], succ, d[1])
    return lnf.adapt_offline_havlak(lnf.new_algo_loops(succ, d[1]))
  def check(tag, a, b):
    base = offline()
    cur = (list(l[0]), l[1], l[2], l[3])
    if (list(base[0]), base[1], base[2], base[3]) != cur:
      return {"op": (tag, a, b), "succ": {x: sorted(y) for x, y in succ.items()},
              "expected": base, "actual": cur}
    return None
  for a, b in adds:
    for n in (a, b):
      if n not in succ:
        succ[n] = set(); pred[n] = set()
        dfs.add_node_dfs(d[0], d[1], d[2], n)
        lnf.add_node_lnf(n, l[1], l[2])
    succ[a].add(b); pred[b].add(a)
    dfs.do_inc_add_edge_dfs(succ, d[0], d[1], d[2], a, b)
    try:
      lnf.inc_havlak_lnf(a, b, succ, pred, d[0], d[1], l[0], l[1], l[2], l[3])
    except Exception as e:
      return {"op": ("add-exc", a, b), "err": repr(e), "succ": {x: sorted(y) for x, y in succ.items()}}
    f = check("add", a, b)
    if f: return f
  for a, b in rems:
    succ[a].remove(b); pred[b].remove(a)
    try:
      lnf.bind_dec_dfs_lnf(a, b, ROOT, succ, pred, ((d[0], d[1], d[2]), l), None)
    except Exception as e:
      return {"op": ("rem-exc", a, b), "err": repr(e), "succ": {x: sorted(y) for x, y in succ.items()}}
    for n in (a, b):
      if n != ROOT and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0:
        del succ[n]; del pred[n]
        dfs.remove_node_dfs(d[0], d[1], d[2], n)
        lnf.remove_node_lnf(n, l[1], l[2])
    f = check("rem", a, b)
    if f: return f
  return None

if __name__ == "__main__":
  # hypothesis: removing the loop tree edge before the back edge breaks dec
  adds = [(1, 4), (4, 6), (6, 4)]
  rems = [(4, 6), (6, 4), (1, 4)]
  print("case tree-edge-first:", run_sequence(adds, rems))
  # sanity: reverse order (what the harness does)
  print("case reverse-order: ", run_sequence(adds, list(reversed(adds))))
