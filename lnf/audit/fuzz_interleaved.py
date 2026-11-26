"""Interleaved add/remove fuzz for dynamic Havlak LNF, clean model
(every state keeps nodes-with-edges reachable from root 1)."""
import sys, random
_root = str(__import__("pathlib").Path(__file__).resolve().parents[2])
sys.path.insert(0, _root)
sys.path.insert(0, __import__("os").path.join(_root, "lnf"))
import graph, dfs
import importlib, os
lnf = importlib.import_module(os.environ.get("LNF_MODULE", "lnf"))

ROOT = 1

def reachable(succ):
  seen, stack = {ROOT}, [ROOT]
  while stack:
    x = stack.pop()
    for y in succ.get(x, ()):
      if y not in seen: seen.add(y); stack.append(y)
  return seen

def clean_ok(succ, pred):
  seen = reachable(succ)
  return all(x in seen or (len(succ[x]) == 0 and len(pred[x]) == 0) for x in succ)

def run(seed, steps, maxnodes, verbose=False):
  rng = random.Random(seed)
  pred, succ = {ROOT: set()}, {ROOT: set()}
  d = lnf.init_dfs_with_root(ROOT)
  l = lnf.init_with_root_lnf(ROOT, lnf.init_lnf())
  history = []
  next_node = 2
  def offline():
    dfs.do_dfs([ROOT], succ, d[1])
    return lnf.adapt_offline_havlak(lnf.new_algo_loops(succ, d[1]))
  for step in range(steps):
    edges = [(a, b) for a in succ for b in succ[a]]
    do_add = len(edges) == 0 or rng.random() < 0.6
    if do_add:
      # candidate adds keeping clean: source must be reachable (or ROOT)
      seen = reachable(succ)
      cands = []
      for _ in range(30):
        a = rng.choice(sorted(seen))
        if next_node <= maxnodes and rng.random() < 0.3:
          b = next_node
        else:
          b = rng.choice(sorted(succ))
        if b not in succ.get(a, set()) or b not in succ:
          cands.append((a, b)); break
      if not cands: continue
      a, b = cands[0]
      for n in (a, b):
        if n not in succ:
          succ[n] = set(); pred[n] = set()
          dfs.add_node_dfs(d[0], d[1], d[2], n)
          lnf.add_node_lnf(n, l[1], l[2])
          if n == next_node: next_node += 1
      succ[a].add(b); pred[b].add(a)
      dfs.do_inc_add_edge_dfs(succ, d[0], d[1], d[2], a, b)
      history.append(("add", a, b))
      try:
        lnf.inc_havlak_lnf(a, b, succ, pred, d[0], d[1], l[0], l[1], l[2], l[3])
      except Exception as e:
        return {"seed": seed, "step": step, "op": ("add-exc", a, b), "err": repr(e), "history": history}
    else:
      rng.shuffle(edges)
      picked = None
      for a, b in edges:
        succ[a].remove(b); pred[b].remove(a)
        if clean_ok(succ, pred):
          picked = (a, b); break
        succ[a].add(b); pred[b].add(a)
      if picked is None: continue
      a, b = picked
      history.append(("rem", a, b))
      try:
        lnf.bind_dec_dfs_lnf(a, b, ROOT, succ, pred, ((d[0], d[1], d[2]), l), None)
      except Exception as e:
        return {"seed": seed, "step": step, "op": ("rem-exc", a, b), "err": repr(e), "history": history}
      for n in (a, b):
        if n != ROOT and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0:
          del succ[n]; del pred[n]
          dfs.remove_node_dfs(d[0], d[1], d[2], n)
          lnf.remove_node_lnf(n, l[1], l[2])
    base = offline()
    cur = (list(l[0]), l[1], l[2], l[3])
    if (list(base[0]), base[1], base[2], base[3]) != cur:
      return {"seed": seed, "step": step, "op": history[-1], "history": history,
              "succ": {x: sorted(y) for x, y in succ.items()},
              "expected": base, "actual": cur}
  return None

if __name__ == "__main__":
  seed0 = int(sys.argv[1]) if len(sys.argv) > 1 else 0
  nseeds = int(sys.argv[2]) if len(sys.argv) > 2 else 50
  steps = int(sys.argv[3]) if len(sys.argv) > 3 else 400
  maxnodes = int(sys.argv[4]) if len(sys.argv) > 4 else 9
  fails = 0
  for s in range(seed0, seed0 + nseeds):
    r = run(s, steps, maxnodes)
    if r:
      fails += 1
      print(f"FAIL seed={s} step={r['step']} op={r['op']}" + (f" err={r.get('err')}" if 'err' in r else ""))
      print("  history:", r["history"])
      if "expected" in r:
        print("  succ:", r["succ"])
        print("  expected:", r["expected"])
        print("  actual:  ", r["actual"])
      if fails >= 3: break
  print(f"done: {fails} fails / {nseeds} seeds x {steps} steps (maxnodes={maxnodes})")
