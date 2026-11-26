# Decremental SGL variants against rebuilding from scratch (Lengauer-Tarjan), on sparse CFG-like graphs.
#
# dominators.py / graph.py are read-only inputs; tree_meet.py supplies the repaired TREE-MEET loop.
# Every method deletes the SAME random edge sequence from the SAME start graph; the final tree and J-edges of
# every method are checked against a fresh Lengauer-Tarjan run (check_dom), so a timing is only printed for a
# correct run.  Wall-clock Python, single process, no memory growth beyond one graph.
#
# Usage (from dom/):  python -I tools/bench_rebuild.py N DELETIONS SEED [shape]
#   shape = cfg (default: chain + forward skips + a few back edges, structured-code like)
#         | rand (graph.random_digraph-like uniform random edges, average out-degree 2)
import sys, pathlib, random, time, collections
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import dominators as D
import tree_meet as TM

sys.setrecursionlimit(1000000)

def make_graph(n, shape, rng):
  succ = {v: set() for v in range(1, n + 1)}
  if shape == 'cfg':
    for v in range(1, n): succ[v].add(v + 1)
    for v in range(1, n):
      if rng.random() < 0.35: succ[v].add(min(n, v + rng.randint(2, 6)))          # forward skips (if/else joins)
      if rng.random() < 0.08: succ[v].add(max(2, v - rng.randint(1, 12)))        # back edges (loops)
  else:
    for v in range(1, n): succ[v].add(rng.randint(v + 1, min(n, v + 8)))          # keep everything reachable
    for _ in range(n):
      a, b = rng.randint(1, n), rng.randint(2, n)
      if a != b: succ[a].add(b)
  for v in succ: succ[v].discard(v)
  return succ

def build(succ):
  pred = {v: set() for v in succ}
  for a in succ:
    for b in succ[a]: pred[b].add(a)
  tree = D.tarjan_doms(1, succ)
  return pred, tree, D.get_j_edges(succ, tree)

def run_dynamic(succ0, dels, method, meet):
  succ = {v: set(s) for v, s in succ0.items()}
  pred, tree, jsucc = build(succ)
  TM.STATS.clear(); TM.CHECK = False; TM.MEET = meet
  if method == D.METHOD_TREE_SGL: TM.install()
  t0 = time.perf_counter()
  for a, b in dels:
    succ[a].remove(b); pred[b].remove(a)
    D.dec_dom_sreedhar_gao_lee(succ, pred, tree, jsucc, None, None, None, a, b, method)
  dt = time.perf_counter() - t0
  if method == D.METHOD_TREE_SGL: TM.uninstall()
  D.check_dom(1, succ, tree, jsucc)
  return dt, dict(TM.STATS)

def run_rebuild(succ0, dels):
  succ = {v: set(s) for v, s in succ0.items()}
  t0 = time.perf_counter()
  for a, b in dels:
    succ[a].remove(b)
    tree = D.tarjan_doms(1, succ)
    j = D.get_j_edges(succ, tree)
  return time.perf_counter() - t0

if __name__ == '__main__':
  n, k, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
  shape = sys.argv[4] if len(sys.argv) > 4 else 'cfg'
  rng = random.Random(seed)
  succ0 = make_graph(n, shape, rng)
  edges = [(a, b) for a in succ0 for b in succ0[a]]
  m = len(edges)
  dels = rng.sample(edges, min(k, m))
  print(f'shape={shape} n={n} m={m} deletions={len(dels)} seed={seed}')
  rows = [('rebuild (Lengauer-Tarjan + J-edges)', run_rebuild(succ0, dels), {}),]
  for name, method, meet in (('SGL-ORIG (set iteration, original)', D.METHOD_SGL_ORIGINAL, True),
                             ('SGL-MON (monitor-narrowed sets)', D.METHOD_SGL, True),
                             ('TREE (unpatched rule)', D.METHOD_TREE_SGL, False),
                             ('TREE-MEET (repaired)', D.METHOD_TREE_SGL, True),
                             ('local Tarjan recompute (METHOD_TARJAN)', D.METHOD_TARJAN, True)):
    dt, st = run_dynamic(succ0, dels, method, meet)
    rows.append((name, dt, st))
  base = rows[0][1]
  for name, dt, st in rows:
    print(f'{name:42s} {1000 * dt / len(dels):9.3f} ms/deletion   x{dt / base:6.2f} of rebuild   {st if st else ""}')
