"""Exhaustive suite over NON-ISOMORPHIC CFGs: every isomorphism class of
control-flow graphs on n vertices (distinguished entry, self-loops included,
entry-preserving isomorphism) is replayed through BOTH dynamic pipelines exactly
as in exhaustive_small.py -- two insertion orders, full offline-oracle comparison
after every operation, LIFO deletion of every edge; reducible-pipeline probes
reject irreducibility-inducing operations as part of the algorithm (rejections
are counted as invariant-affirmations, not failures). The classes are generated
by the vertex-augmentation enumerator in graph_enum.py (repo root).

Enumerating up to isomorphism instead of over labeled masks is what lifts the
exhaustive horizon from n=4 to n=5: the labeled space at n=5 has 2^25 masks,
while there are 1,014,416 CFG classes (32,404 without self-loops). Intermediate
replay states still exercise multi-source jungles (edges arrive one at a time,
and the shuffled order disconnects the entry), so the suite complements -- not
replaces -- the all-labeled-digraph suite at n<=4.

Each class is also tested for reducibility by an independent textbook oracle
(T1/T2 collapsibility, Hecht--Ullman), reporting the reducible-class count per n
-- the reducibility axis of the enumeration (cross-validated against the
repository's offline Tarjan check via validate_t1t2()).

Usage: python exhaustive_noniso.py [max_n] [--simple]
  max_n    largest n (default 5)
  --simple restrict n=5 to self-loop-free classes (32,404; the full loopy
           family at n=5 takes a few hours)
"""
import sys, random, time
_os = __import__("os")
_root = str(__import__("pathlib").Path(__file__).resolve().parents[2])
sys.path.insert(0, _root)
sys.path.insert(0, _os.path.join(_root, "lnf"))
_os.environ.setdefault("LNF_MODULE", "lnf_all")
import shrink_driver
import graph_enum

def t1t2_reducible(succ, entry=1):
  #textbook offline oracle, independent of the repository's DFS machinery:
  #a single-entry flowgraph is reducible iff T1 (delete self-loop) and T2
  #(contract a non-entry vertex with a unique predecessor) collapse it to the
  #entry alone
  g = {v: set(ws) - {v} for v, ws in succ.items()}
  pred = {v: set() for v in g}
  for v, ws in g.items():
    for w in ws: pred[w].add(v)
  work = True
  while work:
    work = False
    for v in [u for u in g if u != entry and len(pred[u]) == 1]:
      p = next(iter(pred[v]))
      g[p].discard(v)
      for w in g[v]:
        pred[w].discard(v)
        if w != p: g[p].add(w); pred[w].add(p)
      del g[v]; del pred[v]
      work = True
  return len(g) == 1

def validate_t1t2(n=4):
  #cross-validate T1/T2 against the repository's offline Tarjan reducibility
  #check on every labeled digraph on n vertices that is connected from entry 1
  import dfs
  from lnf_offline import do_tarjan_is_reducible
  cells = [(a, b) for a in range(1, n + 1) for b in range(1, n + 1)]
  checked = 0
  for mask in range(1 << len(cells)):
    succ = {v: set() for v in range(1, n + 1)}
    for i in range(len(cells)):
      if (mask >> i) & 1: succ[cells[i][0]].add(cells[i][1])
    seen, stack = {1}, [1]
    while stack:
      for w in succ[stack.pop()]:
        if w not in seen: seen.add(w); stack.append(w)
    if len(seen) != n: continue
    pred = {v: set() for v in succ}
    for v, ws in succ.items():
      for w in ws: pred[w].add(v)
    d = dfs.do_dfs([1], succ)
    pred0 = dict(pred); pred0[0] = set()
    assert do_tarjan_is_reducible(pred0, d[0], d[1], d[2]) == t1t2_reducible(succ), (n, mask)
    checked += 1
  print("t1t2 oracle cross-validated on %d labeled entry-connected digraphs (n=%d)" % (checked, n))

def main(n, loops=True, progress=50000):
  total, total_replays, failures, reducible = 0, 0, 0, 0
  rng = random.Random(0)
  t0 = time.time()
  for succ in graph_enum.enum_nonisomorphic_cfgs(n, loops=loops):
    edges = sorted((a, b) for a in succ for b in succ[a])
    shuffled = list(edges)
    rng.shuffle(shuffled)
    orders = [edges] if shuffled == edges else [edges, shuffled]
    total += 1
    if t1t2_reducible(succ): reducible += 1
    for order in orders:
      for mode in ("irr", "red"):
        fail = shrink_driver.replay(order, mode)
        total_replays += 1
        if fail is not None:
          failures += 1
          print("FAIL n=%d mode=%s order=%s: %s" % (n, mode, order, fail["op"]))
          if failures >= 5: raise SystemExit("too many failures, aborting")
    if progress and total % progress == 0:
      print("  ... %d classes, %d replays (%.0fs)" % (total, total_replays, time.time() - t0), flush=True)
  print("n=%d%s: %d CFG classes (%d reducible), %d replays oracle-checked per-op, %d failures (%.0fs)"
        % (n, "" if loops else " (no self-loops)", total, reducible, total_replays, failures, time.time() - t0), flush=True)
  assert failures == 0

if __name__ == "__main__":
  max_n = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 5
  simple5 = "--simple" in sys.argv
  validate_t1t2(3)
  for n in range(2, max_n + 1):
    main(n, loops=not (simple5 and n == 5))
