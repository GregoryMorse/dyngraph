"""Exhaustive small-n verification for BOTH dynamic pipelines: every labeled digraph
on the FIXED labeled vertex set {1..n} (self-loops included, multi-source states
included, the empty graph mask 0 included -- every vertex is initialized up front
and never removed, so each run is literally the update sequence on that labeled
set, nothing skipped) is replayed through the irreducible (Havlak) pipeline and
the reducible pipeline (whose probes reject irreducibility-inducing
insertions/deletions as part of the algorithm; rejections are counted, not
failures, and every deletion-side rejection is cross-checked as NECESSARY against
the independent offline verdict), in two insertion orders (enumeration order and
one deterministic shuffle), with the full offline oracle comparison after every
operation, LIFO deletion of every edge, and the DFS layer's D2/D3 change summary
verified per operation on the reducible pipeline."""
import sys, random
_root = str(__import__("pathlib").Path(__file__).resolve().parents[2])
sys.path.insert(0, _root)
sys.path.insert(0, __import__("os").path.join(_root, "lnf"))
import os
os.environ.setdefault("LNF_MODULE", "lnf_all")
import shrink_driver

def main(n):
  cells = [(a, b) for a in range(1, n + 1) for b in range(1, n + 1)]
  total_graphs, total_replays, failures = 0, 0, 0
  rng = random.Random(0)
  for mask in range(0, 1 << len(cells)):
    edges = [cells[i] for i in range(len(cells)) if (mask >> i) & 1]
    shuffled = list(edges)
    rng.shuffle(shuffled)
    orders = [edges] if shuffled == edges else [edges, shuffled]
    total_graphs += 1
    for order in orders:
      for mode in ("irr", "red"):
        fail = shrink_driver.replay(order, mode, fixed_vertices=n,
                                    check_d2=True)
        total_replays += 1
        if fail is not None:
          failures += 1
          print("FAIL n=%d mode=%s order=%s: %s" % (n, mode, order, fail["op"]))
          if failures >= 5: raise SystemExit("too many failures, aborting")
  print("n=%d: %d labeled digraphs (all on fixed V, incl. multi-source and the empty graph), %d replays oracle-checked per-op, %d failures"
        % (n, total_graphs, total_replays, failures))
  assert failures == 0

if __name__ == "__main__":
  for n in (2, 3, 4):
    main(n)
