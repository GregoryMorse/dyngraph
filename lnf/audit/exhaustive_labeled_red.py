"""Exhaustive suite over LABELED REDUCIBLE single-source digraphs: every
labeled single-source digraph on n vertices (vertex 1 the global source, no
self-loops) that is reducible is replayed through BOTH dynamic pipelines --
two insertion orders, full offline-oracle comparison after every operation,
LIFO deletion of every edge (exactly the exhaustive_noniso.py protocol).

This is the labeled companion to the isomorphism-class suite: at n = 6 the
class enumerators would have to sweep a superfamily of hundreds of millions
of digraphs, but the labeled reducible single-source family is only
S(6) = 2,274,106 graphs (out of 2^25 = 33,554,432 candidate masks), a count
predicted by the exact recurrence in graph_enum._reducible_labeled_system and
confirmed here graph-by-graph.  Reducibility (of the final graph) is decided
by the T1/T2 mask oracle; intermediate replay states may still be irreducible
(edges arrive one at a time), so reducible-pipeline rejections remain
invariant-affirmations, exactly as in the class-based suite.

Usage: python exhaustive_labeled_red.py [n]   (default 5; n=6 takes hours)
"""
import sys, random, time
_os = __import__("os")
_root = str(__import__("pathlib").Path(__file__).resolve().parents[2])
sys.path.insert(0, _root)
sys.path.insert(0, _os.path.join(_root, "lnf"))
_os.environ.setdefault("LNF_MODULE", "lnf_all")
import shrink_driver
import graph_enum

def main(n, progress=100000):
  total = replays = failures = scanned = 0
  rng = random.Random(0)
  t0 = time.time()
  for mask in graph_enum._enum_masks(n, source=True):
    scanned += 1
    if not graph_enum._mask_reducible(mask, n, 0): continue
    succ = graph_enum.mask_to_succ(mask, n)
    edges = sorted((a, b) for a in succ for b in succ[a])
    shuffled = list(edges)
    rng.shuffle(shuffled)
    orders = [edges] if shuffled == edges else [edges, shuffled]
    total += 1
    for order in orders:
      for mode in ("irr", "red"):
        fail = shrink_driver.replay(order, mode)
        replays += 1
        if fail is not None:
          failures += 1
          print("FAIL n=%d mode=%s order=%s: %s" % (n, mode, order, fail["op"]))
          if failures >= 5: raise SystemExit("too many failures, aborting")
    if progress and total % progress == 0:
      print("  ... %d reducible graphs, %d replays (%.0fs)"
            % (total, replays, time.time() - t0), flush=True)
  print("n=%d: %d labeled reducible single-source graphs, %d replays "
        "oracle-checked per-op, %d failures (%.0fs)"
        % (n, total, replays, failures, time.time() - t0), flush=True)
  expected = graph_enum.count_labeled_reducible_single_source(n)
  assert total == expected, (total, expected)
  print("count matches the exact recurrence: S(%d) = %d" % (n, expected),
        flush=True)
  assert failures == 0

if __name__ == "__main__":
  n = int(sys.argv[1]) if len(sys.argv) > 1 else 5
  main(n)
