"""Tally inflatable-degree multisets of the n=6 self-cores via the
region-composition sweep (each 0-valid strong digraph exactly once).
Self-check: total self-cores must equal 5306624.  Output: the degree
Counter, and R_2(7) assembled from fibers c = 2..7."""
import sys, time
from collections import Counter
from math import comb
sys.path.insert(0, r"d:\Source\Repos\dyngraph")
import graph_enum as g

t0 = time.time()
tal = Counter()
seen = two = 0
for rows in g.enum_zero_valid_strong(6):
  seen += 1
  if seen % 5000000 == 0:
    print("...", seen, "[%ds]" % (time.time() - t0), flush=True)
  if not g._rows_reducible(rows, 6, 1): continue
  two += 1
  mask = 0
  for v in range(6):
    mask |= rows[v] << (6 * v)
  if g.core_collapse(mask, 6, 0, 2)[1] != 6: continue
  degs = tuple(sorted(g.core_inflatable_degrees(mask, 6, 0, 2)))
  tal[degs] += 1

sc6 = sum(tal.values())
print("swept", seen, "two-valid", two, "selfcores", sc6,
      "check", "OK" if sc6 == 5306624 else "FAIL",
      "[%ds]" % (time.time() - t0), flush=True)
print("DEGS6 =", dict(tal), flush=True)

# R_2(7) from fibers
total = 0
for c in range(2, 6):
  sub = sum(cnt * g.core_fiber(list(degs), 7 - c)
            for degs, cnt in g._sc_core_degrees(c).items())
  total += comb(5, c - 2) * sub
sub6 = sum(cnt * g.core_fiber(list(degs), 1) for degs, cnt in tal.items())
total += comb(5, 4) * sub6
total += g.count_labeled_selfcores(7)
print("R_2(7) =", total, flush=True)
