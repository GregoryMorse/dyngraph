"""Extended n = 6 region-composition sweep: s-core degree data for ALL
s = 2..6 (marked sets M of size s-1 drawn from the valid marks), plus
R_s(6) cross-checks against the known values.

For each 0-valid strong 6-vertex digraph (each materialized exactly once):
  - validity bits of vertices 1..5 (5 tests)
  - R_s tallies: pairs (D, M) with |M| = s-1, M all-valid
      => R_s(6) = pairs / C(5, s-1)
  - for each all-valid M with |M| >= 1: if (D, 0, M) is its own core,
    tally its inflatable degree multiset under key (s, degs)

Output: R_s checks, SC_s(6) totals, and the degree tables (printed as
Python dicts, one per s).
"""
import sys, time
from collections import Counter
from math import comb
sys.path.insert(0, r"d:\Source\Repos\dyngraph")
import graph_enum as g

t0 = time.time()
tal = {s: Counter() for s in range(2, 7)}
pairs = [0] * 7            # pairs[s] = #(D, M) with |M| = s-1 all valid
seen = 0

# enumerate submasks of v with >= 1 bit
def submasks(v):
    m = v
    while m:
        yield m
        m = (m - 1) & v

for rows in g.enum_zero_valid_strong(6):
    seen += 1
    if seen % 2000000 == 0:
        print("...", seen, "[%ds]" % (time.time() - t0), flush=True)
    vbits = 0
    for x in range(1, 6):
        if g._rows_reducible(rows, 6, x):
            vbits |= 1 << x
    pairs[1] += 1
    if not vbits:
        continue
    mask = 0
    for v in range(6):
        mask |= rows[v] << (6 * v)
    for M in submasks(vbits):
        s = 1 + bin(M).count("1")
        pairs[s] += 1
        if g.core_collapse(mask, 6, 0, M)[1] != 6:
            continue
        degs = tuple(sorted(g.core_inflatable_degrees(mask, 6, 0, M)))
        tal[s][degs] += 1

print("swept", seen, "[%ds]" % (time.time() - t0), flush=True)
known = [None, 43242106, 16481768, 5539914, 2025432, 904566, 500916]
for s in range(1, 7):
    q, r = divmod(pairs[s], comb(5, s - 1))
    ok = (r == 0 and q == known[s])
    print(f"R_{s}(6) = {q} (pairs {pairs[s]}, rem {r})",
          "OK" if ok else "FAIL", flush=True)
for s in range(2, 7):
    tot = sum(tal[s].values())
    q, r = divmod(tot, comb(5, s - 1))
    print(f"SC_{s}(6): (D,M)-pairs = {tot}, fixed-marks = {q} rem {r}",
          flush=True)
for s in range(2, 7):
    print(f"DEGS6_S{s} =", dict(tal[s]), flush=True)
print("done [%ds]" % (time.time() - t0), flush=True)
