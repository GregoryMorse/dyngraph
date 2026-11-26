"""SESE mechanism hunt on everywhere-valid (SEM) strong digraphs.

P1: does any SEM digraph (n <= 6) have a block (SCC of D-h, any h) with
    two or more exit vertices?  (SESE says no; certified n <= 5.)
P2: conjecture: in a SEM digraph every vertex with out-degree 1 has
    in-degree 1.  (Would imply SESE: the return vertex r of B^r has
    out-degree 1, in-degree = #exits.)
P3: dual of P2 (in-degree 1 => out-degree 1), by reversal symmetry.

SEM graphs have <= 2(n-1) edges (certified), so enumerate strong digraphs
by edge subsets of bounded size for n = 6 feasibility.
"""
import sys, itertools, time
from proof_probe import sccs, reach, entry_targets, popcount, sem_cond

def strong_graphs_bounded(n, maxedges):
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    P = len(pairs)
    full = (1 << n) - 1
    for k in range(n, maxedges + 1):
        for sub in itertools.combinations(range(P), k):
            rows = [0] * n
            for idx in sub:
                i, j = pairs[idx]
                rows[i] |= 1 << j
            if reach(rows, n, 1, full) != full: continue
            rev = [0] * n
            for i in range(n):
                m = rows[i]
                while m:
                    j = (m & -m).bit_length() - 1
                    m &= m - 1
                    rev[j] |= 1 << i
            if reach(rev, n, 1, full) != full: continue
            yield rows

def run(nmax=6):
    for n in range(2, nmax + 1):
        twoexit = 0
        p2bad = 0
        p3bad = 0
        nsem = 0
        # certified edge bound 2(n-1); scan with one edge of slack to be safe
        for rows in strong_graphs_bounded(n, 2 * (n - 1) + 1):
            if not sem_cond(rows, n): continue
            nsem += 1
            nE = sum(popcount(r) for r in rows)
            assert nE <= 2 * (n - 1), (rows, "edge bound violated")
            full = (1 << n) - 1
            indeg = [0] * n
            for i in range(n):
                m = rows[i]
                while m:
                    j = (m & -m).bit_length() - 1
                    m &= m - 1
                    indeg[j] += 1
            for v in range(n):
                if popcount(rows[v]) == 1 and indeg[v] != 1:
                    p2bad += 1
                    print("P2 FAIL", n, rows, v, flush=True)
                if indeg[v] == 1 and popcount(rows[v]) != 1:
                    p3bad += 1
                    print("P3 FAIL", n, rows, v, flush=True)
            for h in range(n):
                for B in sccs(rows, n, full & ~(1 << h)):
                    if popcount(B) < 1: continue
                    exits = 0
                    m = B
                    while m:
                        u = (m & -m).bit_length() - 1
                        m &= m - 1
                        if rows[u] & ~B:
                            exits += 1
                    if exits >= 2:
                        twoexit += 1
                        print("P1 TWO-EXIT", n, rows, h, hex(B), flush=True)
        print("n=%d sem=%d twoexit=%d p2bad=%d p3bad=%d"
              % (n, nsem, twoexit, p2bad, p3bad), flush=True)

if __name__ == "__main__":
    t0 = time.time()
    run(6)
    print("SESE-PROBE-DONE %.0fs" % (time.time() - t0), flush=True)
