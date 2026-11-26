"""Tabulate the sub-configurations of the peel(=>) hierarchy argument.

For D strong reducible at h and at x, B the block of the h-decomposition
containing x (entry b != x): consider T' = SCC of D - x containing b.
Cases: h in T' or not; visible B-side entry into T' cap B (edge from
(B \\ T') u {x} into T' cap B); dying exit (u in B \\ T' \\ {x} with an
out-edge leaving B).  The Gap Lemma proves (h in T') => not both.
Question: does (h not in T') ever coexist with a visible entry, or with
a dying exit, or both?
"""
import sys, time
sys.path.insert(0, r"d:\Source\Repos\dyngraph")
from proof_probe import sccs, reach, entry_targets, popcount, reducible, \
    strong_graphs

def run(nmax=5):
    from collections import Counter
    freq = Counter()
    for n in range(3, nmax + 1):
        for rows in strong_graphs(n):
            full = (1 << n) - 1
            rev = [0] * n
            for i in range(n):
                m = rows[i]
                while m:
                    j = (m & -m).bit_length() - 1
                    m &= m - 1
                    rev[j] |= 1 << i
            for h in range(n):
                if not reducible(rows, n, h): continue
                for B in sccs(rows, n, full & ~(1 << h)):
                    if popcount(B) < 2: continue
                    tg = entry_targets(rows, n, B, 1 << h,
                                       full & ~(1 << h))
                    b = tg.bit_length() - 1
                    m2 = B & ~(1 << b)
                    while m2:
                        x = (m2 & -m2).bit_length() - 1
                        m2 &= m2 - 1
                        if not reducible(rows, n, x): continue
                        alive = full & ~(1 << x)
                        # T' = SCC of b in D - x
                        tprime = None
                        for c in sccs(rows, n, alive):
                            if (c >> b) & 1:
                                tprime = c; break
                        hin = bool((tprime >> h) & 1)
                        # visible B-side entry into T' cap B
                        vis = False
                        srcs = (B & ~tprime) | (1 << x)
                        mm = srcs
                        while mm:
                            s = (mm & -mm).bit_length() - 1
                            mm &= mm - 1
                            if rows[s] & tprime & B:
                                vis = True; break
                        # dying exit
                        dye = False
                        mm = B & ~tprime & ~(1 << x)
                        while mm:
                            u = (mm & -mm).bit_length() - 1
                            mm &= mm - 1
                            if rows[u] & ~B:
                                dye = True; break
                        # does b reach an exit within B - x (pure)?
                        rb = reach(rows, n, 1 << b, B & ~(1 << x))
                        rexit = False
                        mm = rb
                        while mm:
                            u = (mm & -mm).bit_length() - 1
                            mm &= mm - 1
                            if rows[u] & ~B:
                                rexit = True; break
                        freq[(hin, vis, dye, rexit)] += 1
        print("n=%d" % n, dict(freq), flush=True)
    print("PEEL-PROBE-DONE", flush=True)

if __name__ == "__main__":
    run(5)
