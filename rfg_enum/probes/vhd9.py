"""Assemble the n = 9 valid-header distribution: R_s(9) in parallel over s
(fibers from the disk degree tables, sizes <= 8; size-9 stratum via the
plain tree-of-towers count), then binomial-moment inversion."""
import sys, os, time, json
import multiprocessing as mp

REPO = r"d:\Source\Repos\dyngraph"
HERE = os.path.dirname(os.path.abspath(__file__))
N = 9


def work(s):
    sys.path.insert(0, REPO)
    sys.setrecursionlimit(100000)
    from rfg_enum import core as C
    t0 = time.time()
    v = C.count_labeled_strong_s_valid(N, s)
    return (s, v, time.time() - t0)


if __name__ == "__main__":
    sys.path.insert(0, REPO)
    from rfg_enum import core as C
    from math import comb
    R = {1: C.count_labeled_reducible_strong(N),
         N: C.count_all_valid_flat_composition(N)}
    with mp.Pool(N - 2) as pool:
        for s, v, dt in pool.imap_unordered(work, range(2, N)):
            R[s] = v
            print("R_%d(%d) = %d   (%.0fs)" % (s, N, v, dt), flush=True)
    B = [C._strong_labeled(N)] + [comb(N, s) * R[s] for s in range(1, N + 1)]
    dist = []
    for j in range(N + 1):
        Nj = sum((-1) ** (s - j) * comb(s, j) * B[s]
                 for s in range(j, N + 1))
        dist.append(Nj)
    print("DIST9", dist, flush=True)
    print("checks: N_1 =", dist[1], " N_9 == V_all(9):",
          dist[N] == C.count_all_valid_flat_composition(N),
          " sum == B_0:", sum(dist) == B[0],
          " all >= 0:", all(x >= 0 for x in dist), flush=True)
    print("V_some(9) =", sum(dist[1:]), flush=True)
    print("N_0(9) =", dist[0], flush=True)
    with open(os.path.join(HERE, "dist9.json"), "w") as fh:
        json.dump({"R": {str(k): v for k, v in R.items()},
                   "dist": dist}, fh)
    print("VHD9-DONE", flush=True)
