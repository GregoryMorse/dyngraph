"""Propagate-rescan family: shows the per-update work of the explicit-record
implementation is NOT bounded by O(n + m + R_before + R_after). Construction
(referee-supplied, reproduced exactly):

  root 1; tree path 1 -> h -> v -> a -> x; inner loop x -> v (header v);
  q vertices t_i under h but outside T(v), each with t_i -> a  => q records
  E_v[a] = {t_1..t_q} (v irreducible);
  p vertices u_j outside T(h), each with u_j -> v (no-ops while h heads no loop);
  finally ONE back edge x -> h closes the outer loop at h.

Processing that single insertion, the closure at h reads each external edge
(u_j, v) and calls propagateIrreducible(h, v, u_j), whose inheritance step
rescans ALL q records stored at v -- Theta(p*q) examinations of records that
never change, while n+m = Theta(p+q), R_before = q, R_after = p+q. The
`propagate_stats` counter in lnf_irred.py counts exactly these examinations.

Usage: python lnf/audit/probe_propagate_family.py [k ...]  (default 20 40 80 160 320, p=q=k)
"""
import os, sys, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lnf"))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))

import dfs
from lnf_common import init_lnf, add_node_lnf
import lnf_irred
from lnf_irred import inc_havlak_lnf, propagate_stats
from lnf_verify import init_dfs_with_root, init_with_root_lnf, adapt_offline_havlak
from lnf_offline import new_algo_loops


def record_incidences(loopentries):
    return sum(len(preds) for entries in loopentries.values() for preds in entries.values())


def build(p, q):
    root, h, v, a, x = 1, 2, 3, 4, 5
    ts = list(range(6, 6 + q))
    us = list(range(6 + q, 6 + q + p))
    dfs_data = init_dfs_with_root(root)
    dfs_tree, dfs_int, dfs_revint = dfs_data
    lnf = init_with_root_lnf(root, init_lnf())
    loopcounts, loopheaders, looptypes, loopentries = lnf
    succ, pred = {root: set()}, {root: set()}
    for n in [h, v, a, x] + ts + us:
        dfs.add_node_dfs(dfs_tree, dfs_int, dfs_revint, n)
        add_node_lnf(n, loopheaders, looptypes)
        succ[n], pred[n] = set(), set()

    def add(s, t):
        succ[s].add(t); pred[t].add(s)
        dfs.do_inc_add_edge_dfs(succ, dfs_tree, dfs_int, dfs_revint, s, t)
        inc_havlak_lnf(s, t, succ, pred, dfs_tree, dfs_int,
                       loopcounts, loopheaders, looptypes, loopentries)

    for s, t in ((root, h), (h, v), (v, a), (a, x)):
        add(s, t)
    add(x, v)                       # inner loop at v
    for t_i in ts:                  # q internal-external sources: records at v
        add(h, t_i); add(t_i, a)
    for u_j in us:                  # p external sources into the inner header
        add(root, u_j); add(u_j, v)
    state = (succ, pred, dfs_tree, dfs_int, dfs_revint,
             loopcounts, loopheaders, looptypes, loopentries)
    return state, (h, v, a, x)


def main(ks):
    print(f"{'p=q':>5} {'n':>6} {'m':>6} {'R bef':>7} {'R aft':>7} "
          f"{'examinations':>13} {'~p*q':>9} {'update':>10}")
    for k in ks:
        state, (h, v, a, x) = build(k, k)
        succ, pred, dfs_tree, dfs_int, dfs_revint, \
            loopcounts, loopheaders, looptypes, loopentries = state
        n = len(succ)
        m = sum(len(s) for s in succ.values())
        r_before = record_incidences(loopentries)
        assert r_before == k, (r_before, k)
        propagate_stats["examined"] = 0
        t0 = time.perf_counter()
        succ[x].add(h); pred[h].add(x)
        dfs.do_inc_add_edge_dfs(succ, dfs_tree, dfs_int, dfs_revint, x, h)
        inc_havlak_lnf(x, h, succ, pred, dfs_tree, dfs_int,
                       loopcounts, loopheaders, looptypes, loopentries)
        dt = time.perf_counter() - t0
        exam = propagate_stats["examined"]
        r_after = record_incidences(loopentries)
        offline = adapt_offline_havlak(new_algo_loops(succ, dfs_int))
        if tuple(offline[1:4]) != (loopheaders, looptypes, loopentries):
            raise SystemExit(f"k={k}: maintained state diverged from oracle")
        print(f"{k:>5} {n:>6} {m + 1:>6} {r_before:>7,} {r_after:>7,} "
              f"{exam:>13,} {k * k:>9,} {dt * 1e3:>8.2f}ms")
    print("ALL-OK (post-update states match the offline oracle)")


if __name__ == "__main__":
    main([int(a) for a in sys.argv[1:]] or [20, 40, 80, 160, 320])
