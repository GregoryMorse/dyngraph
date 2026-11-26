"""Record-incidence family: measures R = sum_h sum_v |E_h(v)| on the nested-header /
external-source family that maximizes re-entry inheritance, and the |Delta R| of a
single re-hanging insertion. This is the matching family for the cost analysis of the
irreducible manuscript (space Theta(n+m+R), R = Theta(n m) worst case, single-update
work Omega(|Delta R|)); the referee-supplied construction is reproduced exactly.

Family(k), with d = k nested headers:
  root 1; header chain 1 -> h_1 -> ... -> h_d (tree); inner chain h_d -> v_1 -> ... -> v_k;
  back edges v_k -> h_i (each h_i heads a loop whose body contains every v_j);
  source chain 1 -> s_1 -> ... -> s_k inserted AFTER the loop branch (so the jungle
  discovers the loop branch first and every s_i lies outside T(h_1));
  all k^2 edges s_i -> v_j: each is recorded as a re-entry at every one of the d
  headers, giving R = d k^2 stored record incidences (= k^3 at d = k).

The probe then inserts the single edge (v_k, s_1). The backend must re-hang the whole
source chain below v_k (a forward-cross violation), after which every s_i is inside
every T(h_i): all d k^2 records are stale and the repair deletes them (the loops
become reducible). One edge insertion therefore performs Omega(d k^2) record work.

Usage: python lnf/audit/probe_reentry_family.py [k ...]   (default: 10 20 30 40)
"""
import os, sys, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lnf"))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))

import dfs
from lnf_common import init_lnf, add_node_lnf
from lnf_irred import inc_havlak_lnf
from lnf_verify import init_dfs_with_root, init_with_root_lnf, adapt_offline_havlak
from lnf_offline import new_algo_loops


def record_incidences(loopentries):
    return sum(len(preds) for entries in loopentries.values() for preds in entries.values())


def build(k, d=None):
    d = k if d is None else d
    root = 1
    headers = list(range(2, 2 + d))
    inner = list(range(2 + d, 2 + d + k))
    sources = list(range(2 + d + k, 2 + d + 2 * k))
    dfs_data = init_dfs_with_root(root)
    dfs_tree, dfs_int, dfs_revint = dfs_data
    lnf = init_with_root_lnf(root, init_lnf())
    loopcounts, loopheaders, looptypes, loopentries = lnf
    succ, pred = {root: set()}, {root: set()}
    for n in headers + inner + sources:
        dfs.add_node_dfs(dfs_tree, dfs_int, dfs_revint, n)
        add_node_lnf(n, loopheaders, looptypes)
        succ[n], pred[n] = set(), set()

    def add(x, y):
        succ[x].add(y); pred[y].add(x)
        dfs.do_inc_add_edge_dfs(succ, dfs_tree, dfs_int, dfs_revint, x, y)
        inc_havlak_lnf(x, y, succ, pred, dfs_tree, dfs_int,
                       loopcounts, loopheaders, looptypes, loopentries)

    # loop branch first: the jungle discovers it before the sources
    chain = [root] + headers + inner
    for a, b in zip(chain, chain[1:]):
        add(a, b)
    for h in reversed(headers):          # innermost first
        add(inner[-1], h)
    src_chain = [root] + sources
    for a, b in zip(src_chain, src_chain[1:]):
        add(a, b)
    for s in sources:                    # the k^2 re-entry edges
        for v in inner:
            add(s, v)
    state = (succ, pred, dfs_tree, dfs_int, dfs_revint,
             loopcounts, loopheaders, looptypes, loopentries)
    return state, (root, headers, inner, sources), add


def offline_time(succ, dfs_int):
    t0 = time.perf_counter()
    adapt_offline_havlak(new_algo_loops(succ, dfs_int))
    return time.perf_counter() - t0


def main(ks):
    print(f"{'k':>4} {'n':>6} {'m':>8} {'R before':>10} {'R after':>8} "
          f"{'update':>10} {'recompute':>10}")
    for k in ks:
        state, (root, headers, inner, sources), add = build(k)
        succ, pred, dfs_tree, dfs_int, dfs_revint, \
            loopcounts, loopheaders, looptypes, loopentries = state
        n = 1 + len(headers) + len(inner) + len(sources)
        m = sum(len(s) for s in succ.values())
        r_before = record_incidences(loopentries)
        expected = len(headers) * k * k
        assert r_before == expected, (r_before, expected)
        t0 = time.perf_counter()
        add(inner[-1], sources[0])       # single re-hanging insertion
        dt = time.perf_counter() - t0
        r_after = record_incidences(loopentries)
        # cross-check the repaired state against the offline oracle
        offline = adapt_offline_havlak(new_algo_loops(succ, dfs_int))
        maintained = (loopheaders, looptypes, loopentries)
        if tuple(offline[1:4]) != maintained:
            raise SystemExit(f"k={k}: maintained state diverged from oracle")
        toff = offline_time(succ, dfs_int)
        print(f"{k:>4} {n:>6} {m + 1:>8} {r_before:>10,} {r_after:>8,} "
              f"{dt * 1e3:>8.1f}ms {toff * 1e3:>8.1f}ms")
    print("ALL-OK (post-update states match the offline oracle)")


if __name__ == "__main__":
    main([int(a) for a in sys.argv[1:]] or [10, 20, 30, 40])
