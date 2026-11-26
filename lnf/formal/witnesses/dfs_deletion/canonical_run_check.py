"""Exact-output check for do_dec_remove_edge_dfs (see lnf/formal/DFS_DELETION_PROOF.md, Theorem 1).

For every tree-edge deletion in random interleaved insert/delete sequences, compare the program's final
(dfs_int, pred, child lists) with (a) the oracle walk W and (b) the canonical DFS of G' that explores
successors in OLD preorder at vertices outside C = old subtree(y) and in adjacency-list order inside C.
Also checks that every final child list is sorted by the new preorder (no stale entries survive).

Usage: python canonical_run_check.py SEEDS NMIN NMAX DENSITY STEPS
"""
import sys, random, os
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, REPO); sys.path.insert(0, HERE)
sys.setrecursionlimit(100000)
import dfs as D
from oracle_walk import Walk, ref_dfs, RHO


def run(seeds, nmin, nmax, dens, steps):
    st = {'tree_deletions': 0, 'eq_walk': 0, 'eq_canonical': 0, 'lists_sorted': 0, 'insertions': 0}
    for seed in range(seeds):
        rnd = random.Random(10 ** 6 + seed); n = rnd.randint(nmin, nmax)
        succ = {v: [] for v in range(1, n + 1)}
        for _ in range(rnd.randint(1, dens * n)):
            a, b = rnd.randint(1, n), rnd.randint(1, n)
            if b not in succ[a]:
                succ[a].append(b)
        t, I, rev = D.do_dfs([], {v: list(s) for v, s in succ.items()})
        pred = {v: set() for v in succ}
        for a in succ:
            for b in succ[a]:
                pred[b].add(a)
        for step in range(steps):
            if rnd.random() < 0.35:
                a, b = rnd.randint(1, n), rnd.randint(1, n)
                if b in succ[a]:
                    continue
                succ[a].append(b); pred[b].add(a)
                D.do_inc_add_edge_dfs(succ, t, I, rev, a, b); st['insertions'] += 1
                continue
            es = [(a, b) for a in succ for b in succ[a]]
            if not es:
                break
            x, y = rnd.choice(es); istree = t.pred[y] == x
            old = {k: list(v) for k, v in I.items()}
            oldkids = {u: list(t.succ[u]) for u in t.succ if u != RHO}; oldkids[RHO] = list(t.root_succ)
            C = t.subTree(y) if istree else set()
            succ[x].remove(y); pred[y].remove(x)
            D.do_dec_remove_edge_dfs(succ, pred, t, I, rev, x, y)
            if not istree:
                continue
            st['tree_deletions'] += 1
            W = Walk(succ, old, oldkids, C, x, y)
            if W.I == I and all(t.pred[v] == W.par[v] for v in W.par):
                st['eq_walk'] += 1
            rI, rp = ref_dfs(succ, old, C)
            if rI == I and all(t.pred[k] == rp[k] for k in rp):
                st['eq_canonical'] += 1
            ok = all(list(t.succ[u]) == W.kids.get(u, []) for u in t.succ if u != RHO)
            ok = ok and list(t.root_succ) == W.kids[RHO]
            if ok:
                st['lists_sorted'] += 1
    return st


if __name__ == '__main__':
    print(run(*[int(a) for a in sys.argv[1:6]]))
