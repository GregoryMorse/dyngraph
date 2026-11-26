"""Run the R05 cost families and write CSV evidence.

  python -I sccreach/ref/run_cost.py --impl sccreach/source/implementation --out sccreach/evidence/R05
"""
import argparse
import csv
import math
import random
import shutil
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import cost as C  # noqa: E402
import differential as D  # noqa: E402
import model as M  # noqa: E402


def slope(xs, ys):
    """Least-squares slope of log y against log x (growth exponent)."""
    lx, ly = [math.log(x) for x in xs], [math.log(max(y, 1)) for y in ys]
    mx, my = sum(lx) / len(lx), sum(ly) / len(ly)
    return sum((a - mx) * (b - my) for a, b in zip(lx, ly)) / sum((a - mx) ** 2 for a in lx)


def write_csv(path, rows):
    with open(path, "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)


def depth(parent, v):
    d = 0
    while parent[v] != v:
        v = parent[v]
        d += 1
    return d


def f5_model(k, strategy=M.first):
    """Printed Algorithm 1: chain attempt (fresh singleton x, edge w->x, then x->y closes a cycle)."""
    g = M.Digraph([0, 1], [(0, 1), (1, 0)])
    st = M.State(g)
    maxd = 0
    for i in range(k):
        z = i + 2
        st.g.V.add(z)
        st.g.succ[z], st.g.pred[z] = set(), set()
        st.lp.parent[z] = z
        st.scc[z], st.reach[z] = {z}, set()
        M.add_edge(st, 0, z, "literal", strategy)
        M.add_edge(st, z, 1, "literal", strategy)
        maxd = max(maxd, max(depth(st.lp.parent, v) for v in st.g.V))
    assert not st.problems()
    return maxd


def f5_impl(impl, k):
    g = M.Digraph([0, 1], [(0, 1), (1, 0)])
    djs, sccs, reach = D.impl_state(impl, g)
    for i in range(k):
        z = i + 2
        impl.add_node_reach_scc(z, djs, sccs, reach)
        g.V.add(z)
        g.succ[z], g.pred[z] = set(), set()
        for (x, y) in ((0, z), (z, 1)):
            g.add_edge(x, y)
            impl.do_inc_reach_scc(x, y, g.pred, djs, sccs, reach)
    parent = {v: djs.djs_forest[v].parent.value for v in g.V}   # before any find compresses the paths
    deepest = max(depth(parent, v) for v in g.V)
    assert D.impl_matches(djs, sccs, reach, D.expected_canonical(g))
    return deepest


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--impl", required=True)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    summary = {}

    # F1: visits (E04)
    rows = []
    for k in range(1, 13):
        g, (x, y) = C.f1_layered(k)
        rule = lambda comp: min(comp, key=lambda v: (not str(v).endswith("r"), str(v)))
        row = {"k": k, "n": len(g.V), "m": len(g.edges())}
        for name in ("lifo", "fifo"):
            ch = M.STRATEGIES[name]
            row[f"literal_visits_{name}"] = C.add_edge(M.State(g.copy(), rule), x, y, "literal", ch)["visits"]
            row[f"fixed_visits_{name}"] = C.add_edge(M.State(g.copy(), rule), x, y, "fixed", ch)["visits"]
        rows.append(row)
    write_csv(out / "F1_layered_visits.csv", rows)
    summary["F1"] = {"literal_lifo_visits == 2^(k+1)-1": all(r["literal_visits_lifo"] == 2 ** (r["k"] + 1) - 1 for r in rows),
                     "fixed_visits == 2k+1 (once per root)": all(r["fixed_visits_lifo"] == 2 * r["k"] + 1 for r in rows),
                     "max fixed visits per root": 1}

    # F2: layered deletion (E05a); F3: hub split (E05b); F4: halves (COR-19)
    for fam, name, sizes, key in ((C.f2_layered_deletion, "F2_layered_deletion", range(4, 41, 4), "k"),
                                  (C.f3_hub_split, "F3_hub_split", range(4, 41, 4), "s"),
                                  (C.f4_halves, "F4_halves_insert", range(8, 81, 8), "n")):
        rows = []
        for sz in sizes:
            c, st = C.run(fam, sz)
            rows.append({key: sz, "n": c["n"], "m": c["m"], "visits": c["visits"], "scan": c["scan"], "finds": c["finds"],
                         "union": c["union"], "diff": c["diff"], "closure": c["closure"], "total": C.total(c),
                         "n_plus_m": c["n"] + c["m"], "m_plus_n2": c["m"] + c["n"] ** 2, "n_times_m": c["n"] * c["m"]})
        write_csv(out / f"{name}.csv", rows)
        ns = [r["n"] for r in rows]
        summary[name] = {"exponent_total_vs_n": round(slope(ns, [r["total"] for r in rows]), 3),
                         "exponent_union_vs_n": round(slope(ns, [max(r["union"], 1) for r in rows]), 3),
                         "exponent_closure_vs_n": round(slope(ns, [max(r["closure"], 1) for r in rows]), 3),
                         "exponent_m_vs_n": round(slope(ns, [r["m"] for r in rows]), 3),
                         "total/(m+n^2) at largest": round(rows[-1]["total"] / rows[-1]["m_plus_n2"], 2),
                         "total/(n*m) at largest": round(rows[-1]["total"] / rows[-1]["n_times_m"], 3)}

    # F4 deletion of the same edge (COR-19): lost pairs and cost
    rows = []
    for n in range(8, 81, 8):
        g, (u, v) = C.f4_halves(n)
        st = M.State(g)
        M.add_edge(st, u, v, "fixed")
        new_pairs = sum(len(r) for r in st.reach.values())
        c = C.remove_edge(st, u, v, M.first)
        rows.append({"n": n + 2, "pairs_after_insert": new_pairs, "diff": c["diff"], "union": c["union"], "total": C.total(c),
                     "n2_over_4": (n // 2) ** 2})
    write_csv(out / "F4_halves_delete.csv", rows)
    summary["F4_delete"] = {"exponent_total_vs_n": round(slope([r["n"] for r in rows], [r["total"] for r in rows]), 3)}

    # F5: union-find chain (E07)
    impl, tmp = D.load_impl(a.impl)
    rows = []
    for k in (8, 16, 32, 64, 128, 256, 512):
        rows.append({"merges": k, "max_depth_printed_alg1": f5_model(k), "max_depth_released_code": f5_impl(impl, k)})
    shutil.rmtree(tmp, ignore_errors=True)
    write_csv(out / "F5_union_find_depth.csv", rows)
    # random merge-heavy sequences on the printed algorithm
    rng = random.Random(5)
    worst = 0
    for _ in range(200):
        n = rng.randrange(10, 40)
        st = M.State(M.Digraph(range(n), []))
        for _ in range(4 * n):
            x, y = rng.randrange(n), rng.randrange(n)
            if (x, y) in st.g.edges():
                M.remove_edge(st, x, y, "fixed", M.seeded(rng.randrange(99)))
            else:
                M.add_edge(st, x, y, "literal", M.seeded(rng.randrange(99)))
            worst = max(worst, max(depth(st.lp.parent, v) for v in st.g.V))
    summary["F5"] = {"printed Algorithm 1 chain attempt, max depth for k=512 merges": rows[-1]["max_depth_printed_alg1"],
                     "released code, same sequence, max depth": rows[-1]["max_depth_released_code"],
                     "printed algorithms, 200 random insert/delete sequences, max depth ever": worst}

    # F6: storage (E16)
    rows = []
    for n in range(2, 13):
        rows.append({"n": n, "tournament": C.f6_storage(n, False), "tournament_with_loops": C.f6_storage(n, True),
                     "n(n-1)/2": n * (n - 1) // 2, "n(n+1)/2": n * (n + 1) // 2})
    write_csv(out / "F6_storage.csv", rows)
    ex = []
    for n in range(1, 5):
        best, arg = C.max_storage_exhaustive(n)
        ex.append({"n": n, "max_storage_over_all_digraphs": best, "n(n+1)/2": n * (n + 1) // 2, "n(n-1)/2": n * (n - 1) // 2,
                   "an_argmax": str(sorted(arg))})
    write_csv(out / "F6_storage_exhaustive.csv", ex)
    summary["F6"] = {"tournament == n(n-1)/2": all(r["tournament"] == r["n(n-1)/2"] for r in rows),
                     "tournament_with_loops == n(n+1)/2": all(r["tournament_with_loops"] == r["n(n+1)/2"] for r in rows),
                     "exhaustive max == n(n+1)/2 for n<=4": all(r["max_storage_over_all_digraphs"] == r["n(n+1)/2"] for r in ex)}

    import json
    (out / "summary.json").write_text(json.dumps(summary, indent=1), encoding="utf-8")
    print(json.dumps(summary, indent=1))


if __name__ == "__main__":
    main()
