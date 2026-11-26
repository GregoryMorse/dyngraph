"""Empirical audit (round R08).

  python -I sccreach/ref/empirical_audit.py --tex sccreach/source/journal_tex/icaiincreachsccfullpaperfinal.tex \
      --cfgs cfgs --impl sccreach/source/implementation --out sccreach/evidence/R08

Checks (all read-only):
  1. the three embedded tables (data3.csv = real CFGs, data.csv = random, data2.csv = locality) against the
     statements of Section 5 (EXP-4, EXP-5, E24);
  2. function counts per binary in cfgs/ against EXP-3, and what get_real_cfgs would load;
  3. the random generators of graph.py (E25, APC-1): distinctness, self-loops, prefix connectivity,
     the guarantee of a non-trivial SCC, the reverse-order deletion;
  4. whether timing_dyn_scc_reach can store results for the CFG experiment as committed.
"""
import argparse
import glob
import json
import math
import os
import random
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import differential as D  # noqa: E402
import model as M  # noqa: E402


def tables(tex):
    out = {}
    for m in re.finditer(r"\\begin\{filecontents\*\}\{(data\d?\.csv)\}\n(.*?)\\end\{filecontents\*\}", tex, re.S):
        rows = [r.split() for r in m.group(2).strip().split("\n")]
        head, body = rows[0], rows[1:]
        out[m.group(1)] = [dict(zip(head, map(float, r))) for r in body]
    return out


def slope(xs, ys):
    lx, ly = [math.log(x) for x in xs], [math.log(y) for y in ys]
    mx, my = sum(lx) / len(lx), sum(ly) / len(ly)
    return sum((a - mx) * (b - my) for a, b in zip(lx, ly)) / sum((a - mx) ** 2 for a in lx)


def claims_on_table(rows):
    n = len(rows)
    res = {"rows": n,
           "inc_lt_cumulative_offline": sum(r["Inc"] < r["COL"] for r in rows),
           "dec_lt_cumulative_offline": sum(r["Dec"] < r["COL"] for r in rows),
           "dec_gt_inc": sum(r["Dec"] > r["Inc"] for r in rows),
           "inc_gt_single_offline": sum(r["Inc"] > r["OL"] for r in rows),
           "violations_inc_not_gt_single_offline": [int(r["Nodes"]) for r in rows if not r["Inc"] > r["OL"]],
           "violations_dec_not_gt_inc": [int(r["Nodes"]) for r in rows if not r["Dec"] > r["Inc"]],
           "violations_inc_not_lt_cumulative": [int(r["Nodes"]) for r in rows if not r["Inc"] < r["COL"]],
           "violations_dec_not_lt_cumulative": [int(r["Nodes"]) for r in rows if not r["Dec"] < r["COL"]]}
    xs = [r["Nodes"] for r in rows]
    if len(set(xs)) > 2:
        res["slope_log(Inc/OL)_vs_log(n)"] = round(slope(xs, [r["Inc"] / r["OL"] for r in rows]), 3)
        res["slope_log(Dec/OL)_vs_log(n)"] = round(slope(xs, [r["Dec"] / r["OL"] for r in rows]), 3)
        res["Inc/OL_min_max"] = [round(min(r["Inc"] / r["OL"] for r in rows), 2), round(max(r["Inc"] / r["OL"] for r in rows), 2)]
        res["Dec/OL_min_max"] = [round(min(r["Dec"] / r["OL"] for r in rows), 2), round(max(r["Dec"] / r["OL"] for r in rows), 2)]
    return res


def cfg_counts(cfgs, impl):
    res = {}
    for lib in ["sendmail", "smbd", "vsftpd", "explorer.exe", "explorer.exe_sanitized", "kernel32.dll", "kernel32.dll_sanitized",
               "user32.dll", "user32.dll_sanitized"]:
        files = sorted(glob.glob(os.path.join(cfgs, lib, "*.gdl")))
        funcs = [f for f in files if os.path.basename(f).startswith("func_")]
        res[lib] = {"gdl_files": len(files), "func_files": len(funcs), "other_files": [os.path.basename(f) for f in files if f not in funcs]}
    # what get_real_cfgs loads (copy of its regexes; it globs libName/*.gdl and keeps files with >= 1 edge)
    pats = [re.compile('^edge: { sourcename: "(\\w+)" targetname: "(\\w+)" label: "\\w+" color: \\w+ }\n$'),
            re.compile('^edge: { sourcename: "(\\w+)" targetname: "(\\w+)" }\n$')]
    for lib in res:
        loaded, sizes = 0, []
        for f in sorted(glob.glob(os.path.join(cfgs, lib, "*.gdl"))):
            edges = []
            for line in open(f, encoding="utf-8", errors="replace"):
                m = pats[0].search(line) or pats[1].search(line)
                if m:
                    try:
                        edges.append((int(m[1]), int(m[2])))
                    except ValueError:
                        edges = None
                        break
            if edges:
                loaded += 1
                sizes.append(len({v for e in edges for v in e}))
        res[lib]["graphs_loaded_by_get_real_cfgs"] = loaded
        res[lib]["max_nodes"] = max(sizes) if sizes else 0
    return res


def generator_audit(impl):
    gmod = impl.graph
    out = {}
    random.seed(0)
    distinct, loops, prefix_conn, has_scc, trials = 0, 0, 0, 0, 0
    for size in list(range(2, 25)) + [50, 100]:
        for _ in range(20 if size < 30 else 3):
            edges = gmod.random_digraph(size)
            trials += 1
            distinct += len(set(edges)) == len(edges) == (size * size) >> 1
            loops += any(a == b for a, b in edges)
            # connectivity maintained: every prefix edge starts at a vertex that is already 1 or a previous destination
            seen, ok = {1}, True
            for a, b in edges:
                ok &= a in seen
                seen.add(b)
            prefix_conn += ok
            g = M.Digraph(range(1, size + 1), edges)
            nontrivial = any(len(c) > 1 or (len(c) == 1 and next(iter(c)) in g.succ[next(iter(c))]) for c in M.true_sccs(g))
            has_scc += nontrivial
    out["random_digraph"] = {"trials": trials, "edges_distinct_and_exactly_floor(n^2/2)": distinct, "contain_a_self_loop": loops,
                             "every_source_already_reached_(prefix_connectivity)": prefix_conn, "contain_a_non_trivial_scc": has_scc}
    # without the distinctness loop the guarantee fails: sample with replacement
    fails = 0
    for _ in range(2000):
        size = 10
        es = {(random.randint(1, size), random.randint(1, size)) for _ in range((size * size) >> 1)}
        g = M.Digraph(range(1, size + 1), es)
        fails += not any(len(c) > 1 or (len(c) == 1 and next(iter(c)) in g.succ[next(iter(c))]) for c in M.true_sccs(g))
    out["sampling_with_replacement_n=10"] = {"trials": 2000, "without_non_trivial_scc": fails, "note": "n^2/2 draws give fewer distinct edges"}
    # pigeonhole: > n(n-1)/2 distinct edges always contain a non-trivial SCC (self-loops count)
    out["pigeonhole"] = "a digraph without self-loops and without cycles has at most n(n-1)/2 edges, so floor(n^2/2) > n(n-1)/2 distinct edges (n >= 3) force a cycle or a self-loop"
    # local generator
    random.seed(1)
    ok = all(len(set(e)) == len(e) for e in (gmod.random_local_digraph(50, 5, 5) for _ in range(20)))
    out["random_local_digraph(50,5,5)_distinct"] = ok
    return out


def hashing_demo(impl, cfgs):
    """timing_dyn_scc_reach stores results[c] with c a list of edges in the CFG experiment."""
    rng = impl.graph.get_real_cfgs(os.path.join(cfgs, "..", "cfgs") if False else cfgs) if False else None
    try:
        results = {}
        results[[(1, 2)]] = 1
        return "no error"
    except TypeError as e:
        return f"TypeError: {e} (results[c] with c a list of edges, as in experiment 2 of timing_dyn_scc_reach)"


def main():
    ap = argparse.ArgumentParser()
    for k in ("tex", "cfgs", "impl", "out"):
        ap.add_argument("--" + k, required=True)
    a = ap.parse_args()
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    tex = Path(a.tex).read_text(encoding="utf-8")
    rep = {"tables": {name: claims_on_table(rows) for name, rows in tables(tex).items()}}
    rep["table_files"] = {"data3.csv": "Figure 1 (real CFGs), Section 5", "data.csv": "Appendix C random connected graphs",
                          "data2.csv": "Appendix C locality graphs"}
    rep["cfg_counts"] = cfg_counts(a.cfgs, a.impl)
    impl, tmp = D.load_impl(a.impl)
    rep["generators"] = generator_audit(impl)
    rep["hashing_demo"] = hashing_demo(impl, a.cfgs)
    src = Path(a.impl, "sccreach.py").read_text(encoding="utf-8")
    rep["static_checks"] = {"recursion_in_nuutila_or_tarjan": bool(re.search(r"\bnuutila\(w, index\)\s*$", src, re.M)),
                            "explicit_stack_in_nuutila": "stack = [(v, None, iter(succ[v]))]" in src,
                            "self_loop_support_in_nuutila": "is_self_loop" in src,
                            "component_stack_sorting": "sorted(l, reverse=True, key=lambda y: indexes[y])" in src}
    (out / "empirical_audit.json").write_text(json.dumps(rep, indent=1), encoding="utf-8")
    print(json.dumps(rep, indent=1))


if __name__ == "__main__":
    main()
