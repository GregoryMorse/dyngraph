"""Exhaustive and differential testing (round R04).

  python -I sccreach/ref/differential.py --impl sccreach/source/implementation --out sccreach/evidence/R04
         [--max-n 4] [--random-updates 100000] [--seed 1]

Parts
  A  model: every digraph on n <= --max-n vertices (self-loops included) x every single edge toggle
     (insertion if the edge is absent, deletion if present), for every choice strategy;
  B  model: seeded random update sequences up to n = 8;
  C  the released implementation (read-only copy in a temporary directory): do_inc/do_dec on the
     exhaustive set and on random sequences, plus both batch functions on random batches.
Failures are classified, and the first ones per class are kept in the report with their smallest form.
Nothing here is Lean evidence.
"""
import argparse
import importlib
import itertools
import json
import random
import shutil
import sys
import tempfile
import time
from collections import Counter, defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import model as M  # noqa: E402

STRATS = {**M.STRATEGIES, "rand7": M.seeded(7)}
KEEP = 4          # failures kept per class


def expected_canonical(g):
    r = M.truth(g)
    return frozenset((c, frozenset(set().union(*(r[w] for w in c)))) for c in M.true_sccs(g, r))


def state_ok(st, want):
    """Cheap exact check against a precomputed canonical form (also checks lp consistency)."""
    if st.canonical() != want:
        return False
    return all(st.find(w) == c for c, m in st.scc.items() for w in m)


class Report:
    def __init__(self):
        self.counts = defaultdict(Counter)
        self.examples = defaultdict(list)

    def add(self, section, cls, example=None):
        self.counts[section][cls] += 1
        if example is not None and len(self.examples[(section, cls)]) < KEEP:
            self.examples[(section, cls)].append(example)

    def dump(self):
        return {"counts": {k: dict(sorted(v.items())) for k, v in self.counts.items()},
                "examples": {f"{k[0]} / {k[1]}": v for k, v in self.examples.items()}}


def graphs(n):
    slots = [(a, b) for a in range(n) for b in range(n)]
    for mask in range(1 << len(slots)):
        yield [slots[i] for i in range(len(slots)) if mask >> i & 1]


# ------------------------------------------------------------------ A: model, exhaustive
def part_a(rep, max_n, log):
    for n in range(1, max_n + 1):
        t0 = time.time()
        slots = [(a, b) for a in range(n) for b in range(n)]
        for edges in graphs(n):
            g0 = M.Digraph(range(n), edges)
            base = M.State(g0, root_rule=min)
            present = set(edges)
            for (x, y) in slots:
                op = "del" if (x, y) in present else "add"
                g1 = g0.copy()
                (g1.remove_edge if op == "del" else g1.add_edge)(x, y)
                want = expected_canonical(g1)
                split = op == "del" and len(want) > len(base.canonical())
                kind = ("selfloop" if x == y else
                        "same-scc" if base.find(x) == base.find(y) else "cross-scc")
                variants = (["literal", "fixed"] if op == "add" else
                            ["literal", "fixed"] + (["min", "seednew"] if n <= 3 else []))
                for v in variants:
                    for name, ch in STRATS.items():
                        if name != "fifo" and op == "del" and v in ("min", "seednew", "literal"):
                            continue
                        st = base.clone()
                        key = f"{op} {v}"
                        try:
                            (M.add_edge if op == "add" else M.remove_edge)(st, x, y, v, ch)
                        except M.Stuck as e:
                            cls = f"stuck{e.line} on {'split' if split else 'non-split'}"
                            rep.add(f"A model n<={max_n}", f"{key}: {cls}",
                                    {"n": n, "edges": sorted(edges), "update": [op, x, y]} if not split else None)
                            continue
                        ok = state_ok(st, want)
                        rep.add(f"A model n<={max_n}", f"{key} [{kind}{', split' if split else ''}]: {'ok' if ok else 'WRONG'}",
                                None if ok else {"n": n, "edges": sorted(edges), "update": [op, x, y], "strategy": name})
        log(f"A: n={n} done in {time.time() - t0:.1f}s")


# ------------------------------------------------------------------ B: model, random
def random_graph(rng, n):
    p = rng.random() * 0.5
    return M.Digraph(range(n), [(a, b) for a in range(n) for b in range(n) if rng.random() < p])


def part_b(rep, updates, seed, log):
    for name, ch in STRATS.items():
        rng = random.Random(seed)
        done = 0
        while done < updates:
            n = rng.randrange(2, 9)
            st = M.State(random_graph(rng, n), root_rule=rng.choice([min, max]))
            for _ in range(40):
                x, y = rng.randrange(n), rng.randrange(n)
                op = "del" if (x, y) in st.g.edges() else "add"
                want_before = st.canonical()
                done += 1
                for variant in ("fixed", "literal") if op == "add" else ("fixed",):
                    s2 = st.clone()
                    (M.add_edge if op == "add" else M.remove_edge)(s2, x, y, variant, ch)
                    ok = state_ok(s2, expected_canonical(s2.g))
                    rep.add("B model random", f"{op} {variant} {name}: {'ok' if ok else 'WRONG'}",
                            None if ok else {"n": n, "edges": sorted(st.g.edges()), "update": [op, x, y]})
                (M.add_edge if op == "add" else M.remove_edge)(st, x, y, "fixed", ch)
        log(f"B: strategy {name}: {done} updates")


# ------------------------------------------------------------------ C: the released implementation
def load_impl(src):
    tmp = Path(tempfile.mkdtemp(prefix="sccreach_impl_"))
    for f in ("graph.py", "sccreach.py"):
        shutil.copy(Path(src) / f, tmp / f)
    (tmp / "cfg.py").write_text("# stub: imported by sccreach.py, not used by the tested functions\n")
    (tmp / "dfs.py").write_text("# stub: imported by sccreach.py, not used by the tested functions\n")
    sys.path.insert(0, str(tmp))
    for m in ("graph", "cfg", "dfs", "sccreach"):
        sys.modules.pop(m, None)
    return importlib.import_module("sccreach"), tmp


def impl_state(impl, g):
    succ = {v: set(g.succ[v]) for v in g.V}
    sccs, reach = impl.nuutila_reach_scc(succ)
    djs = impl.graph.DisjointSet(list(succ))
    for r, m in sccs.items():
        for w in m:
            if w != r:
                djs.union(r, w, True)
    return djs, sccs, reach


def impl_matches(djs, sccs, reach, want):
    if set(sccs) != set(reach):
        return False
    if frozenset((frozenset(sccs[r]), frozenset(reach[r])) for r in sccs) != want:
        return False
    return all(djs.find(w) == r for r, m in sccs.items() for w in m)


def impl_step(impl, g, state, op, edges, batch, full=True):
    """Apply updates to g (both directions) and run the released function. Returns exception name or None."""
    djs, sccs, reach = state
    for (x, y) in edges:
        (g.remove_edge if op == "del" else g.add_edge)(x, y)
    pred, succ = g.pred, g.succ
    try:
        if not batch:
            x, y = edges[0]
            if op == "add":
                impl.do_inc_reach_scc(x, y, pred, djs, sccs, reach)
            else:
                impl.do_dec_reach_scc(x, y, pred, succ, djs, sccs, reach)
        elif op == "add":
            impl.do_inc_batch_reach_scc(list(edges), pred, succ, djs, sccs, reach, full)
        else:
            impl.do_dec_batch_reach_scc(list(edges), pred, succ, djs, sccs, reach)
    except Exception as e:  # noqa: BLE001 - classify any failure of the released code
        return type(e).__name__
    return None


def shrink(impl, edges, op, upd, batch, full):
    """Greedy minimization: drop edges (not in the update), then isolated vertices (relabelled)."""
    def fails(es, up, nv):
        g = M.Digraph(range(nv), es)
        base = impl_state(impl, g)
        g2 = g.copy()
        e = impl_step(impl, g2, base, op, up, batch, full)
        if e:
            return True
        return not impl_matches(*base, expected_canonical(g2))

    es, up = list(edges), list(upd)
    nv = 1 + max([max(a, b) for a, b in es + up] + [0])
    if op == "del":
        es = sorted(set(es) | set(up))
    changed = True
    while changed:
        changed = False
        for e in list(es):
            if e in up and op == "del":
                continue
            t = [x for x in es if x != e]
            if fails(t, up, nv):
                es, changed = t, True
    used = sorted({v for a, b in es + up for v in (a, b)})
    rename = {v: i for i, v in enumerate(used)}
    es2 = [(rename[a], rename[b]) for a, b in es]
    up2 = [(rename[a], rename[b]) for a, b in up]
    if fails(es2, up2, len(used)):
        return {"n": len(used), "edges": sorted(es2), "update": [op] + [list(u) for u in up2]}
    return {"n": nv, "edges": sorted(es), "update": [op] + [list(u) for u in up]}


def part_c(rep, impl, max_n, updates, seed, log):
    sec = "C released implementation"
    # exhaustive single updates
    for n in range(1, max_n + 1):
        slots = [(a, b) for a in range(n) for b in range(n)]
        t0 = time.time()
        for edges in graphs(n):
            present = set(edges)
            g0 = M.Digraph(range(n), edges)
            for (x, y) in slots:
                op = "del" if (x, y) in present else "add"
                g = g0.copy()
                base = impl_state(impl, g)
                err = impl_step(impl, g, base, op, [(x, y)], False)
                ok = err is None and impl_matches(*base, expected_canonical(g))
                cls = f"exhaustive {'inc' if op == 'add' else 'dec'}: " + ("ok" if ok else ("WRONG" if err is None else "exception " + err))
                rep.add(sec, cls, None if ok else shrink(impl, edges, op, [(x, y)], False, True))
        log(f"C: exhaustive n={n} in {time.time() - t0:.1f}s")
    # random sequences
    rng = random.Random(seed)
    done = 0
    while done < updates:
        n = rng.randrange(2, 9)
        g = random_graph(rng, n)
        st = impl_state(impl, g)
        for _ in range(40):
            x, y = rng.randrange(n), rng.randrange(n)
            op = "del" if (x, y) in g.edges() else "add"
            before = sorted(g.edges())
            err = impl_step(impl, g, st, op, [(x, y)], False)
            ok = err is None and impl_matches(*st, expected_canonical(g))
            done += 1
            rep.add(sec, f"random {'inc' if op == 'add' else 'dec'}: " + ("ok" if ok else ("WRONG" if err is None else "exception " + err)),
                    None if ok else shrink(impl, before, op, [(x, y)], False, True))
            if not ok:
                st = impl_state(impl, g)
    log(f"C: random single updates: {done}")
    # random batches
    done = 0
    while done < updates // 4:
        n = rng.randrange(2, 9)
        g = random_graph(rng, n)
        st = impl_state(impl, g)
        for _ in range(12):
            op = rng.choice(["add", "del"])
            pool = [(a, b) for a in range(n) for b in range(n) if ((a, b) in g.edges()) == (op == "del")]
            if not pool:
                continue
            batch = rng.sample(pool, min(len(pool), rng.randrange(1, 6)))
            full = rng.random() < 0.5
            before = sorted(g.edges())
            err = impl_step(impl, g, st, op, batch, True, full)
            ok = err is None and impl_matches(*st, expected_canonical(g))
            done += 1
            name = f"batch {'inc' if op == 'add' else 'dec'}{' fullrebuild=' + str(full) if op == 'add' else ''}"
            rep.add(sec, f"{name}: " + ("ok" if ok else ("WRONG" if err is None else "exception " + err)),
                    None if ok else shrink(impl, before, op, batch, True, full))
            if not ok:
                st = impl_state(impl, g)
    log(f"C: random batches: {done}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--impl", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--max-n", type=int, default=4)
    ap.add_argument("--random-updates", type=int, default=100000)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--parts", default="ABC")
    a = ap.parse_args()
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    rep = Report()
    t0 = time.time()
    log = lambda s: print(f"[{time.time() - t0:7.1f}s] {s}", flush=True)
    if "A" in a.parts:
        part_a(rep, a.max_n, log)
    if "B" in a.parts:
        part_b(rep, a.random_updates // 5, a.seed, log)
    if "C" in a.parts:
        impl, tmp = load_impl(a.impl)
        part_c(rep, impl, a.max_n, a.random_updates, a.seed, log)
        shutil.rmtree(tmp, ignore_errors=True)
    data = rep.dump()
    data["parameters"] = {"max_n": a.max_n, "random_updates": a.random_updates, "seed": a.seed, "parts": a.parts}
    (out / "report.json").write_text(json.dumps(data, indent=1, sort_keys=True), encoding="utf-8")
    log("report written")


if __name__ == "__main__":
    main()
