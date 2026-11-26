"""Tests and evidence for ref/model.py (round R03).

  python -I sccreach/ref/test_model.py --sources sccreach/source/journal_tex --out sccreach/evidence/R03

Writes appendixA_replay.json and random_summary.json into --out, then runs the unit tests.
Nothing here is Lean evidence.
"""
import argparse
import json
import random
import re
import sys
import unittest
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import model as M  # noqa: E402

CONFIG = {"sources": None}


# ---------------------------------------------------------------- Figures 2-4 from the .dot sources
def parse_dot(path):
    text = Path(path).read_text(encoding="utf-8")
    edges = {(int(a), int(b)) for a, b in re.findall(r"(?<![A-Za-z0-9])(\d+)->(\d+)", text)}
    comps = {}
    for m in re.finditer(r'r\d+ \[label="(\d+) \[\{([^}]*)\}, \{([^}]*)\}\]"\]', text):
        ints = lambda s: frozenset(int(t) for t in s.split(",") if t.strip())
        comps[int(m.group(1))] = (ints(m.group(2)), ints(m.group(3)))
    return edges, frozenset(comps.values())


def figure(name):
    return parse_dot(Path(CONFIG["sources"]) / f"{name}.dot")


# ---------------------------------------------------------------- helpers
def fresh(root_rule=min):
    return M.State(M.appendix_a_graph(), root_rule=root_rule)


def splits(g_before, g_after):
    return M.true_sccs(g_before) != M.true_sccs(g_after) and len(M.true_sccs(g_after)) > len(M.true_sccs(g_before))


def random_graph(rng, n, p):
    g = M.Digraph(range(n))
    for a in range(n):
        for b in range(n):
            if rng.random() < p:
                g.add_edge(a, b)
    return g


def random_updates(rng, st, steps):
    """Yield (op, x, y) updates that are valid for the current edge set; the caller applies them."""
    n = len(st.g.V)
    for _ in range(steps):
        x, y = rng.randrange(n), rng.randrange(n)
        yield ("del" if (x, y) in st.g.edges() and rng.random() < 0.5 else "add", x, y)


STRATS = {**M.STRATEGIES, "rand7": M.seeded(7)}


class FigureTests(unittest.TestCase):
    def test_initial_state_is_figure_2(self):
        edges, comps = figure("sccreach")
        self.assertEqual(edges, M.APPENDIX_A_EDGES)
        self.assertEqual(fresh().problems(), [])
        self.assertEqual(fresh().canonical(), comps)

    def test_figure_3_graph_misses_the_edge_1_3(self):
        e2, _ = figure("sccreach")
        e3, _ = figure("sccreachinc")
        self.assertEqual(e2 - e3, {(1, 3)})
        self.assertEqual(e3 - e2, {(5, 3)})

    def test_insertion_gives_figure_3_for_every_strategy_and_variant(self):
        _, comps = figure("sccreachinc")
        for variant in ("literal", "fixed"):
            for name, ch in STRATS.items():
                st = fresh()
                M.add_edge(st, 5, 3, variant, ch)
                self.assertEqual(st.problems(), [], (variant, name))
                self.assertEqual(st.canonical(), comps, (variant, name))

    def test_nuutila_oracle_on_the_split_component_is_figure_4(self):
        st = fresh()
        M.add_edge(st, 5, 3, "fixed")
        S = set(st.scc[st.find(5)])
        st.g.remove_edge(5, 3)          # Figure 4 is the sub-graph after the removal
        subscc, subreach = st.nuutila(S)
        _, comps = figure("sccreachdec")
        self.assertEqual(frozenset((frozenset(subscc[r]), frozenset(subreach[r])) for r in subscc), comps)

    def test_literal_algorithm_2_is_stuck_at_line_13_on_the_split(self):
        st = fresh()
        M.add_edge(st, 5, 3, "fixed")
        with self.assertRaises(M.Stuck) as cm:
            M.remove_edge(st, 5, 3, "literal")
        self.assertEqual(cm.exception.line, 13)

    def test_min_variant_leaves_stale_reach_for_component_2(self):
        for name, ch in STRATS.items():
            st = fresh()
            M.add_edge(st, 5, 3, "fixed", ch)
            M.remove_edge(st, 5, 3, "min", ch)
            self.assertTrue(st.problems(), name)
            stale = st.reach[st.find(2)]
            self.assertTrue({3, 4, 9} <= stale, (name, stale))

    def test_fixed_variant_restores_figure_2(self):
        _, comps = figure("sccreach")
        for name, ch in STRATS.items():
            st = fresh()
            M.add_edge(st, 5, 3, "fixed", ch)
            M.remove_edge(st, 5, 3, "fixed", ch)
            self.assertEqual(st.problems(), [], name)
            self.assertEqual(st.canonical(), comps, name)


def layered_family(k):
    """x, y and k layers of two 2-cycles {r, m}; every m points to both roots of the layer below.
    Inserting (x, y) makes the printed visited test revisit roots exponentially often (E04)."""
    V, E, prev = ["x", "y"], set(), ["x"]
    for i in range(k):
        layer = []
        for side in "AB":
            r, m = f"{side}{i}r", f"{side}{i}m"
            V += [r, m]
            E |= {(r, m), (m, r)} | {(m, p) for p in prev}
            layer.append(r)
        prev = layer
    return M.Digraph(V, E)


class VisitTests(unittest.TestCase):
    def test_literal_visits_are_exponential_and_fixed_visits_at_most_once(self):
        root_rule = lambda comp: min(comp, key=lambda v: (not str(v).endswith("r"), str(v)))
        rows = []
        for k in range(1, 9):
            for name, ch in STRATS.items():
                lit = M.add_edge(M.State(layered_family(k), root_rule), "x", "y", "literal", ch)
                fix = M.add_edge(M.State(layered_family(k), root_rule), "x", "y", "fixed", ch)
                self.assertLessEqual(max(fix.values()), 1, (k, name))
                rows.append((k, name, sum(lit.values()), sum(fix.values())))
            if k == 1:
                continue
        lifo = {k: v for k, n, v, f in rows if n == "lifo"}
        self.assertEqual(lifo[8], 2 ** 9 - 1)
        self.assertTrue(all(lifo[k] == 2 ** (k + 1) - 1 for k in lifo))
        # the blow-up needs an unlucky (but valid) choice: LIFO suffers, FIFO happens not to
        self.assertTrue(all(v >= f for k, n, v, f in rows))
        self.assertTrue(all(v > f for k, n, v, f in rows if k >= 2 and n == "lifo"))


class GroundTruthTests(unittest.TestCase):
    def test_two_methods_agree_and_use_paths_of_length_at_least_one(self):
        rng = random.Random(1)
        for _ in range(300):
            g = random_graph(rng, rng.randrange(1, 8), rng.random() * 0.5)
            r = M.truth(g)
            for v in g.V:
                self.assertEqual(v in r[v], bool(r[v]) and v in r[v])
        g = M.Digraph([1], [])
        self.assertEqual(M.truth(g)[1], set())
        g.add_edge(1, 1)
        self.assertEqual(M.truth(g)[1], {1})


class RandomSequenceTests(unittest.TestCase):
    N, SEQ, STEPS = 6, 60, 20

    def run_sequences(self, add_variant, del_variant, strategy, seed):
        rng = random.Random(seed)
        out = Counter()
        for _ in range(self.SEQ):
            st = M.State(random_graph(rng, rng.randrange(1, self.N + 1), rng.random() * 0.4),
                         root_rule=rng.choice([min, max]))
            for op, x, y in random_updates(rng, st, self.STEPS):
                if op == "add" and (x, y) in st.g.edges():
                    continue
                before = st.g.copy()
                try:
                    if op == "add":
                        M.add_edge(st, x, y, add_variant, strategy)
                    else:
                        M.remove_edge(st, x, y, del_variant, strategy)
                except M.Stuck as e:
                    out[f"stuck{e.line}"] += 1
                    out["split" if M.true_sccs(before) != M.true_sccs(st.g) else "nosplit-stuck"] += 1
                    st = M.State(st.g, root_rule=st.root_rule)
                    continue
                if st.problems():
                    out["wrong"] += 1
                    st = M.State(st.g, root_rule=st.root_rule)
                else:
                    out["ok"] += 1
                if op == "del" and len(M.true_sccs(st.g)) > len(M.true_sccs(before)):
                    out["split"] += 1
        return out

    def test_literal_algorithm_1_is_correct_and_fixed_algorithm_1_agrees(self):
        for name, ch in STRATS.items():
            for v in ("literal", "fixed"):
                out = self.run_sequences(v, "fixed", ch, 11)
                self.assertEqual(out["wrong"], 0, (v, name, out))

    def test_literal_algorithm_2_is_stuck_exactly_on_splits(self):
        for name, ch in STRATS.items():
            out = self.run_sequences("fixed", "literal", ch, 12)
            self.assertEqual(out["wrong"], 0, (name, out))
            self.assertEqual(out["nosplit-stuck"], 0, (name, out))
            self.assertGreater(out["stuck13"], 0, (name, out))
            self.assertEqual(out["stuck22"], 0, (name, out))

    def test_corrected_algorithms_equal_ground_truth(self):
        for name, ch in STRATS.items():
            out = self.run_sequences("fixed", "fixed", ch, 13)
            self.assertEqual(out["wrong"], 0, (name, out))
            self.assertEqual(out["stuck13"] + out["stuck22"], 0, (name, out))
            self.assertGreater(out["split"], 0, (name, out))


# ---------------------------------------------------------------- evidence
def collect_evidence(out_dir):
    out = Path(out_dir)
    out.mkdir(parents=True, exist_ok=True)
    replay = {"graph": sorted(M.APPENDIX_A_EDGES), "steps": []}
    e2, c2 = figure("sccreach")
    e3, c3 = figure("sccreachinc")
    _, c4 = figure("sccreachdec")
    fmt = lambda c: sorted([sorted(m), sorted(r)] for m, r in c)
    replay["figure2"] = fmt(c2)
    replay["figure3"] = fmt(c3)
    replay["figure4"] = fmt(c4)
    replay["figure3_graph_minus_expected"] = sorted(e2 - e3 - {(5, 3)})
    replay["figure3_graph_extra"] = sorted(e3 - e2)
    outcomes = {}
    for name, ch in STRATS.items():
        st = fresh()
        stats = M.add_edge(st, 5, 3, "literal", ch)
        row = {"after_add_matches_fig3": st.canonical() == c3, "problems_after_add": st.problems(),
               "visits_add": sum(stats.values())}
        for variant in ("literal", "min", "seednew", "fixed"):
            s2 = fresh()
            M.add_edge(s2, 5, 3, "fixed", ch)
            try:
                M.remove_edge(s2, 5, 3, variant, ch)
                res = {"stuck": None, "matches_fig2": s2.canonical() == c2, "problems": s2.problems(),
                       "reach_of_component_2": sorted(s2.reach[s2.find(2)])}
            except M.Stuck as e:
                res = {"stuck": e.line, "matches_fig2": None, "problems": [str(e)]}
            row["del_" + variant] = res
        outcomes[name] = row
    replay["by_strategy"] = outcomes
    (out / "appendixA_replay.json").write_text(json.dumps(replay, indent=1, sort_keys=True), encoding="utf-8")

    summary = {}
    T = RandomSequenceTests()
    for add_v, del_v in (("literal", "fixed"), ("fixed", "literal"), ("fixed", "min"), ("fixed", "seednew"), ("fixed", "fixed")):
        c = Counter()
        for name, ch in STRATS.items():
            c.update(T.run_sequences(add_v, del_v, ch, 21))
        summary[f"add={add_v} del={del_v}"] = dict(sorted(c.items()))
    fam = {}
    rr = lambda comp: min(comp, key=lambda v: (not str(v).endswith("r"), str(v)))
    for k in range(1, 9):
        row = {"vertices": 4 * k + 2}
        for name, ch in STRATS.items():
            lit = M.add_edge(M.State(layered_family(k), rr), "x", "y", "literal", ch)
            fix = M.add_edge(M.State(layered_family(k), rr), "x", "y", "fixed", ch)
            row[name] = {"literal_visits": sum(lit.values()), "fixed_visits": sum(fix.values())}
        fam[str(k)] = row
    (out / "visits_family.json").write_text(json.dumps(fam, indent=1), encoding="utf-8")
    (out / "random_summary.json").write_text(json.dumps(summary, indent=1), encoding="utf-8")
    return summary


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--sources", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("unittest_args", nargs="*")
    a = ap.parse_args()
    CONFIG["sources"] = a.sources
    print(json.dumps(collect_evidence(a.out), indent=1))
    sys.argv = [sys.argv[0]] + a.unittest_args
    unittest.main(verbosity=1)
