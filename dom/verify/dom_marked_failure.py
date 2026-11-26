"""Reference audit of incoming-tail-compressed failure dominator trees.

This is a rebuild-and-diff reference, NOT an output-sensitive updater.
All per-head LT solves and input inspections are disclosed. The global LT
checker runs after the answer is fixed and never supplies a stored field.
The new theorem concerns NET node/link edits, not this executable's cost.
No full failure tree is retained between updates; no formal/LNF file changes.
"""

from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))

import argparse
from collections import Counter
from dataclasses import dataclass
from itertools import product
import json
from math import isqrt
from pathlib import Path
import random
import sys

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0, str(ROOT))
sys.path.append(str(ROOT / "lnf"))
from dom_divergent_support import ancestor, intervals


@dataclass
class Skeleton:
    parent: dict
    marks: set

    def edges(self):
        return {(p, v) for v, p in self.parent.items() if p is not None}


class MarkedFailureReference:
    def __init__(self, vertices, arcs, root):
        self.vertices = tuple(vertices)
        self.index = {v: i + 1 for i, v in enumerate(vertices)}
        self.names = {i: v for v, i in self.index.items()}
        self.root = self.index[root]
        self.arcs = [(self.index[u], self.index[v]) for u, v in arcs]
        self.active = [True] * len(arcs)
        self.marks0 = {b: set() for b in self.names if b != self.root}
        self.weights, self.pair_tokens, self.cursor = Counter(), {}, {}
        for token, (u, b) in enumerate(self.arcs):
            self.weights[b, u] += 1
            self.pair_tokens.setdefault((b, u), []).append(token)
            self.cursor.setdefault((b, u), 0)
            if b != self.root and u != b:
                self.marks0[b].add(u)
        self.work = Counter()
        self.skeletons = {}
        for b in self.marks0:
            self.skeletons[b] = self.build(b)[0]
        self.initial_nodes = sum(len(s.parent) for s in self.skeletons.values())
        self.initial_edges = sum(len(s.edges()) for s in self.skeletons.values())
        self.k = sum(map(len, self.marks0.values()))
        assert self.k <= len(arcs)
        self.peak_nodes = self.initial_nodes
        self.verify_answer()

    def solve(self, excluded=None, restore=None, global_checker=False):
        from dominators import tarjan_doms
        self.work["global_LT_checker_calls" if global_checker else "reference_head_LT_calls"] += 1
        graph = {v: [] for v in self.names if v != excluded}
        for token, (u, v) in enumerate(self.arcs):
            self.work["reference_input_records_inspected"] += 1
            if (self.active[token] or token == restore) and u != excluded and v != excluded:
                graph[u].append(v)
        return dict(tarjan_doms(self.root, graph, use_ds=False).pred)

    def build(self, b):
        q = self.solve(b)
        marks = self.marks0[b] & q.keys()
        union = {self.root}
        for mark in marks:
            v = mark
            while v not in union:
                union.add(v)
                v = q[v]
                self.work["reference_ancestor_steps"] += 1
        children = Counter(q[v] for v in union if v != self.root)
        keep = {self.root} | marks | {v for v, degree in children.items() if degree >= 2}
        parent = {self.root: None}
        for v in keep - {self.root}:
            p = q[v]
            while p not in keep:
                p = q[p]
                self.work["reference_ancestor_steps"] += 1
            parent[v] = p
        assert len(keep) <= 2*len(marks) + 1
        return Skeleton(parent, set(marks)), q

    def first_token(self, b, u):
        key = b, u
        ids = self.pair_tokens[key]
        i = self.cursor[key]
        while not self.active[ids[i]]:
            i += 1
            self.work["token_cursor_advances"] += 1
        self.cursor[key] = i
        return ids[i]

    def query(self, b):
        if b == self.root:
            return None, ()
        s = self.skeletons[b]
        entry, _ = intervals(s.parent, self.root)
        active = [v for v in s.marks if self.weights[b, v] > 0]
        self.work["reference_query_nodes"] += len(s.parent)
        if not active:
            return None, ()
        a, z = min(active, key=entry.get), max(active, key=entry.get)
        ancestors, v = set(), a
        while v is not None:
            ancestors.add(v)
            v = s.parent[v]
            self.work["reference_query_parent_steps"] += 1
        v = z
        while v not in ancestors:
            v = s.parent[v]
            self.work["reference_query_parent_steps"] += 1
        tokens = (self.first_token(b, a),)
        if a != z:
            tokens += (self.first_token(b, z),)
        return v, tokens

    def answer(self):
        result = {self.root: None}
        for b in self.skeletons:
            p, _ = self.query(b)
            if p is not None:
                result[b] = p
        return result

    def verify_answer(self):
        predicted = self.answer()  # Fixed BEFORE the global checker is called.
        assert predicted == self.solve(global_checker=True)
        retained = sum(len(s.parent) for s in self.skeletons.values())
        assert retained <= 2*self.k + len(self.vertices)-1
        self.peak_nodes = max(self.peak_nodes, retained)
        return predicted

    def audit_net_edit(self, old, new, oq, nq):
        """Proof-charge checker; full Q maps here are temporary reference data."""
        ob, nb = intervals(oq, self.root), intervals(nq, self.root)
        for mark in new.marks:
            v = mark
            while v is not None:
                if not ancestor(ob, v, mark):
                    self.work["new_marked_ancestor_facts"] += 1
                v = nq[v]
            v = mark
            while v is not None:
                assert ancestor(nb, v, mark), "ancestry must persist"
                v = oq[v]
        births = new.parent.keys() - old.parent.keys()
        for v in births:
            assert v not in old.marks and v not in new.marks and v != self.root
            assert any(ancestor(nb, v, s) and not ancestor(ob, v, s) for s in new.marks)
        self.work["node_births"] += len(births)
        self.work["node_removals"] += len(old.parent.keys() - new.parent.keys())
        added = new.edges() - old.edges()
        removed = old.edges() - new.edges()
        fact_tokens, suppression_tokens, birth_parent_tokens, death_tokens = set(), set(), set(), set()
        for p, v in added:
            if v in births:
                self.work["edge_charge_child_birth"] += 1
                continue
            surviving = [s for s in old.marks & new.marks if ancestor(ob, v, s)]
            if not ancestor(ob, p, v):
                if surviving:
                    s = min(surviving)
                    assert ancestor(nb, p, s) and not ancestor(ob, p, s)
                    assert (p, s) not in fact_tokens
                    fact_tokens.add((p, s))
                    self.work["edge_charge_new_fact"] += 1
                else:
                    dead = [s for s in old.marks-new.marks if ancestor(ob, v, s)]
                    assert dead
                    charge = v, min(dead)
                    assert charge not in death_tokens
                    death_tokens.add(charge)
                    self.work["edge_charge_mark_death"] += 1
                continue
            if p in births:
                assert p not in birth_parent_tokens
                birth_parent_tokens.add(p)
                self.work["edge_charge_parent_birth"] += 1
                continue
            path, q = [], old.parent[v]
            while q != p:
                assert q is not None
                path.append(q)
                q = old.parent[q]
            assert path
            q = path[-1]
            assert q not in new.parent and q in nq and ancestor(nb, q, v)
            assert q not in suppression_tokens
            suppression_tokens.add(q)
            self.work["edge_charge_suppression"] += 1
        self.work["net_edge_insertions"] += len(added)
        self.work["net_edge_deletions"] += len(removed)
        self.work["marked_loop_deaths"] += len(old.marks-new.marks)

    def delete(self, token):
        assert self.active[token]
        u, b = self.arcs[token]
        self.active[token] = False
        self.weights[b, u] -= 1
        # G-b does not contain this edge: its OLD skeleton gives b's NEW
        # parent without any post-update graph solve. This does NOT update
        # the other heads' skeletons; their reference rebuilds follow.
        immediate, _ = self.query(b)
        self.work["head_queries_before_postsolve"] += 1
        for head in self.skeletons:
            old = self.skeletons[head]
            oq = self.solve(head, restore=token)
            new, nq = self.build(head)
            if head == b:
                assert old == new
            self.audit_net_edit(old, new, oq, nq)
            self.skeletons[head] = new
        answer = self.verify_answer()
        assert immediate == answer.get(b)
        n, k = len(self.vertices), self.k
        assert self.work["new_marked_ancestor_facts"] <= n*k
        assert self.work["node_births"] <= self.work["new_marked_ancestor_facts"]
        assert self.work["node_removals"] <= self.initial_nodes+self.work["node_births"]
        assert self.work["marked_loop_deaths"] <= k
        assert self.work["edge_charge_new_fact"] <= self.work["new_marked_ancestor_facts"]
        assert self.work["edge_charge_parent_birth"] <= self.work["node_births"]
        assert self.work["edge_charge_mark_death"] <= n*self.work["marked_loop_deaths"]
        assert self.work["edge_charge_suppression"] <= self.work["node_removals"]
        assert self.work["net_edge_insertions"] == sum(self.work[key] for key in (
            "edge_charge_new_fact", "edge_charge_child_birth", "edge_charge_mark_death",
            "edge_charge_parent_birth", "edge_charge_suppression"))
        assert self.work["net_edge_insertions"] <= 5*n*k + self.initial_nodes
        assert self.work["net_edge_deletions"] <= self.initial_edges + self.work["net_edge_insertions"]
        assert self.work["token_cursor_advances"] <= len(self.arcs)

    def report(self):
        return dict(self.work, n=len(self.vertices), m=len(self.arcs), marks=self.k,
                    peak_retained_skeleton_nodes=self.peak_nodes,
                    retained_full_failure_trees=0, native_output_sensitive_updater=False)


def word(vertices, arcs, tokens, root=0):
    state = MarkedFailureReference(vertices, arcs, root)
    for token in tokens:
        state.delete(token)
    return state.report()


def selector_union_guard():
    vertices = tuple(range(7))
    inside = (1, 3, 6)
    arcs = [(0, 2), (0, 4), (0, 5), (5, 1), (4, 3), (2, 6)]
    arcs += [(u, v) for u in inside for v in inside if u != v]
    state = MarkedFailureReference(vertices, arcs, 0)
    tokens = set()
    for b in state.skeletons:
        _, chosen = state.query(b)
        tokens.update(chosen)
    kept = [arcs[i] for i in sorted(tokens)]
    assert not any(u not in inside and v in inside for u, v in kept)
    out = {v: [] for v in vertices}
    for u, v in kept:
        out[u].append(v)
    reached, stack = {0}, [0]
    while stack:
        for v in out[stack.pop()]:
            if v not in reached:
                reached.add(v)
                stack.append(v)
    assert reached == {0, 2, 4, 5}
    return dict(vertices=vertices, input_arcs=arcs, selected_arcs=kept,
                lost_vertices=sorted(set(vertices)-reached),
                conclusion="Correct per-head full-background selectors cannot be unioned as a global certificate.")


def flat_certificate_miss_guard():
    """A legal flat deletion changes latent Q_b state outside B union R."""
    vertices = ("r", "b", "c", "p", "q")
    arcs = [("r", "b"), ("r", "c"), ("b", "p"), ("b", "q"),
            ("c", "p"), ("c", "q"), ("p", "b"), ("q", "b"), ("r", "p")]
    state = MarkedFailureReference(vertices, arcs, "r")
    r, b, c, p, q = (state.index[v] for v in vertices)
    blue = {r: None, b: r, c: r, p: b, q: b}
    red = {r: None, b: r, c: r, p: c, q: c}
    d0 = state.answer()
    for v in vertices:
        v = state.index[v]
        paths = []
        for parents in (blue, red, d0):
            path, x = set(), v
            while x is not None:
                path.add(x)
                x = parents[x]
            paths.append(path)
        assert paths[0] & paths[1] == paths[2]
    assert (r, p) not in {(par, v) for tree in (blue, red)
                         for v, par in tree.items() if par is not None}
    stale = state.skeletons[b]
    assert c not in stale.parent
    state.delete(8)
    assert state.answer() == d0
    assert c in state.skeletons[b].parent
    state.delete(0)
    current = state.skeletons[b]
    exact, _ = state.query(b)
    state.skeletons[b] = stale
    wrong, _ = state.query(b)
    state.skeletons[b] = current
    assert exact == c and wrong == r
    return dict(vertices=vertices, input_arcs=arcs, deletions=(8, 0),
                flat_first_deletion=True, first_token_outside_divergent_pair=True,
                newly_needed_branch="c", correct_next_parent="c", stale_next_parent="r",
                conclusion="A main-D/certificate-miss-only feed does not maintain the marked failure skeletons.")


def combinatorial_charge_audit():
    """Exhaust all five-label ancestral-monotone tree transitions.

    This checks the stronger tree lemma, not a legal-graph update engine.
    Live vertices shrink ancestor-closed; fixed marks are restricted to
    the new live set. No graph-realizability claim is needed for this test.
    """
    n, root, trees = 5, 0, {}
    for mask in range(1, 1 << n, 2):
        live = tuple(v for v in range(n) if mask >> v & 1)
        others = live[1:]
        trees[mask] = []
        for choices in product(*[tuple(p for p in live if p != v) for v in others]):
            q = dict(zip(others, choices))
            q[root] = None
            valid = True
            for v in others:
                seen = set()
                while v is not None and v not in seen:
                    seen.add(v)
                    v = q[v]
                if v is not None:
                    valid = False
                    break
            if valid:
                trees[mask].append((q, intervals(q, root)))

    def compact(q, marks):
        union = {root}
        for mark in marks:
            v = mark
            while v not in union:
                union.add(v)
                v = q[v]
        children = Counter(q[v] for v in union if v != root)
        keep = marks | {root} | {v for v, degree in children.items() if degree >= 2}
        parent = {root: None}
        for v in keep-{root}:
            p = q[v]
            while p not in keep:
                p = q[p]
            parent[v] = p
        return Skeleton(parent, marks)

    state = MarkedFailureReference.__new__(MarkedFailureReference)
    state.root, state.work = root, Counter()
    transitions = cases = 0
    for oq, oi in trees[(1 << n)-1]:
        for rows in trees.values():
            for nq, ni in rows:
                if any(ancestor(oi, p, v) and not ancestor(ni, p, v)
                       for v in nq for p in oq):
                    continue
                transitions += 1
                for markmask in range(1 << n):
                    marks = {v for v in oq if markmask >> v & 1}
                    old, new = compact(oq, marks), compact(nq, marks & nq.keys())
                    state.audit_net_edit(old, new, oq, nq)
                    cases += 1
    assert len(trees[(1 << n)-1]) == 125
    # Five labels do not have room for two lost old marks, two new marked
    # descendants, their retained branch, and a different retained parent.
    # Exercise that proof case separately, without pretending it occurs
    # in the exhaustive five-label corpus.
    oq = {0: None, 1: 0, 2: 1, 3: 1, 4: 0, 5: 0, 6: 0}
    nq = {0: None, 4: 0, 1: 4, 5: 1, 6: 1}
    marks = {2, 3, 4, 5, 6}
    before = state.work["edge_charge_mark_death"]
    state.audit_net_edit(compact(oq, marks), compact(nq, marks & nq.keys()), oq, nq)
    assert state.work["edge_charge_mark_death"]-before == 1
    assert state.work["edge_charge_mark_death"] > 0
    return dict(exhaustive_labels=n, old_full_trees=125, admissible_transitions=transitions,
                marked_cases=cases, charges=dict(state.work),
                seven_label_mark_death_case=True,
                scope="Combinatorial net-edit lemma only; not a legal-graph producer.")


def padded_chain_state(t):
    """The previous joint-support space obstruction, with one legal cut."""
    assert t >= 2
    square_root = isqrt(t)
    q = (square_root + (square_root*square_root < t)) * (t-1).bit_length()
    vertices = tuple(range(t+q+1))
    clique = tuple(range(t+1, t+q+1))
    arcs = [(v, v+1) for v in range(t)]
    arcs += [(0, v) for v in clique]
    arcs += [(u, v) for u in clique for v in clique if u != v]
    assert len(arcs) == t+q*q
    row = word(vertices, arcs, [0])
    assert row["peak_retained_skeleton_nodes"] == len(arcs)+t-1
    assert row["peak_retained_skeleton_nodes"] <= 2*len(arcs)+len(vertices)
    return dict(row, t=t, q=q)


def regression(random_words, exhaustive):
    rng, totals = random.Random(20261004), Counter()

    def accumulate(total, row):
        for key, value in row.items():
            if isinstance(value, int) and not isinstance(value, bool):
                if key == "peak_retained_skeleton_nodes":
                    total[key] = max(total[key], value)
                else:
                    total[key] += value

    for _ in range(random_words):
        n = rng.randrange(3, 9)
        vertices = tuple(range(n))
        arcs = [(u, v) for u in vertices for v in vertices if u != v and rng.random() < .45]
        tokens = list(range(len(arcs)))
        rng.shuffle(tokens)
        row = word(vertices, arcs, tokens)
        accumulate(totals, row)
    four = Counter()
    if exhaustive:
        vertices = tuple(range(4))
        universe = [(u, v) for u in vertices for v in vertices if u != v]
        for mask in range(1 << len(universe)):
            arcs = [e for i, e in enumerate(universe) if mask >> i & 1]
            for token in range(len(arcs)):
                row = word(vertices, arcs, [token])
                accumulate(four, row)
        assert four["head_queries_before_postsolve"] == 24576
    mixed = word((0, "a", ("b",)), [(0, "a"), (0, "a"), ("a", ("b",)),
                 (("b",), "a"), (0, ("b",)), ("a", "a")], list(range(6)), 0)
    return dict(contract="Net-edit theorem and head-local selector audit; all-head live feed OPEN",
                seed=20261004, random_words=random_words, random=dict(totals),
                exhaustive_four=dict(four), mixed_names_parallel=mixed,
                selector_union_guard=selector_union_guard(),
                flat_certificate_miss_guard=flat_certificate_miss_guard(),
                combinatorial_charge_audit=combinatorial_charge_audit(),
                padded_chain_state=[padded_chain_state(t) for t in (16, 32, 64)],
                aggregation_scope="Random/exhaustive fields are instance totals, except the skeleton peak is the maximum over independent instances. Bounds are checked separately inside each instance.",
                counting_scope="Static per-head reference rebuilds and linear query walks are counted, not a fast algorithm. LT internals are outside the input-inspection count.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--random-words", type=int, default=100)
    parser.add_argument("--exhaustive-four", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = regression(args.random_words, args.exhaustive_four)
    encoded = json.dumps(result, indent=2)
    if args.output:
        args.output.write_text(encoded+"\n", encoding="utf-8")
    print(encoded)


if __name__ == "__main__":
    main()
