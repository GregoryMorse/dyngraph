"""Graph-native birth of a linear-size, rank-only dominator certificate.

Reuses the existing dominator-specific static low-high constructor, without
changing the benchmark. The implemented update paths are certificate misses
and positional parallel-arc replacement. A genuine certificate loss returns
NEEDS_REPAIR. The harness's rebuilds are RESEARCH WORK, not an amortized repair
algorithm. No checker produces a live update field; no shortest-pair oracle,
joint decomposition, per-failure distance array, or Lean code is used.
"""

from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))

import argparse
from collections import Counter
import json
import math
from pathlib import Path
import random
import sys

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0, str(ROOT))
if str(ROOT / "lnf") not in sys.path:
    sys.path.append(str(ROOT / "lnf"))


def intervals(parent, root):
    children = {v: [] for v in parent}
    for v, p in parent.items():
        if p is not None:
            children[p].append(v)
    entry, leave, clock = {}, {}, 0
    stack = [(root, False)]
    while stack:
        v, done = stack.pop()
        if done:
            leave[v] = clock
        else:
            assert v not in entry, "not a rooted tree"
            entry[v], clock = clock, clock + 1
            stack.append((v, True))
            stack.extend((c, False) for c in reversed(children[v]))
    assert len(entry) == len(parent)
    return entry, leave


def ancestor(bounds, x, v):
    entry, leave = bounds
    return x in entry and v in entry and entry[x] <= entry[v] < leave[x]


class DivergentSupport:
    def __init__(self, vertices, arcs, root):
        from dominators import tarjan_doms
        import lnf_bench_dommethods as methods

        self.vertices = tuple(vertices)
        self.index = {v: i + 1 for i, v in enumerate(vertices)}
        if len(self.index) != len(vertices):
            raise ValueError("duplicate vertex")
        self.names = {i: v for v, i in self.index.items()}
        self.root = self.index[root]
        self.arcs = [(self.index[u], self.index[v]) for u, v in arcs]
        self.active = [True] * len(arcs)
        graph = {i: [] for i in self.names}
        for u, v in self.arcs:
            graph[u].append(v)
        # Native preprocessing, not a live-update oracle. Positive private
        # IDs isolate the existing LT implementation's integer-zero sentinel.
        self.d = dict(tarjan_doms(self.root, graph, use_ds=False).pred)
        self.dbounds = intervals(self.d, self.root)
        children = {v: [] for v in self.d}
        for v, p in self.d.items():
            if p is not None:
                children[p].append(v)
        anchored = {v: {} for v in self.d}
        sibs = {v: {c: set() for c in children[v]} for v in self.d}
        incoming = {v: [] for v in self.d}
        self.anchor_steps = 0
        derived = {}
        for token, (u, v) in enumerate(self.arcs):
            if u not in self.d or v not in self.d or v == self.root:
                continue
            incoming[v].append(token)
            h = self.d[v]
            if u == h:
                anchored[h].setdefault(v, token)
                derived[token] = h
                continue
            a = u
            while self.d[a] != h:
                self.anchor_steps += 1
                a = self.d[a]
                assert a is not None, "dominator parent property violated"
            derived[token] = a
            if a != v:
                sibs[h][v].add(a)
        order = {}
        before = methods._CV_STATS["cvlhvol"]
        try:
            for h, family in children.items():
                if family:
                    order[h] = methods._lh_solve_static(
                        family, set(anchored[h]), sibs[h])
                    assert order[h] is not None, "uncertified derived family"
            self.lowhigh_reference_units = methods._CV_STATS["cvlhvol"] - before
        finally:
            methods._CV_STATS["cvlhvol"] = before
        self.btoken, self.rtoken = {}, {}
        for h, family_order in order.items():
            pos = {v: i for i, v in enumerate(family_order)}
            for v in family_order:
                if v in anchored[h]:
                    self.btoken[v] = self.rtoken[v] = anchored[h][v]
                    continue
                low = high = None
                for token in incoming[v]:
                    a = derived[token]
                    if a == v:
                        continue
                    if pos[a] < pos[v] and low is None:
                        low = token
                    if pos[a] > pos[v] and high is None:
                        high = token
                assert low is not None and high is not None
                self.btoken[v], self.rtoken[v] = low, high
        self.b = {self.root: None} | {v: self.arcs[t][0]
                                      for v, t in self.btoken.items()}
        self.rtree = {self.root: None} | {v: self.arcs[t][0]
                                          for v, t in self.rtoken.items()}
        self.bbounds = intervals(self.b, self.root)
        # Checks rootedness in O(n), not the divergence checker below.
        intervals(self.rtree, self.root)
        self.certificate = set(self.btoken.values()) | set(self.rtoken.values())
        # Intrusive lists make a parallel-copy substitution genuinely local.
        self.pair_first, self.previous, self.next = {}, [None] * len(arcs), [None] * len(arcs)
        for token in reversed(range(len(arcs))):
            pair = self.arcs[token]
            old = self.pair_first.get(pair)
            self.next[token] = old
            if old is not None:
                self.previous[old] = token
            self.pair_first[pair] = token
        self.exact = True

    def virtual_parent_token(self, failed, v):
        """O(1) query on a live vertex of G-failed, in private IDs."""
        if v == self.root or ancestor(self.dbounds, failed, v):
            return None
        return (self.rtoken[v] if ancestor(self.bbounds, failed, v)
                else self.btoken[v])

    def delete(self, token):
        if not self.exact:
            raise RuntimeError("certificate repair required before another update")
        if not 0 <= token < len(self.arcs) or not self.active[token]:
            raise ValueError("inactive or invalid input token")
        u, v = self.arcs[token]
        hit = token in self.certificate
        previous, following = self.previous[token], self.next[token]
        if previous is None:
            if following is None:
                del self.pair_first[(u, v)]
            else:
                self.pair_first[(u, v)] = following
        else:
            self.next[previous] = following
        if following is not None:
            self.previous[following] = previous
        self.previous[token] = self.next[token] = None
        self.active[token] = False
        if not hit:
            return {"status": "UNCHANGED", "seed_descriptor": None,
                    "ordinary_root_seed": False}
        replacement = self.pair_first.get((u, v))
        if replacement is not None:
            if self.btoken.get(v) == token:
                self.btoken[v] = replacement
            if self.rtoken.get(v) == token:
                self.rtoken[v] = replacement
            self.certificate.remove(token)
            self.certificate.add(replacement)
            return {"status": "PARALLEL_REPLACEMENT", "seed_descriptor": None,
                    "ordinary_root_seed": False}
        bhit, rhit = self.btoken.get(v) == token, self.rtoken.get(v) == token
        assert bhit or rhit
        kind = ("OUTSIDE_D_PATH" if bhit and rhit else
                "OUTSIDE_B_PATH" if bhit else "B_PATH_MINUS_D_PATH")
        self.exact = False
        # Genuine causal seed production is constant-size: no failure-context
        # enumeration, adjacency scan, or solve occurs on this branch.
        return {"status": "NEEDS_REPAIR",
                "seed_descriptor": {"kind": kind, "head": self.names[v]},
                "ordinary_root_seed": bhit}

    def render_seed_checker(self, descriptor):
        """Materialize only for the regression checker, not in delete()."""
        if descriptor is None:
            return set()
        v = self.index[descriptor["head"]]
        kind = descriptor["kind"]
        if kind == "OUTSIDE_D_PATH":
            return {self.names[x] for x in self.d
                    if not ancestor(self.dbounds, x, v)}
        if kind == "OUTSIDE_B_PATH":
            return {self.names[x] for x in self.d
                    if not ancestor(self.bbounds, x, v)}
        assert kind == "B_PATH_MINUS_D_PATH"
        return {self.names[x] for x in self.d
                if ancestor(self.bbounds, x, v) and not ancestor(self.dbounds, x, v)}

    def explicit_seed_checker(self, token):
        """Compare the descriptor to actual template parent choices without
        using either preorder catalog. Requires the old D/B/R geometry only.
        """
        def path(tree, v):
            result = set()
            while v is not None:
                result.add(v)
                v = tree[v]
            return result
        _, v = self.arcs[token]
        if v not in self.d or v == self.root:
            return set()
        bp, dp = path(self.b, v), path(self.d, v)
        return {self.names[x] for x in self.d if x not in dp
                and (self.rtoken[v] if x in bp else self.btoken[v]) == token}

    def census(self):
        n, m, live = len(self.vertices), len(self.arcs), len(self.d)
        # Conservative scalar/container-item references, including dictionary
        # keys and values. Shared tuple keys are counted again. This is not a
        # Python byte count; hash-table/object overhead is constant-factor.
        fields = dict(input_vertex_references=5*n, input_endpoint_words=3*m,
                      input_alive_flags=m, parallel_list_links=2*m,
                      parallel_list_head_references=4*len(self.pair_first),
                      tree_parent_references=6*live,
                      tree_arc_token_references=4*max(0, live-1),
                      preorder_interval_references=8*live,
                      certificate_token_set=len(self.certificate))
        retained = sum(fields.values())
        assert retained <= 10*m + 25*n
        return dict(n=n, m=m, live=live, retained_logical_slots=retained,
                    fields=fields, native_static_solves=1,
                    native_anchor_steps=self.anchor_steps,
                    lowhigh_reference_units=self.lowhigh_reference_units,
                    failure_copies=0, membership_matrix_entries=0)

    def verify(self):
        """Write-isolated brute reachability/path checker, never used by delete."""
        graph = {i: [] for i in self.names}
        for alive, (u, v) in zip(self.active, self.arcs):
            if alive:
                graph[u].append(v)

        def reachable(excluded=None):
            seen, stack = {self.root}, [self.root]
            while stack:
                for v in graph[stack.pop()]:
                    if v != excluded and v not in seen:
                        seen.add(v)
                        stack.append(v)
            return seen

        def ancestors(tree, v):
            seen = set()
            while v is not None:
                assert v not in seen
                seen.add(v)
                v = tree[v]
            return seen

        assert reachable() == set(self.d)
        for v in self.d:
            assert ancestors(self.b, v) & ancestors(self.rtree, v) == ancestors(self.d, v)
        for x in self.d:
            if x == self.root:
                continue
            live = {v for v in self.d if not ancestor(self.dbounds, x, v)}
            assert reachable(x) == live
            forest = {self.root: None}
            for v in live - {self.root}:
                token = self.virtual_parent_token(x, v)
                assert token is not None and self.active[token]
                u, head = self.arcs[token]
                assert head == v and u in live
                forest[v] = u
            intervals(forest, self.root)
        return True


def word_audit(vertices, arcs, word, root):
    active = set(range(len(arcs)))
    state, local, counts = None, {}, Counter()
    peak, old_d = 0, None
    for step in range(len(word) + 1):
        if state is None:
            ids = sorted(active)
            local = {token: i for i, token in enumerate(ids)}
            state = DivergentSupport(vertices, [arcs[t] for t in ids], root)
            if old_d is not None:
                counts["benign_certificate_losses"] += old_d == state.d
                old_d = None
            counts["research_builds"] += 1
            peak = max(peak, state.census()["retained_logical_slots"])
        state.verify()
        counts["checker_states"] += 1
        if step == len(word):
            break
        token = word[step]
        result = state.delete(local[token])
        active.remove(token)
        counts[result["status"]] += 1
        if result["status"] == "NEEDS_REPAIR":
            descriptor = result["seed_descriptor"]
            seeds = state.render_seed_checker(descriptor)
            assert seeds == state.explicit_seed_checker(local[token])
            assert result["ordinary_root_seed"] == (
                state.btoken.get(state.arcs[local[token]][1]) == local[token])
            counts["native_symbolic_seed_descriptors"] += 1
            counts["checker_rendered_forest_seeds"] += len(seeds)
            counts["ordinary_root_seeds"] += result["ordinary_root_seed"]
            # This is deliberately not an implementation of certificate repair.
            old_d = state.d
            state = None
    return dict(counts, peak_retained_logical_slots=peak)


def regression(random_words, exhaustive):
    totals = Counter()
    rng = random.Random(20261003)
    for _ in range(random_words):
        n = rng.randrange(3, 10)
        vertices = tuple(range(n))
        arcs = [(u, v) for u in vertices for v in vertices if u != v and rng.random() < .4]
        word = list(range(len(arcs)))
        rng.shuffle(word)
        row = word_audit(vertices, arcs, word, 0)
        totals.update({k: v for k, v in row.items() if k != "peak_retained_logical_slots"})
    mixed = word_audit((0, "a", ("b",)), [(0, "a"), (0, "a"),
                       ("a", ("b",)), ("a", ("b",)), (0, ("b",)),
                       (("b",), "a"), (0, 0)], list(range(7)), 0)
    rows = []
    for n in (16, 32, 64):
        # Same legal padded-chain family that defeats explicit joint links.
        q = math.ceil(math.sqrt(n)) * math.ceil(math.log2(n))
        vertices = tuple(range(n + q + 1))
        clique = vertices[n+1:]
        arcs = [(i, i+1) for i in range(n)] + [(0, v) for v in clique]
        arcs += [(u, v) for u in clique for v in clique if u != v]
        state = DivergentSupport(vertices, arcs, 0)
        state.verify()
        rows.append(state.census())
    exact = Counter()
    if exhaustive:
        vertices = tuple(range(4))
        universe = [(u, v) for u in vertices for v in vertices if u != v]
        for mask in range(1 << len(universe)):
            arcs = [e for i, e in enumerate(universe) if mask >> i & 1]
            for token in range(len(arcs)):
                row = word_audit(vertices, arcs, [token], 0)
                exact.update({k: v for k, v in row.items() if k != "peak_retained_logical_slots"})
        assert sum(exact[s] for s in ("UNCHANGED", "NEEDS_REPAIR", "PARALLEL_REPLACEMENT")) == 24576
    return dict(contract="Native static certificate plus two limited exact update paths; repair OPEN",
                seed=20261003, random_words=random_words, random=dict(totals),
                mixed_parallel_root_zero=mixed, padded_chain=rows,
                exhaustive_four=dict(exact),
                counting_scope="Retained slots conservatively count named container fields, not bytes. Low-high units omit some Python/library work; research builds and checkers are not charged update work.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--random-words", type=int, default=100)
    parser.add_argument("--exhaustive-four", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = regression(args.random_words, args.exhaustive_four)
    encoded = json.dumps(result, indent=2)
    if args.output:
        args.output.write_text(encoded + "\n", encoding="utf-8")
    print(encoded)


if __name__ == "__main__":
    main()
