"""Whole-head completion: a rank-only GLOBAL validation budget.

The maintained input and unit-distance ES tree are native. A tentative
dominator tree is currently produced by COUNTED static solves of H, and
its sparse certificate by the existing COUNTED static low-high reference.
Neither producer is an O(mn)-total implementation. Checkers run afterward.

H never discards a loaded incoming star, except original deleted tokens.
Thus a failed parent-property check loads a globally fresh head. The scan
budget is proved independently of how the candidate is produced. The
two-tier attack explicitly measures the surviving candidate-build gap.
An optional ES-separated repair constructs a sparse path-union directly;
it is sufficient, not complete, and keeps the exact-H fallback explicit.
"""

from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))

import argparse
from collections import Counter, deque
import json
from pathlib import Path
import random
import sys

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0, str(ROOT))
sys.path.append(str(ROOT / "lnf"))
from dom_divergent_support import DivergentSupport, ancestor, intervals


class RootES:
    """Directed unit ES with per-level persistent incoming cursors.

    Original tokens and adjacency are shared with the completion actor.
    Cursor rejection is permanent at its current level; minimum-selection
    rescans occur only at a strict level increase, capped at n.
    """
    def __init__(self, vertices, arcs, active, incoming, outgoing, root, work):
        self.vertices, self.arcs, self.active = vertices, arcs, active
        self.incoming, self.outgoing, self.root = incoming, outgoing, root
        self.work, self.cap = work, len(vertices)
        self.level = {v: self.cap for v in vertices}
        self.parent = {v: None for v in vertices}
        self.cursor = {v: len(incoming[v]) for v in vertices}
        self.children = {v: set() for v in vertices}
        self.level[root] = 0
        queue = deque([root])
        while queue:
            u = queue.popleft()
            for token in outgoing[u]:
                work["es_birth_arc_visits"] += 1
                v = arcs[token][1]
                if v != root and self.level[v] == self.cap:
                    self.level[v] = self.level[u] + 1
                    queue.append(v)
        # First optimal token in its persistent ORIGINAL incoming order.
        for v in vertices:
            if v == root or self.level[v] == self.cap:
                continue
            for i, token in enumerate(incoming[v]):
                work["es_birth_arc_visits"] += 1
                if self.level[arcs[token][0]] + 1 == self.level[v]:
                    self.cursor[v], self.parent[v] = i, token
                    self.children[arcs[token][0]].add(v)
                    break
            assert self.parent[v] is not None

    def delete(self, token):
        if not self.active[token]:
            raise ValueError("inactive original token")
        self.active[token] = False
        self.work["es_updates"] += 1
        v = self.arcs[token][1]
        queue, pending, first_old = deque(), set(), {}

        def announce(x):
            if x != self.root and x not in pending:
                queue.append(x)
                pending.add(x)

        if self.parent[v] == token:
            announce(v)
        while queue:
            v = queue.popleft()
            pending.remove(v)
            old = self.parent[v]
            if old is None or (self.active[old] and
                               self.level[self.arcs[old][0]] + 1 == self.level[v]):
                continue
            first_old.setdefault(v, old)
            self.children[self.arcs[old][0]].remove(v)
            self.parent[v] = None
            i = self.cursor[v]
            chosen = None
            while i < len(self.incoming[v]):
                candidate = self.incoming[v][i]
                self.work["es_cursor_visits"] += 1
                if (self.active[candidate] and
                        self.level[self.arcs[candidate][0]] + 1 == self.level[v]):
                    chosen = candidate
                    break
                i += 1
            if chosen is None:
                new_level = self.cap
                for candidate in self.incoming[v]:
                    self.work["es_minimum_scan_visits"] += 1
                    # A self-loop cannot be a shortest-path predecessor.
                    # Its old level would otherwise falsely cap the rise,
                    # then change before the optimal parent is selected.
                    if self.active[candidate] and self.arcs[candidate][0] != v:
                        new_level = min(new_level,
                                        self.level[self.arcs[candidate][0]] + 1)
                assert new_level > self.level[v]
                self.work["es_level_increase"] += new_level - self.level[v]
                self.work["es_level_rise_events"] += 1
                self.level[v] = new_level
                for child in tuple(self.children[v]):
                    self.work["es_child_notices"] += 1
                    announce(child)
                i = 0
                if new_level < self.cap:
                    while i < len(self.incoming[v]):
                        candidate = self.incoming[v][i]
                        self.work["es_cursor_visits"] += 1
                        if (self.active[candidate] and
                                self.level[self.arcs[candidate][0]] + 1 == new_level):
                            chosen = candidate
                            break
                        i += 1
                    assert chosen is not None
                else:
                    i = len(self.incoming[v])
            self.cursor[v], self.parent[v] = i, chosen
            if chosen is not None:
                self.children[self.arcs[chosen][0]].add(v)
            self.work["es_parent_mutations"] += 1
        return {v: self.parent[v] for v, old in first_old.items()
                if self.parent[v] != old}

    def reachable(self):
        return {v for v in self.vertices if self.level[v] < self.cap}


class ESBranchIndex:
    """One linear-space Euler index, built from the ACTUAL ES tree.

    The needed NCA=h predicate is just membership in h's subtree but
    outside the child branch containing v. No general LCA query is paid.
    """
    def __init__(self, es, arcs, work):
        self.es, self.arcs, self.work = es, arcs, work
        self.bounds, starts, clock = {}, {}, 0
        todo = [(es.root, False)]
        while todo:
            v, leaving = todo.pop()
            if leaving:
                self.bounds[v] = (starts[v], clock)
            else:
                work["fast_index_vertex_visits"] += 1
                starts[v] = clock
                clock += 1
                todo.append((v, True))
                todo.extend((c, False) for c in es.children[v])

    def inside(self, top, v):
        lo, hi = self.bounds[top]
        return lo <= self.bounds[v][0] < hi

    def path(self, top, v):
        tokens = []
        while v != top:
            token = self.es.parent[v]
            assert token is not None
            self.work["fast_path_token_visits"] += 1
            tokens.append(token)
            v = self.arcs[token][0]
        return list(reversed(tokens))


class HeadCompletion:
    def __init__(self, vertices, arcs, root, fast=False):
        self.names = tuple(vertices)
        self.index = {v: i+1 for i, v in enumerate(vertices)}
        if len(self.index) != len(vertices):
            raise ValueError("duplicate vertex")
        self.vertices = tuple(range(1, len(vertices)+1))
        self.root = self.index[root]
        self.arcs = tuple((self.index[u], self.index[v]) for u, v in arcs)
        self.active = [True] * len(arcs)
        self.incoming, self.outgoing = ({v: [] for v in self.vertices},
                                       {v: [] for v in self.vertices})
        for t, (u, v) in enumerate(self.arcs):
            self.incoming[v].append(t)
            self.outgoing[u].append(t)
        self.fast = fast
        # Original source groups defeat the parallel-token degree trap.
        # These cursors only skip deleted tokens, and never reset.
        self.tail_groups = {v: {} for v in self.vertices}
        for t, (u, v) in enumerate(self.arcs):
            self.tail_groups[v].setdefault(u, []).append(t)
        self.group_cursor = {(u, v): 0 for v in self.vertices for u in self.tail_groups[v]}
        self.work = Counter()
        self.es = RootES(self.vertices, self.arcs, self.active, self.incoming,
                         self.outgoing, self.root, self.work)
        self.H, self.admitted, self.loaded = set(), [False]*len(arcs), set()
        tree, certificate = self.birth_certificate(tuple(range(len(arcs))), initial=True)
        self.d, self.certificate = tree, certificate
        for t in certificate:
            self.admit(t)
        for t in self.es.parent.values():
            if t is not None:
                self.admit(t)
        self.work["initial_H_tokens"] = len(self.H)
        self.work["initial_C_tokens"] = len(self.certificate)

    def admit(self, token):
        if not self.admitted[token]:
            self.admitted[token] = True
            self.work["distinct_original_admissions"] += 1
        if self.active[token]:
            self.H.add(token)
        self.work["peak_H_tokens"] = max(self.work["peak_H_tokens"], len(self.H))

    def birth_certificate(self, tokens, initial=False):
        # This is a REAL static producer, not checker work. The reused
        # low-high reference has additional counted, non-linear stand-ins.
        self.work["producer_certificate_births"] += 1
        self.work["producer_certificate_input_slots"] += len(tokens)
        self.work["producer_static_dom_calls"] += 1
        self.work["initial_static_dom_calls"] += int(initial)
        support = DivergentSupport(self.vertices, [self.arcs[t] for t in tokens], self.root)
        self.work["producer_anchor_steps"] += support.anchor_steps
        self.work["producer_lowhigh_units"] += support.lowhigh_reference_units
        return dict(support.d), {tokens[t] for t in support.certificate}

    def candidate(self, baseline):
        from dominators import tarjan_doms
        graph = {v: [] for v in self.vertices}
        self.work["candidate_rounds"] += 1
        self.work["producer_static_dom_calls"] += 1
        self.work["candidate_H_input_slots"] += len(self.H)
        self.work["baseline_H_input_slots" if baseline else "retry_H_input_slots"] += len(self.H)
        for token in sorted(self.H):
            u, v = self.arcs[token]
            assert self.active[token]
            graph[u].append(v)
        result = dict(tarjan_doms(self.root, graph, use_ds=False).pred)
        assert set(result) == self.es.reachable(), "H must span native actual reachability"
        return result

    def negative_certificate_tokens(self):
        """Default reference input; native subclasses may certify a subset."""
        return tuple(sorted(self.H))

    def separated_repair(self, token):
        """Find two old-idom-to-head paths using native current ES state.

        The incoming tail must meet the ES head path exactly at old idom.
        No static candidate or original-graph dominator solve selects it.
        Sparse path-union compression is still COUNTED producer work.
        """
        v = self.arcs[token][1]
        if v == self.root or v not in self.es.reachable():
            return False
        h = self.d[v]
        self.work["fast_queries"] += 1
        index = ESBranchIndex(self.es, self.arcs, self.work)
        primary_path = index.path(h, v)
        assert primary_path, "old idom remains a proper current ES ancestor"
        blocked_branch = self.arcs[primary_path[0]][1]
        for u, tokens in self.tail_groups[v].items():
            self.work["fast_tail_group_visits"] += 1
            i = self.group_cursor[u, v]
            while i < len(tokens) and not self.active[tokens[i]]:
                self.work["fast_dead_token_skips"] += 1
                i += 1
            self.group_cursor[u, v] = i
            if i == len(tokens) or u not in index.bounds:
                continue
            self.work["fast_branch_membership_tests"] += 1
            if not index.inside(h, u) or index.inside(blocked_branch, u):
                continue
            paths = primary_path + index.path(h, u) + [tokens[i]]
            for t in paths:
                assert self.active[t]
                self.admit(t)
            union = (self.certificate - {token}) | set(paths)
            assert len(union) <= 4*max(0, len(self.d)-1)
            self.work["fast_sparse_union_input_slots"] += len(union)
            built, certificate = self.birth_certificate(tuple(sorted(union)))
            assert built == self.d, "path-union retention proof, not a full-input oracle"
            self.certificate = certificate
            self.work["fast_repairs"] += 1
            return True
        self.work["fast_unresolved"] += 1
        return False

    def delete(self, token):
        if not isinstance(token, int) or not 0 <= token < len(self.arcs) or not self.active[token]:
            raise ValueError("invalid original token")
        self.work["original_deletions"] += 1
        hit = token in self.certificate
        self.H.discard(token)
        changed = self.es.delete(token)
        for parent_token in changed.values():
            if parent_token is not None:
                self.admit(parent_token)
        if not hit:
            self.work["certificate_misses"] += 1
            assert set(self.d) == self.es.reachable()
            return
        self.work["certificate_hits"] += 1
        if self.fast and self.separated_repair(token):
            self.assert_budgets()
            return
        old = self.d
        old_bounds = intervals(old, self.root)
        baseline = True
        while True:
            tree = self.candidate(baseline)
            baseline = False
            bounds = intervals(tree, self.root)
            reach = self.es.reachable()
            violations, scan = [], 0
            changed_heads = [v for v in tree if v != self.root and tree[v] != old[v]]
            for v in changed_heads:
                if v in self.loaded:
                    continue  # all active original in-arcs are in H
                bad = False
                for incoming in self.incoming[v]:
                    scan += 1
                    u, _ = self.arcs[incoming]
                    if self.active[incoming] and u in reach and not ancestor(bounds, tree[v], u):
                        bad = True
                if bad:
                    violations.append(v)
            self.work["parent_property_input_visits"] += scan
            if not violations:
                self.work["successful_rounds"] += 1
                self.work["successful_validation_visits"] += scan
                for v in changed_heads:
                    assert not ancestor(old_bounds, tree[v], v), "a true changed parent is new"
                self.work["true_parent_changes"] += len(changed_heads)
                self.d = tree
                built, self.certificate = self.birth_certificate(self.negative_certificate_tokens())
                assert built == tree
                break
            self.work["failed_rounds"] += 1
            self.work["failed_validation_visits"] += scan
            for v in violations:
                assert v not in self.loaded
                fresh = 0
                for incoming in self.incoming[v]:
                    self.work["star_completion_input_visits"] += 1
                    fresh += int(self.active[incoming] and incoming not in self.H)
                    self.admit(incoming)
                assert fresh > 0, "a failed exact-H check must expose a new live input arc"
                self.loaded.add(v)
                self.work["stars_loaded"] += 1
        self.assert_budgets()

    def assert_budgets(self):
        n, m = len(self.vertices), len(self.arcs)
        w = self.work
        assert w["failed_rounds"] <= w["stars_loaded"] <= min(n-1, m)
        assert w["star_completion_input_visits"] <= m
        assert w["distinct_original_admissions"] <= m
        assert w["failed_validation_visits"] <= m*(n-1)
        assert w["successful_validation_visits"] <= m*(n-1)
        assert w["retry_H_input_slots"] <= m*(n-1)
        assert w["candidate_rounds"] == (w["certificate_hits"] - w["fast_repairs"]
                                         - w["residual_positive_repairs"] + w["failed_rounds"])
        assert w["producer_certificate_births"] == 1 + w["certificate_hits"]
        assert len(self.certificate) <= 2*max(0, len(self.d)-1)
        for t in self.es.parent.values():
            assert t is None or (self.active[t] and t in self.H)
        assert all(self.active[t] and t in self.H for t in self.certificate)
        # Cursor scans and minimum-selection scans, not uncounted wall time.
        assert w["es_minimum_scan_visits"] <= m*n
        assert w["es_cursor_visits"] <= 2*m*(n+1)
        assert w["es_child_notices"] <= m*n
        assert w["fast_index_vertex_visits"] <= m*n
        assert w["fast_tail_group_visits"] <= m*n
        assert w["fast_dead_token_skips"] <= m
        assert w["fast_path_token_visits"] <= 2*m*n
        assert w["fast_sparse_union_input_slots"] <= 4*m*n
        assert w["fast_branch_membership_tests"] <= w["fast_tail_group_visits"]

    def check(self):
        from dominators import tarjan_doms
        self.work["post_update_checker_calls"] += 1
        # Full-star membership assertions are POST-UPDATE DIAGNOSTICS;
        # do not smuggle their repeated adjacency scans into the producer.
        for v in self.loaded:
            for token in self.incoming[v]:
                self.work["checker_star_membership_visits"] += 1
                assert not self.active[token] or token in self.H
        graph = {v: [] for v in self.vertices}
        for t, (u, v) in enumerate(self.arcs):
            self.work["checker_input_slots"] += 1
            if self.active[t]:
                graph[u].append(v)
        assert self.d == dict(tarjan_doms(self.root, graph, use_ds=False).pred)
        dist, todo = {self.root: 0}, deque([self.root])
        while todo:
            u = todo.popleft()
            for t in self.outgoing[u]:
                if self.active[t]:
                    v = self.arcs[t][1]
                    if v not in dist:
                        dist[v] = dist[u]+1
                        todo.append(v)
        assert all(self.es.level[v] == dist.get(v, self.es.cap) for v in self.vertices)
        self.assert_budgets()

    def report(self):
        return dict(self.work, n=len(self.vertices), m=len(self.arcs),
                    candidate_H_input_slots=self.work["candidate_H_input_slots"],
                    stars_loaded=self.work["stars_loaded"], fast_repairs=self.work["fast_repairs"],
                    true_parent_changes=self.work["true_parent_changes"],
                    live_H_tokens=len(self.H), producer_native_bound_closed=False,
                    validation_budget_only=True)


def audit_word(vertices, arcs, tokens, root=0, fast=False):
    actor = HeadCompletion(vertices, arcs, root, fast=fast)
    actor.check()
    for token in tokens:
        actor.delete(token)
        actor.check()
    return actor.report()


def two_tier_attack(t):
    """A legal adaptive fixed-builder word; no parallel-edge loophole.

    Load all terminal heads while leaving actual D flat. Then repeatedly
    strike a selected non-ES terminal parent until ceil(t/2) choices remain.
    The full stars are retained, so every subsequent static H solve sees
    Theta(t^2) input slots despite no actual dominator change.
    """
    banks, heads = tuple(range(1, t+1)), tuple(range(t+1, 2*t+1))
    vertices = tuple(range(2*t+1))
    arcs = [(0, b) for b in banks] + [(b, h) for h in heads for b in banks]
    actor = HeadCompletion(vertices, arcs, 0)
    actor.check()
    initial_d = dict(actor.d)
    word = []
    # No random choice or flow oracle chooses a deletion.
    for external_head in heads:
        h = actor.index[external_head]
        while h not in actor.loaded:
            options = [e for e in actor.certificate
                       if actor.arcs[e][1] == h and e != actor.es.parent[h]]
            assert options
            e = min(options)
            actor.delete(e)
            actor.check()
            word.append(e)
            assert actor.d == initial_d
        assert sum(actor.active[e] for e in actor.incoming[h]) >= t-2
    loaded_at = len(word)
    work_at = actor.work["baseline_H_input_slots"]
    keep = (t+1)//2
    for external_head in heads:
        h = actor.index[external_head]
        while sum(actor.active[e] for e in actor.incoming[h]) > keep:
            options = [e for e in actor.certificate
                       if actor.arcs[e][1] == h and e != actor.es.parent[h]]
            assert options
            e = min(options)
            actor.delete(e)
            actor.check()
            word.append(e)
            assert actor.d == initial_d
    after_slots = actor.work["baseline_H_input_slots"] - work_at
    after_hits = len(word)-loaded_at
    assert len(word) == t*(t-keep)
    assert loaded_at <= 2*t
    assert after_slots >= after_hits*(t+t*keep)
    assert actor.work["stars_loaded"] == t and actor.work["true_parent_changes"] == 0
    row = actor.report()
    row.update(t=t, word=word, load_phase_deletions=loaded_at,
               dense_phase_hits=after_hits, dense_phase_input_slots=after_slots,
               baseline_slots_over_mn=actor.work["baseline_H_input_slots"]/(row["m"]*row["n"]),
               actual_D_always_flat=True)
    return row


def fast_two_tier(row):
    t = row["t"]
    banks, heads = tuple(range(1, t+1)), tuple(range(t+1, 2*t+1))
    arcs = [(0, b) for b in banks] + [(b, h) for h in heads for b in banks]
    result = audit_word(tuple(range(2*t+1)), arcs, row["word"], fast=True)
    assert result.get("candidate_H_input_slots", 0) == result.get("stars_loaded", 0) == 0
    assert result.get("true_parent_changes", 0) == 0
    assert result["fast_repairs"] == result["certificate_hits"]
    return dict(result, t=t, fast_union_slots_over_mn=result["fast_sparse_union_input_slots"]/(result["m"]*result["n"]))


def funnel_guard():
    # ES paths to q, p, and v share q, yet true D(v) is root:
    # r-q-v and r-z-p-v are internally disjoint. Fast test is NOT necessary.
    vertices = ("r", "q", "z", "p", "v")
    arcs = [("r", "q"), ("r", "z"), ("q", "p"), ("q", "v"),
            ("z", "p"), ("p", "v"), ("r", "v")]
    actor = HeadCompletion(vertices, arcs, "r", fast=True)
    before = dict(actor.d)
    actor.delete(6)
    actor.check()
    assert actor.d == before
    assert actor.work["fast_queries"] == actor.work["fast_unresolved"] == 1
    assert actor.work["fast_repairs"] == 0 and actor.work["stars_loaded"] == 1
    return actor.report()


def parallel_guard(k=128):
    # Repeated selected losses in one source group must not walk all k
    # parallel tokens at every consultation. The cursor skips each once.
    arcs = [(0, a) for a in (1, 2, 3)] + [(a, 4) for a in (1, 2, 3) for _ in range(k)]
    row = audit_word(tuple(range(5)), arcs, list(range(3+k, 3+2*k)), fast=True)
    assert row["fast_repairs"] == k
    assert row["candidate_H_input_slots"] == row["stars_loaded"] == 0
    assert row["fast_dead_token_skips"] == k
    assert row["fast_tail_group_visits"] <= 3*k
    return dict(row, parallel_tokens_per_source=k)


def add_row(total, row):
    for key, value in row.items():
        if isinstance(value, int) and not isinstance(value, bool):
            if key.startswith("peak_"):
                total[key] = max(total[key], value)
            else:
                total[key] += value


def regression(seed, words, exhaustive):
    rng, total, fast_total = random.Random(seed), Counter(), Counter()
    for _ in range(words):
        n = rng.randrange(3, 9)
        arcs = [(u, v) for u in range(n) for v in range(n)
                if u != v and rng.random() < .45]
        tokens = list(range(len(arcs)))
        rng.shuffle(tokens)
        add_row(total, audit_word(tuple(range(n)), arcs, tokens))
        add_row(fast_total, audit_word(tuple(range(n)), arcs, tokens, fast=True))
    four, fast_four = Counter(), Counter()
    if exhaustive:
        universe = [(u, v) for u in range(4) for v in range(4) if u != v]
        for mask in range(1 << len(universe)):
            arcs = [e for j, e in enumerate(universe) if mask >> j & 1]
            for t in range(len(arcs)):
                add_row(four, audit_word(tuple(range(4)), arcs, [t]))
                add_row(fast_four, audit_word(tuple(range(4)), arcs, [t], fast=True))
        assert four["original_deletions"] == 24576
    mixed = audit_word((0, "x", ("z",)), [(0, "x"), (0, "x"), ("x", ("z",)),
                      (0, ("z",)), (("z",), 0), ("x", "x")], [0, 4, 5, 3, 1, 2])
    fast_mixed = audit_word((0, "x", ("z",)), [(0, "x"), (0, "x"), ("x", ("z",)),
                           (0, ("z",)), (("z",), 0), ("x", "x")],
                          [0, 4, 5, 3, 1, 2], fast=True)
    two_tier = [two_tier_attack(t) for t in (4, 8, 12, 16)]
    return {"contract": "O(mn) certification scans proved; native candidate-production total OPEN",
            "seed": seed, "random_words": words, "random": dict(total),
            "fast_random": dict(fast_total), "exhaustive_four": dict(four),
            "fast_exhaustive_four": dict(fast_four), "mixed": mixed, "fast_mixed": fast_mixed,
            "two_tier": two_tier, "fast_two_tier": [fast_two_tier(row) for row in two_tier],
            "fast_funnel_guard": funnel_guard(), "fast_parallel_guard": parallel_guard(),
            "aggregation": "Across words, integer counters are summed; peak counters are maxima. Bounds are asserted per word, not on aggregate n*m.",
            "accounting": "Static H solves and static certificate births are LIVE PRODUCER work, not checker exemptions. Full-star membership checks run only in the explicitly post-update checker."}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=20261006)
    parser.add_argument("--random-words", type=int, default=100)
    parser.add_argument("--exhaustive-four", action="store_true")
    parser.add_argument("--output")
    args = parser.parse_args()
    result = regression(args.seed, args.random_words, args.exhaustive_four)
    data = json.dumps(result, indent=2, sort_keys=True)
    if args.output:
        Path(args.output).write_text(data+"\n", encoding="utf-8")
    print(data)


if __name__ == "__main__":
    main()
