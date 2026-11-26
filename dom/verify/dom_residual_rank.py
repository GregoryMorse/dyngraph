"""Native derived-family rank query; negative scans have a global budget.

Positive original-input scans remain OPEN. Optional sparse-core-plus-head-
star discovery precedes the full query. Static certificate compression and
the negative-update fallback remain COUNTED LIVE producers. All LT/BFS truth
checks occur afterward. No weighted ST-optimum theorem is claimed here.
"""

from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))

import argparse
from collections import Counter, deque
from dataclasses import dataclass
import json
from pathlib import Path
import random
import sys

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0, str(ROOT))
sys.path.append(str(ROOT / "lnf"))
from dom_divergent_support import ancestor, intervals
from dom_head_completion import HeadCompletion, add_row


@dataclass
class Answer:
    paths: tuple | None
    cut: int | None
    scanned: tuple
    work: Counter
    discovery: tuple = ()
    offpath_arcs: tuple = ()


class FamilyQuery:
    """One O(n)-space transient context, no family-by-arc state matrix.

    The OLD exact main D defines children of h. An original incoming arc
    of child x projects from the child-of-h containing its tail. Self-group
    arcs are null. The CURRENT native ES tree lifts every projected arc.
    """
    def __init__(self, actor, v, tokens=None):
        self.actor, self.v, self.h = actor, v, actor.d[v]
        self.work = Counter()
        kids = {x: [] for x in actor.d}
        for x, p in actor.d.items():
            self.work["context_vertices"] += 1
            if p is not None:
                kids[p].append(x)
        self.cells = {self.h, *kids[self.h]}
        self.anchor = {self.h: self.h}
        todo = [(x, x) for x in kids[self.h]]
        while todo:
            x, top = todo.pop()
            self.work["context_descendants"] += 1
            self.anchor[x] = top
            todo.extend((c, top) for c in kids[x])
        if tokens is None:
            self.incoming = actor.incoming
        else:
            self.incoming = {x: [] for x in self.cells}
            # Stable ORIGINAL order is a policy, not an optimum-cost order.
            for token in sorted(tokens):
                self.work["core_token_builds"] += 1
                if actor.arcs[token][1] in self.cells:
                    self.incoming[actor.arcs[token][1]].append(token)
        path, x = [], v
        while x != self.h:
            token = actor.es.parent[x]
            assert token is not None and actor.active[token]
            self.work["first_unit_tree_steps"] += 1
            path.append(token)
            x = actor.arcs[token][0]
        self.unit, self.next_unit, self.on_path = [], {}, {self.h}
        for token in reversed(path):
            u, x = actor.arcs[token]
            a, b = self.anchor[u], self.anchor[x]
            if a != b:
                assert x == b and b in self.cells and b not in self.on_path
                self.unit.append(token)
                self.next_unit[a] = (b, token)
                self.on_path.add(b)
        assert self.unit and actor.arcs[self.unit[-1]][1] == v
        # Forward-minimum identity: parent colors along the ACTUAL tree
        # path are distinguished by d(parent_D). This linear assertion
        # reads no oracle and is CHARGED preparation, not a correction.
        route = [self.h] + [actor.arcs[t][1] for t in reversed(path)]
        positions = {x: i for i, x in enumerate(route)}
        weights = [actor.es.level[actor.d[x]] for x in route[1:]]
        suffix = [None]*len(weights)
        best = None
        for i in range(len(weights)-1, -1, -1):
            candidate = (weights[i], route[i+1])
            if best is None or candidate[0] <= best[0]:
                best = candidate
            suffix[i] = best
        for x, (following, token) in self.next_unit.items():
            assert suffix[positions[x]] == (actor.es.level[self.h], following)
            assert token == actor.es.parent[following]
        self.work["successor_formula_visits"] += len(route)+len(weights)+len(self.next_unit)

    def run(self, capture=False):
        a, h, v = self.actor, self.h, self.v
        source, sink = (h, 1), (v, 0)  # OUT / IN
        parent, queue, scanned = {sink: None}, deque([sink]), []
        offpath_arcs = []

        def add(x, toward, step):
            if x not in parent:
                parent[x] = (toward, step)
                queue.append(x)
            return x == source

        found = False
        while queue and not found:
            state = queue.popleft()
            x, side = state
            self.work["state_pops"] += 1
            if side == 0:
                assert x != h
                scanned.append(x)
                for token in self.incoming[x]:
                    self.work["input_visits"] += 1
                    if not a.active[token]:
                        continue
                    u, _ = a.arcs[token]
                    top = self.anchor.get(u)
                    if top is None or top == x or top == v:
                        continue
                    if capture == 2 and x not in self.on_path and top not in self.on_path:
                        offpath_arcs.append(token)
                        self.work["offpath_relation_captures"] += 1
                    # Original arcs have capacity TWO: they cannot cut a
                    # one-unit flow, and direct h->v can serve both paths.
                    if add((top, 1), state, ("arc", token, 1)):
                        found = True
                        break
                if not found and x in self.on_path and x not in (h, v):
                    add((x, 1), state, ("copy", x, -1))
            else:
                assert x != v and x != h
                if x not in self.on_path:
                    add((x, 0), state, ("copy", x, 1))
                if x in self.next_unit:
                    following, token = self.next_unit[x]
                    add((following, 0), state, ("arc", token, -1))
        if not found:
            cuts = [x for x in self.on_path if x not in (h, v)
                    and (x, 1) in parent and (x, 0) not in parent]
            assert len(cuts) == 1, "one-unit cut is exactly one copy edge"
            assert cuts[0] not in scanned
            self.work["negative_queries"] += 1
            return Answer(None, cuts[0], tuple(scanned), self.work)

        return self.finish(parent, scanned, capture, offpath_arcs)

    def finish(self, parent, scanned, capture=False, offpath_arcs=()):
        """Lift a produced residual augmentation; no search or oracle here."""
        a, h, v = self.actor, self.h, self.v
        source, sink = (h, 1), (v, 0)
        flow = Counter(self.unit)
        state = source
        while state != sink:
            toward, step = parent[state]
            if step[0] == "arc":
                flow[step[1]] += step[2]
            state = toward
        outgoing = {x: [] for x in self.cells}
        for token, count in flow.items():
            assert 0 <= count <= 2
            if count:
                outgoing[self.anchor[a.arcs[token][0]]].append(token)
        paths = []
        for _ in range(2):
            x, projected, visited = h, [], {h}
            while x != v:
                token = next(t for t in outgoing[x] if flow[t] > 0)
                flow[token] -= 1
                x = a.arcs[token][1]
                assert x not in visited
                visited.add(x)
                projected.append(token)
            lifted = []
            for token in projected:
                u, x = a.arcs[token]
                top, segment = self.anchor[u], []
                while u != top:
                    tree_token = a.es.parent[u]
                    assert tree_token is not None and a.active[tree_token]
                    self.work["lift_tree_steps"] += 1
                    segment.append(tree_token)
                    u = a.arcs[tree_token][0]
                    assert self.anchor[u] == top
                lifted.extend(reversed(segment))
                lifted.append(token)
            # Production checks touch ONLY the returned O(n) path data.
            reached, path_vertices = h, {h}
            for token in lifted:
                u, x = a.arcs[token]
                assert a.active[token] and u == reached and x not in path_vertices
                path_vertices.add(x)
                reached = x
            assert reached == v
            paths.append((tuple(lifted), path_vertices))
        assert paths[0][1] & paths[1][1] == {h, v}
        self.work["positive_queries"] += 1
        discovery = ()
        if capture:
            tokens = set()
            for predecessor in parent.values():
                self.work["search_forest_state_visits"] += 1
                if predecessor is not None and predecessor[1][0] == "arc":
                    tokens.add(predecessor[1][1])
            discovery = tuple(sorted(tokens))
            assert len(discovery) <= 2*len(self.cells)
            self.work["search_forest_tokens"] += len(discovery)
        return Answer(tuple(p[0] for p in paths), None, tuple(scanned), self.work,
                      discovery, tuple(offpath_arcs))


class ResidualRepair(HeadCompletion):
    def __init__(self, vertices, arcs, root, core=True, es_prefix=True):
        self.core, self.es_prefix, self.last_negative = core, es_prefix, None
        super().__init__(vertices, arcs, root, fast=True)

    def run_query(self, v, tokens=None):
        answer = FamilyQuery(self, v, tokens).run()
        scope = "residual_core_" if tokens is not None else "residual_full_"
        for key, value in answer.work.items():
            self.work[scope+key] += value
        if tokens is None:
            self.work["residual_negative_input_visits" if answer.cut is not None
                      else "residual_positive_input_visits"] += answer.work["input_visits"]
        return answer

    def target_star(self, v):
        tokens = set(self.certificate)
        tokens.update(t for t in self.es.parent.values() if t is not None)
        for u, group in self.tail_groups[v].items():
            self.work["residual_star_group_visits"] += 1
            i = self.group_cursor[u, v]
            while i < len(group) and not self.active[group[i]]:
                i += 1
                self.work["residual_star_dead_skips"] += 1
            self.group_cursor[u, v] = i
            if i < len(group):
                tokens.add(group[i])
        tokens = {t for t in tokens if self.active[t]}
        assert len(tokens) <= 4*len(self.vertices)
        return tokens

    def separated_repair(self, token):
        if self.es_prefix and super().separated_repair(token):
            return True
        v = self.arcs[token][1]
        if v == self.root or v not in self.es.reachable():
            return False
        answer = self.run_query(v, self.target_star(v)) if self.core else None
        if answer is None or answer.paths is None:
            answer = self.run_query(v)
        if answer.paths is None:
            self.last_negative = (answer.cut, answer.scanned)
            return False  # exact-H fallback remains counted
        paths = {t for path in answer.paths for t in path}
        for t in paths:
            self.admit(t)
        union = (self.certificate - {token}) | paths
        assert len(union) <= 4*max(0, len(self.d)-1)
        self.work["residual_union_input_slots"] += len(union)
        built, certificate = self.birth_certificate(tuple(sorted(union)))
        assert built == self.d
        self.certificate = certificate
        self.work["residual_positive_repairs"] += 1
        return True

    def delete(self, token):
        self.last_negative = None
        super().delete(token)

    def assert_budgets(self):
        super().assert_budgets()
        n, m = len(self.vertices), len(self.arcs)
        assert self.work["residual_negative_input_visits"] <= m*n
        assert self.work["residual_star_group_visits"] <= m*n
        assert self.work["residual_star_dead_skips"] + self.work["fast_dead_token_skips"] <= m
        assert self.work["residual_union_input_slots"] <= 4*m*n
        for scope in ("residual_core_", "residual_full_"):
            assert self.work[scope+"context_vertices"] <= m*n
            assert self.work[scope+"context_descendants"] <= m*n
            assert self.work[scope+"state_pops"] <= 2*m*n
            assert self.work[scope+"first_unit_tree_steps"] <= m*n
            assert self.work[scope+"lift_tree_steps"] <= 2*m*n
            assert self.work[scope+"successor_formula_visits"] <= 3*m*n
        assert self.work["residual_core_core_token_builds"] <= 4*m*n
        assert self.work["residual_core_input_visits"] <= 4*m*n

    def check(self):
        super().check()
        if self.last_negative is not None:
            cut, scanned = self.last_negative
            bounds = intervals(self.d, self.root)
            assert all(cut != x and ancestor(bounds, cut, x) for x in scanned)

    def report(self):
        return dict(super().report(), native_family_query=True,
                    negative_full_query_scan_budget_closed=True,
                    general_total_bound_closed=False)


def verify_charge(actor, ledger):
    """CHECKER-ONLY quadratic fact ledger; NOT maintained support state."""
    if actor.last_negative is not None:
        cut, scanned = actor.last_negative
        for x in scanned:
            assert (cut, x) not in ledger, "negative raw scan must gain a fresh true dominator"
            ledger.add((cut, x))


def audit_word(vertices, arcs, word, root=0, core=True, es_prefix=True):
    actor = ResidualRepair(vertices, arcs, root, core, es_prefix)
    ledger = set()
    actor.check()
    for token in word:
        actor.delete(token)
        actor.check()
        verify_charge(actor, ledger)
    return dict(actor.report(), checker_negative_fact_count=len(ledger),
                full_positive_scan_budget_closed=False,
                negative_update_fallback_native_bound_closed=False)


def dense_shared_branch(t, core):
    """A legal selected-arc word; actual D stays flat, input tie order fixed.

    q,z are root children; banks have q/z feeds; payloads have q and
    all terminal-head feeds. Dense payload IN scans precede every bank
    exit in reverse BFS. One terminal head's direct root feed survives.
    """
    q, z = 1, 2
    banks = tuple(range(3, t+3))
    heads = tuple(range(t+3, 2*t+3))
    payloads = tuple(range(2*t+3, 3*t+3))
    vertices = tuple(range(3*t+3))
    arcs = [(0, q), (0, z)]
    arcs += [(a, u) for u in banks for a in (q, z)]
    arcs += [(a, v) for v in heads for a in (0, q)]
    arcs += [(q, p) for p in payloads]
    arcs += [(v, p) for p in payloads for v in heads]
    arcs += [(p, other) for other in payloads for p in payloads if p != other]
    arcs += [(p, v) for v in heads for p in payloads]
    arcs += [(u, v) for v in heads for u in banks]
    assert len(arcs) == 4*t*t+4*t+2
    actor = ResidualRepair(vertices, arcs, 0, core=core, es_prefix=True)
    actor.check()
    flat, word = dict(actor.d), []
    for external in heads[:-1]:
        v = actor.index[external]
        direct = next(e for e in actor.incoming[v] if actor.arcs[e][0] == actor.root)
        assert direct in actor.certificate
        actor.delete(direct)
        actor.check()
        word.append(direct)
        if not core:
            while True:
                options = [e for e in actor.certificate if actor.arcs[e][1] == v
                           and actor.names[actor.arcs[e][0]-1] in payloads]
                if not options:
                    break
                e = min(options)
                actor.delete(e)
                actor.check()
                word.append(e)
        assert actor.d == flat
    row = actor.report()
    assert row["true_parent_changes"] == row["candidate_H_input_slots"] == 0
    if not core:
        assert len(word) == t*t-1
        assert row["residual_positive_input_visits"] >= t*t*(t*t-1)
    return dict(row, t=t, core=core, word=word,
                actual_D_always_flat=True,
                positive_scan_ratio=row.get("residual_positive_input_visits", 0)/(len(arcs)*len(vertices)))


def temporal_shared_branch(t, eras):
    """Core-star reset by genuine root-feed deletions, not catalog resets.

    Each tail's initially selected non-q feed is the first head. Every
    full augmentation takes the next live head feed (z in the last era).
    Its terminal arc is then genuinely deleted. Dense tail-to-tail arcs
    are never admitted by that winning path, so the sparse core cannot
    use them as dormant bridges. ALL deletions use the maintained C.
    """
    q, z = 1, 2
    tails = tuple(range(3, t+3))
    heads = tuple(range(t+3, t+eras+3))
    vertices = tuple(range(t+eras+3))
    arcs = [(0, q), (0, z)] + [(0, v) for v in heads] + [(q, v) for v in heads]
    arcs += [(q, u) for u in tails]
    arcs += [(v, u) for u in tails for v in heads]
    arcs += [(u, other) for other in tails for u in tails if u != other]
    arcs += [(z, u) for u in tails]
    arcs += [(u, v) for v in heads for u in tails]
    assert len(arcs) == 2*eras*t+t*t+t+2*eras+2
    actor = ResidualRepair(vertices, arcs, 0, core=True, es_prefix=True)
    actor.check()
    for external in tails:
        u = actor.index[external]
        assert {actor.names[actor.arcs[e][0]-1] for e in actor.certificate
                if actor.arcs[e][1] == u} == {q, heads[0]}, "actual native birth condition"
    flat, word = dict(actor.d), []
    for external in heads:
        v = actor.index[external]
        direct = next(e for e in actor.incoming[v] if actor.arcs[e][0] == actor.root)
        assert direct in actor.certificate
        actor.delete(direct)
        actor.check()
        word.append(direct)
        while sum(actor.active[e] for e in actor.incoming[v]
                  if actor.names[actor.arcs[e][0]-1] in tails) > 1:
            options = [e for e in actor.certificate if actor.arcs[e][1] == v
                       and actor.names[actor.arcs[e][0]-1] in tails]
            assert len(options) == 1
            e = options[0]
            actor.delete(e)
            actor.check()
            word.append(e)
            assert actor.d == flat
    row = actor.report()
    assert len(word) == eras*t
    assert row["residual_full_positive_queries"] == row["residual_core_negative_queries"] == eras*t
    assert row.get("residual_core_positive_queries", 0) == row.get("fast_repairs", 0) == 0
    assert row["candidate_H_input_slots"] == row["true_parent_changes"] == 0
    lower = eras*(eras+t+1)*t*(t+1)//2
    assert row["residual_positive_input_visits"] >= lower
    return dict(row, t=t, eras=eras, word=word, actual_D_always_flat=True,
                native_initial_pair_condition=True, analytic_input_lower_bound=lower,
                positive_scan_ratio=row["residual_positive_input_visits"]/(len(arcs)*len(vertices)))


def core_failure_seed():
    arcs = [(0, 1), (0, 2), (0, 4), (1, 3), (4, 3), (2, 3), (1, 4), (3, 4)]
    actor = ResidualRepair(tuple(range(5)), arcs, 0)
    assert actor.certificate == {0, 1, 2, 3, 4}
    before = dict(actor.d)
    actor.delete(2)
    actor.check()
    assert actor.d == before
    assert actor.work["residual_core_negative_queries"] == actor.work["residual_full_positive_queries"] == 1
    assert actor.work["candidate_H_input_slots"] == 0
    return dict(actor.report(), word=[2], arcs=arcs)


def nested_cut_guard():
    # The cut child x contains w; only siblings y,v are scanned. The new
    # TRUE idom(v) is w, so a returned cut is not an exact affected-tree update.
    arcs = [(0, 1), (1, 2), (2, 3), (1, 4), (3, 4), (3, 5), (4, 5), (5, 4)]
    row = audit_word(tuple(range(6)), arcs, [3], core=False, es_prefix=False)
    assert row["residual_full_negative_queries"] == 1
    assert row["checker_negative_fact_count"] == 2
    assert row["residual_negative_input_visits"] == 5
    return row


def regression(seed, words, exhaustive):
    rng = random.Random(seed)
    raw, core_total, four, core_four = Counter(), Counter(), Counter(), Counter()
    for _ in range(words):
        n = rng.randrange(3, 10)
        arcs = [(u, v) for u in range(n) for v in range(n)
                if u != v and rng.random() < .45]
        word = list(range(len(arcs)))
        rng.shuffle(word)
        add_row(raw, audit_word(tuple(range(n)), arcs, word, core=False, es_prefix=False))
        add_row(core_total, audit_word(tuple(range(n)), arcs, word))
    if exhaustive:
        universe = [(u, v) for u in range(4) for v in range(4) if u != v]
        for mask in range(1 << len(universe)):
            arcs = [e for j, e in enumerate(universe) if mask >> j & 1]
            for token in range(len(arcs)):
                add_row(four, audit_word(tuple(range(4)), arcs, [token], core=False, es_prefix=False))
                add_row(core_four, audit_word(tuple(range(4)), arcs, [token]))
        assert four["original_deletions"] == 24576
    funnel = [("r", "q"), ("r", "z"), ("q", "p"), ("q", "v"),
              ("z", "p"), ("p", "v"), ("r", "v")]
    return {"contract": "Negative full-query input scans O(mn); positive discovery and negative-update fallback OPEN",
            "seed": seed, "random_words": words, "raw_random": dict(raw),
            "core_random": dict(core_total), "raw_exhaustive_four": dict(four),
            "core_exhaustive_four": dict(core_four),
            "funnel": audit_word(("r", "q", "z", "p", "v"), funnel, [6], root="r"),
            "dense_raw": [dense_shared_branch(t, False) for t in (3, 4, 6, 8)],
            "dense_core": [dense_shared_branch(t, True) for t in (3, 4, 6, 8)],
            "temporal_core": [temporal_shared_branch(t, t) for t in (2, 3, 4, 6, 8, 12, 16)],
            "temporal_asymmetric": [temporal_shared_branch(4, 9), temporal_shared_branch(9, 4)],
            "core_failure_seed": core_failure_seed(), "nested_cut_guard": nested_cut_guard(),
            "mixed_parallel": audit_word((0, "x", ("z",)),
                [(0, "x"), (0, "x"), ("x", ("z",)), (0, ("z",)), (("z",), 0), ("x", "x")],
                [0, 4, 5, 3, 1, 2], core=False, es_prefix=False),
            "temporal_proof_scope": "All-parameter lower bound for the explicit legal q/first-head initial trees; finite generic static births agree, but an all-parameter GT tie law is not claimed.",
            "accounting": "Original scans and static compression/fallback are LIVE; quadratic negative-fact ledger is CHECKER-ONLY. A raw BFS counter is not a weighted legal ST-wave counter."}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=20261007)
    parser.add_argument("--random-words", type=int, default=100)
    parser.add_argument("--exhaustive-four", action="store_true")
    parser.add_argument("--output")
    parser.add_argument("--summary", action="store_true")
    args = parser.parse_args()
    result = regression(args.seed, args.random_words, args.exhaustive_four)
    data = json.dumps(result, indent=2, sort_keys=True)
    if args.output:
        Path(args.output).write_text(data+"\n", encoding="utf-8")
    if args.summary:
        print(json.dumps({"checks": "PASS", "contract": result["contract"],
            "random_deletions": result["raw_random"].get("original_deletions", 0),
            "raw_four_transitions": result["raw_exhaustive_four"].get("original_deletions", 0),
            "core_four_transitions": result["core_exhaustive_four"].get("original_deletions", 0),
            "temporal_sizes": [r["t"] for r in result["temporal_core"]],
            "general_total_bound_closed": False}, indent=2))
    else:
        print(data)


if __name__ == "__main__":
    main()
