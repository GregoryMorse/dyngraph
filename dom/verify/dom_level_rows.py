"""Shared ES-level row gates for native minimum rank queries.

One intrusive membership per original arc; AVL level catalogs per physical
head, not per source or dominator family. Catalog maintenance has a direct
O(mn log n) charge given the actual ES levels and exact main-D updates.
The latter are still supplied by the counted reference producer. General
positive gate-member volume and the complete dominator bound remain OPEN.
"""

from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))

import argparse
from bisect import bisect_left
from collections import Counter
from dataclasses import dataclass
import heapq
import json
from pathlib import Path
import random
import sys

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0, str(ROOT))
sys.path.append(str(ROOT / "lnf"))
from dom_divergent_support import ancestor, intervals
from dom_head_completion import add_row
from dom_mincost_rank import MinimumRepair, check_queries
from dom_residual_rank import Answer, FamilyQuery, ResidualRepair, verify_charge


@dataclass
class Cell:
    head: int
    level: int
    first: int | None = None
    last: int | None = None
    size: int = 0


@dataclass
class Node:
    cell: Cell
    left: Node | None = None
    right: Node | None = None
    height: int = 1


def height(node):
    return node.height if node else 0


def fix(node):
    node.height = 1+max(height(node.left), height(node.right))
    return node


def rotate_left(node):
    child = node.right
    node.right, child.left = child.left, node
    fix(node)
    return fix(child)


def rotate_right(node):
    child = node.left
    node.left, child.right = child.right, node
    fix(node)
    return fix(child)


def balance(node):
    fix(node)
    if height(node.left)-height(node.right) > 1:
        if height(node.left.left) < height(node.left.right):
            node.left = rotate_left(node.left)
        return rotate_right(node)
    if height(node.right)-height(node.left) > 1:
        if height(node.right.right) < height(node.right.left):
            node.right = rotate_right(node.right)
        return rotate_left(node)
    return node


class LevelRows:
    def __init__(self, actor):
        self.actor, self.work = actor, actor.work
        n, m = len(actor.vertices), len(actor.arcs)
        self.roots, self.before = [None]*(n+1), dict(actor.es.level)
        self.member, self.prev, self.next = [None]*m, [None]*m, [None]*m
        self.cells, self.count = 0, 0
        # Static original endpoint lookup: deterministic binary search,
        # including positional parallel arcs. No family-by-arc index.
        self.pairs = {}
        for u in actor.vertices:
            by_head = {}
            for token in actor.outgoing[u]:
                x = actor.arcs[token][1]
                by_head.setdefault(x, []).append(token)
            keys = sorted(by_head)
            self.pairs[u] = keys, [by_head[x] for x in keys]
        bounds = intervals(actor.d, actor.root)
        for token, (u, x) in enumerate(actor.arcs):
            self.work["row_birth_input_visits"] += 1
            if actor.active[token] and actor.es.level[u] < actor.es.cap and not ancestor(bounds, x, u):
                self.attach(token, actor.es.level[u])

    def first(self, head, after=None):
        node, result = self.roots[head], None
        while node:
            self.work["row_catalog_steps"] += 1
            if after is None or node.cell.level > after:
                result, node = node.cell, node.left
            else:
                node = node.right
        return result

    def _put(self, node, head, level):
        self.work["row_catalog_steps"] += 1
        if node is None:
            self.cells += 1
            cell = Cell(head, level)
            return Node(cell), cell
        if level == node.cell.level:
            return node, node.cell
        if level < node.cell.level:
            node.left, cell = self._put(node.left, head, level)
        else:
            node.right, cell = self._put(node.right, head, level)
        return balance(node), cell

    def _drop(self, node, level):
        assert node is not None
        self.work["row_catalog_steps"] += 1
        if level < node.cell.level:
            node.left = self._drop(node.left, level)
        elif level > node.cell.level:
            node.right = self._drop(node.right, level)
        elif node.left is None or node.right is None:
            return node.left or node.right
        else:
            following = node.right
            while following.left:
                self.work["row_catalog_steps"] += 1
                following = following.left
            # Copy a CELL reference, never repoint its intrusive members.
            node.cell = following.cell
            node.right = self._drop(node.right, following.cell.level)
        return balance(node)

    def attach(self, token, level):
        assert self.member[token] is None
        x = self.actor.arcs[token][1]
        self.roots[x], cell = self._put(self.roots[x], x, level)
        previous = cell.last
        self.member[token], self.prev[token], self.next[token] = cell, previous, None
        if previous is None:
            cell.first = token
        else:
            self.next[previous] = token
        cell.last, cell.size = token, cell.size+1
        self.count += 1
        self.work["row_membership_attaches"] += 1

    def detach(self, token):
        cell = self.member[token]
        if cell is None:
            return
        previous, following = self.prev[token], self.next[token]
        if previous is None:
            cell.first = following
        else:
            self.next[previous] = following
        if following is None:
            cell.last = previous
        else:
            self.prev[following] = previous
        self.member[token], self.prev[token], self.next[token] = None, None, None
        cell.size, self.count = cell.size-1, self.count-1
        self.work["row_membership_detaches"] += 1
        if not cell.size:
            self.roots[cell.head] = self._drop(self.roots[cell.head], cell.level)
            self.cells -= 1

    def sync_levels(self, deleted):
        a = self.actor
        self.detach(deleted)
        for u in a.vertices:
            self.work["row_level_seed_visits"] += 1
            level, old = a.es.level[u], self.before[u]
            assert level >= old
            if level != old:
                self.before[u] = level
                for token in a.outgoing[u]:
                    self.work["row_level_incidence_visits"] += 1
                    if self.member[token] is not None:
                        self.detach(token)
                        if a.active[token] and level < a.es.cap:
                            self.attach(token, level)

    def retire_new_nulls(self, old):
        """Stream new TRUE dominator pairs, without retaining a pair matrix.

        DeltaAnc(u) = DeltaAnc(old_parent(u)) disjoint-union the NEW-tree
        path from new_parent(u) to (excluding) old_parent(u). A shared
        linked segment descriptor per changed old edge suffices.
        """
        a, new = self.actor, self.actor.d
        children = {u: [] for u in old}
        for u, h in old.items():
            self.work["row_D_seed_visits"] += 1
            if h is not None:
                children[h].append(u)
        refs, stack = {a.root: None}, [a.root]
        while stack:
            u = stack.pop()
            for w in children[u]:
                if w not in new:
                    continue  # a dead old ancestor has no surviving descendant
                assert u in new
                ref = refs[u]
                if new[w] != u:
                    ref = (new[w], u, ref)
                    self.work["row_D_segment_births"] += 1
                refs[w] = ref
                descriptor = ref
                keys, groups = self.pairs[w]
                while descriptor is not None:
                    x, stop, descriptor = descriptor
                    assert x != stop
                    while x != stop:
                        self.work["row_new_dominator_pairs"] += 1
                        i = bisect_left(keys, x)
                        if i < len(keys) and keys[i] == x:
                            for token in groups[i]:
                                self.work["row_new_null_input_visits"] += 1
                                self.detach(token)
                        x = new[x]
                        assert x is not None
                stack.append(w)
        self.work["row_peak_members"] = max(self.work["row_peak_members"], self.count)
        self.work["row_peak_cells"] = max(self.work["row_peak_cells"], self.cells)

    def check(self):
        """Checker-only structural and true-null census."""
        a, seen, cells = self.actor, set(), 0
        bounds = intervals(a.d, a.root)
        for head in a.vertices:
            def walk(node, lo=-1, hi=float("inf")):
                nonlocal cells
                if node is None:
                    return 0
                cell = node.cell
                assert lo < cell.level < hi and cell.head == head and cell.size > 0
                left = walk(node.left, lo, cell.level)
                right = walk(node.right, cell.level, hi)
                assert abs(left-right) <= 1 and node.height == 1+max(left, right)
                token, previous, count = cell.first, None, 0
                while token is not None:
                    u, x = a.arcs[token]
                    assert token not in seen and a.active[token] and x == head
                    assert self.member[token] is cell and self.prev[token] == previous
                    assert a.es.level[u] == cell.level and not ancestor(bounds, x, u)
                    seen.add(token)
                    token, previous, count = self.next[token], token, count+1
                assert count == cell.size and previous == cell.last
                cells += 1
                return node.height
            walk(self.roots[head])
        expected = {t for t, (u, x) in enumerate(a.arcs) if a.active[t]
                    and a.es.level[u] < a.es.cap and not ancestor(bounds, x, u)}
        assert seen == expected and len(seen) == self.count and cells == self.cells


class GatedQuery(FamilyQuery):
    def __init__(self, actor, v, tokens=None):
        super().__init__(actor, v, tokens)
        self.core_groups = None
        if tokens is not None:
            self.core_groups = {}
            for x, incoming in self.incoming.items():
                groups = {}
                for token in incoming:
                    self.work["gate_core_group_builds"] += 1
                    if actor.active[token] and actor.es.level[actor.arcs[token][0]] < actor.es.cap:
                        groups.setdefault(actor.es.level[actor.arcs[token][0]], []).append(token)
                self.core_groups[x] = sorted(groups), groups

    def first_group(self, x, after=None):
        if self.core_groups is None:
            return self.actor.rows.first(x, after)
        levels, groups = self.core_groups[x]
        i = 0 if after is None else bisect_left(levels, after+1)
        return (levels[i], groups[levels[i]]) if i < len(levels) else None

    @staticmethod
    def group_level(group):
        return group.level if isinstance(group, Cell) else group[0]

    def members(self, group):
        if not isinstance(group, Cell):
            yield from group[1]
            return
        token = group.first
        while token is not None:
            yield token
            token = self.actor.rows.next[token]

    def run(self, capture=False):
        a, h, v = self.actor, self.h, self.v
        source, sink = (h, 1), (v, 0)
        parent, distance = {sink: None}, {sink: 0}
        queue, settled, scanned, offpath_arcs = [(0, 0, 0, sink)], set(), [], []
        serial, found = 0, False

        def push(value, kind, payload):
            nonlocal serial
            serial += 1
            heapq.heappush(queue, (value, -serial, kind, payload))
            self.work["minimum_heap_pushes"] += 1
            self.work["minimum_heap_peak"] = max(self.work["minimum_heap_peak"], len(queue))

        def offer(x, toward, step, value):
            if x not in settled and value < distance.get(x, float("inf")):
                distance[x], parent[x] = value, (toward, step)
                push(value, 0, x)
            return x == source

        def gate(x, state_value, group):
            if group is not None:
                reduced = 1+self.group_level(group)-a.es.level[x]
                assert reduced >= 0
                push(state_value+reduced, 1, (x, state_value, group))

        while queue and not found:
            value, _, kind, payload = heapq.heappop(queue)
            self.work["minimum_heap_pops"] += 1
            if kind == 1:
                x, state_value, group = payload
                state = (x, 0)
                assert state in settled and distance[state] == state_value
                self.work["gate_row_extractions"] += 1
                for token in self.members(group):
                    self.work["input_visits"] += 1
                    assert a.active[token]
                    u, _ = a.arcs[token]
                    top = self.anchor.get(u)
                    if top is None or top == x or top == v:
                        continue
                    self.work["minimum_reduced_cost_reads"] += 1
                    if capture == 2 and x not in self.on_path and top not in self.on_path:
                        offpath_arcs.append(token)
                        self.work["offpath_relation_captures"] += 1
                    if offer((top, 1), state, ("arc", token, 1), value):
                        assert u == h and value == state_value
                        found = True
                        break
                if not found:
                    gate(x, state_value, self.first_group(x, self.group_level(group)))
                continue
            state = payload
            if state in settled or value != distance[state]:
                self.work["minimum_heap_stales"] += 1
                continue
            settled.add(state)
            self.work["state_pops"] += 1
            x, side = state
            if side == 0:
                assert x != h
                scanned.append(x)
                gate(x, value, self.first_group(x))
                if x in self.on_path and x not in (h, v):
                    offer((x, 1), state, ("copy", x, -1), value)
            else:
                assert x not in (h, v)
                if x not in self.on_path:
                    offer((x, 0), state, ("copy", x, 1), value)
                if x in self.next_unit:
                    following, token = self.next_unit[x]
                    offer((following, 0), state, ("arc", token, -1), value)
        assert len(settled) <= 2*len(self.cells)
        if not found:
            cuts = [x for x in self.on_path if x not in (h, v)
                    and (x, 1) in distance and (x, 0) not in distance]
            assert len(cuts) == 1 and cuts[0] not in scanned
            self.work["negative_queries"] += 1
            answer = Answer(None, cuts[0], tuple(scanned), self.work)
            answer.minimum_pair_value = None
            return answer
        source_value, _, kind, state = heapq.heappop(queue)
        assert kind == 0 and state == source and source_value == distance[source]
        self.work["minimum_heap_pops"] += 1
        self.work["minimum_source_extractions"] += 1
        self.work["state_pops"] += 1
        answer = self.finish(parent, scanned, capture, offpath_arcs)
        answer.minimum_pair_value = sum(len(path) for path in answer.paths)
        assert answer.minimum_pair_value == 2*(a.es.level[v]-a.es.level[h])+distance[source]
        self.work["minimum_final_reduced_distance"] += distance[source]
        return answer


class GatedRepair(MinimumRepair):
    def __init__(self, vertices, arcs, root):
        super().__init__(vertices, arcs, root)
        self.rows = LevelRows(self)
        self.row_synced = False
        self.checker_old_D, self.checker_pair_delta = None, 0

    def delete(self, token):
        old = dict(self.d)
        pairs_before = self.work["row_new_dominator_pairs"]
        self.work["row_old_parent_seed_visits"] += len(old)
        self.row_synced = False
        super().delete(token)
        if not self.row_synced:
            self.rows.sync_levels(token)
        self.rows.retire_new_nulls(old)
        # CHECKER-only old map. No ancestry matrix enters live discovery.
        self.checker_old_D = old
        self.checker_pair_delta = self.work["row_new_dominator_pairs"]-pairs_before

    def separated_repair(self, token):
        self.rows.sync_levels(token)
        self.row_synced = True
        return super().separated_repair(token)

    def run_query(self, v, tokens=None):
        query = GatedQuery(self, v, tokens)
        answer = query.run(capture=self.capture_mode if tokens is None else False)
        scope = "residual_core_" if tokens is not None else "residual_full_"
        for key, value in answer.work.items():
            if key == "minimum_heap_peak":
                self.work[scope+key] = max(self.work[scope+key], value)
            else:
                self.work[scope+key] += value
        self.checker_queries.append((query.h, v, None if tokens is None else tuple(tokens),
                                     answer.minimum_pair_value))
        if tokens is None:
            self.work["residual_negative_input_visits" if answer.cut is not None
                      else "residual_positive_input_visits"] += answer.work["input_visits"]
            if answer.paths is not None:
                self.work["forest_replacements"] += 1
                self.work["forest_new_token_visits"] += len(answer.discovery)
                self.discovery = set(answer.discovery)
                self.work["forest_peak_tokens"] = max(self.work["forest_peak_tokens"], len(self.discovery))
                self.after_capture(answer, query)
        return answer

    def check(self):
        super().check()
        self.rows.check()
        n, m = len(self.vertices), len(self.arcs)
        assert self.rows.count <= m and self.rows.cells <= m
        assert self.work["row_level_incidence_visits"] <= m*n
        assert self.work["row_new_dominator_pairs"] <= m*n
        assert self.work["row_new_null_input_visits"] <= m
        if self.checker_old_D is not None:
            expected = 0
            for u in self.d:
                ancestors, x = set(), self.checker_old_D[u]
                while x is not None:
                    ancestors.add(x)
                    x = self.checker_old_D[x]
                x = self.d[u]
                while x is not None:
                    expected += x not in ancestors
                    x = self.d[x]
            assert self.checker_pair_delta == expected
            self.work["checker_new_ancestor_pairs"] += expected

    def report(self):
        return dict(super().report(), shared_ES_level_catalog=True,
                    exact_D_callback_priced=False, global_positive_gate_volume_closed=False,
                    optimum_required_for_core_acceptance=True)


class RankGatedRepair(GatedRepair):
    def separated_repair(self, token):
        self.rows.sync_levels(token)
        self.row_synced = True
        # Accept ANY physical sparse-core pair. Minimum order is merely
        # discovery, not an extra optimum-maintenance responsibility.
        return ResidualRepair.separated_repair(self, token)

    def report(self):
        return dict(super().report(), optimum_required_for_core_acceptance=False)


def audit_word(vertices, arcs, word, root=0, rank_only=False):
    actor = (RankGatedRepair if rank_only else GatedRepair)(vertices, arcs, root)
    actor.check()
    ledger = set()
    for token in word:
        actor.delete(token)
        actor.check()
        verify_charge(actor, ledger)
        check_queries(actor)
    return actor.report()


def temporal(t, eras, rank_only=False):
    tails, heads = tuple(range(3, t+3)), tuple(range(t+3, t+eras+3))
    vertices = tuple(range(t+eras+3))
    arcs = [(0, 1), (0, 2)]+[(0, v) for v in heads]+[(1, v) for v in heads]
    arcs += [(1, u) for u in tails]+[(v, u) for u in tails for v in heads]
    arcs += [(u, w) for w in tails for u in tails if u != w]
    arcs += [(2, u) for u in tails]+[(u, v) for v in heads for u in tails]
    actor = (RankGatedRepair if rank_only else GatedRepair)(vertices, arcs, 0)
    counts, word = Counter(), []
    actor.check()
    flat = dict(actor.d)
    for external in heads:
        v = actor.index[external]
        choices = [next(e for e in actor.incoming[v] if actor.arcs[e][0] == actor.root)]
        while choices:
            token = choices[0]
            assert token in actor.certificate
            actor.delete(token)
            actor.check()
            check_queries(actor)
            assert actor.d == flat
            if not rank_only:
                assert actor.last_minimum_answer == (actor.root, v, 5)
            word.append(token)
            if actor.last_capture_source is not None:
                counts[actor.last_capture_source, v, actor.last_capture_forbidden] += 1
            live = [e for e in actor.incoming[v] if actor.active[e]
                    and actor.names[actor.arcs[e][0]-1] in tails]
            choices = sorted(e for e in actor.certificate if e in live) if len(live) > 1 else []
            if len(live) > 1:
                assert choices
    row = actor.report()
    assert len(word) == eras*t
    assert row["positive_discovery_record_visits"] <= 3*eras*t*(eras+t+4)
    return dict(row, t=t, eras=eras, word=word,
                checker_max_fixed_source_target_unit=max(counts.values(), default=0))


def catalog_guard(rank_only=False):
    """Actual fixed-D word, many distinct live levels in ONE row.

    The balanced shuffled removals exercise AVL two-child replacements.
    This is catalog structural coverage, not positive-search coverage.
    """
    length = 32
    left, right = tuple(range(1, length+1)), tuple(range(length+1, 2*length+1))
    head = 2*length+1
    vertices = tuple(range(head+1))
    arcs = [(0, left[0]), (0, right[0]), (0, head)]
    arcs += list(zip(left, left[1:]))+list(zip(right, right[1:]))
    start = len(arcs)
    arcs += [(u, head) for pair in zip(left, right) for u in pair]
    word = list(range(start, len(arcs)))
    random.Random(20261014).shuffle(word)
    return audit_word(vertices, arcs, word, rank_only=rank_only)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--random-words", type=int, default=100)
    parser.add_argument("--seed", type=int, default=20261013)
    parser.add_argument("--exhaustive-four", action="store_true")
    parser.add_argument("--rank-only", action="store_true",
                        help="Accept any valid sparse pair; optimum used only for query order.")
    parser.add_argument("--output", type=Path, default=ROOT / "dom/dom_level_rows_results.json")
    args = parser.parse_args()
    def audit(vertices, arcs, word, root=0):
        return audit_word(vertices, arcs, word, root, args.rank_only)
    rng, total = random.Random(args.seed), Counter()
    for _ in range(args.random_words):
        n = rng.randrange(3, 10)
        arcs = [(u, v) for u in range(n) for v in range(n) if u != v and rng.random() < .35]
        rng.shuffle(arcs)
        word = list(range(len(arcs)))
        rng.shuffle(word)
        add_row(total, audit(tuple(range(n)), arcs, word))
    seed = [(0, 1), (0, 2), (0, 4), (1, 3), (4, 3), (2, 3), (1, 4), (3, 4)]
    focused = {
        "upstream_root_zero": audit(tuple(range(5)), seed, [2]),
        "upstream_nonroot_source": audit(tuple(range(6)),
            [(0, 1)]+[(u+1, v+1) for u, v in seed], [3]),
        "parallel_self_root_in": audit(tuple(range(4)),
            [(0, 1), (0, 1), (0, 2), (1, 3), (2, 3), (3, 1),
             (3, 3), (2, 0), (1, 2), (3, 2)], [0, 1, 4, 6, 7, 2, 3, 8, 9, 5]),
        "isolated_self_loop": audit(tuple(range(3)), [(0, 1), (1, 1)], [0, 1]),
        "nested_cut": audit(tuple(range(6)),
            [(0, 1), (1, 2), (2, 3), (1, 4), (3, 4), (3, 5), (4, 5), (5, 4)], [3]),
        "mixed_identifiers": audit(("root", 0, "s", 7),
            [("root", 0), ("root", "s"), (0, 7), ("s", 7), (7, 0)], [0, 4, 2], "root"),
        "catalog_many_levels": catalog_guard(args.rank_only)}
    result = dict(seed=args.seed, random_words=args.random_words, random=dict(total),
                  general_bound_closed=False, rank_only=args.rank_only, focused_guards=focused,
                  temporal=[temporal(t, t, args.rank_only) for t in (2, 3, 4, 6, 8, 12, 16)],
                  temporal_asymmetric=[temporal(4, 9, args.rank_only), temporal(9, 4, args.rank_only)])
    if args.exhaustive_four:
        all_arcs = [(u, v) for u in range(4) for v in range(4) if u != v]
        total = Counter()
        for mask in range(1 << len(all_arcs)):
            arcs = [e for i, e in enumerate(all_arcs) if mask >> i & 1]
            for token in range(len(arcs)):
                add_row(total, audit(tuple(range(4)), arcs, [token]))
        result["exhaustive_four"] = dict(total)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n", encoding="utf-8")
    keys = ("t", "forest_replacements", "residual_positive_input_visits",
            "positive_discovery_record_visits", "checker_max_fixed_source_target_unit")
    print(json.dumps(dict(status="PASS", random=result["random"],
                          temporal=[{k: row.get(k, 0) for k in keys}
                                    for row in result["temporal"]]), indent=2))


if __name__ == "__main__":
    main()
