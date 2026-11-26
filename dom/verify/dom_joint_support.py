"""Node-shared static joint-SCC support and the unchanged-topology update path.

This is not a complete decremental dominator algorithm. A deleted edge is
routed without membership matrices; a zero-degree seed returns NEEDS_REPAIR.
The experiment harness explicitly rebuilds after such seeds and counts it.
No checker supplies the seed path's fields. Original adjacency is stored once.
Sharing nodes does NOT bound links or degree registers: the padded-chain
family proves quadratic storage for this literal, unpruned representation.
"""

from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))

import argparse
from collections import deque
from dataclasses import dataclass, field
import itertools
import json
import math
from pathlib import Path
import random
import sys

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0, str(ROOT))


@dataclass
class Node:
    label: int | None = None
    children: list[int] = field(default_factory=list)
    payload: frozenset[int] | None = None
    alias: int | None = None


class JointSupport:
    """Joint decomposition with late leaf aliases, then a membership-free DAG."""

    def __init__(self, vertices, arcs, root):
        self.vertices = tuple(vertices)
        self.index = {v: i for i, v in enumerate(self.vertices)}
        if len(self.index) != len(self.vertices):
            raise ValueError("duplicate vertex")
        self.root = self.index[root]
        self.n, self.m = len(vertices), len(arcs)
        self.arcs = [(self.index[u], self.index[v]) for u, v in arcs]
        self.arcs += [(v, self.root) for v in range(self.n) if v != self.root]
        self.active = [True] * len(self.arcs)
        self.out = [[] for _ in vertices]
        self.inc = [[] for _ in vertices]
        for token, (u, v) in enumerate(self.arcs):
            self.out[u].append(token)
            self.inc[v].append(token)
        self.nodes = []
        self.views = {}
        self.regular_roots = []
        self.payload_words = 0
        self.payload_peak = 0
        self.temporary_words = 0
        self.scc_calls = self.scc_arc_visits = 0
        self.checker_scc_calls = self.checker_scc_arc_visits = 0
        self.routing_node_visits = self.routing_link_visits = 0
        self.degree_writes = 0
        all_vertices = frozenset(range(self.n))
        internal = tuple(v for v in range(self.n) if v != self.root)
        self._all = all_vertices
        if internal:
            self._joint(internal)
            self.global_roots = list(self.views[internal[0]])
        else:
            self.global_roots, _ = self._regular(all_vertices, frozenset())
        self._compile()
        self._seed_degrees()
        root_marks, _ = self.route(self.root)
        self.global_component = self._unique_marked(self.global_roots, root_marks)
        self.failure_components = {}
        for x, roots in self.views.items():
            top = self._unique_marked(roots, root_marks)
            if self.nodes[top].label == x:
                top = self._unique_marked(self.nodes[top].children, root_marks)
            self.failure_components[x] = top
        self.parents = self._extract_dominators()
        self.initial_bad_degrees = self._zero_seeds()
        assert not self.initial_bad_degrees
        self.exact = True

    def _peak(self):
        self.payload_peak = max(self.payload_peak,
                                self.payload_words + self.temporary_words)

    def _leaf(self, component):
        ident = len(self.nodes)
        self.nodes.append(Node(payload=component))
        self.payload_words += len(component)
        self._peak()
        return ident

    def _clear(self, node):
        if node.payload is not None:
            self.payload_words -= len(node.payload)
            node.payload = None

    def _alias(self, source, target):
        if source != target:
            node = self.nodes[source]
            assert node.label is None and not node.children
            self._clear(node)
            node.alias = target

    def _scc(self, component, checker=False):
        """Iterative Kosaraju on a view of the one shared adjacency structure."""
        if checker:
            self.checker_scc_calls += 1
        else:
            self.scc_calls += 1
        visits = 0
        # Conservative membership-reference allowance for DFS maps/stacks,
        # output blocks and the input view; not an exact Python byte count.
        if not checker:
            self.temporary_words += 12 * len(component)
            self._peak()
        try:
            seen, finish = set(), []
            for start in sorted(component):
                if start in seen:
                    continue
                seen.add(start)
                stack = [(start, 0)]
                while stack:
                    u, pos = stack[-1]
                    if pos == len(self.out[u]):
                        finish.append(u)
                        stack.pop()
                        continue
                    token = self.out[u][pos]
                    stack[-1] = (u, pos + 1)
                    visits += 1
                    v = self.arcs[token][1]
                    if self.active[token] and v in component and v not in seen:
                        seen.add(v)
                        stack.append((v, 0))
            assigned, result = set(), []
            for start in reversed(finish):
                if start in assigned:
                    continue
                block, stack = {start}, [start]
                assigned.add(start)
                while stack:
                    v = stack.pop()
                    for token in self.inc[v]:
                        visits += 1
                        u = self.arcs[token][0]
                        if (self.active[token] and u in component
                                and u not in assigned):
                            assigned.add(u)
                            block.add(u)
                            stack.append(u)
                result.append(frozenset(block))
            return result
        finally:
            if checker:
                self.checker_scc_arc_visits += visits
            else:
                self.scc_arc_visits += visits
                self.temporary_words -= 12 * len(component)

    def _regular(self, component, internal):
        roots = [self._leaf(c) for c in self._scc(component)]
        self.regular_roots.extend(roots)
        pending, external = list(roots), []
        while pending:
            ident = pending.pop()
            node = self.nodes[ident]
            part = node.payload
            pivot = next((v for v in sorted(part) if v in internal), None)
            if pivot is None:
                external.append(ident)
                continue
            blocks = self._scc(part - {pivot})
            self._clear(node)
            node.label = pivot
            node.children = [self._leaf(c) for c in blocks]
            pending.extend(node.children)
        return roots, external

    def _joint(self, internal):
        if len(internal) == 1:
            roots, external = self._regular(self._all, frozenset(internal))
            self.views[internal[0]] = roots
            return external
        middle = len(internal) // 2
        left = self._joint(internal[:middle])
        right = self._joint(internal[middle:])
        interface = {}
        candidates = frozenset(internal)
        for old_interface in (left, right):
            for ident in old_interface:
                component = self.nodes[ident].payload
                assert component is not None
                roots, external = self._regular(component, candidates)
                assert len(roots) == 1
                self._alias(ident, roots[0])
                for leaf in external:
                    key = self.nodes[leaf].payload
                    if key in interface:
                        self._alias(leaf, interface[key])
                    else:
                        interface[key] = leaf
        return list(interface.values())

    def _resolve(self, ident):
        chain = []
        while self.nodes[ident].alias is not None:
            chain.append(ident)
            ident = self.nodes[ident].alias
        for old in chain:
            self.nodes[old].alias = ident
        return ident

    def _compile(self):
        self.constructor_raw_node_slots = len(self.nodes)
        resolved_roots = [self._resolve(r) for r in self.regular_roots]
        kept = [i for i, node in enumerate(self.nodes) if node.alias is None]
        new_id = {old: new for new, old in enumerate(kept)}
        converted = []
        for old in kept:
            node = self.nodes[old]
            if node.payload is not None:
                assert node.payload == frozenset({self.root})
                self._clear(node)
                node.label = self.root
            node.children = [new_id[self._resolve(c)] for c in node.children]
            converted.append(node)
        self.views = {x: [new_id[self._resolve(r)] for r in roots]
                      for x, roots in self.views.items()}
        self.global_roots = [new_id[self._resolve(r)] for r in self.global_roots]
        self.regular_roots = [new_id[r] for r in resolved_roots]
        self.nodes = converted
        assert self.payload_words == 0
        self.copies = [[] for _ in range(self.n)]
        self.reverse = [[] for _ in self.nodes]
        for ident, node in enumerate(self.nodes):
            self.copies[node.label].append(ident)
            for child in node.children:
                self.reverse[child].append(ident)
        # A topological order checks acyclicity; route() itself uses reverse
        # links and never scans the full set of child references.
        indegree = [len(p) for p in self.reverse]
        queue = deque(i for i, d in enumerate(indegree) if not d)
        self.order = []
        while queue:
            ident = queue.popleft()
            self.order.append(ident)
            for child in self.nodes[ident].children:
                indegree[child] -= 1
                if not indegree[child]:
                    queue.append(child)
        assert len(self.order) == len(self.nodes), "cyclic shared decomposition"
        self.degree_in = [{c: 0 for c in node.children} for node in self.nodes]
        self.degree_out = [{c: 0 for c in node.children} for node in self.nodes]
        self.pivot_in = [0] * len(self.nodes)
        self.pivot_out = [0] * len(self.nodes)

    def route(self, vertex):
        """All node memberships and child projections for one original vertex."""
        marks = [False] * len(self.nodes)
        child_at = [None] * len(self.nodes)
        queue = deque(self.copies[vertex])
        for ident in queue:
            marks[ident] = True
        visited_links = 0
        while queue:
            ident = queue.popleft()
            self.routing_node_visits += 1
            for parent in self.reverse[ident]:
                self.routing_link_visits += 1
                visited_links += 1
                assert self.nodes[parent].label != vertex
                assert child_at[parent] in (None, ident), "duplicate label in view"
                if not marks[parent]:
                    marks[parent] = True
                    child_at[parent] = ident
                    queue.append(parent)
        # Every marked parent has exactly one marked child. This bounds
        # this query's traversed links even when the complete DAG has many.
        assert visited_links <= len(self.nodes)
        return marks, child_at

    def _owners(self, u, v):
        um, uc = self.route(u)
        vm, vc = self.route(v)
        for ident, node in enumerate(self.nodes):
            if not (um[ident] and vm[ident]):
                continue
            # Split the pivot. Arc endpoints inside one child are not in
            # this condensed graph; they are owned by a deeper context.
            source = None if node.label == u else uc[ident]
            target = None if node.label == v else vc[ident]
            if source == target and source is not None:
                continue
            yield ident, source, target

    def _change_degree(self, ident, source, target, delta):
        if source is None:
            self.pivot_out[ident] += delta
            assert self.pivot_out[ident] >= 0
        else:
            self.degree_out[ident][source] += delta
            assert self.degree_out[ident][source] >= 0
        if target is None:
            self.pivot_in[ident] += delta
            assert self.pivot_in[ident] >= 0
        else:
            self.degree_in[ident][target] += delta
            assert self.degree_in[ident][target] >= 0
        self.degree_writes += 2
        seeds = []
        if delta < 0 and self.nodes[ident].children:
            if source is None and self.pivot_out[ident] == 0:
                seeds.append((ident, "pivot_out"))
            elif source is not None and self.degree_out[ident][source] == 0:
                seeds.append((ident, "child_out", source))
            if target is None and self.pivot_in[ident] == 0:
                seeds.append((ident, "pivot_in"))
            elif target is not None and self.degree_in[ident][target] == 0:
                seeds.append((ident, "child_in", target))
        return seeds

    def _seed_degrees(self):
        for u, v in self.arcs:
            for owner, source, target in self._owners(u, v):
                self._change_degree(owner, source, target, 1)

    def _zero_seeds(self):
        seeds = []
        for ident, node in enumerate(self.nodes):
            if not node.children:
                continue  # a one-vertex component is strongly connected
            if self.pivot_in[ident] == 0:
                seeds.append((ident, "pivot_in"))
            if self.pivot_out[ident] == 0:
                seeds.append((ident, "pivot_out"))
            for child in node.children:
                if self.degree_in[ident][child] == 0:
                    seeds.append((ident, "child_in", child))
                if self.degree_out[ident][child] == 0:
                    seeds.append((ident, "child_out", child))
        return seeds

    @staticmethod
    def _unique_marked(choices, marks):
        found = [c for c in choices if marks[c]]
        assert len(found) == 1
        return found[0]

    def _extract_dominators(self):
        depth = {}
        for v in range(self.n):
            marks, _ = self.route(v)
            if marks[self.global_component]:
                depth[v] = sum(not marks[c] for c in self.failure_components.values())
        parents = {self.root: None}
        for v in depth:
            if v == self.root:
                continue
            marks, _ = self.route(v)
            candidates = [x for x, comp in self.failure_components.items()
                          if x != v and not marks[comp]]
            parents[v] = max(candidates, key=lambda x: depth[x]) if candidates else self.root
        return {self.vertices[v]: (None if p is None else self.vertices[p])
                for v, p in parents.items()}

    def delete_seed(self, token):
        """Exact first routing only. Never pretend a seeded cascade is repaired."""
        if not self.exact:
            raise RuntimeError("component cascade still requires repair")
        if token < 0 or token >= self.m or not self.active[token]:
            raise ValueError("not a live deletable input token")
        before = self.routing_node_visits + self.routing_link_visits
        u, v = self.arcs[token]
        seeds = []
        for owner, source, target in self._owners(u, v):
            seeds.extend(self._change_degree(owner, source, target, -1))
        self.active[token] = False
        self.exact = not seeds
        work = self.routing_node_visits + self.routing_link_visits - before
        assert work <= 4 * len(self.nodes)
        assert len(seeds) <= 2 * len(self.nodes)
        return dict(status="NEEDS_REPAIR" if seeds else "UNCHANGED",
                    seeds=seeds, endpoint_routing_visits=work)

    def census(self):
        links = sum(len(node.children) for node in self.nodes)
        logn = math.ceil(math.log2(max(2, self.n)))
        max_copies = max(map(len, self.copies), default=0)
        assert max_copies <= logn + 1
        # The retained state has no vertex-context matrix or component
        # membership list. These are logical slots, not Python byte sizes.
        return dict(n=self.n, m=self.m, dag_nodes=len(self.nodes), dag_links=links,
                    label_occurrences=sum(map(len, self.copies)),
                    max_label_occurrences=max_copies,
                    membership_matrix_entries=0, retained_component_memberships=0,
                    degree_registers=2 * len(self.nodes) + 2 * links,
                    retained_view_root_references=sum(map(len, self.views.values())),
                    retained_regular_root_references=len(self.regular_roots),
                    constructor_raw_node_slots=self.constructor_raw_node_slots,
                    conservative_constructor_membership_peak=self.payload_peak,
                    scc_calls=self.scc_calls, scc_arc_visits=self.scc_arc_visits,
                    initialization_degree_writes=self.degree_writes)

    def verify_views(self):
        """Expensive independent checker, not used by delete_seed()."""
        for ident, node in enumerate(self.nodes):
            labels, stack = set(), [ident]
            while stack:
                current = stack.pop()
                label = self.nodes[current].label
                assert label not in labels
                labels.add(label)
                stack.extend(self.nodes[current].children)
            if len(labels) > 1:
                assert len(self._scc(frozenset(labels), checker=True)) == 1
            if node.children:
                actual = {self._descendant_labels(c) for c in node.children}
                expected = set(self._scc(frozenset(labels - {node.label}), checker=True))
                assert actual == expected
        return True

    def _descendant_labels(self, ident):
        result, stack = set(), [ident]
        while stack:
            node = self.nodes[stack.pop()]
            result.add(node.label)
            stack.extend(node.children)
        return frozenset(result)


def lt_checker(vertices, arcs, root):
    # Remap to nonzero integers because the existing LT has a zero sentinel.
    from dominators import tarjan_doms
    mapping = {v: i + 1 for i, v in enumerate(vertices)}
    inverse = {i: v for v, i in mapping.items()}
    graph = {mapping[v]: [] for v in vertices}
    for u, v in arcs:
        graph[mapping[u]].append(mapping[v])
    result = tarjan_doms(mapping[root], graph, use_ds=False)
    return {inverse[v]: None if p is None else inverse[p]
            for v, p in result.pred.items()}


def spliced_forest_fixture():
    """Test a linear-space virtual-parent formula, given divergent trees.

    The supplied certificate is fixed fixture data, NOT a maintained
    constructor or a claim about the cost of finding replacements.
    Explicit failure rows below are checker state only.
    """
    vertices = tuple(range(8))
    arcs = [(0, 1), (1, 2), (2, 3), (0, 4), (4, 5), (5, 2),
            (1, 6), (6, 7), (7, 3), (7, 1)]
    btree = {0: None, 1: 0, 2: 1, 3: 7, 4: 0, 5: 4, 6: 1, 7: 6}
    rtree = {0: None, 1: 0, 2: 5, 3: 2, 4: 0, 5: 4, 6: 1, 7: 6}
    dtree = {0: None, 1: 0, 2: 0, 3: 0, 4: 0, 5: 4, 6: 1, 7: 6}

    def ancestors(tree, v):
        result = set()
        while v is not None:
            assert v not in result
            result.add(v)
            v = tree[v]
        return result

    def intervals(tree):
        children = {v: [] for v in vertices}
        for v, parent in tree.items():
            if parent is not None:
                children[parent].append(v)
        entry, leave = {}, {}
        stack = [(0, False)]
        clock = 0
        while stack:
            v, exiting = stack.pop()
            if exiting:
                leave[v] = clock
            else:
                entry[v] = clock
                clock += 1
                stack.append((v, True))
                stack.extend((c, False) for c in reversed(children[v]))
        assert len(entry) == len(vertices)
        return entry, leave

    bin_, bout = intervals(btree)
    din, dout = intervals(dtree)

    def below_b(x, v):
        return bin_[x] <= bin_[v] < bout[x]

    def below_d(x, v):
        return din[x] <= din[v] < dout[x]

    assert lt_checker(vertices, arcs, 0) == dtree
    for v in vertices:
        assert ancestors(btree, v) & ancestors(rtree, v) == ancestors(dtree, v)
    bedge = {v: arcs.index((p, v)) for v, p in btree.items() if p is not None}
    redge = {v: arcs.index((p, v)) for v, p in rtree.items() if p is not None}
    checker_rows = {}
    for failed in vertices[1:]:
        live = [v for v in vertices if not below_d(failed, v)]
        row = {0: None}
        for v in live:
            if v != 0:
                row[v] = rtree[v] if below_b(failed, v) else btree[v]
        for v in live:
            assert 0 in ancestors(row, v)
        # Independent failure reachability, evaluated only after row creation.
        seen, stack = {0}, [0]
        while stack:
            u = stack.pop()
            for a, v in arcs:
                if a == u and v != failed and v not in seen:
                    seen.add(v)
                    stack.append(v)
        assert set(row) == seen
        checker_rows[failed] = row
    total_seeds = 0
    for token, (u, v) in enumerate(arcs):
        # Native seed selection uses only B, R, D and the original token.
        seeds = [x for x in vertices[1:]
                 if not below_d(x, v)
                 and token == (redge[v] if below_b(x, v) else bedge[v])]
        expected = [x for x, row in checker_rows.items()
                    if v in row and row[v] == u]
        assert seeds == expected
        total_seeds += len(seeds)
        if token not in set(bedge.values()) | set(redge.values()):
            assert not seeds
            assert lt_checker(vertices, arcs[:token] + arcs[token + 1:], 0) == dtree
    return dict(n=8, m=len(arcs), failure_forests=7,
                forest_query_violations=0, seed_violations=0,
                original_certificate_tokens=len(set(bedge.values()) | set(redge.values())),
                native_tree_parent_records=3 * (len(vertices) - 1),
                native_interval_words=4 * len(vertices),
                seeds_over_all_input_tokens=total_seeds,
                scope="given certificate; replacement and amortization not implemented")


def word_audit(vertices, arcs, root, word):
    state = JointSupport(vertices, arcs, root)
    assert state.parents == lt_checker(vertices, arcs, root)
    state.verify_views()
    initial = state.census()
    live = list(enumerate(arcs))
    state_tokens = {token: token for token, _ in live}
    unchanged = repairs = benign_seeds = routing = 0
    rebuild_scc_calls = rebuild_scc_visits = 0
    for original_token in word:
        local_token = state_tokens[original_token]
        live_position = next(i for i, (token, _) in enumerate(live)
                             if token == original_token)
        old_parents = dict(state.parents)
        report = state.delete_seed(local_token)
        routing += report["endpoint_routing_visits"]
        live.pop(live_position)
        current_arcs = [edge for _, edge in live]
        truth = lt_checker(vertices, current_arcs, root)
        if report["status"] == "UNCHANGED":
            assert state.parents == truth
            # Recheck degrees from the surviving original edges without
            # writing the maintained counters. This is checker-only.
            expected_in = [{c: 0 for c in node.children} for node in state.nodes]
            expected_out = [{c: 0 for c in node.children} for node in state.nodes]
            pin, pout = [0] * len(state.nodes), [0] * len(state.nodes)
            for token, (u, v) in enumerate(state.arcs):
                if not state.active[token]:
                    continue
                for ident, source, target in state._owners(u, v):
                    if source is None:
                        pout[ident] += 1
                    else:
                        expected_out[ident][source] += 1
                    if target is None:
                        pin[ident] += 1
                    else:
                        expected_in[ident][target] += 1
            assert (expected_in, expected_out, pin, pout) == (
                state.degree_in, state.degree_out, state.pivot_in, state.pivot_out)
            state.verify_views()
            unchanged += 1
        else:
            repairs += 1
            benign_seeds += truth == old_parents
            # Explicitly counted research rebuild, NOT the missing cascade.
            state = JointSupport(vertices, current_arcs, root)
            state_tokens = {token: i for i, (token, _) in enumerate(live)}
            rebuild_scc_calls += state.scc_calls
            rebuild_scc_visits += state.scc_arc_visits
            assert state.parents == truth
            state.verify_views()
    return dict(initial=initial, deletions=len(word), unchanged=unchanged,
                needs_repair=repairs, auxiliary_only_strikes=benign_seeds,
                seed_routing_visits=routing,
                explicit_rebuild_scc_calls=rebuild_scc_calls,
                explicit_rebuild_scc_arc_visits=rebuild_scc_visits)


def exhaustive_seed_audit():
    vertices = tuple(range(4))
    possible = list(itertools.permutations(vertices, 2))
    unchanged = struck = auxiliary_only = 0
    for mask in range(1 << len(possible)):
        arcs = [e for i, e in enumerate(possible) if mask >> i & 1]
        before = lt_checker(vertices, arcs, 0)
        for token in range(len(arcs)):
            state = JointSupport(vertices, arcs, 0)
            assert state.parents == before
            report = state.delete_seed(token)
            assert set(report["seeds"]) == set(state._zero_seeds())
            after = lt_checker(vertices, arcs[:token] + arcs[token + 1:], 0)
            if report["status"] == "UNCHANGED":
                assert state.parents == after
                state.verify_views()
                unchanged += 1
            else:
                struck += 1
                auxiliary_only += before == after
    assert unchanged + struck == 24576
    return dict(graphs=4096, transitions=unchanged + struck,
                unchanged=unchanged, needs_repair=struck,
                auxiliary_only_strikes=auxiliary_only,
                scope="exact seed contract, not a cascade implementation")


def experiments(random_words, exhaustive_four=False):
    # A deleted leaf-to-leaf chord leaves every component context intact.
    complete_rows = []
    for n in (8, 16, 32):
        vertices = tuple(range(n))
        arcs = [(u, v) for u in vertices for v in vertices if u != v]
        state = JointSupport(vertices, arcs, 0)
        assert state.parents == {v: None if v == 0 else 0 for v in vertices}
        row = state.census()
        before_nodes = len(state.nodes)
        report = state.delete_seed(arcs.index((n - 2, n - 1)))
        assert report["status"] == "UNCHANGED"
        assert len(state.nodes) == before_nodes
        state.verify_views()
        row["first_delete_routing"] = report["endpoint_routing_visits"]
        complete_rows.append(row)
    padded_chains = []
    for length in (8, 16, 32, 64):
        # A private root-side clique makes m = Theta(n log^2 n), beyond
        # the static-recompute sparse regime, without changing tail SCCs.
        width = math.ceil(math.sqrt(length)) * math.ceil(math.log2(length))
        vertices = tuple(range(length + width + 1))
        chain = [(i - 1, i) for i in range(1, length + 1)]
        clique = tuple(range(length + 1, length + width + 1))
        arcs = chain + [(0, v) for v in clique]
        arcs += [(u, v) for u in clique for v in clique if u != v]
        state = JointSupport(vertices, arcs, 0)
        expected = {0: None} | {v: v - 1 for v in range(1, length + 1)}
        expected |= {v: 0 for v in clique}
        assert state.parents == expected
        row = state.census()
        child_refs = sum(len(state.nodes[state.views[i][0]].children)
                         for i in range(1, length + 1))
        assert child_refs == length * (length + 1) // 2
        assert row["dag_links"] >= child_refs
        assert len(arcs) == length + width * width
        row.update(chain_length=length, clique_width=width,
                   chain_root_child_references=child_refs,
                   proved_lower_bound=length * (length + 1) // 2)
        padded_chains.append(row)
    rng = random.Random(20261004)
    words = []
    for _ in range(random_words):
        n = rng.randint(3, 8)
        vertices = tuple(range(n))
        arcs = [(0, v) for v in vertices if v != 0]
        arcs += [(u, v) for u in vertices for v in vertices
                 if u != v and u != 0 and rng.random() < .35]
        order = list(range(len(arcs)))
        rng.shuffle(order)
        words.append(word_audit(vertices, arcs, 0, order))
    mixed = (0, "a", ("b", 2), "sink")
    mixed_arcs = [(0, "a"), (0, "a"), (0, ("b", 2)),
                  ("a", "sink"), (("b", 2), "sink"), ("sink", 0)]
    mixed_row = word_audit(mixed, mixed_arcs, 0, list(range(len(mixed_arcs))))
    result = dict(mode="node-shared support; full-link linear-space claim REFUTED; cascade open",
                random_words=random_words, seed=20261004,
                complete=complete_rows, padded_chains=padded_chains,
                spliced_forest=spliced_forest_fixture(),
                mixed_parallel_word=mixed_row,
                deletions=sum(w["deletions"] for w in words),
                unchanged=sum(w["unchanged"] for w in words),
                needs_repair=sum(w["needs_repair"] for w in words),
                auxiliary_only_strikes=sum(w["auxiliary_only_strikes"] for w in words),
                words=words)
    if exhaustive_four:
        result["exhaustive_four"] = exhaustive_seed_audit()
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--random-words", type=int, default=30)
    parser.add_argument("--exhaustive-four", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.random_words < 0:
        parser.error("--random-words must be nonnegative")
    result = experiments(args.random_words, args.exhaustive_four)
    if args.output:
        args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n",
                               encoding="utf-8")
    print(json.dumps({k: v for k, v in result.items() if k != "words"},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
