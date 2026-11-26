"""Fixed 0/1-cost two-unit formulation of GLOBAL dominator depth.

This is a counted SLOW reference, not a decremental bound. Every target
rebuilds its residual network and runs one 0/1 shortest-path search. No
dominator/failure oracle or future deletion enters the producer. The exact
scalar labels suffice for O(n)-time parent reconstruction from any current
rooted spanning tree. All checker solves happen after that answer is fixed.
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


class Residual:
    def __init__(self, vertices, work):
        self.adj = {2*v+s: [] for v in vertices for s in (0, 1)}
        self.forward = []
        self.work = work

    def edge(self, u, v, cap, cost, tag):
        a = [v, len(self.adj[v]), cap, cost, tag, cap]
        b = [u, len(self.adj[u]), 0, -cost, None, 0]
        self.adj[u].append(a)
        self.adj[v].append(b)
        ref = u, len(self.adj[u])-1
        self.forward.append(ref)
        self.work["network_forward_edges"] += 1
        return ref

    def augment(self, ref):
        u, i = ref
        e = self.adj[u][i]
        assert e[2] > 0
        e[2] -= 1
        self.adj[e[0]][e[1]][2] += 1
        self.work["flow_arc_updates"] += 1

    def second_unit(self, source, sink):
        """First unit costs zero, so every live residual cost is 0 or 1."""
        distance, parent = {source: 0}, {}
        queue, settled = deque([(0, source)]), set()
        self.work["residual_searches"] += 1
        while queue:
            value, u = queue.popleft()
            self.work["residual_queue_pops"] += 1
            if u in settled or value != distance[u]:
                continue
            settled.add(u)
            if u == sink:
                break
            for i, e in enumerate(self.adj[u]):
                self.work["residual_arc_inspections"] += 1
                v, _, cap, cost, _, _ = e
                if not cap or v in settled:
                    continue
                assert cost in (0, 1)
                candidate = value+cost
                if candidate < distance.get(v, float("inf")):
                    distance[v], parent[v] = candidate, (u, i)
                    item = candidate, v
                    (queue.appendleft if cost == 0 else queue.append)(item)
                    self.work["residual_offers"] += 1
        assert sink in settled, "two identical original paths are feasible"
        x, steps = sink, 0
        while x != source:
            ref = parent[x]
            self.augment(ref)
            x, steps = ref[0], steps+1
            assert steps <= len(self.adj)
        return distance[sink]

    def paths(self, source, sink):
        """Decompose the computed two-unit flow; discard zero-cost cycles."""
        positive = {u: [] for u in self.adj}
        amount = {}
        for ref in self.forward:
            self.work["decomposition_input_inspections"] += 1
            u, i = ref
            e = self.adj[u][i]
            amount[ref] = e[5]-e[2]
            assert 0 <= amount[ref] <= e[5]
            positive[u].append(ref)
        answer = []
        for _ in range(2):
            queue, parent = deque([source]), {source: None}
            while queue and sink not in parent:
                u = queue.popleft()
                for ref in positive[u]:
                    self.work["decomposition_arc_inspections"] += 1
                    e = self.adj[ref[0]][ref[1]]
                    if amount[ref] and e[0] not in parent:
                        parent[e[0]] = ref
                        queue.append(e[0])
            assert sink in parent
            tokens, x = [], sink
            while x != source:
                ref = parent[x]
                amount[ref] -= 1
                e = self.adj[ref[0]][ref[1]]
                if e[4][0] == "arc":
                    tokens.append(e[4][1])
                x = ref[0]
            answer.append(tuple(reversed(tokens)))
        return tuple(answer)


def minimum_overlap(vertices, arcs, active, root, target, tree_token, work):
    """One native, fully charged min-cost two-unit solve in O(m+n)."""
    net, zero, original = Residual(vertices, work), {}, {}
    for v in vertices:
        work["network_vertex_seeds"] += 1
        if v != root:
            zero[v] = net.edge(2*v, 2*v+1, 1, 0, ("copy", v))
            net.edge(2*v, 2*v+1, 1, 1, ("penalty", v))
    for t, (u, v) in enumerate(arcs):
        work["original_input_inspections"] += 1
        if active[t]:
            original[t] = net.edge(2*u+1, 2*v, 2, 0, ("arc", t))
    v, first = target, []
    while v != root:
        t = tree_token[v]
        first.append(t)
        net.augment(original[t])
        net.augment(zero[v])
        v = arcs[t][0]
        work["first_unit_steps"] += 1
    source, sink = 2*root+1, 2*target+1
    value = net.second_unit(source, sink)
    paths = net.paths(source, sink)
    members = []
    for path in paths:
        v, seen = root, {root}
        for t in path:
            assert active[t] and arcs[t][0] == v
            v = arcs[t][1]
            assert v not in seen
            seen.add(v)
        assert v == target
        members.append(seen)
    assert value == len((members[0] & members[1])-{root})
    # No per-target path history survives the call.
    work["flow_peak_states"] = max(work["flow_peak_states"], len(net.adj))
    work["flow_peak_forward_edges"] = max(work["flow_peak_forward_edges"], len(net.forward))
    return value


def parents_from_depths(tree, depth, root, work):
    """O(n) rollback array: prefix holds the current vertex's dominators."""
    kids = {v: [] for v in tree}
    for v, p in tree.items():
        if p is not None:
            kids[p].append(v)
    chain = [None]*len(tree)
    answer, stack = {root: None}, [(root, False, None)]
    while stack:
        v, exiting, old = stack.pop()
        level = depth[v]
        if exiting:
            chain[level] = old
            work["parent_array_restores"] += 1
            continue
        if v != root:
            assert 1 <= level <= depth[tree[v]]+1
            answer[v] = chain[level-1]
            assert answer[v] is not None
            work["parent_array_reads"] += 1
        old, chain[level] = chain[level], v
        work["parent_array_writes"] += 1
        stack.append((v, True, old))
        stack.extend((u, False, None) for u in reversed(kids[v]))
    assert set(answer) == set(tree)
    return answer


class OverlapReference:
    def __init__(self, names, arcs, root):
        self.names = tuple(names)
        self.index = {v: i+1 for i, v in enumerate(names)}
        assert len(self.names) == len(self.index)
        self.vertices = tuple(self.index.values())
        self.root = self.index[root]
        self.arcs = tuple((self.index[u], self.index[v]) for u, v in arcs)
        self.active = [True]*len(arcs)
        self.work, self.depth, self.parent = Counter(), {}, {}
        self.initial_degree = Counter(v for _, v in self.arcs)
        self.snapshot()

    def snapshot(self):
        # Reference discovery is eager and counted, NOT an efficient wave.
        outgoing = {v: [] for v in self.vertices}
        for t, (u, _) in enumerate(self.arcs):
            self.work["tree_original_inspections"] += 1
            if self.active[t]:
                outgoing[u].append(t)
        tree, tree_token, queue = {self.root: None}, {}, deque([self.root])
        while queue:
            u = queue.popleft()
            for t in outgoing[u]:
                self.work["tree_arc_inspections"] += 1
                v = self.arcs[t][1]
                if v not in tree:
                    tree[v], tree_token[v] = u, t
                    queue.append(v)
        depth = {self.root: 0}
        for v in tree:
            if v != self.root:
                depth[v] = minimum_overlap(self.vertices, self.arcs, self.active,
                                          self.root, v, tree_token, self.work)
        for v, level in depth.items():
            if v in self.depth:
                assert level >= self.depth[v]
                rise = level-self.depth[v]
                self.work["true_depth_rises"] += rise
                self.work["degree_weighted_rises"] += self.initial_degree[v]*rise
        assert self.work["degree_weighted_rises"] <= len(self.arcs)*len(self.vertices)
        self.depth, self.tree = depth, tree
        self.parent = parents_from_depths(tree, depth, self.root, self.work)
        self.work["snapshots"] += 1

    def delete(self, token):
        assert self.active[token]
        self.active[token] = False
        self.work["deletions"] += 1
        self.snapshot()

    def check(self):
        # Answer is already fixed. LT NEVER supplies labels or tree parents.
        from dominators import tarjan_doms
        graph = {v: [] for v in self.vertices}
        for t, (u, v) in enumerate(self.arcs):
            self.work["checker_original_inspections"] += 1
            if self.active[t]:
                graph[u].append(v)
        expected = dict(tarjan_doms(self.root, graph, use_ds=False).pred)
        assert self.parent == expected
        for v in expected:
            length, u = 0, v
            while u != self.root:
                length, u = length+1, expected[u]
            assert self.depth[v] == length
        self.work["checker_static_solves"] += 1

    def report(self):
        return dict(self.work, n=len(self.vertices), m=len(self.arcs),
                    exact_native_labels=True, parent_reconstruction_linear=True,
                    producer="SLOW-per-target-0/1-flow", general_bound_closed=False)


def audit_word(vertices, arcs, word, root=0):
    a = OverlapReference(vertices, arcs, root)
    a.check()
    for t in word:
        a.delete(t)
        a.check()
    return a.report()


def aggregate(total, row):
    for key, value in row.items():
        if isinstance(value, int) and not isinstance(value, bool):
            if "peak" in key:
                total[key] = max(total[key], value)
            else:
                total[key] += value


def enumeration_check(n=4):
    """Independent simple-path enumeration; small static graphs ONLY."""
    arcs = [(u, v) for u in range(n) for v in range(n) if u != v]
    checked, forced = 0, 0
    for mask in range(1 << len(arcs)):
        chosen = [e for i, e in enumerate(arcs) if mask >> i & 1]
        a = OverlapReference(tuple(range(n)), chosen, 0)
        outgoing = {v: [] for v in range(n)}
        for u, v in chosen:
            outgoing[u].append(v)
        paths = {v: [] for v in range(n)}
        todo = [(0, (0,))]
        while todo:
            v, path = todo.pop()
            paths[v].append(path)
            todo.extend((w, path+(w,)) for w in outgoing[v] if w not in path)
        for v in range(1, n):
            if paths[v]:
                sets = [set(p)-{0} for p in paths[v]]
                value = min(len(p & q) for p in sets for q in sets)
                assert a.depth[a.index[v]] == value
                checked += 1
                # Every usable prescribed last arc extends to an optimum
                # overlap pair. This is NOT true for shortest total length.
                for u in outgoing:
                    restricted = [set(p)-{0} for p in paths[v] if p[-2] == u]
                    if restricted:
                        assert min(len(p & q) for p in restricted for q in sets) == value
                        forced += 1
        a.check()
    return dict(graphs=1 << len(arcs), target_checks=checked,
                prescribed_terminal_checks=forced)


def deadline_order_guard():
    """Refute transplanting the UNIT wave's speculative depth tie-break.

    The prefix here is NOT asserted to be a legal ST offer/extraction
    stream: discovering that stream is exactly what cannot be skipped.
    """
    arcs = [(0, 1), (1, 2), (2, 3), (0, 4), (4, 5),
            (5, 3), (1, 6), (3, 6), (0, 3)]
    a = OverlapReference(tuple(range(7)), arcs, 0)
    a.check()
    before = dict(a.depth)
    a.delete(8)
    a.check()
    assert a.depth == before
    root = 2*a.root+1
    parent, label = {root: None}, {root: 0}
    for w, p in a.tree.items():
        if p is not None:
            parent[2*w], parent[2*w+1] = 2*p+1, 2*w
            label[2*w], label[2*w+1] = a.depth[w]-1, a.depth[w]
    hops = {}
    for w in parent:
        path, u = [], w
        while u not in hops:
            path.append(u)
            if parent[u] is None:
                hops[u] = 0
                break
            u = parent[u]
        for u in reversed(path):
            if parent[u] is not None:
                hops[u] = hops[parent[u]]+1
    rank = {w: i for i, w in enumerate(sorted(parent, key=lambda w: (label[w], hops[w], w)))}

    def first(u, v):
        up = []
        while u is not None:
            up.append(u)
            u = parent[u]
        down = []
        while v not in up:
            down.append(v)
            v = parent[v]
        return min(up[:up.index(v)+1]+down, key=rank.get)

    head = 2*a.index[6]
    tails = a.index[1], a.index[3]
    assert label[head] == 0
    assert all(first(2*u+1, head) == head for u in tails)
    assert hops[2*a.index[3]] == 5 and hops[head] == 3
    return dict(a.report(), n=7, m=9, deleted_token=8, all_global_labels_flat=True,
                head_pair_label=0, distinct_tail_groups=2,
                all_speculative_pivots_head_boundary=True,
                unit_deadline_transplant_refuted=True,
                legal_ST_wave_refuted=False)


def verify_manifest():
    data = json.loads((ROOT / "dom/dom_overlap_potential_results.json").read_text(encoding="utf-8"))
    assert data["general_bound_closed"] is False
    assert data["producer_scope"] == "SLOW-counted-reference"
    assert data["exhaustive_single_deletion_four"]["deletions"] == 24576
    assert data["simple_path_enumeration_four"] == dict(
        graphs=4096, target_checks=9216, prescribed_terminal_checks=13824)
    for row in data["dense_flat"]:
        h = row["h"]
        assert row["n"] == h+3 and row["m"] == h*h+h+2
        assert row["residual_searches"] == (h+2)*(1+h*(h-1))
        assert row["original_input_inspections"] == row["m"]*row["residual_searches"]
        assert row.get("true_depth_rises", 0) == 0
    assert data["guards"]["deep_rise"]["true_depth_rises"] == 2016
    assert data["deadline_order_guard"] == deadline_order_guard()
    for row in (data["random"], data["exhaustive_single_deletion_four"]):
        assert row["parent_array_reads"] == row["residual_searches"]
        assert row["parent_array_writes"] == row["parent_array_restores"]
        assert row["parent_array_writes"] == row["parent_array_reads"]+row["snapshots"]
    print(json.dumps(dict(status="PASS", exact_overlap_manifest=True,
                         counted_slow_reference=True, general_bound_closed=False), indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--random-words", type=int, default=100)
    parser.add_argument("--seed", type=int, default=20261041)
    parser.add_argument("--exhaustive-four", action="store_true")
    parser.add_argument("--enumerate-paths", action="store_true")
    parser.add_argument("--check-artifacts", action="store_true")
    parser.add_argument("--certify", action="store_true")
    parser.add_argument("--output", type=Path, default=ROOT / "dom/dom_overlap_potential_results.json")
    args = parser.parse_args()
    if args.check_artifacts:
        verify_manifest()
        return
    if args.certify:
        args.exhaustive_four = args.enumerate_paths = True
    rng, total = random.Random(args.seed), Counter()
    for _ in range(args.random_words):
        n = rng.randrange(3, 12)
        arcs = [(u, v) for u in range(n) for v in range(n) if rng.random() < .30]
        rng.shuffle(arcs)
        word = list(range(len(arcs)))
        rng.shuffle(word)
        aggregate(total, audit_word(tuple(range(n)), arcs, word))
    guards = dict(
        zero_tight_loop=audit_word((0, 1, 2), [(0, 1), (1, 2), (2, 1)], [1]),
        rollback=audit_word(tuple(range(6)),
            [(0, 1), (1, 2), (0, 2), (2, 3), (1, 4), (4, 5), (3, 5)], [2, 6, 0]),
        parallel=audit_word(tuple(range(4)),
            [(0, 1), (0, 1), (0, 2), (1, 3), (2, 3), (3, 1), (3, 3), (2, 0)], [0, 1, 4]),
        mixed=audit_word(("root", 0, "z", 7),
            [("root", 0), ("root", "z"), (0, 7), ("z", 7), (7, 0)], [0, 3], "root"),
        nonzero_root=audit_word((0, 1, 2, 3), [(3, 0), (3, 1), (0, 2), (1, 2)], [0, 3], 3),
    )
    # One deletion changes every former root sibling to its chain depth.
    # Only O(n) decoder work is done; no ancestor-path traversal is hidden.
    chain = list(zip(range(64), range(1, 65)))
    deep = chain+[(0, 64)]+[(64, v) for v in range(1, 64)]
    guards["deep_rise"] = audit_word(tuple(range(65)), deep, [64])
    assert guards["deep_rise"]["true_depth_rises"] == 64*63//2
    dense = []
    for h in (3, 4, 6, 8):
        vertices = tuple(range(h+3))
        arcs = [(0, 1), (0, 2)]+[(u, v) for u in (1, 2) for v in range(3, h+3)]
        start = len(arcs)
        arcs += [(u, v) for u in range(3, h+3) for v in range(3, h+3) if u != v]
        row = audit_word(vertices, arcs, list(range(start, len(arcs))))
        row.update(h=h, label_always_flat=True)
        assert row.get("true_depth_rises", 0) == 0
        solves = (h+2)*(1+h*(h-1))
        assert row["residual_searches"] == solves
        assert row["original_input_inspections"] == row["m"]*solves
        dense.append(row)
    result = dict(seed=args.seed, random_words=args.random_words,
                  random=dict(total), guards=guards, dense_flat=dense,
                  deadline_order_guard=deadline_order_guard(),
                  global_fixed_graph_reduction_proved=True,
                  producer_scope="SLOW-counted-reference", general_bound_closed=False)
    if args.exhaustive_four:
        arcs = [(u, v) for u in range(4) for v in range(4) if u != v]
        total = Counter()
        for mask in range(1 << len(arcs)):
            chosen = [e for i, e in enumerate(arcs) if mask >> i & 1]
            for token in range(len(chosen)):
                aggregate(total, audit_word(tuple(range(4)), chosen, [token]))
        result["exhaustive_single_deletion_four"] = dict(total)
        assert total["deletions"] == 24576
    if args.enumerate_paths:
        result["simple_path_enumeration_four"] = enumeration_check()
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n", encoding="utf-8")
    print(json.dumps(dict(status="PASS", random=result["random"],
                         exhaustive=result.get("exhaustive_single_deletion_four"),
                         paths=result.get("simple_path_enumeration_four"),
                         general_bound_closed=False), indent=2))
    if args.certify:
        verify_manifest()
        from dom_cached_failure import verify_artifacts
        verify_artifacts()


if __name__ == "__main__":
    main()
