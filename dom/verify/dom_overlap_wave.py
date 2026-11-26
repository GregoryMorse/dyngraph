"""Native legal all-target overlap wave, with counted tree-cut exposure.

One fixed 0/1 auxiliary graph; no live flow, dominator, failure or diff
oracle. Splay Euler tours split the free tree; only smaller components
refile vertices and inspect incidence. An addressable heap contains only
genuinely offered nodes. Static O((m+n) log n), O(m+n) space. Rebuilding
this wave at every deletion is NOT the general decremental theorem.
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
from dom_overlap_potential import parents_from_depths


class Node:
    __slots__ = "left", "right", "parent", "vertex", "size", "count"

    def __init__(self, vertex=None):
        self.left = self.right = self.parent = None
        self.vertex = vertex
        self.size, self.count = 1, int(vertex is not None)


class CutTour:
    """One vertex loop and two directed tour tokens per free-tree edge."""
    def __init__(self, parent, root, work):
        self.work, self.loop, self.edge = work, {}, {}
        kids = {v: [] for v in parent}
        for v, p in parent.items():
            if p is not None:
                kids[p].append(v)
        tour, todo = [], [("vertex", root)]
        while todo:
            kind, item = todo.pop()
            if kind == "edge":
                self.edge[item] = node = Node()
                tour.append(node)
                continue
            v = item
            self.loop[v] = node = Node(v)
            tour.append(node)
            for u in reversed(kids[v]):
                todo.extend([("edge", (u, v)), ("vertex", u), ("edge", (v, u))])
        assert len(tour) == 3*len(parent)-2
        self.work["tour_nodes_allocated"] += len(tour)

        def build(lo, hi, above=None):
            if lo == hi:
                return None
            mid = (lo+hi)//2
            x = tour[mid]
            x.parent = above
            x.left, x.right = build(lo, mid, x), build(mid+1, hi, x)
            self.pull(x)
            return x

        build(0, len(tour))

    def pull(self, x):
        x.size, x.count = 1, int(x.vertex is not None)
        for child in (x.left, x.right):
            if child is not None:
                x.size += child.size
                x.count += child.count

    def rotate(self, x):
        p, above = x.parent, x.parent.parent
        if p.left is x:
            p.left = x.right
            if x.right is not None:
                x.right.parent = p
            x.right = p
        else:
            assert p.right is x
            p.right = x.left
            if x.left is not None:
                x.left.parent = p
            x.left = p
        p.parent, x.parent = x, above
        if above is not None:
            if above.left is p:
                above.left = x
            else:
                assert above.right is p
                above.right = x
        self.pull(p)
        self.pull(x)
        self.work["tour_rotations"] += 1

    def splay(self, x):
        self.work["tour_splays"] += 1
        while x.parent is not None:
            p, above = x.parent, x.parent.parent
            if above is not None:
                self.rotate(p if ((above.left is p) == (p.left is x)) else x)
            self.rotate(x)
        return x

    def join(self, left, right):
        if left is None:
            return right
        if right is None:
            return left
        x = left
        while x.right is not None:
            x = x.right
            self.work["tour_join_walks"] += 1
        self.splay(x)
        assert x.right is None
        x.right, right.parent = right, x
        self.pull(x)
        return x

    def detach(self, x):
        left, right = x.left, x.right
        if left is not None:
            left.parent = None
        if right is not None:
            right.parent = None
        x.left = x.right = None
        self.pull(x)
        return left, right

    def cut(self, u, v):
        x, y = self.edge.pop((u, v)), self.edge.pop((v, u))
        self.splay(x)
        left, right = self.detach(x)
        self.join(right, left)  # Rotate cyclic tour to start after x.
        self.splay(y)
        self.detach(y)         # Its two sides are the two components.
        self.work["tree_edge_cuts"] += 1

    def count(self, v):
        return self.splay(self.loop[v]).count

    def members(self, v):
        x = self.splay(self.loop[v])
        stack = []
        while stack or x is not None:
            while x is not None:
                stack.append(x)
                x = x.left
            x = stack.pop()
            self.work["tour_enumerated_tokens"] += 1
            if x.vertex is not None:
                yield x.vertex
            x = x.right


class AddressableHeap:
    def __init__(self, work):
        self.array, self.position, self.work = [], {}, work

    def swap(self, a, b):
        self.array[a], self.array[b] = self.array[b], self.array[a]
        self.position[self.array[a][1]], self.position[self.array[b][1]] = a, b

    def less(self, a, b):
        self.work["heap_comparisons"] += 1
        return self.array[a][0] < self.array[b][0]

    def up(self, i):
        while i and self.less(i, (i-1)//2):
            p = (i-1)//2
            self.swap(i, p)
            i = p
        return i

    def down(self, i):
        while True:
            best = i
            for c in (2*i+1, 2*i+2):
                if c < len(self.array) and self.less(c, best):
                    best = c
            if best == i:
                return i
            self.swap(i, best)
            i = best

    def set(self, v, key):
        self.work["heap_sets"] += 1
        if v in self.position:
            i = self.position[v]
            self.array[i] = key, v
            self.down(self.up(i))
        else:
            self.position[v] = len(self.array)
            self.array.append((key, v))
            self.up(len(self.array)-1)
        self.work["heap_peak"] = max(self.work["heap_peak"], len(self.array))

    def pop(self):
        key, v = self.array[0]
        self.position.pop(v)
        last = self.array.pop()
        if self.array:
            self.array[0] = last
            self.position[last[1]] = 0
            self.down(0)
        self.work["heap_pops"] += 1
        return key[0], v


@dataclass
class WaveResult:
    depth: dict
    d: dict
    tree: dict
    tree_token: dict
    certificate: set
    gamma: dict
    gparent: dict
    gedge: dict
    pivot: dict
    order: tuple
    aux_parent: dict
    aux_arcs: tuple
    aux_tree_edges: set
    work: Counter


def overlap_wave(vertices, arcs, tokens, root, *, return_parent=None, primary_tree=None):
    '''Static producer, with an optional caller-known proper-dominator map.

    return_parent is a proved prior fact, not an oracle or a current solve.
    Omitting it preserves the original producer and all default counters.
    Its return drivers are diagnostic normalization, not dynamic maintenance.
    primary_tree may supply a caller-maintained live spanning tree and tokens.
    Its rooted coverage is a caller invariant; edge legality is checked here.
    '''
    work, outgoing = Counter(), {v: [] for v in vertices}
    work['original_vertex_seeds'] += len(vertices)
    for t in tokens:
        outgoing[arcs[t][0]].append(t)
        work["original_input_inspections"] += 1
    tree, tree_token, queue = {root: None}, {}, deque([root])
    if primary_tree is None:
        while queue:
            u = queue.popleft()
            for t in outgoing[u]:
                work["root_tree_arc_inspections"] += 1
                v = arcs[t][1]
                if v not in tree:
                    tree[v], tree_token[v] = u, t
                    queue.append(v)
    else:
        tree, tree_token = map(dict, primary_tree)
        assert tree[root] is None and set(tree_token) == set(tree)-{root}
        live_tokens, kids = set(tokens), {v: [] for v in tree}
        for v, p in tree.items():
            work['supplied_tree_vertex_tests'] += 1
            if p is not None:
                t = tree_token[v]
                assert p in tree and t in live_tokens and arcs[t] == (p, v)
                kids[p].append(v)
        seen, todo = {root}, [root]
        for v in todo:
            for u in kids[v]:
                assert u not in seen
                seen.add(u)
                todo.append(u)
        assert seen == set(tree)
    source, rnode = 0, 2*root+1
    parent, aux, tedges = {source: None, rnode: source}, [], set()

    def edge(u, v, cost, tag, in_tree=False):
        e = len(aux)
        aux.append((u, v, cost, tag))
        if in_tree:
            tedges.add(e)
        work["auxiliary_arc_seeds"] += 1

    edge(source, rnode, 0, ("root", 0), True)
    edge(source, rnode, 0, ("root", 1))
    for v in tree:
        if v != root:
            p = tree[v]
            parent[2*v], parent[2*v+1] = 2*p+1, 2*v
            edge(2*v, 2*v+1, 0, ("private", v, 0), True)
            edge(2*v, 2*v+1, 1, ("private", v, 1))
    for t in tokens:
        work['auxiliary_input_inspections'] += 1
        u, v = arcs[t]
        if u in tree and v in tree:
            a, b = 2*u+1, rnode if v == root else 2*v
            for copy in (0, 1):
                edge(a, b, 0, ("arc", t, copy),
                     v != root and tree_token[v] == t and copy == 0)
    if return_parent is not None:
        # Experimental support normalization. The caller supplies a KNOWN
        # proper-dominator parent map, not a current solve hidden in the wave.
        # Old true dominators remain proper dominators under deletion.
        for v, p in return_parent.items():
            if v == root or v not in tree:
                continue
            assert p in tree and p != v
            for copy in (0, 1):
                edge(2*v+1, 2*p+1, 0, ('dom-return', v, p, copy))
                work['dom_return_seeds'] += 1
    assert len(tedges) == len(parent)-1
    adjacency, incidence = {v: [] for v in parent}, {v: [] for v in parent}
    for v, p in parent.items():
        if p is not None:
            adjacency[v].append(p)
            adjacency[p].append(v)
    for e, (u, v, _, _) in enumerate(aux):
        incidence[u].append(e)
        incidence[v].append(e)
    hops = {source: 0}
    todo = [source]
    while todo:
        u = todo.pop()
        for v in adjacency[u]:
            if v != parent[u]:
                hops[v] = hops[u]+1
                todo.append(v)
    n, tours, heap = len(parent), CutTour(parent, source, work), AddressableHeap(work)
    component, moved = {v: 0 for v in parent}, Counter()
    gamma, gparent, gedge, pivot, order = {source: 0}, {}, {}, {}, []
    settled, inspected = set(), [0]*len(aux)
    next_component = 0
    heap.set(source, (0, 0, source))
    while heap.array:
        value, q = heap.pop()
        assert q not in settled and gamma[q] == value
        settled.add(q)
        order.append(q)
        old_size = tours.count(q)
        neighbors = [v for v in adjacency[q] if v not in settled]
        for v in neighbors:
            tours.cut(q, v)
        sizes = [(tours.count(v), v) for v in neighbors]
        largest = max(sizes, default=(0, None), key=lambda item: (item[0], -item[1]))[1]
        component[q] = -q-1
        expose = [q]
        for size, v in sizes:
            if v == largest:
                continue
            assert 2*size <= old_size
            next_component += 1
            members = list(tours.members(v))
            assert len(members) == size
            for x in members:
                component[x] = next_component
                moved[x] += 1
                work["smaller_component_moves"] += 1
            expose.extend(members)
        for x in expose:
            for e in incidence[x]:
                inspected[e] += 1
                work["driver_incident_inspections"] += 1
                if e in tedges or e in pivot:
                    continue
                u, v, cost, _ = aux[e]
                if u != q and v != q and component[u] == component[v]:
                    continue
                pivot[e] = q
                if aux[e][3][0] == 'dom-return':
                    # For a proper-dominator return the head is the first
                    # settled point on its path: the offer is a self-loop.
                    assert q == v
                    work['dom_return_self_firings'] += 1
                work["first_separation_reports"] += 1
                candidate = value+cost
                work["arc_offer_attempts"] += 1
                if v not in settled and candidate < gamma.get(v, float("inf")):
                    gamma[v], gparent[v], gedge[v] = candidate, q, e
                    heap.set(v, (candidate, hops[v], v))
    assert len(settled) == n, "every reachable original vertex has two auxiliary units"
    assert len(pivot) == len(aux)-len(tedges)
    assert work["tree_edge_cuts"] == n-1
    assert work["heap_peak"] <= n
    assert max(moved.values(), default=0) <= n.bit_length()-1
    assert max(inspected, default=0) <= 2*n.bit_length()
    work["max_vertex_smaller_moves"] = max(moved.values(), default=0)
    work["max_arc_incident_inspections"] = max(inspected, default=0)
    work["settles"] += n
    depth = {v: (0 if v == root else gamma[2*v+1]) for v in tree}
    assert all(0 <= value < len(tree) for value in depth.values())
    for v in tree:
        if v != root:
            assert gamma[2*v] == depth[v]-1
    d = parents_from_depths(tree, depth, root, work)
    certificate = set(tree_token.values())
    certificate.update(aux[e][3][1] for e in gedge.values() if aux[e][3][0] == "arc")
    assert len(certificate) <= 2*(len(tree)-1)
    return WaveResult(depth, d, tree, tree_token, certificate, gamma, gparent,
                      gedge, pivot, tuple(order), parent, tuple(aux), tedges, work)


def check_wave(vertices, arcs, tokens, root, result, work):
    """Independent checks AFTER the wave result and certificate are fixed."""
    from dominators import tarjan_doms
    from dom_overlap_potential import minimum_overlap
    graph = {v: [] for v in vertices}
    active = [False]*len(arcs)
    for t in tokens:
        active[t] = True
        graph[arcs[t][0]].append(arcs[t][1])
        work["checker_input_inspections"] += 1
    expected = dict(tarjan_doms(root, graph, use_ds=False).pred)
    assert result.d == expected
    cgraph = {v: [] for v in vertices}
    for t in result.certificate:
        assert active[t]
        cgraph[arcs[t][0]].append(arcs[t][1])
    assert dict(tarjan_doms(root, cgraph, use_ds=False).pred) == expected
    work["checker_dominator_calls"] += 2
    slow = Counter()
    for v in result.tree:
        if v != root:
            value = minimum_overlap(vertices, arcs, active, root, v, result.tree_token, slow)
            assert result.depth[v] == value
    for key, value in slow.items():
        work["checker_flow_"+key] += value
    rank = {v: i for i, v in enumerate(result.order)}
    for e, q in result.pivot.items():
        u, v, _, _ = result.aux_arcs[e]
        path = []
        while u is not None:
            path.append(u)
            u = result.aux_parent[u]
            work["checker_tree_path_steps"] += 1
        down = []
        while v not in path:
            down.append(v)
            v = result.aux_parent[v]
            work["checker_tree_path_steps"] += 1
        free_path = path[:path.index(v)+1]+down
        assert q == min(free_path, key=rank.get)
        if result.aux_arcs[e][3][0] == 'arc':
            assert min(result.gamma[x] for x in free_path) == result.gamma[result.aux_arcs[e][1]]
            work['checker_original_numeric_min_tests'] += 1
    for v, q in result.gparent.items():
        e = result.gedge[v]
        assert rank[q] < rank[v]
        assert result.aux_arcs[e][1] == v
        assert result.gamma[v] == result.gamma[q]+result.aux_arcs[e][2]
    work["checker_wave_calls"] += 1


def static_word(names, arcs, word, root=0):
    index = {v: i+1 for i, v in enumerate(names)}
    vertices, root = tuple(index.values()), index[root]
    arcs = tuple((index[u], index[v]) for u, v in arcs)
    active, work, previous = [True]*len(arcs), Counter(), None
    for t in (None,)+tuple(word):
        if t is not None:
            assert active[t]
            active[t] = False
            work["deletions"] += 1
        tokens = tuple(t for t in range(len(arcs)) if active[t])
        work['input_vector_activity_tests'] += len(arcs)
        result = overlap_wave(vertices, arcs, tokens, root)
        check_wave(vertices, arcs, tokens, root, result, work)
        for key, value in result.work.items():
            if key.startswith("max_") or '_peak_' in key or key.endswith("peak"):
                work[key] = max(work[key], value)
            else:
                work[key] += value
        if previous is not None:
            assert all(result.depth[v] >= previous[v] for v in result.depth)
        previous = result.depth
    return dict(work, n=len(vertices), m=len(arcs), live_flow_calls=0,
                native_legal_wave=True, static_construction_bound=True,
                general_decremental_bound_closed=False)


def certificate_word(names, original_arcs, word, root=0):
    """Native sparse repair; the full-fallback mass remains UNBOUNDED.

    A true support hit tries C-delta plus the deleted head's whole incoming
    physical star. Its reachable set is exact. Unchanged old labels on
    surviving vertices certify it by path inclusion, without an oracle.
    Otherwise a full native wave is explicitly counted, not amortized.
    """
    from dominators import tarjan_doms
    index = {v: i+1 for i, v in enumerate(names)}
    vertices, root = tuple(index.values()), index[root]
    arcs = tuple((index[u], index[v]) for u, v in original_arcs)
    active, owner, groups, by_pair = [True]*len(arcs), [], [], {}
    head_groups, work = {v: [] for v in vertices}, Counter()
    for t, pair in enumerate(arcs):
        if pair not in by_pair:
            by_pair[pair] = len(groups)
            groups.append([])
            head_groups[pair[1]].append(by_pair[pair])
        g = by_pair[pair]
        groups[g].append(t)
        owner.append(g)
        work['group_input_inspections'] += 1
    count, cursor = [len(g) for g in groups], [0]*len(groups)

    def representative(g):
        if not count[g]:
            return None
        while not active[groups[g][cursor[g]]]:
            cursor[g] += 1
            work['representative_dead_advances'] += 1
        return groups[g][cursor[g]]

    def compile_tokens(tokens, category):
        tokens = tuple(tokens)
        result = overlap_wave(vertices, arcs, tokens, root)
        work[category+'_calls'] += 1
        work[category+'_tokens'] += len(tokens)
        for key, value in result.work.items():
            if key.startswith('max_') or key.endswith('peak'):
                work[category+'_'+key] = max(work[category+'_'+key], value)
            else:
                work[category+'_'+key] += value
        return result.depth, result.d, result.certificate

    def full_tokens():
        answer = []
        for g in range(len(groups)):
            work['full_group_tests'] += 1
            if count[g]:
                answer.append(representative(g))
        return answer

    depth, d, certificate = compile_tokens(full_tokens(), 'initial')
    trace = []
    for t in (None,)+tuple(word):
        star_reached = None
        if t is not None:
            assert active[t]
            active[t] = False
            count[owner[t]] -= 1
            work['deletions'] += 1
            if t not in certificate:
                work['intact_certificate_deletions'] += 1
                action = 'intact'
            else:
                work['certificate_hits'] += 1
                tokens = certificate-{t}
                for g in head_groups[arcs[t][1]]:
                    work['star_group_tests'] += 1
                    if count[g]:
                        tokens.add(representative(g))
                assert len(tokens) <= 3*len(vertices)
                new_depth, new_d, new_c = compile_tokens(sorted(tokens), 'star')
                star_reached = frozenset(new_depth)
                old_depth = depth
                equal = all(value == old_depth[v] for v, value in new_depth.items())
                if equal:
                    work['star_accepted'] += 1
                    action = 'star'
                else:
                    work['full_fallbacks'] += 1
                    action = 'full'
                    new_depth, new_d, new_c = compile_tokens(full_tokens(), 'fallback')
                    work['fallback_changed_vertices'] += sum(
                        new_depth.get(v) != value for v, value in old_depth.items())
                    if new_depth == old_depth:
                        work['flat_full_fallbacks'] += 1
                assert all(new_depth[v] >= old_depth[v] for v in new_depth)
                depth, d, certificate = new_depth, new_d, new_c
            trace.append((t, action))
        # Every native decision above precedes this independent checker.
        graph, cgraph = {v: [] for v in vertices}, {v: [] for v in vertices}
        for token, (u, v) in enumerate(arcs):
            work['checker_input_activity_tests'] += 1
            if active[token]:
                graph[u].append(v)
        for token in certificate:
            assert active[token]
            u, v = arcs[token]
            cgraph[u].append(v)
        expected = dict(tarjan_doms(root, graph, use_ds=False).pred)
        assert d == expected
        assert dict(tarjan_doms(root, cgraph, use_ds=False).pred) == expected
        if star_reached is not None:
            assert star_reached == frozenset(expected)
            work['checker_star_reach_tests'] += 1
        work['checker_dominator_calls'] += 2
    assert work['representative_dead_advances'] <= len(arcs)
    assert len(certificate) <= 2*len(vertices)
    return dict(work, n=len(vertices), m=len(arcs), trace=trace,
                live_flow_calls=0, live_checker_reads=0,
                full_fallback_bound_proved=False,
                general_decremental_bound_closed=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--random-words", type=int, default=100)
    parser.add_argument("--seed", type=int, default=20261051)
    parser.add_argument("--max-n", type=int, default=11)
    parser.add_argument("--exhaustive-four", action="store_true")
    parser.add_argument("--controller", action="store_true",
                        help="also test the native certificate/head-star controller")
    parser.add_argument("--output", type=Path, default=ROOT / "dom/dom_overlap_wave_results.json")
    args = parser.parse_args()
    rng, total = random.Random(args.seed), Counter()
    controller_total, controller_witnesses = Counter(), []

    def add(row):
        for key, value in row.items():
            if isinstance(value, int) and not isinstance(value, bool):
                if key.startswith("max_") or key.endswith("peak"):
                    total[key] = max(total[key], value)
                else:
                    total[key] += value

    for _ in range(args.random_words):
        n = rng.randrange(3, args.max_n+1)
        arcs = [(u, v) for u in range(n) for v in range(n) if rng.random() < .30]
        rng.shuffle(arcs)
        word = list(range(len(arcs)))
        rng.shuffle(word)
        add(static_word(tuple(range(n)), arcs, word))
        if args.controller:
            row = certificate_word(tuple(range(n)), arcs, word)
            for key, value in row.items():
                if isinstance(value, int) and not isinstance(value, bool):
                    if key.startswith('max_') or '_max_' in key or '_peak_' in key or key.endswith('peak'):
                        controller_total[key] = max(controller_total[key], value)
                    else:
                        controller_total[key] += value
            if row.get('flat_full_fallbacks') and len(controller_witnesses) < 4:
                controller_witnesses.append(dict(n=n, arcs=arcs, word=word, trace=row['trace']))
    guards = dict(
        deadline=static_word(tuple(range(7)),
            [(0, 1), (1, 2), (2, 3), (0, 4), (4, 5), (5, 3), (1, 6), (3, 6), (0, 3)], [8]),
        loops=static_word((0, 1, 2), [(0, 1), (1, 2), (2, 1), (1, 1), (2, 0)], [1]),
        parallel=static_word(tuple(range(4)),
            [(0, 1), (0, 1), (0, 2), (1, 3), (2, 3), (3, 1), (3, 3)], [0, 1, 4]),
        mixed=static_word(("root", 0, "z", 7),
            [("root", 0), ("root", "z"), (0, 7), ("z", 7), (7, 0)], [0, 3], "root"),
    )
    boundary_arcs = [(0, 1), (0, 2), (1, 3), (1, 4), (2, 4), (3, 4)]
    boundary_vertices = tuple(range(1, 6))
    private_arcs = tuple((u+1, v+1) for u, v in boundary_arcs)
    before = overlap_wave(boundary_vertices, private_arcs, tuple(range(6)), 1)
    after = overlap_wave(boundary_vertices, private_arcs, (0, 1, 2, 4, 5), 1)
    check_work = Counter()
    check_wave(boundary_vertices, private_arcs, tuple(range(6)), 1, before, check_work)
    check_wave(boundary_vertices, private_arcs, (0, 1, 2, 4, 5), 1, after, check_work)
    old_record = next(e for e, data in enumerate(before.aux_arcs) if data[3] == ('arc', 5, 0))
    new_record = next(e for e, data in enumerate(after.aux_arcs) if data[3] == ('arc', 5, 0))
    assert before.depth == after.depth
    assert before.pivot[old_record] == 2*5
    assert after.pivot[new_record] == 2*1+1
    guards['head_boundary_admission'] = dict(labels_flat=True,
        old_pivot='head-in', new_pivot='root-out', deleted_token=3,
        tracked_token=5, old_tree_parent=1, new_tree_parent=2,
        checker=dict(check_work))
    assert before.tree[5] == 2 and after.tree[5] == 3
    guards['binary_tree127'] = static_word(tuple(range(127)),
        [((v-1)//2, v) for v in range(1, 127)], [0, 2])
    corridor_arcs = [(v, v+1) for v in range(64)]+[(0, 33)]
    guards['deep_drift65'] = static_word(tuple(range(65)), corridor_arcs, [64])
    result = dict(seed=args.seed, random_words=args.random_words, random=dict(total),
                  guards=guards, general_bound_closed=False,
                  producer_scope="native-static-legal-wave-not-decremental-closure")
    if args.controller:
        result['certificate_controller'] = dict(controller_total)
        result['flat_fallback_witnesses'] = controller_witnesses
    if args.exhaustive_four:
        all_arcs = [(u, v) for u in range(4) for v in range(4) if u != v]
        total = Counter()
        controller_exhaustive = Counter()
        for mask in range(1 << len(all_arcs)):
            arcs = [e for i, e in enumerate(all_arcs) if mask >> i & 1]
            for t in range(len(arcs)):
                add(static_word(tuple(range(4)), arcs, [t]))
                if args.controller:
                    row = certificate_word(tuple(range(4)), arcs, [t])
                    for key, value in row.items():
                        if isinstance(value, int) and not isinstance(value, bool):
                            if key.startswith('max_') or '_max_' in key or '_peak_' in key or key.endswith('peak'):
                                controller_exhaustive[key] = max(controller_exhaustive[key], value)
                            else:
                                controller_exhaustive[key] += value
        result["exhaustive_four"] = dict(total)
        assert total["deletions"] == 24576
        if args.controller:
            result['controller_exhaustive_four'] = dict(controller_exhaustive)
            assert controller_exhaustive['deletions'] == 24576
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n", encoding="utf-8")
    print(json.dumps(dict(status="PASS", random=result["random"],
                         controller=result.get('certificate_controller'),
                         exhaustive=result.get("exhaustive_four"),
                         general_bound_closed=False), indent=2))


if __name__ == "__main__":
    main()
