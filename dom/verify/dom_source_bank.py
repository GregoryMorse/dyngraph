"""Graph-native direct-root-neighbor bank, not general dominators.

Fixed live root-neighbor phases have O(mn log n) updates and linear state.
Both unbatched eager and lazy phase compositions are REFUTED by a legal
all-flat reset fan. Bulk composition is OPEN. A returned avoiding path
certifies rank only after checking its intersection with the actual ES
path. All independent BFS truth checks run AFTER live production.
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
from dom_head_completion import RootES


@dataclass
class HeapNode:
    key: tuple
    point: int
    index: int

    def __lt__(self, other):
        return (self.key, self.point) < (other.key, other.point)

    def __le__(self, other):
        return (self.key, self.point) <= (other.key, other.point)


class Heap:
    """One addressable node per current point; no stale push copies."""
    def __init__(self):
        self.data, self.pos = [], {}

    def _swap(self, i, j):
        self.data[i], self.data[j] = self.data[j], self.data[i]
        self.data[i].index, self.data[j].index = i, j

    def _up(self, i):
        while i and self.data[i] < self.data[(i-1)//2]:
            j = (i-1)//2
            self._swap(i, j)
            i = j
        return i

    def _down(self, i):
        while 2*i+1 < len(self.data):
            j = 2*i+1
            if j+1 < len(self.data) and self.data[j+1] < self.data[j]:
                j += 1
            if self.data[i] <= self.data[j]:
                break
            self._swap(i, j)
            i = j

    def set(self, point, key):
        if point in self.pos:
            node = self.pos[point]
            i, old = node.index, node.key
            node.key = key
            if key < old:
                self._up(i)
            else:
                self._down(i)
        else:
            node = HeapNode(key, point, len(self.data))
            self.pos[point] = node
            self.data.append(node)
            self._up(len(self.data)-1)

    def remove(self, point):
        if point not in self.pos:
            return
        node = self.pos.pop(point)
        i = node.index
        last = self.data.pop()
        if i < len(self.data):
            self.data[i] = last
            last.index = i
            self._down(self._up(i))
        node.index = -1

    def peek(self, excluded=None):
        if not self.data:
            return None
        node = self.data[0]
        if node.point == excluded:
            node = min(self.data[1:3], default=None)
        return (node.key, node.point) if node is not None else None

    def check(self):
        assert len(self.data) == len(self.pos)
        assert all(self.pos[node.point] is node and node.index == i
                   for i, node in enumerate(self.data))
        assert all(self.data[(i-1)//2] <= self.data[i] for i in range(1, len(self.data)))


class SourceBank:
    def __init__(self, vertices, arcs, root, lazy=False):
        self.lazy, self.query_active = lazy, None
        self.names = tuple(vertices)
        self.index = {v: i+1 for i, v in enumerate(vertices)}
        assert len(self.index) == len(self.names)
        self.vertices = tuple(self.index.values())
        self.root, self.cap = self.index[root], len(vertices)
        self.arcs = tuple((self.index[u], self.index[v]) for u, v in arcs)
        self.active = [True]*len(arcs)
        self.incoming = {v: [] for v in self.vertices}
        self.outgoing = {v: [] for v in self.vertices}
        self.pairs, self.pair_cursor = {}, {}
        self.out_pairs = {v: [] for v in self.vertices}
        for token, (u, v) in enumerate(self.arcs):
            self.incoming[v].append(token)
            self.outgoing[u].append(token)
            if (u, v) not in self.pairs:
                self.pairs[u, v] = []
                self.pair_cursor[u, v] = 0
                self.out_pairs[u].append(v)
            self.pairs[u, v].append(token)
        self.work = Counter()
        self.es = RootES(self.vertices, self.arcs, self.active, self.incoming,
                         self.outgoing, self.root, self.work)
        self.radius_two_so_far, self.radius_d = True, None
        self._radius_gate()
        self.phase_bounds = []
        self._colors()
        self._birth()

    def _radius_gate(self):
        if self.radius_two_so_far:
            for v in self.vertices:
                self.work["radius_gate_visits"] += 1
                if 2 < self.es.level[v] < self.cap:
                    self.radius_two_so_far = False
                    self.radius_d = None
                    break

    def _refresh_radius_tree(self):
        self.radius_d = None
        if self.lazy or not self.radius_two_so_far:
            return
        tree = {}
        for v in self.vertices:
            self.work["radius_tree_visits"] += 1
            d = self.es.level[v]
            if v == self.root:
                tree[v] = None
            elif d < self.cap:
                assert d in (1, 2)
                tree[v] = self.root if d == 1 or self.lam[v] < self.cap else self.color[v]
        self.radius_d = tree  # LIVE output, never read from the checker.

    def _colors(self):
        self.sources = set(self.es.children[self.root])
        self.color = {v: None for v in self.vertices}
        todo = [(v, v) for v in self.sources]
        while todo:
            v, source = todo.pop()
            self.work["color_vertex_visits"] += 1
            self.color[v] = source
            todo.extend((c, source) for c in self.es.children[v])

    def _representative(self, u, v):
        pair, i = self.pairs[u, v], self.pair_cursor[u, v]
        while i < len(pair) and not self.active[pair[i]]:
            self.work["parallel_dead_skips"] += 1
            i += 1
        self.pair_cursor[u, v] = i
        return pair[i] if i < len(pair) else None

    def _birth(self):
        # Two nearest DISTINCT source labels. Suppress IN to live sources:
        # a shortest path avoiding one live root neighbor cannot visit a
        # different live root neighbor after its first hop.
        labels = {v: {} for v in self.vertices}
        queue = deque((s, s, 1) for s in self.sources)
        while queue:
            v, source, distance = queue.popleft()
            self.work["birth_queue_pops"] += 1
            if source in labels[v] or len(labels[v]) == 2:
                continue
            labels[v][source] = distance
            self.work["birth_label_accepts"] += 1
            for token in self.outgoing[v]:
                self.work["birth_input_visits"] += 1
                _, x = self.arcs[token]
                if self.active[token] and x != self.root and x not in self.sources:
                    queue.append((x, source, distance+1))
        self.lam = {v: min((d for s, d in labels[v].items()
                           if s != self.color[v]), default=self.cap)
                    for v in self.vertices}
        self.lam[self.root] = self.cap
        self.flex = {v: Heap() for v in self.vertices}
        self.outer = {v: Heap() for v in self.vertices}
        self.groups = {v: {} for v in self.vertices}
        self.where = {v: {} for v in self.vertices}
        self.signature = {v: self._signature(v) for v in self.vertices}
        self.seen_d = dict(self.es.level)
        self.pending, self.queue = set(), deque()
        self.work["birth_vertex_visits"] += len(self.vertices)
        for u, v in self.pairs:
            self.work["birth_pair_visits"] += 1
            self._put(v, u)
        self.pending.clear()
        self.queue.clear()
        self.query_exact = set(self.vertices)
        self.phase_start = Counter(self.work)
        self.work["births"] += 1
        self._refresh_radius_tree()

    def _signature(self, u):
        d, far = self.es.level[u], self.lam[u]
        if u == self.root or d == self.cap:
            return ("dead",)
        if d == far:
            return ("flex", d)
        assert d < far and self.color[u] is not None
        return ("strict", d, far, self.color[u])

    def _announce(self, v):
        if self.lazy and (self.query_active is None or v not in self.query_active):
            return
        if v != self.root and v not in self.sources and v not in self.pending:
            self.pending.add(v)
            self.queue.append(v)

    def _sync(self, v, source):
        near, far = self.groups[v][source]
        assert len(near.data) == len(far.data)
        if near.data:
            self.outer[v].set(source, near.peek()[0])
        else:
            self.outer[v].remove(source)
            del self.groups[v][source]  # No historical empty-group cache.

    def _remove(self, v, u):
        old = self.where[v].pop(u, None)
        if old is None:
            return
        if old[0] == "flex":
            self.flex[v].remove(u)
        else:
            source = old[1]
            near, far = self.groups[v][source]
            near.remove(u)
            far.remove(u)
            self._sync(v, source)
        self.work["point_removals"] += 1
        self._announce(v)

    def _put(self, v, u):
        self._remove(v, u)
        if (v == self.root or v in self.sources or self.es.level[v] == self.cap
                or self._representative(u, v) is None):
            return
        sig = self._signature(u)
        if sig[0] == "dead":
            return
        if sig[0] == "flex":
            self.flex[v].set(u, (sig[1]+1, u))
            self.where[v][u] = ("flex",)
        else:
            _, near_value, far_value, source = sig
            near, far = self.groups[v].setdefault(source, (Heap(), Heap()))
            near.set(u, (near_value+1, u))
            far.set(u, (far_value+1, u))
            self.where[v][u] = ("strict", source)
            self._sync(v, source)
        self.work["point_writes"] += 1
        self._announce(v)

    def _rekey_tail(self, u):
        new = self._signature(u)
        if new == self.signature[u]:
            return
        self.signature[u] = new
        self.work["tail_rekeys"] += 1
        for v in self.out_pairs[u]:
            self.work["tail_pair_visits"] += 1
            self._put(v, u)

    def minimum(self, v):
        self.work["minimum_queries"] += 1
        if self.es.level[v] == self.cap or v == self.root or v in self.sources:
            return None
        source = self.color[v]
        choices = []
        flex = self.flex[v].peek()
        if flex is not None:
            choices.append(flex[0])
        other = self.outer[v].peek(source)
        if other is not None:
            choices.append(self.groups[v][other[1]][0].peek()[0])
        if source in self.groups[v]:
            choices.append(self.groups[v][source][1].peek()[0])
        if not choices:
            return None
        distance, u = min(choices)
        if distance >= self.cap:
            return None
        token = self._representative(u, v)
        assert token is not None
        mode = "bank" if self.color[u] == source else "primary"
        return distance, u, token, mode

    def assert_phase(self):
        w = self.work - self.phase_start
        n, m = self.cap, len(self.arcs)
        assert w["lambda_increase"] <= n*n
        assert w["tail_rekeys"] <= w["lambda_increase"] + w["global_d_increase"]
        assert w["tail_pair_visits"] <= 2*n*m
        assert w["query_ready_pops"] <= 3*(w["point_writes"]+w["point_removals"]
                                              +n*w["query_requests"])
        if self.radius_two_so_far:
            assert self.work["source_reset_finite_drop"] == 0
            assert self.work["source_reset_role_admissions"] <= self.work["source_losses"]
            assert self.work["lambda_increase"] <= n*n
            assert self.work["tail_pair_visits"] <= 2*n*m
        return {k: w[k] for k in ("lambda_increase", "global_d_increase",
                                  "tail_rekeys", "tail_pair_visits")}

    def delete(self, token):
        if not self.active[token]:
            raise ValueError("deleted input token")
        old_sources, old_color = set(self.sources), self.color
        self.es.delete(token)
        self._radius_gate()
        self.query_exact.clear()
        self.work["original_deletions"] += 1
        u, v = self.arcs[token]
        self._representative(u, v)
        self._colors()
        if self.sources != old_sources:
            assert self.sources < old_sources
            self.phase_bounds.append(self.assert_phase())
            old_lam = self.lam
            self._birth()
            for x in self.vertices:
                if self.lam[x] < old_lam[x]:
                    if old_lam[x] == self.cap:
                        self.work["source_reset_role_admissions"] += 1
                    else:
                        self.work["source_reset_finite_drop"] += old_lam[x]-self.lam[x]
            self.work["source_losses"] += len(old_sources-self.sources)
            self.assert_phase()
            return
        if self._representative(u, v) is None:
            self._remove(v, u)
        for x in self.vertices:
            self.work["update_seed_vertices"] += 1
            d = self.es.level[x]
            assert d >= self.seen_d[x]
            self.work["global_d_increase"] += d-self.seen_d[x]
            self.seen_d[x] = d
            if self.lam[x] < d:
                self.work["lambda_increase"] += d-self.lam[x]
                self.lam[x] = d
            self._rekey_tail(x)
            if old_color[x] != self.color[x]:
                self.work["owner_color_changes"] += 1
                self._announce(x)  # Re-query the head; do NOT refile its IN list.
        if self.lazy:
            self.assert_phase()
            return
        while self.queue:
            x = self.queue.popleft()
            self.pending.remove(x)
            self.work["settle_queries"] += 1
            answer = self.minimum(x)
            new = answer[0] if answer is not None else self.cap
            assert new >= self.lam[x], ("illegal decrease inside a fixed-source phase", x,
                                        self.lam[x], new)
            if new != self.lam[x]:
                self.work["lambda_increase"] += new-self.lam[x]
                self.lam[x] = new
                self._rekey_tail(x)
        self.query_exact = set(self.vertices)
        self._refresh_radius_tree()
        self.assert_phase()

    def settle(self, v):
        """Lazy kept-minimum validation, one active frame per vertex.

        Only requested nodes run their equations. A raised tail updates
        scalar points and wakes ACTIVE consumers; no dormant head wave.
        Cycles cannot deadlock: at an empty ready queue, all outstanding
        dependency edges strictly decrease the current integer label.
        """
        self.work["query_requests"] += 1
        if not self.lazy or v in self.query_exact or self.lam[v] == self.cap:
            return self.lam[v]
        self.query_active = {v}
        wait, waiters = {}, {x: set() for x in self.vertices}
        self._announce(v)
        while v not in self.query_exact:
            assert self.queue, "a live dependency cycle must have a dirty ready parent"
            x = self.queue.popleft()
            self.pending.remove(x)
            self.work["query_ready_pops"] += 1
            if x in self.query_exact:
                continue
            old_child = wait.pop(x, None)
            if old_child is not None:
                waiters[old_child].remove(x)
            answer = self.minimum(x)
            new = answer[0] if answer is not None else self.cap
            assert new >= self.lam[x]
            if new != self.lam[x]:
                self.work["lambda_increase"] += new-self.lam[x]
                self.lam[x] = new
                self._rekey_tail(x)
            if answer is None or answer[3] == "primary" or answer[1] in self.query_exact:
                self.query_exact.add(x)
                self.work["query_node_settles"] += 1
                for parent in waiters[x]:
                    self._announce(parent)
            else:
                child = answer[1]
                assert self.color[child] == self.color[x] and self.lam[child]+1 == self.lam[x]
                wait[x] = child
                waiters[child].add(x)
                if child not in self.query_active:
                    self.query_active.add(child)
                    self._announce(child)
        self.query_active = None
        self.queue.clear()
        self.pending.clear()
        self.assert_phase()
        return self.lam[v]

    def avoiding_path(self, external):
        v = self.index[external]
        self.settle(v)
        if v == self.root or self.lam[v] == self.cap:
            return None
        wanted, source, suffix = self.lam[v], self.color[v], []
        while True:
            answer = self.minimum(v)
            assert answer is not None and answer[0] == self.lam[v]
            _, u, token, mode = answer
            self.work["path_steps"] += 1
            suffix.append(token)
            if mode == "primary":
                while u != self.root:
                    token = self.es.parent[u]
                    assert token is not None
                    self.work["path_steps"] += 1
                    suffix.append(token)
                    u = self.arcs[token][0]
                break
            assert self.color[u] == source and self.lam[u]+1 == self.lam[v]
            v = u
        path = tuple(reversed(suffix))
        reached, seen = self.root, {self.root}
        for token in path:
            u, x = self.arcs[token]
            assert self.active[token] and u == reached and x not in seen and x != source
            reached = x
            seen.add(x)
        assert reached == self.index[external] and len(path) == wanted
        return path

    def two_hop_pair(self, external):
        v = self.index[external]
        if self.es.level[v] != 2:
            return None  # Avoiding the first root child does not avoid deeper cuts.
        other = self.avoiding_path(external)
        if other is None:
            return None
        t = self.es.parent[v]
        q = self.arcs[t][0]
        assert q in self.sources and self.es.parent[q] is not None
        return (self.es.parent[q], t), other

    def disjoint_pair(self, external):
        """Sufficient rank witness at arbitrary depth, never a false positive."""
        v = self.index[external]
        if v == self.root or self.es.level[v] == self.cap:
            return None
        first, x = [], v
        while x != self.root:
            token = self.es.parent[x]
            assert token is not None
            first.append(token)
            x = self.arcs[token][0]
        first = tuple(reversed(first))
        if len(first) == 1:
            return first, first  # Endpoint-only paths certify domination.
        other = self.avoiding_path(external)
        if other is None:
            return None
        left = {self.root, *(self.arcs[t][1] for t in first)}
        right = {self.root, *(self.arcs[t][1] for t in other)}
        return (first, other) if left & right == {self.root, v} else None

    def check(self):
        """Explicitly POST-update independent BFS checks, not live inputs."""
        def bfs(excluded):
            distance = {x: self.cap for x in self.vertices}
            distance[self.root] = 0
            queue = deque([self.root])
            while queue:
                u = queue.popleft()
                for token in self.outgoing[u]:
                    self.work["checker_input_visits"] += 1
                    _, x = self.arcs[token]
                    if self.active[token] and x != excluded and distance[x] == self.cap:
                        distance[x] = distance[u]+1
                        queue.append(x)
            self.work["checker_bfs_calls"] += 1
            return distance
        assert bfs(None) == self.es.level
        for source in self.sources:
            truth = bfs(source)
            for x in self.vertices:
                if x == self.root:
                    continue
                expected = self.lam[x] if self.color[x] == source else self.es.level[x]
                assert (truth[x] == expected if not self.lazy or x in self.query_exact
                        or self.color[x] != source else expected <= truth[x]), (
                            "bank mismatch", source, x, truth[x], expected)
        if self.radius_d is not None:
            from dominators import tarjan_doms
            graph = {v: [] for v in self.vertices}
            for token, (u, v) in enumerate(self.arcs):
                self.work["checker_dom_input_visits"] += 1
                if self.active[token]:
                    graph[u].append(v)
            truth = dict(tarjan_doms(self.root, graph, use_ds=False).pred)
            assert truth == self.radius_d
            self.work["checker_radius_tree_calls"] += 1
        point_nodes = 0
        for v in self.vertices:
            self.flex[v].check()
            self.outer[v].check()
            point_nodes += len(self.flex[v].data)+len(self.outer[v].data)
            assert set(self.outer[v].pos) == set(self.groups[v])
            for near, far in self.groups[v].values():
                near.check()
                far.check()
                assert near.pos.keys() == far.pos.keys()
                point_nodes += len(near.data)+len(far.data)
        assert point_nodes <= 3*len(self.pairs)
        self.work["peak_heap_nodes"] = max(self.work["peak_heap_nodes"], point_nodes)
        assert self.work["parallel_dead_skips"] <= len(self.arcs)
        assert self.work["births"] <= self.cap
        self.assert_phase()

    def report(self):
        return dict(self.work, n=self.cap, m=len(self.arcs),
                    lazy=self.lazy,
                    fixed_source_phase_bound_closed=True,
                    root_source_phase_composition_closed=False,
                    unbatched_global_bound_refuted=True,
                    radius_two_promise_satisfied=self.radius_two_so_far,
                    radius_two_model_bound_closed=True,
                    radius_two_explicit_tree=self.radius_d is not None,
                    general_dominator_bound_closed=False,
                    phase_bounds=self.phase_bounds+[self.assert_phase()])


def audit(vertices, arcs, word, root=0, lazy=False):
    actor = SourceBank(vertices, arcs, root, lazy=lazy)
    actor.check()
    for token in word:
        actor.delete(token)
        # ONE live production request per genuine deletion, at its head.
        # The all-vertex truth comparison below remains checker-only.
        v = arcs[token][1]
        actor.avoiding_path(v)
        pair = actor.disjoint_pair(v)
        if pair is not None:
            first, second = pair
            first_vertices = {actor.root, *(actor.arcs[t][1] for t in first)}
            second_vertices = {actor.root, *(actor.arcs[t][1] for t in second)}
            assert first_vertices & second_vertices == {actor.root, actor.index[v]}
            actor.work["rank_certificates"] += 1
        actor.check()
    return actor.report()


def grading_reset(e, length, width, lazy):
    """Legal all-flat word, including one struck-primary probe per era.

    Two rails keep every rail vertex a TRUE root child. Thus the grading
    is not an artifact of retaining old dominated-region interiors.
    All source cuts and probes hit the actual current native ES parent;
    bank deletions hit the current bank's minimum establishing entry.
    """
    gs = tuple(range(1, e+2))
    z, other = e+2, e+3
    rlen = e+length+2
    rail = tuple(range(e+4, e+4+rlen))
    twin = tuple(range(e+4+rlen, e+4+2*rlen))
    y = e+4+2*rlen
    heads = tuple(range(y+1, y+1+width))
    vertices = tuple(range(y+1+width))
    arcs = [(0, g) for g in gs]+[(0, z), (0, other)]
    arcs += [(gs[i+1], gs[i]) for i in range(e)]+[(gs[0], y)]
    arcs += [(z, rail[0]), (other, twin[0])]
    arcs += list(zip(rail, rail[1:]))+list(zip(twin, twin[1:]))
    arcs += [(a, b) for a, b in zip(rail, twin)]+[(b, a) for a, b in zip(rail, twin)]
    arcs += [(rail[i], g) for g in gs[:-1] for i in range(length)]
    arcs += [(rail[-1], g) for g in gs[:-1]]+[(rail[-1], y)]
    arcs += [(y, v) for v in heads]+[(rail[-1], v) for v in heads]
    arcs += [(u, v) for u in heads for v in heads if u != v]
    arcs += [(y, heads[0])]*e
    assert len(vertices) == 3*e+2*length+width+9
    assert len(arcs) == e*length+width*width+width+8*e+4*length+13
    lookup = {(u, v): i for i, (u, v) in enumerate(arcs)}
    actor = SourceBank(vertices, arcs, 0, lazy=lazy)
    actor.check()
    word, probe_work = [], []
    from dominators import tarjan_doms

    def step(token):
        actor.delete(token)
        head = arcs[token][1]
        pair = actor.disjoint_pair(head)
        assert pair is not None, "every repair has an achieved disjoint pair, not an arbitrary query"
        actor.work["rank_certificates"] += 1
        actor.check()
        # Independent AFTER-production truth: every true idom is root.
        graph = {v: [] for v in actor.vertices}
        for t, (u, v) in enumerate(actor.arcs):
            if actor.active[t]:
                graph[u].append(v)
        truth = dict(tarjan_doms(actor.root, graph, use_ds=False).pred)
        assert all(p == actor.root for v, p in truth.items() if v != actor.root)
        actor.work["checker_dom_calls"] += 1
        word.append(token)

    for j, g in enumerate(gs[:-1], 1):
        source_cut = lookup[0, g]
        assert actor.es.parent[actor.index[g]] == source_cut
        step(source_cut)
        for i in range(length):
            token = lookup[rail[i], g]
            assert actor.minimum(actor.index[g])[2] == token
            step(token)
        before = actor.work["tail_pair_visits"]
        # A genuine current primary-tree arc, not an independent reset.
        probe = actor.es.parent[actor.index[heads[0]]]
        assert arcs[probe] == (y, heads[0])
        step(probe)
        probe_work.append(actor.work["tail_pair_visits"]-before)
    row = actor.report()
    assert len(word) == e*(length+2)
    if not lazy:
        lower = e*max(0, length-1)*width*(width-1)
        assert row.get("tail_pair_visits", 0) >= lower
    else:
        # Each non-requested follower must get within one of the final
        # exact label. A complete follower component permits jumps <=2.
        lower = sum(max(0, rlen-j-3)*(width-1)**2//2 for j in range(1, e+1))
        assert sum(probe_work) >= lower
    return dict(row, e=e, length=length, width=width, rail_length=rlen,
                word=word, true_D_always_flat=True, probe_tail_pair_visits=probe_work,
                analytic_tail_visit_lower_bound=lower,
                tail_visit_ratio=row.get("tail_pair_visits", 0)/(len(arcs)*len(vertices)))


def regression(seed, words, exhaustive):
    rng, total, fixed, lazy_total = random.Random(seed), Counter(), Counter(), Counter()
    def merge(dst, row):
        for key, value in row.items():
            if isinstance(value, int) and not isinstance(value, bool):
                if key.startswith("peak_"):
                    dst[key] = max(dst[key], value)
                else:
                    dst[key] += value
    for _ in range(words):
        n = rng.randrange(3, 10)
        arcs = [(u, v) for u in range(n) for v in range(n)
                if u != v and rng.random() < .45]
        word = list(range(len(arcs)))
        rng.shuffle(word)
        merge(total, audit(tuple(range(n)), arcs, word))
        merge(lazy_total, audit(tuple(range(n)), arcs, word, lazy=True))
        merge(fixed, audit(tuple(range(n)), arcs, [t for t in word if arcs[t][0] != 0]))
    four, lazy_four = Counter(), Counter()
    if exhaustive:
        universe = [(u, v) for u in range(4) for v in range(4) if u != v]
        for mask in range(1 << len(universe)):
            arcs = [e for j, e in enumerate(universe) if mask >> j & 1]
            for token in range(len(arcs)):
                merge(four, audit(tuple(range(4)), arcs, [token]))
                merge(lazy_four, audit(tuple(range(4)), arcs, [token], lazy=True))
        assert four["original_deletions"] == 24576
    # A source death really lowers a FINITE bank label: it is not covered
    # by the within-phase proof, even though idom(v) stays the root.
    drop_arcs = [(0, 1), (0, 2), (0, 3), (2, 1), (3, 1), (1, 7),
                 (2, 4), (4, 5), (5, 6), (6, 7)]
    dropping = SourceBank(tuple(range(8)), drop_arcs, 0)
    v = dropping.index[7]
    before = dropping.lam[v]
    dropping.delete(0)
    dropping.check()
    after = dropping.lam[v]
    assert (before, after) == (5, 3)
    # The depth-three funnel must never be advertised as a rank-two pair.
    funnel = SourceBank(tuple(range(5)), [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4)], 0)
    funnel.check()
    assert funnel.avoiding_path(4) is not None and funnel.two_hop_pair(4) is None
    assert funnel.disjoint_pair(4) is None
    temporal, lazy_temporal = [], []
    manifest = json.loads((ROOT / "dom/dom_residual_rank_results.json").read_text(encoding="utf-8"))
    for old in manifest["temporal_core"]:
        t, eras = old["t"], old["eras"]
        tails = tuple(range(3, t+3))
        heads = tuple(range(t+3, t+eras+3))
        arcs = [(0, 1), (0, 2)]+[(0, v) for v in heads]+[(1, v) for v in heads]
        arcs += [(1, u) for u in tails]+[(v, u) for u in tails for v in heads]
        arcs += [(u, other) for other in tails for u in tails if u != other]
        arcs += [(2, u) for u in tails]+[(u, v) for v in heads for u in tails]
        row = audit(tuple(range(t+eras+3)), arcs, old["word"])
        assert row.get("lambda_increase", 0) == 0
        temporal.append(dict(row, t=t, eras=eras,
                             original_raw_positive_inspections=old["residual_positive_input_visits"]))
        lazy_row = audit(tuple(range(t+eras+3)), arcs, old["word"], lazy=True)
        assert lazy_row.get("lambda_increase", 0) == 0
        lazy_temporal.append(dict(lazy_row, t=t, eras=eras))
    mixed = audit((0, "x", ("z",)),
        [(0, "x"), (0, "x"), ("x", ("z",)), (0, ("z",)), (("z",), 0), ("x", "x")],
        [0, 4, 5, 3, 1, 2])
    return {"seed": seed, "random_words": words, "random": dict(total),
            "fixed_source_random": dict(fixed), "lazy_random": dict(lazy_total),
            "exhaustive_four": dict(four), "lazy_exhaustive_four": dict(lazy_four),
            "finite_reset_guard": dict(dropping.report(), before=before, after=after),
            "depth_three_guard": funnel.report(), "mixed_parallel": mixed,
            "temporal": temporal, "lazy_temporal": lazy_temporal,
            "grading_reset_eager": [grading_reset(t, t, t, False) for t in (2, 3, 4, 6, 8)],
            "grading_reset_lazy": [grading_reset(t, t, t, True) for t in (2, 3, 4, 6, 8)],
            "contract": "Native direct-root-neighbor minimum; fixed-source phase O(mn log n), linear state. Unbatched global assembly REFUTED; bulk repair and deeper-cut coverage OPEN.",
            "checker_scope": "Independent BFS occurs only after native answers and pairs are fixed. One live pair request per original deletion; path volume is charged separately."}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=20261008)
    parser.add_argument("--random-words", type=int, default=100)
    parser.add_argument("--exhaustive-four", action="store_true")
    parser.add_argument("--output")
    args = parser.parse_args()
    result = regression(args.seed, args.random_words, args.exhaustive_four)
    if args.output:
        Path(args.output).write_text(json.dumps(result, indent=2, sort_keys=True)+"\n", encoding="utf-8")
    print(json.dumps({"checks": "PASS", "contract": result["contract"],
        "random_deletions": result["random"].get("original_deletions", 0),
        "fixed_source_deletions": result["fixed_source_random"].get("original_deletions", 0),
        "exhaustive_four": result["exhaustive_four"].get("original_deletions", 0),
        "lazy_exhaustive_four": result["lazy_exhaustive_four"].get("original_deletions", 0),
        "source_reset_guard": [result["finite_reset_guard"]["before"],
                               result["finite_reset_guard"]["after"]]}, indent=2))


if __name__ == "__main__":
    main()
