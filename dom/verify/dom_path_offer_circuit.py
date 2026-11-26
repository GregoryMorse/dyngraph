'''Fixed-primary-tree reduction of the overlap wave to an explicit graph.

This is a counted static/reference realization, NOT the general decremental
algorithm. The graph has O(m+n log n) state and two links per non-tree driver.
Its ES consumer is maintained, but its SCC feed is deliberately a fully counted
static reference. Substituting a genuine decremental SCC algorithm is not done
by relabeling that reference. A separate Dijkstra replay checks the consumer.
Tree-token deletion is rejected: reusing this circuit after reparenting is wrong.
'''
from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))

import argparse
from collections import Counter
import heapq
import json
from pathlib import Path
import random
import sys

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0, str(ROOT))
sys.path.append(str(ROOT / 'lnf'))
from dom_frontier_wave import NoOracle
from dom_overlap_wave import overlap_wave
from dom_overlap_potential import parents_from_depths


class PathOfferCircuit:
    def __init__(self, names, original_arcs, root=0):
        self.work = Counter()
        self.index = {v: i+1 for i, v in enumerate(names)}
        self.names = {i: v for v, i in self.index.items()}
        self.root = self.index[root]
        self.arcs = tuple((self.index[u], self.index[v]) for u, v in original_arcs)
        self.active = [True]*len(self.arcs)
        initial = overlap_wave(tuple(self.names), self.arcs, range(len(self.arcs)), self.root)
        for key, value in initial.work.items():
            self.work['initial_'+key] += value
        self.tree = initial.tree
        self.protected = frozenset(initial.tree_token.values())
        self.parent = initial.aux_parent
        self.points = tuple(self.parent)
        self.base = {v: i for i, v in enumerate(self.points)}
        self.source = self.base[0]
        self.adjacency = [[] for _ in self.points]
        self.edges = []
        self.token_links = [[] for _ in self.arcs]
        self.gate_inputs = []
        self.gates = {v: {} for v in self.points}
        self.centroid_parent, self.centroid_depth = {}, {}
        self.tree_adj = {v: [] for v in self.points}
        for v, p in self.parent.items():
            if p is not None:
                self.tree_adj[v].append(p)
                self.tree_adj[p].append(v)
        self._decompose(set(self.points), None, 0)
        self.drivers = []
        for e, (u, v, cost, tag) in enumerate(initial.aux_arcs):
            self.work['driver_input_tests'] += 1
            if e in initial.aux_tree_edges:
                continue
            c = self._centroid_lca(u, v)
            a, b = self.gates[u][self.centroid_depth[c]], self.gates[v][self.centroid_depth[c]]
            token = tag[1] if tag[0] == 'arc' else None
            self._edge(a, self.base[v], cost, token)
            self._edge(b, self.base[v], cost, token)
            self.drivers.append((u, v, a, b))
        n = len(self.points)
        assert len(self.gate_inputs) <= n*n.bit_length()
        assert len(self.edges) <= 2*len(self.gate_inputs)+2*len(self.drivers)
        assert max(map(len, self.token_links), default=0) <= 4
        self.work['circuit_vertices'] = len(self.adjacency)
        self.work['circuit_edges'] = len(self.edges)
        self.work['circuit_gates'] = len(self.gate_inputs)
        self.work['driver_links'] = 2*len(self.drivers)

    def _edge(self, u, v, cost, token=None):
        e = len(self.edges)
        self.edges.append((u, v, cost, token))
        self.adjacency[u].append(e)
        if token is not None:
            self.token_links[token].append(e)

    def _decompose(self, nodes, cp, level):
        start = min(nodes)
        parent, order = {start: None}, [start]
        for v in order:
            self.work['centroid_vertex_visits'] += 1
            for u in self.tree_adj[v]:
                self.work['centroid_incidence_tests'] += 1
                if u in nodes and u not in parent:
                    parent[u] = v
                    order.append(u)
        size = {v: 1 for v in order}
        for v in reversed(order):
            if parent[v] is not None:
                size[parent[v]] += size[v]
        centroid = None
        for v in order:
            parts = [len(nodes)-size[v]]
            parts.extend(size[u] for u in self.tree_adj[v] if parent.get(u) == v)
            self.work['centroid_balance_tests'] += 1+len(parts)
            if 2*max(parts) <= len(nodes):
                centroid = v
                break
        assert centroid is not None
        self.centroid_parent[centroid], self.centroid_depth[centroid] = cp, level
        rooted, order = {centroid: None}, [centroid]
        for v in order:
            gate = len(self.adjacency)
            self.adjacency.append([])
            p = rooted[v]
            pg = None if p is None else self.gates[p][level]
            self.gates[v][level] = gate
            self.gate_inputs.append((gate, self.base[v], pg))
            self._edge(self.base[v], gate, 0)
            if pg is not None:
                self._edge(pg, gate, 0)
            for u in self.tree_adj[v]:
                self.work['gate_tree_incidence_tests'] += 1
                if u in nodes and u not in rooted:
                    rooted[u] = v
                    order.append(u)
        unseen = nodes-{centroid}
        for neighbor in self.tree_adj[centroid]:
            if neighbor not in unseen:
                continue
            part, todo = set(), [neighbor]
            unseen.remove(neighbor)
            for v in todo:
                part.add(v)
                for u in self.tree_adj[v]:
                    self.work['partition_tree_incidence_tests'] += 1
                    if u in unseen:
                        unseen.remove(u)
                        todo.append(u)
            assert 2*len(part) <= len(nodes)
            self._decompose(part, centroid, level+1)

    def _centroid_lca(self, u, v):
        while self.centroid_depth[u] > self.centroid_depth[v]:
            u = self.centroid_parent[u]
            self.work['centroid_lca_steps'] += 1
        while self.centroid_depth[v] > self.centroid_depth[u]:
            v = self.centroid_parent[v]
            self.work['centroid_lca_steps'] += 1
        while u != v:
            u, v = self.centroid_parent[u], self.centroid_parent[v]
            self.work['centroid_lca_steps'] += 2
        return u

    def delete(self, token):
        if token in self.protected:
            raise ValueError('primary-tree deletion requires a new circuit; not implemented')
        assert self.active[token]
        self.active[token] = False
        self.work['deletions'] += 1
        self.work['driver_edge_deletions'] += len(self.token_links[token])

    def solve_reference(self):
        '''Fully counted Dijkstra; no maintained-SSSP complexity is claimed.'''
        distance, queue = {self.source: 0}, [(0, self.source)]
        self.work['reference_solves'] += 1
        while queue:
            value, u = heapq.heappop(queue)
            self.work['reference_heap_pops'] += 1
            if value != distance[u]:
                continue
            for e in self.adjacency[u]:
                self.work['reference_arc_inspections'] += 1
                _, v, cost, token = self.edges[e]
                if token is not None and not self.active[token]:
                    continue
                candidate = value+cost
                if candidate < distance.get(v, float('inf')):
                    distance[v] = candidate
                    heapq.heappush(queue, (candidate, v))
                    self.work['reference_relaxations'] += 1
        self.last_distance = distance
        return self.decode(distance)

    def decode(self, distance):
        gamma = {v: distance[self.base[v]] for v in self.points}
        depth = {v: 0 if v == self.root else gamma[2*v+1] for v in self.tree}
        assert all(gamma[2*v] == depth[v]-1 for v in self.tree if v != self.root)
        parent = parents_from_depths(self.tree, depth, self.root, self.work)
        return {self.names[v]: self.names[p] if p is not None else None
                for v, p in parent.items()}, depth

    def check_gate_paths(self, rng):
        '''Checker only: test the gate identity for arbitrary point weights.'''
        values = {self.base[v]: rng.randrange(23) for v in self.points}
        for gate, point, previous in self.gate_inputs:
            values[gate] = min(values[point], values[previous]) if previous is not None else values[point]
        for u, v, a, b in self.drivers:
            pred, todo = {u: None}, [u]
            for x in todo:
                if x == v:
                    break
                for y in self.tree_adj[x]:
                    self.work['checker_path_incidence_tests'] += 1
                    if y not in pred:
                        pred[y] = x
                        todo.append(y)
            actual, x = values[self.base[v]], v
            while x != u:
                x = pred[x]
                actual = min(actual, values[self.base[x]])
            assert actual == min(values[a], values[b])
            self.work['checker_gate_identities'] += 1


class ZeroSCCReferenceES:
    '''Maintained 0/1 ES labels; explicit SLOW zero-SCC reference feed.

    Only SCC partitions, never distances or dominators, come from the feed.
    Its per-update full scans are counted and prevent an executable time claim.
    '''
    def __init__(self, circuit):
        self.circuit, self.work = circuit, circuit.work
        self.distance = dict(circuit.last_distance)
        self.owner, self.members = self._scc_reference()
        self.work['initial_zero_components'] = len(self.members)
        self._rebuild()

    def _scc_reference(self):
        n = len(self.circuit.adjacency)
        out, rev = [[] for _ in range(n)], [[] for _ in range(n)]
        for u, v, cost, token in self.circuit.edges:
            self.work['scc_reference_edge_tests'] += 1
            if cost == 0 and (token is None or self.circuit.active[token]):
                out[u].append(v)
                rev[v].append(u)
        seen, finish = set(), []
        for start in range(n):
            if start in seen:
                continue
            seen.add(start)
            todo = [(start, 0)]
            while todo:
                v, position = todo[-1]
                if position == len(out[v]):
                    todo.pop()
                    finish.append(v)
                    continue
                u = out[v][position]
                todo[-1] = v, position+1
                self.work['scc_reference_incidence_tests'] += 1
                if u not in seen:
                    seen.add(u)
                    todo.append((u, 0))
        owner, members = {}, {}
        for start in reversed(finish):
            if start in owner:
                continue
            group, todo = [], [start]
            owner[start] = start
            for v in todo:
                group.append(v)
                for u in rev[v]:
                    self.work['scc_reference_incidence_tests'] += 1
                    if u not in owner:
                        owner[u] = start
                        todo.append(u)
            canonical = min(group)
            for v in group:
                owner[v] = canonical
            members[canonical] = group
        self.work['scc_reference_solves'] += 1
        return owner, members

    def _rebuild(self):
        self.label = {}
        for component, group in self.members.items():
            inherited = {self.distance[v] for v in group}
            assert len(inherited) == 1
            self.label[component] = inherited.pop()
        self.root = self.owner[self.circuit.source]
        self.ins = {c: [] for c in self.members}
        self.outs = {c: [] for c in self.members}
        self.tight = Counter()
        for e, (u, v, cost, token) in enumerate(self.circuit.edges):
            self.work['condensation_rebuild_edge_tests'] += 1
            if token is not None and not self.circuit.active[token]:
                continue
            a, b = self.owner[u], self.owner[v]
            if a != b:
                self.outs[a].append((e, b, cost))
                self.ins[b].append((e, a, cost))
                assert self.label[a]+cost >= self.label[b]
                self.tight[b] += self.label[a]+cost == self.label[b]
        self.work['condensation_rebuilds'] += 1

    def repair(self, token):
        owner, members = self._scc_reference()
        if owner != self.owner:
            assert len(members) > len(self.members)
            # A decremental zero graph can only split its components.
            for group in members.values():
                assert len({self.owner[v] for v in group}) == 1
            self.work['zero_component_births'] += len(members)-len(self.members)
            self.owner, self.members = owner, members
            self._rebuild()
        else:
            for e in self.circuit.token_links[token]:
                u, v, cost, _ = self.circuit.edges[e]
                a, b = owner[u], owner[v]
                self.work['es_deleted_edge_tests'] += 1
                if a != b and self.label[a]+cost == self.label[b]:
                    self.tight[b] -= 1
        todo = [c for c in self.members if c != self.root and self.tight[c] == 0]
        self.work['es_component_seed_tests'] += len(self.members)
        queued = set(todo)
        for c in todo:
            queued.discard(c)
            if c == self.root or self.tight[c]:
                continue
            old = self.label[c]
            best = float('inf')
            for e, a, cost in self.ins[c]:
                self.work['es_incoming_edge_tests'] += 1
                token0 = self.circuit.edges[e][3]
                if token0 is None or self.circuit.active[token0]:
                    best = min(best, self.label[a]+cost)
            assert old < best < float('inf')
            for e, b, cost in self.outs[c]:
                self.work['es_outgoing_edge_tests'] += 1
                token0 = self.circuit.edges[e][3]
                if token0 is not None and not self.circuit.active[token0]:
                    continue
                if old+cost == self.label[b]:
                    self.tight[b] -= 1
                    if b != self.root and self.tight[b] == 0 and b not in queued:
                        todo.append(b)
                        queued.add(b)
            self.label[c] = best
            for v in self.members[c]:
                self.distance[v] = best
            self.work['es_component_raises'] += 1
            self.work['es_vertex_rise_mass'] += len(self.members[c])*(best-old)
            assert best < len(self.circuit.tree)
            self.tight[c] = 0
            for e, a, cost in self.ins[c]:
                self.work['es_incoming_edge_tests'] += 1
                token0 = self.circuit.edges[e][3]
                if token0 is None or self.circuit.active[token0]:
                    assert self.label[a]+cost >= best
                    self.tight[c] += self.label[a]+cost == best
            assert self.tight[c]
        self.work['es_repairs'] += 1
        return self.circuit.decode(self.distance)


def check(actor, names, arcs, root, answer):
    from dominators import tarjan_doms
    # The shared LT API uses positive internal IDs; never alter its LNF code.
    graph = {v: [] for v in actor.names}
    for token, (u, v) in enumerate(actor.arcs):
        actor.work['checker_original_activity_tests'] += 1
        if actor.active[token]:
            graph[u].append(v)
    internal = dict(tarjan_doms(actor.root, graph, use_ds=False).pred)
    expected = {actor.names[v]: actor.names[p] if p is not None else None
                for v, p in internal.items()}
    assert answer == expected, (names, arcs, answer, expected)
    actor.work['checker_dominator_calls'] += 1


def audit(names, arcs, word, root=0, seed=20261064):
    traps = Counter()
    with NoOracle(traps):
        actor = PathOfferCircuit(names, arcs, root)
        answer, _ = actor.solve_reference()
        maintained = ZeroSCCReferenceES(actor)
    check(actor, names, arcs, root, answer)
    actor.check_gate_paths(random.Random(seed))
    for token in word:
        with NoOracle(traps):
            actor.delete(token)
            answer, _ = maintained.repair(token)
        check(actor, names, arcs, root, answer)
        # This replay is a checker AFTER the maintained answer is fixed.
        reference, _ = actor.solve_reference()
        assert answer == reference
        assert maintained.distance == actor.last_distance
        actor.work['checker_sssp_equalities'] += 1
    assert traps['live_oracle_calls'] == 0
    assert actor.work['driver_edge_deletions'] <= 4*len(word)
    size, mass = len(actor.adjacency), len(actor.edges)
    assert actor.work['condensation_rebuilds'] <= 1+actor.work['zero_component_births'] <= size
    assert actor.work['condensation_rebuild_edge_tests'] <= mass*size
    assert actor.work['es_vertex_rise_mass'] <= size*(len(actor.tree)-1)
    assert actor.work['es_incoming_edge_tests']+actor.work['es_outgoing_edge_tests'] <= 3*mass*(len(actor.tree)-1)
    return dict(n=len(names), m=len(arcs), deletions=len(word),
                work=dict(actor.work), live_oracle_calls=0,
                maintained_es_consumer=True, slow_scc_reference_feed=True,
                native_maintained_sssp_implemented=False, general_bound_closed=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--random', type=int, default=150)
    parser.add_argument('--seed', type=int, default=20261064)
    parser.add_argument('--max-n', type=int, default=15)
    parser.add_argument('--sizes', default='2,4,8,12,16')
    parser.add_argument('--exhaustive-four', action='store_true')
    parser.add_argument('--output', type=Path, default=ROOT / 'dom/dom_path_offer_circuit_results.json')
    args = parser.parse_args()
    rng, random_work = random.Random(args.seed), Counter()
    random_deletions = 0
    for _ in range(args.random):
        n = rng.randrange(2, args.max_n+1)
        names = tuple(range(n))
        arcs = [(u, v) for u in names for v in names if rng.random() < .27]
        with NoOracle(Counter()):
            initial = PathOfferCircuit(names, arcs)
        word = [t for t in range(len(arcs)) if t not in initial.protected]
        rng.shuffle(word)
        row = audit(names, arcs, word, seed=args.seed)
        random_work.update(row['work'])
        random_deletions += len(word)
    from dom_firstoffer_shadow import family
    rows = []
    for graded in (False, True):
        for t in map(int, args.sizes.split(',')):
            names, arcs, word, _ = family(t, t, graded)
            row = audit(names, arcs, word)
            rows.append(dict(t=t, graded=graded, **row))
    guards = [audit((0, 'a', ('b', 2)), [(0, 'a'), ('a', ('b', 2)),
        (0, ('b', 2)), (0, ('b', 2)), (('b', 2), ('b', 2))], [3, 4]),
        audit(('a', 0, 'b'), [('a', 0), (0, 'b'), ('a', 'b'), ('b', 0)], [1, 3], root='a'),
        audit(tuple(range(66)), [(v, v+1) for v in range(65)]+
            [(v, v-2) for v in range(2, 66)], list(range(65, 129)))]
    names, arcs = tuple(range(4)), [(0, 1), (0, 2), (1, 3), (2, 1), (2, 3)]
    with NoOracle(Counter()):
        fence = PathOfferCircuit(names, arcs)
    try:
        fence.delete(0)
        raise AssertionError('tree deletion was silently accepted')
    except ValueError:
        pass
    assert fence.active[0]
    # Deliberate misuse, isolated in the checker: keeping the old tree is wrong.
    fence.active[0] = False
    wrong, _ = fence.solve_reference()
    assert wrong == {0: None, 1: 0, 2: 0, 3: 0}
    from dominators import tarjan_doms
    internal = dict(tarjan_doms(1, {1: [3], 2: [4], 3: [2, 4], 4: []}, use_ds=False).pred)
    expected = {v-1: p-1 if p is not None else None for v, p in internal.items()}
    assert expected == {0: None, 1: 2, 2: 0, 3: 2}
    result = dict(random_words=args.random, random_deletions=random_deletions,
        seed=args.seed, max_n=args.max_n,
        random_work=dict(random_work), rows=rows, guards=guards,
        primary_tree_guard=True, stale_tree_wrong_heads=2,
        exact_static_reduction=True, circuit_space='O(m+n log n)',
        maintained_es_consumer_checker_exact=True, slow_scc_reference_feed=True,
        native_maintained_sssp_implemented=False,
        general_primary_replacement_implemented=False, general_bound_closed=False)
    if args.exhaustive_four:
        transitions, exhaustive_work = 0, Counter()
        names = tuple(range(4))
        bank = [(u, v) for u in names for v in names if u != v]
        for mask in range(1 << len(bank)):
            arcs = [e for i, e in enumerate(bank) if mask & (1 << i)]
            with NoOracle(Counter()):
                initial = PathOfferCircuit(names, arcs)
            for token in range(len(arcs)):
                if token in initial.protected:
                    continue
                row = audit(names, arcs, [token])
                exhaustive_work.update(row['work'])
                transitions += 1
        result['exhaustive_four'] = dict(graphs=4096, allowed_transitions=transitions,
            work=dict(exhaustive_work), all_primary_tokens_preserved=True)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(json.dumps(dict(status='PASS', random_words=args.random,
        random_deletions=random_deletions, shadow_shapes=len(rows),
        gate_identities=random_work['checker_gate_identities']+sum(r['work']['checker_gate_identities'] for r in rows),
        exhaustive_transitions=result.get('exhaustive_four', {}).get('allowed_transitions'),
        native_maintained_sssp_implemented=False, general_bound_closed=False), indent=2))


if __name__ == '__main__':
    main()
