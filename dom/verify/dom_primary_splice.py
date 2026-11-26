'''Dominator-return normalization and legal internal-SCC return guards.

This is a FULLY REBUILT reference observer, not a decremental algorithm.
Every circuit construction, native wave, Dijkstra and SCC scan is counted.
Current dominators used for normalization come from that counted native
reference, never from LT. LT is an independent checker after answers fix.
The obstruction concerns punctured circuit views, NOT conj:opaquecut itself
and NOT an omega(mn) lower bound for decremental dominators.
'''
from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))

import argparse
from collections import Counter
import json
from pathlib import Path
import random
import sys
from types import SimpleNamespace

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0, str(ROOT))
sys.path.append(str(ROOT / 'lnf'))
from dom_frontier_wave import NoOracle
from dom_overlap_wave import overlap_wave
from dom_path_offer_circuit import PathOfferCircuit, ZeroSCCReferenceES


def zero_partition(circuit, blocked, work):
    '''Structural SCCs only; a punctured view is NOT an SSSP solve.'''
    edges = []
    for e in circuit.edges:
        work['view_edge_filter_tests'] += 1
        if e[0] not in blocked and e[1] not in blocked:
            edges.append(e)
    observer = object.__new__(ZeroSCCReferenceES)
    observer.work = work
    observer.circuit = SimpleNamespace(adjacency=circuit.adjacency,
                                      edges=edges, active=circuit.active)
    owner, _ = observer._scc_reference()
    return owner


def add_returns(circuit, parent, work):
    '''Two zero OUT-to-OUT copies for each known proper dominator.'''
    for v, p in parent.items():
        work['return_parent_tests'] += 1
        if p is None or circuit.index[v] not in circuit.tree:
            continue
        u, target = 2*circuit.index[v]+1, 2*circuit.index[p]+1
        assert u != target and target in circuit.base
        separator = circuit._centroid_lca(u, target)
        level = circuit.centroid_depth[separator]
        for _ in range(2):
            for endpoint in (u, target):
                circuit._edge(circuit.gates[endpoint][level],
                              circuit.base[target], 0)
                work['return_circuit_links'] += 1


def family_id(circuit, point, parent):
    if point == 0:
        return ('source',)
    name = circuit.names[point//2]
    return ('family', name if point % 2 else parent[name])


def check_old_potential(circuit, parent, root, work):
    '''Previous exact point labels are feasible on the new rooted-tree circuit.'''
    rank = {root: 0}
    for v in parent:
        work['old_potential_parent_tests'] += 1
        chain, x = [], v
        while x not in rank:
            chain.append(x)
            x = parent[x]
            assert x is not None
            work['old_potential_parent_steps'] += 1
        for x in reversed(chain):
            rank[x] = rank[parent[x]]+1
    potential = {circuit.base[q]: 0 if q == 0 else
                 rank[circuit.names[q//2]]-int(q % 2 == 0)
                 for q in circuit.points}
    for gate, point, previous in circuit.gate_inputs:
        potential[gate] = min(potential[point], potential[previous]) if (
            previous is not None) else potential[point]
        work['old_potential_gate_evaluations'] += 1
    for u, v, cost, _ in circuit.edges:
        assert potential[v] <= potential[u]+cost
        work['old_potential_edge_tests'] += 1
    assert all(potential[circuit.base[q]] <= circuit.last_distance[circuit.base[q]]
               for q in circuit.points)
    work['old_potential_feasibility_checks'] += 1


def wave_policy_check(circuit, plain, parent, work):
    internal = {circuit.index[v]: None if p is None else circuit.index[p]
                for v, p in parent.items()}
    aug = overlap_wave(tuple(circuit.names), circuit.arcs,
                       range(len(circuit.arcs)), circuit.root,
                       return_parent=internal)
    for key, value in aug.work.items():
        work['return_wave_'+key] += value
    for key in ('d', 'depth', 'tree', 'tree_token', 'gamma', 'gparent',
                'gedge', 'order', 'certificate'):
        assert getattr(plain, key) == getattr(aug, key), key
    assert all(aug.pivot[e] == q for e, q in plain.pivot.items())
    assert aug.work['dom_return_seeds'] == aug.work['dom_return_self_firings']
    assert aug.work['dom_return_seeds'] == 2*(len(circuit.tree)-1)
    work['policy_neutrality_checks'] += 1


def observe(names, arcs, root=0, previous=None, blockers=(), pair_queries=(), work=None):
    '''Counted rebuild/diff reference, with no efficient discovery claim.'''
    if work is None:
        work = Counter()
    with NoOracle(work):
        circuit = PathOfferCircuit(names, arcs, root)
        parent, depth = circuit.solve_reference()
        distance = dict(circuit.last_distance)
        plain = overlap_wave(tuple(circuit.names), circuit.arcs,
                             range(len(circuit.arcs)), circuit.root)
        assert parent == {circuit.names[v]: None if p is None else circuit.names[p]
                          for v, p in plain.d.items()}
        for key, value in plain.work.items():
            work['plain_wave_'+key] += value
        known = parent if previous is None else previous
        wave_policy_check(circuit, plain, known, work)
        add_returns(circuit, known, work)
        assert circuit.solve_reference()[0] == parent
        assert circuit.last_distance == distance
        check_old_potential(circuit, known, root, work)
        old_owner = zero_partition(circuit, set(), work)
        groups = {}
        for point in circuit.points:
            groups.setdefault(old_owner[circuit.base[point]], set()).add(
                family_id(circuit, point, parent))
            work['family_point_tests'] += 1
        assert all(len(group) == 1 for group in groups.values())
        for v, p in known.items():
            if p is None or v not in parent:
                continue
            same = old_owner[circuit.base[2*circuit.index[v]]] == old_owner[
                circuit.base[2*circuit.index[p]+1]]
            assert same == (parent[v] == p)
            work['old_parent_membership_checks'] += 1
        if known != parent:
            wave_policy_check(circuit, plain, parent, work)
            add_returns(circuit, parent, work)
            assert circuit.solve_reference()[0] == parent
            assert circuit.last_distance == distance
        owner = zero_partition(circuit, set(), work)
        family_owner, owner_family = {}, {}
        for point in circuit.points:
            f, component = family_id(circuit, point, parent), owner[circuit.base[point]]
            assert family_owner.setdefault(f, component) == component
            assert owner_family.setdefault(component, f) == f
            work['exact_family_partition_checks'] += 1
        blocked = {circuit.base[2*circuit.index[v]+int(kind == 'out')]
                   for kind, v in blockers}
        punctured = zero_partition(circuit, blocked, work) if blocked else owner
        core_pairs = {}
        for a, b in pair_queries:
            assert a in parent and b in parent and a != root and b != root
            core_pairs[(a, b)] = punctured[circuit.base[2*circuit.index[a]]] == (
                punctured[circuit.base[2*circuit.index[b]]])
            work['reference_pair_tests'] += 1
        work.update(circuit.work)
        work['reference_circuit_rebuilds'] += 1
        gamma = {('source', None) if point == 0 else
                 ('out' if point % 2 else 'in', circuit.names[point//2]):
                 distance[circuit.base[point]] for point in circuit.points}
        tree = {circuit.names[v]: None if p is None else circuit.names[p]
                for v, p in circuit.tree.items()}
        protected = set(circuit.protected)
    from dominators import tarjan_doms
    graph = {v: [] for v in circuit.names}
    for u, v in circuit.arcs:
        graph[u].append(v)
        work['checker_original_inspections'] += 1
    internal = dict(tarjan_doms(circuit.root, graph, use_ds=False).pred)
    expected = {circuit.names[v]: None if p is None else circuit.names[p]
                for v, p in internal.items()}
    assert parent == expected
    work['checker_dominator_calls'] += 1
    assert work['live_oracle_calls'] == 0
    return dict(parent=parent, gamma=gamma, tree=tree, protected=protected,
                pairs=core_pairs)


def returning_family(k):
    assert k >= 1
    root, b, a, c, u, w = 'r', 'b', 'a', 'c', 'u', 'w'
    pa = [('A', i) for i in range(2*k+1)]
    pc = [('C', i) for i in range(2*k+1)]
    banks = [('e', i) for i in range(k+1)]
    rail = [('t', i) for i in range(2*k+8)]
    backup = [('z', i) for i in range(2*k+8)]
    names = [root, b, a, c, u, w]+pa+pc+banks+rail+backup
    arcs = [(root, x) for x in banks]+[(root, b), (root, u)]
    word = [len(arcs)-1]
    for i, x in enumerate(banks):
        first = len(arcs)
        arcs.extend([(x, pa[2*(k-i)]), (x, pc[2*(k-i)])])
        if i < k:
            word.extend([first, first+1])
    arcs.extend(zip(pa, pa[1:]))
    arcs.extend(zip(pc, pc[1:]))
    arcs.extend([(pa[-1], a), (pc[-1], w), (w, c)])
    arcs.extend((a, x) for x in pa)
    arcs.extend((c, x) for x in pc)
    arcs.extend([(a, u), (c, u), (u, b)])
    arcs.extend(zip([b]+rail, rail))
    arcs.extend((rail[-1], x) for x in (a, c, u))
    arcs.extend(zip([root]+backup, backup))
    arcs.extend((backup[-1], x) for x in (pa[0], pc[0]))
    parent = {root: None, b: root, a: root, c: root, u: root, w: pc[-1]}
    parent.update((x, root) for x in pa+pc+banks)
    parent.update(zip(rail, [b]+rail[:-1]))
    parent.update(zip(backup, [root]+backup[:-1]))
    assert len(names) == 9*k+25 and len(arcs) == 15*k+34
    assert len(word) == 2*k+1
    return names, arcs, word, parent


def check_returns(k):
    names, arcs, word, expected = returning_family(k)
    active, work, sequence = set(range(len(arcs))), Counter(), []
    previous, initial_gamma = None, None
    for phase in range(len(word)+1):
        if phase:
            assert word[phase-1] in protected
            active.remove(word[phase-1])
        work['bank_activity_inspections'] += len(arcs)
        tokens = sorted(active)
        row = observe(names, [arcs[t] for t in tokens], root='r',
                      previous=previous, blockers=(('out', 'r'), ('in', 'u')),
                      pair_queries=(('a', 'b'), ('b', 'c'), ('a', 'c')),
                      work=work)
        assert row['parent'] == expected
        if initial_gamma is None:
            initial_gamma = row['gamma']
        assert row['gamma'] == initial_gamma
        sequence.append((row['pairs'][('a', 'b')], row['pairs'][('b', 'c')],
                         row['pairs'][('a', 'c')]))
        if phase:
            assert row['tree']['u'] == ('a' if phase % 2 else 'c')
        protected = {tokens[t] for t in row['protected']}
        previous = row['parent']
    assert sequence[0] == (False, False, False)
    assert sequence[1:] == [(bool(i % 2), not bool(i % 2), False)
                            for i in range(1, len(sequence))]
    return dict(k=k, n=len(names), m=len(arcs), deletions=len(word),
                primary_deletions=len(word), flat_dominators=True,
                flat_all_overlap_labels=True, ab_joins=k+1, ab_splits=k,
                bc_joins=k, bc_splits=k, work=dict(work))


def minimal_guard():
    names = tuple(range(5))
    bank = [(0, 1), (0, 2), (0, 4), (1, 4), (2, 1), (2, 3), (3, 4), (4, 2)]
    work = Counter()
    old = observe(names, bank, blockers=(('out', 0), ('in', 4)),
                  pair_queries=((1, 2),), work=work)
    assert 2 in old['protected']
    new = observe(names, bank[:2]+bank[3:], previous=old['parent'],
                  blockers=(('out', 0), ('in', 4)), pair_queries=((1, 2),), work=work)
    assert old['parent'] == new['parent']
    assert old['gamma'] == new['gamma']
    assert old['tree'][4] == 0 and new['tree'][4] == 1
    assert not old['pairs'][(1, 2)] and new['pairs'][(1, 2)]
    return dict(n=5, m=8, deletions=1, old_same=False, new_same=True,
                flat_dominators=True, flat_all_overlap_labels=True, work=dict(work))


def random_word(names, arcs, word, root=0):
    active, previous, work = set(range(len(arcs))), None, Counter()
    parent_changes = 0
    for phase in range(len(word)+1):
        if phase:
            active.remove(word[phase-1])
        work['bank_activity_inspections'] += len(arcs)
        row = observe(names, [arcs[t] for t in sorted(active)], root,
                      previous=previous, work=work)
        if previous is not None:
            parent_changes += sum(v in previous and previous[v] != p
                                  for v, p in row['parent'].items())
        previous = row['parent']
    return dict(deletions=len(word), parent_changes=parent_changes, work=dict(work))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--random', type=int, default=150)
    parser.add_argument('--max-n', type=int, default=12)
    parser.add_argument('--seed', type=int, default=20261070)
    parser.add_argument('--sizes', default='1,2,4,8,12,16,32')
    parser.add_argument('--output', type=Path, default=ROOT / 'dom/dom_primary_splice_results.json')
    args = parser.parse_args()
    minimal = minimal_guard()
    rows = [check_returns(k) for k in map(int, args.sizes.split(','))]
    rng, work, deletions, changes = random.Random(args.seed), Counter(), 0, 0
    for _ in range(args.random):
        n = rng.randrange(2, args.max_n+1)
        names = tuple(range(n))
        arcs = [(u, v) for u in names for v in names if rng.random() < .28]
        word = list(range(len(arcs)))
        rng.shuffle(word)
        row = random_word(names, arcs, word)
        work.update(row['work'])
        deletions += row['deletions']
        changes += row['parent_changes']
    guards = [random_word((0, 'a', ('b', 2)), [(0, 'a'), ('a', ('b', 2)),
                 (0, ('b', 2)), (0, ('b', 2)), (('b', 2), ('b', 2))], [2, 0, 4, 1, 3]),
              random_word(('a', 0, 'b'), [('a', 0), (0, 'b'), ('a', 'b'), ('b', 0)],
                          [0, 3, 2, 1], root='a')]
    result = dict(seed=args.seed, max_n=args.max_n, random_words=args.random,
                  random_deletions=deletions, random_parent_changes=changes,
                  random_work=dict(work), minimal=minimal, rows=rows, guards=guards,
                  native_return_policy_neutral=True, exact_normalized_base_families=True,
                  previous_point_potential_feasible=True,
                  internal_zero_scc_nonreturn_refuted=True,
                  fully_rebuilt_reference=True, efficient_primary_repair=False,
                  opaquecuts_refuted=False, general_bound_closed=False)
    args.output.write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
    print(json.dumps(dict(status='PASS', output=str(args.output),
                         random_deletions=deletions, random_parent_changes=changes,
                         returning_shapes=len(rows), general_bound_closed=False)))


if __name__ == '__main__':
    main()
