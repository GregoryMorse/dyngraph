"""Compare actual boundary surgery to an independent set-based prefix replay.

Exhaust all loopless graphs on 2..4 vertices, ALL valid root-first initial
orders, and all arc toggles. Intercept immediately before resume. Separately
check two referee suggestions against explicit counterexamples.
"""
from collections import Counter
from dataclasses import dataclass, field
from itertools import permutations
from pathlib import Path
import json
import hashlib
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import graph
import bfs_inc
import bfs_dec
from lex_cert import build_certificate


@dataclass
class Node:
    pivot: object = None
    side: str = 'init'
    time: int = 0
    members: set = field(default_factory=set)
    children: list = field(default_factory=list)


def reference_prefix(succ, order):
    """Naive independent replay: scan every cell by set intersection.

    No PartitionRefinement, Certificate, fringe_at, or dynamic helper is used.
    An order may be partial; reject whenever its next choice is not live-front.
    """
    root = Node(members=set(succ))
    root.children = [Node(side='rootsplit', members={1}),
                     Node(side='rest', members=set(succ)-{1})]
    root.members = set()
    live = list(root.children)
    reached = {1}
    for t, v in enumerate(order, 1):
        if not live or v not in live[0].members or v not in reached:
            raise ValueError('invalid prefix')
        C = live.pop(0)
        rest = C.members - {v}
        if rest:
            C.children = [Node(v, 'pop', t, {v}), Node(v, 'rest', t, rest)]
            C.members = set()
            live.insert(0, C.children[1])
        nxt = []
        for D in live:
            H = D.members & set(succ[v])
            if H:
                reached.update(H)
                M = D.members - H
                D.children = [Node(v, 'hit', t, H), Node(v, 'miss', t, M)]
                D.members = set()
                nxt.append(D.children[0])
                if M:
                    nxt.append(D.children[1])
            else:
                nxt.append(D)
        live = nxt
    return root, live


def snapshot(node):
    return [node.pivot, node.side, node.time, sorted(node.members),
            [snapshot(c) for c in node.children]]


def cut_snapshot(node, groups, T):
    children = node.children
    if children and children[0].time > T:
        # Every nonempty collapsed cell must have a live group. An emptied
        # miss must have been explicitly cleared by the correction itself.
        assert id(node) in groups, ('unreclaimed empty-miss descendants', T)
        children = []
    members = groups.get(id(node), node.members) if not children else []
    return [node.pivot, node.side, node.time, sorted(members),
            [cut_snapshot(c, groups, T) for c in children]]


def reachable(succ):
    seen, todo = {1}, [1]
    for u in todo:
        for v in succ[u]:
            if v not in seen:
                seen.add(v); todo.append(v)
    return seen


def all_orders(succ):
    for rest in permutations(sorted(reachable(succ)-{1})):
        order = (1,) + rest
        try:
            reference_prefix(succ, order)
        except ValueError:
            continue
        yield order


def main():
    counts = Counter()
    source_files = ['graph.py', 'bfs/adjacency.py', 'bfs/bfs_tree.py', 'bfs/bfs_lex.py',
                    'bfs/lex_cert.py', 'bfs/bfs_inc.py', 'bfs/bfs_dec.py',
                    'bfs/test_boundary_model.py']
    def hashes():
        return {p: hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in source_files}
    source_hashes = hashes()
    original_resume = bfs_inc.resume_replay

    def audited_resume(succ, pred, tree, bi, br, bl, cert, groups, T, residue_anchor):
        counts['boundary_checks'] += 1
        prefix = [br[i] for i in range(1, T+1)]
        expected, expected_live = reference_prefix(succ, prefix)
        live = [(node, members) for node, members in groups if node is not None and members]
        actual_groups = {id(node): members for node, members in live}
        assert [set(members) for _, members in live] == [c.members for c in expected_live]
        assert cut_snapshot(cert.root, actual_groups, T) == snapshot(expected), (succ, prefix)
        original_resume(succ, pred, tree, bi, br, bl, cert, groups, T, residue_anchor)

    bfs_inc.resume_replay = bfs_dec.resume_replay = audited_resume
    for n in range(2, 5):
        arcs = [(x, y) for x in range(1, n+1) for y in range(1, n+1) if x != y]
        for mask in range(1 << len(arcs)):
            g = {v: set() for v in range(1, n+1)}
            for i, (x, y) in enumerate(arcs):
                if mask & (1 << i):
                    g[x].add(y)
            counts['graphs'] += 1
            for order in all_orders(g):
                counts['valid_initial_orders'] += 1
                for x, y in arcs:
                    succ = {v: set(ns) for v, ns in g.items()}
                    pred = graph.succ_to_pred(succ)
                    cert, tree, bi, br, bl = build_certificate(1, succ, pred, order=order)
                    inert = x not in bi or (y in bi and bi[x] > bi[y])
                    if not inert:
                        # Identify H before x's refinement using the independent
                        # prefix just before selecting x, then remove x itself.
                        _, cells = reference_prefix(succ, order[:bi[x]-1])
                        C = next(c.members-{x} for c in cells if y in c.members)
                        H = C & succ[x]
                        kind = ('delete_last_hit' if H == {y} else 'delete_retained') \
                            if y in succ[x] else ('insert_new' if not H else 'insert_retained')
                        counts[kind] += 1
                        counts['singleton_cells'] += len(C) == 1
                        counts['old_hit_all'] += bool(H) and H == C
                    state = (succ, pred, tree, bi, br, bl, cert)
                    (bfs_dec._apply_removal if y in succ[x] else bfs_inc._apply_addition)(*state, x, y)
                    bfs_dec._validate_state(*state, ctx=(n, mask, order, x, y))
                    counts['updates'] += 1
        print(n, dict(counts), flush=True)
    bfs_inc.resume_replay = bfs_dec.resume_replay = original_resume
    assert all(counts[k] > 0 for k in ('insert_new', 'insert_retained',
        'delete_last_hit', 'delete_retained', 'singleton_cells', 'old_hit_all'))

    # Symmetrizing the directed family does NOT preserve the claimed n-3
    # minimum distance: n=7 admits a distance-3 order, below n-3=4.
    path = {v: set() for v in range(1, 8)}
    for v in range(1, 7):
        path[v].add(v+1); path[v+1].add(v)
    assert list(all_orders(path)) == [tuple(range(1, 8))]
    path[2].add(7); path[7].add(2)
    shortcut_orders = list(all_orders(path))
    distances = [sum(v != i for i, v in enumerate(o, 1)) for o in shortcut_orders]
    assert min(distances) == 3 < 7-3
    witness = shortcut_orders[distances.index(3)]

    # The next selected vertex may agree while later positions differ,
    # even with no later outgoing arcs to unpopped vertices.
    g = {1: {2, 3, 4, 5}, 2: {3}, 3: set(), 4: set(), 5: set()}
    old = [1, 2, 3, 4, 5]
    reference_prefix(g, old)
    g[2].add(5)
    try:
        reference_prefix(g, old)
    except ValueError:
        pass
    else:
        raise AssertionError('the old suffix must be invalid')
    new = [1, 2, 3, 5, 4]
    reference_prefix(g, new)
    assert old[:3] == new[:3] and old[3:] != new[3:]
    assert hashes() == source_hashes, 'tested source changed'
    result = dict(status='complete', counts=dict(counts), source_sha256=source_hashes,
        undirected_counterexample=dict(n=7, old_order=list(range(1, 8)),
            new_order=witness, distance=3, claimed_bound=4,
            all_updated_orders=shortcut_orders),
        unchanged_next_pivot_counterexample=dict(old=old, new=new,
            update=[2,5], boundary=2))
    print(json.dumps(result, indent=2))
    if len(sys.argv) > 1:
        Path(sys.argv[1]).write_text(json.dumps(result, indent=2)+'\n')


if __name__ == '__main__':
    main()
