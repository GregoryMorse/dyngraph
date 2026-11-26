"""Representation compatibility and non-timing complexity regressions.

Run: python bfs/test_bfs_tree.py
The guarded child container rejects iteration on the update hot path.
Its primitive-operation count covers membership/append/remove/length;
the underlying operations use direct dictionary handles, not scans.
"""

import itertools
import json
import random
from unittest.mock import patch

from bfs_tree import BFSTree, IndexedChildren
import graph
import lex_cert
from bfs_dec import _init_state, _validate_state, _apply_removal
from bfs_inc import _apply_addition


def state(tree):
    return (tree.pred, tree.level, {v: list(ch) for v, ch in tree.succ.items()},
            list(tree.root_succ))


def test_tree_interface():
    """Compare virtual-root, sibling-order and depth semantics with Tree."""
    old, new = graph.Tree(use_depth=True), BFSTree(use_depth=True)
    def apply(method, *args):
        getattr(old, method)(*args)
        getattr(new, method)(*args)
        assert state(old) == state(new), (method, args)
        old.checkTreeValid();new.checkTreeValid()
    for v in range(2, 30):
        apply('add_node', v)
    apply('add_edge', 1, 2)
    apply('add_edge_first', 1, 3)
    apply('add_edge_after', 1, 4, 3)
    apply('add_edge', 2, 5)
    apply('add_edge_first', 2, 6)
    apply('add_edge_after', 2, 7, 6)
    apply('add_edge', 5, 8)
    apply('remove_edge', 2, 5)
    apply('add_edge', 3, 5)
    apply('remove_edge', 1, 4)
    apply('remove_node', 4)
    rng = random.Random(4242)
    for _ in range(1000):
        child = rng.choice([v for v in old.pred if v != 1])
        descendants = old.subTree(child)
        parent = rng.choice([v for v in old.pred if v not in descendants])
        prior = old.pred[child]
        if prior != 1 or child in old.root_succ:
            apply('remove_edge', prior, child)
        apply('add_edge', parent, child)
    for kwargs in [dict(init=[[2, 3], [4], [], []]),
                   dict(pred_init=[None, 1, 1, 2]),
                   dict(dict_pred_init={'r':None,'a':'r','b':'a'}, root='r')]:
        assert state(graph.Tree(use_depth=True, **kwargs)) == state(BFSTree(use_depth=True, **kwargs))


def test_static_equivalence():
    """Preserve orders and event histories under the representation swap."""
    for n in range(1, 4):
        for succ in graph.enum_digraphs(n):
            with patch.object(lex_cert, 'BFSTree', graph.Tree):
                a, ta, ia, ra, la = lex_cert.build_certificate(1, succ)
            b, tb, ib, rb, lb = lex_cert.build_certificate(1, succ)
            assert (ia, ra, la, state(ta)) == (ib, rb, lb, state(tb))
            assert lex_cert.cert_equal(a, b)


class GuardedChildren(IndexedChildren):
    active = False
    operations = 0

    def __iter__(self):
        if type(self).active:
            raise AssertionError('BFS update scanned a child collection')
        return super().__iter__()

    def __contains__(self, v):
        if type(self).active:type(self).operations += 1
        return super().__contains__(v)

    def __len__(self):
        if type(self).active:type(self).operations += 1
        return super().__len__()

    def append(self, v):
        if type(self).active:type(self).operations += 1
        return super().append(v)

    def remove(self, v):
        if type(self).active:type(self).operations += 1
        return super().remove(v)


def test_linear_child_work():
    results = []
    for family in ['stranded_leaves', 'many_root_children']:
        for n in [32, 64, 128, 256, 512, 1024, 2048]:
            succ = {v:set() for v in range(1,n+1)}
            succ[1] = {2} if family == 'stranded_leaves' else set(range(2,n+1))
            succ[2] = set(range(3,n+1))
            arc = (1,2) if family == 'stranded_leaves' else (1,3)
            with patch.object(BFSTree, 'children_type', GuardedChildren):
                state_args = _init_state(succ)
                for kind, update in [('delete', _apply_removal), ('insert', _apply_addition)]:
                    GuardedChildren.operations = 0
                    GuardedChildren.active = True
                    try:
                        update(*state_args, *arc)
                    finally:
                        GuardedChildren.active = False
                    operations = GuardedChildren.operations
                    # Two sparse families expose the former root-list and
                    # sibling-list quadratic scans. Count, do not time, them.
                    assert operations <= 12*n, (family, n, kind, operations)
                    assert operations >= n-3, (family, n, kind, operations)
                    _validate_state(*state_args, f'{family} n={n} {kind}')
                    results.append(dict(family=family,n=n,update=kind,
                                        child_operations=operations))
    return results


def test_tie_and_small_case():
    # The maintainer promises a valid order, not stable old-order ties.
    succ={1:{2,3,4,5},2:{4,5},3:set(),4:set(),5:set()}
    pred=graph.succ_to_pred(succ)
    cert,t,bi,br,bl=lex_cert.build_certificate(1,succ,pred,order=[1,2,5,4,3])
    _apply_removal(succ,pred,t,bi,br,bl,cert,1,3)
    _validate_state(succ,pred,t,bi,br,bl,cert,'tie counterexample')
    assert [br[i] for i in range(1,5)]==[1,2,4,5]
    for n in range(4,9):
        succ={i:({i+1} if i<n else set()) for i in range(1,n+1)}
        succ[2].add(n)
        distances=[]
        for tail in itertools.permutations(range(2,n+1)):
            order=(1,)+tail
            bi={v:i for i,v in enumerate(order,1)}
            br=dict(enumerate(order,1))
            if lex_cert.check_replay(bi,br,succ,root=1) is None:
                distances.append(sum(i!=v for i,v in enumerate(order,1)))
        assert min(distances)==(0 if n==4 else n-3)


if __name__ == '__main__':
    test_tree_interface()
    test_static_equivalence()
    counts=test_linear_child_work()
    test_tie_and_small_case()
    print(json.dumps(counts,indent=2))
    print('ALL BFS TREE AND COMPLEXITY REGRESSIONS PASSED')
