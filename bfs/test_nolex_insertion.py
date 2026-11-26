"""Regression cases for the ordinary-BFS newly reachable head correction."""
import unittest

from bfs_inc import do_inc_add_edge_nolex
from bfs_tree import BFSTree


class NewHeadInsertionTests(unittest.TestCase):
    def check_chain(self, succ, x, y, expected_order):
        tree = BFSTree(1, use_depth=True)
        old_order = [1]
        seen = {1}
        for u in old_order:
            for v in sorted(succ[u]):
                if v not in seen:
                    seen.add(v)
                    old_order.append(v)
                    tree.add_node(v)
                    tree.add_edge(u, v)
        bi = {v: i + 1 for i, v in enumerate(old_order)}
        br = {i: v for v, i in bi.items()}
        boundaries = [max(bi[v] for v in old_order if tree.level[v] == d)
                      for d in range(max(tree.level.values()) + 1)]
        succ[x].add(y)
        do_inc_add_edge_nolex(succ, tree, bi, br, boundaries, x, y)
        self.assertEqual([br[i] for i in range(1, len(br) + 1)], expected_order)
        self.assertEqual(bi, {v: i + 1 for i, v in enumerate(expected_order)})
        self.assertEqual(tree.level, {v: i for i, v in enumerate(expected_order)})
        self.assertEqual(tree.pred, {v: None if i == 0 else expected_order[i - 1]
                                     for i, v in enumerate(expected_order)})
        self.assertEqual(boundaries, list(range(1, len(expected_order) + 1)))

    def test_new_root_child(self):
        self.check_chain({1: set(), 2: set()}, 1, 2, [1, 2])

    def test_new_child_of_deepest_vertex(self):
        self.check_chain({1: {2}, 2: set(), 3: set()}, 2, 3, [1, 2, 3])

    def test_newly_reachable_component(self):
        self.check_chain({1: set(), 2: {3}, 3: set()}, 1, 2, [1, 2, 3])


if __name__ == '__main__':
    unittest.main()
