"""BFS tree with indexed, ordered child lists.

The dynamic LexBFS routines need vertex membership and attachment /
detachment by vertex, not child ranks. Each child list is doubly linked
and has a vertex-to-node dictionary. Those operations therefore cost
expected O(1), including operations on the virtual-root child list.
Iteration costs O(number of children); endpoint access costs O(1).

``graph.Tree`` is retained for callers outside this package. BFSTree
preserves its distinction between all virtual-root children (including
temporarily detached nodes) and actual root edges in ``root_succ``.
"""

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import graph


class IndexedChildren:
    """Ordered unique vertices with direct handles for removal/insertion.

    This is not a general rank-indexed list. Only [0] and [-1] are
    supported, for the endpoints used by the inherited BFS interface.
    """

    __slots__ = ("_nodes", "_seq")

    def __init__(self):
        self._nodes = {}
        self._seq = graph.DLinkedList()

    def __len__(self):
        return len(self._nodes)

    def __contains__(self, vertex):
        return vertex in self._nodes

    def __iter__(self):
        head = self._seq.headval
        if head is not None:
            node = head
            while True:
                yield node.dataval
                node = node.nextval
                if node is head:
                    break

    def __getitem__(self, index):
        head = self._seq.headval
        if head is None:
            raise IndexError("empty child list")
        if index == 0:
            return head.dataval
        if index == -1:
            return head.prevval.dataval
        raise IndexError("child ranks are not indexed; only [0] and [-1] are supported")

    def _new_node(self, vertex):
        if vertex in self._nodes:
            raise ValueError("duplicate child", vertex)
        node = graph.DLinkedList.Node(vertex)
        self._nodes[vertex] = node
        return node

    def append(self, vertex):
        self._seq.add_node(self._new_node(vertex))

    def prepend(self, vertex):
        node = self._new_node(vertex)
        self._seq.add_node(node)
        self._seq.headval = node

    def insert_after(self, vertex, predecessor):
        try:
            prior = self._nodes[predecessor]
        except KeyError:
            raise ValueError("predecessor is not a child", predecessor) from None
        self._seq.add_node_after(self._new_node(vertex), prior)

    def remove(self, vertex):
        try:
            node = self._nodes.pop(vertex)
        except KeyError:
            raise ValueError("not a child", vertex) from None
        self._seq.remove_node(node)
        # Removed handles need not wait for cyclic garbage collection.
        node.nextval = node.prevval = None

    def __repr__(self):
        return repr(list(self))


class BFSTree(graph.Tree):
    """Tree's vertex/edge interface with expected O(1) child operations.

    Subtree traversal and optional depth propagation still take time
    proportional to the visited subtree. Dynamic LexBFS calls edge
    operations with delay_redepth=True and assigns levels during replay.
    """

    children_type = IndexedChildren

    def __init__(self, root=1, init=None, pred_init=None,
                 dict_pred_init=None, check_validity=False, use_depth=False):
        super().__init__(root, check_validity=check_validity, use_depth=use_depth)
        self.succ[root] = self.children_type()
        self.root_succ = self.children_type()
        if init is not None:
            for vertex in range(1, len(init) + 1):
                if vertex != root:
                    self.add_node(vertex)
            for vertex, children in enumerate(init, 1):
                for child in children:
                    self.add_edge(vertex, child)
        elif pred_init is not None:
            for vertex in range(1, len(pred_init) + 1):
                if vertex != root:
                    self.add_node(vertex)
            for vertex, parent in enumerate(pred_init, 1):
                if vertex != root:
                    self.add_edge(parent, vertex)
        elif dict_pred_init is not None:
            for vertex in dict_pred_init:
                if vertex != root:
                    self.add_node(vertex)
            for vertex, parent in dict_pred_init.items():
                if vertex != root:
                    self.add_edge(parent, vertex)

    def add_node(self, vertex):
        self.succ[vertex] = self.children_type()
        self.pred[vertex] = self.virtual_root
        if self.use_depth:
            self.level[vertex] = self.level[self.virtual_root] + 1
        self.succ[self.virtual_root].append(vertex)
        if self.check_validity:
            self.checkTreeValid()

    def add_edge_first(self, parent, child, delay_redepth=False):
        if self.pred[child] != self.virtual_root:
            raise ValueError
        self.succ[self.virtual_root].remove(child)
        self.succ[parent].prepend(child)
        if parent == self.virtual_root:
            self.root_succ.prepend(child)
            return
        self.pred[child] = parent
        if self.use_depth and not delay_redepth:
            self.level[child] = self.level[parent] + 1
            self.redepthSubTree(child)
        if self.check_validity:
            self.checkTreeValid()

    def add_edge_after(self, parent, child, predecessor, delay_redepth=False):
        if self.pred[child] != self.virtual_root:
            raise ValueError
        self.succ[self.virtual_root].remove(child)
        self.succ[parent].insert_after(child, predecessor)
        if parent == self.virtual_root:
            self.root_succ.insert_after(child, predecessor)
            return
        self.pred[child] = parent
        if self.use_depth and not delay_redepth:
            self.level[child] = self.level[parent] + 1
            self.redepthSubTree(child)
        if self.check_validity:
            self.checkTreeValid()
