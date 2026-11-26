"""Mutable adjacency sets whose iteration follows live linked nodes.

Membership and edits use a vertex-to-node dictionary; traversal uses the
linked sequence, so deleted dictionary slots do not affect its cost.
"""

from collections.abc import MutableSet

try:
    from .bfs_tree import IndexedChildren
except ImportError:
    from bfs_tree import IndexedChildren


class LinkedAdjacency(MutableSet):
    """Unique neighbors in insertion order, with expected O(1) edits."""

    __slots__ = ("_children",)

    def __init__(self, values=()):
        self._children = IndexedChildren()
        self.update(values)

    def __len__(self):
        return len(self._children)

    def __contains__(self, vertex):
        return vertex in self._children

    def __iter__(self):
        return iter(self._children)

    def add(self, vertex):
        if vertex not in self._children:
            self._children.append(vertex)

    def discard(self, vertex):
        if vertex in self._children:
            self._children.remove(vertex)

    def remove(self, vertex):
        if vertex not in self._children:
            raise KeyError(vertex)
        self._children.remove(vertex)

    def update(self, *iterables):
        for values in iterables:
            for vertex in values:
                self.add(vertex)

    def copy(self):
        return type(self)(self)

    def __repr__(self):
        return f"{type(self).__name__}({list(self)!r})"


def link_rows(rows):
    """Normalize caller-owned rows once, during certificate initialization."""
    for vertex, neighbors in rows.items():
        if not isinstance(neighbors, LinkedAdjacency):
            rows[vertex] = LinkedAdjacency(neighbors)
    return rows
