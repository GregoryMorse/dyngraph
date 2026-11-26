"""Set semantics, linked traversal and maintainer integration regressions."""
import json
import random

from adjacency import LinkedAdjacency, link_rows
from bfs_dec import _init_state, _apply_removal, _validate_state
from bfs_inc import _apply_addition


class NoDictionaryTraversal(dict):
    def __iter__(self):
        raise AssertionError("adjacency iteration scanned the dictionary")

    def keys(self):
        raise AssertionError("adjacency iteration scanned dictionary keys")

    def values(self):
        raise AssertionError("adjacency iteration scanned dictionary values")

    def items(self):
        raise AssertionError("adjacency iteration scanned dictionary items")


def test_set_semantics():
    row, expected = LinkedAdjacency(), set()
    rng = random.Random(71821)
    for _ in range(10000):
        vertex = rng.randrange(100)
        if rng.randrange(2):
            row.add(vertex)
            expected.add(vertex)
        else:
            row.discard(vertex)
            expected.discard(vertex)
        assert row == expected and len(row) == len(expected)
        assert set(row) == expected
    assert row.copy() == expected
    assert row & {1, 2, 3} == expected & {1, 2, 3}
    assert {1, 2, 3} & row == {1, 2, 3} & expected
    assert row | {101} == expected | {101}
    try:
        row.remove(101)
    except KeyError:
        pass
    else:
        raise AssertionError("missing removal must raise KeyError")


def test_deleted_slots():
    row = LinkedAdjacency(range(40000))
    removed = list(row._children._nodes.values())[:-1]
    for vertex in range(39999):
        row.remove(vertex)
    assert all(node.nextval is None and node.prevval is None for node in removed)
    row._children._nodes = NoDictionaryTraversal(row._children._nodes)
    assert list(row) == [39999]
    row.add(2)
    assert list(row) == [39999, 2]
    row.remove(39999)
    row.remove(2)
    assert list(row) == [] and row._children._seq.headval is None


def test_initialization_and_updates():
    state = _init_state({1: {2}, 2: set(), 3: set()})
    succ, pred, *_ = state
    assert all(isinstance(row, LinkedAdjacency) for rows in (succ, pred) for row in rows.values())
    identities = {v: id(row) for v, row in succ.items()}
    assert link_rows(succ) is succ
    assert identities == {v: id(row) for v, row in succ.items()}
    for x, y in [(2, 4), (4, 5), (1, 3), (5, 3)]:
        _apply_addition(*state, x, y)
        _validate_state(*state, ctx=("linked addition", x, y))
    for x, y in [(2, 4), (1, 3), (5, 3), (4, 5)]:
        _apply_removal(*state, x, y)
        _validate_state(*state, ctx=("linked deletion", x, y))
    assert all(isinstance(row, LinkedAdjacency) for rows in (succ, pred) for row in rows.values())


if __name__ == "__main__":
    test_set_semantics()
    test_deleted_slots()
    test_initialization_and_updates()
    print(json.dumps({"status": "passed", "set_edits": 10000,
                      "historical_degree": 40000, "final_degree_before_reinsertion": 1,
                      "dictionary_traversal_forbidden": True,
                      "new_vertex_and_update_integration": True}))
