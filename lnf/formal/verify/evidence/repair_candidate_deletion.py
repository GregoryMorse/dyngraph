"""Repair-only candidate equality review; this is source-execution evidence.

Run from lnf/formal with:
    python evidence/repair_candidate_deletion.py

A five-vertex valid DFS deletion reattaches y below z. Repair retains a in
candidate h's family; the deletion caller then releases a and matches the
full offline oracle. A Lean kernel witness and concrete DFS refinement are
still required before this evidence settles the manuscript claim.
"""
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import graph
import lnf_offline as oracle
import lnf_red as live


def ancestor(tree, a, b):
    seen = set()
    while b is not None:
        assert b not in seen, "parent cycle"
        seen.add(b)
        if a == b:
            return True
        b = tree.pred[b]
    return False


def interval_ancestor(intervals, a, b):
    return intervals[a][0] <= intervals[b][0] and intervals[b][1] <= intervals[a][1]


def check_jungle(pred, tree, intervals):
    vertices = set(pred)
    nodes = vertices | {0}
    assert set(intervals) == nodes
    events = [x for pair in intervals.values() for x in pair]
    assert len(set(events)) == len(events)
    for v in nodes:
        assert intervals[v][0] < intervals[v][1]
        for w in nodes:
            assert ancestor(tree, v, w) == interval_ancestor(intervals, v, w)
            assert (interval_ancestor(intervals, v, w) or interval_ancestor(intervals, w, v)
                    or intervals[v][1] < intervals[w][0] or intervals[w][1] < intervals[v][0])
    for v in vertices:
        p = tree.pred[v]
        assert p is not None and ancestor(tree, 0, v)
        assert intervals[p][0] < intervals[v][0]
        if p != 0:
            assert p in pred[v]
        for source in pred[v]:
            assert (ancestor(tree, source, v) or ancestor(tree, v, source)
                    or intervals[v][1] < intervals[source][0])


def reverse_intervals(intervals):
    return dict(sorted((index, v) for v, pair in intervals.items() for index in pair))


def recount(types):
    return [sum(t == live.SELF for v, t in types.items() if v),
            sum(t == live.REDUCIBLE for v, t in types.items() if v)]


def main():
    pred_old = {1: {2}, 2: {1, 5}, 3: {2}, 4: {2}, 5: {3, 4}}
    pred_new = {v: set(p) for v, p in pred_old.items()}
    pred_new[5].remove(3)
    old_tree = graph.Tree(0, pred_init=[0, 1, 2, 2, 3])
    new_tree = graph.Tree(0, pred_init=[0, 1, 2, 2, 4])
    old_int = {0: (0, 11), 1: (1, 10), 2: (2, 9), 3: (3, 6), 4: (7, 8), 5: (4, 5)}
    new_int = {0: (0, 11), 1: (1, 10), 2: (2, 9), 3: (3, 4), 4: (5, 8), 5: (6, 7)}
    check_jungle(pred_old, old_tree, old_int)
    check_jungle(pred_new, new_tree, new_int)
    assert {v for v in pred_old if ancestor(old_tree, 5, v)} == {5}
    assert all(old_tree.pred[v] == new_tree.pred[v] for v in pred_old if v != 5)
    old_edges = {(a, b) for b, sources in pred_old.items() for a in sources}
    new_edges = {(a, b) for b, sources in pred_new.items() for a in sources}
    assert new_edges == old_edges - {(3, 5)}
    old_reverse = reverse_intervals(old_int)
    new_reverse = reverse_intervals(new_int)
    assert oracle.do_tarjan_is_reducible(pred_old, old_tree, old_int, old_reverse)
    assert oracle.do_tarjan_is_reducible(pred_new, new_tree, new_int, new_reverse)
    old_headers, old_types = oracle.do_tarjan_loops(pred_old, old_tree, old_int, old_reverse)
    oracle_headers, oracle_types = oracle.do_tarjan_loops(pred_new, new_tree, new_int, new_reverse)
    headers, types = dict(old_headers), dict(old_types)
    overlay = list(live._make_overlay(pred_new, new_tree, new_int, headers))
    queries = []
    original_query = overlay[3]

    def logged_query(vertex, head):
        queries.append([vertex, head])
        return original_query(vertex, head)

    overlay[3] = logged_query
    demotes = live._rehang_repair({5}, overlay, pred_new, new_tree, new_int, headers, types)
    assert demotes is not None
    live._commit_overlay(overlay, demotes, pred_new, recount(types), headers, types)
    assert headers[3] == 1 and oracle_headers[3] == 0
    assert any(head == 1 for vertex, head in queries)
    caller_headers, caller_types = dict(old_headers), dict(old_types)
    counts = recount(caller_types)
    live.do_dec_reducible_tarjan_lnf(3, 5, False, pred_new, new_tree, new_int,
                                   counts, caller_headers, caller_types, moved={5})
    assert caller_headers == oracle_headers and caller_types == oracle_types
    assert counts == recount(caller_types)
    evidence = {
        "scope": "Python source execution, finite interval/parent/edge checks and independent offline oracle; pending Lean kernel witness and concrete DFS binding",
        "names": {1: "outer h", 2: "inner k", 3: "deleted-tree-edge source a", 4: "reattachment source z", 5: "moved root y"},
        "deleted_edge": [3, 5], "moved": [5], "affected": [2], "candidates": [5, 2, 4, 2, 1],
        "old_pred": {v: sorted(p) for v, p in pred_old.items()},
        "new_pred": {v: sorted(p) for v, p in pred_new.items()},
        "old_tree": old_tree.pred, "new_tree": new_tree.pred,
        "old_intervals": old_int, "new_intervals": new_int,
        "old_headers": old_headers, "old_types": old_types,
        "repair_headers": headers, "repair_types": types,
        "oracle_headers": oracle_headers, "oracle_types": oracle_types,
        "caller_headers": caller_headers, "caller_types": caller_types,
        "overlay_heads": overlay[0], "records": [[h, sorted(body)] for h, body in overlay[1]],
        "demotes": demotes, "queries": queries,
        "finding": "Repair-only candidate h=1 retains a=3. The current full oracle excludes a, and the deletion caller releases it. Review lem:repair(b)'s candidate-exactness scope; per-operation final-state checks cannot prove that intermediate claim.",
    }
    sys.stdout.reconfigure(encoding="utf-8")
    print(json.dumps(evidence, indent=2))


if __name__ == "__main__":
    main()
