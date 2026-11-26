"""Reproduce the repaired TREE back-cross deletion R1 failure.

Run from lnf/formal:
    python evidence/deletion_release_failure.py

The paired Lean witness is LNF/DeletionReleaseReview.lean. This script
executes the unchanged Python caller and offline oracle. It does not prove
a general Python/DFS backend refinement or modify the reported graph.
"""
from pathlib import Path
import hashlib
import json
import sys

from repair_candidate_deletion import (
    ancestor, check_jungle, graph, live, oracle, recount, reverse_intervals,
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def outside_events(intervals, moved):
    return [(vertex, kind) for _, vertex, kind in sorted(
        (time, vertex, kind)
        for vertex, pair in intervals.items() if vertex not in moved
        for kind, time in enumerate(pair))]


def main():
    repo = Path(__file__).resolve().parents[3]
    pred_old = {1: {2}, 2: {1, 5}, 3: {2, 6}, 4: {2}, 5: {2, 3, 4}, 6: {2}}
    pred_new = {v: set(p) for v, p in pred_old.items()}
    pred_new[5].remove(3)
    old_tree = graph.Tree(0, pred_init=[0, 1, 2, 2, 3, 2])
    new_tree = graph.Tree(0, pred_init=[0, 1, 2, 2, 2, 2])
    old_int = {0: (0, 13), 1: (1, 12), 2: (2, 11), 3: (3, 6),
               4: (7, 8), 5: (4, 5), 6: (9, 10)}
    new_int = {0: (0, 13), 1: (1, 12), 2: (2, 11), 3: (5, 6),
               4: (7, 8), 5: (3, 4), 6: (9, 10)}
    moved = {5}
    check_jungle(pred_old, old_tree, old_int)
    check_jungle(pred_new, new_tree, new_int)
    assert old_tree.pred[5] == 3 and 3 in pred_old[5]
    assert {v for v in pred_old if ancestor(old_tree, 5, v)} == moved
    assert all(old_tree.pred[v] == new_tree.pred[v] for v in pred_old if v not in moved)
    assert outside_events(old_int, moved) == outside_events(new_int, moved)
    old_edges = {(a, b) for b, sources in pred_old.items() for a in sources}
    new_edges = {(a, b) for b, sources in pred_new.items() for a in sources}
    assert new_edges == old_edges - {(3, 5)}
    assert new_int[5][1] < new_int[3][0]
    old_reverse = reverse_intervals(old_int)
    new_reverse = reverse_intervals(new_int)
    assert oracle.do_tarjan_is_reducible(pred_old, old_tree, old_int, old_reverse)
    assert oracle.do_tarjan_is_reducible(pred_new, new_tree, new_int, new_reverse)
    old_headers, old_types = oracle.do_tarjan_loops(pred_old, old_tree, old_int, old_reverse)
    oracle_headers, oracle_types = oracle.do_tarjan_loops(pred_new, new_tree, new_int, new_reverse)
    repaired_headers, repaired_types = dict(old_headers), dict(old_types)
    overlay = live._make_overlay(pred_new, new_tree, new_int, repaired_headers)
    demotes = live._rehang_repair(moved, overlay, pred_new, new_tree, new_int,
                                 repaired_headers, repaired_types)
    assert demotes is not None
    live._commit_overlay(overlay, demotes, pred_new, recount(repaired_types),
                         repaired_headers, repaired_types)
    assert repaired_headers[3] == repaired_headers[6] == 1
    assert oracle_headers[3] == oracle_headers[6] == 0
    caller_headers, caller_types = dict(old_headers), dict(old_types)
    counts = recount(caller_types)
    caller_return = live.do_dec_reducible_tarjan_lnf(
        3, 5, False, pred_new, new_tree, new_int, counts, caller_headers,
        caller_types, moved=moved)
    mismatches = {v: [caller_headers[v], oracle_headers[v]]
                  for v in caller_headers if caller_headers[v] != oracle_headers[v]}
    assert mismatches == {6: [1, 0]}
    assert caller_types == oracle_types and counts == recount(oracle_types)
    inputs = ["graph.py", "lnf/lnf_red.py", "lnf/lnf_offline.py",
              "lnf/formal/evidence/repair_candidate_deletion.py",
              "lnf_paper/reducibleloopnestingforest.tex"]
    evidence = {
        "scope": "Unchanged Python source execution and offline oracle; paired kernel witness checks finite contract, accepted computations, actual repair, literal selection and total Lean continuation. General Python/backend refinement remains open.",
        "lean_module": "LNF.DeletionReleaseReview",
        "lean_counterexample": "LNF.DeletionReleaseReview.deletionCounterexample",
        "lean_actual_execution": "LNF.DeletionReleaseReview.actualContinuationExecuted",
        "lean_final_failure": "LNF.DeletionReleaseReview.completedNotForestExact",
        "source_sha256": {name: sha(repo / name) for name in inputs},
        "names": {1: "outer h", 2: "inner k", 3: "deleted TREE source a",
                  4: "surviving predecessor z", 5: "moved root y", 6: "stale predecessor b"},
        "old_valid_dfs": True, "current_valid_dfs": True,
        "old_reducible": True, "current_reducible": True,
        "outside_moved_parents_preserved": True,
        "outside_moved_event_order_preserved": True,
        "old_target_subtree_equals_moved": True,
        "deleted_edge": [3, 5], "old_class": "TREE", "wasForward": False,
        "moved": sorted(moved), "literal_backcross": True,
        "old_pred": {v: sorted(p) for v, p in pred_old.items()},
        "current_pred": {v: sorted(p) for v, p in pred_new.items()},
        "old_tree": old_tree.pred, "current_tree": new_tree.pred,
        "old_intervals": old_int, "current_intervals": new_int,
        "outside_event_word": outside_events(new_int, moved),
        "old_headers": old_headers, "repair_headers": repaired_headers,
        "oracle_headers": oracle_headers, "caller_headers": caller_headers,
        "old_types": old_types, "repair_types": repaired_types,
        "oracle_types": oracle_types, "caller_types": caller_types,
        "caller_counts": counts, "oracle_counts": recount(oracle_types),
        "repair_demotions": demotes, "caller_return": caller_return,
        "header_mismatches": mismatches,
        "finding": "Repair lifts a=3 and b=6 to h=1. Literal back-cross selection chooses k=2, pending [a]. Sweeps visit y,z at k then k at h; residual a is released to NONE. The predecessor b is headed at h, so the literal release guard headed-at-k skips it. Final R1 fails despite both graphs being reducible, old exact state, successful repair, and D1-D2. D3 is inapplicable to this TREE deletion.",
    }
    sys.stdout.reconfigure(encoding="utf-8")
    print(json.dumps(evidence, indent=2))


if __name__ == "__main__":
    main()
