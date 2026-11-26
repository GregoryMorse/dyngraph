"""Review the proposed TREE-repair common-header selector.

Run from lnf/formal:
    python evidence/deletion_common_policy.py

The authoritative Python module is never changed or monkey-patched. A copy
of its deletion function changes exactly one selector condition: a repaired
TREE deletion bypasses the first-physical-ancestor branch and uses the
existing common-header branches. All sweep/release code is unchanged.
The finite Lean counterpart is LNF/DeletionSelectionReview.lean. Neither
this example nor the fixed-DFS graph-family census proves general correctness.
"""
import ast
import copy
import hashlib
import json
from pathlib import Path
import sys

from repair_candidate_deletion import (
    ancestor, check_jungle, graph, live, oracle, recount, reverse_intervals,
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def candidate_function(path):
    module = ast.parse(path.read_text(encoding="utf-8"))
    original = next(node for node in module.body
                    if isinstance(node, ast.FunctionDef)
                    and node.name == "do_dec_reducible_tarjan_lnf")
    candidate = copy.deepcopy(original)
    selectors = [node for node in ast.walk(candidate)
                 if isinstance(node, ast.If)
                 and isinstance(node.test, ast.Call)
                 and isinstance(node.test.func, ast.Attribute)
                 and node.test.func.attr == "do_isBackCrossEdge"]
    assert len(selectors) == 1
    old_guard = ast.unparse(selectors[0].test)
    selectors[0].test = ast.BoolOp(op=ast.And(), values=[
        ast.Compare(left=ast.Name(id="moved", ctx=ast.Load()),
                    ops=[ast.Is()], comparators=[ast.Constant(value=None)]),
        selectors[0].test])
    new_guard = ast.unparse(selectors[0].test)
    candidate.name = "review_candidate_delete"
    assert not candidate.decorator_list
    namespace = dict(vars(live))
    changed_module = ast.fix_missing_locations(ast.Module(body=[candidate], type_ignores=[]))
    exec(compile(changed_module, "<review candidate TREE-repair selector>", "exec"), namespace)
    return namespace[candidate.name], old_guard, new_guard


def edge_allowed(tree, intervals, source, target):
    return (ancestor(tree, source, target) or ancestor(tree, target, source)
            or intervals[target][1] < intervals[source][0])


def execute(function, pred, tree, intervals, headers, types):
    result_headers, result_types = dict(headers), dict(types)
    counts = recount(result_types)
    try:
        function(3, 5, False, pred, tree, intervals, counts,
                 result_headers, result_types, moved={5})
        failure = None
    except ValueError as exc:
        failure = str(exc)
    return result_headers, result_types, counts, failure


def main():
    repo = Path(__file__).resolve().parents[3]
    formal = repo / "lnf/formal"
    data = json.loads((formal / "evidence/deletion_release_failure.json").read_text(encoding="utf-8"))
    source_path = repo / "lnf/lnf_red.py"
    inputs = ["graph.py", "lnf/lnf_red.py", "lnf/lnf_offline.py",
              "lnf/formal/evidence/repair_candidate_deletion.py",
              "lnf/formal/evidence/deletion_release_failure.json",
              "lnf_paper/reducibleloopnestingforest.tex"]
    hashes = {name: sha(repo / name) for name in inputs}
    candidate, old_guard, new_guard = candidate_function(source_path)
    old_tree = graph.Tree(0, pred_init=[data["old_tree"][str(i)] for i in range(1, 7)])
    current_tree = graph.Tree(0, pred_init=[data["current_tree"][str(i)] for i in range(1, 7)])
    old_int = {int(v): tuple(pair) for v, pair in data["old_intervals"].items()}
    current_int = {int(v): tuple(pair) for v, pair in data["current_intervals"].items()}
    old_pred = {int(v): set(pred) for v, pred in data["old_pred"].items()}
    current_pred = {int(v): set(pred) for v, pred in data["current_pred"].items()}
    check_jungle(old_pred, old_tree, old_int)
    check_jungle(current_pred, current_tree, current_int)
    old_reverse = reverse_intervals(old_int)
    current_reverse = reverse_intervals(current_int)
    old_headers = {int(v): h for v, h in data["old_headers"].items()}
    old_types = {int(v): t for v, t in data["old_types"].items()}
    oracle_headers = {int(v): h for v, h in data["oracle_headers"].items()}
    oracle_types = {int(v): t for v, t in data["oracle_types"].items()}
    corrected_headers, corrected_types, corrected_counts, rejected = execute(
        candidate, current_pred, current_tree, current_int, old_headers, old_types)
    assert rejected is None
    assert corrected_headers == oracle_headers and corrected_types == oracle_types
    assert corrected_counts == recount(oracle_types)
    mandatory = {(source, target) for target, pred in old_pred.items() for source in pred}
    optional = sorted((source, target) for source in range(1, 7) for target in range(1, 7)
                      if source != target and (source, target) not in mandatory
                      and edge_allowed(old_tree, old_int, source, target)
                      and edge_allowed(current_tree, current_int, source, target))
    assert len(mandatory) == 10 and len(optional) == 14
    valid_cases = 0
    old_rejections = current_rejections = 0
    original_failures = candidate_failures = 0
    original_samples, candidate_samples = [], []
    for mask in range(1 << len(optional)):
        extra = [edge for index, edge in enumerate(optional) if mask & (1 << index)]
        graph_old = {v: set(pred) for v, pred in old_pred.items()}
        graph_current = {v: set(pred) for v, pred in current_pred.items()}
        for source, target in extra:
            graph_old[target].add(source)
            graph_current[target].add(source)
        if not oracle.do_tarjan_is_reducible(graph_old, old_tree, old_int, old_reverse):
            old_rejections += 1
            continue
        if not oracle.do_tarjan_is_reducible(graph_current, current_tree, current_int, current_reverse):
            current_rejections += 1
            continue
        valid_cases += 1
        headers, types = oracle.do_tarjan_loops(graph_old, old_tree, old_int, old_reverse)
        expected_headers, expected_types = oracle.do_tarjan_loops(graph_current, current_tree, current_int, current_reverse)
        expected_counts = recount(expected_types)
        for label, function in [("original", live.do_dec_reducible_tarjan_lnf), ("candidate", candidate)]:
            actual_headers, actual_types, counts, error = execute(
                function, graph_current, current_tree, current_int, headers, types)
            if error is not None or actual_headers != expected_headers or actual_types != expected_types or counts != expected_counts:
                sample = {"mask": mask, "extra_edges": extra, "error": error,
                          "header_mismatches": {v: [actual_headers[v], expected_headers[v]]
                                                for v in actual_headers if actual_headers[v] != expected_headers[v]},
                          "types_match": actual_types == expected_types,
                          "counts_match": counts == expected_counts}
                if label == "original":
                    original_failures += 1
                    if len(original_samples) < 5: original_samples.append(sample)
                else:
                    candidate_failures += 1
                    if len(candidate_samples) < 5: candidate_samples.append(sample)
    assert valid_cases + old_rejections + current_rejections == 1 << len(optional)
    for name, expected in hashes.items(): assert sha(repo / name) == expected, name
    evidence = {
        "scope": "Unadopted selector correction. Unchanged source function copied through AST with exactly one selector condition change; complete fixed-DFS superset census is finite testing, not general Lean or Python/backend refinement.",
        "source_sha256": hashes,
        "original_selector_guard": old_guard,
        "candidate_selector_guard": new_guard,
        "candidate_policy": "After a reported TREE repair and literal back-cross classification, use the existing nearest-common-header dispatch; retain the original selector otherwise. All earlier guards, sweep and release code are identical.",
        "lean_generic_module": "LNF.Reducible.DeletionRepairCommon",
        "lean_finite_module": "LNF.DeletionSelectionReview",
        "lean_finite_success": "LNF.DeletionSelectionReview.candidateResolvesCounterexample",
        "counterexample_corrected_headers": corrected_headers,
        "counterexample_oracle_headers": oracle_headers,
        "counterexample_corrected_types": corrected_types,
        "counterexample_corrected_counts": corrected_counts,
        "original_inputs_unchanged": True,
        "graph_family": "All supersets of the ten mandatory nonself old edges by fourteen additional nonself edges valid in both fixed six-vertex DFS configurations; delete only 3->5. Moved={5}, all outside parents and event order remain unchanged; filter to old and current Tarjan-reducible graphs. No self-edge variants, other DFS jungles or other deletions are claimed.",
        "mandatory_old_edges": sorted(mandatory), "optional_edges": optional,
        "examined_graphs": 1 << len(optional), "valid_reducible_pairs": valid_cases,
        "old_nonreducible": old_rejections, "current_nonreducible": current_rejections,
        "original_failures": original_failures, "candidate_failures": candidate_failures,
        "original_failure_samples": original_samples,
        "candidate_failure_samples": candidate_samples,
    }
    sys.stdout.reconfigure(encoding="utf-8")
    print(json.dumps(evidence, indent=2))
    if candidate_failures:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
