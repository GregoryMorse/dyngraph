"""Check exact graph.Tree parent-walk helpers and DFS hybrid control anchors.

Complements source_dfs_d3_binding.py without changing the original audit or
previous source binding. No Python backend execution or test output is used as
a universal proof. The immutable actual source bytes and AST templates bind the
normal read-run semantics proved in SourceDfsTreeWalk/SourceDfsTreeHeapWalk.
"""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import textwrap
from pathlib import Path

from source_dfs_d3_binding import FORMAL, REPO, FROZEN, require, digest

TEMPLATES = {
    "isAncestor": """
def isAncestor(self, x, y):
  while not x is None:
    if x == y: return True
    x = self.pred[x]
  return False
""",
    "lca": """
def lca(self, x, y):
  path = set()
  while not y is None: path.add(y); y = self.pred[y]
  while not x in path and x != self.virtual_root: x = self.pred[x]
  return x
""",
}


def statement(text):
    return ast.parse(textwrap.dedent(text)).body[0]


def matching(actual, expected):
    require(ast.dump(actual, include_attributes=False) == ast.dump(expected, include_attributes=False),
            "Actual source control or parent read differs from the semantic template")


def products():
    trees = {}
    for name, expected in FROZEN.items():
        data = (REPO / name).read_bytes()
        require(hashlib.sha256(data).hexdigest() == expected, f"Frozen input changed: {name}")
        trees[name] = ast.parse(data)
    tree = next(n for n in trees["graph.py"].body if isinstance(n, ast.ClassDef) and n.name == "Tree")
    methods = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    for name, template in TEMPLATES.items():
        matching(methods[name], statement(template))
    insertion = next(n for n in trees["dfs.py"].body
        if isinstance(n, ast.FunctionDef) and n.name == "do_inc_add_edge_dfs")
    hybrid = next(n for n in insertion.body if isinstance(n, ast.FunctionDef) and n.name == "insHybridDFS")
    while_loop = hybrid.body[1]
    require(isinstance(while_loop, ast.While), "Actual hybrid loop changed")
    entry = while_loop.body[2]
    require(isinstance(entry, ast.If), "Actual frame-entry branch changed")
    matching(entry.body[0], statement("visited.add(u)"))
    matching(entry.body[2], statement('f["in_graph_search"] = dfs_tree.isAncestor(u, t)'))
    graph_entry = entry.body[3]
    require(isinstance(graph_entry, ast.If), "Actual graph-search branch changed")
    matching(graph_entry.test, ast.parse('f["in_graph_search"]', mode="eval").body)
    matching(graph_entry.body[0], statement("for x in dfs_tree.succ[u]: dfs_tree.remove_edge(u, x)"))
    matching(graph_entry.orelse[0], statement('f["children"] = list(dfs_tree.succ[u])'))
    dispatch = while_loop.body[-1]
    require(isinstance(dispatch, ast.If), "Actual hybrid child dispatch changed")
    matching(dispatch.test, ast.parse('f["in_graph_search"]', mode="eval").body)
    graph_candidate = dispatch.body[0]
    tree_candidate = dispatch.orelse[0]
    matching(graph_candidate.test, ast.parse(
        "range_overlap(dfs_int[v], ci) and not range_subsetof(ci, dfs_int[v]) and not v in visited",
        mode="eval").body)
    matching(tree_candidate.test, ast.parse(
        "range_overlap(dfs_int[v], ci) and not v in visited", mode="eval").body)
    matching(graph_candidate.body[0], statement("dfs_tree.remove_edge(dfs_tree.pred[v], v)"))
    matching(graph_candidate.body[1], statement("dfs_tree.add_edge(u, v)"))
    matching(insertion.body[-6], statement("r = dfs_tree.lca(x, y)"))
    matching(insertion.body[-4], statement("dfs_tree.remove_edge(dfs_tree.pred[y], y)"))
    matching(insertion.body[-3], statement("dfs_tree.add_edge(x, y)"))
    matching(insertion.body[-1], statement("insHybridDFS(r, y, ts)"))
    facts = {
        "schema_version": 1, "claim_id": "red:inline:dfs_d3", "source_sha256": FROZEN,
        "ancestor_orientation": "Walk parents FROM x, searching FOR y. isAncestor(u,t) tests whether t is an ancestor of u.",
        "terminal_none": "Python None is distinct from the integer virtual-root label 0.",
        "helper_templates": TEMPLATES,
        "helper_ast_sha256": {name: digest(methods[name]) for name in TEMPLATES},
        "tree_method_ast_sha256": {name: digest(methods[name]) for name in
            ["add_edge", "remove_edge", "redepthSubTree", "checkTreeValid"]},
        "insertion_function_ast_sha256": digest(insertion),
        "hybrid_function_ast_sha256": digest(hybrid),
        "checked_control_anchors": {
            "mark_visited_before_guard": entry.body[0].lineno,
            "graph_search_parent_walk": entry.body[2].lineno,
            "clear_actual_mutable_children": graph_entry.body[0].lineno,
            "tree_children_snapshot": graph_entry.orelse[0].lineno,
            "graph_visited_guard": graph_candidate.lineno,
            "tree_visited_guard": tree_candidate.lineno,
            "actual_lca": insertion.body[-6].lineno,
            "initial_remove_target": insertion.body[-4].lineno,
            "initial_attach_target": insertion.body[-3].lineno,
            "hybrid_target_argument": insertion.body[-1].lineno,
        },
        "proved_finite_scope": "Normal source parent-read helper refinement, LCA seek ancestor fact, attached-parent strict old-event rank and false initial hybrid guard. Conditional active-path lemma derives first graph endpoint=y and earlier x from recorded false guards/child-parent reads.",
        "residual_scope": "Derive actual attached heap and active path from the literal stack, current child snapshots and Tree operations; maintain target-parent/incoming-edge frame after first y visit using visited guards. Whole D3 remains partial; no arbitrary output certificate, suffix correctness or physical runtime claim is supplied.",
    }
    return (json.dumps(facts, indent=2) + "\n").encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = FORMAL / "DFS_ADOPTION_SOURCE_BINDING.json"
    data = products()
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, "Source/helper/control provenance manifest differs")
    print("DFS adoption parent-helper and hybrid control source binding passed")


if __name__ == "__main__":
    main()
