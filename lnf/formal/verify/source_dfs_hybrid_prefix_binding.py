"""Bind the entire active insertion hybrid to its exact stack/control template.

The Lean prefix theorem covers the literal tree-search data-role operations
before the first true graph-search guard. Full heap/owned-buffer and later graph
branch refinement remain explicit separate dependencies; this checker does not
turn the conditional source model into a whole D3 completion claim.
"""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import textwrap

from source_dfs_d3_binding import FORMAL, REPO, FROZEN, require, digest

HYBRID_TEMPLATE = '''
def insHybridDFS(u, t, ts):
  stack = [{"u": u, "children": None, "idx": 0, "in_graph_search": False}]
  while len(stack) != 0:
    f = stack[-1]
    u = f["u"]
    if f["children"] is None:
      visited.add(u)
      if dfs_int[u][0] >= dfs_int[t][0]:
        dfs_int[u][0] = ts; dfs_revint[ts] = u; ts += 1
      f["in_graph_search"] = dfs_tree.isAncestor(u, t)
      if f["in_graph_search"]:
        for x in dfs_tree.succ[u]: dfs_tree.remove_edge(u, x)
        f["children"] = list(succ[u]) if u != dfs_tree.virtual_root else [dfs_revint[w] for w in dfs_revint if w == dfs_int[dfs_revint[w]][0]]
      else:
        f["children"] = list(dfs_tree.succ[u])
    if f["idx"] >= len(f["children"]):
      if dfs_int[u][1] <= ci[1]:
        dfs_int[u][1] = ts; dfs_revint[ts] = u; ts += 1
      stack.pop()
      continue
    v = f["children"][f["idx"]]; f["idx"] += 1
    if f["in_graph_search"]:
      if range_overlap(dfs_int[v], ci) and not range_subsetof(ci, dfs_int[v]) and not v in visited:
        dfs_tree.remove_edge(dfs_tree.pred[v], v)
        dfs_tree.add_edge(u, v)
        ci[1] = max(ci[1], dfs_int[v][1])
        stack.append({"u": v, "children": None, "idx": 0, "in_graph_search": False})
    else:
      if range_overlap(dfs_int[v], ci) and not v in visited:
        stack.append({"u": v, "children": None, "idx": 0, "in_graph_search": False})
'''


def products():
    for path, expected in FROZEN.items():
        require(hashlib.sha256((REPO / path).read_bytes()).hexdigest() == expected,
                f"Frozen input changed: {path}")
    module = ast.parse((REPO / "dfs.py").read_bytes())
    insertion = next(n for n in module.body if isinstance(n, ast.FunctionDef) and n.name == "do_inc_add_edge_dfs")
    hybrid = next(n for n in insertion.body if isinstance(n, ast.FunctionDef) and n.name == "insHybridDFS")
    expected = ast.parse(textwrap.dedent(HYBRID_TEMPLATE)).body[0]
    require(ast.dump(hybrid, include_attributes=False) == ast.dump(expected, include_attributes=False),
            "Actual complete hybrid differs from literal frame/control template")
    loop = hybrid.body[1]
    entry = loop.body[2]
    finish = loop.body[3]
    return (json.dumps({
        "schema_version": 1, "claim_id": "red:inline:dfs_d3", "source_sha256": FROZEN,
        "complete_hybrid_ast_sha256": digest(hybrid), "complete_template": HYBRID_TEMPLATE,
        "lines": [hybrid.lineno, hybrid.end_lineno],
        "prefix_rules": {
            "initialize": {"line": hybrid.body[0].lineno, "effect": "one fresh pending frame u/None/0/False and the already-created empty visited set"},
            "enter_tree": {"line": entry.lineno, "effect": "mark visited; conditional entry/reverse timestamp and increment; actual false ancestor guard; copy current Tree children; graph=False"},
            "finish": {"line": finish.lineno, "effect": "idx>=len; conditional exit/reverse timestamp and increment; pop then continue"},
            "advance": {"line": loop.body[4].lineno, "effect": "read child at current idx then increment idx in the SAME frame"},
            "tree_push_or_skip": {"line": loop.body[-1].orelse[0].lineno, "effect": "literal overlap and not-visited guard; push a fresh pending child or retain only the advanced parent"},
        },
        "stack_representation": "Lean head is Python stack[-1]; remaining frames reverse lower Python stack order. None and Some [] remain distinct. Mutable frame fields are represented by their literal record effects; visited list represents set membership only.",
        "kernel_result": "Every finite tree-search prefix from the actual-shaped initial record derives stack ancestry, exact child snapshots, false guards and earlier visited nodes. First true guard extracts FirstGraphPathRun as an output, yielding node=y and earlier visited x without a supplied path certificate.",
        "ordinary_input": "Current tree child-parent representation; actual helper read-run semantics; current timestamp data roles. Concrete heap ownership and preservation of this view through timestamp writes are still to be coupled.",
        "residual_scope": "Concrete private dictionary/list/fresh-storage representation, actual shared-heap child/interval/level roles and ownership through initial Tree calls and timestamps, actual LCA heap seek, later graph clear/adopt target/incoming-list invariant and complete normal suffix/D3 integration. No full D3, physical runtime or post-jungle validity claim.",
    }, indent=2) + "\n").encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = FORMAL / "DFS_HYBRID_PREFIX_SOURCE_BINDING.json"
    data = products()
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, "Hybrid prefix provenance differs")
    print("DFS complete active hybrid stack/control AST binding passed")


if __name__ == "__main__":
    main()
