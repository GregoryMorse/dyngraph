"""Bind guarded Tree mutation cores and every optional field-write footprint.

Checks frozen actual source ASTs, preserving earlier binding scripts and the
original audit. No backend execution, unchecked result certificate or checker
replacement is used. Normal method write footprints include every guarded
parent/list mutation and all optional integer depth writes; validation is readonly.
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

TEMPLATES = {
    "add_edge": """
def add_edge(self, x, y, delay_redepth=False):
  if self.pred[y] != self.virtual_root: raise ValueError
  if x == self.virtual_root:
    self.root_succ.append(y)
    return
  self.succ[self.virtual_root].remove(y)
  self.succ[x].append(y); self.pred[y] = x
  if self.use_depth and not delay_redepth: self.level[y] = self.level[x] + 1; self.redepthSubTree(y)
  if self.check_validity: self.checkTreeValid()
""",
    "remove_edge": """
def remove_edge(self, x, y, delay_redepth=False):
  if not y in self.succ[x]: raise ValueError
  if x == self.virtual_root:
    if y in self.root_succ: self.root_succ.remove(y)
  else:
    self.succ[self.virtual_root].append(y); self.succ[x].remove(y); self.pred[y] = self.virtual_root
  if self.use_depth and not delay_redepth: self.level[y] = self.level[self.virtual_root] + 1; self.redepthSubTree(y)
  if self.check_validity: self.checkTreeValid()
""",
    "redepthSubTree": """
def redepthSubTree(self, x):
  redepth = [x]
  while len(redepth) != 0:
    x = redepth.pop()
    for y in self.succ[x]:
      self.level[y] = self.level[x] + 1
      redepth.append(y)
""",
    "checkTreeValid": """
def checkTreeValid(self):
  for x in self.root_succ:
    if not x in self.succ[self.virtual_root]: raise ValueError("Bad Virtual Root", self.root_succ, self.succ[self.virtual_root])
  visit = [self.virtual_root]
  l = 0
  while len(visit) != 0:
    x = visit.pop(); l += 1
    for y in self.succ[x]:
      if self.pred[y] != x: raise ValueError("Bad Predecessor", x, y)
      if self.use_depth and self.level[y] != self.level[x] + 1: raise ValueError("Bad Level", x, y)
    visit.extend(self.succ[x])
  if len(self.succ) != l: raise ValueError("Bad Successors", self.succ, l)
""",
}


def ast_equal(left, right):
    require(ast.dump(left, include_attributes=False) == ast.dump(right, include_attributes=False),
            "Tree source differs from complete mutation/validation semantic template")


def field_subscript(node):
    if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Attribute) \
            and isinstance(node.value.value, ast.Name) and node.value.value.id == "self":
        return node.value.attr
    return None


def products():
    trees = {}
    for name, expected in FROZEN.items():
        data = (REPO / name).read_bytes()
        require(hashlib.sha256(data).hexdigest() == expected, f"Frozen input changed: {name}")
        trees[name] = ast.parse(data)
    tree = next(n for n in trees["graph.py"].body if isinstance(n, ast.ClassDef) and n.name == "Tree")
    methods = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    for name, template in TEMPLATES.items():
        ast_equal(methods[name], ast.parse(textwrap.dedent(template)).body[0])
    stores = {}
    for name in TEMPLATES:
        stores[name] = [{"field": field_subscript(n), "line": n.lineno}
            for n in ast.walk(methods[name]) if isinstance(n, ast.Subscript)
            and isinstance(n.ctx, ast.Store) and field_subscript(n) is not None]
    require([v["field"] for v in stores["redepthSubTree"]] == ["level"], "Unexpected depth field store")
    require(not stores["checkTreeValid"], "Validation performs a field store")
    for name in ["add_edge", "remove_edge"]:
        require(sorted(v["field"] for v in stores[name]) == ["level", "pred"], "Unexpected core field store")
    insertion = next(n for n in trees["dfs.py"].body
        if isinstance(n, ast.FunctionDef) and n.name == "do_inc_add_edge_dfs")
    ast_equal(insertion.body[-4], ast.parse("dfs_tree.remove_edge(dfs_tree.pred[y], y)").body[0])
    ast_equal(insertion.body[-3], ast.parse("dfs_tree.add_edge(x, y)").body[0])
    return (json.dumps({
        "schema_version": 1, "claim_id": "red:inline:dfs_d3", "source_sha256": FROZEN,
        "full_method_templates": TEMPLATES,
        "method_ast_sha256": {name: digest(methods[name]) for name in TEMPLATES},
        "self_dictionary_field_stores": stores,
        "actual_initial_remove_line": insertion.body[-4].lineno,
        "actual_initial_add_line": insertion.body[-3].lineno,
        "read_guards_preserved": ["remove membership before writes", "add parent equals virtual root", "both virtual-root branches", "optional use_depth and not delay_redepth", "optional check_validity", "all readonly validation guards"],
        "source_semantics": "Builtin integer keys/labels and ordinary dictionary/list operations. append constructs the appended list; remove checks membership and erases the first equal value; dictionaries retain key order. Core read caching is justified by ordinary dictionary/Tree object types and no attribute writes.",
        "optional_write_footprint": "Depth suffix writes only integers through the current Tree.level dictionary; fresh local worklist actions and checkTreeValid are readonly on backend fields. TreeLevelWriteRun is a stronger arbitrary-finite-write footprint, not an assumption of correct depth or validation output.",
        "finite_kernel_result": "The SAME guarded remove/add core heaps and optional depth write footprints construct attachedSourceParent representation and the initial false hybrid parent-walk guard; no desired after-state is supplied.",
        "residual_scope": "Complete mutable-stack and visited refinement, actual child-list ownership/snapshot representation, first-graph path extraction, later target/incoming-list preservation, whole D3 integration and total/exception caller correctness remain separate unproved clauses. No physical runtime or whole D3 completion is asserted.",
    }, indent=2) + "\n").encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = FORMAL / "DFS_TREE_WRITES_SOURCE_BINDING.json"
    data = products()
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, "Tree write-footprint provenance differs")
    print("DFS guarded Tree core/depth/validation source binding passed")


if __name__ == "__main__":
    main()
