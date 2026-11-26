"""Extract/check the exact finite DFS early-return programs; never run the backend.

This source binding is separate from, and does not replace or alter, the original
checker. --write produces the canonical Lean input and provenance manifest;
--check (the default) compares both against the frozen actual Python ASTs.
"""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
from pathlib import Path

from lnf_formal_layout import formal_root
FORMAL = formal_root()
REPO = FORMAL.parent.parent
FROZEN = {
    "dfs.py": "46d6bb1f3fef0bac00701691f464bab92729156d3c08ca32b91e1d498f5c2f4c",
    "graph.py": "d619d7c2602c88341bcafcc5e6fd78ddb4f3cf53b4cc83448fb70bf2e732cebd",
}


def require(condition, description):
    if not condition:
        raise ValueError(description)


def quoted(value):
    return json.dumps(value, ensure_ascii=False)


def digest(node):
    return hashlib.sha256(ast.dump(node, include_attributes=False).encode()).hexdigest()


def expression(node):
    if isinstance(node, ast.Name):
        return f"(.variable {quoted(node.id)})"
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return f"(.integer {node.value})"
    if isinstance(node, ast.Attribute):
        return f"(.attribute {expression(node.value)} {quoted(node.attr)})"
    if isinstance(node, ast.Subscript):
        return f"(.subscript {expression(node.value)} {expression(node.slice)})"
    raise ValueError(f"Expression outside the finite read-only grammar: {ast.dump(node)}")


def guard(node):
    require(isinstance(node, ast.Compare) and len(node.ops) == 1
            and len(node.comparators) == 1, "Expected one comparison")
    comparison = {ast.Gt: "greater", ast.NotEq: "unequal", ast.Lt: "less"}.get(type(node.ops[0]))
    require(comparison is not None, "Comparison outside the finite grammar")
    return "{ comparison := ." + comparison + ", left := " + expression(node.left) \
        + ", right := " + expression(node.comparators[0]) + " }"


def plain_header(function):
    args = function.args
    require(not function.decorator_list and not function.returns and not function.type_comment
            and not args.defaults and not args.kw_defaults and not args.kwonlyargs
            and not args.posonlyargs and not args.vararg and not args.kwarg
            and all(a.annotation is None for a in args.args),
            "A local definition header could evaluate an expression")


def prefix(function, parameters, helpers):
    plain_header(function)
    require([a.arg for a in function.args.args] == parameters, "Actual parameter list differs")
    statements = function.body
    first = statements[0]
    require(isinstance(first, ast.Assign) and len(first.targets) == 1
            and isinstance(first.targets[0], ast.Name) and first.targets[0].id == "visited"
            and isinstance(first.value, ast.Call) and isinstance(first.value.func, ast.Name)
            and first.value.func.id == "set" and not first.value.args and not first.value.keywords,
            "Expected exactly visited = set()")
    declarations = statements[1:1 + len(helpers)]
    require(all(isinstance(f, ast.FunctionDef) for f in declarations)
            and [f.name for f in declarations] == helpers, "Local declaration prefix differs")
    for declaration in declarations:
        plain_header(declaration)
    branch = statements[1 + len(helpers)]
    require(isinstance(branch, ast.If) and not branch.orelse and len(branch.body) == 1
            and isinstance(branch.body[0], ast.Return) and branch.body[0].value is None,
            "Expected the exact bare-return guard")
    prelude = [f".emptySet {quoted('visited')}"] + [f".defineFunction {quoted(n)}" for n in helpers]
    translated = "{ prelude := [" + ", ".join(prelude) + "]\n" \
        + "    returnGuard := " + guard(branch.test) + "\n" \
        + "    suffixSourceName := " + quoted(function.name) + " }"
    provenance = {
        "function": function.name, "parameters": parameters,
        "function_lines": [function.lineno, function.end_lineno],
        "guard_line": branch.lineno, "guard_ast": ast.dump(branch.test, include_attributes=False),
        "full_function_ast_sha256": digest(function),
        "prefix_statement_ast_sha256": [digest(s) for s in statements[:2 + len(helpers)]],
        "deferred_local_bodies": [{"name": f.name, "ast_sha256": digest(f)} for f in declarations],
        "excluded_mutating_suffix_ast_sha256": [digest(s) for s in statements[2 + len(helpers):]],
        "lean_program": translated,
    }
    return translated, provenance


def products():
    sources = {}
    for path, expected in FROZEN.items():
        data = (REPO / path).read_bytes()
        require(hashlib.sha256(data).hexdigest() == expected, f"Frozen input changed: {path}")
        sources[path] = ast.parse(data, filename=path)
    functions = {n.name: n for n in sources["dfs.py"].body if isinstance(n, ast.FunctionDef)}
    inc, inc_provenance = prefix(functions["do_inc_add_edge_dfs"],
        ["succ", "dfs_tree", "dfs_int", "dfs_revint", "x", "y"],
        ["insHybridDFSRecursive", "insHybridDFS"])
    dec, dec_provenance = prefix(functions["do_dec_remove_edge_dfs"],
        ["succ", "pred", "dfs_tree", "dfs_int", "dfs_revint", "x", "y"],
        ["delHybridDFSRecursive", "delHybridDFS", "locateNextTrigger"])
    classifier = functions["do_isForwardCrossEdge"]
    plain_header(classifier)
    require([a.arg for a in classifier.args.args] == ["dfs_int", "x", "y"]
            and len(classifier.body) == 1 and isinstance(classifier.body[0], ast.Return),
            "Forward-cross source classifier differs")
    classifier_guard = guard(classifier.body[0].value)
    tree = next(n for n in sources["graph.py"].body if isinstance(n, ast.ClassDef) and n.name == "Tree")
    fields = sorted({n.attr for n in ast.walk(tree) if isinstance(n, ast.Attribute)
        and isinstance(n.ctx, ast.Store) and isinstance(n.value, ast.Name) and n.value.id == "self"})
    require(fields == ["check_validity", "level", "pred", "root_succ", "succ", "use_depth", "virtual_root"],
            "Tree's concrete attribute set changed")
    lean = """import LNF.Reducible.SourceDfsD3Semantics

/-! Generated by source_dfs_d3_binding.py from the frozen actual ASTs.
    --check verifies every byte of this translation and its provenance. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsD3

"""
    lean += f"def insertionProgram : PrefixProgram :=\n  {inc}\n\n"
    lean += f"def deletionProgram : PrefixProgram :=\n  {dec}\n\n"
    lean += f"def forwardCrossGuard : Guard :=\n  {classifier_guard}\n\n"
    lean += "def treeFields : List String := [" + ", ".join(map(quoted, fields)) + "]\n\n"
    lean += "end LNF.Reducible.DfsD3\n"
    manifest = {"schema_version": 1, "claim_id": "red:inline:dfs_d3",
        "source_sha256": FROZEN, "insertion": inc_provenance, "deletion": dec_provenance,
        "forward_cross_classifier_ast_sha256": digest(classifier),
        "forward_cross_guard": classifier_guard, "tree_fields": fields,
        "tree_class_ast_sha256": digest(tree),
        "generated_lean_sha256": hashlib.sha256(lean.encode()).hexdigest(),
        "semantic_scope": "Ordinary sequential graph.Tree, builtin integer-key dictionaries/lists and builtin set; private fresh local allocations; no local body invoked before the guard; false guards enter an unproved mutating suffix."}
    return {FORMAL / "LNF/Reducible/SourceDfsD3Program.lean": lean.encode(),
            FORMAL / "DFS_D3_SOURCE_BINDING.json": (json.dumps(manifest, indent=2) + "\n").encode()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, data in products().items():
        if args.write:
            path.write_bytes(data)
        else:
            require(path.read_bytes() == data, f"Source translation/provenance differs: {path}")
    print("DFS D3 exact source prefix binding passed (insertion, deletion, classifier and all Tree attributes)")


if __name__ == "__main__":
    main()
