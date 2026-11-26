"""Bind the literal default Tree node methods and their D3 provenance bridge.

Native integer/None data and default flags are explicit. Whole DFS/caller trace
coverage is not inferred from an AST hash or this finite method projection.
"""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, FROZEN, require, digest
import source_dfs_transaction_binding as preceding
import source_dfs_init_binding as init_binding

MODULES = ['SourceDfsTreeNodeRuns', 'SourceDfsTreeNodeHistory', 'SourceDfsTreeNodeOuter']


def body_hash(function):
    return digest(ast.Module(body=function.body, type_ignores=[]))


def products():
    previous = (FORMAL / 'DFS_TRANSACTION_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous repeated-restore/constructor binding differs')
    data = (REPO / 'graph.py').read_bytes()
    require(hashlib.sha256(data).hexdigest() == FROZEN['graph.py'], 'Frozen Tree source changed')
    module = ast.parse(data, filename='graph.py')
    tree = next(n for n in module.body if isinstance(n, ast.ClassDef) and n.name == 'Tree')
    methods = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    templates = {'add_node': init_binding.ADD_NODE_TEMPLATE, 'remove_node': init_binding.REMOVE_NODE_TEMPLATE}
    for name, template in templates.items():
        require(body_hash(methods[name]) == body_hash(ast.parse(template).body[0]), 'Whole literal Tree.' + name + ' body differs')
        require([a.arg for a in methods[name].args.args] == ['self', 'n'] and not methods[name].args.defaults, 'Node argument bindings differ')
    add = methods['add_node']
    assignment = add.body[0]
    require(isinstance(assignment, ast.Assign) and isinstance(assignment.value, ast.Tuple)
            and isinstance(assignment.value.elts[0], ast.List) and not assignment.value.elts[0].elts
            and isinstance(assignment.value.elts[1], ast.Attribute) and assignment.value.elts[1].attr == 'virtual_root', 'Actual list/root tuple RHS order differs')
    require(isinstance(assignment.targets[0], ast.Tuple)
            and [t.value.attr for t in assignment.targets[0].elts] == ['succ', 'pred'], 'Actual LHS successor/parent store order differs')
    remove = methods['remove_node']
    branch = remove.body[0]
    require(isinstance(branch, ast.If) and isinstance(branch.test, ast.BoolOp) and isinstance(branch.test.op, ast.And)
            and len(branch.test.values) == 3, 'Actual short-circuit three-clause guard differs')
    require(isinstance(branch.orelse[0], ast.Raise) and isinstance(branch.orelse[0].exc, ast.Name)
            and branch.orelse[0].exc.id == 'ValueError', 'Actual rejected removal raises ValueError')
    add_anchors = [('empty_list_then_root_rhs_successor_then_parent_lhs', add.body[0]),
                   ('optional_depth_guard', add.body[1]), ('root_successor_append', add.body[2]),
                   ('optional_validity_guard', add.body[3])]
    remove_anchors = [('short_circuit_empty_parent_root_not_root_member_guard', branch.test),
                      ('successor_delete', branch.body[0]), ('parent_delete', branch.body[1]),
                      ('root_successor_remove', branch.body[2]), ('optional_level_delete_guard', branch.body[3]),
                      ('raise_ValueError', branch.orelse[0]), ('optional_validity_guard', remove.body[1])]
    anchors = {name: {key: {'lines': [node.lineno, node.end_lineno], 'ast_sha256': digest(node)} for key, node in entries}
               for name, entries in [('add_node', add_anchors), ('remove_node', remove_anchors)]}
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + n for n in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+(\w+)', source, re.M)]
    require(len(roots) == len(set(roots)), 'Duplicate new declaration')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'source_sha256': FROZEN,
        'checked_previous_transaction_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'literal_Tree_node_templates': templates,
        'node_function_ast_sha256': {n: digest(methods[n]) for n in templates},
        'node_body_ast_sha256': {n: body_hash(methods[n]) for n in templates},
        'actual_source_anchors': anchors,
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'literal_add': 'SourceDefaultTreeAddNodeRun evaluates fresh [] RHS first, then virtual_root on THAT allocated heap, then actual successor field/store and parent field/store of captured root. It reads actual use_depth=False, successor/root/root-list then performs arrayAppend, then actual check_validity=False. Reads are on actual intermediate heaps; root RHS is not fabricated from a desired final parent. The normal default branches match the whole frozen method body and retain both optional guard positions.',
        'literal_remove': 'sourceTreeRemoveNodeGuard reads succ[n], its actual native length and short-circuits before parent if nonempty; then actual pred[n] and virtual_root equality, short-circuit before root_succ if unequal; then actual root_succ membership and negation. Kernel roots prove every branch direction. SourceDefaultTreeRemoveNodeRun requires THIS computed true guard then actual successor key delete, parent field/key delete, current root child lookup and first-equal list removal, use_depth=False and check_validity=False. False guard cannot have this normal run; actual else raises ValueError before body. Total exception allocation/runtime/callback semantics are not newly claimed.',
        'ordinary_domain': 'Normal native integer-key dictionaries and integer-labelled Tree nodes, child/root lists of encoded native integer nodes, integer/None parent data, and native Boolean default flags. Value equality/membership is structural in this logical model and matches this data domain; arbitrary mixed Bool/int parent/list payloads, custom equality/key callbacks and mutable foreign instances are NOT silently claimed. Actual init_dfs/do_dfs constructor sites/defaults and invariant metadata are checked in preceding binding/proved roots. General enabled/check callbacks and optional initializer/caller domain acceptance remain explicit whole-row review gates.',
        'derived_method_history': 'sourceTreeAddNode_history and sourceTreeRemoveNode_history DERIVE the primitive history from literal source statements; the caller does not supply that history. The newly allocated list role is produced by source allocation. Parent ownership derives from the actual current Tree.pred read and preceding constructed core; parent dictionary type derives from SUCCESSFUL actual write/delete, not a current type/after certificate. The same produced heaps feed childStore/childDelete, actual auxiliary parent write/delete and actual array mutation.',
        'source_node_history': 'SourceDefaultTreeNodeHistory alternates actual default add/remove node methods, WHOLE literal restores and the remaining supported primitive chunks. sourceTreeNodeHistory_transactions constructs their transaction trace and maintained storage. Primitive chunks for unembedded methods remain an explicit residual; this relation is not yet proved exhaustive for whole callers/rebuild/DFS node operations.',
        'current_interface_and_D3': 'sourceInitTreeNodes_outerMemory and sourceEmptySeedTreeNodes_outerMemory use literal source seeds and this source node/restore history, derive node primitive histories internally, and construct current SourceOuterMemory from ordinary CURRENT BEFORE-call graph/payload/Jungle/env reads. No node-method history/current owner/live/interface/scalar/pointer/type or desirable AFTER configuration certificate is supplied. defaultFlags derives actual flags/absence through the same history. The actual non-adopting insertion (FINAL pred[y]!=x, never unchanged-after) and non-tree deletion (actual guard excludes arbitrary suffix) wrappers preserve EVERY old object/field/subscript/interval/reverse/key/absence/alias.',
        'whole_D3_review': 'DFS_NODE_REVIEW.md performs exact whole-D3 statement/domain review before further layers. The named default native Tree node-method ordering/guard-to-provenance gap is closed in its explicit source/data domain. Whole D3 stays PARTIAL until ALL required actual source traces and the entire caller/domain scope are proved/reviewed. Complete scopes are eligible to advance; no permanent status freeze.',
        'residual_scope': 'NEXT necessary actual Tree edge methods and DFS add_node_dfs/remove_node_dfs clock/range operations, do_dfs rebuild and graph .add/.discard/.remove membership/source annotation, exact caller construction/domain exhaustion and required enabled/custom initializer relevance/NoNil. Review source relevance before expanding layers. Ordinary BEFORE payload/Jungle conditions are not full D1 correctness. snapshot_binding NEXT after D3 for full content/copy iteration/identities/aliases/every rejecting path/graph-new-node rollback; no probe/apply idempotence assumption, then D1/D2 and repair/caller. Preserve all original sources/editions/checkers/resources/proofs/counterexamples/corrections/retractions and honest physical/cost/exception/termination gaps. No added allocator/ABI/GC/GIL/compiler layer; both papers incomplete, full Goal active, reducible first.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'DFS_NODE_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Literal default Tree node-method/D3 scope differs')
    print('Whole frozen Tree node methods, tuple/guard/store order, twenty-two prior bindings and exact default-native source provenance scope passed')


if __name__ == '__main__':
    main()
