"""Bind full classifier, conditional moved/capture/restore and exact remaining callback gap."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, FROZEN, require, digest
from source_dfs_restore_binding import CALLERS
import source_dfs_graph_probe_binding as preceding

MODULES = ['SourceDfsCallerClassifier', 'SourceDfsCallerMovedCapture',
           'SourceDfsCallerOptionalRestore', 'SourceDfsCallerOptionalRollback']
CLASSIFIER_TEMPLATES = '''
def do_classify_edge(dfs_tree, dfs_int, x, y):
    if dfs_tree.pred[y] == x: return TREE_EDGE
    elif do_isBackEdge(dfs_tree, dfs_int, x, y): return BACK_EDGE
    elif do_isAncestor(dfs_int, x, y): return FORWARD_EDGE
    elif do_isForwardCrossEdge(dfs_int, x, y): return FORWARD_CROSS_EDGE
    elif do_isBackCrossEdge(dfs_int, x, y): return BACK_CROSS_EDGE
def do_isBackEdge(dfs_tree, dfs_int, x, y):
    return dfs_tree.pred[y] != x and do_isAncestor(dfs_int, y, x)
def do_isAncestor(dfs_int, x, y):
    return range_subsetof(dfs_int[y], dfs_int[x])
def do_isForwardCrossEdge(dfs_int, x, y):
    return dfs_int[x][1] < dfs_int[y][0]
def do_isBackCrossEdge(dfs_int, x, y):
    return dfs_int[y][1] < dfs_int[x][0]
def range_subsetof(r1, r2):
    return r1[0] >= r2[0] and r1[1] <= r2[1]
'''
SUBTREE_TEMPLATE = '''
def subTree(self, x):
    visit, subtree = [x], set()
    while len(visit) != 0:
        x = visit.pop(); subtree.add(x)
        visit.extend(self.succ[x])
    return subtree
'''


def products():
    previous = (FORMAL / 'DFS_GRAPH_PROBE_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous complete graph probe/deletion fragment binding differs')
    parsed = {}
    for path, expected in dict(FROZEN, **CALLERS).items():
        source = (REPO / path).read_bytes()
        require(hashlib.sha256(source).hexdigest() == expected, 'Frozen source differs: ' + path)
        parsed[path] = ast.parse(source, filename=path)
    dfs = {n.name: n for n in parsed['dfs.py'].body if isinstance(n, ast.FunctionDef)}
    templates = ast.parse(CLASSIFIER_TEMPLATES)
    helper_anchors = {}
    for template in templates.body:
        actual = dfs[template.name]
        require(digest(actual) == digest(template), 'Whole actual classifier/helper AST differs: ' + template.name)
        helper_anchors[template.name] = {'lines': [actual.lineno, actual.end_lineno], 'ast_sha256': digest(actual)}
    constants = next(n for n in parsed['dfs.py'].body if isinstance(n, ast.Assign)
                     and isinstance(n.targets[0], ast.Tuple) and any(isinstance(v, ast.Name) and v.id == 'TREE_EDGE' for v in n.targets[0].elts))
    require(digest(constants) == digest(ast.parse('BACK_EDGE, TREE_EDGE, FORWARD_EDGE, BACK_CROSS_EDGE, FORWARD_CROSS_EDGE = 0, 1, 2, 3, 4').body[0]),
            'Actual edge classifier integer constants differ')
    tree = next(n for n in parsed['graph.py'].body if isinstance(n, ast.ClassDef) and n.name == 'Tree')
    subtree = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == 'subTree')
    require(digest(subtree) == digest(ast.parse(SUBTREE_TEMPLATE).body[0]), 'Whole actual BEFORE-deletion subtree AST differs')
    verify = {n.name: n for n in parsed['lnf/lnf_verify.py'].body if isinstance(n, ast.FunctionDef)}
    callee = verify['bind_dec_dfs_reducible_lnf']
    template = ast.parse(preceding.DELETION_CALLER_TEMPLATE).body[0]
    require(digest(callee) == digest(template), 'Whole actual optional deletion caller AST differs')
    callback_path = 'lnf/lnf_red.py'
    callback_source = (REPO / callback_path).read_bytes()
    callback_sha = hashlib.sha256(callback_source).hexdigest()
    require(callback_sha == "23176d5146f29e143b5b9e214bbd7cd498312e4f95977b88c9b4688019fd6f2f", "Frozen deletion LNF callback source differs")
    callback_ast = ast.parse(callback_source, filename=callback_path)
    callback = next(n for n in callback_ast.body if isinstance(n, ast.FunctionDef) and n.name == 'do_dec_reducible_tarjan_lnf')
    raises = [n for n in ast.walk(callback) if isinstance(n, ast.Raise)]
    require(len(raises) == 1, 'Explicit deletion callback raise inventory differs')
    # Evidence of source control order only: this does not prove heap framing.
    moved_if = next(n for n in callback.body if isinstance(n, ast.If) and digest(n.test) == digest(ast.parse('moved is not None', mode='eval').body))
    require(digest(moved_if.body[2]) == digest(ast.parse('if demotes is None: raise ValueError("Irreducible")').body[0]),
            'Actual callback rejection condition differs')
    require(digest(moved_if.body[3]) == digest(ast.parse('_commit_overlay(overlay, demotes, pred, loopcounts, loopheaders, looptypes)').body[0]),
            'Commit no longer follows explicit rejection')
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', source, re.M)]
    require(len(roots) == len(set(roots)) == 19, 'Optional classifier/moved/rollback declaration count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'source_sha256': FROZEN, 'caller_source_sha256': CALLERS,
        'checked_previous_graph_probe_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots, 'literal_classifier_templates': CLASSIFIER_TEMPLATES, 'classifier_helpers': helper_anchors,
        'classifier_constants_ast_sha256': digest(constants), 'literal_subtree_template': SUBTREE_TEMPLATE,
        'subtree_ast_sha256': digest(subtree), 'whole_optional_deletion_callee_ast_sha256': digest(callee),
        'source_callback_order_evidence_only': {'source': callback_path, 'sha256': callback_sha, 'whole_ast_sha256': digest(callback),
            'only_explicit_raise_line': raises[0].lineno, 'raise_ast_sha256': digest(raises[0]),
            'rejection_before_commit_ast_sha256': digest(moved_if), 'kernel_LNF_field_frame_proved': False},
        'classifier': 'Entire exact readonly classifier uses actual integer constants0/1/2/3/4, repeated parent read, back/ancestor/forward-cross/back-cross order, native short-circuit range-subset and Python None fallthrough. sourceCallerClassifyEdge_tree_iff derives TREE exactly from literal original parent read==x, independently of desired jungle/output. A successful non-tree classification excludes the COMPLETE source deletion active branch from actual fresh-allocation/field/parent reads and frames EVERY old object.',
        'moved_before_capture': 'Actual BEFORE-deletion Tree.subTree starts fresh visit23 and set24 then literal pop/add/current succ read/extend. Every old object is preserved from fresh address exclusion and actual native receiver writes, without wanted returned subtree/region certificate. Optional preparation selects moved/snapshot only for actual TREE result, invokes actual subTree then actual all-six capture. Snapshot presence iff original parent read==x; no supplied need-snapshot or current/after certificate.',
        'both_optional_paths': 'SourceCallerOptionalDeletion_restoreData joins literal skipped None/no-restore and captured Some/full-restore. Non-tree classifier excludes mutating probe and derives all original DFS data/graph payloads/current BOTH registries. Tree path includes actual BEFORE moved construction and full capture/probe/restore, deriving same outputs. SourceCallerOptionalDeletionRollback_data consumes ordinary original storage/reads and actual graph remove→classifier/moved/optional capture→COMPLETE deletion→optional restore→reinsert; recovers six-field data/Tree/BOTH dictionary objects/order/pointers/ALL original graph-owned set memberships/current registries. Original edge presence/receiver IDs follow actual remove, no guard/frame/interface/after oracle premise.',
        'callback_boundary': 'Whole actual optional callee/rethrow and source deletion callback retained. Source AST inspection finds one explicit ValueError, under moved-is-not-None and demotes-is-None, BEFORE _commit_overlay. This is precise source-order evidence, NOT a kernel proof that all private overlay/repair writes frame maintained LNF fields or full callback/exception/rethrow/crosscheck execution. Those effects are not erased by the optional DFS/graph fragment theorem.',
        'domain': 'Finite successful normal logical native integer-key/container/default Tree/Boolean snapshot and ordinary BEFORE storage/read domain. Actual function fallthrough None preserved. Predecessor/caller constructor/operand/native acceptance, callback/global LNF alias frames, enabled-depth/check/NoNil, native exceptions/interpreter/termination remain required. Logical field data/graph membership is not full bytewise heap/alias/set-enumeration identity; old detached arrays keep probe values, restored cells/new private objects fresh.',
        'entire_source_classifier_TREE_parent_equivalence_proved': True,
        'classifier_non_tree_complete_deletion_old_object_frame_proved': True,
        'actual_before_deletion_subtree_preserves_every_old_object': True,
        'snapshot_presence_from_actual_classifier_parent_read_proved': True,
        'both_optional_snapshot_restore_graph_DFS_fragment_data_proved': True,
        'kernel_LNF_callback_private_repair_global_field_frame_proved': False,
        'whole_callback_exception_rejection_crosscheck_rethrow_control_proved': False,
        'actual_insertion_graph_edit_to_probe_input_domain_complete': False,
        'whole_new_node_DFS_LNF_UF_rejection_rollback_proved': False,
        'caller_constructor_full_predecessor_registry_domain_derived': False,
        'UF_fallback_rebuild_exact_original_jungle_proved': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'DFS_OPTIONAL_DELETION_REVIEW.md reviews ENTIRE snapshot/D3 scope before further layers. Named full classifier/optional moved-capture/restore/data clauses closed; actual LNF callback rejection-frame dependency finite and documented. Entire status/review partial, both papers incomplete, full-paper Goal active, reducible first.',
        'next_scope': 'Actual deletion _make_overlay/_rehang_repair private-write frames for maintained loopcounts/loopheaders/looptypes and DFS/graph receivers, then rejection/precommit/exception/crosscheck/rethrow control. Actual insertion original graph-edit/probe domain and full new-node original-data rollback; every harness/dom/UF/LNF route and predecessor constructor/native domain. UF fallback exact original jungle proof or preserved kernel refutation/minimal correction. D1/D2 and repair/caller follow; preserve all old proofs/axioms/inputs/editions/counterexamples/corrections/retractions/checkers/caps/physical/cost/sort/native gaps, no low-level or after/oracle/idempotence shortcut.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'DFS_OPTIONAL_DELETION_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Optional classifier/moved/capture/restore/domain binding differs')
    print('Whole frozen templates and36 prior bindings passed;19 optional classifier/moved/rollback roots matched;LNF callback/full caller scope partial')


if __name__ == '__main__':
    main()
