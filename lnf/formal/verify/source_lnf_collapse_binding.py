"""Bind complete logical native overlay helper/collapse executions and field frames."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_lnf_affected_binding as preceding

MODULES = ['SourceLnfOverlayReads', 'SourceLnfCollapseSets', 'SourceLnfCollapseLoop',
           'SourceLnfCollapsePublish', 'SourceLnfCollapseRun', 'SourceLnfCollapseCall']
CLOSURES_TEMPLATE = '''
def eff(z): return newloopheads[z] if z in newloopheads else loopheaders[z]
def find_loop_head(xs, head):
    while (loopheaders[xs] != 0 or xs in newloopheads) and not dfs.do_isAncestor(dfs_int, eff(xs), head):
        xs = eff(xs)
    return xs
def collapse(head, seeds):
    for s in seeds:
        if not dfs.do_isAncestor(dfs_int, head, s): return None
    loopBody = set()
    worklist = set(seeds)
    while len(worklist) != 0:
        v = worklist.pop()
        loopBody.add(v)
        for w in pred[v]:
            if w == v or dfs.do_isBackEdge(dfs_tree, dfs_int, w, v): continue
            wprime = find_loop_head(w, head)
            if not dfs.do_isAncestor(dfs_int, head, wprime): return None
            if wprime != head and eff(wprime) != head and not wprime in loopBody: worklist.add(wprime)
    for v in loopBody: newloopheads[v] = head
    committed.append((head, loopBody))
    return loopBody
'''


def products():
    previous = (FORMAL / 'LNF_AFFECTED_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous affected/clearing prefix binding differs')
    source = (REPO / 'lnf/lnf_red.py').read_bytes()
    source_sha = hashlib.sha256(source).hexdigest()
    require(source_sha == '23176d5146f29e143b5b9e214bbd7cd498312e4f95977b88c9b4688019fd6f2f', 'Frozen LNF source differs')
    parsed = ast.parse(source, filename='lnf/lnf_red.py')
    make = next(n for n in parsed.body if isinstance(n, ast.FunctionDef) and n.name == '_make_overlay')
    closures = ast.Module(body=make.body[1:4], type_ignores=[])
    require(digest(closures) == digest(ast.parse(CLOSURES_TEMPLATE)), 'Entire eff/find/collapse source AST differs')
    require([n.arg for n in make.args.args] == ['pred', 'dfs_tree', 'dfs_int', 'loopheaders'], 'Lexical make capture parameters differ')
    require([n.name for n in closures.body] == ['eff', 'find_loop_head', 'collapse'], 'Closure token slot order differs')
    require(digest(make.body[-1]) == digest(ast.parse('return newloopheads, committed, eff, find_loop_head, collapse').body[0]), 'Captured source tuple return differs')
    roots = []
    for name in MODULES:
        text = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', text, re.M)]
    require(len(roots) == len(set(roots)) == 36, 'Whole native collapse root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'checked_previous_affected_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'preceding_binding_count': 39,
        'frozen_LNF_source': {'path': 'lnf/lnf_red.py', 'sha256': source_sha},
        'whole_make_overlay_ast_sha256': digest(make), 'whole_closures_template': CLOSURES_TEMPLATE,
        'whole_closures_ast_sha256': digest(closures),
        'closure_ast_sha256': {n.name: digest(n) for n in closures.body},
        'capture_source_parameters': ['pred', 'dfs_tree', 'dfs_int', 'loopheaders'],
        'returned_token_slots': {'eff': 2, 'find_loop_head': 3, 'collapse': 4},
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'readonly_helpers': 'Current native newheads membership selects actual overlay/base subscript. Find guard reads base header first, preserves OR short circuit, calls ancestor(eff(xs),head), then repeats eff for assignment. Finite recursive walk is readonly on its actual heap. No correct enclosing header, immutable map, oracle or desired return assumed.',
        'complete_collapse_execution': 'Actual seeds enumeration/ancestor validation rejects before body/work allocations. Normal startup allocates empty body then actual native set(seeds) copy with any allowed integer permutation. Worklist length guard/pop/add retain source order; pred[v] current receiver and enumeration feed self-or-backedge skip, actual find, subtree validation/early None, and exact prime/eff/body membership enqueue guard/native work add. Scan rejection retains all actual preceding private mutations. Loop completion enumerates actual body, writes every heads[v]=head, allocates (head,body) reference tuple, appends committed, returns the same body reference. No valid loop body or desired final old fields supplied.',
        'native_set_domain': 'Plain integer native sets. Copy reads the actual source list with Nodup and permits any output permutation. Pop is the finite logical successful selection/removal relation: its selected value is proved present before and absent after using exact native remove effects, with arbitrary permitted remaining enumeration. Physical CPython pop selection, iterator order and complete interpreter representation are not claimed.',
        'origin_frames_and_composition': 'Body/work original absence derived from actual fresh allocations and produced preceding frame, not reusable private role labels. Native pop/add/enqueue, overlay dictionary writes, record allocation and list append derive current overlay memory and frame EVERY original object. Whole collapse protect handles both None branches and successful body return. Actual initializer/clear-prefix component compositions derive original frames from actual earlier effects. All original LNF counts/header/types, six-field DFS data, graph payloads and arbitrary old aliases are covered.',
        'capture_and_call_boundary': 'SourceLnfClosureCapture binds the ordinary logical lexical overlay/pred/tree addresses; overlay stores interval/header addresses. CapturedMake/CollapseCall use the SAME capture and returned source token. Current tuple slot4 value follows actual initializer and mutation metadata. This uses the existing logical local-function token/tuple erasure, not a physical Python closure/interpreter/ABI proof. The source binding checks exact lexical parameters/body operands/token positions. Full caller-to-capture program exhaustiveness remains residual.',
        'domain': 'Finite successful normal logical native integer-key/container executions, ordinary before StorageLive/readable argument fields and earlier source-produced overlay memory/frame. Generic component metadata is produced by actual preceding operations in high-level initializer/clear-prefix wrappers. No supplied final state/body/frame/interface/owner/oracle, no idempotence. Termination/existence/full Python exceptions/native-domain acceptance and mathematical loop-body/repair correctness remain unproved.',
        'complete_native_eff_find_and_collapse_field_frames_in_current_normal_domain': True,
        'seed_and_scan_rejection_private_effects_retained': True,
        'actual_body_reference_return_and_overlay_publication_bound': True,
        'logical_captured_receiver_and_token_protocol_proved': True,
        'physical_closure_or_pop_selection_correspondence_proved': False,
        'candidate_sort_root_demotion_native_frames_complete': False,
        'whole_rehang_private_global_field_frame_proved': False,
        'whole_callback_exception_rejection_crosscheck_rethrow_control_proved': False,
        'actual_insertion_graph_edit_to_probe_input_domain_complete': False,
        'whole_new_node_DFS_LNF_UF_rejection_rollback_proved': False,
        'UF_fallback_rebuild_exact_original_jungle_proved': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'LNF_COLLAPSE_REVIEW.md reviews entire snapshot/D3 scopes. Complete native helper/collapse original-field clauses closed in the exact documented finite normal domain. All whole statuses/review remain partial until complete scopes proved/reviewed; both papers incomplete; Goal active, reducible first.',
        'next_scope': 'Actual candidate seed construction/filter/union/sort and root/seen_heads/demotion operations, source collapse scheduling/None guards and entire _rehang_repair result/control frame. Then exact deletion rejection/precommit/optional restore/graph reinsertion/crosscheck/rethrow, insertion original graph/probe input and full new-node/harness/dom/UF/LNF/caller scope. Preserve all original proofs/axioms/source/paper editions/counterexamples/corrections/retractions/checker/resource/physical gaps; no new runtime layers.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'LNF_COLLAPSE_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Native eff/find/collapse source/domain binding differs')
    print('Frozen whole eff/find/collapse/capture/return ASTs and39 preceding bindings passed;36 roots matched;whole snapshot/D3 partial')


if __name__ == '__main__':
    main()
