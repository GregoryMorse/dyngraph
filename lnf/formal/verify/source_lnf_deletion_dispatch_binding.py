"""Bind the whole finite logical deletion callback and concrete field frames."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_caller_graph_domain_binding as preceding
from source_two_fresh_clock_binding import FROZEN as EARLIER_FROZEN
from source_lnf_commit_cleanup_binding import FROZEN as LNF_FROZEN

MODULES = ['SourceLnfDeletionLocalEffects', 'SourceLnfDeletionCachedFind', 'SourceLnfDeletionEntry', 'SourceLnfDeletionSelection', 'SourceLnfDeletionSeeds', 'SourceLnfDeletionPredScan', 'SourceLnfDeletionWorkSteps', 'SourceLnfDeletionCycle', 'SourceLnfDeletionTail', 'SourceLnfDeletionCallback', 'SourceLnfDeletionFields']
TEMPLATE_COMMIT = "7f21f75317f1c378065c8077dcc6d48a9f5d0077"
DELETION_TEMPLATE = 'def do_dec_reducible_tarjan_lnf(x, y, is_forward_edge, pred, dfs_tree, dfs_int, loopcounts, loopheaders, looptypes, moved=None):\n  #moved (optional): for a tree-edge deletion, the PRE-deletion dfs_tree.subTree(y) --\n  #the set of vertices the DFS repair may have re-hung. Two repairs depend on it:\n  #re-hung vertices whose headers are no longer DFS ancestors are lifted to their\n  #nearest still-valid enclosing loop, and re-attachment may reclassify former\n  #cross/forward edges into back edges, requiring new-loop discovery (closure\n  #validated; an escaping closure means the deletion made the jungle-relative graph\n  #irreducible and raises, mirroring the insertion-side rejection).\n  curloops = {}\n  def find_loop_head(xs, head):\n    if xs in curloops: return curloops[xs]\n    checked = {xs}\n    while loopheaders[xs] != 0 and not dfs.do_isAncestor(dfs_int, loopheaders[xs], head):\n      xs = loopheaders[xs]\n      checked.add(xs)\n    for x in checked: curloops[x] = xs\n    return xs\n  if moved is not None:\n    #the DFS repair re-hung the pre-deletion T(y) (graph-search re-attachment can\n    #also restructure it internally, reversing former back edges exactly as an\n    #insertion re-hang does), so run the full symmetric repair BEFORE the dispatch\n    #below reads any loop state. An escaping closure means the deletion made the\n    #jungle-relative graph irreducible: raise BEFORE any mutation (atomic reject),\n    #mirroring the insertion-side rejection.\n    overlay = _make_overlay(pred, dfs_tree, dfs_int, loopheaders)\n    demotes = _rehang_repair(moved, overlay, pred, dfs_tree, dfs_int, loopheaders, looptypes)\n    if demotes is None: raise ValueError("Irreducible")\n    _commit_overlay(overlay, demotes, pred, loopcounts, loopheaders, looptypes)\n  if x == y:\n    if looptypes[x] == SELF: looptypes[x] = NONHEADER; loopcounts[0] -= 1\n    return\n  if is_forward_edge or dfs.do_isBackCrossEdge(dfs_int, x, y) and loopheaders[y] == 0: return\n  #x affects loop structure only if it belongs to a loop OR heads one (the latter was\n  #formerly excluded by an early return that relied on the reachable model; under\n  #general virtual-root semantics x can head a loop whose body-sustaining edge is\n  #being removed, e.g. deleting (4,6) from 1[isolated], 10->4, 6->4, 4->6)\n  if loopheaders[x] == 0 and (looptypes[x] == NONHEADER or looptypes[x] == SELF): return\n  if dfs.do_isBackCrossEdge(dfs_int, x, y):\n    head = loopheaders[y]\n    while head != 0 and not dfs.do_isAncestor(dfs_int, head, x):\n      head = loopheaders[head]\n    if head == 0: return\n    worklist = {find_loop_head(x, head)} # | {find_loop_head(z, head) for z in pred[x] if dfs.do_isBackEdge(dfs_tree, dfs_int, z, x) and z != x}\n  elif y == loopheaders[x]: #back edge removed\n    head, worklist = y, {x}\n    #assert dfs.do_isBackEdge(dfs_tree, dfs_int, x, y)\n  elif x == loopheaders[y]: #tree edge removed\n    head, worklist = x, {y}\n    #assert not dfs.do_isBackEdge(dfs_tree, dfs_int, x, y)\n    #head = dfs_tree.lca(x, y)\n    #worklist = {find_loop_head(x, head)}\n  else: #tree or back edge removed\n    parentx, s = set(), x #compute nearest common loop header (set: O(1) membership)\n    while s != 0: parentx.add(s); s = loopheaders[s]\n    head = y\n    while head != 0 and not head in parentx: head = loopheaders[head]\n    if head == 0: return\n    worklist = {find_loop_head(x, head)}\n  term = loopheaders[dfs_tree.lca(x, y)]\n  wl = {v for v in (find_loop_head(z, head) for z in pred[head] if z != head and dfs.do_isBackEdge(dfs_tree, dfs_int, z, head) and z != head) if loopheaders[v] == head}\n  if len(wl) == 0 and (looptypes[head] == REDUCIBLE or looptypes[head] == IRREDUCIBLE):\n    loopcounts[1] -= 1\n    looptypes[head] = SELF if head in pred[head] else NONHEADER\n    if head in pred[head]: loopcounts[0] += 1\n  newhead = head\n  loopbody = set()\n  #print(head, worklist, wl)\n  while True: #must recompute reachability\n    if all(any(dfs.do_isAncestor(dfs_int, z, w) for w in wl) for z in worklist): break #reachability shortcut for some cases where cross edges are not involved\n    #either worklist is a cross edge or no longer reaches a loop back edge removing it from the loop\n    #one idea is to try to use the DFS tree and minimize graph checks\n    #a cross edge still reaches a loop back edge if: any of its DFS tree children reaches a loop back edge or one of its successor cross edges does\n    while len(wl) != 0:\n      v = wl.pop()\n      loopheaders[v] = newhead\n      loopbody.add(v)\n      if v in worklist: worklist.remove(v)\n      for w in pred[v]:\n        if w == v or dfs.do_isBackEdge(dfs_tree, dfs_int, w, v): continue\n        wprime = find_loop_head(w, head)\n        if (loopheaders[wprime] == head or loopheaders[wprime] == newhead) and not wprime in loopbody: wl.add(wprime)\n    newhead = loopheaders[newhead]\n    if newhead == 0 or len(worklist) == 0: break\n    wl = {v for v in (find_loop_head(z, head) for z in pred[newhead] if z != newhead and dfs.do_isBackEdge(dfs_tree, dfs_int, z, newhead)) if (loopheaders[v] == head or loopheaders[v] == newhead) and not v in loopbody}\n  while len(worklist) != 0:\n    v = worklist.pop()\n    loopheaders[v] = newhead\n    for w in pred[v]:\n      if w == v or dfs.do_isBackEdge(dfs_tree, dfs_int, w, v): continue\n      wprime = find_loop_head(w, head)\n      if loopheaders[wprime] == head and not wprime in loopbody: worklist.add(wprime)'


def products():
    previous = (FORMAL / 'CALLER_GRAPH_DOMAIN_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous actual graph domain binding differs')
    frozen = {**EARLIER_FROZEN, **LNF_FROZEN}
    sources = {p: (REPO / p).read_bytes() for p in frozen}
    for path, raw in sources.items():
        require(hashlib.sha256(raw).hexdigest() == frozen[path], 'Frozen source differs: ' + path)
    parsed = ast.parse(sources['lnf/lnf_red.py'])
    actual = next(n for n in parsed.body if isinstance(n, ast.FunctionDef) and n.name == 'do_dec_reducible_tarjan_lnf')
    expected = ast.parse(DELETION_TEMPLATE).body[0]
    require(digest(actual) == digest(expected), 'Complete do_dec callback differs from immutable7f21 template')
    constants = ast.parse('NONHEADER, REDUCIBLE, IRREDUCIBLE, SELF = 0, 1, 2, 3').body[0]
    require(any(digest(n) == digest(constants) for n in ast.parse(sources['lnf/lnf_common.py']).body), 'Actual enum constants differ')
    roots = []
    for module in MODULES:
        text = (FORMAL / 'LNF/Reducible' / (module + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + n for n in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', text, re.M)]
    require(len(roots) == len(set(roots)) == 81, 'Deletion callback root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'preceding_binding_count': 66,
        'checked_previous_graph_domain_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'frozen_sources': frozen, 'independent_template_commit': TEMPLATE_COMMIT,
        'whole_deletion_template': DELETION_TEMPLATE, 'whole_deletion_ast_sha256': digest(actual),
        'actual_enum_ast_sha256': digest(constants),
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'finite_necessary_dependency': 'Accepted deletion continues after repair/commit. Full caller current metadata/domain cannot be inferred from its prefix. Compose every actual callback branch and literal mutable worklist operation using existing logical heap primitives; derive private ownership from actual allocations. No runtime layer.',
        'entry_and_rejection': 'Actual curloops allocation then moved-none or SAME make/rehang/commit reference return; precommit ValueError uses existing full rejecting run and object/owner history. Actual prefix precedes every dispatcher guard and SELF write.',
        'normal_dispatch': 'Self branch/type/count changes, short-circuit forward/back-cross/header-zero, repeated type read outer guard, every back-cross/back/tree/common-parent selector and actual zero-header early return. Parent sets and work sets are actual allocated objects.',
        'cache': 'Literal cache hit, checked singleton, repeated guard/header RHS reads, checked.add and cache assignments; source-chosen cached value is retained even after maintained headers change. No representative validity or accepted oracle premise.',
        'selected_tail': 'Mandatory UNUSED term=LCA/header read retained before initial seeds; initial repeated z!=head differs from single reseed test. Actual current predecessor enumeration, cached find/filter/add, repeated types and self-membership demotion, body allocation, short-circuit all(any), actual nested seed drain/header writes/body adds/work removes/pred scans, current next-head read, break/reseed and final worklist compose.',
        'result': 'CallerGraphStorage and SourceLnfStateMemory after actual finite run plus StoredRegionFrame for all backend roles and private tokens below70 except30/31/32. SourceJointCallerMemory, exact DfsSnapshotReads and whole ordinary graph domain derive from ordinary BEFORE data plus SAME callback. ALL protected logical heap object contents/orders/references/owners remain; maintained LNF30/31/32 may change.',
        'precise_frame_boundary': 'No arbitrary old private70+ frame or whole physical heap identity. Fresh allocated cache70/checked71/work72/seeds73/parents74/body75 ownership is derived in enclosing result proofs and absent from raw run constructors. Existing constructor backend/tuple/graph objects have protected actual roles.',
        'domain_and_residual': 'Finite successful logical plain integer/container runs and modeled explicit irreducible outcome. Native enumeration/pop order interpreted through existing source relations, not a new physical iterator theorem. Mandatory read failures, other implicit errors, run existence/termination, representative/selector/shortcut/math LNF correctness, all native/interpreter/runtime/cost gates remain open. Complete accepted binder/outer remove/current root-protected cleanup and full insertion-deletion legal histories remain NEXT.',
        'whole_logical_deletion_callback_all_modeled_outcomes_field_frame_derived': True,
        'actual_current_joint_caller_memory_DFS_reads_and_graph_domain_derived': True,
        'after_state_frame_memory_owner_body_header_or_oracle_certificate_assumed': False,
        'mandatory_unused_LCA_header_read_retained': True,
        'arbitrary_old_private70plus_or_whole_physical_heap_frame_proved': False,
        'cache_validity_or_selector_or_shortcut_or_mathematical_LNF_correctness_proved': False,
        'complete_accepted_deletion_binder_outer_cleanup_history_closed': False,
        'full_insertion_deletion_reachable_NoNil_Jungle_clock_LNF_key_order_before_domain_closed': False,
        'run_existence_termination_or_all_implicit_errors_proved': False,
        'full_native_physical_interpreter_source_cost_refinement_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'LNF_DELETION_DISPATCH_REVIEW.md reviews whole D3/snapshot/domain before any further dependency. Whole statuses/reviews advance only entire scope/proof/review; both papers incomplete and Goal active/reducible first.',
        'next_scope': 'Literal whole deletion binder/outer paired removal, saved restoration/enabled crosscheck, CURRENT root-protected endpoint cleanup and constructor/full insertion-deletion call domain history. Remaining actual BEFORE Jungle/clock/reachable/NoNil/LNF/order/fresh/incoming-nonisolation clauses then D1/D2/configuration/repair/caller correctness.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'LNF_DELETION_DISPATCH_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Whole deletion callback binding differs')
    print('Immutable7f21 complete deletion AST and66 prior bindings passed;81 callback field/control roots matched;whole scopes partial')


if __name__ == '__main__':
    main()
