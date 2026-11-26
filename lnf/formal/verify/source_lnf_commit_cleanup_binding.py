"""Bind whole actual LNF commit, cleanup and supported caller metadata history."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_joint_caller_constructor_binding as preceding

MODULES = ['SourceLnfMaintainedWrites', 'SourceLnfCommitRecords', 'SourceLnfCommitOverlay',
           'SourceLnfAcceptedCommitMetadata', 'SourceJointCallerUpdateHistory']
COMMIT_TEMPLATE = '''
def _commit_overlay(overlay, demotes, pred, loopcounts, loopheaders, looptypes):
    newloopheads, committed = overlay[0], overlay[1]
    for head, body in committed:
        if head is None:
            for v in body:
                loopheaders[v] = newloopheads[v]
            continue
        if looptypes[head] == NONHEADER or looptypes[head] == SELF:
            if looptypes[head] == SELF:
                loopcounts[0] -= 1
            looptypes[head] = REDUCIBLE
            loopcounts[1] += 1
        for v in body:
            loopheaders[v] = head
    for h in demotes:
        loopcounts[1] -= 1
        looptypes[h] = SELF if h in pred[h] else NONHEADER
        if h in pred[h]:
            loopcounts[0] += 1
'''
REMOVE_TEMPLATE = '''
def remove_node_lnf(n, loopheaders, looptypes):
    del loopheaders[n]
    del looptypes[n]
'''
DELETION_PREFIX_TEMPLATE = '''
def prefix():
    curloops = {}
    def find_loop_head(xs, head):
        if xs in curloops:
            return curloops[xs]
        checked = {xs}
        while loopheaders[xs] != 0 and not dfs.do_isAncestor(dfs_int, loopheaders[xs], head):
            xs = loopheaders[xs]
            checked.add(xs)
        for x in checked:
            curloops[x] = xs
        return xs
    if moved is not None:
        overlay = _make_overlay(pred, dfs_tree, dfs_int, loopheaders)
        demotes = _rehang_repair(moved, overlay, pred, dfs_tree, dfs_int, loopheaders, looptypes)
        if demotes is None:
            raise ValueError("Irreducible")
        _commit_overlay(overlay, demotes, pred, loopcounts, loopheaders, looptypes)
'''
FROZEN = {
    'lnf/lnf_red.py': '23176d5146f29e143b5b9e214bbd7cd498312e4f95977b88c9b4688019fd6f2f',
    'lnf/lnf_common.py': '8b4bc55d67b8b4599ff4395fb497c39974d113d9b39ede0708127ab524178f70',
    'lnf/lnf_verify.py': '1bf2a30c04db4af315e9c05901ccf92c7c2f2f7c29ddaebc96556cdc3cd3a094'
}


def products():
    previous = (FORMAL / 'JOINT_CALLER_CONSTRUCTOR_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous joint constructor binding differs')
    sources = {name: (REPO / name).read_bytes() for name in FROZEN}
    for name, data in sources.items():
        require(hashlib.sha256(data).hexdigest() == FROZEN[name], 'Frozen source bytes differ: ' + name)
    functions = {}
    for name, data in sources.items():
        functions.update({n.name: n for n in ast.parse(data, filename=name).body if isinstance(n, ast.FunctionDef)})
    templates = {'_commit_overlay': COMMIT_TEMPLATE, 'remove_node_lnf': REMOVE_TEMPLATE}
    for name, template in templates.items():
        require(digest(functions[name]) == digest(ast.parse(template).body[0]), 'Whole commit/cleanup differs: ' + name)
    prefix = ast.Module(body=functions['do_dec_reducible_tarjan_lnf'].body[:3], type_ignores=[])
    expected_prefix = ast.Module(body=ast.parse(DELETION_PREFIX_TEMPLATE).body[0].body, type_ignores=[])
    require(digest(prefix) == digest(expected_prefix), 'Actual accepted repair commit prefix differs')
    cleanup_call = ast.parse('remove_node_lnf(n, l[1], l[2])').body[0].value
    node_call = ast.parse('add_node_lnf(n, l[1], l[2])').body[0].value
    for name in ['_red_seq_add', '_red_seq_rem']:
        calls = [n for n in ast.walk(functions[name]) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == 'remove_node_lnf']
        require(len(calls) == 1 and digest(calls[0]) == digest(cleanup_call), 'Actual cleanup caller operands differ: ' + name)
    calls = [n for n in ast.walk(functions['_red_seq_add']) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == 'add_node_lnf']
    require(len(calls) == 1 and digest(calls[0]) == digest(node_call), 'Actual node registration caller operands differ')
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', source, re.M)]
    require(len(roots) == len(set(roots)) == 53, 'Commit/cleanup caller metadata root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'checked_previous_joint_constructor_binding_sha256': hashlib.sha256(previous).hexdigest(), 'preceding_binding_count': 48,
        'frozen_sources': FROZEN, 'whole_templates': templates, 'accepted_deletion_commit_prefix_template': DELETION_PREFIX_TEMPLATE,
        'whole_function_ast_sha256': {n: digest(functions[n]) for n in templates},
        'accepted_deletion_commit_prefix_ast_sha256': digest(prefix),
        'complete_enclosing_functions_ast_sha256': {n: digest(functions[n]) for n in ['do_inc_reducible_tarjan_lnf', 'do_dec_reducible_tarjan_lnf', '_red_seq_add', '_red_seq_rem']},
        'cleanup_call_ast_sha256': digest(cleanup_call), 'node_call_ast_sha256': digest(node_call),
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'finite_necessary_dependency': 'Constructor metadata alone does not prove caller before storage after accepted LNF changes/cleanup. Derive current shapes/owners/tuples/both graph registries from actual commit, cleanup and supported histories, permitting changed counts/header/type contents. This is a finite non-cost source dependency; no runtime layer.',
        'actual_commit_sequence': 'Both overlay slots are read before the record loop. Each current two-slot record is unpacked. None-head lift reads current newloopheads[v] and writes header only then continues. Ordinary head repeats current NONHEADER-or-SELF guard with short circuit, repeats SELF guard, optionally decrements count0, writes REDUCIBLE1, increments count1, then enumerates/writes the current body. Demotion array is read after all records. Each demotion decrements count1 BEFORE first current predecessor membership, writes SELF3/NONHEADER0, REPEATS membership on the produced heap, then optionally increments count0. Normal logical tuple/list/set iterator erasures remain explicit.',
        'metadata_and_outside_frame': 'Exact count slot/dictionary writes and deletes preserve LNF container shapes/owner labels and actual return tuple slots; contents change. Actual counts30/header31/type32 receiver roles derive every OTHER before-owned object/owner frame, including Tree/child/clock/graph payloads, saved snapshots, entries33, d/l/outer tuple34 and private overlay50/51/52. All roles are EXISTING logical allocation annotations, not physical tags or after metadata. SAME operation projection emits chronological write history; result/current storage/frame are conclusions.',
        'accepted_prefix_boundary': 'Actual do_dec curloops allocation, inert nested definition, moved-reference guard, SAME make/whole accepted rehang returned demotes-reference and complete commit derive current storage and outside frame. Private old-object frame is combined with owners/live derived from SAME actual effects, not supplied after interface. This is ONLY the commit PREFIX: do_dec continues to self/forward/common-header/repair dispatch afterward. It does not certify that entire accepted callback or its mathematical correctness.',
        'cleanup_and_registration': 'Actual l[1],l[2] operands are BOTH evaluated before callee effects. Node cleanup deletes header then type on the produced heap; registration writes0 then NONHEADER0. Both supply their own exact write histories/current metadata. Isolated-node/root/graph/DFS guards and the full cleanup caller sequence still require proof; cleanup container preservation is not a desired graph/LNF correctness result.',
        'supported_history_domain': 'Actual joint constructor -> supported commit, accepted deletion repair commit prefix, node registration/cleanup and selected graph mutation chunks derives current joint core/BOTH registries/d tuple/five LNF fields/outer tuple and every slot/call operand. No supplied current LNF/graph ownership interface. Constructor+these histories+ordinary current six-field DFS reads+SAME complete explicit deleting rejection derives current metadata, all before LNF field equality and original DFS reads through either rejecting outcome. This is a supported source-operation history, NOT every whole accepted dispatcher, DFS update, insertion/new-node caller or arbitrary reachable execution.',
        'iteration_qualification': 'Existing finite successful plain integer/native container logical iteration erasures. Current record reads/unpack/body reads and demotion read chronology retained. Before overlay owners from actual make/rehang plus derived outside frame preserve heads/committed/tuple metadata and contents; no desired future iterator certificate. Complete native tuple/unpack/slice/iterator/sort/interpreter/implicit-failure correspondence and all arbitrary unowned/aliased/malformed record domains are NOT certified. Source-manual/AST binding does not imply physical execution correspondence.',
        'whole_actual_commit_metadata_and_outside_owned_fields_proved': True,
        'actual_deletion_repair_commit_PREFIX_metadata_proved': True,
        'actual_LNF_node_cleanup_and_registration_current_metadata_proved': True,
        'constructor_plus_supported_joint_updates_current_metadata_and_rejection_bound': True,
        'all_whole_accepted_callbacks_DFS_new_node_caller_histories_bound': False,
        'all_native_physical_tuple_iteration_source_refinement_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'LNF_COMMIT_CLEANUP_REVIEW.md reviews entire D3/snapshot statement/domain before any further dependency. Both status/review partial, papers incomplete, Goal active/reducible first. Whole statuses advance only entire proof/review, not permanently frozen.',
        'next_scope': 'Actual insertion self/probe/accept/reject control and complete accepted callback/DFS/new-node/cleanup caller composition; deletion dispatch after commit prefix. Bind current LNF/tuple/core/BOTH graph metadata through these whole actual callers, then all remaining exact rollback/bitwise aliases/set-order/UF fallback/dom/auxiliary domains, D1/D2/configuration/general repair correctness/cost. Preserve every native/physical/existence/termination/math correctness/refutation/correction/checker/resource gap.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'LNF_COMMIT_CLEANUP_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Commit/cleanup supported caller metadata binding differs')
    print('Whole commit/cleanup and exact repair commit prefix/caller operands/48 prior bindings passed;53 roots matched;whole accepted callers/D3/snapshot partial')


if __name__ == '__main__':
    main()
