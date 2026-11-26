"""Bind fresh LNF/graph key recovery to actual registration and cleanup bodies."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_insertion_recovery_binding as preceding

MODULES = ['SourceFreshContainerInverse', 'SourceCallerNodeGraphFrames',
           'SourceFreshLnfNodeRecovery', 'SourceFreshGraphNodeRecovery']
TEMPLATES = {
    'add_node_dfs': '''
def add_node_dfs(dfs_tree, dfs_int, dfs_revint, n):
    dfs_tree.add_node(n)
    dfs_tree.add_edge(dfs_tree.virtual_root, n)
    l = dfs_int[dfs_tree.virtual_root][1]
    dfs_int[n] = [l, l + 1]; dfs_revint[l] = dfs_revint[l + 1] = n
    dfs_int[dfs_tree.virtual_root][1] += 2; dfs_revint[dfs_int[dfs_tree.virtual_root][1]] = dfs_tree.virtual_root
''',
    'remove_node_dfs': '''
def remove_node_dfs(dfs_tree, dfs_int, dfs_revint, n):
    dfs_tree.remove_edge(dfs_tree.virtual_root, n)
    dfs_tree.remove_node(n)
    for i in range(dfs_int[n][1]+1, dfs_int[dfs_tree.virtual_root][1]+1):
        if dfs_int[dfs_revint[i]][0] == i: dfs_int[dfs_revint[i]][0] -= 2
        else: dfs_int[dfs_revint[i]][1] -= 2
        dfs_revint[i-2] = dfs_revint[i]
    del dfs_revint[dfs_int[dfs_tree.virtual_root][1]+1]; del dfs_revint[dfs_int[dfs_tree.virtual_root][1]+2]
    del dfs_int[n]
''',
    'add_node_lnf': '''
def add_node_lnf(n, loopheaders, looptypes):
    loopheaders[n] = 0
    looptypes[n] = NONHEADER
''',
    'remove_node_lnf': '''
def remove_node_lnf(n, loopheaders, looptypes):
    del loopheaders[n]
    del looptypes[n]
'''
}
FROZEN = {'dfs.py': '46d6bb1f3fef0bac00701691f464bab92729156d3c08ca32b91e1d498f5c2f4c',
          'lnf/lnf_common.py': '8b4bc55d67b8b4599ff4395fb497c39974d113d9b39ede0708127ab524178f70'}


def products():
    previous = (FORMAL / 'INSERTION_RECOVERY_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous insertion recovery binding differs')
    functions = {}
    for path, expected in FROZEN.items():
        raw = (REPO / path).read_bytes()
        require(hashlib.sha256(raw).hexdigest() == expected, 'Frozen node source differs: ' + path)
        functions.update({n.name: n for n in ast.parse(raw).body if isinstance(n, ast.FunctionDef)})
    for name, template in TEMPLATES.items():
        require(digest(functions[name]) == digest(ast.parse(template).body[0]), 'Whole actual node helper differs: ' + name)
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', source, re.M)]
    require(len(roots) == len(set(roots)) == 26, 'Fresh node-key recovery root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'preceding_binding_count': 52,
        'checked_previous_insertion_recovery_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'frozen_sources': FROZEN, 'whole_node_templates': TEMPLATES,
        'whole_node_ast_sha256': {name: digest(functions[name]) for name in TEMPLATES},
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'finite_necessary_dependency': 'Fresh registration adds LNF/graph keys BEFORE capture. Saved pre-probe equality alone cannot recover operation-entry keys after cleanup. Direct dictionary/list inverses and actual DFS graph frames are necessary for this exact source caller clause; no runtime layer.',
        'primitive_inverses': 'Actual fresh dictionary write followed by delete recovers original complete dictionary contents/key order on ordinary before absent entry and absent order-key. Actual append/remove recovers original list/order on ordinary before absent element. Pure object-frame parameters are intermediate algebraic lemmas; whole caller-body composition derives them from actual operations, never accepts a desired after frame.',
        'actual_DFS_graph_protection': 'Complete SAME default Tree node add/virtual edge/interval allocation/chained reverse writes/root+=2/final reverse store and complete remove/clock-shift range/current-end reverse deletes/interval delete derive graph5/6 frames. Generic maintained history permits graph mutations and is not used as a graph-frame certificate. Current receivers and roles follow SAME primitive source operations.',
        'single_body_block': 'Actual SourceCallerInsertionRegisterRun (successor empty-set allocate/store then predecessor then d operands/whole DFS node add/LNF add), paired edge add, SAME full rejecting probe/restore/enabled mutable crosscheck/withdraw, then actual SourceCallerInsertionCleanupRun (ordered succ/pred delete/d operands/whole DFS remove/LNF remove). This is a single registration/cleanup BODY block; proof does not derive outer key/isolation guards, node equals selected endpoint, all [a,b] loop alternatives or two-node composition.',
        'LNF_fields': 'BOTH tuple operands read before actual header/type writes and before actual deletes. Source effect-derived prefix frames protect all five LNF fields across graph/DFS prefixes, SAME rollback and DFS cleanup. Fresh header/type writes then deletes recover original dictionary objects/contents/key orders; counts/entries/tuple and owners recover too. No read-only-oracle premise, probe/apply equality or supplied whole-block after owner/interface/frame/data/guard/history/unchanged-state certificate.',
        'graph_dictionary_fields': 'Actual fresh set allocations protect every old dictionary object. Stores append fresh node keys; actual DFS/LNF tails and reject rollback derive intervening dictionary frames/current metadata. Ordered succ/pred deletes cancel actual stores, then whole DFS/LNF cleanup derives graph5/6 protection. Both original graph dictionary objects/contents/key order/references recover. This does not establish every original graph-set membership relative to pre-registration without the remaining paired/absence domain; prior separated membership proof remains unchanged.',
        'constructor_history_binding': 'sourceJointCallerConstructor_singleFreshReject_keys derives current joint metadata from entry StorageLive plus SAME actual constructor/supported whole insertion history. Graph dictionary nonalias derives from SAME actual constructor allocation freshness, not a supplied separation interface. Ordinary original dictionary contents/entry absence/order-key absence stay explicit; legal graph/LNF key-domain alignment and order validity are not inferred from shape metadata.',
        'domain': 'Finite successful normal logical default Tree flags (use_depth/check_validity False), plain integer keys and normal enabled rejection/crosscheck; actual before graph/Jungle/payload/environment domains retained in source run. Ordinary original LF/graph entries lack node and key orders lack node. Typed metadata may cover broader logical shapes; arbitrary malformed/bool-int/custom/unowned-alias/concurrent/implicit-failure and physical tuple/argument/iterator/sort/exception/interpreter domains remain unproved. Entry StorageLive is not a supplied current owner certificate. Generic constructor root includes metadata cases without asserting valid real-root Jungle; literal caller root1 remains the legal-domain job.',
        'single_registration_reject_cleanup_body_LNF_and_graph_keys_recovery_proved': True,
        'complete_DFS_node_operations_derive_graph_frames': True,
        'constructor_history_derives_current_metadata_and_graph_dictionary_nonalias': True,
        'whole_block_after_guard_or_frame_assumed': False,
        'fresh_Tree_clock_content_inverse_closed': False,
        'outer_guard_selection_two_endpoint_composition_closed': False,
        'original_preregistration_graph_membership_and_legal_domain_closed': False,
        'probe_apply_idempotence_assumed': False,
        'mathematical_acceptance_oracle_correctness_proved': False,
        'full_native_physical_interpreter_sort_exception_source_refinement_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'FRESH_NODE_KEYS_REVIEW.md reviews exact whole D3/snapshot/body/domain before another dependency. Whole statuses/reviews partial; they advance only after entire proof/review, not permanently frozen. Both papers incomplete, Goal active/reducible first.',
        'next_scope': 'Actual fresh Tree child/parent/root/depth and appended/shifted interval/reverse CONTENT inverse, actual outer guard selection/[a,b] repeated/two-endpoint composition and original paired graph-set membership/key-domain validity. Derive root1/reachable/NoNil/clock/Jungle ordinary before domain, then accepted deletion dispatcher after repair commit prefix. Preserve all other caller/bitwise/alias/set-order/UF fallback/native/physical/error/existence/termination/math correctness/D1/D2/configuration/repair/cost/refutation/correction/checker/resource clauses.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'FRESH_NODE_KEYS_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Fresh node-key source/body/domain binding differs')
    print('Frozen whole DFS/LNF node helpers and52 prior bindings passed;26 roots matched;Tree/clock/outer-loop/whole-domain gaps partial')


if __name__ == '__main__':
    main()
