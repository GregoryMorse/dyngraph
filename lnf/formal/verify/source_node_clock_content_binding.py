"""Bind actual complete DFS fresh-node clock contents, range and key inverse."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_caller_tree_body_binding as preceding
import source_fresh_node_keys_binding as node_source

MODULES = ['SourceNodeClockPayloadPrimitives', 'SourceTreeNodeClockPayloadFrames',
           'SourceNodeClockAddData', 'SourceNodeClockRemovePostData', 'SourceNodeClockTailInverse']
TEMPLATES = {name: node_source.TEMPLATES[name] for name in ['add_node_dfs', 'remove_node_dfs']}
FROZEN = {'dfs.py': '46d6bb1f3fef0bac00701691f464bab92729156d3c08ca32b91e1d498f5c2f4c'}


def products():
    previous = (FORMAL / 'CALLER_TREE_BODY_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous entire caller-body Tree binding differs')
    raw = (REPO / 'dfs.py').read_bytes()
    require(hashlib.sha256(raw).hexdigest() == FROZEN['dfs.py'], 'Frozen DFS node source differs')
    functions = {n.name: n for n in ast.parse(raw).body if isinstance(n, ast.FunctionDef)}
    for name, template in TEMPLATES.items():
        require(digest(functions[name]) == digest(ast.parse(template).body[0]), 'Whole actual DFS node helper differs: ' + name)
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', source, re.M)]
    require(len(roots) == len(set(roots)) == 24, 'Actual fresh clock content root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'preceding_binding_count': 56,
        'checked_previous_caller_body_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'frozen_sources': FROZEN, 'whole_DFS_node_templates': TEMPLATES,
        'whole_DFS_node_ast_sha256': {name: digest(functions[name]) for name in TEMPLATES},
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'finite_necessary_dependency': 'Original caller recovery after fresh registration requires interval/reverse content/key-order inverse in addition to Tree/LNF/graph keys. Actual full DFS methods, root-end and range semantics are necessary for that exact clause. Existing storage/region primitives reused; no runtime layer.',
        'add_contents': 'Actual Tree node/virtual edge methods derive all old non-Tree object/owner protection. Actual current root end determines new [end,end+1] row allocation/store; chained reverse writes overwrite root end with node, append end+1; repeated augmented root/current row reads derive root end+=2 and final RHS-before-LHS reverse[end+2]=root. Exact full interval data/key order and reverse dictionary/key order derived from ordinary BEFORE data/absence, not supplied after clocks.',
        'remove_contents': 'For the last fresh appended node, actual current node/root end reads derive range index=end+2 and limit=end+3. Actual run cannot be done initially; exactly one source step and termination are derived. Ordinary rootPre≠end+2 rules out preorder; actual postorder current reads derive root post-=2 and reverse[index-2]=reverse[index]. Current root data independently derives BOTH final reverse delete keys end+1/end+2, then interval-node delete. Original full logical interval data/key order and reverse dictionary contents/key order recover.',
        'paired_binding': 'sourceAddRemoveFreshNodeDfs_clockData composes consecutive SAME full default DFS methods; middle clock data/order come from actual add theorem. sourceJointCallerConstructor_freshDfsClockData derives method-entry metadata from origin live plus actual constructor/supported history, without current owner interface. No middle/after contents/frame/range/branch/guard/owner/interface/history/unchanged-state/correct oracle/idempotence certificate.',
        'before_domain': 'Ordinary original interval data lacks node; interval key order lacks node; root row is [low,end]; original reverse[end]=root and end+1/end+2 entries/key orders absent; low≠end+2. Plain integer logical keys, finite successful normal runs/default use_depth/check_validity False. These facts have not yet been derived for every legal reachable root1/NoNil/Jungle/clock/caller domain. Normal remove guards remain in its actual source run; arbitrary successful-run existence is not inferred.',
        'boundary': 'This is CONSECUTIVE full DFS node-method clock inverse, not intervening caller capture/restore/graph/LNF registration/cleanup composition or two-fresh-node longer range inverse. Interval logical contents/order do not imply old row identities after copy restore, bitwise/whole heap/detached-alias/native set-order equality. Fresh private/row/set allocations may remain. Actual general range steps stay in frozen source semantics; only last-fresh one-step inverse is closed here.',
        'actual_complete_default_DFS_add_clock_contents_and_order_proved': True,
        'actual_last_fresh_remove_range_postorder_and_current_end_deletes_derived': True,
        'consecutive_actual_full_DFS_node_clock_content_order_inverse_proved': True,
        'constructor_history_derives_method_entry_metadata': True,
        'middle_or_after_clock_frame_range_branch_or_state_assumed': False,
        'whole_single_caller_body_clock_inverse_closed': False,
        'two_fresh_nodes_shifted_range_and_clock_inverse_closed': False,
        'outer_guard_selection_two_endpoint_composition_closed': False,
        'original_preregistration_graph_membership_and_legal_domain_closed': False,
        'probe_apply_idempotence_assumed': False,
        'full_native_physical_interpreter_sort_exception_source_refinement_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'NODE_CLOCK_CONTENT_REVIEW.md reviews WHOLE D3/snapshot/source/domain before another dependency. Whole statuses/reviews partial, advance only entire proof/review. Both papers incomplete, Goal active/reducible first.',
        'next_scope': 'Actual intervening caller capture/restore/current fresh row and graph/LNF registration/cleanup clock payload transport; complete SINGLE BODY original clock inverse. Then actual two-fresh-node longer range/preorder-postorder/current-end/order composition and outer CURRENT [a,b] guards/repeated/two-node/paired graph/LNF/key/order/root1/reachable/NoNil/Jungle/clock domain; accepted deletion dispatcher. All other caller/optional-depth/bitwise/alias/native set-order/UF/native/physical/error/existence/termination/math acceptance/D1/D2/configuration/repair/cost/refutation/correction clauses retained.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'NODE_CLOCK_CONTENT_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Actual clock content/range/domain binding differs')
    print('Frozen complete DFS node helpers and56 prior bindings passed;24 roots matched;caller/two-node/whole-domain gaps partial')


if __name__ == '__main__':
    main()
