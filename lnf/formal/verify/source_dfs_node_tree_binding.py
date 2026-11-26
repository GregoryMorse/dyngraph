"""Bind complete DFS node Tree effects and exact restore-fragment scope."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_fresh_tree_data_binding as preceding
import source_fresh_node_keys_binding as node_source

MODULES = ['SourceNodeClockTreeFrames', 'SourceDfsNodeTreeData', 'SourceFreshDfsTreeRestoreRecovery']
TEMPLATES = {name: node_source.TEMPLATES[name] for name in ['add_node_dfs', 'remove_node_dfs']}
FROZEN = {'dfs.py': '46d6bb1f3fef0bac00701691f464bab92729156d3c08ca32b91e1d498f5c2f4c'}


def products():
    previous = (FORMAL / 'FRESH_TREE_DATA_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous Tree method content binding differs')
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
    require(len(roots) == len(set(roots)) == 14, 'Complete DFS Tree payload root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'preceding_binding_count': 54,
        'checked_previous_Tree_content_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'frozen_sources': FROZEN, 'whole_DFS_node_templates': TEMPLATES,
        'whole_DFS_node_ast_sha256': {name: digest(functions[name]) for name in TEMPLATES},
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'finite_necessary_dependency': 'Saved DFS data includes fresh registered nodes. Actual complete DFS node Tree effects and source reject/restore/cleanup composition are necessary to recover original pre-DFS-add Tree contents. Existing OwnedTreeFrame and source primitives reused; no runtime layer.',
        'complete_node_effects': 'Actual default node add/virtual edge/interval fresh store/chained reverse writes/root-end +=2/final RHS-before-LHS reverse write derive child and parent data/key order, root_succ appended contents and unchanged Tree attributes. Actual virtual remove/normal node guard/deletes/root-child first-remove/full current range/preorder-postorder branch/reverse current-end deletes/final interval delete derive corresponding Tree payloads. Every clock tail protects ALL old Tree roles/owners; current row addresses and roles derive from SAME operations.',
        'restore_fragment': 'SourceFreshDfsReject_treeData composes actual complete DFS add, paired caller edge insertion, SAME full rejecting probe/restore/enabled mutable offline crosscheck/withdraw, then actual complete DFS remove. Capture-before data is extracted from actual rollback run; same-heap view uniqueness identifies actual added Tree contents; restored CURRENT child row references derive from SAME six-field source reads. Output original logical child contents/key order, parent dictionary object/contents/key order, root_succ array object and all Tree attributes plus current joint metadata. No fixed old child row references, read-only oracle, probe/apply idempotence or supplied middle/after contents/frame/guard/ownership/interface/history/unchanged-state/accepted verdict certificate.',
        'constructor_history_binding': 'Actual joint constructor plus supported whole insertion history derives fragment-entry memory. Ordinary entry field/reference/root/absence/order observations remain inputs; generic shape metadata does not establish every legal reachable Jungle/root1/NoNil/clock domain.',
        'boundary': 'DFS/reject/DFS FRAGMENT begins immediately before DFS node add and ends immediately after DFS node remove. Surrounding graph/LNF registration/cleanup prefixes/tails and current [a,b] fresh/isolation guards, repeated/two-node selection are not included. Actual caller AST/control/snapshot/restore enabled crosscheck binding retained recursively, but this fragment is not full original caller recovery. Interval/reverse CONTENT inverse remains open. Restored child rows can be new allocations; no whole heap/bitwise/detached-alias/native set-enumeration equality.',
        'domain': 'Finite successful normal logical plain integer values/default use_depth/check_validity False. Ordinary BEFORE fresh child/parent entry and order-key absence and node absent in root-child/root_succ lists; actual before source reads and actual successful normal remove guards. Arbitrary malformed/bool-int/custom/unowned aliases/concurrent/implicit failure, enabled depth/callbacks, native interpreter/existence/termination/math verdict correspondence remain. No successful-run existence inferred from metadata alone.',
        'complete_default_DFS_node_Tree_payload_effects_proved': True,
        'actual_DFS_reject_restore_DFS_fragment_Tree_content_inverse_proved': True,
        'constructor_history_derives_fragment_entry_metadata': True,
        'whole_block_after_guard_or_frame_assumed': False,
        'whole_original_caller_Tree_clock_recovery_closed': False,
        'clock_content_inverse_closed': False,
        'outer_guard_selection_two_endpoint_composition_closed': False,
        'original_preregistration_graph_membership_and_legal_domain_closed': False,
        'probe_apply_idempotence_assumed': False,
        'full_native_physical_interpreter_sort_exception_source_refinement_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'DFS_NODE_TREE_REVIEW.md reviews WHOLE D3/snapshot/source/domain before another dependency. Whole statuses/reviews partial, advance only entire proof/review. Both papers incomplete, Goal active/reducible first.',
        'next_scope': 'Actual surrounding graph/LNF registration/cleanup prefix/tail Tree payload transport and whole single BODY Tree recovery; actual interval/reverse CONTENT inverse. Then outer current [a,b] guards/repeated/two-node composition and original paired graph/LNF/key/order/root1/reachable/NoNil/Jungle/clock domain; accepted deletion dispatcher after repair/commit prefix. All other caller/bitwise/old-alias/native set-order/UF/native/physical/error/existence/termination/math acceptance/D1/D2/configuration/repair/cost/refutation/correction clauses retained.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'DFS_NODE_TREE_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Complete DFS node/restore fragment binding differs')
    print('Frozen complete DFS node helpers and54 prior bindings passed;14 roots matched;whole caller/clock/domain gaps partial')


if __name__ == '__main__':
    main()
