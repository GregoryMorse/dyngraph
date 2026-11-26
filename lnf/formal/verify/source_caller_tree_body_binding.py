"""Bind the entire single fresh caller BODY Tree/LNF/graph recovery scope."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_dfs_node_tree_binding as preceding
import source_insertion_caller_binding as caller_source

MODULES = ['SourceCallerNodeTreeEffects', 'SourceCallerFreshTreeRecovery', 'SourceCallerFreshTreeLnfGraphRecovery']
FROZEN = {'lnf/lnf_verify.py': '1bf2a30c04db4af315e9c05901ccf92c7c2f2f7c29ddaebc96556cdc3cd3a094'}
TEMPLATES = {'_red_seq_add': caller_source.CALLER_TEMPLATE, '_crosscheck_rejected_add': caller_source.CROSSCHECK_TEMPLATE}


def products():
    previous = (FORMAL / 'DFS_NODE_TREE_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous complete DFS Tree/restore binding differs')
    raw = (REPO / 'lnf/lnf_verify.py').read_bytes()
    require(hashlib.sha256(raw).hexdigest() == FROZEN['lnf/lnf_verify.py'], 'Frozen caller source differs')
    parsed = ast.parse(raw)
    functions = {n.name: n for n in parsed.body if isinstance(n, ast.FunctionDef)}
    for name, template in TEMPLATES.items():
        require(digest(functions[name]) == digest(ast.parse(template).body[0]), 'Whole actual caller differs: ' + name)
    flags = [n for n in parsed.body if isinstance(n, ast.Assign)
             and any(isinstance(t, ast.Name) and t.id == 'REJECTION_CROSSCHECK' for t in n.targets)]
    require(len(flags) == 1 and isinstance(flags[0].value, ast.Constant) and flags[0].value.value is True,
            'Enabled insertion crosscheck flag differs')
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', source, re.M)]
    require(len(roots) == len(set(roots)) == 7, 'Whole single caller-body Tree root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'preceding_binding_count': 55,
        'checked_previous_DFS_Tree_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'frozen_sources': FROZEN, 'whole_caller_templates': TEMPLATES,
        'whole_caller_ast_sha256': {name: digest(functions[name]) for name in TEMPLATES},
        'actual_enabled_REJECTION_CROSSCHECK': True,
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'finite_necessary_dependency': 'The previous DFS/reject/DFS inverse omitted surrounding graph/LNF prefixes/tails. Actual registration and cleanup write those fields in source order. Deriving their Tree payload protection and combining SAME entire single BODY recovery is necessary for the original caller scope; no runtime layer.',
        'source_prefix_and_tail': 'Actual succ[n]=set() then pred[n]=set() allocations/stores derive every old Tree object/owner frame; actual ordered graph deletes before DFS remove derive their own frames/current metadata. Source LNF add/remove history evaluates BOTH tuple operands BEFORE ordered header/type writes/deletes and derives every other Tree object/owner protection. Current source metadata follows SAME preceding operations, never an after ownership interface.',
        'entire_single_body': 'Actual SourceCallerInsertionRegisterRun (both graph set stores/d operands/complete DFS node add/LNF add), paired edge add, SAME full rejecting probe/restore/enabled mutable crosscheck/withdraw, then SourceCallerInsertionCleanupRun (ordered graph deletes/d operands/complete DFS node remove/LNF remove). Recovers original logical child contents/key order, parent dictionary object/contents/key order, root_succ array object and ALL Tree attributes. Current restored row addresses derive from SAME actual reads; no fixed old row or desired after contents/frame/guard/interface/ownership/history/unchanged-state/accepted oracle certificate.',
        'combined_constructor_history': 'sourceJointCallerConstructor_singleFreshReject_treeLnfGraphData combines SAME entire single BODY Tree inverse with preserved original five LNF field objects/owners and BOTH graph dictionary contents/key order/references inverse. Origin live plus actual constructor/supported whole insertion history derives current joint metadata and constructor allocation freshness derives graph dictionary nonalias. Ordinary BEFORE Tree/LNF/graph absent entries/order keys and absent node in root-child/root_succ lists remain explicit.',
        'boundary': 'This is the entire SINGLE registration/reject/cleanup BODY, not a proof of outer current [a,b] key/isolation guard selection, node equals chosen endpoint, repeated/two-node alternatives or every legal reachable caller. Interval/reverse CONTENT inverse and original pre-registration graph-set membership/domain remain. Child logical data/order does not equate old row identities or detached aliases; fresh private/row/set allocations remain. No whole heap/bitwise/native enumeration equality.',
        'domain': 'Finite successful normal logical plain integer values/default use_depth/check_validity False. Actual successful source remove and source before Jungle/graph/payload/environment observations remain; constructor shape metadata does not imply valid root1/reachable/NoNil/Jungle/clock/graph-LNF-key/order data or successful-run existence. Enabled depth/callbacks, malformed/bool-int/custom/unowned-alias/concurrent/implicit-failure/native physical interpreter/existence/termination/math verdict correspondence remain.',
        'entire_single_actual_registration_reject_cleanup_BODY_Tree_inverse_proved': True,
        'SAME_body_Tree_five_LNF_fields_and_both_graph_dictionary_inverse_combined': True,
        'constructor_history_derives_body_entry_metadata_and_graph_nonalias': True,
        'whole_block_after_guard_or_frame_assumed': False,
        'whole_original_caller_Tree_clock_recovery_closed': False,
        'clock_content_inverse_closed': False,
        'outer_guard_selection_two_endpoint_composition_closed': False,
        'original_preregistration_graph_membership_and_legal_domain_closed': False,
        'probe_apply_idempotence_assumed': False,
        'full_native_physical_interpreter_sort_exception_source_refinement_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'CALLER_TREE_BODY_REVIEW.md reviews WHOLE D3/snapshot/source/domain before another dependency. Whole statuses/reviews partial, advance only entire proof/review. Both papers incomplete, Goal active/reducible first.',
        'next_scope': 'Actual appended/shifted interval/reverse CONTENT inverse, including root end/source range/preorder-postorder/current-end key deletes/order. Then outer current [a,b] guards/repeated/two-node composition and original paired graph/LNF/key/order/root1/reachable/NoNil/Jungle/clock domain; accepted deletion dispatcher after repair/commit prefix. All other caller/bitwise/old-alias/native set-order/UF/native/physical/error/existence/termination/math acceptance/D1/D2/configuration/repair/cost/refutation/correction clauses retained.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'CALLER_TREE_BODY_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Whole single caller-body Tree/domain binding differs')
    print('Frozen whole enabled caller/crosscheck and55 prior bindings passed;7 roots matched;clock/outer/domain gaps partial')


if __name__ == '__main__':
    main()
