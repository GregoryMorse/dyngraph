"""Bind SAME single caller BODY original six-field default snapshot recovery."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_node_clock_content_binding as preceding
import source_insertion_caller_binding as caller_source

MODULES = ['SourceCallerClockPayloadFrames', 'SourceCallerNodeClockEffects',
           'SourceCallerFreshClockRecovery', 'SourceCallerFreshSnapshotRecovery']
FROZEN = {'lnf/lnf_verify.py': '1bf2a30c04db4af315e9c05901ccf92c7c2f2f7c29ddaebc96556cdc3cd3a094'}
TEMPLATES = {'_red_seq_add': caller_source.CALLER_TEMPLATE, '_crosscheck_rejected_add': caller_source.CROSSCHECK_TEMPLATE}


def products():
    previous = (FORMAL / 'NODE_CLOCK_CONTENT_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous actual DFS clock inverse binding differs')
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
    require(len(roots) == len(set(roots)) == 14, 'Whole single caller-body snapshot root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'preceding_binding_count': 57,
        'checked_previous_DFS_clock_inverse_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'frozen_sources': FROZEN, 'whole_caller_templates': TEMPLATES,
        'whole_caller_ast_sha256': {name: digest(functions[name]) for name in TEMPLATES},
        'actual_enabled_REJECTION_CROSSCHECK': True,
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'finite_necessary_dependency': 'Consecutive DFS clock inverse did not bind actual caller graph/LNF prefixes/tails or intervening capture/restore/crosscheck. Their source-derived clock protection and SAME whole single BODY composition are necessary for original snapshot scope; existing owned regions reused, no runtime layer.',
        'source_clock_protection': 'Exact interval dictionary/rows/reverse roles specialize existing owned frames. Actual graph fresh set allocation/store and ordered deletes protect every original clock object/owner. Actual maintained LNF history evaluates BOTH tuple operands BEFORE ordered writes/deletes and protects actual clock objects/owners. Current receivers/metadata derive from SAME preceding operations.',
        'entire_single_body_clock': 'Actual SourceCallerInsertionRegisterRun both graph stores/d operands/complete DFS add/LNF add computes extended clock contents/order. SAME paired edge/full false probe/restore/enabled mutable crosscheck/withdraw supplies OWN capture-before and restored current interval rows/reverse reads. Same-heap view/raw dictionary uniqueness identifies saved clocks from actual registration results. Actual SourceCallerInsertionCleanupRun graph deletes/d operands/complete DFS remove/LNF delete derives last-fresh one-step postorder/range/current-end key deletes and original interval logical contents/key order plus reverse dictionary contents/order. No fixed old row identity, readonly oracle or supplied middle/after clock/frame/guard/range/branch/owner/interface/history/unchanged-state certificate.',
        'combined_original_snapshot': 'sourceJointCallerConstructor_singleFreshReject_originalSnapshot combines SAME single BODY Tree/LNF/graph proofs and clock recovery, returning original six-field DfsSnapshotReads (child/parent/root_succ/default-none-level/interval/reverse, exact logical contents/key orders), all Tree attributes/five LNF field objects/owners and BOTH graph dictionary contents/key order/references. Actual constructor/supported history derives entry metadata/nonalias; original before snapshot supplies NODUP/complete key-order/read observations, not an after recovery result.',
        'before_domain': 'Finite successful normal logical plain integer values/default use_depth/check_validity False and original.level=None. Ordinary BEFORE fresh Tree/LNF/graph/interval entries and order keys absent, node absent root-child/root_succ lists, original root interval [low,end], reverse[end]=root, end+1/end+2 entries/order keys absent and low≠end+2. Actual source before Jungle/graph/payload/environment and normal remove guards retained. Metadata is not every legal root1/reachable/NoNil/Jungle/clock/graph-LNF-key/order domain or arbitrary successful-run existence.',
        'boundary': 'Entire SINGLE registration/reject/cleanup BODY, not outer CURRENT [a,b] fresh/isolation guard selection, node equals chosen endpoint, repeated/two-fresh-node alternatives or all original callers. Original graph-set membership/domain remains. Logical row contents/order do not equal old row references/detached aliases/bitwise/whole heap/native set-order state; fresh private/row/set objects can remain. Enabled depth/check callbacks, malformed/bool-int/custom/unowned aliases/concurrent/implicit failure/native/physical interpreter/existence/termination/math verdict correspondence remains.',
        'whole_single_actual_caller_body_clock_content_order_inverse_proved': True,
        'SAME_single_body_original_six_default_DFS_snapshot_fields_proved': True,
        'SAME_body_Tree_five_LNF_fields_and_both_graph_dictionary_inverse_combined': True,
        'constructor_history_derives_body_entry_metadata_and_graph_nonalias': True,
        'middle_or_after_clock_frame_range_branch_guard_or_state_assumed': False,
        'two_fresh_nodes_shifted_range_and_clock_inverse_closed': False,
        'outer_guard_selection_two_endpoint_composition_closed': False,
        'original_preregistration_graph_membership_and_legal_domain_closed': False,
        'probe_apply_idempotence_assumed': False,
        'full_native_physical_interpreter_sort_exception_source_refinement_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'CALLER_CLOCK_BODY_REVIEW.md reviews WHOLE D3/snapshot/source/domain before another dependency. Whole statuses/reviews partial, advance only entire proof/review. Both papers incomplete, Goal active/reducible first.',
        'next_scope': 'Actual two-fresh-node longer range/preorder-postorder/current-end/order composition in CURRENT [a,b] cleanup order. Then outer current [a,b] guards/repeated/two-node selection and original paired graph/LNF/key/order/root1/reachable/NoNil/Jungle/clock domain; accepted deletion dispatcher after repair/commit prefix. All other caller/optional-depth/bitwise/old-alias/native set-order/UF/native/physical/error/existence/termination/math acceptance/D1/D2/configuration/repair/cost/refutation/correction clauses retained.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'CALLER_CLOCK_BODY_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Whole single caller-body clock/snapshot/domain binding differs')
    print('Frozen whole enabled caller/crosscheck and57 prior bindings passed;14 roots matched;two-node/outer/whole-domain gaps partial')


if __name__ == '__main__':
    main()
