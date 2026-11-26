"""Bind SAME actual two-fresh-node caller original six-field default snapshot."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_two_fresh_clock_binding as preceding
from source_two_fresh_clock_binding import FROZEN, TEMPLATES

MODULES = ['SourceCallerPresentTreeCleanup', 'SourceCallerTwoFreshTreeRecovery',
           'SourceTwoFreshDictionaryRecovery', 'SourceCallerTwoFreshLnfRecovery',
           'SourceCallerTwoFreshGraphRecovery', 'SourceCallerTwoFreshSnapshotRecovery']


def products():
    previous = (FORMAL / 'TWO_FRESH_CLOCK_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous actual two-body clock binding differs')
    ast_hashes = {}
    for path, frozen in FROZEN.items():
        raw = (REPO / path).read_bytes()
        require(hashlib.sha256(raw).hexdigest() == frozen, 'Frozen source differs: ' + path)
        parsed = ast.parse(raw)
        functions = {n.name: n for n in parsed.body if isinstance(n, ast.FunctionDef)}
        ast_hashes[path] = {}
        for name, template in TEMPLATES[path].items():
            require(digest(functions[name]) == digest(ast.parse(template).body[0]), 'Complete source helper differs: ' + name)
            ast_hashes[path][name] = digest(functions[name])
        if path == 'lnf/lnf_verify.py':
            flags = [n for n in parsed.body if isinstance(n, ast.Assign)
                     and any(isinstance(t, ast.Name) and t.id == 'REJECTION_CROSSCHECK' for t in n.targets)]
            require(len(flags) == 1 and isinstance(flags[0].value, ast.Constant) and flags[0].value.value is True,
                    'Enabled rejection crosscheck flag differs')
    roots = []
    for module in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (module + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + n for n in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', source, re.M)]
    require(len(roots) == len(set(roots)) == 12, 'Two-fresh snapshot root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'preceding_binding_count': 59,
        'checked_previous_two_body_clock_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'frozen_sources': FROZEN, 'whole_source_templates': TEMPLATES,
        'whole_source_ast_sha256': ast_hashes, 'actual_enabled_REJECTION_CROSSCHECK': True,
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'finite_necessary_dependency': 'Two-body clocks omitted original Tree/LNF/graph data/order. First-node cleanup must remove the CURRENT root-list position before second-node cleanup; full original snapshot clause requires all six fields and surrounding source dictionaries. Existing source/owned primitives reused; no runtime layer.',
        'Tree_recovery': 'Actual present virtual root edge removal returns current list erase at ANY present position. Complete DFS range/reverse/interval tail and graph/LNF caller prefixes/tails derive Tree protection/effects. SAME a,b registration produces double child/parent/root_succ contents/order; own capture-before and same-heap dictionary/list uniqueness identify actual restore CURRENT rows. a then b cleanup derives original child logical rows/key order, parent dictionary contents/order, root_succ list and Tree attributes.',
        'LNF_recovery': 'Actual BOTH tuple operands precede each header/type write/delete. Ordered two fresh-key writes then first/second deletes cancel from original absent entries/order; generic intermediate-frame algebra is composed using actual register prefixes, actual reject/probe/restore/enabled mutable crosscheck/withdraw and actual cleanup prefixes. All five original LNF objects/owners recover; whole caller takes no supplied middle/after frame.',
        'graph_recovery': 'Actual fresh native graph set allocations/store, complete DFS and LNF tails derive exact successor/predecessor dictionaries. Actual rejecting path preserves dictionary objects through inserted/withdrawn edge mutations. Ordered a then b key deletes derive original BOTH dictionary contents/key order/references. Actual constructor derives successor/predecessor dictionary nonalias; no desired nonalias after interface.',
        'combined_original_snapshot': 'sourceJointCallerConstructor_twoFreshReject_originalSnapshot composes SAME actual init/supported history, complete a,b registration, paired edge add, full false probe/own capture/restore/enabled mutable crosscheck/withdraw and a,b cleanup. Previous two-body clock theorem plus new Tree/LNF/graph results recover all original six default DfsSnapshotReads: children/parents/root_succ/none-level/intervals/reverse, exact logical contents/key orders and original NODUP/complete key observations; Tree attributes/five LNF objects-owners/BOTH graph dictionary contents-order-references. Metadata is derived from actual constructor/history.',
        'ordinary_before_domain': 'Finite successful normal plainInt/default depth/check False, original.level=None. Distinct a,b; original Tree/LNF/graph/interval entries and key orders lack both; root children/root_succ lists lack both; root interval=[low,end], reverse[end]=root, end+1..end+4 reverse entries/order absent; low!=end+2/end+4. Original snapshot reads include child/interval NODUP and complete key orders. Ordinary BEFORE reads, not desired after recovery; full legal reachable root1/NoNil/Jungle/clock/paired graph-LNF-key/order validity still needs derivation.',
        'boundary': 'Entire TWO actual BODY original snapshot recovery, not outer CURRENT [a,b] selected endpoint/fresh/isolation/repeated-node/skip alternatives. Original graph-set membership remains. Snapshot logical contents/order do not recover old row addresses/detached aliases/bitwise/whole heap/native set order; fresh objects can remain. Whole accepted deletion dispatcher, optional-depth/check callbacks and native/physical/error/existence/termination/math acceptance remain.',
        'SAME_two_body_original_six_default_DFS_snapshot_fields_proved': True,
        'SAME_body_Tree_five_LNF_fields_and_both_graph_dictionary_inverse_combined': True,
        'actual_present_root_list_position_and_a_then_b_contents_order_derived': True,
        'constructor_history_derives_body_entry_metadata_and_graph_nonalias': True,
        'middle_or_after_clock_frame_range_branch_guard_or_state_assumed': False,
        'outer_guard_selection_two_endpoint_composition_closed': False,
        'original_preregistration_graph_membership_and_legal_domain_closed': False,
        'probe_apply_idempotence_assumed': False,
        'mathematical_acceptance_oracle_correctness_proved': False,
        'full_native_physical_interpreter_sort_exception_source_refinement_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'TWO_FRESH_SNAPSHOT_REVIEW.md reviews WHOLE D3/snapshot/source/domain before another dependency. Whole statuses/reviews partial and advance only entire scope/proof/review; both papers incomplete, Goal active/reducible first.',
        'next_scope': 'Actual outer CURRENT [a,b] fresh/isolation/repeated/two-node/skip guard selection and original paired graph-set membership/graph-LNF-key/root1/reachable/NoNil/Jungle/clock legal validity, then whole accepted deletion dispatch. Preserve all other caller/optional-depth/D1/D2/configuration/repair/cost/evidence/irreducible/refutation/correction/physical clauses.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'TWO_FRESH_SNAPSHOT_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Exact two-fresh snapshot source/domain binding differs')
    print('Frozen complete DFS node/caller helpers and59 prior bindings passed;12 roots matched;two-body six default fields closed, whole scopes partial')


if __name__ == '__main__':
    main()
