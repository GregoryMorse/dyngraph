"""Bind exact two-fresh-node actual caller-body clock recovery, not whole scope."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_caller_clock_body_binding as preceding
import source_fresh_node_keys_binding as nodes
import source_insertion_caller_binding as caller

MODULES = ['SourceNodeClockThreeRangeData', 'SourceNodeClockFirstOfTwo',
           'SourceCallerTwoNodeClockEffects', 'SourceCallerTwoFreshClockRecovery']
FROZEN = {'dfs.py': '46d6bb1f3fef0bac00701691f464bab92729156d3c08ca32b91e1d498f5c2f4c',
          'lnf/lnf_verify.py': '1bf2a30c04db4af315e9c05901ccf92c7c2f2f7c29ddaebc96556cdc3cd3a094'}
TEMPLATES = {'dfs.py': {n: nodes.TEMPLATES[n] for n in ['add_node_dfs', 'remove_node_dfs']},
             'lnf/lnf_verify.py': {'_red_seq_add': caller.CALLER_TEMPLATE,
                                 '_crosscheck_rejected_add': caller.CROSSCHECK_TEMPLATE}}


def products():
    previous = (FORMAL / 'CALLER_CLOCK_BODY_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous single actual body six-field binding differs')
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
    require(len(roots) == len(set(roots)) == 10, 'Two-fresh clock root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'preceding_binding_count': 58,
        'checked_previous_single_body_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'frozen_sources': FROZEN, 'whole_source_templates': TEMPLATES,
        'whole_source_ast_sha256': ast_hashes, 'actual_enabled_REJECTION_CROSSCHECK': True,
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'finite_necessary_dependency': 'Actual [a,b] cleanup removes first-added node before second. One-step last-fresh inverse cannot cover three-event shifting; this exact clock dependency is necessary for original caller snapshot scope. Existing storage/source frames reused; no runtime layer.',
        'registration': 'SAME complete actual register a then b bodies derive nested interval updates, b=[end+2,end+3], root=[low,end+4], reverse end/end+1=a,end+2/end+3=b,end+4=root and appended key orders. Source graph allocations and both LNF tuple operands-before-writes retained. Second current absence/root/reverse facts derive from first effects.',
        'first_cleanup': 'Actual complete remove a body derives range start=end+2 and limit=end+5. Actual run forces exactly three steps: b preorder-=2; CURRENT b preorder is end, so b postorder-=2; root postorder-=2 from ordinary low!=end+4. Each current row/read/reverse RHS/store and target presence derives through preceding effects. Both independent CURRENT root-end reads give reverse delete keys end+3/end+4; deleting interval a derives exactly single fresh b contents/order. No range/branch/after-state certificate.',
        'same_two_body_recovery': 'Complete actual a,b registration, paired edge add, full rejecting DFS/LNF probe, own capture/restore, enabled mutable offline crosscheck/withdraw, a then b complete cleanup. Same-heap interval view/raw reverse dictionary uniqueness binds OWN capture to produced double registration clocks. Restore current possibly fresh rows, first three-event cleanup, then second last-fresh cleanup derive ORIGINAL full logical interval contents/key order and complete reverse dictionary contents/key order, Tree attribute object and current metadata. Constructor/history corollary derives entry memory from actual origin/init/updates.',
        'ordinary_before_domain': 'Distinct a,b; original interval data and order lack both; original root=[low,end], reverse[end]=root, end+1..end+4 entries and order keys absent, low!=end+2/end+4. Finite successful normal plainInt/default depth/check False source runs. These are BEFORE data, not desired outputs, and are not yet all legal reachable root1/NoNil/Jungle/clock/graph-LNF-key/order validity derived from supported history.',
        'boundary': 'TWO actual BODY CLOCK recovery; outer CURRENT [a,b] fresh/isolation/node=endpoint/repeated-node selection and two-node original six-field Tree/LNF/graph content/order composition remain. Original paired graph-set membership and legal-domain validity remain. Interval contents/order do not recover old row addresses/detached aliases/bitwise/whole heap/native set order; fresh objects may remain. Whole accepted deletion dispatch, optional-depth/check callbacks and native/physical/error/existence/termination/math acceptance remain.',
        'whole_two_actual_caller_body_clock_content_order_inverse_proved': True,
        'actual_three_event_range_preorder_postorder_current_end_and_key_order_derived': True,
        'constructor_history_derives_body_entry_metadata': True,
        'middle_or_after_clock_frame_range_branch_guard_or_state_assumed': False,
        'two_node_original_six_field_snapshot_composition_closed': False,
        'outer_guard_selection_two_endpoint_composition_closed': False,
        'original_preregistration_graph_membership_and_legal_domain_closed': False,
        'probe_apply_idempotence_assumed': False,
        'mathematical_acceptance_oracle_correctness_proved': False,
        'full_native_physical_interpreter_sort_exception_source_refinement_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'TWO_FRESH_CLOCK_REVIEW.md reviews WHOLE D3/snapshot/source/domain before another dependency. Whole statuses/reviews partial and advance only entire scope/proof/review; both papers incomplete, Goal active/reducible first.',
        'next_scope': 'Two-node original Tree/LNF/graph data/order composition and original six-field snapshot, then actual outer CURRENT [a,b] fresh/isolation/repeated/two-node guards and original graph-set membership/paired graph-LNF-key/root1/reachable/NoNil/Jungle/clock validity; whole accepted deletion dispatch. Preserve all other D1/D2/configuration/repair/cost/evidence/irreducible/refutation/correction/physical clauses.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'TWO_FRESH_CLOCK_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Exact two-fresh-clock source/domain binding differs')
    print('Frozen complete DFS node/caller helpers and58 prior bindings passed;10 roots matched;two-body clocks closed, whole scopes partial')


if __name__ == '__main__':
    main()
