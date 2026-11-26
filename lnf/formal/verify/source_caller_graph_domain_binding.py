"""Bind actual whole insertion integer reciprocal closed graph domain and constructor/history."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_caller_graph_rows_binding as preceding
from source_two_fresh_clock_binding import FROZEN, TEMPLATES

MODULES = ['SourceCallerGraphDomain', 'SourceCallerGraphDomainEdge',
           'SourceCallerGraphDomainRegister', 'SourceCallerGraphDomainCleanup',
           'SourceCallerInsertionGraphDomain', 'SourceCallerGraphDomainHistory']


def products():
    previous = (FORMAL / 'CALLER_GRAPH_ROWS_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous actual graph-row whole-call binding differs')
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
    require(len(roots) == len(set(roots)) == 20, 'Actual graph-domain full-call root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'preceding_binding_count': 65,
        'checked_previous_graph_row_whole_call_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'frozen_sources': FROZEN, 'whole_source_templates': TEMPLATES,
        'whole_source_ast_sha256': ast_hashes, 'actual_enabled_REJECTION_CROSSCHECK': True,
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'finite_necessary_dependency': 'Whole fresh/mixed original snapshot before-domains need integer graph rows and closed graph keys. Paired key/row uniqueness alone cannot exclude a remaining row linking to an isolated removed key. Derive complete ordinary integer/reciprocal/closed domain using actual native edits and CURRENT cleanup guard. Existing source set/dictionary/DFS/LNF frames reused; no runtime layer.',
        'exact_property': 'SourceCallerGraphDomain combines paired integer key membership, unique graph row reference addresses, every referenced row represented by a Nodup List Int, every member having an actual successor key reference, and reciprocal successor/predecessor membership for every pair of actual row reads. It is an ordinary BEFORE graph invariant; actual constructor/full calls derive it. No iteration order, finite dictionary order completeness, NoNil/reachability/Jungle/clock/LNF consistency or physical/native-cost theorem is implied.',
        'actual_native_edges': 'Actual paired native methods preserve canonical integer rows. Source-derived current receivers and row uniqueness exclude cross-receiver aliases. Whole native membership formula specializes to exact per-row add/remove/discard effects at actual source/target keys. Actual run plus paired keys derives both endpoint successor references; old closed keys plus exact changes retain closedness and reciprocity. Self and repeated endpoints included.',
        'actual_registration': 'CURRENT false successor key guard and old closed membership exclude all old links to new node. Actual fresh empty successor/predecessor objects, other-key reads and old-set frames derive full domain after complete registration. Source fresh/present loop choices/source order retained, not selected bodies assumed.',
        'actual_cleanup': 'Literal CURRENT true cleanup guard with actual dictionary/set reads derives BOTH current row references and empty set objects. BEFORE reciprocal membership excludes EVERY remaining row linking to selected node. Actual paired deletion, other-key reads and old-set frames retain all remaining rows/canonicality/reciprocity/closed key references. Source remove/skip loop guards retained; no empty-after or absent-after certificate.',
        'whole_caller': 'Full rejecting probe/restore/enabled mutable crosscheck produces graph frame before actual native withdrawal; then CURRENT cleanup composes. ALL modeled whole insertion outcomes: returnedTrue/False, SEPARATE accepted apply irreducible error and falsePositive diagnostic before withdrawal. Actual own capture/probe/restore/apply runs remain separate; no oracle/idempotence.',
        'constructor_history': 'Actual root1 singleton graph constructor derives empty canonical rows, paired keys/unique references/closedness/reciprocity. Finite COMPLETE insertion-call history derives current memory and full graph domain, without current/after graph relation/validity/key/owner/frame/closedness or arbitrary primitive history. Prior original root1 reference theorem still joins on SAME history. No run existence/termination or Python exception-catching continuation theorem.',
        'boundary': 'Ordinary graph domain for insertion-call history is closed, not every full insertion/deletion caller history, reachable/NoNil/Jungle/parent-child/clock/LNF-key/order/fresh field validity or all prior incoming/nonisolation/snapshot BEFORE premises. Accepted deletion dispatcher after actual repair/commit prefix remains. All original caller/symmetric rejection/optional-depth/native/physical/error/math/old-row/detached-alias/bitwise/native enumeration/UF scopes remain qualified.',
        'whole_insertion_all_modeled_outcomes_complete_integer_reciprocal_closed_graph_domain_preserved': True,
        'actual_constructor_complete_insertion_calls_derive_graph_domain_and_memory': True,
        'current_isolation_guard_empty_rows_and_no_remaining_links_to_removed_key_derived': True,
        'actual_after_graph_relation_validity_key_frame_owner_closedness_or_unchanged_state_assumed': False,
        'unrestricted_primitive_history_used_for_graph_domain': False,
        'full_insertion_deletion_reachable_NoNil_Jungle_clock_LNF_key_order_before_domain_closed': False,
        'exception_catching_continuation_or_run_existence_termination_proved': False,
        'probe_apply_idempotence_assumed': False,
        'mathematical_acceptance_oracle_correctness_proved': False,
        'full_native_physical_interpreter_sort_exception_source_refinement_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'CALLER_GRAPH_DOMAIN_REVIEW.md reviews WHOLE D3/snapshot/source/domain before further dependency. Whole statuses/reviews partial and advance only entire scope/proof/review; both papers incomplete, Goal active/reducible first.',
        'next_scope': 'Actual whole accepted deletion dispatcher after existing SAME repair/commit prefix, current graph/DFS/LNF binding and original deletion/rejection/cleanup paths for full caller domain. Then remaining BEFORE Jungle/clock/reachable/NoNil/LNF-key/order/fresh absence, D1/D2/configuration/repair/caller correctness. Preserve all other scopes/proofs/inputs/checker/caps.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'CALLER_GRAPH_DOMAIN_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Actual graph-domain whole-call source/domain binding differs')
    print('Frozen complete DFS node/caller helpers and65 prior bindings passed;20 roots matched;actual whole insertion integer reciprocal closed graph-domain history closed, full scopes partial')


if __name__ == '__main__':
    main()
