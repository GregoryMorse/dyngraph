"""Bind actual whole insertion graph-row uniqueness and constructor/history."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_caller_paired_keys_binding as preceding
from source_two_fresh_clock_binding import FROZEN, TEMPLATES

MODULES = ['SourceCallerGraphRowExtension', 'SourceCallerGraphRowFrames',
           'SourceCallerInsertionGraphRows', 'SourceCallerGraphRowHistory']


def products():
    previous = (FORMAL / 'CALLER_PAIRED_KEYS_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous actual paired-key whole-call binding differs')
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
    require(len(roots) == len(set(roots)) == 13, 'Actual graph-row full-call root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'preceding_binding_count': 64,
        'checked_previous_paired_key_whole_call_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'frozen_sources': FROZEN, 'whole_source_templates': TEMPLATES,
        'whole_source_ast_sha256': ast_hashes, 'actual_enabled_REJECTION_CROSSCHECK': True,
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'finite_necessary_dependency': 'Typed graph registries permit aliased rows. Reciprocal/closed graph membership through native paired edits and CURRENT isolation cleanup requires row-address uniqueness. Derive it from actual fresh allocations and constructor/complete calls; existing source/native set/dictionary/DFS/LNF frames reused, no runtime layer.',
        'exact_property': 'SourceCallerGraphRowsUnique: EVERY integer successor/predecessor reference lookup is injective within its dictionary; no graph set address is referenced in BOTH dictionaries. It does not infer logical membership, set enumeration/order, integer-only rows, reciprocal graph edges or whole heap equality.',
        'actual_fresh_extension': 'Complete actual register graph tail allocates successor set then predecessor set. First allocation freshness and ordinary BEFORE registry set typing exclude EVERY old row from first address. Actual first old-set frame plus second allocation freshness exclude EVERY old row from second address. First actual set object plus second allocation freshness prove two new addresses distinct. Actual final node reads follow graph dictionary frames of DFS/LNF tail; actual other-key reads compose extension. No after uniqueness/freshness/owner certificate or inference of nonalias merely from identical graph roles.',
        'registration_cleanup': 'Actual complete registration extends uniqueness, even if selected key were overwritten with fresh references; actual outer source fresh/present guards remain. No unnecessary paired absence assumption: paired domains already have separate actual history proof. Complete cleanup deletes selected keys and retains all others, restricting unique rows. Arbitrary finite actual source loops/repeated endpoints compose with produced current metadata.',
        'whole_caller': 'ALL modeled SourceRedSeqInsertionRun outcomes: actual registration/paired add; rejecting rollback dictionary equality and CURRENT cleanup; accepted and applyError own snapshot/probe and SEPARATE apply callback outside graph frame; falsePositive own restore/enabled mutable crosscheck/diagnostic graph frame. No edge cancellation or desired after frame assumed on exception paths.',
        'constructor_history': 'Actual root1 SourceRedSeqStateRun produces two singleton dictionaries; literal reads force key1 and original cell refs. Actual successive allocations derive original cell inequality. Existing finite COMPLETE insertion-call history derives final current memory/row uniqueness for every modeled outcome, without supplied current/after uniqueness/key/frame/owner/validity or unrestricted primitive graph history.',
        'ordinary_before_domain': 'Generic whole-call lemma has ordinary BEFORE SourceJointCallerMemory, distinct graph dictionaries and row uniqueness. Actual constructor/history corollary derives ALL entry facts. Conditional on successful modeled operations/represented control-callback outcomes; no run existence/termination or Python exception-catching continuation theorem.',
        'boundary': 'Root1 refs, paired key domains and row uniqueness do not prove integer-only/reciprocal/closed graph membership, full insertion/deletion reachable/NoNil/Jungle/clock/LNF/key/order validity or all fresh field absences. Every other caller/symmetric deletion/optional-depth/native/physical/error/math/old-row/detached-alias/bitwise/native enumeration/UF scope remains qualified.',
        'whole_insertion_all_modeled_outcomes_graph_row_injectivity_cross_dictionary_nonalias_preserved': True,
        'actual_constructor_complete_insertion_calls_derive_graph_row_uniqueness_and_memory': True,
        'fresh_distinct_new_rows_not_referenced_by_any_old_row_derived_from_actual_allocations': True,
        'actual_after_uniqueness_nonalias_frame_owner_validity_or_unchanged_state_assumed': False,
        'nonalias_inferred_from_shared_owner_role_or_unrestricted_primitive_history': False,
        'integer_rows_reciprocal_closed_members_and_full_insertion_deletion_before_domain_closed': False,
        'exception_catching_continuation_or_run_existence_termination_proved': False,
        'probe_apply_idempotence_assumed': False,
        'mathematical_acceptance_oracle_correctness_proved': False,
        'full_native_physical_interpreter_sort_exception_source_refinement_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'CALLER_GRAPH_ROWS_REVIEW.md reviews WHOLE D3/snapshot/source/domain before further dependency. Whole statuses/reviews partial and advance only entire scope/proof/review; both papers incomplete, Goal active/reducible first.',
        'next_scope': 'Complete integer-row/reciprocal/closed-key graph membership through actual whole calls: unique row receivers, actual paired native membership effects and CURRENT isolation lengths derive no other row links to removed keys. Then full insertion/deletion legal before-domain, including accepted deletion dispatcher after actual repair/commit prefix where necessary. Preserve all other scopes and prior proofs/inputs/checker/caps.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'CALLER_GRAPH_ROWS_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Actual graph-row whole-call source/domain binding differs')
    print('Frozen complete DFS node/caller helpers and64 prior bindings passed;13 roots matched;actual whole insertion unique graph-row history closed, full scopes partial')


if __name__ == '__main__':
    main()
