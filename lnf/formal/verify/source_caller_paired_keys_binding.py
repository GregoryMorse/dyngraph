"""Bind actual whole insertion paired integer key domains and constructor/history."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_caller_root1_key_binding as preceding
from source_two_fresh_clock_binding import FROZEN, TEMPLATES

MODULES = ['SourceCallerPairedKeyFrames', 'SourceCallerInsertionPairedKeys',
           'SourceCallerPairedKeyHistory']


def products():
    previous = (FORMAL / 'CALLER_ROOT1_KEY_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous actual root1 whole-call binding differs')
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
    require(len(roots) == len(set(roots)) == 11, 'Actual paired-key full-call root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'preceding_binding_count': 63,
        'checked_previous_root1_whole_call_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'frozen_sources': FROZEN, 'whole_source_templates': TEMPLATES,
        'whole_source_ast_sha256': ast_hashes, 'actual_enabled_REJECTION_CROSSCHECK': True,
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'finite_necessary_dependency': 'Earlier fresh/mixed snapshot before-domains require paired successor/predecessor absent keys. Actual root1 retention does not supply paired domains; metadata-only graph deleteKey histories can destroy them. Derive paired integer key observations from actual constructor and complete insertion calls. Source dictionary/native set/DFS/LNF frames reused; no runtime layer.',
        'exact_property': 'SourceCallerPairedKeys equals BOTH sourceGraphKeyContains observations at EVERY integer key. Produced SourceJointCallerMemory guarantees both dictionaries are typed, so observations are actual Boolean key membership. It is not equality of dictionary reference values/order, graph set contents or whole heap.',
        'registration_cleanup': 'Actual other-key read equality on typed current dictionaries gives key observation equality. Actual complete registration produces BOTH selected node reference reads, hence true membership. Actual complete cleanup deletes BOTH selected keys. Arbitrary source endpoint lists/repeated endpoints compose through actual loops with produced current metadata; no after key observation certificate.',
        'whole_caller': 'ALL modeled SourceRedSeqInsertionRun outcomes: actual register/paired add; rejected full rollback dictionary equality and CURRENT cleanup; accepted and applyError own snapshot/probe and SEPARATE apply callback outside graph frame; falsePositive own restore and enabled mutable crosscheck/diagnostic graph frame. Source-produced frames transport paired observations.',
        'constructor_history': 'Actual SourceRedSeqStateRun root1 produces BOTH singleton1 dictionaries with distinct allocated cells; it derives initial paired keys, dictionary address nonalias and current memory. Existing finite COMPLETE insertion-call history with ALL modeled outcomes derives final current memory and paired keys. No unrestricted primitive graph history or supplied current/after paired key/frame/owner/validity premise.',
        'ordinary_before_domain': 'Generic whole-call lemma has ordinary BEFORE SourceJointCallerMemory, distinct graph dictionary addresses and paired integer key observations. Constructor/history derives all entry facts. Conditional on modeled successful operation continuations/represented callback/control outcomes; no existence/termination or Python exception-catching continuation theorem.',
        'boundary': 'Paired keys and prior root1 references do not prove graph-row reference injectivity/cross-dictionary nonalias, integer-only closed members/reciprocal successor-predecessor edges, root set contents, full insertion/deletion reachable/NoNil/Jungle/clock/LNF/key/order legality or mathematical verdict correctness. All other caller/symmetric deletion/optional-depth/native/physical/error/old-row/detached-alias/bitwise/native enumeration/UF scopes remain qualified.',
        'whole_insertion_all_modeled_outcomes_paired_integer_keys_preserved': True,
        'actual_constructor_complete_insertion_calls_derive_paired_keys_and_memory': True,
        'actual_after_key_frame_owner_validity_or_unchanged_state_assumed': False,
        'unrestricted_primitive_history_used_for_paired_legality': False,
        'graph_row_injectivity_reciprocal_closed_members_and_full_insertion_deletion_before_domain_closed': False,
        'exception_catching_continuation_or_run_existence_termination_proved': False,
        'probe_apply_idempotence_assumed': False,
        'mathematical_acceptance_oracle_correctness_proved': False,
        'full_native_physical_interpreter_sort_exception_source_refinement_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'CALLER_PAIRED_KEYS_REVIEW.md reviews WHOLE D3/snapshot/source/domain before further dependency. Whole statuses/reviews partial and advance only entire scope/proof/review; both papers incomplete, Goal active/reducible first.',
        'next_scope': 'Graph-row reference injectivity and cross-dictionary nonalias from actual constructor/CURRENT fresh allocations/whole calls, needed for reciprocal and closed integer graph membership; then full insertion/deletion legal before-domain including accepted deletion dispatcher after actual repair/commit prefix where necessary. Preserve all other scopes and prior proofs/inputs/checker/caps.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'CALLER_PAIRED_KEYS_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Actual paired-key whole-call source/domain binding differs')
    print('Frozen complete DFS node/caller helpers and63 prior bindings passed;11 roots matched;actual whole insertion paired-key history closed, full scopes partial')


if __name__ == '__main__':
    main()
