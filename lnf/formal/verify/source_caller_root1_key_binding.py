"""Bind actual whole insertion root1 references and constructor/full-call history."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_outer_mixed_guards_binding as preceding
from source_two_fresh_clock_binding import FROZEN, TEMPLATES

MODULES = ['SourceCallerRoot1KeyFrames', 'SourceCallerInsertionRoot1Key',
           'SourceCallerRoot1KeyHistory']


def products():
    previous = (FORMAL / 'OUTER_MIXED_GUARDS_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous actual mixed outer caller binding differs')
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
    require(len(roots) == len(set(roots)) == 9, 'Actual root1 full-call root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'preceding_binding_count': 62,
        'checked_previous_mixed_outer_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'frozen_sources': FROZEN, 'whole_source_templates': TEMPLATES,
        'whole_source_ast_sha256': ast_hashes, 'actual_enabled_REJECTION_CROSSCHECK': True,
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'finite_necessary_dependency': 'Original fresh/mixed rejecting snapshot proofs require root1 key presence before call. Metadata-only histories allow arbitrary graph deleteKey. Derive root1 BOTH key/reference retention from actual constructor and complete insertion calls, reusing source-derived graph frames; no runtime layer.',
        'registration_cleanup': 'CURRENT root1 reference implies successor key present, forbidding fresh register of1. Literal cleanup guard forbids remove1. Actual other-key writes preserve BOTH queries; induction uses produced current memory, not after key/frame certificates.',
        'whole_caller': 'SourceRedSeqInsertionRun accepted, rejected, applyError and falsePositive compose actual paired edge dictionary frames; rejecting rollback dictionary objects/current cleanup; own snapshot/probe result; separate actual apply callback outside graph frame; actual restore/enabled mutable crosscheck including diagnostic graph frame. Both original root references retained across ALL modeled outcomes.',
        'constructor_history': 'SourceRedSeqInsertionCallsHistory is a finite sequence of COMPLETE SourceRedSeqInsertionRun calls, ALL modeled outcomes, never unrestricted primitive graph histories. Actual SourceRedSeqStateRun root1 plus StorageLive origin derives initial current memory, dictionary nonalias and original layout root1 references. Induction derives final metadata/BOTH original references and actual contains-key reads without a current/after root key/read/owner/frame/validity premise.',
        'ordinary_before_domain': 'Whole-call lemma requires ordinary SourceJointCallerMemory, distinct successor/predecessor dictionary addresses and BEFORE root1 reads. Actual constructor/history corollaries derive every such premise. Conditional on successful modeled source operations and represented callback/control outcomes. Finite call history does not assert existence/termination or that Python catches errors and continues.',
        'boundary': 'Reference/key retention is not root set content/membership equality, paired key sets/closed members/cross-cell nonalias, reachability/NoNil/Jungle/clock/LNF/key/order legality, complete mixed insertion/deletion history or mathematical verdict correctness. Native/interpreter errors outside represented outcomes, optional depth/check/caller routes, old row/detached aliases/bitwise/native enumeration/UF fallback remain qualified.',
        'whole_insertion_all_modeled_outcomes_root1_both_references_retained': True,
        'actual_constructor_complete_insertion_calls_derive_root1_keys_references_and_memory': True,
        'actual_after_key_frame_owner_validity_or_unchanged_state_assumed': False,
        'unrestricted_primitive_history_used_for_root1_legality': False,
        'paired_closed_keys_and_full_insertion_deletion_before_domain_closed': False,
        'exception_catching_continuation_or_run_existence_termination_proved': False,
        'probe_apply_idempotence_assumed': False,
        'mathematical_acceptance_oracle_correctness_proved': False,
        'full_native_physical_interpreter_sort_exception_source_refinement_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'CALLER_ROOT1_KEY_REVIEW.md reviews WHOLE D3/snapshot/source/domain before further dependency. Whole statuses/reviews partial and advance only entire scope/proof/review; both papers incomplete, Goal active/reducible first.',
        'next_scope': 'Paired successor/predecessor key sets and closed members through complete actual calls; full legal insertion/deletion before-domain including accepted deletion dispatcher after actual repair/commit prefix where necessary. Preserve all other scopes and prior proofs/inputs/checker/caps.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'CALLER_ROOT1_KEY_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Actual root1 whole-call source/domain binding differs')
    print('Frozen complete DFS node/caller helpers and62 prior bindings passed;9 roots matched;actual whole insertion root1 history closed, full scopes partial')


if __name__ == '__main__':
    main()
