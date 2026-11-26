"""Bind separated graph rollback and the exact existing-endpoint domain."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_insertion_caller_binding as preceding

MODULES = ['SourceInsertionCallerGraphRecovery', 'SourceInsertionExistingRollback']


def products():
    previous = (FORMAL / 'INSERTION_CALLER_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous whole enabled insertion caller binding differs')
    verify = (REPO / 'lnf/lnf_verify.py').read_bytes()
    require(hashlib.sha256(verify).hexdigest() ==
            '1bf2a30c04db4af315e9c05901ccf92c7c2f2f7c29ddaebc96556cdc3cd3a094',
            'Frozen insertion caller bytes differ')
    functions = {n.name: n for n in ast.parse(verify).body if isinstance(n, ast.FunctionDef)}
    require(digest(functions['_red_seq_add']) == digest(ast.parse(preceding.CALLER_TEMPLATE).body[0]),
            'Whole normal insertion caller differs')
    require(digest(functions['_crosscheck_rejected_add']) == digest(ast.parse(preceding.CROSSCHECK_TEMPLATE).body[0]),
            'Whole enabled insertion crosscheck differs')
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', source, re.M)]
    require(len(roots) == len(set(roots)) == 16, 'Insertion recovery root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'preceding_binding_count': 51,
        'checked_previous_enabled_caller_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'frozen_sources': {'lnf/lnf_verify.py': hashlib.sha256(verify).hexdigest()},
        'whole_caller_ast_sha256': digest(functions['_red_seq_add']),
        'whole_crosscheck_ast_sha256': digest(functions['_crosscheck_rejected_add']),
        'checked_literal_templates': 'The immutable preceding binding includes both entire templates and literal enabled flag; all51 bindings recomputed, not assumed.',
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'finite_necessary_dependency': 'Restore of saved DFS fields alone did not prove separated graph withdrawal or original operation entry recovery across registration/cleanup. These direct source/caller data proofs close graph cancellation and the existing-endpoint case; no runtime layer.',
        'reverse_read_transport': 'Actual native set methods change only their set object, preserve every non-set object in both directions, and therefore actual paired edge insertion transports ordinary six-field snapshot reads back to the actual pre-edge state. This is not a reverse algorithm execution or an unchanged after-state premise.',
        'separated_graph_cancellation': 'SAME source false-mode LNF/full DFS probe, restore and enabled mutable offline insertion crosscheck derive OWN intervening GraphPayloadFrame and current metadata before actual remove. Current dictionary reads identify actual receivers. Actual remove is converted to discard solely for membership algebra, using its own present cases. add/discard cancellation derives every original graph-owned set membership from absent-before inputs, including aliased receivers; no disjointness or readonly-oracle assumption. Both graph dictionary object identities/contents/key orders/references recover. Native set enumeration order is not claimed.',
        'general_recovery_boundary': 'Full rejecting caller exposes actual post-registration/pre-edge ordinary six-field payload and recovered withdrawn payload, Tree/LNF fields, both graph dictionaries and conditional absent-before membership recovery BEFORE cleanup. Original pre-registration new-endpoint/key/clock/LNF inverse remains separate.',
        'existing_endpoint_domain': 'Ordinary operation-entry SourceJointCallerMemory; actual successor key presence for BOTH [a,b] entries; original succ[a]/pred[b] reference reads and absent edge in BOTH sets; each endpoint is literal root1 OR has an original pred[n] reference with an original plain-integer member. SAME finite normal enabled caller run with actual returned False. Before-call graph/Jungle/payload/environment validity remains required by its source run. No after owner/interface/frame/data/guard/history/desired Jungle/accepted oracle certificate or probe/apply equality.',
        'existing_endpoint_derivation': 'Explicit sourceJointCallerConstructor_existingRejectedOriginalData derives current operation-entry metadata from entry StorageLive, actual constructor and supported whole source history, with no supplied current ownership interface. Actual registration loop is all present branches, so registration does nothing. Restored dictionary identities and every original graph-set membership transport BEFORE incoming witnesses to the actual withdrawn state. An actual member implies nonzero pred length, forcing the exact short-circuit cleanup guard to skip; root1 skips before reads. BOTH cleanup iterations skip, derived from the original inputs and SAME source transitions. No after cleanup flag/state equality is an input.',
        'existing_endpoint_fields': 'Normal rejected return recovers original six-field payload: child dictionary order/row values, parent contents/order, root_succ array, optional level contents/order, interval order/two-slot values and reverse dictionary contents/order. All Tree attributes and all five LNF field objects/owners equal original operation entry. BOTH graph dictionary objects/contents/key order/references and every original graph-owned set membership recover; current joint metadata is derived. Fresh private objects/owners may remain, restored child/interval row identities can differ, detached old aliases can retain probe values; no whole-heap/bytewise/native enumeration identity.',
        'constructor_supported_history_binds_existing_rejection_without_current_ownership_interface': True,
        'whole_existing_endpoint_normal_reject_original_fields_proved_in_stated_domain': True,
        'separated_edge_membership_and_dictionary_recovery_before_cleanup_proved': True,
        'cleanup_skips_derived_from_original_incoming_membership_or_root1': True,
        'after_unchanged_guard_or_frame_assumed': False,
        'new_endpoint_registration_clock_lnf_graph_key_inverse_proved': False,
        'existing_domain_derived_for_all_legal_reachable_callers': False,
        'probe_apply_idempotence_assumed': False,
        'mathematical_acceptance_oracle_correctness_proved': False,
        'full_native_physical_interpreter_sort_exception_source_refinement_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'INSERTION_RECOVERY_REVIEW.md reviews exact whole D3/snapshot/domain before another dependency. All whole statuses/reviews remain partial, advancing only when entire scopes are proved and reviewed; both papers incomplete, Goal active/reducible first.',
        'next_scope': 'Actual fresh endpoint registration/remove inverse for Tree child/parent/root/depth, appended and shifted interval/reverse keys and LNF/graph keys, including [a,b] order/repeated endpoints; exact paired graph/reachable/root1 validity must derive before-call Jungle and existing incoming/absent-both premises. Then whole accepted deletion dispatcher after repair commit prefix. Preserve all other caller/bitwise/alias/set-order/UF fallback/native/physical/error/termination/existence/math correctness/D1/D2/configuration/repair/cost/refutation/correction/checker/resource obligations.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'INSERTION_RECOVERY_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Separated/existing insertion recovery binding differs')
    print('Frozen whole enabled insertion caller/crosscheck and51 prior bindings passed;16 roots matched;new-node inverse and whole domains partial')


if __name__ == '__main__':
    main()
