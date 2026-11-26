"""Bind actual whole fresh/repeated insertion guards and original snapshot recovery."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_two_fresh_snapshot_binding as preceding
from source_two_fresh_clock_binding import FROZEN, TEMPLATES

MODULES = ['SourceCallerFreshGraphSetData', 'SourceCallerEmptyGraphSetRollback',
           'SourceCallerOuterRegistration', 'SourceCallerOuterFreshTrace',
           'SourceCallerRejectedFreshBodies', 'SourceCallerFreshRejectedOriginalSnapshot']


def products():
    previous = (FORMAL / 'TWO_FRESH_SNAPSHOT_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous actual two-body six-field binding differs')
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
    require(len(roots) == len(set(roots)) == 30, 'Actual outer fresh guard root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'preceding_binding_count': 60,
        'checked_previous_two_body_snapshot_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'frozen_sources': FROZEN, 'whole_source_templates': TEMPLATES,
        'whole_source_ast_sha256': ast_hashes, 'actual_enabled_REJECTION_CROSSCHECK': True,
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'finite_necessary_dependency': 'BODY snapshot proofs supplied selected register/cleanup runs. Actual whole caller requires CURRENT [a,b] branch selection and root1/presence/predLength/succLength cleanup guards plus original graph-set recovery. Membership alone cannot derive lengths; integer-only fresh empty sets must recover as actual objects. Existing logical set/storage/source frames reused; no runtime layer.',
        'fresh_graph_sets': 'Actual native graph set allocation/store produces empty cell objects, reads and owners. Actual complete register/cleanup and source loops preserve EVERY pre-existing graph-set object/owner. Integer-only contents derive through actual native set methods, actual graph frames of full DFS/LNF probe/restore/enabled mutable crosscheck, and withdrawal. Actual membership cancellation plus integer-only representation yields EMPTY fresh objects and zero actual lengths; no empty-after premise.',
        'outer_registration': 'Original source key absence forces first fresh body. Actual produced current target key chooses second distinct fresh body or repeated present skip. Both existing/fresh registration orders also classified. Complete source graph/DFS/LNF chronology and BOTH LNF operands remain; selected node is actual endpoint.',
        'outer_cleanup': 'Original root1 key presence and fresh absence derive endpoint!=1. Actual registered source/target fresh reads, restored dictionary references, recovered empty objects/zero lengths force first cleanup. Actual first cleanup preserves other keys/sets/owners and forces second distinct fresh cleanup. Repeated route derives current key deletion and second cleanup skip. No desired after guard/frame/data/owner/interface/history/body-selection/unchanged-state certificate.',
        'whole_caller_original_snapshot': 'sourceJointCallerConstructor_twoFreshRejected_originalSnapshot and repeatedFreshRejected_originalSnapshot start with actual whole SourceRedSeqInsertionRun and returnedFalse, ordinary ORIGINAL before snapshot/fresh fields/order/lists/clocks/levelNone/root1 facts and actual init/supported history. Derive actual selected bodies, then compose prior original six default fields/Tree attributes/five LNF objects-owners/BOTH graph dictionary contents-order-references. Actual register/rollback/cleanup preserve original BEFORE owner-address graph-set MEMBERSHIP. No probe/apply idempotence or mathematical oracle agreement.',
        'ordinary_before_domain': 'Finite successful normal plainInt/default depth/check False and original.level=None. Original root1 graph key present; both distinct fresh keys or repeated fresh key absent in Tree/LNF/both graph/interval fields and orders/root lists. Original root interval/reverse-tail/low bounds remain as prior single/two-body statements. Constructor/history derives metadata and graph dictionary nonalias; BEFORE key/order/clock/root1/reachable/NoNil/Jungle/paired graph-LNF consistency is not yet every legal history.',
        'boundary': 'Actual WHOLE returned-False fresh/fresh and repeated-fresh caller routes. All-existing route previously proved in before incoming/root1 domain. Mixed registration classification is proved, mixed cleanup/full original snapshot/incoming binding remains. Native graph membership is not native set enumeration order. Old row/detached aliases/bitwise/whole heap equality, whole accepted deletion dispatcher, optional-depth/check callbacks and native/physical/error/existence/termination/math correctness remain qualified.',
        'whole_returnedFalse_fresh_fresh_and_repeated_caller_original_six_default_fields_proved': True,
        'actual_CURRENT_registration_cleanup_and_selected_endpoint_binding_derived': True,
        'fresh_empty_graph_objects_and_current_zero_length_guards_derived': True,
        'original_before_graph_owned_memberships_recover_through_whole_actual_caller': True,
        'both_mixed_registration_routes_classified': True,
        'mixed_current_cleanup_and_whole_snapshot_composition_closed': False,
        'constructor_history_derives_entry_metadata_and_graph_dictionary_nonalias': True,
        'selected_body_or_after_guard_data_frame_state_owner_certificate_assumed': False,
        'all_legal_history_root1_reachable_NoNil_Jungle_clock_key_domain_closed': False,
        'probe_apply_idempotence_assumed': False,
        'mathematical_acceptance_oracle_correctness_proved': False,
        'full_native_physical_interpreter_sort_exception_source_refinement_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'OUTER_FRESH_GUARDS_REVIEW.md reviews WHOLE D3/snapshot/source/domain before another dependency. Whole statuses/reviews partial and advance only entire scope/proof/review; both papers incomplete, Goal active/reducible first.',
        'next_scope': 'Both mixed fresh/existing actual cleanup routes: original incoming/root1 existing skip and fresh empty/current lengths/remove, native edge absence from original paired graph/key domain, whole single-body snapshot join and original graph membership. Then legal root1/reachable/NoNil/Jungle/clock/graph-LNF-key-order history and whole accepted deletion dispatch. Preserve all other D1/D2/configuration/repair/cost/evidence/irreducible/refutation/correction/physical clauses.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'OUTER_FRESH_GUARDS_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Actual outer fresh/repeated caller source/domain binding differs')
    print('Frozen complete DFS node/caller helpers and60 prior bindings passed;30 roots matched;whole fresh/repeated normal callers closed, mixed/full scopes partial')


if __name__ == '__main__':
    main()
