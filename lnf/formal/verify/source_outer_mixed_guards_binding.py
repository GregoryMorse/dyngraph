"""Bind both actual whole mixed insertion caller guards and original snapshot."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_outer_fresh_guards_binding as preceding
from source_two_fresh_clock_binding import FROZEN, TEMPLATES

MODULES = ['SourceCallerMixedEndpointTransport', 'SourceCallerRejectedMixedBodies',
           'SourceCallerMixedRejectedOriginalSnapshot']


def products():
    previous = (FORMAL / 'OUTER_FRESH_GUARDS_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous actual fresh/repeated outer caller binding differs')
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
    require(len(roots) == len(set(roots)) == 8, 'Actual outer mixed guard root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'preceding_binding_count': 61,
        'checked_previous_fresh_outer_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'frozen_sources': FROZEN, 'whole_source_templates': TEMPLATES,
        'whole_source_ast_sha256': ast_hashes, 'actual_enabled_REJECTION_CROSSCHECK': True,
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'finite_necessary_dependency': 'Mixed registration was classified but whole caller cleanup/original snapshot lacked CURRENT existing skip and fresh removal. Original closed-key graph data must derive absent affected edge rather than supply registered guard certificate; actual incoming query/member transport is needed through registration/rollback/fresh cleanup. Existing source/set/storage frames reused; no runtime layer.',
        'ordinary_before_missing_edge': 'Original fresh graph key absent plus ordinary affected old successor/predecessor integer-members-into-successor-key closure derive native missing-edge absence. Actual registration preserves original existing set object/owner and other key queries, transporting absence to registered edge operands; no desired after guard.',
        'existing_endpoint': 'Original existing successor query and root1-or-incoming witness follow actual registration and rejecting probe/restore/enabled mutable crosscheck/withdraw. Actual membership recovery plus old-set frames retain incoming witness. Fresh-then-existing also transports query/member through actual first fresh cleanup. Literal root1 or nonzero pred length derives CURRENT skip.',
        'fresh_endpoint': 'Actual fresh register returns empty set objects/current refs/owners. Full actual inserted/probed/restored/enabled mutable crosscheck/withdraw returns empty objects/current zero lengths. Original key1 present and fresh absence derive endpoint!=1; current presence/pred length/succ length derive removal.',
        'whole_mixed_caller': 'Existing-then-fresh: actual register selects fresh target; CURRENT existing source skips, fresh target removes. Fresh-then-existing: actual register selects fresh source; fresh source removes then CURRENT existing target skips. WHOLE SourceRedSeqInsertionRun returnedFalse plus actual constructor/supported metadata history derives selected single body and composes original six default DfsSnapshotReads, Tree attributes/five LNF objects-owners/BOTH graph dictionary contents-order-references and original owner-address graph-set MEMBERSHIP. No selected-body/current-after guard/data/frame/state/owner/history/unchanged-state/accepted oracle/idempotence premise.',
        'ordinary_before_domain': 'Finite successful normal plainInt/default depth/check False, levelNone, original fresh Tree/LNF/both graph/interval entries/order/root-list absence, original root interval/reverse-tail/low bounds and root1 key presence. Original existing peer queries/root1-or-incoming witness and affected set integer members closed into original successor key domain. Constructor/history derives metadata/nonalias, not universal root1/reachable/NoNil/Jungle/clock/paired graph-LNF-key/order legality.',
        'boundary': 'Both WHOLE normal mixed insertion rejecting routes. All normal insertion route patterns now covered in their stated BEFORE domains together with previous existing/fresh/repeated results. This is not universal legal history, every caller/deletion direction, run existence/termination/math verdict correctness or native/physical/error interpreter refinement. Graph membership is not native enumeration order; row contents are not old row/detached-alias/bitwise/whole heap equality.',
        'whole_both_mixed_returnedFalse_caller_original_six_default_fields_proved': True,
        'actual_existing_skip_and_fresh_remove_in_both_source_orderings_derived': True,
        'native_missing_edge_absence_derived_from_original_closed_keys': True,
        'original_before_graph_owned_memberships_recover_through_whole_actual_caller': True,
        'normal_insertion_route_patterns_covered_in_stated_before_domains': True,
        'constructor_history_derives_entry_metadata_and_graph_dictionary_nonalias': True,
        'selected_body_or_after_guard_data_frame_state_owner_certificate_assumed': False,
        'universal_actual_call_history_before_domain_closed': False,
        'probe_apply_idempotence_assumed': False,
        'mathematical_acceptance_oracle_correctness_proved': False,
        'full_native_physical_interpreter_sort_exception_source_refinement_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'OUTER_MIXED_GUARDS_REVIEW.md reviews WHOLE D3/snapshot/source/domain before another dependency. Whole statuses/reviews partial and advance only entire scope/proof/review; both papers incomplete, Goal active/reducible first.',
        'next_scope': 'Actual full-call root1-key/paired closed-key and before-domain preservation from constructor/original caller operations; bind whole accepted deletion dispatcher after repair/commit prefix where necessary. Metadata-only unrestricted primitive update histories cannot establish legal graph/clock/Jungle invariants. Preserve every other caller/deletion/optional-depth/D1/D2/configuration/repair/cost/evidence/irreducible/refutation/correction/physical scope.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'OUTER_MIXED_GUARDS_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Actual outer mixed caller source/domain binding differs')
    print('Frozen complete DFS node/caller helpers and61 prior bindings passed;8 roots matched;whole mixed normal callers closed, legal/full scopes partial')


if __name__ == '__main__':
    main()
