"""Bind actual callback effect/owner provenance and original DFS/graph rollback."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_lnf_reject_binding as preceding

MODULES = ['SourceLnfEffectHistory', 'SourceLnfPrefixEffects', 'SourceLnfCandidateEffects',
           'SourceLnfRejectionEffects', 'SourceLnfRejectionRestore', 'SourceLnfBinderRestore',
           'SourceLnfDeletionRejectRollback']
REM_TEMPLATE = '''
succ[a].remove(b)
pred[b].remove(a)
try:
    bind_dec_dfs_reducible_lnf(a, b, root, succ, pred, ((d[0], d[1], d[2]), l), None)
except ValueError:
    succ[a].add(b)
    pred[b].add(a)
    if REJECTION_CROSSCHECK: _crosscheck_rejected_rem(succ, pred, d, a, b)
    return False
'''


def products():
    previous = (FORMAL / 'LNF_REJECT_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous actual callback/saved contents/restore gate binding differs')
    driver = (REPO / 'lnf/lnf_verify.py').read_bytes()
    parsed = ast.parse(driver, filename='lnf/lnf_verify.py')
    functions = {n.name: n for n in parsed.body if isinstance(n, ast.FunctionDef)}
    rem = functions['_red_seq_rem']
    prefix = ast.Module(body=rem.body[:3], type_ignores=[])
    require(digest(prefix) == digest(ast.parse(REM_TEMPLATE)), 'Actual paired remove/bind/except/reinsert/crosscheck/False chronology differs')
    binding = functions['bind_dec_dfs_reducible_lnf']
    require(digest(binding) == digest(ast.parse(preceding.BIND_TEMPLATE).body[0]), 'Whole actual binder/restore/rethrow differs')
    roots = []
    for name in MODULES:
        text = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', text, re.M)]
    require(len(roots) == len(set(roots)) == 57, 'Callback owner/restore/rollback root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'checked_previous_reject_binding_sha256': hashlib.sha256(previous).hexdigest(), 'preceding_binding_count': 43,
        'frozen_driver_source': {'path': 'lnf/lnf_verify.py', 'sha256': hashlib.sha256(driver).hexdigest()},
        'whole_bind_ast_sha256': digest(binding), 'whole_rem_ast_sha256': digest(rem),
        'rem_rejection_prefix_template': REM_TEMPLATE, 'rem_rejection_prefix_ast_sha256': digest(prefix),
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'actual_effect_projection': 'Every SAME actual initializer/affected/lift/clear/collapse/seed/candidate/parent/root/new_heads/demotion/whole rehang/reject execution embeds its actual allocations/dictionaryWrite/arrayMutation/setMutation, with exact produced heap/owners and partial rejection effects. This is not a supplied future history/owner certificate or another program. Primitive trace derives live after and monotone all-old-owner metadata from ordinary before live; actual allocateOwned fresh/result/old frame prevents overwriting occupied old owner cells.',
        'current_restore_metadata': 'Combine callback OWN all-original-object frame with derived all-old-owner/live transport, obtaining StoredRegionFrame all roles. Saved-memory/child/interval registries and both graph registries transport from actual before metadata. Tree field registry, child registry and timestamp storage are rebuilt from exact unchanged before object reads and derived owner effects; current CallerGraphStorage/SnapshotSavedMemory are outputs, not an after interface premise.',
        'whole_original_data_sequence': 'Actual capture -> complete deletion probe -> SAME explicit rejecting callback -> actual restore now derives original all-six-field DFS data, same Tree object, graph payload frame and current both graph registries. Original saved data follows actual capture/probe/callback effects; optional depth mode follows actual attribute frames. No callback erased between probe and restore; no accepted oracle or idempotence.',
        'actual_binder_and_reinsertion': 'Actual binder prepare includes classifier/old subTree/optional capture; callback requires moved so skipped branch impossible. SAME probe/callback/restore joins to original binder DFS/graph data. Actual paired remove -> entire binder rejection -> paired add recovers original DFS data/Tree and BOTH graph dictionary identities/key order/references/all originally graph-owned set memberships. Normal remove supplies original receiver IDs/edge presence. Native set enumeration order and complete bytewise heap/old detached aliases not claimed.',
        'harness_boundary': 'Frozen harness prefix AST retains optional enabled crosscheck BEFORE False return. This turn proves through graph reinsertion; it does NOT erase or prove the crosscheck operations, offline verdict/source exception/cost/return scope. Crosscheck is the next finite source dependency. LNF data nonalias/init binding across DFS probe/restore also remains to derive rather than assuming disjoint storage or supplied invariant after-state.',
        'domain': 'Finite successful normal logical native plain integer/container source domain, ordinary before live/CallerGraphStorage/DFS reads, actual constructor/capture/probe/callback/restore effects, and existing lexical/tuple/explicit error/native container erasure. Full native/source/caller/implicit exception/existence/termination/stable sort/physical/bitwise alias acceptance and mathematical repair correctness remain open. No desired after owner/interface/frame/data/body/parent/oracle/idempotence certificate.',
        'callback_old_owner_transport_complete_in_current_normal_domain': True,
        'actual_current_saved_and_both_graph_restore_metadata_derived': True,
        'actual_capture_probe_callback_restore_original_DFS_graph_data_proved': True,
        'actual_binder_and_paired_graph_reinsertion_original_data_proved': True,
        'enabled_harness_crosscheck_before_return_complete': False,
        'original_LNF_nonalias_init_and_probe_restore_binding_complete': False,
        'whole_callback_exception_rejection_crosscheck_rethrow_control_proved': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'LNF_OWNER_REVIEW.md reviews entire exact snapshot/D3 scopes. Named actual callback metadata/restore/binder/graph-reinsertion clauses closed in documented normal domain. Whole status/review partial, papers incomplete, Goal active, reducible first.',
        'next_scope': 'Actual enabled _crosscheck_rejected_rem capture/temporary graph remove/DFS replay/offline verdict/restore/graph readd/false-positive raise and harness False return. Derive original LNF init/nonalias/field protection across actual DFS probe/restore and same caller tuple operands. Insertion original graph/probe input, full new-node/all harness/dom/UF/LNF/native/caller and exact jungle/bitwise alias/set order/UF fallback/sort/physical gaps retained. D1/D2 and repair/caller correctness follow; preserve all old sources/proofs/checkers/caps/corrections/counterexamples, no new runtime layers.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'LNF_OWNER_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Callback owner/restore/rollback source/domain binding differs')
    print('Frozen actual binder/rem-prefix and43 preceding bindings passed;57 roots matched;actual owner/restore/graph-reinsertion clauses proved, whole scopes partial')


if __name__ == '__main__':
    main()
