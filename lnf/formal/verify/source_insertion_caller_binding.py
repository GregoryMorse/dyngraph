"""Bind the enabled normal insertion caller and its exact recovery boundary."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_lnf_insertion_callback_binding as preceding

MODULES = ['SourceCallerInsertionDfs', 'SourceCrosscheckInsertionControl',
           'SourceCallerInsertionNodes', 'SourceRedSeqInsertionProbe',
           'SourceRedSeqInsertionCaller']
CALLER_TEMPLATE = '''
def _red_seq_add(succ, pred, d, l, a, b):
    for n in (a, b):
        if not n in succ:
            succ[n] = set(); pred[n] = set()
            dfs.add_node_dfs(d[0], d[1], d[2], n)
            add_node_lnf(n, l[1], l[2])
    succ[a].add(b); pred[b].add(a)
    snap = snapshot_dfs(d[0], d[1], d[2])
    dfs.do_inc_add_edge_dfs(succ, d[0], d[1], d[2], a, b)
    if not do_inc_reducible_tarjan_lnf(a, b, pred, d[0], d[1], l[0], l[1], l[2], False):
        restore_dfs(snap, d[0], d[1], d[2])
        if REJECTION_CROSSCHECK: _crosscheck_rejected_add(succ, pred, d, a, b)
        succ[a].remove(b); pred[b].remove(a)
        for n in (a, b):
            if n != 1 and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0:
                del succ[n]; del pred[n]
                dfs.remove_node_dfs(d[0], d[1], d[2], n)
                remove_node_lnf(n, l[1], l[2])
        return False
    do_inc_reducible_tarjan_lnf(a, b, pred, d[0], d[1], l[0], l[1], l[2])
    return True
'''
CROSSCHECK_TEMPLATE = '''
def _crosscheck_rejected_add(succ, pred, d, a, b):
    snap = snapshot_dfs(d[0], d[1], d[2])
    dfs.do_inc_add_edge_dfs(succ, d[0], d[1], d[2], a, b)
    verdict = do_tarjan_is_reducible(pred, d[0], d[1], d[2])
    restore_dfs(snap, d[0], d[1], d[2])
    if verdict:
        raise ValueError("insertion rejection FALSE POSITIVE", a, b,
                         {x: sorted(y) for x, y in succ.items()})
'''


def products():
    previous = (FORMAL / 'LNF_INSERTION_CALLBACK_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous whole insertion callback binding differs')
    verify = (REPO / 'lnf/lnf_verify.py').read_bytes()
    require(hashlib.sha256(verify).hexdigest() ==
            '1bf2a30c04db4af315e9c05901ccf92c7c2f2f7c29ddaebc96556cdc3cd3a094',
            'Frozen caller source bytes differ')
    parsed = ast.parse(verify)
    functions = {n.name: n for n in parsed.body if isinstance(n, ast.FunctionDef)}
    require(digest(functions['_red_seq_add']) == digest(ast.parse(CALLER_TEMPLATE).body[0]),
            'Whole insertion caller differs')
    require(digest(functions['_crosscheck_rejected_add']) == digest(ast.parse(CROSSCHECK_TEMPLATE).body[0]),
            'Whole enabled insertion crosscheck differs')
    assignments = [n for n in parsed.body if isinstance(n, ast.Assign)
                   and any(isinstance(t, ast.Name) and t.id == 'REJECTION_CROSSCHECK' for t in n.targets)]
    require(len(assignments) == 1 and isinstance(assignments[0].value, ast.Constant)
            and assignments[0].value.value is True, 'Actual enabled crosscheck flag differs')
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', source, re.M)]
    require(len(roots) == len(set(roots)) == 39, 'Insertion caller root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding',
        'dependency_for': 'red:inline:dfs_d3', 'preceding_binding_count': 50,
        'checked_previous_insertion_callback_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'frozen_sources': {'lnf/lnf_verify.py': hashlib.sha256(verify).hexdigest()},
        'whole_caller_template': CALLER_TEMPLATE,
        'whole_caller_ast_sha256': digest(functions['_red_seq_add']),
        'whole_crosscheck_template': CROSSCHECK_TEMPLATE,
        'whole_crosscheck_ast_sha256': digest(functions['_crosscheck_rejected_add']),
        'enabled_flag_ast_sha256': digest(assignments[0]),
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'finite_necessary_dependency': 'Actual insertion registration, DFS capture/probe, enabled mutable crosscheck, withdrawal and cleanup must preserve the current representation needed by D3 and recover the actual saved payload. This finite caller source/data job adds no runtime layer.',
        'chronology': 'Literal endpoint loop [a,b] reads CURRENT successor key presence. Each fresh node allocates/stores successor set then predecessor set, reads d operands, runs SAME DFS add and LNF add with both tuple arguments evaluated before writes. Paired edge add precedes snapshot, full DFS insertion and false-mode SAME LNF callback. Reject restores BEFORE enabled insertion crosscheck; this crosscheck snapshots/replays DFS/runs mutable offline Tarjan/restores BEFORE diagnostic. The graph stays inserted during this crosscheck. Only normal return proceeds to paired removal and CURRENT [a,b] cleanup. Guard preserves literal root1, key presence, pred length then succ length with short circuit; ordered succ/pred delete precedes whole DFS clock-shift removal and LNF removal with both tuple arguments read before deletes.',
        'outcomes': 'Normal rejected return False requires SAME crosscheck verdict False; True verdict builds diagnostic and propagates before edge withdrawal/cleanup. Accepted probe True is followed by a SEPARATE SAME apply callback, implicit None then caller True; explicit apply rejection propagates without rollback. No equality of probe/apply verdicts/effects or idempotence assumption; mathematical impossibility of the latter error is NOT proved.',
        'derived_current_metadata': 'Actual joint constructor plus supported history and whole normal insertion runs derive current DFS core, BOTH graph registries, d/LNF/outer tuple slots and LNF field ownership/shapes. Actual DFS wrapper receives ordinary BEFORE graph/Jungle/payload/environment reads, not SourceOuterMemory or owner certificates; current metadata derives from caller storage and SAME source effects. Fresh restore row addresses can select a fresh before-call layout. No AFTER storage/frame/history/unchanged data/correct output certificate.',
        'saved_recovery_boundary': 'Actual capture protects its own saved owners and contents across SAME full DFS and false-mode LNF callback. Whole restore plus enabled mutable oracle crosscheck and paired withdrawal derive exact saved six-field DFS reads, unchanged Tree attributes and all five LNF field objects/owners. This equality is to the POST endpoint registration/edge-add, PRE snapshot/DFS-probe state. sourceRedSeqInsertionRun_rejectedSavedData exposes this WITHDRAWN state BEFORE cleanup, plus actual subsequent cleanup; it does NOT assert final data equals either saved data or original pre-registration data.',
        'six_field_payload': 'Child dictionary key order and child-row values, parent dictionary key order/values, root_succ array, optional depth/level dictionary contents/order, interval dictionary key order/two-slot values and reverse dictionary contents/key order; actual restore freshness/alias boundaries retain prior qualifications.',
        'graph_boundary': 'Replay/oracle/restore/diagnostic preserve graph-owned objects/owners. Metadata across registration/add/withdraw/cleanup is proved. General separated add/withdraw original membership cancellation, original pre-registration graph vertex/key order/reference recovery and full endpoint/clock/LNF add-remove inverse are NOT asserted by these roots.',
        'domain': 'Finite successful normal logical plain integer labels/root1 and Boolean modes; ordinary typed Tree, dictionaries/sets/arrays/tuples, metadata-free BEFORE Jungle/graph/payload/environment reads at EACH DFS call, and existing native iteration/tuple/argument/lexical/sort/explicit-error erasures. Before-call Jungle validity/injection/NoNil/clock completeness and legal reachable histories are not established merely by metadata history. Arbitrary roots, disabled crosscheck, malformed/bool-int/custom-key/descriptor/subclass/unowned-alias/concurrent/implicit-failure domains are NOT complete Python correspondence. AST/manual binding is not physical interpreter, existence or termination refinement.',
        'whole_enabled_normal_insertion_caller_control_metadata_proved': True,
        'same_saved_preprobe_six_field_data_before_cleanup_proved': True,
        'enabled_mutable_insertion_crosscheck_saved_data_and_graph_frames_proved': True,
        'constructor_supported_whole_insertion_history_current_metadata_proved': True,
        'original_preregistration_node_clock_lnf_graph_inverse_proved': False,
        'whole_legal_reachable_before_jungle_domain_derived': False,
        'probe_apply_idempotence_assumed': False,
        'mathematical_acceptance_oracle_correctness_proved': False,
        'full_native_physical_interpreter_sort_exception_source_refinement_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'INSERTION_CALLER_REVIEW.md reviews exact whole D3/snapshot statement and domain before a further dependency. Both status/review remain partial; whole statuses advance only after complete proof and review and are not permanently frozen.',
        'next_scope': 'Original pre-registration endpoint/graph key/clock/LNF inverse and exact legal root1/reachable before-call Jungle domain, including separated edge membership cancellation before cleanup; then whole accepted deletion dispatcher after repair commit prefix. All other callers, bitwise/old-alias/native set-order/UF fallback/native/physical/implicit failure/existence/termination/math correctness/D1/D2/configuration/repair/cost/refutation/correction obligations retained. Both papers incomplete; Goal active/reducible first.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'INSERTION_CALLER_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Whole insertion caller/domain binding differs')
    print('Frozen whole insertion caller/enabled crosscheck and50 prior bindings passed;39 roots matched;pre-registration inverse and whole domains partial')


if __name__ == '__main__':
    main()
