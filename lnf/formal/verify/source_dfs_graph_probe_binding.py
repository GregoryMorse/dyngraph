"""Bind complete helper graph frames and actual deletion rollback fragment."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, FROZEN, require, digest
from source_dfs_restore_binding import CALLERS
import source_dfs_caller_graph_binding as preceding

MODULES = ['SourceDfsGraphProbeFrame', 'SourceDfsGraphInsertionFrame', 'SourceDfsGraphDeletionFrame',
           'SourceDfsCallerReadFrames', 'SourceDfsGraphRestoreComposition', 'SourceDfsCallerDeletionRollback']
DELETION_CALLER_TEMPLATE = '''
def bind_dec_dfs_reducible_lnf(x, y, root, succ, pred, data, _):
    cur_edge = dfs.do_classify_edge(data[0][0], data[0][1], x, y)
    moved = data[0][0].subTree(y) if cur_edge == dfs.TREE_EDGE else None
    snap = snapshot_dfs(data[0][0], data[0][1], data[0][2]) if moved is not None else None
    dfs.do_dec_remove_edge_dfs(succ, pred, data[0][0], data[0][1], data[0][2], x, y)
    try:
        do_dec_reducible_tarjan_lnf(x, y, cur_edge == dfs.FORWARD_EDGE, pred, data[0][0], data[0][1], data[1][0], data[1][1], data[1][2], moved=moved)
    except ValueError:
        if snap is not None: restore_dfs(snap, data[0][0], data[0][1], data[0][2])
        raise
'''


def products():
    previous = (FORMAL / 'DFS_CALLER_GRAPH_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous paired graph/source/domain binding differs')
    parsed = {}
    for path, expected in dict(FROZEN, **CALLERS).items():
        source = (REPO / path).read_bytes()
        require(hashlib.sha256(source).hexdigest() == expected, 'Frozen source differs: ' + path)
        parsed[path] = ast.parse(source, filename=path)
    verify = {n.name: n for n in parsed['lnf/lnf_verify.py'].body if isinstance(n, ast.FunctionDef)}
    callee = verify['bind_dec_dfs_reducible_lnf']
    template = ast.parse(DELETION_CALLER_TEMPLATE).body[0]
    require(digest(callee) == digest(template), 'Whole deletion caller/classification/conditional snapshot/restore/rethrow AST differs')
    outer = verify['_red_seq_rem']
    remove = preceding.fragments(outer, 'succ[a].remove(b)\npred[b].remove(a)')
    reinsert = preceding.fragments(outer, 'succ[a].add(b)\npred[b].add(a)')
    actual_call = outer.body[2].body[0]
    expected_call = ast.parse('bind_dec_dfs_reducible_lnf(a, b, root, succ, pred, ((d[0], d[1], d[2]), l), None)').body[0]
    require(digest(actual_call) == digest(expected_call), 'Outer actual DFS receiver tuple/graph/x-y binding differs')
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', source, re.M)]
    require(len(roots) == len(set(roots)) == 85, 'Graph probe/interleaving declaration count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'source_sha256': FROZEN, 'caller_source_sha256': CALLERS,
        'checked_previous_caller_graph_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'actual_deletion_outer_binding': {'whole_ast_sha256': digest(outer), 'remove': remove, 'reinsert': reinsert,
                                         'callee_tuple_ast_sha256': digest(actual_call)},
        'whole_deletion_callee_template': DELETION_CALLER_TEMPLATE, 'whole_deletion_callee_ast_sha256': digest(callee),
        'literal_callee_lines': [callee.lineno, callee.end_lineno],
        'actual_LNF_callback_retained_but_not_proved': {'ast_sha256': digest(callee.body[4].body[0]),
                                                      'restore_rethrow_ast_sha256': digest(callee.body[4].handlers[0])},
        'graph_helper_frames': 'Complete SAME-source finite normal insertion and deletion derive GraphPayloadFrame for ALL existing graph dictionary/private5 and successor/predecessor set/private6 objects. Precise Tree/child/parent/clock/reverse/ci/visited/stack/frame/cursor effects, live clear/copies/selectors/next/push/pop/finish/subTree/startup/top-level branches produce current receiver separation and frames. Generic maintained history transports metadata only and NEVER implies graph payload protection. Original saved-snapshot proofs untouched.',
        'capture_probe_restore': 'Actual all-six capture plus complete insertion/deletion probe plus actual full restore derive original six-field values/absence/list/key order and entire Tree attributes AND graph payload frames/current BOTH graph registries. Capture derives probe-entry memory and deletion succ pointer; current owners/storage come from actual preceding operations. No future GraphPayloadFrame/current registry/unchanged-after/probe correctness certificate.',
        'edge_DFS_reads': 'Actual paired graph edge methods only mutate sets. NonSetHeapFrame derives every ordinary DFS attribute/dictionary/array data read at graph edit and graph reinsertion; no correct after six-field data certificate. It covers raw pointer/data read shape independently of set cells/graph ownership.',
        'deletion_interleaving': 'SourceCallerDeletionRollback_fragmentData consumes ordinary BEFORE CallerGraphStorage/DfsSnapshotReads and actual graph remove, capture, COMPLETE source deletion, full restore, and graph reinsert runs. It derives final original six-field data/Tree attributes/BOTH graph dictionary objects/order/cell pointers and ALL original graph-owned set memberships/current BOTH registries. Literal original succ[x]/pred[y] receiver IDs and original edge presence are OUTPUTS of actual normal remove calls, including alias cases; no guard/after certificate or idempotence input. Fresh visited/private sets are not asserted identical to the entire old heap.',
        'exact_source_scope': 'Whole frozen ASTs/templates and35 prior bindings retained. Outer graph remove/actual DFS tuple argument/callee classification/optional snapshot/probe/restore/rethrow/reinsert are bound in actual _red_seq_rem and bind_dec_dfs_reducible_lnf. The theorem covers the captured graph/DFS rollback fragment. LNF callback effects/rejection decision/rethrow and optional None/crosscheck/full caller control are still unproved, explicitly retained rather than erased.',
        'domain': 'Existing finite successful normal logical native integer-key/container/default Tree/Boolean snapshot and explicit ordinary BEFORE storage/read domains. Insertion graph frames use ordinary initial Jungle/layout/env/source graph view; current metadata is derived through actual source projection. Complete caller constructor/predecessor/operand/native-domain acceptance still requires review/proof. Logical cursor erasure/invalidation/exception/interpreter/termination and enabled-depth/check/NoNil boundaries remain. Membership recovery is not native set enumeration/bitwise heap/alias identity; old detached arrays retain current probe values, restored cells stay fresh.',
        'complete_actual_insertion_and_deletion_graph_payload_frames_in_current_domains': True,
        'actual_capture_insertion_and_deletion_restore_original_DFS_and_graph_frames': True,
        'actual_graph_edit_DFS_reads_derived_without_after_certificate': True,
        'actual_captured_deletion_rollback_graph_DFS_fragment_data_proved': True,
        'actual_original_edge_presence_and_receiver_IDs_derived_from_remove': True,
        'whole_callback_rejection_optional_snapshot_crosscheck_control_proved': False,
        'actual_insertion_graph_edit_to_probe_input_domain_complete': False,
        'whole_new_node_DFS_LNF_UF_rejection_rollback_proved': False,
        'caller_constructor_full_predecessor_registry_domain_derived': False,
        'UF_fallback_rebuild_exact_original_jungle_proved': False,
        'native_set_iteration_order_and_bitwise_heap_recovery_proved': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'DFS_GRAPH_PROBE_REVIEW.md reviews entire exact snapshot/D3 scope before further layers. Named complete helper graph-data frame and actual captured deletion interleaving/data clauses closed. Entire status/review partial; both papers incomplete; Goal active, reducible first.',
        'next_scope': 'Bind optional non-tree snapshot/restore omission and actual rejection/callback/crosscheck/rethrow control; actual insertion graph-edit to probe input from original source domain; full new-node original DFS-clock/tree/LNF/UF rollback and predecessor constructor/operand domain. Then every harness/dom/UF/LNF precommit and UF fallback exact pre-jungle equality proof or preserved kernel refutation/minimal correction. D1/D2 and repair/caller follow. Preserve all old proofs/axioms/inputs/editions/counterexamples/corrections/retractions/checkers/caps/native/physical/cost/sort/termination gaps; no low-level layer or unchanged-after/idempotence/accepted selector-oracle/final-jungle shortcut.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'DFS_GRAPH_PROBE_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Graph probe/interleaving source/domain binding differs')
    print('Whole frozen templates and35 prior bindings passed;85 actual graph probe/deletion interleaving roots matched;whole caller/rejection/native scope partial')


if __name__ == '__main__':
    main()
