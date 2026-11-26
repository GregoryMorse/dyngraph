"""Bind actual all-six snapshot capture, restore data and alias boundaries.

Whole snapshot/rejection/caller scope remains partial; no idempotence premise.
"""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, FROZEN, require, digest
from source_dfs_restore_binding import CALLERS, RESTORE_TEMPLATE
import source_dfs_deletion_loop_binding as preceding

MODULES = ['SourceDfsSnapshotFrames', 'SourceDfsSnapshotListData', 'SourceDfsSnapshotRun',
           'SourceDfsSnapshotRestoreData', 'SourceDfsSnapshotHistory']
SNAPSHOT_TEMPLATE = '''
def snapshot_dfs(dfs_tree, dfs_int, dfs_revint):
    return ({x: list(y) for x, y in dfs_tree.succ.items()}, dict(dfs_tree.pred),
            list(dfs_tree.root_succ), dict(dfs_tree.level) if dfs_tree.use_depth else None,
            {x: list(y) for x, y in dfs_int.items()}, dict(dfs_revint))
'''


def products():
    previous = (FORMAL / 'DFS_DELETION_LOOP_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous full normal deletion/storage/domain binding differs')
    parsed = {}
    for path, expected in dict(FROZEN, **CALLERS).items():
        data = (REPO / path).read_bytes()
        require(hashlib.sha256(data).hexdigest() == expected, 'Frozen source changed: ' + path)
        parsed[path] = ast.parse(data, filename=path)
    template = ast.parse(SNAPSHOT_TEMPLATE).body[0]
    snapshot_body = digest(ast.Module(body=template.body, type_ignores=[]))
    restore_body = digest(ast.Module(body=ast.parse(RESTORE_TEMPLATE).body[0].body, type_ignores=[]))
    anchors = {}
    routes = {}
    for path in CALLERS:
        functions = {n.name: n for n in parsed[path].body if isinstance(n, ast.FunctionDef)}
        prefix = '' if path == 'lnf/lnf_verify.py' else '_'
        snapshot = functions[prefix + 'snapshot_dfs']
        restore = functions[prefix + 'restore_dfs']
        require([a.arg for a in snapshot.args.args] == ['dfs_tree', 'dfs_int', 'dfs_revint'], 'Snapshot bindings differ')
        require(digest(ast.Module(body=snapshot.body, type_ignores=[])) == snapshot_body, 'WHOLE snapshot body/template differs')
        require(digest(ast.Module(body=restore.body, type_ignores=[])) == restore_body, 'WHOLE restore body/template differs')
        value = snapshot.body[0].value
        require(isinstance(value, ast.Tuple) and len(value.elts) == 6, 'Actual snapshot six-value tuple differs')
        fields = ['children_list_comprehension', 'parent_shallow_dict', 'root_list_copy',
                  'depth_boolean_conditional_shallow_level', 'interval_list_comprehension', 'reverse_shallow_dict']
        anchors[path] = {'snapshot_lines': [snapshot.lineno, snapshot.end_lineno], 'snapshot_ast_sha256': digest(snapshot),
                         'restore_lines': [restore.lineno, restore.end_lineno], 'restore_ast_sha256': digest(restore),
                         'field_ast_sha256': {name: digest(node) for name, node in zip(fields, value.elts)}}
        if path == 'lnf/lnf_verify.py':
            names = ['inc_is_reducible', 'dec_is_reducible', 'check_is_reducible', 'bind_dec_dfs_reducible_lnf']
            selected = [functions[n] for n in names]
        elif path == 'lnf/lnf_dom.py':
            selected = [functions[n] for n in ['inc_dom_lnf', 'dec_dom_lnf', '_snapshot_dom', '_restore_dom']]
        else:
            cls = next(n for n in parsed[path].body if isinstance(n, ast.ClassDef) and n.name == 'UFHybridLNF')
            methods = {n.name: n for n in cls.body if isinstance(n, ast.FunctionDef)}
            selected = [methods[n] for n in ['insert_edge', 'delete_edge', '_rebuild', 'add_node', 'remove_node']]
        routes[path] = {n.name: {'lines': [n.lineno, n.end_lineno], 'ast_sha256': digest(n),
                                'coverage': 'Frozen source reviewed; full caller/probe/rejection theorem NOT claimed by this capture/data batch'} for n in selected}
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', source, re.M)]
    require(len(roots) == len(set(roots)) == 53, 'Snapshot declaration count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'source_sha256': FROZEN, 'caller_source_sha256': CALLERS,
        'checked_previous_deletion_loop_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'literal_snapshot_template': SNAPSHOT_TEMPLATE, 'literal_snapshot_body_ast_sha256': snapshot_body,
        'retained_literal_restore_body_ast_sha256': restore_body, 'actual_all_three_helper_bindings': anchors,
        'reviewed_but_unproved_caller_routes': routes,
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'capture_frame': 'Complete fresh list-copy comprehensions write ONLY their newly allocated temporary dictionary and arrays; EVERY existing before object/alias is framed by actual source allocation/write separation, including prior snapshot fields. Parent/level/reverse shallow dict and root-list copies are fresh actual allocations. No correct snapshot/output owner/type/interface certificate.',
        'native_list_dictionary_contents': 'SnapshotDictionaryLists describes ordinary BEFORE native data. Actual entry/cell/list reads and fresh allocation/store derive ALL payloads/absent keys/order through complete comprehension, with native finite key-order completeness/Nodup as explicit input-domain facts. Final data/order is output; no copied-value/final-map certificate. Stored entries are computed from heap, not extracted data from a Prop witness.',
        'complete_six_capture': 'Actual source order succ comprehension, pred shallow dict, root list, BOOLEAN use_depth conditional level dict-or-None, interval comprehension, reverse shallow dict, immutable tuple erasure. Ordinary BEFORE DfsSnapshotReads supplies input payload/native dictionary domain; sourceDfsSnapshot_contents derives exact all-six captured payload/absence/key-order/None from SAME produced heaps. Tuple slot bindings derive actual returned six-field order; True/False depth branches covered. No before-correct-snapshot premise.',
        'restore_data': 'sourceCopiedRestore_data derives exact target payload/absent keys/order from actual clear, WHOLE source-read/fresh-list comprehension, empty-target bulk update. Source/target distinctness is explicit current input alias-domain condition, still to derive on each actual caller path. sourceShallowRestore_data and snapshotRootSlice_data derive shallow dict/order and in-place root-list values. Snapshot data here is read BEFORE restore; protection from original capture through actual probes is NOT yet assumed proved.',
        'identity_and_alias': 'Outer targets update in place and whole Tree attributes/pointers remain covered by retained literal restore proofs. Fresh copied inner arrays install new references. sourceCopiedRestore_oldArrayAliases proves EVERY array already present BEFORE restore stays as it was, including an external alias to a probe-mutated old child/interval list. sourceCopiedRestore_aliasContents combines exact restored dictionary values with retained old-alias values. This is precise logical identity/alias behavior, not complete bytewise heap restoration. No fresh allocation equality, deep nested-value clone or physical layout claim.',
        'snapshot_history': 'Actual complete snapshot operations derive maintained primitive/source histories and storage as OUTPUT. Current temporary type from successful write; temporary owner from source allocation and preceding live storage/owner transport. Both existing seed families can compose these produced histories; generic supported history is not caller exhaustion.',
        'complete_literal_six_snapshot_capture_contents_in_native_domain_proved': True,
        'copied_shallow_root_restore_payload_and_order_in_current_domain_proved': True,
        'restore_rewinds_external_old_inner_array_aliases': False,
        'full_snapshot_content_and_rejection_correspondence_complete': False,
        'actual_full_restore_binding_complete': False,
        'whole_snapshot_binding_closed': False,
        'whole_D3_closed': False,
        'whole_scope_review': 'DFS_SNAPSHOT_REVIEW.md reviews the WHOLE claim before further layers. Capture/ordinary restore-data/alias/source-history finite gap closed; snapshot_binding advances open→partial only. Missing actual snapshot protection through every probe, full six-field restored BEFORE correspondence, required identities/aliases/domain acceptance, all harness insertion/deletion/offline-check paths, dom/jsucc/auxiliary/node rollback, UF direct reject/fallback/rebuild/new-node routes, graph withdrawals/reinsertions and LNF precommit preservation. Whole scopes not frozen and not falsely closed from AST hashes.',
        'next_scope': 'Continue actual caller probe protection and all-six restore correspondence, then each rejection direction and graph-new-node rollback. UF fallback uses rebuild after edge withdrawal, not its saved DFS snapshot; exact pre-jungle restoration on this route remains unproved and requires source/kernel review. No probe/apply idempotence premise. Preserve every prior proof/counterexample/correction/retraction/source/edition/checker/cap and physical/interpreter/cost/sort/exception/termination/D1-D2 gap. No new allocator/ABI/GC/GIL/compiler layer; both papers incomplete; Goal active, reducible first.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'DFS_SNAPSHOT_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Literal snapshot/copy/restore/alias/domain binding differs')
    print('All three WHOLE snapshot/restore helpers matched;29 prior bindings and53 capture/data/history roots passed;full caller/rejection/snapshot scope remains partial')


if __name__ == '__main__':
    main()
