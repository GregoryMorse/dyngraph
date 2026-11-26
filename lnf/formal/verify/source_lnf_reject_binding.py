"""Bind actual deletion callback rejection/saved contents and restore branch gate."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_lnf_rehang_binding as preceding

MODULES = ['SourceLnfDeletionReject', 'SourceLnfRejectSnapshotContents', 'SourceLnfDeletionRejectBinding']
MOVED_TEMPLATE = '''
if moved is not None:
    overlay = _make_overlay(pred, dfs_tree, dfs_int, loopheaders)
    demotes = _rehang_repair(moved, overlay, pred, dfs_tree, dfs_int, loopheaders, looptypes)
    if demotes is None: raise ValueError("Irreducible")
    _commit_overlay(overlay, demotes, pred, loopcounts, loopheaders, looptypes)
'''
BIND_TEMPLATE = '''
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
    previous = (FORMAL / 'LNF_REHANG_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous whole private rehang binding differs')
    source = (REPO / 'lnf/lnf_red.py').read_bytes()
    require(hashlib.sha256(source).hexdigest() == '23176d5146f29e143b5b9e214bbd7cd498312e4f95977b88c9b4688019fd6f2f', 'Frozen LNF source differs')
    parsed = ast.parse(source, filename='lnf/lnf_red.py')
    function = next(n for n in parsed.body if isinstance(n, ast.FunctionDef) and n.name == 'do_dec_reducible_tarjan_lnf')
    require(digest(function.body[0]) == digest(ast.parse('curloops = {}').body[0]), 'Actual curloops startup differs')
    require(isinstance(function.body[1], ast.FunctionDef) and function.body[1].name == 'find_loop_head', 'Inert local definition order differs')
    moved = function.body[2]
    require(digest(moved) == digest(ast.parse(MOVED_TEMPLATE).body[0]), 'Actual moved/make/rehang/raise-before-commit block differs')
    raises = [n for n in ast.walk(function) if isinstance(n, ast.Raise)]
    require(len(raises) == 1 and digest(raises[0]) == digest(ast.parse('raise ValueError("Irreducible")').body[0]), 'Sole explicit callback raise scope differs')
    driver = (REPO / 'lnf/lnf_verify.py').read_bytes()
    binding = next(n for n in ast.parse(driver).body if isinstance(n, ast.FunctionDef) and n.name == 'bind_dec_dfs_reducible_lnf')
    require(digest(binding) == digest(ast.parse(BIND_TEMPLATE).body[0]), 'Entire actual capture/probe/callback/except/optional restore/rethrow AST differs')
    roots = []
    for name in MODULES:
        text = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', text, re.M)]
    require(len(roots) == len(set(roots)) == 14, 'Deletion callback rejection root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'checked_previous_rehang_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'preceding_binding_count': 42,
        'frozen_sources': {'lnf/lnf_red.py': hashlib.sha256(source).hexdigest(), 'lnf/lnf_verify.py': hashlib.sha256(driver).hexdigest()},
        'whole_callback_ast_sha256': digest(function), 'inert_local_definition_ast_sha256': digest(function.body[1]),
        'moved_template': MOVED_TEMPLATE, 'moved_ast_sha256': digest(moved),
        'whole_bind_template': BIND_TEMPLATE, 'whole_bind_ast_sha256': digest(binding),
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'actual_rejection_prefix': 'Actual curloops={} allocation, inert local find definition (no call before moved branch), moved-is-not-None/reference gate, SAME overlay initializer/whole normal rehang None result, then logical ValueError("Irreducible") BEFORE commit or later dispatch. This models the explicit source rejection event; physical closure/exception/interpreter allocation correspondence and all implicit exception domains are not claimed. Every original object is preserved from ordinary before StorageLive and actual preceding operations, with LNF counts/header/types and all six DFS data specializations.',
        'saved_contents': 'Snapshot level/dictionary-list/parent/root/reverse contents transport through actual all-original-object frame, without an after-payload certificate or current saved-owner premise. Actual capture and complete deletion probe produce saved contents/current live before callback, then rejecting callback preserves EXACT original saved data. No generic ownership-only frame substitutes for payload effects.',
        'caller_branch_control': 'Explicit bind deletion rejection relation includes actual classifier/subtree/optional capture, complete DFS probe, moved argument binding, same callback rejection and optional restore/rethrow. Callback requires moved reference; actual prepare gate forces TREE classification and snapshot presence. Skipped restore is excluded; actual SourceDfsRestoreRun is extracted. This proves branch/control clauses, not whole original-data rollback or callback-to-current-owner metadata transport.',
        'finite_restore_gap': 'To join target-data restore/graph rollback without a supplied after interface, derive OLD owner/metadata transport through the SAME actual private callback allocations/mutations. Strong heap/saved contents frames already proved; current SnapshotSavedMemory/CallerGraphStorage after callback still require owner provenance. Then compose actual restore/reinsert/crosscheck/rethrow. Do not assume that heap frames alone imply owner frames.',
        'domain': 'Finite successful normal logical native plain integer/container and existing local function/tuple/explicit exception event erasure. Source parameters/tuple operands/guards/raise chronology checked; full caller/interpreter/native/implicit exception/termination/existence/sort/alias acceptance and mathematical repair correctness remain open. No desired after/frame/interface/owner/data/oracle/body/idempotence certificate.',
        'actual_deletion_explicit_raise_before_commit_field_frame_proved': True,
        'actual_capture_probe_callback_original_saved_contents_proved': True,
        'explicit_rejection_TREE_snapshot_and_restore_gate_proved': True,
        'callback_old_owner_transport_complete': False,
        'full_restore_and_graph_rollback_after_actual_callback_complete': False,
        'whole_callback_exception_rejection_crosscheck_rethrow_control_proved': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'LNF_REJECT_REVIEW.md reviews whole snapshot/D3 scopes. Explicit callback field/saved-content/restore-gate clauses closed; exact metadata/restore/rollback and entire scope remain partial. Papers incomplete, Goal active, reducible first.',
        'next_scope': 'Actual callback old-owner/metadata transport as finite necessary dependency of restoring saved snapshots after SourceLnfDeletionRejectRun, then original target-data/graph rollback and full bind/harness crosscheck/rethrow/return. Insertion original graph/probe input, full new-node/all harness/dom/UF/LNF/native/caller and exact jungle/bitwise alias/set order/UF fallback/sort/physical gaps retained. D1/D2 and repair/caller correctness follow. Preserve old proofs/inputs/checkers/caps/corrections/refutations; no new runtime layers.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'LNF_REJECT_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Deletion rejection source/domain binding differs')
    print('Frozen actual callback/bind templates and42 preceding bindings passed;14 roots matched;owner/restore/whole scope partial')


if __name__ == '__main__':
    main()
