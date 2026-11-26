"""Bind enabled deletion diagnostic/control and complete explicit rejection branch."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
from source_lnf_owner_binding import REM_TEMPLATE
import source_offline_crosscheck_binding as preceding

MODULES = ['SourceCrosscheckDiagnostic', 'SourceCrosscheckDeletionControl', 'SourceRedSeqDeletionRejection']
WHOLE_REM_TEMPLATE = '''
def _red_seq_rem(root, succ, pred, d, l, a, b):
    succ[a].remove(b)
    pred[b].remove(a)
    try:
        bind_dec_dfs_reducible_lnf(a, b, root, succ, pred, ((d[0], d[1], d[2]), l), None)
    except ValueError:
        succ[a].add(b)
        pred[b].add(a)
        if REJECTION_CROSSCHECK: _crosscheck_rejected_rem(succ, pred, d, a, b)
        return False
    for n in (a, b):
        if n != root and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0:
            del succ[n]
            del pred[n]
            dfs.remove_node_dfs(d[0], d[1], d[2], n)
            remove_node_lnf(n, l[1], l[2])
    return True
'''


def products():
    previous = (FORMAL / 'OFFLINE_CROSSCHECK_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous actual mutable oracle/replay binding differs')
    driver = (REPO / 'lnf/lnf_verify.py').read_bytes()
    parsed = ast.parse(driver, filename='lnf/lnf_verify.py')
    functions = {n.name: n for n in parsed.body if isinstance(n, ast.FunctionDef)}
    crosscheck = functions['_crosscheck_rejected_rem']
    rem = functions['_red_seq_rem']
    require(digest(crosscheck) == digest(ast.parse(preceding.CROSSCHECK_TEMPLATE).body[0]), 'Whole enabled deletion crosscheck differs')
    require(digest(rem) == digest(ast.parse(WHOLE_REM_TEMPLATE).body[0]), 'Whole actual deletion harness differs')
    prefix = ast.Module(body=rem.body[:3], type_ignores=[])
    require(digest(prefix) == digest(ast.parse(REM_TEMPLATE)), 'Actual remove/binder/except/readd/crosscheck/False branch differs')
    verdict_branch = crosscheck.body[-1]
    require(isinstance(verdict_branch, ast.If) and isinstance(verdict_branch.test, ast.Name) and verdict_branch.test.id == 'verdict',
            'Actual verdict branch differs')
    raise_stmt = verdict_branch.body[0]
    require(isinstance(raise_stmt, ast.Raise) and isinstance(raise_stmt.exc, ast.Call)
            and isinstance(raise_stmt.exc.func, ast.Name) and raise_stmt.exc.func.id == 'ValueError',
            'Actual explicit false-positive exception differs')
    diagnostic = raise_stmt.exc.args[-1]
    require(isinstance(diagnostic, ast.DictComp) and digest(diagnostic) == digest(ast.parse(
        '{x: sorted(y) for x, y in succ.items()}', mode='eval').body), 'Actual sorted graph diagnostic differs')
    roots = []
    for name in MODULES:
        text = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', text, re.M)]
    require(len(roots) == len(set(roots)) == 26, 'Diagnostic/control/rejection root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'checked_previous_offline_binding_sha256': hashlib.sha256(previous).hexdigest(), 'preceding_binding_count': 45,
        'frozen_driver_source_sha256': hashlib.sha256(driver).hexdigest(), 'REJECTION_CROSSCHECK': True,
        'whole_crosscheck_template': preceding.CROSSCHECK_TEMPLATE, 'whole_crosscheck_ast_sha256': digest(crosscheck),
        'whole_harness_template': WHOLE_REM_TEMPLATE, 'whole_harness_ast_sha256': digest(rem),
        'rejecting_branch_template': REM_TEMPLATE, 'rejecting_branch_ast_sha256': digest(prefix),
        'verdict_branch_ast_sha256': digest(verdict_branch), 'diagnostic_ast_sha256': digest(diagnostic),
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'finite_necessary_dependency': 'The enabled crosscheck precedes the harness False return. Its True verdict builds a diagnostic and raises instead of returning; omitting those operations would not prove the actual rejecting branch. This finite source/control/data job adds no allocator/ABI/GC/GIL/compiler layer.',
        'diagnostic_field_frame': 'Actual current succ.items key/row reads, logical sorted call and fresh returned array, dictionary comprehension allocation/write/tail produce ordinary private memory and all old-object/owner/live frames. Fresh dictionary stores only source-produced fresh array references. Frame is independent of ordering. Uses existing any-permutation logical sort erasure; actual native sorted correspondence/ordering/intermediate effects/implicit exceptions are NOT upgraded or assumed proved.',
        'verdict_control': 'False verdict yields implicit None with identical source state. True verdict executes actual diagnostic then explicit logical deletion false-positive ValueError with source/target/diagnostic args. Outcomes retain both paths; no accepted/rejected oracle verdict is an input. Physical exception constructor/traceback/interpreter/refcount/implicit failure semantics remain open.',
        'actual_graph_owner_derivation': 'Current old graph owners follow actual capture primitive history, paired remove owners, complete deletion effects, mutable oracle effects, actual restore graph frame and paired readd owners. Supplied current/after graph-owner certificate is not used. Diagnostic old-object/owner/live effects derive current graph/Tree/child/clock metadata.',
        'complete_explicit_rejecting_branch': 'Actual paired remove -> same whole binder prepare/probe/callback/restore/rethrow -> paired readd -> enabled full deletion crosscheck prefix/verdict -> normal False return or false-positive propagation. Derives original six DFS fields/Tree, BOTH graph dictionaries/key order/references/all original graph-owned set memberships for either outcome. Returned False derives the SAME offline False verdict and no diagnostic writes; propagated false-positive derives SAME True verdict and actual diagnostic run. Accepted isolated-node cleanup is not this explicit rejecting branch.',
        'domain': 'Finite successful normal logical plain integer/native containers, ordinary before CallerGraphStorage/DFS data and existing source lexical/tuple/explicit-error/sort/native erasures. Source explicit ValueError branch, not every Python ValueError/implicit failure. Caller original LNF nonalias/provenance and tuple operand/refinement domain still to derive. No unchanged after/frame/interface/owner/body/accepted oracle/probe-apply idempotence premise.',
        'enabled_explicit_deletion_rejection_control_and_DFS_graph_data_in_current_erasure_domain_proved': True,
        'normal_harness_return_derives_actual_offline_false_verdict': True,
        'false_positive_propagation_derives_actual_true_verdict_and_diagnostic': True,
        'native_diagnostic_sorted_correspondence_and_order_proved': False,
        'full_physical_exception_interpreter_and_implicit_failure_scope_complete': False,
        'original_LNF_nonalias_init_and_probe_restore_binding_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'REJECTION_CONTROL_REVIEW.md reviews entire snapshot/D3 scopes and explicitly separates current erasure-domain control/data from native/physical/constructor/caller residuals. Both ledger status/reviews partial, papers incomplete, persistent Goal active, reducible first.',
        'next_scope': 'Actual init_lnf -> init_with_root_lnf/add_node_lnf constructor and caller tuple operands: derive original counts/header/types/entries/tuple allocation identity/nonalias/storage metadata, then their protection across SAME DFS probe/restore/binder/crosscheck. Reuse existing exact saved-payload receiver-role frames where justified by actual constructor provenance, not guessed disjointness. Preserve all insertion/new-node/accepted cleanup/other harness/dom/UF/LNF/native/physical/bitwise alias/set-order/UF fallback/sort/existence/termination/correctness/D1/D2/general repair/cost clauses, no new runtime layer.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'REJECTION_CONTROL_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Explicit rejecting deletion branch source/domain binding differs')
    print('Whole frozen crosscheck/harness/rejection diagnostic templates and45 prior bindings passed;26 roots matched;explicit branch control/data proved in current erasure domain, whole scopes partial')


if __name__ == '__main__':
    main()
