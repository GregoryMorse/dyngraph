"""Bind actual normal phase-run target protection and literal stack startup.

The run split and target-parent read are derived. Full outer startup/history,
exception/termination and complete D3 review remain explicit.
"""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
from source_dfs_d3_binding import FORMAL, REPO, FROZEN, require, digest
import source_dfs_entry_binding as preceding


def products():
    expected = preceding.products()
    previous = (FORMAL / 'DFS_ENTRY_SOURCE_BINDING.json').read_bytes()
    require(previous == expected, 'Previous complete pending/prefix/Tree source binding differs')
    module = ast.parse((REPO / 'dfs.py').read_bytes())
    insertion = next(n for n in module.body if isinstance(n, ast.FunctionDef) and n.name == 'do_inc_add_edge_dfs')
    hybrid = next(n for n in insertion.body if isinstance(n, ast.FunctionDef) and n.name == 'insHybridDFS')
    loop = hybrid.body[1]
    graph = loop.body[-1].body[0]
    anchors = [('callee_stack_literal', hybrid.body[0]), ('while_guard', loop.test),
               ('pending_entry', loop.body[2]), ('initialized_finish', loop.body[3]),
               ('old_index_select', loop.body[4]), ('same_frame_increment', loop.body[5]),
               ('actual_mode_branches', loop.body[6]), ('actual_parent_argument_remove', graph.body[0]),
               ('same_child_add', graph.body[1]), ('window_max', graph.body[2]), ('fresh_pending_push', graph.body[3]),
               ('outer_lca', insertion.body[-6]), ('outer_ci', insertion.body[-5]),
               ('outer_remove', insertion.body[-4]), ('outer_add', insertion.body[-3]),
               ('outer_time', insertion.body[-2]), ('actual_callee_call', insertion.body[-1])]
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'source_sha256': FROZEN,
        'checked_complete_entry_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'complete_hybrid_ast_sha256': digest(hybrid),
        'source_anchors': {name: {'lines': [node.lineno, node.end_lineno], 'ast_sha256': digest(node)} for name, node in anchors},
        'encoded_reparent': 'SourceEncodedReparentRun binds actual env tree/u/v, actual root/pred field and current pred[v] read to encoded before node/child/old-parent labels. SAME full remove/add calls compute reparentedHierarchy. The raw trace forgets to the previously checked literal SourceReparentStatementRun; no correct after-tree or future-memory premise is added.',
        'initialized_effect': 'Every actual finish/skip/Tree-push/graph-reparent-widen-push case computes its Tree result from primitive arguments. Current views/guards/selected nodes/logical control/protection/target frame are outputs. Encoded node and child labels are identified with actual header/selection results by before label injection.',
        'suffix': 'SourceSuffixStep contains actual pending entries and initialized normal effects on produced storage/environment/computed Tree. sourceSuffixRun_projection derives every next current view/control and target-edge frame. sourceSuffix_targetRead yields actual final pred[y]=x from current before parent and protected control.',
        'whole_normal_run': 'sourceHybridRun_projection starts at ordinary initial current source memory and inducts the actual SourceSuffixStep run. Before first true graph entry it DERIVES fixed-tree logical prefix reach; false cached flags follow from that prefix invariant. At actual first graph entry y/earlier x geometry DERIVES protection. Subsequent actual steps preserve it. Neither correct execution split, logical prefix path, accepted suffix nor protected-after certificate is supplied. sourceHybridRun_targetRead derives actual final target parent/read for any finite normal phase run.',
        'callee_stack_start': 'sourceStackStartStatement reads actual u, allocates the literal four-key pending frame then one-element stack list, and binds stack to its produced reference. SourceCalleeBeforeStack includes BEFORE current Tree/graph/clock, actual empty visited representation, root and callee fixed bindings but no stack or initial-control result. sourceCallee_stack_projection constructs heapHybridInitial current memory. sourceCallee_normalRun_targetRead composes the literal startup and whole normal run endpoint.',
        'source_scope': 'Ordinary NORMAL typed source phase semantics with pure same-heap header/mode/root/pred observations; no physical event/read-count/callback/cost equality. Computed pure Tree indices carry actual primitive argument effects and do not assert a desired accepted final configuration. Normal traces include actual complete optional level-write/read-only-validation footprints; total method termination/exception and D1/D2 configuration remain separate.',
        'residual_scope': 'NEXT compose the FULL actual outer startup: leading fresh visited allocation/inert definitions/guard, actual LCA returned root, ci post/post RHS fresh array, SAME initial remove/add, later ts=ci[0], actual callee u/t/ts and captured bindings, then the checked literal frame/stack initializer. Bind current/enclosing constructor-owner/root representation history and ordinary old-jungle guard/endpoint distinctions. Derive normal active adoption and non-adoption classification, combine every Tree/jungle/interval/reverse field early-return frame, review complete D3 before promotion. Full normal loop boundary/exhaustiveness/return/call binding is not silently complete. Broader reverse/root enumeration, D1/D2 full configuration, exceptions/termination and all costs retain scopes. Snapshot_binding then D1/D2 and repair/caller. Both papers incomplete, Goal active, all original controls/proofs/papers/counterexamples/corrections/physical gaps preserved; no new physical allocator/ABI/GC/GIL/compiler layer.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--write', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    path = FORMAL / 'DFS_SUFFIX_SOURCE_BINDING.json'
    data = products()
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'D3 normal run/stack startup source scope binding differs')
    print('Frozen complete hybrid/Tree AST, normal run target effect and literal stack startup source binding passed')


if __name__ == '__main__':
    main()
