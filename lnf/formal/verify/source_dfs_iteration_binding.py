"""Bind all four ordinary NORMAL initialized insertion-loop branches.

Pending entry, startup, whole-run classification and full D3 closure remain open.
No future memory, desired control step or unchanged after-state is an input to
SourceInitializedIterationRun or initializedIteration_projection.
"""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
from source_dfs_d3_binding import FORMAL, REPO, FROZEN, require, digest
import source_dfs_loop_binding as preceding


def products():
    expected = preceding.products()
    previous = (FORMAL / 'DFS_LOOP_SOURCE_BINDING.json').read_bytes()
    require(previous == expected, 'Previous complete loop-operation/hybrid/Tree binding differs')
    module = ast.parse((REPO / 'dfs.py').read_bytes())
    insertion = next(n for n in module.body if isinstance(n, ast.FunctionDef) and n.name == 'do_inc_add_edge_dfs')
    hybrid = next(n for n in insertion.body if isinstance(n, ast.FunctionDef) and n.name == 'insHybridDFS')
    loop = hybrid.body[1]
    finished, selected, increment, branches = loop.body[3:]
    require(isinstance(loop, ast.While) and isinstance(finished, ast.If)
            and isinstance(selected, ast.Assign) and isinstance(increment, ast.AugAssign)
            and isinstance(branches, ast.If), 'Expected complete literal initialized loop shape')
    graph = branches.body[0]
    tree = branches.orelse[0]
    anchors = [('while_guard', loop.test), ('header_f', loop.body[0]), ('header_u', loop.body[1]),
               ('pending_test', loop.body[2].test), ('finished_test', finished.test),
               ('exit_timestamp', finished.body[0]), ('last_pop', finished.body[1]), ('continue', finished.body[2]),
               ('old_index_selection', selected), ('same_frame_increment', increment),
               ('mode_test', branches.test), ('graph_candidate_test', graph.test),
               ('actual_parent_argument_remove', graph.body[0]), ('same_child_add', graph.body[1]),
               ('same_heap_window_max', graph.body[2]), ('graph_pending_push', graph.body[3]),
               ('tree_candidate_test', tree.test), ('tree_pending_push', tree.body[0])]
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'source_sha256': FROZEN,
        'checked_complete_loop_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'complete_hybrid_ast_sha256': digest(hybrid),
        'complete_initialized_body_ast_sha256': [digest(n) for n in loop.body[3:]],
        'source_anchors': {name: {'lines': [node.lineno, node.end_lineno], 'ast_sha256': digest(node)} for name, node in anchors},
        'scope': 'An actual NORMAL while iteration whose current top frame is already initialized, under current ordinary typed source representation and the BEFORE protected source/target control invariant. Every finish, skip, Tree push and graph reparent/widen/push branch is covered on SAME chronological heaps. This is not pending-entry, startup, termination/exception or full D3 closure.',
        'current_memory': 'SourceLoopLayout shares the SAME injective labels across Tree, graph and clock. SourceLoopMemory combines current live storage, GraphHierarchy, actual private frames/stack/buffers/visited, current natural-key clocks/ci/ts, graph dictionary/sets, actual virtual_root and dfs_tree/stack/visited/succ/t bindings. These are before representations; next versions are theorem outputs.',
        'source_order': 'Actual while len and header stack[-1]/u, children-is-None false, literal finished guard. Finish executes conditional exit timestamp then actual last pop/continue. Otherwise children[OLD idx], SAME frame increment and v binding precede mode/candidate guards; rejection skips, Tree eligibility pushes the fresh literal pending dictionary, graph eligibility executes current pred[v] read and SAME remove/add, ci high/post/max/store, then the SAME fresh pending push.',
        'readonly_observations': 'Mode and range helper observations use the SAME typed heap and fixed environment. Raw mode observation identifies the literal outer branch; sourceCandidateFilter includes that same cached read in its pure helper interpretation. Tree virtual_root and pred argument observations precede writes and are frame-equivalent regardless of pure read ordering. This safety interpretation asserts no physical trace/read-count/cost equality or callbacks/overloaded-object semantics.',
        'actual_actions': 'sourcePushStatement evaluates actual stack/v, fresh literal four-key dictionary, then list append and derives PrivateStackPushRun. sourcePopStatement derives the actual returned pop value; its top identity is an output. SourceReparentStatementRun retains env u/v/tree, current pred field/key argument, root and SAME full normal Tree write traces. Current parent representation derives the decoded old parent and resulting hierarchy. sourceWidenStatement uses actual v and literal max/store. All current views/frames/live storage follow on produced heaps.',
        'projection': 'initializedIteration_projection accepts current BEFORE memory, initialized before frame, BEFORE ProtectedGraphControl and SourceInitializedIterationRun. It constructs result Tree, source state and slots, current memory, actual logical GraphContinuationStep, next protected control and TargetEdgeFrame. No after view/desired step/selected node/admissibility/unchanged heap is supplied. Source Boolean comparisons and actual buffer reads derive every guard/selection. initializedIteration_targetRead yields the actual final pred[y] read from before pred[y]=x and the constructed output memory.',
        'residual_scope': 'NEXT integrate pending-frame entry: actual visited/entry timestamp, ancestor mode and flag store, mutable live clear where needed, actual conditional graph/Tree fresh copy and children store, then compose with this complete initialized branch. Before ProtectedGraphControl is independently proved for the prior abstract prefix/guarded footprint but its derivation along the complete actual source prefix/startup remains open. Bind current constructor/owner/root history and remaining call/target/stack/visited/startup environments; induct whole normal runs and derive adopting/non-adopting classification, then combine ALL-field early returns before reviewing/promoting D3. Broader reverse/root enumeration, D1/D2 final configuration, total exceptions/termination and all costs retain their scopes. Snapshot_binding then D1/D2 and repair/caller. Both papers incomplete, Goal active, original controls/papers/counterexamples/physical gaps unchanged; no physical allocator/ABI/GC/GIL/compiler expansion.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--write', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    path = FORMAL / 'DFS_ITERATION_SOURCE_BINDING.json'
    data = products()
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'D3 initialized iteration source/scope binding differs')
    print('Frozen complete hybrid/Tree AST and four NORMAL initialized source iteration branches passed')


if __name__ == '__main__':
    main()
