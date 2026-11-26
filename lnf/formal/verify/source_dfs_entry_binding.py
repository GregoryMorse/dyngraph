"""Bind actual pending entry, Tree prefix and first graph-entry source phases.

Whole outer startup, constructor history, normal suffix/run classification and
complete D3 remain open; no logical prefix path or protected seed is supplied.
"""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
from source_dfs_d3_binding import FORMAL, REPO, FROZEN, require, digest
import source_dfs_iteration_binding as preceding


def products():
    expected = preceding.products()
    previous = (FORMAL / 'DFS_ITERATION_SOURCE_BINDING.json').read_bytes()
    require(previous == expected, 'Previous complete initialized/hybrid/Tree source binding differs')
    module = ast.parse((REPO / 'dfs.py').read_bytes())
    insertion = next(n for n in module.body if isinstance(n, ast.FunctionDef) and n.name == 'do_inc_add_edge_dfs')
    hybrid = next(n for n in insertion.body if isinstance(n, ast.FunctionDef) and n.name == 'insHybridDFS')
    loop = hybrid.body[1]
    pending = loop.body[2]
    mode = pending.body[3]
    require(isinstance(pending, ast.If) and isinstance(mode, ast.If)
            and isinstance(mode.body[0], ast.For) and isinstance(mode.body[1].value, ast.IfExp),
            'Expected complete literal pending entry/live-clear/conditional-copy shape')
    anchors = [('while_guard', loop.test), ('header_f', loop.body[0]), ('header_u', loop.body[1]),
               ('pending_test', pending.test), ('actual_visit', pending.body[0]),
               ('entry_timestamp', pending.body[1]), ('same_frame_ancestor_flag_store', pending.body[2]),
               ('actual_cached_mode_test', mode.test), ('captured_live_child_clear', mode.body[0]),
               ('graph_conditional_copy_and_store', mode.body[1]),
               ('nonroot_comparison', mode.body[1].value.test), ('actual_nonroot_graph_copy', mode.body[1].value.body),
               ('root_reverse_comprehension', mode.body[1].value.orelse), ('actual_tree_copy_and_store', mode.orelse[0])]
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'source_sha256': FROZEN,
        'checked_complete_initialized_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'complete_hybrid_ast_sha256': digest(hybrid), 'complete_pending_ast_sha256': digest(pending),
        'source_anchors': {name: {'lines': [node.lineno, node.end_lineno], 'ast_sha256': digest(node)} for name, node in anchors},
        'entry_start': 'sourceVisitedStatement reads actual visited/u and performs membership-preserving set insert. Actual conditional entry timestamp then updates literal slot/reverse/ts. SourceModeStatementRun reads SAME actual tree/f/u/t, executes actual parent-walk ancestor helper and stores its returned Boolean in SAME f. SourceEntryStartRun composes produced visited/timestamp/flag heaps and derives full current source views, logical ancestor guard and f/u bindings.',
        'tree_entry': 'Actual true pending test derives children None. False actual ancestor result, arbitrary actual Tree-child payload read/fresh copy and subsequent children pointer assignment construct initialized Tree frame and current views. The copied list is tree.children[u] as a result from current heap, not an encoded correct after premise. Full HybridTreePrefixStep.enter follows.',
        'graph_entry': 'Current target parent Some(x) plus node != x, actual true ancestor start, captured current child-array pointer and live mutable clear derive changed hierarchy, target-edge frame and private/clock/graph/root views. Cursor advances while SAME child list mutates; skipped children remain explicit, no complete-clear assertion. Root-None/current parent and actual guard derive node != virtual root; after-clear actual root attribute/unequal test therefore returns true. Actual succ/key/set read/fresh copy and children pointer assignment produce graph frame/current memory/GraphContinuationStep.enter.',
        'initialized_prefix': 'All normal initialized Tree-mode finish/pop, skip and pending-push cases use current before false flag and actual reads/writes, WITHOUT targetVisited/ProtectedGraphControl. Graph-push alternative contradicts that actual current flag. This makes the prefix usable before y entry.',
        'actual_prefix_and_seed': 'SourcePrefixStep and finite Reach consist of actual pending Tree entry and normal initialized Tree actions, with current header/node/flag/pending observations. sourcePrefixRun_projection constructs logical HybridTreePrefix reach and current memory. actualPrefix_firstGraph derives first true entry node y and earlier visited x using existing geometry, not an accepted logical path/visited certificate. actualPrefix_graphEntryProtected combines SAME actual graph clear/copy/store and constructs protected source/target control plus target-edge frame.',
        'ordinary_inputs': 'Current typed ordinary source heap/layout/storage roles and actual bindings, initial SourceLoopMemory, current target parent Some(x), initial actual-parent logical guard false and target != source for first-entry seed. These ordinary before/startup conditions remain to be combined with existing actual outer LCA/attachment/ci/time/visited/stack operations and enclosing constructor-owner/root history. No correct future memory, copied payload, logical path, visited/adoption/family or protected-after certificate is supplied.',
        'phase_scope': 'Prefix relation observes pending entry and initialized processing as source phases. Headers/mode observations are pure on SAME typed heap and retained source bindings; no physical event/read-count/cost equality, callbacks or overloaded-object semantics is asserted. Complete ordinary NORMAL pending branches and actual prefix/first-entry conditional projection are proved; complete program/startup/suffix is not silently claimed.',
        'residual_scope': 'NEXT normal suffix-run composition over actual pending/initialized actions using produced current Tree/private/clock/graph views and the newly DERIVED seed; bind outer startup/callee arguments, initial fresh visited/stack and actual LCA/attachment/ci/ts plus current constructor-owner/root history. Derive normal active adoption/non-adoption classification, combine ALL-field early-return frames, then review/promote entire D3. Broader reverse/root enumeration, full D1/D2 configuration, total exceptions/termination and every cost remain in exact scopes. Snapshot_binding then D1/D2 and repair/caller. Preserve all original controls/papers/proofs/counterexamples/corrections/physical gaps/retractions. Both papers incomplete and Goal active; no physical allocator/ABI/GC/GIL/compiler expansion.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--write', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    path = FORMAL / 'DFS_ENTRY_SOURCE_BINDING.json'
    data = products()
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'D3 pending-entry/prefix source/scope binding differs')
    print('Frozen complete hybrid/Tree AST, pending entries, Tree prefix and first graph seed source binding passed')


if __name__ == '__main__':
    main()
