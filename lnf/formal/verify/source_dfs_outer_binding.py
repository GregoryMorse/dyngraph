"""Bind the actual outer startup, old Jungle classification and normal body order.

Current BEFORE representations are ordinary typed heap views. Whole D3 needs
complete-call/body equivalence and early-return integration before promotion.
"""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
from source_dfs_d3_binding import FORMAL, REPO, FROZEN, require, digest
import source_dfs_suffix_binding as preceding


def products():
    previous = (FORMAL / 'DFS_SUFFIX_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous normal suffix/stack binding differs')
    module = ast.parse((REPO / 'dfs.py').read_bytes())
    insertion = next(n for n in module.body if isinstance(n, ast.FunctionDef) and n.name == 'do_inc_add_edge_dfs')
    hybrid = insertion.body[2]
    require(isinstance(hybrid, ast.FunctionDef) and hybrid.name == 'insHybridDFS', 'Actual callee definition/order differs')
    require(len(insertion.body) == 10, 'Outer startup statement count differs')
    loop = hybrid.body[1]
    anchors = [('fresh_visited', insertion.body[0]), ('inert_recursive_definition', insertion.body[1]),
               ('actual_hybrid_definition', hybrid), ('literal_return_guard', insertion.body[3]),
               ('actual_lca_r', insertion.body[4]), ('actual_post_post_ci', insertion.body[5]),
               ('initial_pred_y_remove', insertion.body[6]), ('initial_x_y_add', insertion.body[7]),
               ('later_ts_ci_zero', insertion.body[8]), ('actual_r_y_ts_call', insertion.body[9]),
               ('literal_stack_start', hybrid.body[0]), ('actual_loop_test', loop.test),
               ('body_header_f', loop.body[0]), ('body_header_u', loop.body[1]),
               ('optional_pending_entry', loop.body[2]), ('initialized_finish_continue', loop.body[3]),
               ('initialized_old_index_selection', loop.body[4]), ('initialized_same_frame_increment', loop.body[5]),
               ('initialized_mode_tail', loop.body[6])]
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'source_sha256': FROZEN,
        'checked_complete_suffix_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'complete_insertion_ast_sha256': digest(insertion), 'complete_hybrid_ast_sha256': digest(hybrid),
        'source_anchors': {name: {'lines': [node.lineno, node.end_lineno], 'ast_sha256': digest(node)} for name, node in anchors},
        'before_scope': 'SourceOuterMemory has BEFORE live/current Tree hierarchy, interval/reverse payloads, graph successor sets, root read/nil-only-root and literal argument references. No future ci, visited set, stack, initial control, attached tree or future memory is a premise. The ordinary OLD Jungle specialization identifies current before parent/pre/post functions with Jungle, not a valid desired after configuration.',
        'fresh_and_definitions': 'sourceVisitedStartStatement freshly allocates the actual empty visited set and binds its produced pointer; current views and empty visited memory are derived. The two inert function definitions bind abstract local closure handles; function bodies are not executed by definition. No physical closure-cell allocation/read count or compiler/ABI representation is claimed. Captured source references and ci/visited values at the actual call are retained by literal environment read/bind semantics.',
        'outer_order': 'SourceOuterStartRun retains leading fresh visited, inert definitions, actual false return guard, SAME-heap LCA, then actual ci=[post[x],post[y]] RHS/fresh window BEFORE SAME pred[y]/y remove and x/y add, LATER actual ts=ci[0], then actual r/y/ts call argument evaluation and u/t/ts bindings. The raw relation computes the resulting hierarchy from actual operation arguments. sourceOuterStart_projection derives actual LCA returned node/path, seeded clock, current callee-before-stack memory and target parent; no correct future startup certificate is supplied.',
        'old_jungle_classification': 'sourceOuterStart_jungle_projection derives strict old forward-cross from actual false > guard and Jungle.events_distinct. It derives different endpoints, old target parent!=x, actual LCA-based initial false ancestor guard on the produced attached parent function. Full old interval validity/ancestry proves the old parent inequality. sourceOuterStart_jungle_normalRun composes literal stack allocation and arbitrary raw normal phase run to produce final pred[y]=x; actualParentChanged derives different actual before/after parent reads.',
        'body_and_return': 'SourceHybridBodyStep sequences initialized tail alone or pending entry followed by initialized tail in the SAME normal iteration. Both derive one/two SourceSuffixSteps. SourceNormalHybridCallRun retains actual literal stack initializer, finite body run and actual final while=false observation. sourceNormalHybridCall_projection constructs current final memory and empty logical stack from that observation. Current normal body target-parent/changed-read consequences follow from actual outer startup and OLD Jungle, without an initial false guard/target-parent/startup-memory certificate.',
        'precise_normal_scope': 'This is ordinary typed NORMAL source safety and current-view projection. Body/phase relations include extra pure SAME-heap header/while/pending observations; no physical event/read-count/callback/cost equality is asserted. Exact literal control/body equivalence for every actual normal completed call, and composition with early-return branches in a unified top-level semantics, remain a finite named dependency. Normal Tree methods retain previously bound optional level-write/read-only-validation footprints; total method termination/exception/full D1-D2 configuration remain separate.',
        'residual_scope': 'NEXT complete the finite top-level/body equivalence bridge: justify pure header/while/pending observations after pending entry, relate every normal literal body/return to checked phases, combine actual final pred[y]!=x non-adoption with derived active pred[y]=x and every early-return Tree/jungle/interval/reverse field frame. Review ordinary current constructor-owner/root/history interfaces and exact caller/update normal-domain scope before whole D3 promotion. Snapshot_binding next, then D1/D2 and repair/caller. Broader reverse/root enumeration, full configuration, exception/termination and physical/cost gaps remain honest. Every prior proof/counterexample/correction/source/checker/resource guard/retraction/parked physical gap preserved. No new physical runtime layer; both papers incomplete; Goal active, reducible first; statuses may advance only for complete reviewed scopes.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--write', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    path = FORMAL / 'DFS_OUTER_SOURCE_BINDING.json'
    data = products()
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'D3 actual outer startup/normal body scope binding differs')
    print('Frozen complete insertion/hybrid/Tree AST, outer startup and old-Jungle normal call binding passed')


if __name__ == '__main__':
    main()
