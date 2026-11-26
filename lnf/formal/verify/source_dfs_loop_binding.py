"""Bind D3 graph-entry/copy, timestamp and initialized-loop source clauses.

This records exact frozen ASTs and the reviewed ordinary source interpretation.
Whole-loop composition and final non-adoption integration remain explicit.
"""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
from source_dfs_d3_binding import FORMAL, REPO, FROZEN, require, digest
import source_dfs_clock_binding as preceding


def products():
    expected = preceding.products()
    actual = (FORMAL / 'DFS_CLOCK_SOURCE_BINDING.json').read_bytes()
    require(actual == expected, 'Existing complete clock/private/hybrid/Tree AST binding differs')
    module = ast.parse((REPO / 'dfs.py').read_bytes())
    insertion = next(n for n in module.body if isinstance(n, ast.FunctionDef) and n.name == 'do_inc_add_edge_dfs')
    hybrid = next(n for n in insertion.body if isinstance(n, ast.FunctionDef) and n.name == 'insHybridDFS')
    loop = hybrid.body[1]
    pending = loop.body[2]
    mode = pending.body[3]
    copy = mode.body[1]
    require(isinstance(copy.value, ast.IfExp), 'Expected literal conditional graph snapshot')
    helpers = [n for n in module.body if isinstance(n, ast.FunctionDef) and n.name in {'range_overlap', 'range_subsetof'}]
    nodes = [('actual_ancestor_flag', pending.body[2]), ('live_clear', mode.body[0]),
             ('graph_copy_statement', copy), ('nonroot_comparison', copy.value.test),
             ('nonroot_graph_copy', copy.value.body), ('root_reverse_comprehension', copy.value.orelse),
             ('tree_copy_statement', mode.orelse[0]), ('entry_timestamp_block', pending.body[1]),
             ('finished_guard', loop.body[3].test), ('exit_timestamp_block', loop.body[3].body[0]),
             ('selected_child_old_index', loop.body[4]), ('same_frame_increment', loop.body[5]),
             ('cached_mode_guard', loop.body[6].test), ('graph_candidate_guard', loop.body[6].body[0].test),
             ('tree_candidate_guard', loop.body[6].orelse[0].test)]
    nodes += [(n.name, n) for n in helpers]
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'source_sha256': FROZEN,
        'checked_complete_clock_binding_sha256': hashlib.sha256(actual).hexdigest(),
        'complete_hybrid_ast_sha256': digest(hybrid),
        'source_anchors': {name: {'lines': [node.lineno, node.end_lineno], 'ast_sha256': digest(node)} for name, node in nodes},
        'graph_entry': 'Current root-None and target parent Some(source), plus SAME actual true Tree ancestor walk, derive entry node != virtual root. Actual virtual_root attribute read and unequal comparison derive the list(succ[u]) branch. The current target-parent invariant is proved for the prior guarded footprint, but its whole source-loop projection remains open; this is not an unconditional theorem about all backend paths.',
        'graph_copy': 'BEFORE owned ordinary graph dictionary/key/set representation covers every current set enumeration order. Actual succ environment read, key lookup, actual set payload and fresh buffer allocation derive copied values and PrivateBufferMemory on the produced heap. graphCopy_values and graphCopy_actualBuffer accept arbitrary read payloads, not a correctly encoded after-snapshot premise. Freshness derives current private, graph and clock frames. Roles 5/6 are logical source storage tags, not new physical runtime layers.',
        'timestamps': 'Actual entry and exit guard functions read current node/target entry or node exit/window high, compare actual integers and execute the literal slot/reverse/time block or return the current heap/environment. Both guard directions derive OptionalTimestampRun and complete current clock/private frames; raw TimestampHeapRun is a function-result output. The existing outer ts binding retains exact current natural source time.',
        'candidate': 'Literal range_overlap repeats its second high read after the None test and short-circuits the second comparison. Literal range_subsetof short-circuits its second comparison. The cached actual frame Boolean is read before overlap; graph mode then repeats ci/dfs_int/v/key evaluation before subset and both modes repeat v before actual visited-set membership. Current before payloads derive graphCandidateAllowed; no overlap/subset/freshness/desired Boolean is accepted as a premise.',
        'selection': 'Actual initialized idx/children/len reads derive the finished guard. Literal children[OLD idx] read occurs before SAME frame idx read/increment and v local binding. The normal function result derives the selected represented node, increment trace, resulting stack/frame/buffer/visited view, and all locals except v. Current clock view is carried to the produced heap/environment, then the candidate Boolean follows for that derived node. Initial/current buffers come from prior fresh-copy operations, not a desired after-node certificate.',
        'ordinary_inputs': 'Current represented typed ordinary Tree/graph/private/clock heap, injective labels and source storage roles, current field/reference/argument bindings, and actual normal primitive/function traces. There is no correct future heap/view/guard/path/family/adoption/accepted-verdict premise. Current representation and role/history initialization remain explicit before interfaces pending whole source composition.',
        'residual_scope': 'NEXT compose literal NORMAL iterations, startup and helper/call/local bindings into the existing prefix and guarded Tree footprint using these produced operation views. Establish current Tree/root/owner and graph/private/clock views through every interleaving, actual cached-mode/children stores, live clear, fresh copy, timestamp, finish/pop, selection, reparent/max/push and skip. Then derive active suffix target-parent/adoption classification and combine existing complete early-return field frames; only then review entire D3 for promotion. Complete lexical/target/stack/visited/enclosing constructor/restore history is not asserted. Arbitrary reverse-key/domain/order/root snapshot remains open in applicable broader backend scopes. Snapshot_binding then D1/D2 and repair/caller. D3 partial, both papers incomplete and Goal active; no new physical allocator/ABI/GC/GIL/compiler/cost, total exception/termination or full final-configuration claim.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--write', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    path = FORMAL / 'DFS_LOOP_SOURCE_BINDING.json'
    data = products()
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'D3 loop operation source/scope binding differs')
    print('Frozen complete hybrid/Tree AST and graph/copy/timestamp/selection/candidate source binding passed')


if __name__ == '__main__':
    main()
