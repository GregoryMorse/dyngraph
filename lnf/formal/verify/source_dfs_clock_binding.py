"""Bind D3 current clock payload/ci/ts source operations to frozen complete ASTs.

Whole source-loop projection, graph snapshots and D3 non-adoption integration
remain explicit. No physical runtime or complete backend verdict is implied.
"""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
from source_dfs_d3_binding import FORMAL, REPO, FROZEN, require, digest
import source_dfs_private_binding as preceding


def products():
    expected = preceding.products()
    actual = (FORMAL / 'DFS_PRIVATE_SOURCE_BINDING.json').read_bytes()
    require(actual == expected, 'Existing complete private/hybrid/Tree AST binding differs')
    module = ast.parse((REPO / 'dfs.py').read_bytes())
    insertion = next(n for n in module.body if isinstance(n, ast.FunctionDef) and n.name == 'do_inc_add_edge_dfs')
    hybrid = next(n for n in insertion.body if isinstance(n, ast.FunctionDef) and n.name == 'insHybridDFS')
    loop = hybrid.body[1]
    nodes = [('ci_source_RHS', insertion.body[-5]), ('initial_ts_read', insertion.body[-2]),
             ('entry_timestamp_block', loop.body[2].body[1]), ('exit_timestamp_block', loop.body[3].body[0]),
             ('window_widen', loop.body[-1].body[0].body[2]), ('f_top_read', loop.body[0]), ('u_key_read', loop.body[1])]
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'source_sha256': FROZEN,
        'checked_complete_private_binding_sha256': hashlib.sha256(actual).hexdigest(),
        'complete_hybrid_ast_sha256': digest(hybrid),
        'source_anchors': {name: {'lines': [node.lineno, node.end_lineno], 'ast_sha256': digest(node)} for name, node in nodes},
        'current_clock_view': 'Actual owned interval pointers and two-slot arrays, reverse dictionary type and reads INCLUDING absence at every natural source timestamp key, owned ci two-slot array and actual dfs_int/dfs_revint/ci/ts environment bindings. Scalar EntryClockReads and CandidateClockReads follow as outputs. This is the ordinary source payload view; arbitrary reverse-key iteration/domain/order is not asserted.',
        'startup': 'Actual post[x]/post[y] RHS reads, fresh ci allocation and ci local binding derive both window endpoints. SAME actual normal Tree remove/add writes preserve those clock objects, then the later actual ci[0] read derives ts and full initial source clock binding. Chronology is retained; no after window/time is selected as a correct result.',
        'timestamp': 'Actual env pointer/time reads, current node cell read, selected literal slot assignment, SAME reverse dictionary assignment and final ts increment. Computed current pre/post/reverse/time view is reconstructed, including all other nodes and missing/overwritten reverse timestamps. Ownership separation frames ci and every current private object. Current natural time is initialized by source post[x] and preserved by increments.',
        'window': 'Actual ci[1] and current post[v] reads feed integer max and checked ci slot assignment. Kernel integer/natural max equality derives new window high. Interval/reverse/time/low and all current stack/frame/buffer/visited views are retained by actual role frames.',
        'private_and_local': 'Normal private writes with token other than ci=4 preserve clock payload/window/time. Source stack[-1] and dictionary u reads bind f/u as outputs and retain all clock references. Fresh allocation and actual Tree frames carry clock views. Complete lexical/call/stack/visited/target argument/environment projection and source-loop composition are not silently assumed finished.',
        'ordinary_inputs': 'Current represented source heap/clock/private/tree data, injective labels, source-created clock storage roles/current pointers and actual normal allocation/read/write/Tree traces. Every next clock view follows on the produced heap; no future scalar-read match, correct after heap/clock, accepted result, cost or desired final family is supplied.',
        'residual_scope': 'NEXT exact D3 target: compose normal literal source iterations from current heap/private/clock views into the prefix and protected Tree footprint, including actual ordinary graph child copying. Prove the graph-entry virtual-root case unreachable for the real target using current root-None and actual ancestor guard; no unproved reverse iteration shortcut is claimed. Then derive normal active suffix adoption and non-adoption classification and combine whole-field early-return frames. Initial/current class-owner/enclosing constructor/restore history and remaining lexical/argument/stack/visited binding remain explicit. General reverse-key/domain/order and graph/root snapshot obligations remain in their applicable backend scopes. D3 stays partial; snapshot_binding then D1/D2 and repair/caller. No new CPython allocator/ABI/GC/GIL/compiler/cost, total exception/termination/final configuration or paper/Goal completion.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--write', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    path = FORMAL / 'DFS_CLOCK_SOURCE_BINDING.json'
    data = products()
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'D3 clock operation source/scope binding differs')
    print('Frozen complete hybrid/Tree AST and literal ci/ts/timestamp/window source binding passed')


if __name__ == '__main__':
    main()
