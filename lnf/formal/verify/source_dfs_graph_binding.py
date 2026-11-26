"""Bind the finite D3 protected-control/normal Tree footprint to frozen ASTs.

Complete private heap/clock projection, source execution into the stuttering
footprint, normal suffix classification and whole D3 remain open. This checker
records exact source anchors and reviewed scope; it does not replace the audit.
"""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
from source_dfs_d3_binding import FORMAL, REPO, FROZEN, require, digest
import source_dfs_lca_heap_binding as preceding
import source_dfs_hybrid_prefix_binding as hybrid_binding


def products():
    checked = {}
    for name, producer in [('DFS_LCA_HEAP_SOURCE_BINDING.json', preceding.products),
                           ('DFS_HYBRID_PREFIX_SOURCE_BINDING.json', hybrid_binding.products)]:
        expected = producer()
        actual = (FORMAL / name).read_bytes()
        require(actual == expected, f'Existing complete AST binding differs: {name}')
        checked[name] = hashlib.sha256(actual).hexdigest()
    module = ast.parse((REPO / 'dfs.py').read_bytes())
    insertion = next(n for n in module.body if isinstance(n, ast.FunctionDef) and n.name == 'do_inc_add_edge_dfs')
    hybrid = next(n for n in insertion.body if isinstance(n, ast.FunctionDef) and n.name == 'insHybridDFS')
    loop = hybrid.body[1]
    entry, finish, select, increment, dispatch = loop.body[2:]
    clear = entry.body[3].body[0]
    candidate = dispatch.body[0]
    anchors = {name: {'lines': [node.lineno, node.end_lineno], 'ast_sha256': digest(node)}
               for name, node in [('entry', entry), ('finish', finish), ('select_old_index', select),
                                  ('increment_same_frame', increment), ('mutable_clear', clear),
                                  ('graph_candidate', candidate), ('tree_candidate', dispatch.orelse[0])]}
    require(isinstance(clear, ast.For) and not clear.orelse, 'Live clear loop differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'source_sha256': FROZEN,
        'checked_complete_ast_bindings': checked, 'complete_hybrid_ast_sha256': digest(hybrid),
        'source_anchors': anchors,
        'literal_control': {
            'enter': 'Pending None is distinct from initialized empty. Source visit is added, entry clock effect retained, cached graph flag and chosen snapshot assigned.',
            'finish': 'Initialized length exhaustion, conditional exit/reverse/ts effect, pop and continue.',
            'candidate': 'Read OLD idx, advance SAME frame, retain overlap/not-visited in both modes and not-subset in graph mode; graph push widens ci[1] by max and creates a pending child.',
            'protected_source': 'Derived earlier x/y visits persist. Every retained x frame was already initialized in tree mode, and the visited guard prevents pushing x again. Therefore no pending x or graph-mode x can occur.'},
        'actual_tree_footprint': {
            'dynamic_hierarchy': 'Current parent dictionary and decoded ordered children, duplicate-free/consistent lists, nil-only-root anchor, typed optional level and current field-owner roles. Actual normal remove/add constructs new parent/child maps and current representations on the SAME produced heap.',
            'mutable_clear': 'Capture Tree.succ[u] reference ONCE. Cursor starts at zero, reads the CURRENT heap array at idx, advances idx before calling remove(u,v), then reads the mutated array at idx+1. Current length exhaustion ends the loop. Shrinkage can skip children: no all-children-cleared premise or conclusion.',
            'remove_exclusion': 'Literal Tree membership header and current child-parent consistency derive pred[v]=u. If pred[y]=x and u differs from x, v differs from y. FIRST erase/append of that other v preserves y incoming membership at every node and pred[y].',
            'adopt_exclusion': 'The derived visited y plus actual graph filter exclude candidate y. Actual pred[v] read derives old parent, then SAME remove and add derive computed reparented hierarchy. They preserve pred[y] and its incoming membership, including virtual branches and optional integer level writes.',
            'run': 'GuardedGraphTreeStep retains actual heap clear/adopt calls and injectively decodes the actual copied-array OLD-index read. Step/run induction constructs hierarchy, liveness, protected control, target parent/incoming membership and all owned non-Tree object frames. Actual target parent read on the produced heap follows as an output.'},
        'exact_scope': 'GraphContinuationStep and GuardedGraphTreeStep are conservative literal record-control / normal Tree-write FOOTPRINT relations. Arbitrary graph snapshots and stuttering control transitions are permitted. Complete actual Python/private heap execution into these relations is NOT yet proved. This stronger footprint safety theorem does not assume a correct final result, but does not itself close source refinement. TargetEdgeFrame preserves target parent and each incoming membership; it does not assert all ordered child arrays are identical. Whole clock/visited/private frame/buffer field projection and actual graph snapshot construction remain explicit.',
        'ordinary_inputs': 'Current represented hierarchy and source roles/types, duplicate-free consistent lists, current target parent from initial attachment, source-derived protected control from the reachable first-graph prefix, normal primitive/method read/write traces. No after-hierarchy, final adoption, accepted after jungle, unchanged whole after-state, all-children-cleared or path-family certificate.',
        'residual_scope': 'NEXT finite D3 bridge: initialize and preserve the literal private stack frame/visited/buffer references and complete current pre/post/reverse/ts/ci projection; bind graph successor/root-entry snapshot construction and interleaved timestamp/copy/private operations into the protected footprint. Bind current instance attributes/owners and enclosing construction/restore history. Then normal suffix adoption/non-adoption classification and full early-return integration. D3 remains partial. Next whole claim snapshot_binding, then D1/D2 and repair/caller. No new physical allocator/ABI/GC/GIL/compiler or cost layer; no complete suffix termination, exceptions, final configuration or paper/Goal completion.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--write', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    path = FORMAL / 'DFS_GRAPH_SOURCE_BINDING.json'
    data = products()
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'D3 graph footprint source/scope provenance differs')
    print('Frozen complete hybrid/Tree AST and finite protected graph footprint binding passed')


if __name__ == '__main__':
    main()
