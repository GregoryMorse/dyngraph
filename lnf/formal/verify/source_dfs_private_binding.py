"""Bind D3 ordinary private frame/stack/visited operations to frozen source ASTs.

This is a dictionary/list/set membership source bridge, not physical runtime
refinement. Clock/environment projection and whole source-to-footprint remain
explicit; no complete D3 result follows from this artifact alone.
"""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
from source_dfs_d3_binding import FORMAL, REPO, FROZEN, require, digest
import source_dfs_graph_binding as graph_binding


def products():
    expected = graph_binding.products()
    actual = (FORMAL / 'DFS_GRAPH_SOURCE_BINDING.json').read_bytes()
    require(actual == expected, 'Existing complete graph/Tree/hybrid source binding differs')
    module = ast.parse((REPO / 'dfs.py').read_bytes())
    insertion = next(n for n in module.body if isinstance(n, ast.FunctionDef) and n.name == 'do_inc_add_edge_dfs')
    hybrid = next(n for n in insertion.body if isinstance(n, ast.FunctionDef) and n.name == 'insHybridDFS')
    loop = hybrid.body[1]
    visit = loop.body[2].body[0]
    graph_write = loop.body[2].body[2]
    children_if = loop.body[2].body[3]
    source_nodes = [('visited_allocation', insertion.body[0]), ('initial_stack', hybrid.body[0]),
                    ('top_read', loop.body[0]), ('node_read', loop.body[1]), ('visited_add', visit),
                    ('graph_field_write', graph_write), ('children_field_write', children_if),
                    ('pop', loop.body[3].body[1]), ('index_advance', loop.body[5]),
                    ('graph_push', loop.body[-1].body[0].body[-1]),
                    ('tree_push', loop.body[-1].orelse[0].body[-1])]
    for node in ast.walk(hybrid):
        if isinstance(node, (ast.For, ast.comprehension)):
            require(not any(isinstance(v, ast.Name) and v.id == 'visited' for v in ast.walk(node.iter)),
                    'Visited iteration would need more than membership semantics')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'source_sha256': FROZEN,
        'checked_complete_graph_binding_sha256': hashlib.sha256(actual).hexdigest(),
        'complete_hybrid_ast_sha256': digest(hybrid),
        'source_anchors': {name: {'lines': [node.lineno, node.end_lineno], 'ast_sha256': digest(node)}
                           for name, node in source_nodes},
        'object_decoding': {
            'private_dictionary': 'Object.attributes stores the ordinary String-to-Value map payload used for private dictionaries. stringKeyRead/Write are string dictionary indexing; Python attribute lookup is not substituted. Fresh frame role separates these dictionaries from same-shaped Tree attribute maps.',
            'visited': 'Object.set list is a membership enumeration only. Present insertion preserves it; absent insertion conses the value. The source never iterates visited. Equal integer labels and duplicate additions preserve exact membership, with no set layout/order/cost claim.',
            'stack': 'Actual heap array contains frame REFERENCES, bottom first. PrivateStackValues reverses the logical top-first slot list; arrayLastRead models stack[-1] including the negative index, without using the older nonnegative-index primitive.',
            'private_roles': 'Fresh source objects are logically tagged frame=0, buffer=1, stack=2, visited=3. Roles are unobservable ghost annotations derived by allocateOwned, not runtime addresses or a supplied alias-separation certificate. Current actual field/array reads and unique frame references are retained.'},
        'kernel_clauses': {
            'initial': 'Fresh literal four-key dictionary u/None/0/False and stack reference array construct initial PrivateStackMemory/PrivateHybridMemory. Empty visited is separately derived from the outer set allocation; initial stack proof transports the CURRENT empty visited view through actual later fresh allocations, respecting that visited is created before LCA/attachment.',
            'frame_writes': 'Actual dictionary writes derive idx+1, graph flag, and initialized child reference/views; other fields, every lower distinct frame and all buffers are preserved. Before copied-buffer payload is an actual represented array, not a desired after snapshot.',
            'push_pop': 'Fresh pending frame followed by actual stack append derives new unique references/current fields and buffers. Actual pop returns the last frame reference as output and derives the retained lower stack. No correct after stack or path family is input.',
            'visit': 'privateVisitTop reads the actual stack last reference, then its u dictionary key, then performs visitedInsert. Label injection derives exact new visited membership, including repeated additions, and the SAME write frames current stack/dictionaries/buffers.',
            'tree_interleaving': 'Existing actual Tree-write non-Tree frames construct PrivateStorageFrame, which carries every current private heap object/view onto the produced heap. This keeps the BEFORE private control during Tree calls; it does not identify the changed abstract footprint control with unexecuted private writes.'},
        'ordinary_inputs': 'Current owned heap, current represented stack/frame/buffer/visited data and label injection, actual normal primitive/allocation traces; fresh allocation derives initial views and frame uniqueness. Current empty visited input to stack initialization comes from the separately proved outer allocation and frame transport. No after-view, correct path, future visited family, final adoption or unchanged whole after-state is an input.',
        'exact_scope': 'PrivateHybridMemory now projects literal private frame fields, buffer references/contents, stack references and visited membership into HeapHybridState. Individual source private operations and initial frame/stack construction are proved. Complete current clock/pre/post/reverse/ts/ci projection, lexical/local environment and call-site chronology through the whole active hybrid are not newly complete. Existing per-step scalar/snapshot interfaces are not silently eliminated.',
        'residual_scope': 'NEXT finite D3 bridge: construct ci=[post[x],post[y]] and ts=ci[0], bind all current interval/reverse/time/window reads and updates, and preserve private views through actual timestamps/window writes. Bind lexical/local stack/visited/f/u/ts references and graph/root snapshot construction; compose complete normal source iterations with prefix/guarded Tree footprint, then normal suffix adoption/non-adoption and whole-field early-return integration. Full current instance/owner/enclosing constructor/restore history remains explicit. D3 stays partial; snapshot_binding then D1/D2 and repair/caller follow. No physical allocator/ABI/GC/GIL/compiler or cost expansion, no total exception/termination/final-jungle or paper/Goal completion.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--write', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    path = FORMAL / 'DFS_PRIVATE_SOURCE_BINDING.json'
    data = products()
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'D3 private operation source/scope binding differs')
    print('Frozen complete hybrid/Tree AST and ordinary private dictionary/stack/visited binding passed')


if __name__ == '__main__':
    main()
