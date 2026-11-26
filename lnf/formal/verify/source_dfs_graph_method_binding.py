"""Bind native graph set effects and their finite D3 provenance scope.

Whole caller/rebuild, snapshot contents and physical set iteration remain open.
Original sources, bindings, checker and resource controls are unchanged.
"""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, FROZEN, require, digest
from source_dfs_restore_binding import CALLERS
import source_dfs_edge_node_binding as preceding

MODULES = ['SourceDfsNativeGraphSets', 'SourceDfsGraphSourceMethods', 'SourceDfsGraphMethodOuter']


def graph_container(node):
    return (isinstance(node, ast.Name) and node.id == 'succ') or (
        isinstance(node, ast.Attribute) and node.attr == 'succ'
        and isinstance(node.value, ast.Name) and node.value.id == 'self')


class Sites(ast.NodeVisitor):
    def __init__(self):
        self.scope = []
        self.anchors = []

    def visit_FunctionDef(self, node):
        self.scope.append(node.name)
        self.generic_visit(node)
        self.scope.pop()

    def visit_ClassDef(self, node):
        self.scope.append(node.name)
        self.generic_visit(node)
        self.scope.pop()

    def generic_visit(self, node):
        kind = None
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
            if node.func.attr in {'add', 'remove', 'discard'}:
                receiver = node.func.value
                if isinstance(receiver, ast.Subscript) and graph_container(receiver.value):
                    require(len(node.args) == 1 and not node.keywords, 'Graph set method arguments differ')
                    kind = 'current_subscript_receiver_' + node.func.attr
                elif isinstance(receiver, ast.Call) and isinstance(receiver.func, ast.Attribute):
                    if receiver.func.attr == 'setdefault' and graph_container(receiver.func.value):
                        kind = 'residual_setdefault_receiver_' + node.func.attr
        elif isinstance(node, ast.Assign) and isinstance(node.value, ast.Call):
            if isinstance(node.value.func, ast.Name) and node.value.func.id == 'set' and not node.value.args:
                if any(isinstance(t, ast.Subscript) and graph_container(t.value) for t in node.targets):
                    require(not node.value.keywords, 'Empty graph set allocation has keywords')
                    kind = 'fresh_empty_set_rhs_then_pointer_store'
        elif isinstance(node, ast.Delete):
            if any(isinstance(t, ast.Subscript) and graph_container(t.value) for t in node.targets):
                kind = 'actual_dictionary_key_delete'
        elif isinstance(node, ast.Compare) and len(node.ops) == 1:
            if isinstance(node.ops[0], (ast.In, ast.NotIn)) and graph_container(node.comparators[0]):
                kind = 'current_dictionary_key_membership_guard'
        if kind:
            self.anchors.append({'kind': kind, 'scope': '.'.join(self.scope),
                                 'lines': [node.lineno, node.end_lineno], 'ast_sha256': digest(node)})
        super().generic_visit(node)


def products():
    previous = (FORMAL / 'DFS_EDGE_NODE_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous complete edge/node-clock binding differs')
    parsed = {}
    for path, expected in dict(FROZEN, **CALLERS).items():
        data = (REPO / path).read_bytes()
        require(hashlib.sha256(data).hexdigest() == expected, 'Frozen source changed: ' + path)
        parsed[path] = ast.parse(data, filename=path)
    sites = {}
    for path in CALLERS:
        visitor = Sites()
        visitor.visit(parsed[path])
        sites[path] = sorted(visitor.anchors, key=lambda a: (a['lines'], a['kind'], a['scope']))
        require(sites[path], 'No graph operation sites in ' + path)
    verify_functions = {n.name: n for n in parsed['lnf/lnf_verify.py'].body if isinstance(n, ast.FunctionDef)}
    add = verify_functions['_red_seq_add']
    node_loop = add.body[0]
    require(isinstance(node_loop, ast.For), 'Caller node loop differs')
    require(digest(node_loop.iter) == digest(ast.parse('(a, b)', mode='eval').body), 'Caller node order differs')
    guard = node_loop.body[0]
    require(isinstance(guard, ast.If) and digest(guard.test) == digest(ast.parse('not n in succ', mode='eval').body),
            'Actual missing-node guard differs')
    require(digest(guard.body[0]) == digest(ast.parse('succ[n] = set()').body[0]), 'Fresh successor set store differs')
    require(digest(add.body[1]) == digest(ast.parse('succ[a].add(b)').body[0]), 'Actual insertion set method differs')
    remove = verify_functions['_red_seq_rem']
    require(digest(remove.body[0]) == digest(ast.parse('succ[a].remove(b)').body[0]), 'Actual deletion set method differs')
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+(\w+)', source, re.M)]
    require(len(roots) == len(set(roots)) == 19, 'Graph method declaration count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'source_sha256': FROZEN,
        'caller_source_sha256': CALLERS,
        'checked_previous_edge_node_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'source_graph_operation_sites': sites,
        'actual_selected_caller_ast_sha256': {name: digest(verify_functions[name]) for name in ['_red_seq_add', '_red_seq_rem']},
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'literal_membership_effect': 'NativeGraphSetMethod has add/remove/discard. SourceNativeGraphSetRun uses actual typed plain-integer set contents and native unique enumeration; existing add and absent discard are exact WHOLE-heap no-ops. New add has computed member union, remove/discard compute filtered deletion. Changed enumeration may be any permutation of these computed contents, never assumed insertion order. Membership and output uniqueness are derived kernel conclusions. remove requires actual presence; absent removal has no normal run (source KeyError direction). This is a relational overapproximation of changed enumeration, not actual hash-table order or physical set execution.',
        'source_receiver_and_nodes': 'SourceGraphMutationRun performs actual current dictionary subscript receiver read before set method. FreshEmpty evaluates fresh set() then actual dictionary pointer store; deletion is the existing present-key native dictionaryDelete including key order erase. SourceEnsureGraphNodeRun retains both actual dictionary membership guard directions. Whole selected caller hashes and source anchors bind these local fragments, not full caller execution equivalence.',
        'history_bridge': 'SourceGraphBackendHistory interleaves actual graph methods/key guards/empty stores/deletes with already derived actual Tree/DFS node/edge methods and whole six-field restores. Primitive histories and ALL-key storage/transactions are outputs. Both source seeds construct complete current SourceOuterMemory from ordinary current BEFORE-call graph/payload/Jungle/env reads; graph domain chosen only at that call, no current owner/type/interface or desirable AFTER certificate supplied.',
        'exact_domain': 'Plain native integer-labelled dictionary keys/set members, unique native set enumerations, normal operations and fresh logical allocation. Mixed Bool/int/custom equality/hash callbacks/foreign subclasses not covered; whole-paper caller/data-domain review remains open. No source set iteration order, CPython allocator/ABI/GC/GIL/compiler or cost layer added.',
        'whole_D3_review': 'DFS_GRAPH_METHOD_REVIEW.md retains whole D3 status/review partial. Named native graph membership effect-to-provenance gap closed; direct source fragments and guard branches bound. Required do_dfs rebuild/initializer loops, complete chronological backend/caller trace and domain relevance still open. Remaining primitive chunks do not establish exhaustiveness; enabled/check/custom initializer relevance and ordinary BEFORE Jungle/payload conditions are not full D1/D2.',
        'residual_scope': 'setdefault receiver sites are explicitly residual; current prefix model does not prove predecessor graph setup, complete selected caller node/LNF interleaving/rejection, source rebuild or physical iteration. Snapshot_binding NEXT after D3: copied contents/iteration/identities/aliases/every rejection/graph-new-node rollback, no probe/apply idempotence. Then D1/D2 and repair/caller. All old proofs/counterexamples/corrections/retractions/original sources/editions/checkers/resource/cost/exception/termination/physical gaps preserved. Both papers incomplete; Goal active, reducible first; whole reviewed scopes may advance when proved.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'DFS_GRAPH_METHOD_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Native graph methods/D3 source scope binding differs')
    print('Frozen actual graph set/key/node guards and selected callers matched;24 prior bindings and exact native membership/provenance scope passed')


if __name__ == '__main__':
    main()
