"""Review literal init_dfs and the finite D3 graph/domain storage bridge.

This is normal native-container semantics, not full caller/history closure.
All original bindings/checkers/resources remain unchanged.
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
import source_dfs_restore_binding as preceding

MODULES = ['SourceDfsInitClock', 'SourceDfsBackendCore', 'SourceDfsGraphRegistry',
           'SourceDfsDomainMutations', 'SourceDfsMaintainedStorage', 'SourceDfsMaintainedHistory',
           'SourceDfsMaintainedInit', 'SourceDfsMaintainedOuter']
INIT_TEMPLATE = 'def init_dfs(): root = 0; return graph.Tree(root), {root: [1, 2]}, {1: root, 2: root}'
ADD_NODE_TEMPLATE = '''def add_node(self, n):
  self.succ[n], self.pred[n] = [], self.virtual_root
  if self.use_depth: self.level[n] = self.level[self.virtual_root] + 1
  self.succ[self.virtual_root].append(n)
  if self.check_validity: self.checkTreeValid()
'''
REMOVE_NODE_TEMPLATE = '''def remove_node(self, n):
  if len(self.succ[n]) == 0 and self.pred[n] == self.virtual_root and not n in self.root_succ:
    del self.succ[n]; del self.pred[n]; self.succ[self.virtual_root].remove(n)
    if self.use_depth: del self.level[n]
  else: raise ValueError
  if self.check_validity: self.checkTreeValid()
'''


def body_hash(function):
    return digest(ast.Module(body=function.body, type_ignores=[]))


def graph_container(node):
    return isinstance(node, ast.Name) and node.id == 'succ' or (
        isinstance(node, ast.Attribute) and node.attr == 'succ'
        and isinstance(node.value, ast.Name) and node.value.id == 'self')


def products():
    previous = (FORMAL / 'DFS_RESTORE_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous complete restore binding differs')
    modules = {}
    for path, sha in dict(FROZEN, **preceding.CALLERS).items():
        data = (REPO / path).read_bytes()
        require(hashlib.sha256(data).hexdigest() == sha, 'Frozen input changed: ' + path)
        modules[path] = ast.parse(data, filename=path)
    functions = {n.name: n for n in modules['dfs.py'].body if isinstance(n, ast.FunctionDef)}
    init = functions['init_dfs']
    require(body_hash(init) == body_hash(ast.parse(INIT_TEMPLATE).body[0]), 'Literal init_dfs differs')
    require(not init.args.args and not init.args.defaults, 'init_dfs takes no arguments')
    tree = next(n for n in modules['graph.py'].body if isinstance(n, ast.ClassDef) and n.name == 'Tree')
    methods = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    for name, template in [('add_node', ADD_NODE_TEMPLATE), ('remove_node', REMOVE_NODE_TEMPLATE)]:
        require(body_hash(methods[name]) == body_hash(ast.parse(template).body[0]), 'Actual Tree.' + name + ' differs')
    seed = functions['do_dfs'].body[3]
    expected_seed = ast.parse('dfs_tree, dfs_int, dfs_revint = graph.Tree(virtual_root), {}, {}').body[0]
    require(digest(seed) == digest(expected_seed), 'do_dfs empty seed differs')
    sites = {}
    for path in preceding.CALLERS:
        anchors = []
        for node in ast.walk(modules[path]):
            kind = None
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and node.func.attr in {'add', 'discard', 'remove'}:
                receiver = node.func.value
                if isinstance(receiver, ast.Subscript) and graph_container(receiver.value):
                    kind = 'successor_set_' + node.func.attr
            elif isinstance(node, ast.Assign) and isinstance(node.value, ast.Call) and isinstance(node.value.func, ast.Name) and node.value.func.id == 'set' and not node.value.args:
                if any(isinstance(target, ast.Subscript) and graph_container(target.value) for target in node.targets):
                    kind = 'fresh_successor_set_store'
            elif isinstance(node, ast.Delete):
                if any(isinstance(target, ast.Subscript) and graph_container(target.value) for target in node.targets):
                    kind = 'successor_dictionary_key_delete'
            if kind:
                anchors.append({'kind': kind, 'lines': [node.lineno, node.end_lineno], 'ast_sha256': digest(node)})
        sites[path] = sorted(anchors, key=lambda a: (a['lines'], a['kind']))
        require(sites[path], 'No reviewed graph mutation anchors: ' + path)
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+(\w+)', source, re.M)]
    require(len(roots) == len(set(roots)), 'Duplicate new declaration')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'source_sha256': FROZEN,
        'caller_source_sha256': preceding.CALLERS,
        'checked_previous_restore_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'literal_init_template': INIT_TEMPLATE, 'literal_init_ast_sha256': digest(init),
        'literal_tree_node_templates': {'add_node': ADD_NODE_TEMPLATE, 'remove_node': REMOVE_NODE_TEMPLATE},
        'tree_node_body_ast_sha256': {n: body_hash(methods[n]) for n in ['add_node', 'remove_node']},
        'do_dfs_empty_seed_ast_sha256': digest(seed),
        'dfs_node_method_ast_sha256': {n: digest(functions[n]) for n in ['add_node_dfs', 'remove_node_dfs']},
        'reviewed_graph_mutation_sites': sites,
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'literal_init': 'SourceInitDfsRun is actual Tree(0) with default flags followed by SourceInitClockRun: fresh [1,2] list, containing {0:list} dictionary, then {1:0,2:0} reverse dictionary. THREE RHS allocations in evaluation order produce roles, live storage, exact data and attribute frames. It does not fabricate empty clocks followed by stores. do_dfs empty seed remains distinct and supported.',
        'graph_domain': 'BackendStorageCore contains Tree/child/clock provenance without any graph N or successor payload. GraphCellRegistry covers ALL actual integer dictionary keys, has a typed set reference at every populated key, and permits successor-set aliases. NativeGraphInputReads consists only of actual dictionary/set reference/type reads; nativeGraphOwners derives logical annotation and StorageLive from these. Initial graph contains no chosen future/current vertex universe or successor equality certificate.',
        'normal_mutations': 'dictionaryDelete is the actual normal native integer-key operation: typed dictionary and present key, remove that lookup and erase the key from actual unique order. Result/mutation/role frame/lookup are derived from successful operation. Remaining child/interval/graph cells keep their constructed provenance. SetMutation and ArrayMutation permit normal typed payload changes; their field/dictionary/list/set disjointness and registry transport are derived. They do not certify set iteration order, membership effects of every .add/.discard/.remove, or source-method/control exhaustiveness.',
        'maintained_history': 'MaintainedBackendHistory interleaves actual fresh allocations, child/interval list+pointer stores, graph set+pointer stores, typed list/set payload changes, graph/child/interval key deletes, and actual write/delete on owned parent/level/reverse or separate private auxiliary dictionaries. The only auxiliary role exclusions are graph dictionary5 and successor-set6, derived role separation protects backend targets. No desirable after registry/state/data is supplied. Storage, every constructor attribute object/order/flag/pointer/absence and all old dictionary types are outputs. This finite primitive relation is not yet proved exhaustive for every actual source method/loop/caller/restore-return history.',
        'current_call_bridge': 'sourceInitDfs_currentOuterMemory derives complete SourceOuterMemory from literal init and graph/domain-changing history plus ordinary CURRENT before-call graph/payload/Jungle/env reads. The current node type and successors are first chosen at this call; they need not match an initial graph view. sourceInitDfs_currentRestoreOuterMemory adds the literal ALL-six-field restore using current ordinary graph reads BEFORE restore; actual restore proof preserves that view while deriving storage/attributes/type. Current payload reads refer to BEFORE the NEXT backend call, not desirable after-restore equality with an old snapshot. No current source interface/owner/live/scalar/pointer/type certificate occurs in these final source wrappers.',
        'exact_domain': 'Native plain integer-key dictionaries with actual finite unique key order, native list/set references, fresh logical heap allocation and normal completed operations. Default-depth current outer wrappers are explicit, never a narrowing of the whole D3 row. General enabled-depth NoNil and source method/loop annotation remain reviewed residuals. Erased roles are mathematical provenance, not CPython memory/ABI/allocator/GC/refcount/GIL/compiler refinement.',
        'whole_D3_review': 'DFS_INIT_REVIEW.md reviews every D3 clause before any further layer. Literal initializer RHS and fixed-initial-graph/domain storage obstacle are closed in the documented finite primitive history. Whole D3 remains PARTIAL until source-method/control and full maintained-domain acceptance, enabled-level data and other stated residuals pass. Statuses may advance when WHOLE scope is proved and reviewed.',
        'residual_scope': 'NEXT ONLY the exact source-level annotation/control embedding of required Tree/DFS node/edge/rebuild operations and typed graph membership operations into the finite provenance relation, restore-return histories and enabled level NoNil from integer/snapshot provenance; then repeat whole D3 review. Optional Tree initializer loops need actual relevance/domain analysis rather than silent omission. Full snapshot contents, complete iteration correspondence, every rejecting caller, identities/aliases and graph/new-node rollback remain snapshot_binding NEXT after D3, followed by D1/D2 and repair/caller. No probe/apply idempotence assumption. Preserve original proof/counterexample/correction/retraction/source/checker/resource/physical/cost/exception/termination scopes; both papers incomplete, Goal active, reducible first.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'DFS_INIT_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Literal initializer/graph-domain/D3 scope binding differs')
    print('Literal init and Tree node templates, graph mutation anchors, twenty prior bindings and finite maintained-domain bridge passed')


if __name__ == '__main__':
    main()
