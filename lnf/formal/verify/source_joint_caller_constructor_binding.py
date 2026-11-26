"""Bind actual DFS tuple/root and complete _red_seq_state constructor order."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_lnf_state_binding as preceding

MODULES = ['SourceCallerRootDfsCore', 'SourceCallerDfsTuple', 'SourceCallerRootGraph', 'SourceRedSeqStateConstructor']
DFS_INIT_TEMPLATE = '''
def init_dfs():
    root = 0
    return graph.Tree(root), {root: [1, 2]}, {1: root, 2: root}
'''
DFS_NODE_TEMPLATE = '''
def add_node_dfs(dfs_tree, dfs_int, dfs_revint, n):
    dfs_tree.add_node(n)
    dfs_tree.add_edge(dfs_tree.virtual_root, n)
    l = dfs_int[dfs_tree.virtual_root][1]
    dfs_int[n] = [l, l + 1]
    dfs_revint[l] = dfs_revint[l + 1] = n
    dfs_int[dfs_tree.virtual_root][1] += 2
    dfs_revint[dfs_int[dfs_tree.virtual_root][1]] = dfs_tree.virtual_root
'''
DFS_ROOT_TEMPLATE = '''
def init_dfs_with_root(root):
    d = dfs.init_dfs()
    dfs.add_node_dfs(*d, root)
    return d
'''


def products():
    previous = (FORMAL / 'LNF_STATE_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous LNF initialization/payload binding differs')
    sources = {name: (REPO / name).read_bytes() for name in ['dfs.py', 'lnf/lnf_verify.py', 'lnf/lnf_common.py']}
    functions = {}
    for name in ['dfs.py', 'lnf/lnf_verify.py']:
        functions.update({n.name: n for n in ast.parse(sources[name], filename=name).body if isinstance(n, ast.FunctionDef)})
    templates = {'init_dfs': DFS_INIT_TEMPLATE, 'add_node_dfs': DFS_NODE_TEMPLATE,
                 'init_dfs_with_root': DFS_ROOT_TEMPLATE, '_red_seq_state': preceding.STATE_TEMPLATE}
    for name, template in templates.items():
        require(digest(functions[name]) == digest(ast.parse(template).body[0]), 'Actual joint constructor differs: ' + name)
    state = functions['_red_seq_state']
    require(len(state.body) == 3 and isinstance(state.body[2], ast.Return), 'Actual constructor order differs')
    returned = state.body[2].value
    require(isinstance(returned, ast.Tuple) and len(returned.elts) == 4, 'Actual outer return tuple differs')
    for literal in returned.elts[:2]:
        require(isinstance(literal, ast.Dict) and len(literal.keys) == 1 and len(literal.values) == 1,
                'Actual singleton graph literal differs')
        require(digest(literal) == digest(ast.parse('{root: set()}', mode='eval').body),
                'Actual RHS set then singleton dictionary differs')
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', source, re.M)]
    require(len(roots) == len(set(roots)) == 34, 'Joint caller constructor root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'checked_previous_LNF_state_binding_sha256': hashlib.sha256(previous).hexdigest(), 'preceding_binding_count': 47,
        'frozen_sources': {n: hashlib.sha256(data).hexdigest() for n, data in sources.items()},
        'whole_templates': templates, 'whole_function_ast_sha256': {n: digest(functions[n]) for n in templates},
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'finite_necessary_dependency': 'Actual _red_seq_state creates DFS/root and its d tuple before LNF/root, and only then creates both graph literals. An initializer theorem with assumed BEFORE graph storage does not establish this caller domain. The exact joint constructor must derive its own metadata/operands in source order, without a dummy graph or after certificate. No runtime layer added.',
        'graph_independent_DFS_root': 'Actual Tree.add_node operations, virtual add_edge branch, interval-list allocation/store, chronological reverse writes and root end augmentation derive current BackendStorageCore and protected caller-payload frame with no graph premise. Current receiver owners follow actual fields/cell reads and produced operations. This is metadata preservation, not mathematical Jungle validity or repaired-tree correctness.',
        'separate_d_tuple': 'After actual Tree/root0/clock construction, actual return tuple allocates the three references. Source operands read slots0/1/2; root helper uses these operands, performs the SAME add_node_dfs run, and returns SAME d identity. Tuple data and owner transport follow the root-operation payload frame; no after tuple certificate. Logical unmutated array representation of native tuple is explicitly qualified.',
        'literal_graphs': 'Each {root:set()} allocates the RHS empty set THEN directly allocates a singleton dictionary with exact root key order and reference. No fabricated empty dictionary/write. Actual two allocations derive live/owners/current registry and exact root reference/empty payload. Earlier graph literal/core/d tuple/LNF metadata survive later literal allocations and outer tuple. Predecessor and successor dictionaries/set cells are distinct by actual fresh allocations, not guessed disjointness.',
        'whole_joint_constructor': 'SourceRedSeqStateRun preserves actual chronology: DFS/root/d tuple -> LNF/root/l tuple -> successor literal -> predecessor literal -> four-reference outer tuple. Ordinary entry StorageLive suffices; unownedHeap specialization requires NO before ownership certificate. SourceRedSeqStateMemory derives BOTH current graph registries, Tree/child/clock core, d tuple, five LNF fields, both exact root graph objects and outer tuple metadata. All outer slots and d/LNF call operands are outputs. LNF and DFS tuple identities differ by actual LNF freshness, even though both use the existing privateStorage34 ghost annotation.',
        'logical_roles': 'All roles reuse existing source allocation annotations/privateStorage34 and graph tags5/6; roles are not physical tags or owner fields in Python. Erasing ghosts retains the existing logical source heap effects. No source object is relabeled and no desired current/after interface, unchanged after-state, accepted oracle or probe/apply idempotence is assumed.',
        'domain': 'Finite successful normal logical source executions with plain Int labels, ordinary attributes/default Tree check=false/depth=false and native container erasures. Generic root may equal0: storage metadata theorem retains that case and does not claim a valid real-root Jungle. Mathematical finite-label/NoNil/spanning/timestamp validity must be derived separately. Native tuple/unpack/slice/argument/lexical/container/interpreter/exception/sort/implicit-failure correspondence remains partial; no allocator/ABI/GC/GIL/compiler expansion.',
        'actual_joint_constructor_metadata_and_tuple_operands_proved': True,
        'actual_graph_and_DFS_LNF_tuple_nonalias_from_freshness_proved': True,
        'all_accepted_LNF_updates_cleanup_reachable_before_metadata_derived': False,
        'full_native_physical_tuple_source_refinement_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'JOINT_CALLER_CONSTRUCTOR_REVIEW.md reviews exact whole snapshot/D3 scope, constructor domain and residuals before another dependency. Both ledger status/review remain partial, papers incomplete, Goal active/reducible first. Statuses may advance only after entire scope proof and review.',
        'next_scope': 'Derive accepted LNF commit/update and deletion cleanup metadata from their actual writes, and joint tuple/core/both graph current metadata through supported reachable histories. Then insertion/new-node/all other callers and exact pre-jungle/alias/order/UF fallback domain, D1/D2 and general repair/caller correctness. Preserve native/physical/termination/cost/refutation/correction gaps and all original checkers/caps.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'JOINT_CALLER_CONSTRUCTOR_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Joint caller constructor source/domain binding differs')
    print('Frozen whole DFS/init/root/joint constructor and47 preceding bindings passed;34 roots matched;actual metadata/operands derived,whole snapshot/D3 partial')


if __name__ == '__main__':
    main()
