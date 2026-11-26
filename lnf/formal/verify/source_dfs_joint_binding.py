"""Bind the finite joint constructor/mutation provenance dependency of D3.

This reviews a manual logical translation of frozen source anchors. It does
not replace kernel checks or assert that every Python history is embedded.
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
import source_dfs_history_binding as preceding

MODULES = ['SourceDfsConstructorJoint', 'SourceDfsJointStorage', 'SourceDfsJointStores',
           'SourceDfsJointRestore', 'SourceDfsJointHistory', 'SourceDfsJointOuter']
CALLERS = preceding.CALLERS


def products():
    previous = (FORMAL / 'DFS_HISTORY_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous constructor/field history binding differs')
    graph = ast.parse((REPO / 'graph.py').read_bytes())
    tree = next(n for n in graph.body if isinstance(n, ast.ClassDef) and n.name == 'Tree')
    constructor = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == '__init__')
    add_node = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == 'add_node')
    dfs = ast.parse((REPO / 'dfs.py').read_bytes())
    functions = {n.name: n for n in dfs.body if isinstance(n, ast.FunctionDef)}
    verify = ast.parse((REPO / 'lnf/lnf_verify.py').read_bytes())
    snapshot = next(n for n in verify.body if isinstance(n, ast.FunctionDef) and n.name == 'snapshot_dfs')
    restore = next(n for n in verify.body if isinstance(n, ast.FunctionDef) and n.name == 'restore_dfs')
    require(len(restore.body) == 11, 'Restore statement count differs')
    for index, receiver in [(1, 'dfs_tree.succ'), (3, 'dfs_tree.pred'), (7, 'dfs_int'), (9, 'dfs_revint')]:
        require(ast.unparse(restore.body[index]) == receiver + '.clear()', 'Actual in-place clear differs')
    require(ast.unparse(restore.body[2]) == 'dfs_tree.succ.update({x: list(y) for (x, y) in tsucc.items()})', 'Child fresh-copy update differs')
    require(ast.unparse(restore.body[8]) == 'dfs_int.update({x: list(y) for (x, y) in ints.items()})', 'Interval fresh-copy update differs')
    for path, expected in CALLERS.items():
        require(hashlib.sha256((REPO / path).read_bytes()).hexdigest() == expected, 'Actual caller changed: ' + path)
    anchors = [('empty_tree_constructor_prefix', constructor), ('tree_add_node', add_node),
               ('do_dfs_tree_and_clock_seed', functions['do_dfs'].body[3]),
               ('init_dfs_nonempty_clock_seed', functions['init_dfs']),
               ('add_node_dfs', functions['add_node_dfs']), ('remove_node_dfs', functions['remove_node_dfs']),
               ('snapshot_all_fields', snapshot), ('restore_all_fields', restore),
               ('child_dictionary_clear', restore.body[1]), ('child_list_copy_update', restore.body[2]),
               ('parent_clear_update', restore.body[3]), ('root_list_slice_restore', restore.body[5]),
               ('optional_level_restore', restore.body[6]), ('interval_clear', restore.body[7]),
               ('interval_list_copy_update', restore.body[8]), ('reverse_clear_update', restore.body[9])]
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots.extend('LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+(\w+)', source, re.M))
    require(len(roots) == len(set(roots)), 'Duplicate new declaration root')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'source_sha256': FROZEN,
        'caller_source_sha256': CALLERS, 'checked_previous_history_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'source_anchors': {name: {'lines': [n.lineno, n.end_lineno], 'ast_sha256': digest(n)} for name, n in anchors},
        'lean_module_sha256': {name: hashlib.sha256((FORMAL / 'LNF/Reducible' / (name + '.lean')).read_bytes()).hexdigest() for name in MODULES},
        'proof_roots': roots,
        'constructor_joint': 'sourceTreeConstructor_joint composes the actual empty Tree constructor fresh self/attributes, root child list/dictionary, parent dictionary, optional level, flags and separate root_succ list on ONE heap. It derives live storage, pointer field ownership, ChildCellRegistry and private frames together. sourceTreeConstructor_graphJoint carries the graph input memory from ordinary typed graph reads and the previously constructed logical tags; no joint after certificate is an input.',
        'clock_joint_seed': 'SourceBackendSeedRun sequences THAT Tree constructor with two actual fresh empty clock dictionaries. sourceBackendSeed_projection constructs JointBackendStorage (live, Tree fields, child registry, interval/reverse roles, graph reads) on its SAME produced heap. This is the do_dfs empty seed prefix. init_dfs nonempty literal clock dictionaries and optional constructor initializer loops require separate embeddings.',
        'interleaved_stores': 'Fresh child or interval array allocation then SAME target dictionary reference store preserves every joint registry clause. Normal ArrayMutation permits any new list contents and preserves dictionary/attribute/set types, deriving all registry clauses. It does not preserve the mutated list contents, decoded Jungle, or timestamps; registry preservation is deliberately distinct from D3 output invariance.',
        'literal_clear': 'dictionaryClear checks the actual current dictionary object and replaces its entries/order with empty entries/empty order in place. childRegistry_afterClear and timestampStorage_afterClear derive vacuous empty lookup registries and retain receiver references/roles. Joint clear lemmas frame other registries/graph using role separation derived by allocation history, not an after-storage input.',
        'fresh_copy': 'OwnedArrayCopyStoreRun reads an actual existing array on the SAME before heap, allocates a FRESH array with those read values, then stores its reference in the SAME child or interval dictionary. ownedArrayCopyStore_contents derives actual destination contents and dictionary pointer; ownedArrayCopyStore_fresh excludes source/destination alias from successful fresh allocation and actual source read. It does not assume desired copied contents. Iteration of full comprehensions, snapshot correspondence and exact restoration remain unproved.',
        'finite_history': 'JointBackendHistory interleaves fresh allocation, child/interval stores and copies, normal array mutations, literal child/interval clears and normal parent/level/reverse dictionary replacement with arbitrary produced contents/order. The latter requires the current role tag and typed current dictionary; roles are part of the derived logical annotation, not an after certificate. Graph dictionary/set payload is readonly within this history. Embedding arbitrary actual graph updates and deletion of child/interval entries remains an explicit dependency. sourceBackendHistory_projection derives all joint clauses from ordinary graph inputs, actual constructor+clock seed and raw finite history.',
        'outer_reads': 'SourceOuterReads contains only current BEFORE-call field/payload/environment observations and ordinary Jungle consistency/uniqueness/root facts. It contains no owners/live/source-interface or desired AFTER-call configuration. jointBackendStorage_outerMemory and sourceBackendHistory_outerMemory construct COMPLETE SourceOuterMemory using derived field/child/clock/graph registries and actual current reads. Before payload/shape/Jungle facts are still conditional; they are not claimed globally derived from initialization/update history.',
        'd3_specialization': 'sourceHistory_nonAdopting_allFields and sourceHistory_nonTree_allFields specialize prior literal actual-guard/body theorems with the newly DERIVED interface. Non-adoption is actual final pred[y]!=x, not unchanged Tree/clock; active adoption is derived from literal control. Non-tree deletion excludes an arbitrary continuation via the actual guard. ExistingObjectFrame then preserves ALL old heap objects, complete ordered payloads, every seven Tree attributes, container/key reads and absence/aliases, including both interval cells and reverse mapping.',
        'finite_necessity': 'This closes the named D3 same-heap JOINT representation provenance and interface-certificate gap for this finite domain. No physical CPython/ABI/allocator/GC/GIL/compiler extension was added. Manual AST/hash source review binds exact anchors; a kernel model theorem plus hashes is not a universal Python compiler-correctness theorem.',
        'residual_scope': 'Whole D3 remains PARTIAL pending actual full maintained history embedding and complete domain/statement review. NEXT derive scalar virtual_root/check/use_depth/optional-field absence and exact constructor data/type observations through history; embed init_dfs/do_dfs initial clocks, optional initializer loops, source graph/node/update/delete and caller restore histories without a supplied current-history or correctness certificate. Derive needed before payload/Jungle invariants from ordinary maintained-state assumptions. Finish full D3 review, then concrete caller snapshot/restore (full iteration, snapshot contents, every rejection and graph/DFS identity), D1/D2 and repair/caller. Total exception/termination, broader reverse/root, full configuration and physical/cost scopes remain honest. Prior proofs, frozen originals, counterexamples, correction provenance, retracted flags and checker/resource guards preserved. Both papers incomplete; Goal active, reducible first; ledger statuses can advance when whole reviewed scopes pass.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'DFS_JOINT_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Joint D3 provenance source/claim scope differs')
    print('Frozen constructor/clear/copy/caller ASTs, seventeen prior bindings and joint D3 provenance passed')


if __name__ == '__main__':
    main()
