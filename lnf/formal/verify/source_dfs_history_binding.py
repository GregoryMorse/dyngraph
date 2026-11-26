"""Bind actual Tree initialization and finite field-owner history needed by D3.

This is a logical source representation dependency, not a physical runtime
extension. Joint graph/child/clock construction and restore remain explicit.
"""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
from source_dfs_d3_binding import FORMAL, REPO, FROZEN, require, digest
import source_dfs_body_binding as preceding

MODULES = ['SourceDfsGraphInputTags', 'SourceDfsTreeAttributes', 'SourceDfsTreeFieldRegistry', 'SourceDfsTreeConstructor', 'SourceDfsTreeFieldHistory']
CALLERS = {
    'lnf/lnf_verify.py': '1bf2a30c04db4af315e9c05901ccf92c7c2f2f7c29ddaebc96556cdc3cd3a094',
    'lnf/lnf_dom.py': 'e9c73da2447fc71633b12286797c235797fbb185b4e017557557e94ef21c48e9',
    'lnf/lnf_inc_unionfind.py': '6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50'
}


def products():
    previous = (FORMAL / 'DFS_BODY_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous literal body/call field binding differs')
    graph = ast.parse((REPO / 'graph.py').read_bytes())
    tree = next(n for n in graph.body if isinstance(n, ast.ClassDef) and n.name == 'Tree')
    constructor = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == '__init__')
    dfs = ast.parse((REPO / 'dfs.py').read_bytes())
    static = next(n for n in dfs.body if isinstance(n, ast.FunctionDef) and n.name == 'do_dfs')
    empty = next(n for n in dfs.body if isinstance(n, ast.FunctionDef) and n.name == 'init_dfs')
    verify = ast.parse((REPO / 'lnf/lnf_verify.py').read_bytes())
    snapshot = next(n for n in verify.body if isinstance(n, ast.FunctionDef) and n.name == 'snapshot_dfs')
    restore = next(n for n in verify.body if isinstance(n, ast.FunctionDef) and n.name == 'restore_dfs')
    for path, expected in CALLERS.items():
        require(hashlib.sha256((REPO / path).read_bytes()).hexdigest() == expected, 'Actual caller source changed: ' + path)
    anchors = [('virtual_root_assignment', constructor.body[0]), ('successor_parent_tuple_rhs', constructor.body[1]),
               ('optional_level_dictionary', constructor.body[2]), ('check_flag', constructor.body[3]),
               ('depth_flag', constructor.body[4]), ('separate_root_list', constructor.body[5]),
               ('optional_initializer_loops', constructor.body[6]), ('do_dfs_actual_constructor_and_empty_clock', static.body[3]),
               ('init_dfs_constructor', empty), ('actual_snapshot', snapshot), ('actual_in_place_restore', restore)]
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'source_sha256': FROZEN, 'caller_source_sha256': CALLERS,
        'checked_complete_body_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'complete_tree_constructor_ast_sha256': digest(constructor),
        'source_anchors': {name: {'lines': [n.lineno, n.end_lineno], 'ast_sha256': digest(n)} for name, n in anchors},
        'lean_module_sha256': {name: hashlib.sha256((FORMAL / 'LNF/Reducible' / (name + '.lean')).read_bytes()).hexdigest() for name in MODULES},
        'graph_input': 'GraphInputReads has ordinary typed existing graph dictionary/set reads and graph label/children facts, no ownership input. graphInputOwners constructs a logical annotation on the SAME heap. Dictionary-versus-set object type excludes pointer collision; graphs with aliased successor sets remain allowed. graphInput_tags_constructed DERIVES live ownership and full GraphSourceMemory. This is an erased mathematical annotation, not executable allocator/ABI/GC/GIL/compiler state.',
        'attribute_assignment': 'treeAttributeAssign models ordinary Tree instance attribute writes, distinctly from private string-key dictionary operations despite the same attributes-map payload representation. ownedTreeAttributeAssign computes changed map/order and heap with unchanged logical owners; old unrelated objects, live storage and role frames are derived from actual writes. No descriptor/callback or physical read-count equality is newly asserted.',
        'literal_constructor': 'SourceTreeConstructorRun starts with fresh self/empty attributes, actual virtual_root assignment, fresh {root:[]} list/dictionary RHS and fresh {root:None} parent RHS BEFORE successor/parent field stores, optional fresh level {root:0}/field store, check/use_depth flags, then SEPARATE fresh root_succ list/field store. SourceTreeConstructorRun covers the empty constructor prefix used by do_dfs/init_dfs; later optional init/pred_init/dict_pred_init loops are not silently claimed fully embedded. treeOptionalLevel_registry covers disabled no-allocation/no-write and enabled fresh field without demanding a fake disabled reference. Explicit scalar/absence read results remain in the joint builder scope.',
        'field_registry': 'treeFieldRegistry_empty/allocate/assign/scalar/pointer construct typed Tree self and every succ/pred/level/root_succ FieldStorageOwner. Pointer ownership used at a store is from the actual preceding fresh RHS allocation; SourceTreeConstructorRun supplies no correct after-field or ownership certificate. sourceTreeConstructor_noOwnerCertificate starts from arbitrary unowned heap, and fromGraphInput starts from ordinary typed graph reads and its derived annotation. Full initial child/parent/clock content, Root scalar read and later interleaving remain separate.',
        'field_history': 'TreeFieldHistory records fresh allocations, ANY normal dictionary replacement/array/set mutation and private field writes on existing logically private objects. Data-type exclusion preserves Tree attribute object without address-separation input; successful primitive dictionaryWrite embeds in DictionaryMutation. Field reads/owners/live are derived for every finite such history. Dictionary replacement overapproximates normal clear/update/delete including actual in-place restore kinds, with no desirable resulting content/order premise. This is field-owner history only, not actual full snapshot/restore contents or every program-history embedding.',
        'finite_necessity': 'This directly removes the D3 current Tree field-owner and graph-input ownership certificate dependencies. It is required for SAME Tree/clock/private frames that classify active adoption and prove all-field non-adoption; it does not authorize any additional physical runtime layer.',
        'residual_scope': 'NEXT joint interleaved graph/Tree/child/clock storage builder and actual fresh-list/in-place-clear/update restore binding, deriving the complete current SourceOuterMemory from ordinary BEFORE content/Jungle reads plus actual source history. Preserve actual optional initializer loops/root scalar/level and parent typing scope until embedded; do not assume a current history or correct after configuration. Whole D3 remains partial until the complete domain and source scope are proved/reviewed. Then complete concrete caller snapshot/restore row, D1/D2 and repair/caller. Full configuration, total exceptions/termination, broader reverse/root and physical/cost gaps remain honest. All prior proofs/counterexamples/corrections/retractions/parked physical gaps/original sources/checkers/resource guards unchanged; both papers incomplete, Goal active, reducible first; statuses may advance only after complete reviewed scopes.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--write', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    path = FORMAL / 'DFS_HISTORY_SOURCE_BINDING.json'
    data = products()
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'D3 constructor/field-owner history scope differs')
    print('Frozen constructor/caller ASTs, graph tags and literal field-owner construction/history binding passed')


if __name__ == '__main__':
    main()
