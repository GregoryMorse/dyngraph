"""Bind actual LNF constructor, root/node operands and caller payload protection."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_rejection_control_binding as preceding

MODULES = ['SourceLnfStateMemory', 'SourceLnfStateConstructor', 'SourceLnfCallerPayload', 'SourceLnfStateCallerBinding']
INIT_TEMPLATE = '''
def init_lnf():
    root = 0
    return [0, 0, 0], {root: 0}, {root: NONHEADER}, {}
'''
NODE_TEMPLATE = '''
def add_node_lnf(n, loopheaders, looptypes):
    loopheaders[n] = 0
    looptypes[n] = NONHEADER
'''
ROOT_TEMPLATE = '''
def init_with_root_lnf(root, l):
    add_node_lnf(root, *l[1:3])
    return l
'''
STATE_TEMPLATE = '''
def _red_seq_state(root):
    d = init_dfs_with_root(root)
    l = init_with_root_lnf(root, init_lnf())
    return {root: set()}, {root: set()}, d, l
'''


def products():
    previous = (FORMAL / 'REJECTION_CONTROL_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous entire explicit rejecting branch binding differs')
    common = (REPO / 'lnf/lnf_common.py').read_bytes()
    driver = (REPO / 'lnf/lnf_verify.py').read_bytes()
    common_ast = ast.parse(common, filename='lnf/lnf_common.py')
    driver_ast = ast.parse(driver, filename='lnf/lnf_verify.py')
    common_fns = {n.name: n for n in common_ast.body if isinstance(n, ast.FunctionDef)}
    driver_fns = {n.name: n for n in driver_ast.body if isinstance(n, ast.FunctionDef)}
    templates = {'init_lnf': INIT_TEMPLATE, 'add_node_lnf': NODE_TEMPLATE,
                 'init_with_root_lnf': ROOT_TEMPLATE, '_red_seq_state': STATE_TEMPLATE}
    functions = {**common_fns, **driver_fns}
    for name, template in templates.items():
        require(digest(functions[name]) == digest(ast.parse(template).body[0]), 'Actual LNF constructor/caller differs: ' + name)
    constants = next(n for n in common_ast.body if isinstance(n, ast.Assign))
    require(digest(constants) == digest(ast.parse('NONHEADER, REDUCIBLE, IRREDUCIBLE, SELF = 0, 1, 2, 3').body[0]),
            'Actual NONHEADER/root initialization constants differ')
    require(digest(driver_fns['_red_seq_rem']) == digest(ast.parse(preceding.WHOLE_REM_TEMPLATE).body[0]),
            'Actual whole rejecting deletion caller operands differ')
    roots = []
    for name in MODULES:
        text = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', text, re.M)]
    require(len(roots) == len(set(roots)) == 49, 'LNF constructor/caller payload root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'checked_previous_rejection_control_binding_sha256': hashlib.sha256(previous).hexdigest(), 'preceding_binding_count': 46,
        'frozen_sources': {'lnf/lnf_common.py': hashlib.sha256(common).hexdigest(), 'lnf/lnf_verify.py': hashlib.sha256(driver).hexdigest()},
        'whole_templates': templates, 'whole_function_ast_sha256': {n: digest(functions[n]) for n in templates},
        'constant_assignment_ast_sha256': digest(constants), 'whole_rem_ast_sha256': digest(driver_fns['_red_seq_rem']),
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'finite_necessary_dependency': 'A callback-only frame cannot prove arbitrary LNF/DFS aliases survive earlier DFS repair/restoration. Literal LNF allocations and return slots must derive storage/nonalias, then the actual DFS/caller receiver-role frames must protect them. This finite constructor/caller source bridge adds no runtime layer.',
        'logical_allocation_roles': 'Actual counts list, header dict, type dict, entries dict and return tuple are allocated in that order, tagged by EXISTING privateStorage30/31/32/33/34 respectively. These are ghost source annotations, not physical object tags, runtime role fields, relabeling existing objects or a current/after separation certificate. Erasing roles yields the existing logical allocation heap effects. Existing SnapshotPayloadRegion protects all30..34; each mutating receiver is excluded by its source-derived owner and actual freshness, so region applicability is a derived constructor output.',
        'constructor_data_and_nonalias': 'Exact initial counts[0,0,0], sentinel0 headers/types with NONHEADER=0, empty entries and four-reference return tuple come from actual five allocations. Their current live/owners/typed objects are outputs. Actual fresh allocation proves every LNF address absent from constructor-entry heap and unequal to every present old object. Distinct source-produced owner tags derive pairwise LNF nonalias; Tree/child/clock separation follows owner types, while original graph/snapshot/other old-object separation follows actual freshness, not guessed disjointness.',
        'root_and_node_operands': 'Both header/type slice operands are read from current return tuple BEFORE either root-add dictionary write, matching argument evaluation. Both native writes use source NONHEADER0 and root0/any root handling is retained; root values are derived. Root helper returns SAME l identity, not a new tuple. Repeated actual node registrations derive current metadata through exact dict writes and preserve tuple/count array shape/identity. Counts/header/type call operands are extracted from actual current tuple slots0/1/2 and bind the SAME callback arguments/capture; every slot is a constructor/memory output.',
        'complete_actual_payload_sequence': 'Whole binder classifier/subTree/capture/probe/SAME callback/restore/rethrow, paired graph edits, enabled capture-before-remove/DFS replay/mutable oracle/restore/readd and verdict diagnostic/normal or error branch each derive their OWN saved/caller payload frame and current metadata. Actual initialization-derived LNF counts/header/types/entries/tuple objects and owner functions are exactly unchanged through either explicit rejecting outcome. No after unchanged/frame/owner/interface/data certificate, accepted oracle or idempotence.',
        'higher_composition_domain': 'Generic initializer-to-rejection composition starts with ordinary BEFORE DFS/graph storage and reads, actual LNF init/root writes and SAME explicit rejecting deletion run with constructor-derived LNF operands. It derives initialized storage and original DFS/graph dictionaries/set memberships, current both registries, all five LNF field frames and after operands. Constructor plus actual node registrations derives current LNF metadata for a supported before domain without a supplied LNF ownership interface.',
        'caller_history_boundary': 'This is NOT the entire _red_seq_state constructor: its actual DFS/root constructor and separate d tuple precede LNF, while root succ/pred sets/dictionaries are created after LNF. The generic theorem does not reorder that function or pretend BEFORE graph storage proves that concrete initialization. Full joint caller constructor/d tuple operands and accepted-update/cleanup/other reachable histories still require derivation. No unexplained current LNF certificate is used in the higher constructor/registration theorems, and broader current before interfaces remain explicitly partial.',
        'domain': 'Existing finite successful normal plain integer/native container/ordinary attribute logical source domain, logical immutable tuple represented by its unmutated array payload, slice/argument/lexical/native/sort/explicit-error erasures. Native tuple/slice/interpreter/allocation/exception/sort correspondence and implicit failures remain qualified/open; no allocator/ABI/GC/GIL/compiler layer or whole physical claim.',
        'actual_LNF_initializer_roles_freshness_nonalias_tuple_operands_proved': True,
        'actual_LNF_root_and_node_registration_current_metadata_proved': True,
        'complete_explicit_deletion_rejection_preserves_constructor_derived_five_LNF_fields': True,
        'whole_red_seq_state_constructor_and_separate_DFS_tuple_bound': False,
        'all_accepted_LNF_updates_cleanup_reachable_before_metadata_derived': False,
        'full_native_physical_tuple_sort_exception_source_refinement_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'LNF_STATE_REVIEW.md reviews exact whole snapshot/D3 scope and current initializer/registration/rejection domain with all residuals. Whole status/review partial, both papers incomplete, persistent Goal active, reducible first.',
        'next_scope': 'Bind separate actual d tuple/init_dfs_with_root and whole _red_seq_state constructor ordering plus accepted LNF update/commit and cleanup storage histories. Derive current joint caller operand/metadata domain from SAME constructors/updates; then insertion/new-node/all caller/domain/UF fallback exact jungle and D1/D2/general repair/cost jobs. Preserve every native/physical/bitwise alias/set-order/UF fallback/sort/implicit failure/existence/termination/correctness/refutation/correction/old proof/checker/resource gap; no new runtime layer.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'LNF_STATE_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'LNF constructor/caller payload source/domain binding differs')
    print('Frozen LNF init/root/node/caller templates and46 prior bindings passed;49 roots matched;constructor-derived LNF rejection fields proved,current full caller/native scopes partial')


if __name__ == '__main__':
    main()
