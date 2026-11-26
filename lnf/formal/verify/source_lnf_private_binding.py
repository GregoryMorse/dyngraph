"""Bind actual overlay initialization/lift/clear field frames and honest callback gaps."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_dfs_optional_deletion_binding as preceding

MODULES = ['SourceLnfOverlayHeap', 'SourceLnfOverlayMemory', 'SourceLnfLiftHeap', 'SourceLnfClearHeap']
LIFT_TEMPLATE = '''
def lift(v2):
    h2 = loopheaders.get(v2, 0)
    h0 = h2
    while h2 != 0 and (h2 in affected or not dfs.do_isAncestor(dfs_int, h2, v2)):
        h2 = loopheaders[h2]
    if h2 != h0:
        newloopheads[v2] = h2
        committed.append((None, {v2}))
'''
CLEAR_TEMPLATE = '''
for v2 in moved: lift(v2)
if len(affected) != 0:
    for v2 in loopheaders:
        if v2 == 0 or v2 in moved or v2 in newloopheads: continue
        lift(v2)
'''


def products():
    previous = (FORMAL / 'DFS_OPTIONAL_DELETION_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous optional deletion/classifier/domain binding differs')
    path = 'lnf/lnf_red.py'
    source = (REPO / path).read_bytes()
    source_sha = hashlib.sha256(source).hexdigest()
    require(source_sha == '23176d5146f29e143b5b9e214bbd7cd498312e4f95977b88c9b4688019fd6f2f', 'Frozen LNF source differs')
    parsed = ast.parse(source, filename=path)
    functions = {n.name: n for n in parsed.body if isinstance(n, ast.FunctionDef)}
    make = functions['_make_overlay']; repair = functions['_rehang_repair']
    require(digest(make.body[0]) == digest(ast.parse('newloopheads, committed = {}, []').body[0]), 'Actual fresh overlay RHS order differs')
    require([n.name for n in make.body[1:4]] == ['eff', 'find_loop_head', 'collapse'], 'Actual closure definition order differs')
    require(digest(make.body[-1]) == digest(ast.parse('return newloopheads, committed, eff, find_loop_head, collapse').body[0]), 'Actual returned five-value overlay tuple differs')
    require(digest(repair.body[0]) == digest(ast.parse('newloopheads, committed, eff, find_loop_head, collapse = overlay').body[0]), 'Actual overlay unpack receiver binding differs')
    lift = next(n for n in repair.body if isinstance(n, ast.FunctionDef) and n.name == 'lift')
    require(digest(lift) == digest(ast.parse(LIFT_TEMPLATE).body[0]), 'Whole actual lift get/walk/write/singleton/tuple/append AST differs')
    index = repair.body.index(lift)
    clear = repair.body[index+1:index+3]
    require(digest(ast.Module(body=clear, type_ignores=[])) == digest(ast.parse(CLEAR_TEMPLATE)), 'Whole actual moved/header-key clearing loops differ')
    roots = []
    for name in MODULES:
        text = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', text, re.M)]
    require(len(roots) == len(set(roots)) == 30, 'Native private overlay/lift/clear root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'checked_previous_optional_deletion_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'frozen_LNF_source': {'path': path, 'sha256': source_sha},
        'whole_make_overlay_ast_sha256': digest(make), 'whole_rehang_repair_ast_sha256': digest(repair),
        'whole_lift_template': LIFT_TEMPLATE, 'whole_lift_ast_sha256': digest(lift),
        'literal_clear_template': CLEAR_TEMPLATE, 'whole_clear_ast_sha256': digest(ast.Module(body=clear, type_ignores=[])),
        'unpack_ast_sha256': digest(repair.body[0]), 'closure_ast_sha256': {n.name: digest(n) for n in make.body[1:4]},
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'actual_initializer': 'Actual {} then [] allocation, inert eff/find_loop_head/collapse definitions and returned five-slot tuple derive current layout receiver IDs/typed payloads/owners/unpack slots. Existing local-function/tuple erasure reused, no new physical layer. ALL old objects preserved. Freshness is origin.heap address=None derived from actual call-entry allocations, not reused private role labels or a before-correct-overlay certificate.',
        'complete_lift_callback': 'Actual loopheaders.get(v2,0), h0 capture, h2!=0/(affected membership OR not ancestor) readonly header walk, h2!=h0 guard, newloopheads[v2]=h2 THEN actual {v2} singleton set/None-pair tuple allocation/committed append retain source order. Walk values derive current native reads/guards. Receiver IDs originate actual overlay tuple/unpack; no per-point future pointer/owner/interface. Actual mutations transport current memory and frame ALL original objects from fresh origin addresses, including arbitrary old LNF/DFS/graph aliases.',
        'clearing_loops': 'Literal moved set enumeration/native integer list, moved lift loop, actual affected-empty short circuit, current header-key read and root/moved/current-overlay membership skips and lift calls derive compositional old-object/current-overlay frames. sourceMakeOverlay_clear_maintainedLNF specializes actual counts/header/type before reads to final exact same objects/payload/order/absence/alias identity; ordinary DFS reads also transport. This initializer+clear component does NOT include the interposed affected construction or entire caller repair.',
        'precise_gap': 'Affected-set creation/collection, closure capture-to-call environment, collapse worklist/body/set/candidate/sort/root/demotion operations and full _rehang_repair native result/control remain to derive before claiming whole repair/rejection/global-field frame. The component run does not erase those interposed operations or assume they preserve state. SourceFirstRehang/abstract overlay proofs preserved, not substituted for native heap correspondence.',
        'domain': 'Finite successful normal logical native integer-key/container source domain. Ordinary call-entry StorageLive and old field reads; exact current tuple metadata/freshness produced by actual initializer and earlier operations. Current walk/iteration executions are finite actual logical reads/effects; no termination/existence/physical CPython closure-layout/iterator/interpreter/exception acceptance claimed. Full caller constructor/operand/native domain and original alias/set-order/bitwise gaps remain.',
        'actual_make_overlay_fresh_origin_all_old_object_frame_proved': True,
        'actual_overlay_tuple_receiver_bindings_produced': True,
        'complete_literal_lift_old_LNF_DFS_graph_object_frames_proved': True,
        'literal_clear_loop_components_old_object_frames_proved': True,
        'maintained_loopcounts_loopheaders_looptypes_clear_component_unchanged_proved': True,
        'interposed_affected_construction_complete': False,
        'actual_collapse_candidate_root_demotion_native_frames_complete': False,
        'whole_rehang_private_global_field_frame_proved': False,
        'whole_callback_exception_rejection_crosscheck_rethrow_control_proved': False,
        'actual_insertion_graph_edit_to_probe_input_domain_complete': False,
        'whole_new_node_DFS_LNF_UF_rejection_rollback_proved': False,
        'caller_constructor_full_predecessor_registry_domain_derived': False,
        'UF_fallback_rebuild_exact_original_jungle_proved': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'LNF_PRIVATE_REVIEW.md reviews entire exact snapshot/D3 scope. Named native initializer/complete lift/clearing-component old maintained-field clauses closed; full affected/collapse/recompute/private repair/caller rejection still partial. Both papers incomplete; Goal active, reducible first.',
        'next_scope': 'Actual affected construction then collapse worklist/body/set/overlay capture and candidate/root/demotion operations must produce global field frames and exact result/control; join actual complete private repair and deletion rejection/precommit/crosscheck/rethrow. Insertion original graph-edit/probe input, full new-node original-data rollback and all harness/dom/UF/LNF/predecessor/native domains remain; UF fallback exact original jungle proof or preserved refutation/minimal correction. D1/D2/repair/caller follow. Preserve all old proofs/axioms/inputs/editions/counterexamples/corrections/retractions/checkers/caps/physical/cost/sort/native gaps; no low-level or after/oracle/idempotence shortcut.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'LNF_PRIVATE_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Native private overlay/lift/clear source/domain binding differs')
    print('Whole frozen LNF templates and37 prior bindings passed;30 actual initializer/lift/clear roots matched;whole private repair/caller scope partial')


if __name__ == '__main__':
    main()
