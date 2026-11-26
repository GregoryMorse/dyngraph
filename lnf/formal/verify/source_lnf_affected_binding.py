"""Bind the actual affected collection and complete rehang clearing prefix."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_lnf_private_binding as preceding

MODULES = ['SourceLnfAffectedMemory', 'SourceLnfAffectedRun', 'SourceLnfRehangClearPrefix']
AFFECTED_TEMPLATE = '''
affected = set()
for v2 in moved:
    if looptypes[v2] == REDUCIBLE: affected.add(v2)
    h2 = loopheaders.get(v2, 0)
    if h2 != 0: affected.add(h2)
    while h2 != 0 and not dfs.do_isAncestor(dfs_int, h2, v2):
        h2 = loopheaders[h2]
        if h2 != 0: affected.add(h2)
'''


def products():
    previous = (FORMAL / 'LNF_PRIVATE_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous initializer/lift/clear binding differs')
    source = (REPO / 'lnf/lnf_red.py').read_bytes()
    source_sha = hashlib.sha256(source).hexdigest()
    require(source_sha == '23176d5146f29e143b5b9e214bbd7cd498312e4f95977b88c9b4688019fd6f2f', 'Frozen LNF source differs')
    parsed = ast.parse(source, filename='lnf/lnf_red.py')
    functions = {n.name: n for n in parsed.body if isinstance(n, ast.FunctionDef)}
    repair = functions['_rehang_repair']
    affected = ast.Module(body=repair.body[1:3], type_ignores=[])
    require(digest(affected) == digest(ast.parse(AFFECTED_TEMPLATE)), 'Entire affected allocation/type/get/add/walk source differs')
    prefix = ast.Module(body=repair.body[:6], type_ignores=[])
    template = 'newloopheads, committed, eff, find_loop_head, collapse = overlay\n' + AFFECTED_TEMPLATE + preceding.LIFT_TEMPLATE + preceding.CLEAR_TEMPLATE
    require(digest(prefix) == digest(ast.parse(template)), 'Contiguous unpack/affected/lift/clear prefix differs')
    common = (REPO / 'lnf/lnf_common.py').read_bytes()
    require(hashlib.sha256(common).hexdigest() == '8b4bc55d67b8b4599ff4395fb497c39974d113d9b39ede0708127ab524178f70', 'Frozen LNF constants source differs')
    constants = ast.parse(common, filename='lnf/lnf_common.py').body[1]
    require(digest(constants) == digest(ast.parse('NONHEADER, REDUCIBLE, IRREDUCIBLE, SELF = 0, 1, 2, 3').body[0]), 'REDUCIBLE=1 binding differs')
    roots = []
    for name in MODULES:
        text = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', text, re.M)]
    require(len(roots) == len(set(roots)) == 20, 'Affected/prefix root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'checked_previous_private_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'preceding_binding_count': 38,
        'frozen_LNF_source': {'path': 'lnf/lnf_red.py', 'sha256': source_sha},
        'frozen_constants_source': {'path': 'lnf/lnf_common.py', 'sha256': hashlib.sha256(common).hexdigest()},
        'whole_rehang_repair_ast_sha256': digest(repair),
        'affected_template': AFFECTED_TEMPLATE, 'affected_ast_sha256': digest(affected),
        'contiguous_clearing_prefix_template': template, 'contiguous_clearing_prefix_ast_sha256': digest(prefix),
        'constants_ast_sha256': digest(constants),
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'affected_collection': 'Literal fresh set() allocation, native moved integer-set enumeration, current looptypes[v2]==REDUCIBLE=1 branch/add, actual loopheaders.get(v2,0), conditional nonzero add, short-circuit h2!=0/not ancestor guard, current headers[h2] read THEN conditional next-header add and finite tail. Current state is threaded through every native add. Set enumeration permits any native integer permutation. No desired affected contents/header chain/result/unchanged after-state premise.',
        'freshness_and_metadata': 'Origin affected=None follows actual allocation and already produced initializer old-object frame. The same fixed receiver address is used by every add; labels alone do not imply freshness. All old objects, including arbitrary graph/DFS/LNF/set aliases, differ from that receiver. Current overlay dict/list/tuple contents and owners/live transport from actual native set effects by object type; no supplied future owner/interface certificate.',
        'complete_prefix': 'Actual make_overlay -> complete affected construction -> moved lift/header clearing, with source tuple receiver bindings from the existing initializer/unpack theorem. The composition closes the formerly interposed collection gap and derives an all-original-object frame. Explicit ordinary BEFORE counts/header/types reads give same final object/data/order/identity; ordinary all-six-field DFS reads transport. Graph set/dictionary payloads and old aliases are covered by the all-object conclusion, independently of private role reuse.',
        'domain': 'Finite successful normal logical native integer-key/container executions and existing logical local-function/tuple erasure. Ordinary call-entry StorageLive and relevant readable before argument fields; exact actual allocation/read/guard/mutation runs. No proof of execution existence, termination, complete Python interpreter/callback/exception domain, iterator invalidation or physical closure capture/layout. Source iterator replay and set order gaps remain; no new runtime layer.',
        'interposed_affected_construction_complete_in_current_normal_domain': True,
        'actual_make_affected_clear_all_original_fields_proved': True,
        'actual_collapse_candidate_root_demotion_native_frames_complete': False,
        'whole_rehang_private_global_field_frame_proved': False,
        'whole_callback_exception_rejection_crosscheck_rethrow_control_proved': False,
        'actual_insertion_graph_edit_to_probe_input_domain_complete': False,
        'whole_new_node_DFS_LNF_UF_rejection_rollback_proved': False,
        'UF_fallback_rebuild_exact_original_jungle_proved': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'LNF_AFFECTED_REVIEW.md reviews whole D3/snapshot scopes. Named actual affected and contiguous clearing prefix clauses closed; whole statuses/review remain partial until entire scopes proved/reviewed. Both papers incomplete, Goal active, reducible first.',
        'next_scope': 'Actual overlay eff/find_loop_head and collapse worklist/body/set/current receiver/closure bindings and candidate/sort/root/demotion result/control frames. Compose complete private repair with actual deletion rejection/precommit/exception/crosscheck/rethrow. Then insertion original graph/probe input and full new-node/harness/dom/UF/LNF/caller scope, D1/D2 and repair/caller correctness. Preserve source/kernel counterexamples, corrections, retractions, old proofs/checkers/caps/physical gaps.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'LNF_AFFECTED_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Actual affected/clearing-prefix source/domain binding differs')
    print('Frozen affected/contiguous prefix/constants ASTs and38 preceding bindings passed;20 roots matched;whole scopes partial')


if __name__ == '__main__':
    main()
