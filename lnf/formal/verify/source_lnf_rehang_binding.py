"""Bind whole finite normal private rehang field frames and exact suffix control."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_lnf_candidate_binding as preceding

MODULES = ['SourceLnfParentSets', 'SourceLnfRootPhase', 'SourceLnfNewHeads',
           'SourceLnfDemotionReturn', 'SourceLnfRehangWhole']
SUFFIX_TEMPLATE = '''
parents = {dfs_tree.pred[v] for v in moved if v in dfs_tree.pred} - set(moved) - {None}
seen_heads = set()
for p in parents:
    h2 = p
    while not h2 is None and h2 != 0 and not h2 in seen_heads:
        seen_heads.add(h2)
        b = {find_loop_head(z, h2) for z in pred[h2] if z != h2 and dfs.do_isBackEdge(dfs_tree, dfs_int, z, h2) and (eff(z) == 0 or dfs.do_isAncestor(dfs_int, h2, find_loop_head(z, h2)))}
        b = {z for z in b if eff(z) != h2}
        if len(b) != 0 and collapse(h2, b) is None: return None
        h2 = dfs_tree.pred[h2]
new_heads = {hd for hd, bd in committed if hd is not None}
return [h for h in affected if looptypes[h] == REDUCIBLE and h not in new_heads]
'''


def products():
    previous = (FORMAL / 'LNF_CANDIDATE_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous seed/candidate/list replay binding differs')
    source = (REPO / 'lnf/lnf_red.py').read_bytes()
    source_sha = hashlib.sha256(source).hexdigest()
    require(source_sha == '23176d5146f29e143b5b9e214bbd7cd498312e4f95977b88c9b4688019fd6f2f', 'Frozen LNF source differs')
    parsed = ast.parse(source, filename='lnf/lnf_red.py')
    repair = next(n for n in parsed.body if isinstance(n, ast.FunctionDef) and n.name == '_rehang_repair')
    suffix = ast.Module(body=repair.body[7:], type_ignores=[])
    require(digest(suffix) == digest(ast.parse(SUFFIX_TEMPLATE)), 'Entire parent/root/seen/new_heads/demotion suffix differs')
    require([n.arg for n in repair.args.args] == ['moved', 'overlay', 'pred', 'dfs_tree', 'dfs_int', 'loopheaders', 'looptypes'], 'Whole repair source parameters differ')
    require(len(repair.body) == 12, 'Whole repair statement coverage differs')
    roots = []
    for name in MODULES:
        text = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', text, re.M)]
    require(len(roots) == len(set(roots)) == 42, 'Whole private rehang root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'checked_previous_candidate_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'preceding_binding_count': 41,
        'frozen_LNF_source': {'path': 'lnf/lnf_red.py', 'sha256': source_sha},
        'whole_rehang_repair_ast_sha256': digest(repair), 'suffix_template': SUFFIX_TEMPLATE,
        'whole_suffix_ast_sha256': digest(suffix), 'whole_statement_count': len(repair.body),
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'actual_parent_sets': 'Current moved enumeration, fresh parent-comprehension target, current tree.pred membership then repeated attribute/subscript value read, native integer/None add. None is retained until actual set(moved) copy and first difference, singleton {None} allocation and second difference. Current source values/uniqueness/permitted permutations determine native effects. Every target freshness derives actual allocation/earlier frame; no selected correct parent set or wanted old fields.',
        'actual_root_control': 'Fresh seen_heads allocation. Literal None/zero/seen short circuit, seen.add(head) BEFORE root seed/attempt (root mode retains original filter asymmetry), immediate None rejection BEFORE any next-parent read, otherwise current tree.pred[head] and finite next walk/outer parent iteration. Every state derives actual preceding effects.',
        'parent_set_replay': 'Actual final difference allocation produces parent set object. Compute one-cell origin from that produced set; current overlay dictionary/array types derive pointer separation. Actual seen allocation derives original absence in this origin. The SAME native root protection induction carries exact parent set payload through all attempts/tails, rather than assuming unchanged future native iteration input. The theorem identifies actual parent construction and exact final same object.',
        'actual_final_result': 'Current committed list enumeration and referenced exact two-slot tuple unpack determine head-is-not-None collection; actual fresh new_heads integer set additions. Current affected enumeration feeds REDUCIBLE=1 test BEFORE new_heads membership, actual fresh list allocation/native append and returned same demotion list reference. Private list role/type from actual allocation and prior append effects; no future owner/result certificate.',
        'whole_private_repair': 'Actual five-slot overlay unpack, complete affected collection and clearing, entire candidate phase, complete parent/root/seen suffix and final head/demotion operations join into SourceLnfRehangRepairRun. Both first-candidate and root rejection return None with all actual partial private effects; success returns actual demotion reference. Generic protect derives ALL original-object/current-overlay frames. Actual make_overlay wrapper supplies earlier origin freshness/memory from ordinary before StorageLive; explicit LNF counts/header/type and six-field DFS data are preserved. All original graph/alias objects follow from stronger all-object frame.',
        'domain': 'Entire finite successful normal logical native plain integer-key/container and integer/None parent domain, ordinary before StorageLive/readable source fields and actual initializer/earlier operations. Existing lexical/tuple/native enumeration and copy/union/difference/pop primitive boundaries reused. Sort storage model permits any actual input permutation for order-independent field proof; stable/decreasing/physical sorting not proved. Total termination/existence/full caller/native/interpreter/exception/callback acceptance and mathematical repair correctness remain open. No desired after/frame/interface/owner/body/parent/oracle/idempotence premise.',
        'whole_rehang_private_global_field_frame_proved_in_current_normal_storage_domain': True,
        'candidate_and_root_rejection_return_control_bound': True,
        'actual_demote_reference_return_bound': True,
        'fresh_parent_set_payload_preserved_through_root_calls': True,
        'whole_rehang_native_source_domain_accepted': False,
        'decreasing_stable_native_sort_correspondence_proved': False,
        'whole_callback_exception_rejection_crosscheck_rethrow_control_proved': False,
        'actual_insertion_graph_edit_to_probe_input_domain_complete': False,
        'whole_new_node_DFS_LNF_UF_rejection_rollback_proved': False,
        'UF_fallback_rebuild_exact_original_jungle_proved': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'LNF_REHANG_REVIEW.md reviews entire exact snapshot/D3 scopes. Whole finite normal private repair field clause closed, with honest sort/native domain boundary. Both status/review rows remain partial until entire scopes proved/reviewed, papers incomplete, Goal active, reducible first.',
        'next_scope': 'Bind actual do_dec_reducible_tarjan_lnf curloops/closure prefix, moved gate, same make_overlay/rehang None -> ValueError BEFORE commit, then actual bind_dec and harness exception/optional snapshot restore/graph reinsertion/crosscheck/rethrow control. Preserve insertion original graph/probe input, full new-node/all harness/dom/UF/LNF/caller/native scope, original jungle/alias/set order/sort/physical gaps and counterexamples/corrections. D1/D2 and repair/caller correctness follow. No new runtime layers.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'LNF_REHANG_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Whole normal private rehang source/domain binding differs')
    print('Frozen whole rehang suffix/parameters and41 preceding bindings passed;42 roots matched;whole private normal field clause proved, snapshot/D3 partial')


if __name__ == '__main__':
    main()
