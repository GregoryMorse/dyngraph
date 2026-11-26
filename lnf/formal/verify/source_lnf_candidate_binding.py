"""Bind actual native seed/candidate field frames and explicit sort-order boundary."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_lnf_collapse_binding as preceding

MODULES = ['SourceLnfCandidateGuards', 'SourceLnfCandidateSeeds', 'SourceLnfCandidateAttempt',
           'SourceLnfCandidateOrder', 'SourceLnfCandidatePhase']
CANDIDATE_TEMPLATE = '''
for m in sorted(set(moved) | affected, key=lambda v2: dfs_int[v2][0], reverse=True):
    b = {find_loop_head(z, m) for z in pred[m] if z != m and dfs.do_isBackEdge(dfs_tree, dfs_int, z, m) and (eff(z) == 0 or dfs.do_isAncestor(dfs_int, m, find_loop_head(z, m)))}
    b = {z for z in b if eff(z) != m and z != m}
    if len(b) != 0 and collapse(m, b) is None: return None
'''
ROOT_SEEDS_TEMPLATE = '''
b = {find_loop_head(z, h2) for z in pred[h2] if z != h2 and dfs.do_isBackEdge(dfs_tree, dfs_int, z, h2) and (eff(z) == 0 or dfs.do_isAncestor(dfs_int, h2, find_loop_head(z, h2)))}
b = {z for z in b if eff(z) != h2}
if len(b) != 0 and collapse(h2, b) is None: return None
'''


def products():
    previous = (FORMAL / 'LNF_COLLAPSE_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous complete native helper/collapse binding differs')
    source = (REPO / 'lnf/lnf_red.py').read_bytes()
    source_sha = hashlib.sha256(source).hexdigest()
    require(source_sha == '23176d5146f29e143b5b9e214bbd7cd498312e4f95977b88c9b4688019fd6f2f', 'Frozen LNF source differs')
    parsed = ast.parse(source, filename='lnf/lnf_red.py')
    repair = next(n for n in parsed.body if isinstance(n, ast.FunctionDef) and n.name == '_rehang_repair')
    candidate = repair.body[6]
    require(digest(candidate) == digest(ast.parse(CANDIDATE_TEMPLATE).body[0]), 'Entire first candidate/sort/seed/filter/call/reject AST differs')
    roots_loop = repair.body[9]
    require(isinstance(roots_loop, ast.For) and isinstance(roots_loop.body[1], ast.While), 'Actual root loop shape differs')
    root_seeds = ast.Module(body=roots_loop.body[1].body[1:4], type_ignores=[])
    require(digest(root_seeds) == digest(ast.parse(ROOT_SEEDS_TEMPLATE)), 'Root seed/filter/attempt asymmetry differs')
    roots = []
    for name in MODULES:
        text = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', text, re.M)]
    require(len(roots) == len(set(roots)) == 26, 'Native candidate root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'checked_previous_collapse_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'preceding_binding_count': 40,
        'frozen_LNF_source': {'path': 'lnf/lnf_red.py', 'sha256': source_sha},
        'whole_rehang_repair_ast_sha256': digest(repair),
        'whole_candidate_template': CANDIDATE_TEMPLATE, 'whole_candidate_ast_sha256': digest(candidate),
        'root_seed_template': ROOT_SEEDS_TEMPLATE, 'root_seed_ast_sha256': digest(root_seeds),
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'exact_seed_guards': 'Actual self exclusion and back-edge filter short circuit; eff(z)==0 skips find/ancestor filter; otherwise actual find and ancestor decide inclusion. Included value expression repeats find_loop_head, retaining both source calls. Second comprehension reads eff FIRST and excludes node==head only in candidate mode; root mode omits that extra test exactly as source. Current pred[head] receiver and native integer set enumeration feed fresh first set, then current first-set re-enumeration feeds fresh filtered set. Native adds produce all intermediate heap states.',
        'attempt_control': 'Actual filtered len read: empty skips collapse; nonempty invokes same captured collapse token/operands. None returns immediately with all actual produced private state; body-reference return continues with produced state. No correct seeds/body/accepted repair/oracle/classification/idempotence certificate assumed.',
        'candidate_setup': 'Actual native set(moved) copy then separate union with current affected set, both read with ordinary native uniqueness and any allowed union permutation. Union contents computed from actual values by integer dedup. Readonly dfs_int[node][0] key calls then fresh list allocation. Source order and operands retained; no maintained receiver mutation.',
        'sort_boundary': 'Reuse existing rebuild storage overapproximation: readonly actual key reads and ANY sorted output permutation. Original-object preservation holds for every such order, so no wanted decreasing/stable order premise is required for this field clause. Decreasing/stable/native sorting correspondence, full program acceptance and algorithmic result correctness remain explicit residuals; this is not a proof of the exact physical sort sequence.',
        'sorted_list_replay': 'Fresh sorted-list array type and role62 derive from actual allocation. A one-cell logical origin is computed from that produced array; owner-role separation derives original overlay receiver absence in that origin. The SAME native candidate protect induction carries this array frame through every attempt and tail, proving its exact contents unchanged rather than assuming immutable future iteration state. The phase theorem identifies the actual sort allocation and its unchanged final array. Physical iterator implementation remains separate.',
        'whole_first_loop': 'Actual returned array enumeration and entire first candidate loop, with each seed build and successful collapse state threaded into next candidate; rejection terminates immediately. Original set targets freshness derived from allocations and produced prior frame, independent of role reuse. Actual initializer/affected/clearing -> union/sort/first-loop composition now preserves EVERY original object, with explicit LNF counts/header/types and six-field DFS data. Old graph payloads and arbitrary aliases follow from all-object frame. No interposed candidate operation erased.',
        'domain': 'Finite successful normal logical plain integer-key/native-container source domain, existing lexical function/tuple/native enumeration erasure, ordinary before StorageLive/readable argument fields and earlier source-produced overlay memory/frame. Library union/copy/pop/sort logical boundaries remain separate from physical execution/iterator/callback/exception acceptance. No termination/existence/full domain/source exhaustiveness or mathematical repair/body/ordering correctness claimed.',
        'actual_two_seed_comprehensions_and_attempt_control_field_frames_proved': True,
        'actual_first_candidate_phase_original_fields_proved_in_sort_storage_overapproximation': True,
        'root_seed_filter_asymmetry_preserved': True,
        'fresh_sorted_list_payload_preserved_through_every_candidate_attempt': True,
        'decreasing_stable_native_sort_correspondence_proved': False,
        'complete_parent_root_seen_demotion_native_frames': False,
        'whole_rehang_private_global_field_frame_proved': False,
        'whole_callback_exception_rejection_crosscheck_rethrow_control_proved': False,
        'actual_insertion_graph_edit_to_probe_input_domain_complete': False,
        'whole_new_node_DFS_LNF_UF_rejection_rollback_proved': False,
        'UF_fallback_rebuild_exact_original_jungle_proved': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'LNF_CANDIDATE_REVIEW.md reviews entire exact snapshot/D3 scopes. Named seed/first-candidate original-field clause closed, with honest sort/domain boundary. Whole statuses/review remain partial until entire scopes proved/reviewed, both papers incomplete, Goal active, reducible first.',
        'next_scope': 'Actual parent set comprehension/moved/None differences, seen_heads allocation/membership/while walk, root seed/attempt/parent-read chronology, committed new_heads and affected demotion native results. Compose whole _rehang_repair original-field/return frame, then deletion rejection/precommit/optional restore/graph reinsertion/crosscheck/rethrow. Remaining insertion original graph/probe input, full new-node/all harness/dom/UF/LNF/native/caller scopes and original jungle/alias/sort gaps retained; D1/D2 and repair/caller follow. No new low-level runtime layer.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'LNF_CANDIDATE_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Native candidate source/domain binding differs')
    print('Frozen whole candidate/root-seed templates and40 preceding bindings passed;26 roots matched;sort and whole scopes remain partial')


if __name__ == '__main__':
    main()
