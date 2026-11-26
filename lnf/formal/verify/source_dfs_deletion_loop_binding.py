"""Bind whole normal deletion control/storage and its explicit domain boundary.

Whole caller/native representation/D3/D1-D2 acceptance remains partial.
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
import source_dfs_deletion_storage_binding as preceding

MODULES = ['SourceDfsDeletionEffects', 'SourceDfsDeletionClocks', 'SourceDfsDeletionIterators',
           'SourceDfsDeletionEntry', 'SourceDfsDeletionPush', 'SourceDfsDeletionLoop',
           'SourceDfsDeletionOuterRun', 'SourceDfsDeletionHistoryOuter']

HYBRID = '''
def delHybridDFS(u, ts, trigger, r):
    def child_iter(u0):
        if u0 in vc and u0 != dfs_tree.virtual_root:
            return iter(succ[u0])
        if u0 == dfs_tree.virtual_root:
            return iter(dfs_tree.root_succ)
        return iter(dfs_tree.succ[u0])
    def child_candidates(u0):
        if u0 == dfs_tree.virtual_root:
            return (dfs_revint[w] for w in dfs_revint if w == dfs_int[dfs_revint[w]][0])
        return iter(succ[u0])
    stack = [{'u': u, 'iter': None, 'in_vc': False, 'trigger': trigger, 'r': r, 'pending_child': None}]
    while len(stack) != 0:
        f = stack[-1]
        u = f['u']
        if f['iter'] is None:
            visited.add(u)
            if dfs_int[u][0] >= ci[0] or u in vc:
                dfs_int[u][0] = ts
                dfs_revint[ts] = u
                ts += 1
            f['in_vc'] = u in vc
            if f['in_vc']:
                vc.remove(u)
                for x in dfs_tree.succ[u]:
                    dfs_tree.remove_edge(u, x)
                f['iter'] = child_candidates(u)
            else:
                f['iter'] = child_iter(u)
        if f['pending_child'] is not None:
            child = f['pending_child']
            f['pending_child'] = None
            if child == f['trigger']:
                if len(vc) == 0:
                    ci[1] = ts - 1
                else:
                    f['trigger'], f['r'] = locateNextTrigger(child, f['r'])
        try:
            v = next(f['iter'])
        except StopIteration:
            if ci[1] is None or dfs_int[u][1] <= ci[1]:
                dfs_int[u][1] = ts
                dfs_revint[ts] = u
                ts += 1
                ci[0] = ts
            finished_trigger, finished_r = f['trigger'], f['r']
            stack.pop()
            if len(stack) == 0:
                return ts, finished_trigger, finished_r
            parent = stack[-1]
            parent['trigger'], parent['r'] = finished_trigger, finished_r
            parent['pending_child'] = u
            continue
        if f['in_vc']:
            if v in vc and not v in visited:
                dfs_tree.remove_edge(dfs_tree.pred[v], v)
                dfs_tree.add_edge(u, v)
                f['pending_child'] = v
                stack.append({'u': v, 'iter': None, 'in_vc': False, 'trigger': f['trigger'], 'r': f['r'], 'pending_child': None})
        elif range_overlap(dfs_int[v], ci) or v in vc:
            f['pending_child'] = v
            stack.append({'u': v, 'iter': None, 'in_vc': False, 'trigger': f['trigger'], 'r': f['r'], 'pending_child': None})
    return ts, trigger, r
'''
SUBTREE = '''
def subTree(self, x):
    visit, subtree = [x], set()
    while len(visit) != 0:
        x = visit.pop()
        subtree.add(x)
        visit.extend(self.succ[x])
    return subtree
'''
OUTER = '''
if dfs_tree.pred[y] != x:
    return
trigger, r = None, None
dfs_tree.remove_edge(x, y)
vc = dfs_tree.subTree(y)
ci = [dfs_int[y][0], None]
ts = ci[0]
trigger, r = locateNextTrigger(trigger, r)
while len(vc) != 0:
    ts, trigger, r = delHybridDFS(r, ts, trigger, r)
'''


def products():
    previous = (FORMAL / 'DFS_DELETION_STORAGE_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous ordered-method/original selector binding differs')
    parsed = {}
    for path, expected in dict(FROZEN, **CALLERS).items():
        data = (REPO / path).read_bytes()
        require(hashlib.sha256(data).hexdigest() == expected, 'Frozen source changed: ' + path)
        parsed[path] = ast.parse(data, filename=path)
    functions = {n.name: n for n in parsed['dfs.py'].body if isinstance(n, ast.FunctionDef)}
    deletion = functions['do_dec_remove_edge_dfs']
    body_binding = json.loads((FORMAL / 'DFS_BODY_SOURCE_BINDING.json').read_text())
    require(digest(deletion) == body_binding['complete_deletion_ast_sha256'], 'WHOLE frozen deletion AST differs')
    hybrid = deletion.body[2]
    require(digest(hybrid) == digest(ast.parse(HYBRID).body[0]), 'WHOLE literal delHybridDFS template differs')
    tree = next(n for n in parsed['graph.py'].body if isinstance(n, ast.ClassDef) and n.name == 'Tree')
    subtree = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == 'subTree')
    require(digest(subtree) == digest(ast.parse(SUBTREE).body[0]), 'WHOLE literal subTree template differs')
    outer = ast.Module(body=deletion.body[4:], type_ignores=[])
    require(digest(outer) == digest(ast.parse(OUTER)), 'WHOLE top-level deletion guard/effects/while template differs')
    require(digest(functions['range_overlap']) == digest(ast.parse(
        'def range_overlap(r1, r2): return (r2[1] is None or r1[0] <= r2[1]) and r2[0] <= r1[1]').body[0]),
        'Literal range_overlap short-circuit template differs')
    anchors = {'whole_delHybridDFS': hybrid, 'whole_subTree': subtree,
               'whole_original_selector': deletion.body[3], 'unused_recursive_definition': deletion.body[1],
               'literal_visited_allocation': deletion.body[0], 'actual_parent_guard': deletion.body[4],
               'actual_outer_while': deletion.body[-1], 'literal_range_overlap': functions['range_overlap']}
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+(\w+)', source, re.M)]
    require(len(roots) == len(set(roots)) == 71, 'Finite normal deletion declaration count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'source_sha256': FROZEN,
        'caller_source_sha256': CALLERS,
        'checked_previous_deletion_storage_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'whole_deletion_ast_sha256': digest(deletion), 'whole_outer_tail_ast_sha256': digest(outer),
        'actual_source_anchors': {name: {'lines': [node.lineno, node.end_lineno], 'ast_sha256': digest(node)} for name, node in anchors.items()},
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'actual_owner_transport': 'Private frame owners derive from SAME actual six-field allocation and stack startup/push. Primitive histories transport old owners using live-before storage and successful fresh allocations. Each body uses reachable ghost stack addresses following SAME push/pop, actual last-element/header reads, and produced effects. No per-point future frame owner/storage/metadata or compiled deletion history input.',
        'entry_and_pending': 'Actual iter-is-None guard, visited add, short-circuit pre>=ci-low OR vc membership, optional pre/reverse/time; current membership capture/in_vc write; actual vc.remove, captured LIVE succ array cursor/remove loop (retains shrink-and-skip), child_candidates versus child_iter and actual iter store. Pending child None/non-None, clear BEFORE trigger compare, unequal skip, vc-empty ci-high=ts-1, or computed original selector and trigger-THEN-r tuple stores on produced heap.',
        'iterators': 'Native list/set cursor follows existing logical source/position array erasure. Actual child_iter/child_candidates/root branches computed from current fields and membership. Root reverse generator scans current dictionary key order, reads reverse[key], tests current interval pre, and re-reads yielded reverse[key]; skips and exhaustion retain cursor progress. This is a normal logical iteration footprint/erasure and readonly-data overapproximation, NOT exact physical iterator invalidation/GC/layout/exception equivalence. Full required native representation/domain correspondence remains residual.',
        'all_tails_and_control': 'Native next/StopIteration. Graph candidate checks vc then visited; absent skips visited read. Actual current parent/remove/default add before pending store and fresh child frame. Tree candidate actual short-circuit overlap OR membership. Post guard ci-high None OR current post<=high, post/reverse/time/ci-low; capture finished trigger/r BEFORE pop; actual stack-empty early return or current parent trigger-THEN-r-THEN-pending-child writes/continue. Full body, all finite while steps, observed exit and fallback return compose SAME heaps and derive history/storage as outputs.',
        'outer_and_subtree': 'Literal visited allocation and actual parent non-tree guard; unused recursive helper is a definition, not called by current source. Actual default first remove then subTree visit/pop/native set add/current succ/extend and return allocation (no desired subtree certificate); ci RHS current target pre, fresh ci[pre,None], ts read from ci, first original selector, exact outer vc-length guard and repeated delHybridDFS(r,ts,trigger,r) actual output transport. Both early return and active deletion derive storage; independently non-tree BEFORE read excludes active branch and frames EVERY old object. Normal active nodes/labels are integers; a None node would be outside the stated normal domain, not a newly asserted successful run.',
        'source_seed_bridge': 'Both actual init_dfs and whole finite normal do_dfs rebuild plus complete-deletion/supported history derive current SourceOuterMemory from ordinary BEFORE graph/payload/Jungle/env reads, graph universe chosen only at next call. Insertion/private/restore/selector/graph/node/clock prior histories remain supported; supported chunks are NOT exhaustive concrete caller binding.',
        'complete_finite_normal_delHybridDFS_top_level_storage_projection_proved': True,
        'mutating_tree_deletion_chronological_storage_embedding_complete': False,
        'full_selected_caller_history_exhaustiveness_complete': False,
        'whole_required_source_representation_domain_accepted': False,
        'original_selector_D2_correctness_claimed': False,
        'whole_D3_closed': False,
        'whole_D3_review': 'DFS_DELETION_LOOP_REVIEW.md reviews exact WHOLE D3 before further layers. Complete finite normal deletion logical control/storage dependency closed; every required selected caller/predecessor/setdefault/node-LNF/rejection/creation path and native cursor/private stack/representation/data domain acceptance remains. Ordinary valid BEFORE payload/Jungle is not full D1/D2. No unchanged-after, desired final forest/adoption/oracle/idempotence premise.',
        'next_scope': 'Next concrete caller snapshot/restore binding, as a direct reachable-domain prerequisite for D3 and the next snapshot_binding obligation: exact copied contents/iteration/identities/aliases/all rejection directions/new graph-node rollback. No physical layer before a finite necessary claim dependency is reviewed. Then D1/D2 and repair/caller. Prior proofs/axioms/source/counterexamples/unapplied selector corrections/retractions/checkers/caps/physical/cost/sort/exception/termination gaps preserved. Whole statuses advance only ENTIRE proof/review; both papers incomplete; Goal active, reducible first.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'DFS_DELETION_LOOP_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Whole finite normal deletion/storage/domain binding differs')
    print('Whole frozen delHybridDFS/subTree/top-level deletion/range_overlap templates matched;28 prior bindings and71 roots passed;caller/domain/whole D3 remain partial')


if __name__ == '__main__':
    main()
