"""Bind ordered Tree methods and the original deletion selector storage bridge.

This finite dependency does not close the whole deletion loop, caller domain,
or the original selector's refuted D2 correctness statement.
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
import source_dfs_active_storage_binding as preceding

MODULES = ['SourceDfsOrderedTreePrimitives', 'SourceDfsOrderedTreeRuns',
           'SourceDfsDeletionSelectorReads', 'SourceDfsDeletionSelectorStorage',
           'SourceDfsDeletionSelectorOuter']

FIRST = '''
def add_edge_first(self, x, y, delay_redepth=False):
    if self.pred[y] != self.virtual_root:
        raise ValueError
    if x == self.virtual_root:
        self.root_succ.insert(0, y)
        self.succ[x].remove(y)
        self.succ[x].insert(0, y)
        return
    self.succ[self.virtual_root].remove(y)
    self.succ[x].insert(0, y)
    self.pred[y] = x
    if self.use_depth and not delay_redepth:
        self.level[y] = self.level[x] + 1
        self.redepthSubTree(y)
    if self.check_validity:
        self.checkTreeValid()
'''
AFTER = '''
def add_edge_after(self, x, y, v, delay_redepth=False):
    if self.pred[y] != self.virtual_root:
        raise ValueError
    if x == self.virtual_root:
        self.root_succ.insert(self.root_succ.index(v) + 1, y)
        self.succ[x].remove(y)
        self.succ[x].insert(self.succ[x].index(v) + 1, y)
        return
    self.succ[self.virtual_root].remove(y)
    self.succ[x].insert(self.succ[x].index(v) + 1, y)
    self.pred[y] = x
    if self.use_depth and not delay_redepth:
        self.level[y] = self.level[x] + 1
        self.redepthSubTree(y)
    if self.check_validity:
        self.checkTreeValid()
'''
LOCATE = '''
def locateNextTrigger(trigger, r):
    earlyVisitCache = {}
    def localEarliestVisitTime(p):
        return max(dfs_int[p][0] + 1,
                   max((dfs_int[v][1] for v in
                        (dfs_tree.succ[p] if p != dfs_tree.virtual_root else dfs_tree.root_succ)
                        if dfs_int[v][0] <= dfs_int[y if trigger is None else trigger][0]),
                       default=dfs_int[p][0]) + 1)
    def earliestVisitTimePotPar(u):
        return min(((localEarliestVisitTime(p), p)
                    for p in (dfs_tree.virtual_root, *pred[u]) if not p in vc),
                   default=(None, None))
    ev, p, _, trigger = min(filter(lambda v: not v[0] is None,
        ((*earliestVisitTimePotPar(v), dfs_int[v][0], v) for v in vc)))
    v = dfs_revint[ev - 1]
    dfs_tree.remove_edge(dfs_tree.pred[trigger], trigger)
    if v == p:
        dfs_tree.add_edge_first(p, trigger)
    else:
        dfs_tree.add_edge_after(p, trigger, v)
    r = dfs_tree.lca(x if r is None else r, p)
    return trigger, r
'''


def products():
    previous = (FORMAL / 'DFS_ACTIVE_STORAGE_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous complete insertion/history binding differs')
    parsed = {}
    for path, expected in dict(FROZEN, **CALLERS).items():
        data = (REPO / path).read_bytes()
        require(hashlib.sha256(data).hexdigest() == expected, 'Frozen source changed: ' + path)
        parsed[path] = ast.parse(data, filename=path)
    functions = {n.name: n for n in parsed['dfs.py'].body if isinstance(n, ast.FunctionDef)}
    deletion = functions['do_dec_remove_edge_dfs']
    body_binding = json.loads((FORMAL / 'DFS_BODY_SOURCE_BINDING.json').read_text())
    require(digest(deletion) == body_binding['complete_deletion_ast_sha256'], 'WHOLE preserved deletion AST differs')
    tree = next(n for n in parsed['graph.py'].body if isinstance(n, ast.ClassDef) and n.name == 'Tree')
    methods = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    locate = deletion.body[3]
    anchors = {'whole_add_edge_first': methods['add_edge_first'],
               'whole_add_edge_after': methods['add_edge_after'], 'whole_locateNextTrigger': locate}
    for name, template in [('whole_add_edge_first', FIRST), ('whole_add_edge_after', AFTER), ('whole_locateNextTrigger', LOCATE)]:
        require(digest(anchors[name]) == digest(ast.parse(template).body[0]), 'Literal whole template differs: ' + name)
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+(\w+)', source, re.M)]
    require(len(roots) == len(set(roots)) == 39, 'Ordered-method/selector storage declaration count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'source_sha256': FROZEN,
        'caller_source_sha256': CALLERS,
        'checked_previous_active_storage_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'preserved_whole_deletion_ast_sha256': digest(deletion),
        'actual_source_anchors': {name: {'lines': [node.lineno, node.end_lineno], 'ast_sha256': digest(node)} for name, node in anchors.items()},
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'ordered_methods': 'Actual parent/root guard; virtual root inserts root_succ, erases succ[root], RE-READS succ[root] and inserts, then RETURNS BEFORE suffix flags. Real branch erases current root child, reads current source child, inserts, writes current parent dictionary, then reads actual default flags False. after uses current first integer index+1 AFTER erase, not stale list position. Successful array/dictionary operations derive type, current constructed field registry derives parent owner; storage/history/entire attribute object derive as outputs.',
        'selector_computation': 'Frozen ORIGINAL literal localEarliestVisitTime/earliestVisitTimePotPar/locateNextTrigger, not a corrected or D2 oracle. Readonly plain integer native data computes nested max/min/default, actual current root/predecessor/vc/children/clock reads, conditional post read and repeated boundary read, duplicate root enumeration, parent membership filtering, tuple pre read before None filter, lexicographic pair/four-tuple integer order. Inner empty uses None,None; outer empty has NO normal candidate. Equal integer records carry no object identity claim. Logical pure computations elide generator/function representation and cannot establish physical/interpreter/exception equivalence.',
        'selector_storage': 'Actual fresh UNUSED empty cache allocation, computed selector result, CURRENT reverse[ev-1] and Tree.pred[trigger], default guarded remove, BOTH actual first/after branches, then actual readonly LCA with previousRoot-or-source argument. SAME produced heaps derive maintained history/storage; no selected candidate, owner/type, final heap/history, output forest or D2 conclusion supplied as a certificate.',
        'source_seed_bridge': 'Both actual literal init_dfs and whole finite normal do_dfs rebuild plus selector/ordered/supported history construct CURRENT next-call SourceOuterMemory from ordinary BEFORE graph/payload/Jungle/env reads. Current graph universe chosen only at that call. Current ownership/type/metadata/interface are outputs; supported history is NOT whole hybrid deletion or selected caller exhaustion.',
        'finite_ordered_method_selector_storage_dependency_closed': True,
        'mutating_tree_deletion_chronological_storage_embedding_complete': False,
        'original_selector_D2_correctness_claimed': False,
        'whole_D3_closed': False,
        'exact_scope': 'Existing finite normal native plain integer keys/children/clocks, integer/None parents, Boolean default Tree flags and readonly helper footprints. Nonnegative insert at0/index+1, no callbacks/subclasses/Bools-as-ints. No new physical runtime layer; tuple/cursor erasure and sort permutation boundaries from preceding rebuild retained. Ordinary valid BEFORE Jungle/payload remains an input, not full D1/D2 correctness.',
        'whole_D3_review': 'DFS_DELETION_STORAGE_REVIEW.md reviews exact paper D3 and whole domain BEFORE further layers. Every-old-object insertion/non-tree deletion guard/frame proofs remain unchanged. Actual delHybridDFS/top-level mutating deletion storage/control is STILL residual: vc/subTree, initial removal/ci/ts/trigger/r, full stack/pending-child/repeated selector/clock/pop/push and while exit. Full caller/predecessor/setdefault/node-LNF/rejection/creation/domain relevance also remains.',
        'next_scope': 'Complete actual finite normal delHybridDFS and top-level mutating deletion chronological storage/control, review WHOLE D3 again. Snapshot_binding NEXT after D3, then D1/D2 and repair/caller. Preserve selector counterexamples/unapplied corrections, all prior proofs/axioms/inputs/checkers/caps/retractions/physical/cost/sort/exception/termination gaps. Both papers incomplete, Goal active; whole statuses advance only ENTIRE proof and review.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'DFS_DELETION_STORAGE_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Ordered-method/selector storage/source/scope binding differs')
    print('Whole frozen ordered Tree methods/original locateNextTrigger matched;27 prior bindings and39 storage roots passed;whole D3/D2/deletion loop remain open')


if __name__ == '__main__':
    main()
