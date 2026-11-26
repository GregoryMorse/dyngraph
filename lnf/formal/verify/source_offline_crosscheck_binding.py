"""Bind mutable offline oracle and actual deletion crosscheck replay prefix."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_lnf_owner_binding as preceding

MODULES = ['SourceOfflinePrivateMemory', 'SourceOfflineDsuConstructor',
           'SourceOfflineDsuOperations', 'SourceOfflineTarjanLoop',
           'SourceOfflineTarjanRun', 'SourceCrosscheckDeletionReplay']

DSU_TEMPLATES = {
    '__init__': '''
def __init__(self, items=None):
    self.djs_forest = dict()
    if not items is None:
        for x in items: self.djs_forest[x] = DisjointSet.DisjointSetItem(x)
''',
    'find': '''
def find(self, item):
    return DisjointSet._find_internal(self.djs_forest[item]).value
''',
    '_find_internal': '''
def _find_internal(item):
    root = item
    while root.parent != root: root = root.parent
    while item.parent != root:
        parent = item.parent
        item.parent = root
        item = parent
    return root
''',
    'union': '''
def union(self, set1, set2, ordered=False):
    return DisjointSet._union_internal(self.djs_forest[set1], self.djs_forest[set2], ordered)
''',
    '_union_internal': '''
def _union_internal(set1, set2, ordered):
    root1 = DisjointSet._find_internal(set1)
    root2 = DisjointSet._find_internal(set2)
    if root1 == root2: return
    if not ordered and root1.rank < root2.rank: root1, root2 = root2, root1
    root2.parent = root1
    if root1.rank == root2.rank: root1.rank += 1
''',
    'DisjointSetItem.__init__': '''
def __init__(self, x):
    self.value = x
    self.parent = self
    self.rank = 0
'''
}
OFFLINE_TEMPLATE = '''
def do_tarjan_is_reducible(pred, dfs_tree, dfs_int, dfs_revint):
    lp = graph.DisjointSet(pred.keys())
    for widx in reversed(dfs_revint):
        w = dfs_revint[widx]
        if w == 0 or dfs_int[w][1] == widx: continue
        p = set()
        worklist = {lp.find(v) for v in pred[w] if dfs.do_isBackEdge(dfs_tree, dfs_int, v, w)}
        if w in worklist: worklist.remove(w)
        while len(worklist) != 0:
            x = worklist.pop()
            p.add(x)
            for y in pred[x]:
                if y == x or dfs.do_isBackEdge(dfs_tree, dfs_int, y, x): continue
                yprime = lp.find(y)
                if not dfs.do_isAncestor(dfs_int, w, yprime): return False
                if not yprime in p and yprime != w: worklist.add(yprime)
        for x in p: lp.union(w, x, True)
    return True
'''
CROSSCHECK_TEMPLATE = '''
def _crosscheck_rejected_rem(succ, pred, d, a, b):
    snap = snapshot_dfs(d[0], d[1], d[2])
    succ[a].remove(b)
    pred[b].remove(a)
    dfs.do_dec_remove_edge_dfs(succ, pred, d[0], d[1], d[2], a, b)
    verdict = do_tarjan_is_reducible(pred, d[0], d[1], d[2])
    restore_dfs(snap, d[0], d[1], d[2])
    succ[a].add(b)
    pred[b].add(a)
    if verdict:
        raise ValueError("deletion rejection FALSE POSITIVE", a, b, {x: sorted(y) for x, y in succ.items()})
'''


def products():
    previous = (FORMAL / 'LNF_OWNER_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous callback/owner/rollback binding differs')
    source_paths = ['graph.py', 'lnf/lnf_offline.py', 'lnf/lnf_verify.py']
    sources = {p: (REPO / p).read_bytes() for p in source_paths}
    graph = ast.parse(sources['graph.py'], filename='graph.py')
    dsu = next(n for n in graph.body if isinstance(n, ast.ClassDef) and n.name == 'DisjointSet')
    methods = {n.name: n for n in dsu.body if isinstance(n, ast.FunctionDef)}
    item = next(n for n in dsu.body if isinstance(n, ast.ClassDef) and n.name == 'DisjointSetItem')
    methods['DisjointSetItem.__init__'] = next(n for n in item.body if isinstance(n, ast.FunctionDef) and n.name == '__init__')
    for name, template in DSU_TEMPLATES.items():
        require(digest(methods[name]) == digest(ast.parse(template).body[0]), 'Actual DSU method differs: ' + name)
    offline = ast.parse(sources['lnf/lnf_offline.py'], filename='lnf/lnf_offline.py')
    oracle = next(n for n in offline.body if isinstance(n, ast.FunctionDef) and n.name == 'do_tarjan_is_reducible')
    require(digest(oracle) == digest(ast.parse(OFFLINE_TEMPLATE).body[0]), 'Whole actual mutable offline oracle differs')
    driver = ast.parse(sources['lnf/lnf_verify.py'], filename='lnf/lnf_verify.py')
    crosscheck = next(n for n in driver.body if isinstance(n, ast.FunctionDef) and n.name == '_crosscheck_rejected_rem')
    require(digest(crosscheck) == digest(ast.parse(CROSSCHECK_TEMPLATE).body[0]), 'Whole enabled deletion crosscheck differs')
    flags = [n for n in driver.body if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'REJECTION_CROSSCHECK' for t in n.targets)]
    require(len(flags) == 1 and isinstance(flags[0].value, ast.Constant) and flags[0].value.value is True,
            'Actual crosscheck enable flag differs')
    require(any(isinstance(n, ast.ImportFrom) and n.module == 'lnf_offline' and any(a.name == '*' for a in n.names)
                for n in driver.body), 'Actual offline import differs')
    for module in ['graph', 'dfs']:
        require(any(isinstance(n, ast.Import) and any(a.name == module and a.asname is None for a in n.names)
                    for n in offline.body), 'Actual offline module import differs: ' + module)
    roots = []
    for name in MODULES:
        text = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', text, re.M)]
    require(len(roots) == len(set(roots)) == 66, 'Offline/crosscheck root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'checked_previous_owner_binding_sha256': hashlib.sha256(previous).hexdigest(), 'preceding_binding_count': 44,
        'frozen_sources': {p: hashlib.sha256(b).hexdigest() for p, b in sources.items()},
        'dsu_method_templates': DSU_TEMPLATES,
        'dsu_method_ast_sha256': {n: digest(methods[n]) for n in DSU_TEMPLATES},
        'whole_offline_template': OFFLINE_TEMPLATE, 'whole_offline_ast_sha256': digest(oracle),
        'whole_crosscheck_template': CROSSCHECK_TEMPLATE, 'whole_crosscheck_ast_sha256': digest(crosscheck),
        'REJECTION_CROSSCHECK': True,
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'necessary_finite_dependency': 'Enabled deletion crosscheck calls the actual mutable offline oracle between full DFS replay and restore. A readonly oracle assumption would omit constructor/find parent writes/union writes. This finite union-find source proof is necessary for saved-payload/graph/restore metadata protection in red:inline:snapshot_binding; no allocator/ABI/GC/GIL/compiler layer is added.',
        'actual_private_memory': 'Start at ordinary oracle-entry StorageLive, with old objects and owners identical and new-reference closure vacuous. Actual fresh instance/dict/item allocations and value/parent/rank writes derive original freshness and reference closure. Current forest/item/parent reads derive fresh targets, so actual two-loop path compression and ordered=True unions preserve ALL oracle-entry objects and owner metadata. No future private region, readonly/after object/interface/owner certificate.',
        'source_chronology': 'Item RHS constructor precedes receiver forest read and dictionary write. Both union wrapper operands are looked up before find1; find2 uses current state and original item2; root identity test follows both finds. ordered=True short-circuits swap/rank-less guard; parent write precedes rank comparison and optional increment. Repeated parent reads are explicit. The increment reread is on the identical readonly heap as rank equality; logical operation erasure does not claim physical read count.',
        'whole_offline_verdict': 'Read actual pred keys, construct DSU, read current reverse dictionary order and reverse it. Every skip guard short-circuits node0; current interval exit test, private p/work allocations, backedge filtered mutable finds/native adds, conditional remove(head), len/pop/body.add, current pred scan, self/backedge short circuits, mutable find, ancestry immediate False, membership-first enqueue, complete ordered union list and outer True return are included. False preserves actual partial private effects. No accepted verdict/union-find mathematical correctness/termination or desired after frame is assumed.',
        'crosscheck_prefix_original_data': 'Actual capture BEFORE paired graph remove -> complete deletion DFS replay -> SAME mutable offline verdict -> restore -> paired readd derives original all-six-field DFS data, same Tree object, both graph dictionary object identities/key order/references and every original graph-owned set membership for EITHER verdict. Actual capture/graph edits/probe/oracle produce current saved contents/storage/metadata used by restore. No idempotence or erased crosscheck.',
        'domain': 'Finite successful normal logical plain integer/native dict/set/list and ordinary DS instance-attribute domain, original before CallerGraphStorage/DFS reads. Existing dictionary enumeration and native set iteration/pop erasure permits actual native ordering/selection and no extra physical correspondence is asserted. DS constructor here is items=pred.keys(), never None; union here is ordered=True, so unused unordered swap paths are not claimed. Physical descriptors/overloads/import/runtime ABI/GC/exception machinery/totality are outside this logical domain, retained as residual gaps.',
        'actual_mutable_offline_all_old_object_owner_saved_graph_frames_proved': True,
        'actual_enabled_crosscheck_capture_remove_probe_oracle_restore_readd_original_data_proved': True,
        'offline_mathematical_verdict_correctness_proved': False,
        'false_positive_diagnostic_raise_and_harness_return_complete': False,
        'original_LNF_nonalias_init_and_probe_restore_binding_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'OFFLINE_CROSSCHECK_REVIEW.md reviews exact whole snapshot/D3 scopes and named clauses. Whole status/review partial, both papers incomplete, persistent Goal active, reducible first.',
        'next_scope': 'Actual enabled deletion crosscheck verdict branch: normal None/False harness return versus false-positive diagnostic comprehension/sort/raise, compose with prior actual binder rollback. Derive original LNF init/nonalias/probe/restore field protection and source tuple operand provenance. All insertion/new-node/other harness/dom/UF/LNF/native/physical/bitwise alias/set order/UF fallback/sort/existence/termination/correctness/D1/D2/general repair/cost clauses retained; no further runtime layer.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'OFFLINE_CROSSCHECK_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Mutable offline/crosscheck source/domain binding differs')
    print('Frozen DSU/offline/whole enabled crosscheck templates and44 prior bindings passed;66 roots matched;normal prefix data clauses proved, whole scopes partial')


if __name__ == '__main__':
    main()
