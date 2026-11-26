"""Bind literal Tree edges and complete DFS node clock/range provenance.

This is source semantics in the explicit native/default domain, not full DFS
configuration/caller correctness, snapshot equality or physical refinement.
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
import source_dfs_node_binding as preceding

MODULES = ['SourceDfsTreeEdgeHistory', 'SourceDfsAddNodeRun', 'SourceDfsRemoveNodeLoop',
           'SourceDfsRemoveNodeRun', 'SourceDfsBackendMethodHistory', 'SourceDfsBackendMethodOuter']
TEMPLATES = {
    'Tree.add_edge': '''def add_edge(self, x, y, delay_redepth=False):
  if self.pred[y] != self.virtual_root: raise ValueError
  if x == self.virtual_root:
    self.root_succ.append(y)
    return
  self.succ[self.virtual_root].remove(y)
  self.succ[x].append(y); self.pred[y] = x
  if self.use_depth and not delay_redepth: self.level[y] = self.level[x] + 1; self.redepthSubTree(y)
  if self.check_validity: self.checkTreeValid()
''',
    'Tree.remove_edge': '''def remove_edge(self, x, y, delay_redepth=False):
  if not y in self.succ[x]: raise ValueError
  if x == self.virtual_root:
    if y in self.root_succ: self.root_succ.remove(y)
  else: self.succ[self.virtual_root].append(y); self.succ[x].remove(y); self.pred[y] = self.virtual_root
  if self.use_depth and not delay_redepth: self.level[y] = self.level[self.virtual_root] + 1; self.redepthSubTree(y)
  if self.check_validity: self.checkTreeValid()
''',
    'dfs.add_node_dfs': '''def add_node_dfs(dfs_tree, dfs_int, dfs_revint, n):
  dfs_tree.add_node(n)
  dfs_tree.add_edge(dfs_tree.virtual_root, n)
  l = dfs_int[dfs_tree.virtual_root][1]
  dfs_int[n] = [l, l + 1]; dfs_revint[l] = dfs_revint[l + 1] = n
  dfs_int[dfs_tree.virtual_root][1] += 2; dfs_revint[dfs_int[dfs_tree.virtual_root][1]] = dfs_tree.virtual_root
''',
    'dfs.remove_node_dfs': '''def remove_node_dfs(dfs_tree, dfs_int, dfs_revint, n):
  dfs_tree.remove_edge(dfs_tree.virtual_root, n)
  dfs_tree.remove_node(n)
  for i in range(dfs_int[n][1]+1, dfs_int[dfs_tree.virtual_root][1]+1):
    if dfs_int[dfs_revint[i]][0] == i: dfs_int[dfs_revint[i]][0] -= 2
    else: dfs_int[dfs_revint[i]][1] -= 2
    dfs_revint[i-2] = dfs_revint[i]
  del dfs_revint[dfs_int[dfs_tree.virtual_root][1]+1]; del dfs_revint[dfs_int[dfs_tree.virtual_root][1]+2]
  del dfs_int[n]
'''
}


def body_hash(function):
    return digest(ast.Module(body=function.body, type_ignores=[]))


def products():
    previous = (FORMAL / 'DFS_NODE_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous Tree node-method/domain binding differs')
    parsed = {}
    for path, sha in FROZEN.items():
        data = (REPO / path).read_bytes()
        require(hashlib.sha256(data).hexdigest() == sha, 'Frozen source changed: ' + path)
        parsed[path] = ast.parse(data, filename=path)
    tree = next(n for n in parsed['graph.py'].body if isinstance(n, ast.ClassDef) and n.name == 'Tree')
    methods = {'Tree.' + n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    methods.update({'dfs.' + n.name: n for n in parsed['dfs.py'].body if isinstance(n, ast.FunctionDef)})
    bindings = {}
    for name, template in TEMPLATES.items():
        actual = methods[name]
        expected = ast.parse(template).body[0]
        require(body_hash(actual) == body_hash(expected), 'Whole literal ' + name + ' body differs')
        require([n.arg for n in actual.args.args] == [n.arg for n in expected.args.args]
                and [digest(n) for n in actual.args.defaults] == [digest(n) for n in expected.args.defaults], 'Actual method arguments/defaults differ')
        bindings[name] = {'lines': [actual.lineno, actual.end_lineno], 'function_ast_sha256': digest(actual),
                          'body_ast_sha256': body_hash(actual),
                          'statement_ast_sha256': [digest(n) for n in actual.body]}
    add_edge = methods['Tree.add_edge']
    require(isinstance(add_edge.body[1], ast.If) and isinstance(add_edge.body[1].body[-1], ast.Return), 'Virtual insertion early return differs')
    add_node = methods['dfs.add_node_dfs']
    reverse_chain = add_node.body[4]
    require(isinstance(reverse_chain, ast.Assign) and len(reverse_chain.targets) == 2,
            'Actual chained reverse assignment differs')
    remove_node = methods['dfs.remove_node_dfs']
    loop = remove_node.body[2]
    require(isinstance(loop, ast.For) and isinstance(loop.iter, ast.Call) and isinstance(loop.iter.func, ast.Name)
            and loop.iter.func.id == 'range' and len(loop.iter.args) == 2, 'Actual captured range bounds differ')
    require(isinstance(loop.body[0], ast.If) and isinstance(loop.body[0].body[0], ast.AugAssign)
            and isinstance(loop.body[0].orelse[0], ast.AugAssign), 'Actual preorder/postorder augmented branches differ')
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + n for n in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+(\w+)', source, re.M)]
    require(len(roots) == len(set(roots)), 'Duplicate new root')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'source_sha256': FROZEN,
        'checked_previous_node_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'literal_templates': TEMPLATES, 'actual_function_bindings': bindings,
        'add_reverse_chain_ast_sha256': digest(reverse_chain),
        'remove_range_ast_sha256': digest(loop.iter), 'remove_range_body_ast_sha256': digest(loop),
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'Tree_edges': 'treeAddCore_maintainedHistory/treeRemoveCore_maintainedHistory derive every guarded core branch: virtual add root_succ append, real root child remove/source child append/parent store; virtual remove membership skip/erase, real root append/source erase/parent store. SourceDefaultTreeAddEdgeRun retains VIRTUAL EARLY RETURN before depth/check suffix; real branch reads actual default false guards. SourceDefaultTreeRemoveEdgeRun retains default guards after BOTH virtual/real core paths. delay_redepth is not read when actual use_depth=False short-circuits. Parent receiver owner follows from actual current field registry, type from successful actual write. No precompiled history/owner/type/after certificate.',
        'add_node_dfs': 'SourceAddNodeDfsRun has actual Tree.add_node and virtual Tree.add_edge calls, then current root interval slot1 read supplying l. It creates fresh [l,l+1] and stores interval pointer, then chains reverse[l]=n followed by reverse[l+1]=n. +=2 re-reads actual current root interval and slot before storing oldEnd+2. Final reverse assignment evaluates actual root RHS before LHS current root lookup/slot read and writes at THAT produced final stamp. No fabricated expected clock or correct-after slot/payload is an input. sourceAddNodeDfs_history derives the whole chronological primitive history and receiver/clock roles from source operations.',
        'remove_range': 'SourceRemoveNodeClockStep retains actual reverse[i]/interval/preorder read and equality guard. Both +=/−= style augmented LHS re-read current reverse/interval/slot; selected slot stores actual old stamp−2. Reverse[i−2] gets the actual RHS value read AFTER slot mutation. SourceRemoveNodeRangeLoop captures actual range stop, increments i by1 and exits only at i>=limit, including initially empty ranges. Every finite normal loop derives SAME-heap provenance; no desired shifted-clock/output certificate.',
        'remove_node_dfs': 'SourceRemoveNodeDfsRun sequences actual virtual Tree.remove_edge, default Tree.remove_node, then captures start from actual removed-node interval post+1 and stop from actual root post+1. It executes the WHOLE captured range loop. BOTH final reverse deletes re-read current root/interval/post separately and remove current post+1 and post+2 respectively, then deletes the interval node key. Actual dictionary presence/types follow successful operations; owner roles derive from preceding core. Normal slot/key failures and total exception semantics are not silently called successful runs.',
        'current_interfaces': 'SourceBackendMethodHistory alternates actual Tree node/edge and DFS add/remove-node traces, whole restores and remaining primitive chunks. sourceBackendMethodHistory_transactions derives chronological transaction/provenance. Both actual source seeds construct COMPLETE next-call SourceOuterMemory from this method history and ordinary CURRENT BEFORE-call graph/payload/Jungle/env reads; no compiled method history/current metadata/interface/owner/live/type or desirable AFTER configuration is supplied. Current graph N/payload is chosen at next call, not fixed initially.',
        'ordinary_domain': 'Normal plain native integer-labelled nodes/keys, integer child/root lists and clock scalars, integer/None parents and actual Boolean default flags. Structural equality/membership matches this domain; mixed Bool/int data, custom callbacks/foreign classes and broader enabled/check/optional constructor scopes remain review residuals, not discarded. Whole logical native source semantics are distinct from physical CPython/ABI/GC/GIL/compiler/cost claims. No new physical layer.',
        'whole_D3_review': 'DFS_EDGE_NODE_REVIEW.md reviews ENTIRE D3 statement/domain before more layers. Named default Tree edge and complete DFS add/remove-node source clock/range-to-provenance gaps are closed. D3 remains PARTIAL pending actual do_dfs rebuild, graph membership and remaining backend/caller source trace/domain acceptance. Primitive chunks are not exhaustion evidence; ordinary valid BEFORE Jungle/data is not full D1 correctness. Whole reviewed statuses remain eligible to advance.',
        'residual_scope': 'NEXT necessary actual do_dfs rebuild and graph .add/.discard/.remove/node registration source annotation and exact backend/caller chronological domain exhaustion; review required optional/enabled initializer relevance before adding data/NoNil layers. snapshot_binding NEXT after D3 for full content/iteration/identities/aliases/every rejection/graph/new-node rollback, without probe/apply idempotence; then D1/D2 and repair/caller. Preserve all prior proofs/axioms/counterexamples/corrections/retractions/inputs/paper editions/checkers/resources and honest physical/cost/exception/termination scopes. Both papers incomplete; full Goal active, reducible first.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'DFS_EDGE_NODE_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Whole literal Tree edge/DFS node source provenance scope differs')
    print('Whole frozen Tree edge and DFS node bodies/order/guards/range matched;23 prior bindings and exact native/default D3 provenance scope passed')


if __name__ == '__main__':
    main()
