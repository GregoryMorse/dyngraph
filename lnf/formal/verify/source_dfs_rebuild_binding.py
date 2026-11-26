"""Bind whole literal do_dfs and its normal rebuild provenance domain.

Tuple/cursor erasure and readonly sort permutation abstraction are explicit.
No physical/runtime, full configuration or caller-exhaustiveness claim.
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
import source_dfs_graph_method_binding as preceding

MODULES = ['SourceDfsRebuildPrimitives', 'SourceDfsRebuildIterators', 'SourceDfsRebuildControl',
           'SourceDfsRebuildSetup', 'SourceDfsRebuildRun', 'SourceDfsRebuildOuter']
TEMPLATE = '''def do_dfs(sources, succ, test_order=None):
  virtual_root = 0
  allsources = sources + list(filter(lambda x: not x in sources, succ))
  stack, t, visited = [(virtual_root, None)], 1, set()
  dfs_tree, dfs_int, dfs_revint = graph.Tree(virtual_root), {}, {}
  while len(stack) != 0:
    x, pre = stack.pop()
    if pre is None:
      visited.add(x)
      dfs_int[x] = [t, None]
      dfs_revint[t] = x
      t += 1
      pre = iter(succ[x] if x != virtual_root else allsources) if test_order is None else sorted(succ[x] if x != virtual_root else allsources, key=lambda y: test_order[y][0])
    for y in pre:
      if not y in visited:
        dfs_tree.add_node(y); dfs_tree.add_edge(x, y)
        stack.append((x, pre)); stack.append((y, None)); break
    else:
      dfs_int[x][1] = t
      dfs_revint[t] = x
      t += 1
  return dfs_tree, dfs_int, dfs_revint
'''


def products():
    previous = (FORMAL / 'DFS_GRAPH_METHOD_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous native graph source binding differs')
    parsed = {}
    for path, expected in dict(FROZEN, **CALLERS).items():
        data = (REPO / path).read_bytes()
        require(hashlib.sha256(data).hexdigest() == expected, 'Frozen input changed: ' + path)
        parsed[path] = ast.parse(data, filename=path)
    functions = {n.name: n for n in parsed['dfs.py'].body if isinstance(n, ast.FunctionDef)}
    actual = functions['do_dfs']
    template = ast.parse(TEMPLATE).body[0]
    require(digest(actual) == digest(template), 'Whole do_dfs function/arguments/default differs')
    loop = actual.body[4]
    require(isinstance(loop, ast.While), 'Actual while position differs')
    enter = loop.body[1]
    require(isinstance(enter, ast.If), 'Actual None-entry position differs')
    pre_assignment = enter.body[4]
    require(isinstance(pre_assignment.value, ast.IfExp), 'Iterator/sorted branch differs')
    scan = loop.body[2]
    require(isinstance(scan, ast.For) and len(scan.orelse) == 3, 'Actual for-else differs')
    child = scan.body[0].body
    require(digest(child[2]) == digest(ast.parse('stack.append((x, pre))').body[0]), 'Parent push order differs')
    require(digest(child[3]) == digest(ast.parse('stack.append((y, None))').body[0]), 'Child push order differs')
    require(isinstance(child[4], ast.Break), 'Actual child branch break differs')
    sites = {}
    for path in CALLERS:
        anchors = []
        for n in ast.walk(parsed[path]):
            if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and n.func.attr == 'do_dfs':
                anchors.append({'lines': [n.lineno, n.end_lineno], 'arguments': len(n.args), 'ast_sha256': digest(n)})
        require(anchors, 'No actual rebuild call sites in ' + path)
        sites[path] = sorted(anchors, key=lambda a: a['lines'])
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+(\w+)', source, re.M)]
    require(len(roots) == len(set(roots)) == 35, 'Rebuild declaration count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'source_sha256': FROZEN,
        'caller_source_sha256': CALLERS,
        'checked_previous_graph_method_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'whole_do_dfs_template': TEMPLATE, 'whole_do_dfs_ast_sha256': digest(actual),
        'actual_caller_rebuild_sites': sites,
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'literal_setup': 'SourceRebuildSetupRun reads actual source array and graph dictionary key order, computes sources plus keys filtered by actual source membership, allocates filter result then concatenated allsources, initial (0,None) tuple payload then stack list then empty visited set. SourceWholeRebuildRun then performs actual default Tree(0) and TWO empty clock dictionary allocations, starts while at time1 and allocates final three-reference return tuple. Logical allocation produces roles/live/old-object frames; no current metadata or desired output certificate.',
        'source_clock_and_control': 'SourceRebuildEnterClockRun retains actual visited.add, fresh [time,None] interval RHS/pointer store then reverse[time]=node; time+1 precedes pre construction. SourceRebuildWhileRun has actual nonempty length guard, pop/unpack, None entry versus resume, scan from LOCAL INDEX ZERO at each popped frame, finite skip/break/for-else, actual Tree.add_node then Tree.add_edge, parent tuple push BEFORE child pending tuple and break. Exhaustion stores actual time into CURRENT interval slot1, then reverse write and time+1. While done requires actual length zero. Normal source relations derive primitive histories, not a supplied accepted rebuild or compiled history.',
        'iterator_difference': 'Native pre captures source receiver plus mutable logical cursor. Next reads current cursor/source enumeration and advances cursor BEFORE visited guard; SAME cursor reference pushed into parent tuple, so consumed position persists. Sorted pre is a reusable fresh list; each popped frame scan starts local index0 and next reads that list without mutation. Sorted key function reads actual order[node][0] in input order. Output is a PERMUTATION OVERAPPROXIMATION of actual input; no stable-sort ordering or source sort equivalence is asserted.',
        'explicit_representation_boundary': 'Immutable source two/three-item tuples are erased to private array payloads, never tuple-mutated. Native iterator cursor is erased to a private two-slot array, not claimed to be a CPython iterator object layout. Readonly filter/sort auxiliary controls and iterator allocation internals are erased; computed lists/current reads/effects are explicit. Finite normal execution only, not termination, exceptions, physical container execution, allocator/ABI/GC/GIL/compiler/cost or full Python interpreter equivalence. These abstractions are stated in the whole-row review and not silently called full physical closure.',
        'current_interface': 'Native initial graph reads derive ownership/live, setup preserves ALL-key graph registry, literal seed constructs Tree/clock storage. Actual whole finite normal rebuild derives maintained storage, exact constructor attribute object/root/default flags/pointers/absence, and parent/reverse dictionary types. SourceWholeRebuild_currentOuterMemory and sourceWholeRebuild_graphHistoryOuterMemory construct CURRENT next-call interface, immediately or after source graph/Tree/DFS/whole-restore histories, from ordinary CURRENT BEFORE graph/payload/Jungle/env reads. Graph universe/payload chosen only at that call, no current interface/owner/type/metadata or desired AFTER configuration input.',
        'whole_D3_review': 'DFS_REBUILD_REVIEW.md reviews WHOLE D3 before further layers. Named finite normal rebuild CONTROL/HEAP-EFFECT PROVENANCE gap closed in explicit logical erasure/sort-overapproximation domain. Whole D3 remains PARTIAL: required chronological active backend/caller embeddings, full native creation/data/representation-domain acceptance and required initializer relevance remain. AST/body agreement is not formal Python interpreter equivalence; ordinary BEFORE Jungle/payload are not full D1/D2 correctness.',
        'residual_scope': 'NEXT exact source backend/caller chronology and domain review, using existing literal insertion/deletion traces to derive maintained storage rather than primitive chunks. Include predecessor graph/setup/setdefault/source node-LNF/rejection paths; establish relevance of enabled/check/custom optional initializers and all required tuple/cursor domain clauses. Stable source sort/data/termination/configuration claims remain independent D1/D2/cost/runtime obligations. Snapshot_binding NEXT after D3 for full contents/iteration/identities/aliases/every rejection/graph-new-node rollback, no probe/apply idempotence, then D1/D2 and repair/caller. Preserve all old proofs/axioms/counterexamples/corrections/retractions/originals/checkers/resources/physical/cost/exception/termination gaps. Both papers incomplete; Goal active, reducible first; whole statuses advance only after full reviewed proof.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'DFS_REBUILD_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Whole rebuild/control/provenance scope binding differs')
    print('Whole frozen do_dfs, iterator/sorted/for-else/push order and caller sites matched;25 prior bindings and explicit rebuild provenance domain passed')


if __name__ == '__main__':
    main()
