"""Execute initialization and updates with maintained order/history stores.

One computed old order per graph; all eligible non-inert arc toggles. This is
additional differential evidence, not all-tie-order coverage or a Python
refinement proof. The old store is produced by CircularLevelCore.create, never decoded
or compiled from a reference tree. CircularRawUpdate reads maintained positions,
constructs its input and replaces the global suffix and both order indices
and parent/level fields, child links and the raw boundary array within the proved charge.
"""
import argparse
from collections import Counter, deque
import hashlib
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT/'bfs'), str(ROOT/'bfs/formal')]
import check
import graph
import test_boundary_model as reference
import bfs_inc
import bfs_dec
from lex_cert import build_certificate


def reference_tree(node):
    if not node.children:
        return ['cell', sorted(node.members)]
    left, right = node.children
    kind = 'root' if left.side == 'rootsplit' else left.side
    return [kind, 0 if kind == 'root' else left.pivot, left.time, [],
            reference_tree(left), reference_tree(right)]


def validate_store(succ, order, state):
    assert len(order) == len(set(order))
    assert set(order) == reference.reachable(succ)
    expected, live = reference.reference_prefix(succ, order)
    nodes = dict(state['nodes'])
    slots = {c: members for c, members, _ in state['slots']}
    cell_map = {c: handle for c, _, handle in state['slots']}
    seen_nodes, seen_slots, done, owners, active = set(), set(), {}, {}, []
    position = {v: i+1 for i, v in enumerate(order)}

    def visit(i, parent, born):
        assert i not in seen_nodes and 0 < i < state['nextNode']
        assert parent < i
        seen_nodes.add(i)
        nd = nodes[i]
        assert (nd['parent'], nd['born']) == (parent, born)
        data = nd['data']
        if data[0] == 'cell':
            c = data[1]
            assert c not in seen_slots and 0 < c < state['nextSlot']
            seen_slots.add(c)
            assert cell_map[c] == i
            for v in slots[c]:
                assert v not in owners and v not in position
                owners[v] = c
            if slots[c]:
                active.append(c)
            return ['cell', sorted(slots[c])]
        if data[0] == 'done':
            _, v, t = data
            assert v not in done and position[v] == t
            done[v] = i
            return ['cell', [v]]
        kind, pivot, time, left, right = data
        return [kind, pivot, time, [], visit(left, i, time), visit(right, i, time)]

    actual = visit(1, 0, 0)
    assert seen_nodes == set(nodes)
    assert done.keys() == set(order)
    assert state['outer'] == active
    assert [set(slots[c]) for c in active] == [nd.members for nd in live if nd.members]
    for c in slots:
        if c not in seen_slots:
            assert not slots[c] and cell_map[c] is None
    for v, owner, leaf, visited in state['vertices']:
        assert owner == owners.get(v)
        assert leaf == done.get(v)
        assert visited == (v in position)
    expected_tree = ['cell', [1]] if len(succ) == 1 else reference_tree(expected)
    assert actual == expected_tree, (order, actual, expected_tree)
    assert len(nodes) <= 2*(len(succ)+sum(map(len, succ.values())))+3
    return actual


def campaign(max_n, random_cases):
    for n in range(1, max_n+1):
        pairs = [(u, v) for u in range(1, n+1) for v in range(1, n+1) if u != v]
        for mask in range(1 << len(pairs)):
            yield f'exhaustive-n{n}', n, [p for j, p in enumerate(pairs) if mask & (1 << j)]
    rng = random.Random(20261003)
    for trial in range(random_cases):
        n = 5+trial % 4
        density = (0.1, 0.3, 0.6, 0.9)[(trial//4) % 4]
        arcs = [(u, v) for u in range(1, n+1) for v in range(1, n+1)
                if u != v and rng.random() < density]
        yield f'seeded-n{n}', n, arcs
    for n in (5, 8):
        for name, arcs in (
            ('path', [(v, v+1) for v in range(1, n)]),
            ('shortcut', [(v, v+1) for v in range(1, n)]+[(2, n)]),
            ('star', [(1, v) for v in range(2, n+1)]),
            ('disconnected', [(1, 2), (3, 4), (4, 3)])):
            yield f'{name}-n{n}', n, arcs


def validate_order_store(order, state):
    assert state['count'] == len(order)
    assert state['ranks'] == [None]+order+[None]*(len(state['ranks'])-len(order)-1)
    assert state['head'] == (order[0] if order else None)
    assert state['last'] == (order[-1] if order else None)
    position = {v: i+1 for i, v in enumerate(order)}
    for v, index, nxt, prev in state['vertices']:
        assert index == position.get(v)
        if index is not None:
            assert nxt == (order[index] if index < len(order) else None)
            assert prev == (order[index-2] if index > 1 else None)


def validate_auxiliary(succ, order, rows):
    # Independent queue BFS checks distances; first-parent values use the
    # reference selected order rather than the indexed minimum procedure.
    distances = {1: 0}
    queue = deque([1])
    while queue:
        u = queue.popleft()
        for v in succ[u]:
            if v not in distances:
                distances[v] = distances[u]+1
                queue.append(v)
    selected = set(order)
    assert {v for v, _, _ in rows} == set(range(len(succ)+2))
    for v, parent, level in rows:
        expected_parent = None if v == 1 or v not in selected else next(p for p in order if v in succ[p])
        assert parent == expected_parent, (order, v, parent, expected_parent)
        assert level == distances.get(v), (order, v, level, distances.get(v))
    return {v: (parent, level) for v, parent, level in rows}


def validate_owned_children(state, parents, n):
    # Inspect actual indexed circular handles, including retired nodes.
    heads, links = state['heads'], state['links']
    payload, index = state['payload'], state['index']
    counts, frontier = state['counts'], state['nextId']
    assert len(heads) == len(counts) == len(index) == n+2
    assert len(links) == len(payload) == frontier+2
    result, active = {}, set()
    for p, head in enumerate(heads):
        assert len(index[p]) == n+2
        row, handles, mapping = [], [], {}
        if head is not None:
            handle = head
            while True:
                assert 0 <= handle < frontier and handle not in active
                active.add(handle)
                handles.append(handle)
                v = payload[handle]
                assert v is not None and 0 <= v < n+2 and v not in mapping
                mapping[v] = handle
                row.append(v)
                handle = links[handle][0]
                assert handle is not None
                if handle == head:
                    break
            for i, handle in enumerate(handles):
                assert links[handle] == [handles[(i+1) % len(handles)],handles[(i-1) % len(handles)]]
        assert index[p] == [mapping.get(v) for v in range(n+2)]
        assert counts[p] == len(row)
        assert set(row) == {v for v,parent in parents.items() if parent == p}
        result[p] = row
    for handle in range(frontier+2):
        if handle not in active:
            assert links[handle] == [None,None]
        if handle >= frontier:
            assert payload[handle] is None
    return result


def validate_raw_tree(order, values, state, n):
    assert len(state['fields']) == n+2
    assert {v for v, *_ in state['fields']} == set(range(n+2))
    parents, root_parents = {}, {}
    for v, parent, level, present, root_edge in state['fields']:
        # A completed reachable tree has no detached dummy-root children.
        assert (parent, level) == values[v], (order, v, parent, level, values[v])
        assert present == (v in order)
        assert root_edge == (parent == 1)
        parents[v] = parent
        root_parents[v] = 1 if root_edge else None
    children = validate_owned_children(state['children'], parents, n)
    roots = validate_owned_children(state['roots'], root_parents, n)
    return parents, children, roots[1]


def validate_python_children(children):
    # Inspect the real circular node heap and its direct dictionary index.
    head = children._seq.headval
    if head is None:
        assert not children._nodes
        return []
    nodes, ids = [], set()
    node = head
    while True:
        assert id(node) not in ids
        ids.add(id(node))
        assert children._nodes[node.dataval] is node
        assert node.nextval.prevval is node and node.prevval.nextval is node
        nodes.append(node.dataval)
        node = node.nextval
        if node is head:
            break
    assert set(nodes) == children._nodes.keys() and len(nodes) == len(children._nodes)
    return nodes


def validate_python_tree(succ, order, tree):
    assert tree.pred.keys() == tree.succ.keys() == tree.level.keys() == set(order)
    rows = [(v, tree.pred.get(v), tree.level.get(v)) for v in range(len(succ)+2)]
    values = validate_auxiliary(succ, order, rows)
    children = {p: validate_python_children(row) for p, row in tree.succ.items()}
    for p, row in children.items():
        assert set(row) == {v for v, parent in tree.pred.items() if parent == p}
    roots = validate_python_children(tree.root_succ)
    assert set(roots) == set(children[1])
    return values, children, roots


def compare_python_tree(raw, values, py_values, py_children, py_roots):
    parents, children, roots = raw
    assert values == py_values
    for p, row in children.items():
        assert row == py_children.get(p, []), (p,row,py_children.get(p, []))
    assert roots == py_roots, (roots,py_roots)
    assert parents == {v: value[0] for v, value in py_values.items()}


def tree_handles(tree):
    return [node for row in [*tree.succ.values(), tree.root_succ] for node in row._nodes.values()]


def validate_boundaries(order, values, state, n):
    # Independently replay Python's event convention, which omits the final
    # open level's endpoint. Check every serialized slot, including absences.
    expected = [1]
    for t, (previous, v) in enumerate(zip(order, order[1:]), 2):
        if previous != 1 and v != 1 and values[v][1] != values[previous][1]:
            expected.append(t-1)
    assert state['count'] == len(expected)
    assert state['values'] == [None]+expected+[None]*(n+1-len(expected))
    return expected


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lean', default=os.environ.get('LEAN_EXE', str(Path.home()/
        '.elan/toolchains/leanprover--lean4---v4.35.0-rc3/bin'/('lean.exe' if os.name == 'nt' else 'lean'))))
    ap.add_argument('--output', type=Path, required=True)
    ap.add_argument('--max-n', type=int, default=4, choices=range(1, 5))
    ap.add_argument('--random-cases', type=int, default=64)
    ap.add_argument('--dev-build', type=Path, help='Development smoke check only; not a fresh build.')
    args = ap.parse_args()
    check.require_memory_budget()
    output = args.output.resolve()
    output.parent.mkdir(parents=True, exist_ok=True)
    formal = ROOT/'bfs/formal'
    paths = ['graph.py', 'bfs/adjacency.py' , 'bfs/bfs_tree.py', 'bfs/bfs_lex.py', 'bfs/lex_cert.py',
             'bfs/bfs_inc.py', 'bfs/bfs_dec.py', 'bfs/test_boundary_model.py',
             'bfs/test_lean_stored.py', 'bfs/formal/StoredMain.lean',
             'bfs/formal/lean-toolchain', 'bfs/formal/check.py']
    paths += ['bfs/formal/'+m+'.lean' for m in check.MODULES]
    paths.append(Path(__file__).resolve().relative_to(ROOT).as_posix())
    hashes = lambda: {p: hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in paths}
    before = hashes()
    assert (formal/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.35.0-rc3'
    build = args.dev_build.resolve() if args.dev_build else Path(tempfile.mkdtemp(
        prefix='.lean_stored_', dir=output.parent)).resolve()
    env = dict(os.environ, LEAN_PATH=str(build))
    version = subprocess.check_output(check.lean_command(args.lean, '--version'), cwd=build, env=env, text=True).strip()
    assert 'version 4.35.0-rc3,' in version, version
    if not args.dev_build:
        shutil.copy2(formal/'lean-toolchain', build/'lean-toolchain')
        for m in check.MODULES+['StoredMain']:
            shutil.copy2(formal/(m+'.lean'), build/(m+'.lean'))
            p = subprocess.run(check.lean_command(args.lean, '-DwarningAsError=true', '-o', m+'.olean', m+'.lean'),
                               cwd=build, env=env, capture_output=True, encoding='utf-8')
            assert p.returncode == 0, p.stdout+p.stderr
    counts, configurations = Counter(), {}
    max_ratio = 0.0
    stderr = (build/'stored_stderr.log').open('w', encoding='utf-8')
    process = subprocess.Popen(check.lean_command(args.lean, '--run', 'StoredMain.lean'), cwd=build, env=env,
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=stderr,
        text=True, encoding='utf-8', bufsize=1,
        creationflags=subprocess.CREATE_NO_WINDOW if os.name == 'nt' else 0)
    try:
        for label, n, arcs in campaign(args.max_n, args.random_cases):
            succ = {v: set() for v in range(1, n+1)}
            for u, v in arcs:
                succ[u].add(v)
            initial_succ = {v: set(ns) for v, ns in succ.items()}
            initial_pred = graph.succ_to_pred(initial_succ)
            from adjacency import link_rows
            link_rows(initial_succ)
            link_rows(initial_pred)
            changes = []
            for x in succ:
                for y in succ:
                    if x == y:
                        continue
                    # These are the same copies and linked-row mutations executed
                    # below by the actual Python maintainer.
                    rows = {v:set(ns) for v,ns in succ.items()}
                    incoming = graph.succ_to_pred(rows)
                    link_rows(rows)
                    link_rows(incoming)
                    if y in rows[x]:
                        rows[x].remove(y)
                        incoming[y].remove(x)
                    else:
                        rows[x].add(y)
                        incoming[y].add(x)
                    changes.append(dict(x=x,y=y,succRow=list(rows[x]),predRow=list(incoming[y])))
            request = dict(n=n, arcs=arcs,
                succRows=[list(initial_succ[v]) for v in succ],
                predRows=[list(initial_pred[v]) for v in succ],changes=changes)
            process.stdin.write(json.dumps(request)+'\n')
            process.stdin.flush()
            line = process.stdout.readline()
            assert line, (request, 'Lean driver exited; inspect stored_stderr.log')
            answer = json.loads(line)
            assert answer['succRows'] == request['succRows']
            assert answer['predRows'] == request['predRows']
            counts['literal_python_initial_adjacency_orders'] += 1
            old_order = answer['order']
            validate_store(succ, old_order, answer['state'])
            validate_order_store(old_order, answer['global'])
            old_values = validate_auxiliary(succ, old_order, answer['values'])
            old_raw = validate_raw_tree(old_order, old_values, answer['tree'], n)
            old_bounds = validate_boundaries(old_order, old_values, answer['bounds'], n)
            _, initial_tree, _, _, initial_bl = build_certificate(1, initial_succ, initial_pred, order=old_order)
            assert old_bounds == initial_bl, (request, old_bounds, initial_bl)
            compare_python_tree(old_raw, old_values, *validate_python_tree(initial_succ, old_order, initial_tree))
            counts['literal_python_tree_initializations'] += 1
            counts['literal_python_boundary_initializations'] += 1
            assert answer['registered'] == n
            assert answer['charge'] <= 4*(91*len(arcs)+86*n+108)
            counts['static_searches'] += 1
            conf = configurations.setdefault(label, Counter())
            conf['graphs'] += 1
            expected_pairs = {(x, y) for x in old_order for y in succ
                              if y not in old_order[:old_order.index(x)+1]}
            assert {(c['x'], c['y']) for c in answer['changes']} == expected_pairs
            for change in answer['changes']:
                x, y, T = change['x'], change['y'], change['cut']
                new = {v: set(ns) for v, ns in succ.items()}
                ins = y not in new[x]
                assert change['insertion'] == ins
                (new[x].add if ins else new[x].remove)(y)
                assert change['order'][:T] == old_order[:T]
                validate_store(new, change['order'], change['state'])
                validate_order_store(change['order'], change['global'])
                new_values = validate_auxiliary(new, change['order'], change['values'])
                new_raw = validate_raw_tree(change['order'], new_values, change['tree'], n)
                new_bounds = validate_boundaries(change['order'], new_values, change['bounds'], n)
                assert all(new_values[v] == old_values[v] for v in old_order[:T])
                assert change['registered'] == n
                U = set(succ)-set(old_order[:T])
                assert set(change['input']) == U and len(change['input']) == len(U)
                old_cells = {c: members for c, members, _ in answer['state']['slots']}
                assert change['input'] == old_order[T:]+[
                    v for c in answer['state']['outer'] for v in old_cells[c]]
                dout = sum(len(new[v]) for v in U)
                din = sum(v in new[p] for v in U for p in new)
                old_dout = sum(len(succ[v]) for v in U)
                bound = 4*(97*dout+12*din+16*old_dout+251*len(U)+222)
                assert change['charge'] <= bound, (request, change, bound)
                max_ratio = max(max_ratio, change['charge']/bound)
                counts['maintained_order_charge'] += change['charge']
                counts['maintained_order_bound'] += bound
                _, cells = reference.reference_prefix(succ, old_order[:T-1])
                C = next(cell.members-{x} for cell in cells if y in cell.members)
                H = C & succ[x]
                kind = ('insert_retained' if H else 'insert_new') if ins else (
                    'delete_last_hit' if H == {y} else 'delete_retained')
                counts[kind] += 1
                counts['residue_head'] += y not in old_order
                py_succ = {v: set(ns) for v, ns in succ.items()}
                py_pred = graph.succ_to_pred(py_succ)
                cert, tree, bi, br, bl = build_certificate(1, py_succ, py_pred, order=old_order)
                old_handles = tree_handles(tree)
                state = (py_succ, py_pred, tree, bi, br, bl, cert)
                removed = []
                original_remove = tree.remove_node
                def traced_remove(v):
                    removed.append(v)
                    return original_remove(v)
                tree.remove_node = traced_remove
                try:
                    (bfs_inc._apply_addition if ins else bfs_dec._apply_removal)(*state, x, y)
                finally:
                    del tree.remove_node
                assert change['succRows'] == [list(py_succ[v]) for v in succ]
                assert change['predRows'] == [list(py_pred[v]) for v in succ]
                counts['literal_python_update_adjacency_orders'] += 1
                assert change['deleted'] == removed, (request, x, y, change['deleted'], removed)
                assert removed == [v for v in reversed(old_order[T:]) if v not in change['order']]
                counts['literal_python_bucket_stream_comparisons'] += 1
                counts['literal_python_bucket_deleted_vertices'] += len(removed)
                bfs_dec._validate_state(*state, ctx=('stored', label, arcs, x, y))
                assert new_bounds == bl, (request, x, y, new_bounds, bl)
                counts['literal_python_boundary_updates'] += 1
                py_order = [br[i] for i in range(1, len(br)+1)]
                assert set(py_order) == set(change['order'])
                py_tree = validate_python_tree(py_succ, py_order, tree)
                current_ids = {id(node) for node in tree_handles(tree)}
                for node in old_handles:
                    if id(node) not in current_ids:
                        assert node.nextval is None and node.prevval is None
                        counts['literal_python_released_handles'] += 1
                counts['literal_python_tree_updates'] += 1
                if py_order == change['order']:
                    compare_python_tree(new_raw, new_values, *py_tree)
                    counts['same_order_python_tree_comparisons'] += 1
                counts['python_tie_differences'] += py_order != change['order']
                counts['stored_updates'] += 1
                counts['maintained_order_updates'] += 1
                counts['bidirectional_order_updates'] += 1
                counts['parent_level_updates'] += 1
                counts['selective_parent_level_updates'] += 1
                counts['child_list_updates'] += 1
                counts['virtual_root_tree_updates'] += 1
                counts['level_boundary_updates'] += 1
                conf['updates'] += 1
            if counts['static_searches'] % 512 == 0:
                print(dict(counts), flush=True)
        process.stdin.close()
        assert process.wait(timeout=60) == 0
        assert before == hashes(), 'sources changed during the campaign'
        assert all(counts[k] for k in ('insert_new', 'insert_retained', 'delete_last_hit', 'delete_retained'))
        report = dict(status='complete', toolchain='leanprover/lean4:v4.35.0-rc3', lean_version=version,
            fresh_source_build=not args.dev_build, runtime_initializer='CircularLevelCore.create', runtime_update='CircularRawUpdate.update', source_sha256=before, counts=dict(counts),
            configurations=configurations, max_selected_charge_ratio=max_ratio,
            scope='One CircularLevelCore.create-produced old store per graph; all eligible non-inert toggles. '
                  'CircularRawUpdate invokes the proved stored core, raw virtual-root head and first-hit tree edits, computed residue buckets reading the shared deferred position index, derived leaf-safe unreachable cleanup, stale-position clearing, and boundary end truncation/stitching. '
                  'Neighbor enumeration is supplied from the actual Python set copies and mutations, while graph membership remains defined by the arcs; no parent, tree or expected-order result is supplied. Child lists retain their executed sibling order; there is no canonical suffix rebuild. '
                  'Tests compare actual node/cell/leaf/owner stores, ordered fringe, visited flags, '
                  'global next/previous links, positions, inverse ranks including absent entries, counts, '
                  'actual parent/level fields including absent entries and preserved prefixes, '
                  'raw parents, presence and derived real-root membership, actual circular heads, both links, payloads, vertex indices, cached lengths, inactive null links and absent future handles, '
                  'raw boundary arrays and their count including absent entries, literal Python bfs_level values after both initialization and updates, '
                  'literal Python tree fields and node links against its selected order, same-order cross-language parent/level and exact sibling-order agreement, cleared preexisting Python handles after removal, and the exact deletion stream captured from Python Tree.remove_node calls, '
                  'independent queue-BFS distances, fresh reference history, reachability, '
                  'Python results and selected charges. Input/position construction is now inside the '
                  'proved program and charge. Different valid tie orders are counted and do not license exact tree equality; exact sibling order is compared whenever the selected orders agree. '
                  'Campaign selection and serialization remain scaffolding; the circular-list refinement is checked separately in Lean; expected hashing, allocation and physical-space bounds are not proved by this campaign. The Lean computed bucket stream has a proved equivalence; Python stream equality here is finite differential evidence.')
        output.write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
        print(json.dumps({k: report[k] for k in ('status', 'counts', 'max_selected_charge_ratio')}, indent=2))
    except Exception:
        failure = dict(label=label,request=request,counts=dict(counts))
        (output.parent/'circular_update_failure.json').write_text(json.dumps(failure,indent=2)+'\n',encoding='utf-8')
        raise
    finally:
        if process.poll() is None:
            process.terminate()
            process.wait(timeout=30)
        stderr.close()


if __name__ == '__main__':
    main()
