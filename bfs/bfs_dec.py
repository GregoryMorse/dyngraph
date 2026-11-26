"""
bfs_dec.py -- M2/M4: Decremental lexicographic BFS with pivot-tree
certificate maintenance (see bfs/SPEC.md).

Two paths, dispatched by do_dec_remove_edge's is_lex parameter:

  is_lex=None:  do_dec_remove_edge_nolex -- faithful copy of the fully
                tested reference bfs.py:do_dec_remove_edge_bfs_opt.
                Untouched.

  is_lex=cert:  do_dec_remove_edge_cert -- certificate-integrated
                removal.  Handles BOTH tree and non-tree edges
                uniformly.

Why the uniform algorithm is correct and single-pass:

  For a non-inert removal, x->y changes y's label at the boundary.
  One refinement decision in the common replay prefix changes: x's treatment of the
  cell containing y at time T = sigma(x) -- y moves from the hit side
  to the miss side (O(1) tree nodes; member-list preparation is charged
  to the suffix). Every position <= T of the
  order remains replay-valid verbatim.  So the update is:

    Pass 1 (scan):    reconstruct the live partition at time T from the
                      tree (batched memoized ancestor walks -- total
                      cost O(suffix vertices + events after T)), apply the
                      y-correction.
    Pass 2 (rewrite): resume the lex BFS replay from position T+1,
                      re-recording tree events and doing BFS-tree
                      reparenting / level assignment / bfs_level
                      stitching / unreachable cleanup INLINE -- the same
                      scan+rewrite shape as the nolex reference.  No
                      oracle calls, no iterate-until-stable loops.

  Within a single deletion the kept prefix never has to be revisited:
  prefix positions and levels are unchanged (paper: prefix stability)
  and suffix distances can only increase or become infinite. The
  suffix is rebuilt in BFS-level order. No cross-version monotonicity of labels or
  events is claimed or used -- deleting an arc can even CREATE a
  proper split out of a recorded hit-all event.

Conventions (same as the nolex reference / old tests):
  - The caller removes the edge from succ/pred BEFORE calling.
  - bfs_tree parent invariant: parent(v) == v's first prior-pred in the
    maintained order (what build_certificate/do_lex_bfs produce).
"""

import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(              # repo root:
    os.path.dirname(os.path.abspath(__file__)))) # graph, bfs_lex

import graph
from lex_cert import Cell, fringe_at, resume_replay


# ═════════════════════════════════════════════════════════════════════════════
# Faithful copy: do_dec_remove_edge_bfs_opt (nolex, from bfs.py)
# ═════════════════════════════════════════════════════════════════════════════

def do_dec_remove_edge_nolex(pred, bfs_tree, bfs_int, bfs_revint,
                              bfs_level, x, y):
    """
    Decremental BFS tree update on edge removal x->y.
    Faithful copy from bfs.py:do_dec_remove_edge_bfs_opt.

    Only processes tree-edge removals (where bfs_tree.pred[y] == x).
    Non-tree edge removals don't affect the BFS tree.
    """
    if not x in bfs_tree.level or not y in bfs_tree.level:
        return
    if bfs_tree.pred[y] != x:
        return  # only need to process deleted tree edges

    thisLevel = {x: {y}}
    nextLevel = dict()
    addLevel = dict()
    unreachable = set()
    unreachord = []
    monitor = set()

    # Scan subtree in BFS order to find reachable nodes.
    # Nodes with alternative parents outside the subtree are "monitored";
    # nodes without are "unreachable".
    while len(thisLevel) != 0:
        for node in thisLevel:
            for q in thisLevel[node]:
                for z in pred[q]:
                    if z == q or not z in bfs_tree.pred:
                        continue
                    if not z in addLevel:
                        addLevel[z] = set()
                    addLevel[z].add(q)
                    if (not bfs_tree.isAncestor(z, y) or
                        z in monitor and not z in unreachable):
                        monitor.add(q)
                nextLevel[q] = bfs_tree.succ[q]
                if not node in monitor and not q in monitor:
                    unreachord.append(q)
                    unreachable.add(q)
        thisLevel = nextLevel
        nextLevel = {}

    lvl = bfs_tree.level[x] + 1
    start = (1 if x == bfs_tree.virtual_root
             else bfs_level[bfs_tree.level[x] - 1] + 1)
    end = bfs_level[bfs_tree.level[x]]
    p = end + 1
    exclude = set()
    bfs_tree.remove_edge(x, y, delay_redepth=True)

    while True:
        nextstart = p
        while start <= end:
            node = bfs_revint[start]
            e = (bfs_tree.succ[node] if start != 1
                 else bfs_tree.root_succ)
            for z in e:
                if z in unreachable or z in monitor:
                    if bfs_tree.pred[z] != node:
                        continue
                    bfs_tree.level[z] = lvl
                    exclude.add(z)
                    if z in unreachable:
                        unreachable.remove(z)
                bfs_int[z] = p
                bfs_revint[p] = z
                p += 1
            if node in addLevel:
                for z in addLevel[node]:
                    if z in exclude:
                        continue
                    exclude.add(z)
                    if z in unreachable:
                        unreachable.remove(z)
                    if bfs_tree.pred[z] != node:
                        bfs_tree.remove_edge(bfs_tree.pred[z], z,
                                            delay_redepth=True)
                        bfs_tree.add_edge(node, z, delay_redepth=True)
                    bfs_tree.level[z] = lvl
                    bfs_int[z] = p
                    bfs_revint[p] = z
                    p += 1
            start += 1

        if lvl - 1 == len(bfs_level):
            bfs_level.append(end)
        else:
            bfs_level[lvl - 1] = end

        if p > len(bfs_revint) or p == start:
            del bfs_level[lvl:]
            break

        start, end = nextstart, p - 1
        lvl += 1

    if (bfs_level and
        bfs_level[-1] != len(bfs_revint) - len(unreachable)):
        bfs_level.append(len(bfs_revint) - len(unreachable))

    for z in reversed(unreachord):
        if not z in unreachable:
            continue
        bfs_tree.remove_edge(bfs_tree.pred[z], z, delay_redepth=True)
        bfs_tree.remove_node(z)
        del bfs_int[z]
        del bfs_revint[len(bfs_revint)]


# ═════════════════════════════════════════════════════════════════════════════
# Certificate-integrated decremental removal (M2/M4)
# ═════════════════════════════════════════════════════════════════════════════

def do_dec_remove_edge_cert(succ, pred, bfs_tree, bfs_int, bfs_revint,
                            bfs_level, x, y, cert):
    """
    Remove edge x->y (already removed from succ/pred by the caller),
    maintaining order, BFS tree, levels, bfs_level and the certificate.
    Handles tree and non-tree edges uniformly.
    """
    virtual_root = bfs_tree.virtual_root

    # ── Trivial cases: the edge never participated in the refinement ──
    if x == y or x not in bfs_int or y not in bfs_int:
        return
    if bfs_int[x] > bfs_int[y]:
        return          # x popped after y: pivot x never hit y; no event
    T = bfs_int[x]
    n_old = len(bfs_revint)

    residue_anchor = cert.residue_anchor(T)

    # ── Pass 1a: fringe reconstruction at time T ──────────────────────
    groups, gidx = fringe_at(cert, bfs_int, bfs_revint, T)

    # ── Pass 1b: the O(1) correction — pivot x no longer hits y ──────
    ycell = cert.cell_at_time(y, T)
    gi = gidx[id(ycell)]
    if ycell.side == "hit" and ycell.pivot == x and ycell.time == T:
        # event(x, C) exists in the old tree; y moves hit -> miss.
        # The miss side may be EMPTY (x hit all of C: empty-miss event).
        C = ycell.parent
        miss = C.children[1]
        mi = gidx.get(id(miss))
        groups[gi][1].remove(y)
        if not groups[gi][1] and mi is None:
            # y was the only hit and the miss was empty: the event
            # vanishes and y is alone in C again
            C.children = []
            groups[gi][0] = C
            groups[gi][1] = [y]
        elif not groups[gi][1]:
            # hit side empties: the event vanishes; C is live again
            C.children = []
            groups[gi][0] = None      # dead group
            groups[mi][0] = C
            groups[mi][1].insert(0, y)
        elif mi is None:
            # empty miss now holds y: new group right after the hit group
            groups.insert(gi + 1, [miss, [y]])
        else:
            groups[mi][1].insert(0, y)   # y preceded all miss members in σ
    else:
        # unreachable: x hit y before this removal, and every hit —
        # including elided singleton splits — is recorded as an event
        raise AssertionError(
            f"no event(x={x}) on y={y}'s chain at T={T}: {ycell!r}")

    # ── Pass 1c: tree pre-step for y (parent invariant) ───────────────
    if bfs_tree.pred[y] == x or (x == virtual_root and
                                 y in bfs_tree.root_succ):
        bfs_tree.remove_edge(x, y, delay_redepth=True)
        best = None
        for p in pred[y]:
            if p != y and p in bfs_int and bfs_int[p] <= T and \
               (best is None or bfs_int[p] < bfs_int[best]):
                best = p
        if best is not None:
            bfs_tree.add_edge(best, y, delay_redepth=True)
            bfs_tree.level[y] = bfs_tree.level[best] + 1

    # ── Pass 1d + Pass 2 + cleanup: shared resume machinery ─────────
    resume_replay(succ, pred, bfs_tree, bfs_int, bfs_revint, bfs_level,
                  cert, groups, T, residue_anchor)



# ═════════════════════════════════════════════════════════════════════════════
# Unified entry point
# ═════════════════════════════════════════════════════════════════════════════

def do_dec_remove_edge(succ, pred, bfs_tree, bfs_int, bfs_revint,
                        bfs_level, x, y, is_lex=None):
    """Remove edge x->y (caller already updated succ/pred).
    is_lex=None: nolex reference behavior.  is_lex=Certificate: full
    lex order + certificate maintenance."""
    if is_lex is None:
        do_dec_remove_edge_nolex(pred, bfs_tree, bfs_int, bfs_revint,
                                 bfs_level, x, y)
    else:
        do_dec_remove_edge_cert(succ, pred, bfs_tree, bfs_int,
                                bfs_revint, bfs_level, x, y, is_lex)


# ═════════════════════════════════════════════════════════════════════════════
# M2/M4 test suite: differential validation against from-scratch state
# ═════════════════════════════════════════════════════════════════════════════

def _bfs_distances(virtual_root, succ):
    dist = {virtual_root: 0}
    frontier = [virtual_root]
    while frontier:
        nxt = []
        for u in frontier:
            for w in succ[u]:
                if w not in dist:
                    dist[w] = dist[u] + 1
                    nxt.append(w)
        frontier = nxt
    return dist


def _validate_state(succ, pred, bfs_tree, bfs_int, bfs_revint, bfs_level,
                    cert, ctx=""):
    """Full ground-truth validation of the maintained state (SPEC D3)."""
    from lex_cert import (check_replay, validate_certificate, derive_flat,
                          _formula_runs, _flat_runs, reachable_from)
    from bfs_lex import do_lex_bfs, is_lex_bfs
    vr = bfs_tree.virtual_root
    n = len(bfs_revint)

    # positions form a bijection 1..n
    assert sorted(bfs_revint.keys()) == list(range(1, n + 1)), ctx
    assert {v: p for p, v in bfs_revint.items()} == bfs_int, ctx

    # exactly the reachable set is ordered
    reach = reachable_from(vr, succ)
    assert set(bfs_int.keys()) == reach, (ctx, bfs_int, reach)

    # valid lex BFS (replay oracle + fixed 4-point)
    err = check_replay(bfs_int, bfs_revint, succ, root=vr)
    assert err is None, (ctx, err)
    assert is_lex_bfs(bfs_int, bfs_revint, pred), ctx

    # levels == true BFS distances; tree parent == first prior-pred
    dist = _bfs_distances(vr, succ)
    expected_parent = {}
    for v in reach:
        assert bfs_tree.level[v] == dist[v], (ctx, v)
        if v == vr:
            continue
        cands = [p for p in pred[v]
                 if p != v and p in bfs_int and bfs_int[p] < bfs_int[v]]
        first = min(cands, key=lambda p: bfs_int[p])
        par = bfs_tree.pred[v]
        assert par == first, (ctx, v, par, first)
        expected_parent[v] = first

    # the maintained tree's vertex set is EXACTLY the reachable set:
    # stale extra nodes, stale child-list entries, and duplicate
    # children must all be rejected (artifact audit)
    assert set(bfs_tree.pred) == reach, (ctx, set(bfs_tree.pred) ^ reach)
    assert set(bfs_tree.succ) == reach, (ctx, set(bfs_tree.succ) ^ reach)
    assert set(bfs_tree.level) == reach, (ctx,
                                          set(bfs_tree.level) ^ reach)
    expected_children = {u: set() for u in reach}
    for v, p in expected_parent.items():
        expected_children[p].add(v)
    for u in reach:
        ch = bfs_tree.succ[u]
        assert len(ch) == len(set(ch)), (ctx, "duplicate child", u, ch)
        assert set(ch) == expected_children[u], (ctx, u, ch,
                                                 expected_children[u])
    rs = bfs_tree.root_succ
    assert len(rs) == len(set(rs)), (ctx, "duplicate root_succ", rs)
    assert set(rs) == expected_children[vr], (ctx, rs,
                                              expected_children[vr])

    # bfs_level is canonical: compare against a fresh static run
    _, _, _, bl_ref = do_lex_bfs(vr, succ, pred)
    assert bfs_level == bl_ref, (ctx, bfs_level, bl_ref)

    # certificate: event-identical to a from-scratch rebuild on σ'
    validate_certificate(cert, vr, succ, pred, bfs_int, bfs_revint)
    order = [bfs_revint[i] for i in range(1, n + 1)]
    assert cert.leaf_order()[:n] == order, ctx
    assert set(cert.leaf_order()[n:]) == set(succ) - reach \
           == set(cert.residue), ctx
    flat = derive_flat(cert, bfs_int, bfs_revint)
    assert _flat_runs(flat, bfs_int, bfs_revint) == \
           _formula_runs(bfs_int, bfs_revint, pred), ctx


def _init_state(g_succ, virtual_root=1):
    from lex_cert import build_certificate
    succ = {k: set(v) for k, v in g_succ.items()}
    pred = graph.succ_to_pred(succ)
    cert, eT, bi, br, bl = build_certificate(virtual_root, succ, pred)
    return succ, pred, eT, bi, br, bl, cert


def _apply_removal(succ, pred, eT, bi, br, bl, cert, x, y):
    succ[x].discard(y)
    pred[y].discard(x)
    do_dec_remove_edge(succ, pred, eT, bi, br, bl, x, y, is_lex=cert)


def test_exhaustive_single(max_n=4, progress=True):
    """Every digraph n <= max_n, every single edge removal."""
    for n in range(1, max_n + 1):
        count = 0
        for g in graph.enum_digraphs(n):
            count += 1
            if progress and count % 10000 == 0:
                print(f"  n={n}: {count} graphs...")
            edges = [(a, b) for a in g for b in g[a]]
            for (ex, ey) in edges:
                succ, pred, eT, bi, br, bl, cert = _init_state(g)
                ctx = f"g={g}, remove=({ex},{ey})"
                try:
                    _apply_removal(succ, pred, eT, bi, br, bl, cert, ex, ey)
                    _validate_state(succ, pred, eT, bi, br, bl, cert, ctx)
                except Exception:
                    print(f"  FAIL: {ctx}")
                    raise
        print(f"  n={n}: {count} graphs, all single removals OK")


def test_exhaustive_pairs(max_n=3):
    """Every digraph n <= max_n, every ORDERED pair of edge removals
    (state reuse across two ops)."""
    for n in range(1, max_n + 1):
        count = 0
        for g in graph.enum_digraphs(n):
            count += 1
            edges = [(a, b) for a in g for b in g[a]]
            for e1 in edges:
                for e2 in edges:
                    if e1 == e2:
                        continue
                    succ, pred, eT, bi, br, bl, cert = _init_state(g)
                    ctx = f"g={g}, remove {e1} then {e2}"
                    try:
                        _apply_removal(succ, pred, eT, bi, br, bl, cert, *e1)
                        _validate_state(succ, pred, eT, bi, br, bl, cert, ctx)
                        _apply_removal(succ, pred, eT, bi, br, bl, cert, *e2)
                        _validate_state(succ, pred, eT, bi, br, bl, cert, ctx)
                    except Exception:
                        print(f"  FAIL: {ctx}")
                        raise
        print(f"  n={n}: {count} graphs, all removal pairs OK")


def test_full_teardown_exhaustive(max_n=3, orders_per_graph=3, seed=42):
    """Every digraph n <= max_n: remove ALL edges one by one (random
    orders), validating after EVERY op — long state-reuse chains."""
    import random as _random
    rng = _random.Random(seed)
    for n in range(1, max_n + 1):
        count = 0
        for g in graph.enum_digraphs(n):
            count += 1
            edges = [(a, b) for a in g for b in g[a]]
            if not edges:
                continue
            for _ in range(orders_per_graph):
                order = edges[:]
                rng.shuffle(order)
                succ, pred, eT, bi, br, bl, cert = _init_state(g)
                for k, (ex, ey) in enumerate(order):
                    ctx = f"g={g}, teardown {order[:k + 1]}"
                    try:
                        _apply_removal(succ, pred, eT, bi, br, bl, cert,
                                       ex, ey)
                        _validate_state(succ, pred, eT, bi, br, bl, cert,
                                        ctx)
                    except Exception:
                        print(f"  FAIL: {ctx}")
                        raise
        print(f"  n={n}: {count} graphs, full teardowns OK")


def test_random_teardown(num_graphs=200, max_nodes=18, seed=42):
    """Random digraphs: remove all edges in random order, validating
    after every op."""
    import random as _random
    rng = _random.Random(seed)
    for i in range(num_graphs):
        n = rng.randint(2, max_nodes)
        gs = {v: set() for v in range(1, n + 1)}
        for _ in range((n * n) >> 1):
            gs[rng.randint(1, n)].add(rng.randint(1, n))
        edges = [(a, b) for a in gs for b in gs[a]]
        rng.shuffle(edges)
        succ, pred, eT, bi, br, bl, cert = _init_state(gs)
        for k, (ex, ey) in enumerate(edges):
            ctx = f"random {i}, g={gs}, step {k}: remove ({ex},{ey})"
            try:
                _apply_removal(succ, pred, eT, bi, br, bl, cert, ex, ey)
                _validate_state(succ, pred, eT, bi, br, bl, cert, ctx)
            except Exception:
                print(f"  FAIL: {ctx}")
                raise
        if (i + 1) % 50 == 0:
            print(f"  {i + 1}/{num_graphs} random teardowns...")
    print(f"  {num_graphs} random teardowns OK")


def test_validator_strength():
    """The validator must REJECT corrupted maintained trees (artifact
    audit): an extra stale node, a stale child-list entry, a duplicate
    child, and a duplicate root_succ entry are each caught."""
    def fresh():
        return _init_state({1: {2, 3}, 2: {4}, 3: set(), 4: set()})

    def rejects(corrupt):
        succ, pred, eT, bi, br, bl, cert = fresh()
        _validate_state(succ, pred, eT, bi, br, bl, cert, "baseline")
        corrupt(eT)
        try:
            _validate_state(succ, pred, eT, bi, br, bl, cert, "corrupted")
        except AssertionError:
            return True
        return False

    assert rejects(lambda t: t.add_node(99)), "extra stale node accepted"
    assert rejects(lambda t: t.succ[2].append(3)), \
        "stale child edge accepted"
    assert rejects(lambda t: t.succ.__setitem__(1, list(t.succ[1]) + [2])), \
        "duplicate child accepted"
    assert rejects(lambda t: setattr(t, "root_succ",
                                   list(t.root_succ) + [t.root_succ[0]])), \
        "duplicate root_succ entry accepted"


if __name__ == "__main__":
    print("=" * 70)
    print("M2/M4: certificate-integrated decremental lex BFS")
    print("=" * 70)

    print("\n[0/4] Validator strength: corrupted-tree rejection "
          "(artifact audit)")
    test_validator_strength()
    print("  OK")

    print("\n[1/4] Exhaustive single removals (all digraphs n<=4)")
    test_exhaustive_single(max_n=4)

    print("\n[2/4] Exhaustive removal pairs (all digraphs n<=3)")
    test_exhaustive_pairs(max_n=3)

    print("\n[3/4] Exhaustive full teardowns (all digraphs n<=3)")
    test_full_teardown_exhaustive(max_n=3)

    print("\n[4/4] Random teardowns (200 graphs n<=18, validate every op)")
    test_random_teardown()

    print("\n" + "=" * 70)
    print("ALL DECREMENTAL TESTS PASSED")
    print("=" * 70)
