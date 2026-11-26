"""
bfs_inc.py -- M3/M5: Incremental lexicographic BFS with pivot-tree
certificate maintenance (see bfs/SPEC.md).

Two paths, dispatched by do_inc_add_edge's is_lex parameter:

  is_lex=None:  do_inc_add_edge_nolex -- ordinary BFS procedure based on
                bfs.py:do_inc_add_edge_bfs_opt_nolex, with the corrected
                new-head target level from the revised manuscript.

  is_lex=cert:  do_inc_add_edge_cert -- certificate-integrated addition,
                the exact MIRROR of bfs_dec.do_dec_remove_edge_cert.

Why the mirror works (see bfs_dec.py for the shared argument):

  For a non-inert insertion, adding x->y changes y's label at the
  boundary. One refinement decision in the common replay prefix
  changes: pivot x's treatment of y's cell at T = sigma(x). The
  structural correction changes O(1) tree nodes; preparing the
  fringe and moving cell members can take linear suffix work. The
  prefix [1, T] stays replay-valid verbatim: a path through the new
  edge reaches y at distance level(x) + 1, beyond every prefix
  vertex's level, so no prefix BFS distance can shorten. Pass 2 is the
  SAME shared resume_replay as the decremental side; it absorbs the
  incremental-only phenomena for free:
    - y (and residue vertices reachable through it) newly reachable:
      they get hit, popped, tree-attached and leveled during the resume;
    - brand-new vertices: Certificate.register_vertex splices them onto
      the never-hit miss chain (which exists in the maintained tree
      precisely because empty-miss events are kept), so the tree
      still matches a from-scratch rebuild.

Conventions (same as the decremental side):
  - The caller adds the edge to succ/pred BEFORE calling (and creates
    succ[v]/pred[v] entries for brand-new vertices).
  - bfs_tree parent invariant: parent(v) == v's first prior-pred.
"""

import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(              # repo root:
    os.path.dirname(os.path.abspath(__file__)))) # graph, bfs_lex

import itertools
import graph
from lex_cert import Cell, fringe_at, resume_replay


# ═════════════════════════════════════════════════════════════════════════════
# Ordinary BFS procedure from bfs.py, with the new-head level access corrected.
# ═════════════════════════════════════════════════════════════════════════════

def do_inc_add_edge_nolex(succ, bfs_tree, bfs_int, bfs_revint, bfs_level, x, y):
  if not x in bfs_tree.level: return
  newnode = not y in bfs_tree.level
  if not (newnode or bfs_tree.level[y] > bfs_tree.level[x] + 1 or bfs_tree.level[y] == bfs_tree.level[x] + 1 and bfs_int[bfs_tree.pred[y]] > bfs_int[x]): return
  # A newly discovered y has no old level. The guard also makes this the
  # original expression's value whenever y was already discovered.
  lvl = bfs_tree.level[x] + 1
  start = 1 if x == bfs_tree.virtual_root else bfs_level[lvl-1-1]+1
  end = bfs_level[lvl-1]
  p = end + 1
  thisLevel = {x: {y}}
  nextLevel = dict()
  exclude = {y}
  monitor = set()
  while True:
    nextstart = p
    while start <= end:
      node = bfs_revint[start]
      e = bfs_tree.succ[node] if start != 1 else bfs_tree.root_succ
      i = len(e)
      if not node in thisLevel and (i == 0 or bfs_int[e[0]] == p): p += i
      else:
        it = itertools.chain(e, thisLevel[node]) if node in thisLevel else e
        for q in it:
          changelvl, isnew = node in thisLevel and q in thisLevel[node], not q in bfs_tree.pred
          if isnew: bfs_tree.add_node(q)
          if not q in monitor and changelvl and (bfs_tree.pred[q] != node or bfs_tree.pred[q] == bfs_tree.virtual_root):
            if bfs_tree.pred[q] != bfs_tree.virtual_root or q in bfs_tree.root_succ: bfs_tree.remove_edge(bfs_tree.pred[q], q, delay_redepth=True)
            bfs_tree.add_edge(node, q, delay_redepth=True); bfs_tree.level[q] = lvl
          elif q in monitor: bfs_tree.level[q] = lvl
          bfs_int[q] = p
          bfs_revint[p] = q
          p += 1
          if changelvl or q in monitor:
            #any changes that occur requires the successors of the whole subtree to be scanned
            for z in succ[q]:
              if z == q or z in exclude: continue
              reparent = not z in bfs_tree.level or bfs_tree.pred[z] == q or bfs_tree.level[z] > lvl + 1 or bfs_tree.level[z] == lvl + 1 and (bfs_revint[bfs_int[bfs_tree.pred[z]]] != bfs_tree.pred[z] or bfs_int[bfs_tree.pred[z]] > bfs_int[q] or node in thisLevel and bfs_tree.pred[z] in thisLevel[node])
              if reparent:
                par = q
                if z in bfs_tree.level and bfs_tree.level[z] == lvl:
                  if not par in thisLevel: thisLevel[par] = set()
                  thisLevel[par].add(z)
                else:
                  if not par in nextLevel: nextLevel[par] = set()
                  if z in bfs_tree.pred and bfs_tree.pred[z] == par: monitor.add(z)
                  else: nextLevel[par].add(z)
                exclude.add(z)
      start += 1
    if lvl < len(bfs_level): bfs_level[lvl] = p - 1
    elif newnode and lvl >= len(bfs_level)-1: bfs_level.append(p-1)
    if len(nextLevel) != 0 or newnode and p - 1 != len(bfs_int): pass #or newnode
    elif p - 1 == len(bfs_revint): del bfs_level[lvl+1:]; break
    elif p - 1 == bfs_level[lvl - 1]: del bfs_level[lvl:]; break
    start, end = nextstart, p - 1
    thisLevel = nextLevel; nextLevel = dict()
    lvl += 1


# ═════════════════════════════════════════════════════════════════════════════
# Certificate-integrated incremental addition (M3/M5)
# ═════════════════════════════════════════════════════════════════════════════

def do_inc_add_edge_cert(succ, pred, bfs_tree, bfs_int, bfs_revint,
                         bfs_level, x, y, cert):
    """
    Add edge x->y (already added to succ/pred by the caller),
    maintaining order, BFS tree, levels, bfs_level and the certificate.
    Handles distance decreases, newly reachable residue and brand-new vertices
    uniformly.
    """
    virtual_root = bfs_tree.virtual_root

    # brand-new vertices join the maintained residue chain first, so
    # the tree matches a rebuild even on the no-op paths below
    cert.register_vertex(x)
    cert.register_vertex(y)

    # ── Trivial cases: the edge does not participate in the refinement ─
    if x == y or x not in bfs_int:
        return                # self-loop / unreachable pivot: no change
    if y in bfs_int and bfs_int[x] > bfs_int[y]:
        return                # x popped after y: pivot x never acts on y
    T = bfs_int[x]

    # ── Locate y's cell at time T (before paying for the fringe, so a
    #    duplicate insertion is rejected cheaply) ──────────────────────
    ycell = cert.cell_at_time(y, T)
    if ycell.side == "hit" and ycell.pivot == x and ycell.time == T:
        return                # edge already reflected (defensive)

    residue_anchor = cert.residue_anchor(T)

    # ── Pass 1a: fringe reconstruction at time T ──────────────────────
    groups, gidx = fringe_at(cert, bfs_int, bfs_revint, T)

    # ── Pass 1b: the boundary correction — pivot x NOW hits y ────────
    gi = gidx[id(ycell)]
    if ycell.side == "miss" and ycell.pivot == x and ycell.time == T:
        # event(x, C) exists; y moves miss -> hit.  The hit side always
        # has unpopped-at-T members (hits are created non-empty).
        C = ycell.parent
        hitc = C.children[0]
        hi = gidx[id(hitc)]
        groups[gi][1].remove(y)
        if not groups[gi][1]:
            # miss side becomes an EMPTY-miss: the event REMAINS (a
            # rebuild records empty-miss events — x now hits all of C);
            # the miss group dies but the cell stays in the tree,
            # cleared of its stale (> T) subtree.
            groups[gi][0] = None       # dead group
            ycell.children = []
            ycell.members = []
        groups[hi][1].append(y)        # y followed all hit members in σ
    else:
        # no event recorded: x previously missed ALL of y's cell (it
        # cannot have hit all — y was not hit; singleton hits ARE
        # recorded).  Under G' y is the sole hit: the event now exists,
        # hit group placed BEFORE the rest (empty-miss if y was alone).
        D = ycell
        hitc = Cell(D, x, "hit", T)
        missc = Cell(D, x, "miss", T)
        D.children = [hitc, missc]
        D.members = []                 # D is internal now (was residue/leaf)
        rest = [v for v in groups[gi][1] if v != y]
        groups[gi][0] = missc if rest else None
        groups[gi][1] = rest
        groups.insert(gi, [hitc, [y]])

    # ── Pass 1c: tree pre-step for y (parent invariant) ───────────────
    # x is a prefix pivot, so y's first prior-pred may become x; the
    # resume cannot fix this (x pops before the resume starts).
    par = bfs_tree.pred.get(y)
    if par is None:
        # residue or brand-new vertex: enters the tree under x
        bfs_tree.add_node(y)
        bfs_tree.add_edge(x, y, delay_redepth=True)
        bfs_tree.level[y] = bfs_tree.level[x] + 1
    else:
        par_pos = 1 if par == virtual_root else bfs_int[par]
        if T < par_pos:
            # x precedes y's old first prior-pred (which, being beaten
            # by a prefix pivot, was y's overall first): reparent
            bfs_tree.remove_edge(par, y, delay_redepth=True)
            bfs_tree.add_edge(x, y, delay_redepth=True)
            bfs_tree.level[y] = bfs_tree.level[x] + 1

    # ── Pass 1d + Pass 2 + cleanup: shared resume machinery ──────────
    resume_replay(succ, pred, bfs_tree, bfs_int, bfs_revint, bfs_level,
                  cert, groups, T, residue_anchor)


# ═════════════════════════════════════════════════════════════════════════════
# Unified entry point
# ═════════════════════════════════════════════════════════════════════════════

def do_inc_add_edge(succ, bfs_tree, bfs_int, bfs_revint, bfs_level,
                    x, y, is_lex=None, pred=None):
    """Add edge x->y (caller already updated succ, and pred if given).
    is_lex=None: nolex reference behavior.  is_lex=Certificate: full
    lex order + certificate maintenance (requires pred)."""
    if is_lex is None:
        do_inc_add_edge_nolex(succ, bfs_tree, bfs_int, bfs_revint,
                              bfs_level, x, y)
    else:
        assert pred is not None, "cert path requires pred"
        do_inc_add_edge_cert(succ, pred, bfs_tree, bfs_int, bfs_revint,
                             bfs_level, x, y, is_lex)


# ═════════════════════════════════════════════════════════════════════════════
# M3/M5 test suite: differential validation against from-scratch state
# ═════════════════════════════════════════════════════════════════════════════

def _apply_addition(succ, pred, eT, bi, br, bl, cert, x, y):
    from adjacency import LinkedAdjacency
    succ.setdefault(x, LinkedAdjacency()).add(y)
    pred.setdefault(y, LinkedAdjacency()).add(x)
    succ.setdefault(y, LinkedAdjacency())
    pred.setdefault(x, LinkedAdjacency())
    do_inc_add_edge(succ, eT, bi, br, bl, x, y, is_lex=cert, pred=pred)


def test_exhaustive_single(max_n=4, progress=True):
    """Every digraph n <= max_n, every single NON-edge addition
    (including self-loops as no-op checks)."""
    from bfs_dec import _init_state, _validate_state
    for n in range(1, max_n + 1):
        count = 0
        for g in graph.enum_digraphs(n):
            count += 1
            if progress and count % 10000 == 0:
                print(f"  n={n}: {count} graphs...")
            non_edges = [(a, b) for a in g for b in g
                         if b not in g[a]]
            for (ex, ey) in non_edges:
                succ, pred, eT, bi, br, bl, cert = _init_state(g)
                ctx = f"g={g}, add=({ex},{ey})"
                try:
                    _apply_addition(succ, pred, eT, bi, br, bl, cert,
                                    ex, ey)
                    _validate_state(succ, pred, eT, bi, br, bl, cert, ctx)
                except Exception:
                    print(f"  FAIL: {ctx}")
                    raise
        print(f"  n={n}: {count} graphs, all single additions OK")


def test_exhaustive_pairs(max_n=3):
    """Every digraph n <= max_n, every ORDERED pair of additions."""
    from bfs_dec import _init_state, _validate_state
    for n in range(1, max_n + 1):
        count = 0
        for g in graph.enum_digraphs(n):
            count += 1
            non_edges = [(a, b) for a in g for b in g if b not in g[a]]
            for e1 in non_edges:
                for e2 in non_edges:
                    if e1 == e2:
                        continue
                    succ, pred, eT, bi, br, bl, cert = _init_state(g)
                    ctx = f"g={g}, add {e1} then {e2}"
                    try:
                        _apply_addition(succ, pred, eT, bi, br, bl, cert,
                                        *e1)
                        _validate_state(succ, pred, eT, bi, br, bl, cert,
                                        ctx)
                        _apply_addition(succ, pred, eT, bi, br, bl, cert,
                                        *e2)
                        _validate_state(succ, pred, eT, bi, br, bl, cert,
                                        ctx)
                    except Exception:
                        print(f"  FAIL: {ctx}")
                        raise
        print(f"  n={n}: {count} graphs, all addition pairs OK")


def test_full_buildup_exhaustive(max_n=3, orders_per_graph=3, seed=42):
    """Every digraph n <= max_n: build it edge by edge from the empty
    graph (vertices present) in random orders, validating every op."""
    import random as _random
    from bfs_dec import _init_state, _validate_state
    rng = _random.Random(seed)
    for n in range(1, max_n + 1):
        count = 0
        for g in graph.enum_digraphs(n):
            count += 1
            edges = [(a, b) for a in g for b in g[a]]
            if not edges:
                continue
            empty = {v: set() for v in g}
            for _ in range(orders_per_graph):
                order = edges[:]
                rng.shuffle(order)
                succ, pred, eT, bi, br, bl, cert = _init_state(empty)
                for k, (ex, ey) in enumerate(order):
                    ctx = f"g={g}, buildup {order[:k + 1]}"
                    try:
                        _apply_addition(succ, pred, eT, bi, br, bl, cert,
                                        ex, ey)
                        _validate_state(succ, pred, eT, bi, br, bl, cert,
                                        ctx)
                    except Exception:
                        print(f"  FAIL: {ctx}")
                        raise
        print(f"  n={n}: {count} graphs, full buildups OK")


def test_brand_new_nodes(max_n=3, seed=42):
    """Every digraph n <= max_n: start from {root} ONLY (other vertices
    absent from succ entirely) and grow the graph edge by edge —
    exercises Certificate.register_vertex incl. rootsplit surgery."""
    import random as _random
    from bfs_dec import _init_state, _validate_state
    rng = _random.Random(seed)
    for n in range(1, max_n + 1):
        count = 0
        for g in graph.enum_digraphs(n):
            count += 1
            edges = [(a, b) for a in g for b in g[a]]
            if not edges:
                continue
            order = edges[:]
            rng.shuffle(order)
            succ, pred, eT, bi, br, bl, cert = _init_state({1: set()})
            for k, (ex, ey) in enumerate(order):
                ctx = f"g={g}, growth {order[:k + 1]}"
                try:
                    _apply_addition(succ, pred, eT, bi, br, bl, cert,
                                    ex, ey)
                    _validate_state(succ, pred, eT, bi, br, bl, cert, ctx)
                except Exception:
                    print(f"  FAIL: {ctx}")
                    raise
        print(f"  n={n}: {count} graphs, brand-new-node growth OK")


def test_toggle_pairs(max_n=3):
    """Every digraph n <= max_n, every ordered MIXED pair of updates:
    each insertion of an absent arc followed by each deletion of a
    then-present arc, and each deletion followed by each insertion of a
    then-absent arc.  The second op ranges over the post-first-op edge
    set, so re-deleting a just-inserted arc and re-inserting a
    just-deleted arc (toggles) are included.  Complements the
    same-type pair suites here and in bfs_dec.py: together they cover
    all four ordered type combinations exhaustively."""
    from bfs_dec import _init_state, _validate_state, _apply_removal
    for n in range(1, max_n + 1):
        count = pairs = 0
        for g in graph.enum_digraphs(n):
            count += 1
            present0 = [(a, b) for a in g for b in g[a]]
            absent0 = [(a, b) for a in g for b in g if b not in g[a]]
            for e1 in absent0:                      # add then delete
                for e2 in present0 + [e1]:
                    succ, pred, eT, bi, br, bl, cert = _init_state(g)
                    ctx = f"g={g}, add {e1} then del {e2}"
                    try:
                        _apply_addition(succ, pred, eT, bi, br, bl, cert,
                                        *e1)
                        _validate_state(succ, pred, eT, bi, br, bl, cert,
                                        ctx)
                        _apply_removal(succ, pred, eT, bi, br, bl, cert,
                                       *e2)
                        _validate_state(succ, pred, eT, bi, br, bl, cert,
                                        ctx)
                    except Exception:
                        print(f"  FAIL: {ctx}")
                        raise
                    pairs += 1
            for e1 in present0:                     # delete then add
                for e2 in absent0 + [e1]:
                    succ, pred, eT, bi, br, bl, cert = _init_state(g)
                    ctx = f"g={g}, del {e1} then add {e2}"
                    try:
                        _apply_removal(succ, pred, eT, bi, br, bl, cert,
                                       *e1)
                        _validate_state(succ, pred, eT, bi, br, bl, cert,
                                        ctx)
                        _apply_addition(succ, pred, eT, bi, br, bl, cert,
                                        *e2)
                        _validate_state(succ, pred, eT, bi, br, bl, cert,
                                        ctx)
                    except Exception:
                        print(f"  FAIL: {ctx}")
                        raise
                    pairs += 1
        print(f"  n={n}: {count} graphs, {pairs} mixed pairs OK")


def test_new_vertex_after_deletion(max_n=3):
    """Reviewer-identified family: attach a brand-new vertex, delete an
    arc (which may collapse events and restructure the never-hit
    residue chain), then attach ANOTHER brand-new vertex.  Exercises
    the Certificate._residue_tip invalidation invariant — without it,
    the second registration can append to a detached subtree node.
    Loopless graphs (self-loop robustness is covered elsewhere)."""
    from bfs_dec import _init_state, _validate_state, _apply_removal
    for n in range(1, max_n + 1):
        count = seqs = 0
        for g in graph.enum_digraphs(n):
            if any(a in g[a] for a in g):
                continue
            count += 1
            edges = [(a, b) for a in g for b in g[a]]
            if not edges:
                continue
            verts = sorted(g)
            u, s2 = n + 1, n + 2
            for (dx, dy) in edges:
                for w1 in verts:
                    for first in ((u, w1), (w1, u)):
                        for w2 in verts + [u]:
                            for second in ((s2, w2), (w2, s2)):
                                st = _init_state(g)
                                succ, pred, eT, bi, br, bl, cert = st
                                ctx = (f"g={g}, add {first}, "
                                       f"del ({dx},{dy}), add {second}")
                                try:
                                    _apply_addition(succ, pred, eT, bi,
                                                    br, bl, cert, *first)
                                    _validate_state(succ, pred, eT, bi,
                                                    br, bl, cert, ctx)
                                    _apply_removal(succ, pred, eT, bi,
                                                   br, bl, cert, dx, dy)
                                    _validate_state(succ, pred, eT, bi,
                                                    br, bl, cert, ctx)
                                    _apply_addition(succ, pred, eT, bi,
                                                    br, bl, cert,
                                                    *second)
                                    _validate_state(succ, pred, eT, bi,
                                                    br, bl, cert, ctx)
                                except Exception:
                                    print(f"  FAIL: {ctx}")
                                    raise
                                seqs += 1
        print(f"  n={n}: {count} loopless graphs, "
              f"{seqs} new-vertex/deletion/new-vertex sequences OK")


def test_residue_tip_regression():
    """Directed regression for the exact reviewer staleness scenario:
    r->y with unreachable z; inert new-vertex arc q->z caches the
    residue tip; deleting r->y collapses the root hit event and
    detaches the cached subtree; a further new-vertex arc s->z must
    land in the CURRENT tree, not the detached node."""
    from bfs_dec import _init_state, _validate_state, _apply_removal
    g = {1: {2}, 2: set(), 3: set()}
    succ, pred, eT, bi, br, bl, cert = _init_state(g)
    _apply_addition(succ, pred, eT, bi, br, bl, cert, 4, 3)
    _validate_state(succ, pred, eT, bi, br, bl, cert, "tip: after 4->3")
    _apply_removal(succ, pred, eT, bi, br, bl, cert, 1, 2)
    _validate_state(succ, pred, eT, bi, br, bl, cert, "tip: after del")
    _apply_addition(succ, pred, eT, bi, br, bl, cert, 5, 3)
    _validate_state(succ, pred, eT, bi, br, bl, cert, "tip: after 5->3")
    print("  residue-tip staleness regression OK")


def test_random_buildup(num_graphs=200, max_nodes=18, seed=42):
    """Random digraphs assembled edge by edge, validating every op."""
    import random as _random
    from bfs_dec import _init_state, _validate_state
    rng = _random.Random(seed)
    for i in range(num_graphs):
        n = rng.randint(2, max_nodes)
        gs = {v: set() for v in range(1, n + 1)}
        for _ in range((n * n) >> 1):
            gs[rng.randint(1, n)].add(rng.randint(1, n))
        edges = [(a, b) for a in gs for b in gs[a]]
        rng.shuffle(edges)
        succ, pred, eT, bi, br, bl, cert = _init_state(
            {v: set() for v in gs})
        for k, (ex, ey) in enumerate(edges):
            ctx = f"random {i}, g={gs}, step {k}: add ({ex},{ey})"
            try:
                _apply_addition(succ, pred, eT, bi, br, bl, cert, ex, ey)
                _validate_state(succ, pred, eT, bi, br, bl, cert, ctx)
            except Exception:
                print(f"  FAIL: {ctx}")
                raise
        if (i + 1) % 50 == 0:
            print(f"  {i + 1}/{num_graphs} random buildups...")
    print(f"  {num_graphs} random buildups OK")


def test_mixed_ops(num_graphs=150, max_nodes=18, ops_per_graph=40,
                   seed=42):
    """Random interleaved additions and removals, validating every op —
    cross-compatibility of the incremental and decremental paths."""
    import random as _random
    from bfs_dec import (_init_state, _validate_state,
                         do_dec_remove_edge)
    rng = _random.Random(seed)
    for i in range(num_graphs):
        n = rng.randint(3, max_nodes)
        gs = {v: set() for v in range(1, n + 1)}
        for _ in range((n * n) >> 2):
            gs[rng.randint(1, n)].add(rng.randint(1, n))
        succ, pred, eT, bi, br, bl, cert = _init_state(gs)
        history = []
        for k in range(ops_per_graph):
            present = [(a, b) for a in succ for b in succ[a]]
            absent = [(a, b) for a in succ for b in succ
                      if b not in succ[a]]
            if absent and (not present or rng.random() < 0.5):
                ex, ey = rng.choice(absent)
                history.append(("add", ex, ey))
                ctx = f"mixed {i}, g0={gs}, ops={history}"
                try:
                    _apply_addition(succ, pred, eT, bi, br, bl, cert,
                                    ex, ey)
                    _validate_state(succ, pred, eT, bi, br, bl, cert, ctx)
                except Exception:
                    print(f"  FAIL: {ctx}")
                    raise
            elif present:
                ex, ey = rng.choice(present)
                history.append(("del", ex, ey))
                ctx = f"mixed {i}, g0={gs}, ops={history}"
                try:
                    succ[ex].discard(ey)
                    pred[ey].discard(ex)
                    do_dec_remove_edge(succ, pred, eT, bi, br, bl,
                                       ex, ey, is_lex=cert)
                    _validate_state(succ, pred, eT, bi, br, bl, cert, ctx)
                except Exception:
                    print(f"  FAIL: {ctx}")
                    raise
        if (i + 1) % 50 == 0:
            print(f"  {i + 1}/{num_graphs} mixed sequences...")
    print(f"  {num_graphs} mixed add/remove sequences OK")


if __name__ == "__main__":
    print("=" * 70)
    print("M3/M5: certificate-integrated incremental lex BFS")
    print("=" * 70)

    print("\n[1/8] Exhaustive single additions (all digraphs n<=4)")
    test_exhaustive_single(max_n=4)

    print("\n[2/8] Exhaustive addition pairs (all digraphs n<=3)")
    test_exhaustive_pairs(max_n=3)

    print("\n[3/8] Exhaustive full buildups from empty (all digraphs n<=3)")
    test_full_buildup_exhaustive(max_n=3)

    print("\n[4/8] Brand-new-node growth from {root} (all digraphs n<=3)")
    test_brand_new_nodes(max_n=3)

    print("\n[5/8] Exhaustive mixed pairs add/del + del/add incl. "
          "toggles (all digraphs n<=3)")
    test_toggle_pairs(max_n=3)

    print("\n[6/8] New-vertex / deletion / new-vertex sequences "
          "(loopless n<=3) + residue-tip regression")
    test_residue_tip_regression()
    test_new_vertex_after_deletion(max_n=3)

    print("\n[7/8] Random buildups (200 graphs n<=18, validate every op)")
    test_random_buildup()

    print("\n[8/8] Mixed add/remove sequences (150 graphs n<=18)")
    test_mixed_ops()

    print("\n" + "=" * 70)
    print("ALL INCREMENTAL TESTS PASSED")
    print("=" * 70)
