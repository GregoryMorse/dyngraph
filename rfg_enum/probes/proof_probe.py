"""Machine checks for the new proof toolkit (dominator calculus) and a probe
for the one remaining gap-claim in the RET/peel (=>) direction.

Graph representation: rows[i] = out-neighbour bitmask, n vertices, no
self-loops.  Reducibility oracle: rfg_enum.core._mask_reducible-style T1/T2
on rows (we re-implement locally to avoid mask conversions).
"""
import sys, itertools, time
sys.path.insert(0, r"d:\Source\Repos\dyngraph")


def sccs(rows, n, alive):
    """Tarjan on the induced subgraph 'alive' (bitmask). Returns list of
    bitmasks."""
    index = {}
    low = {}
    stack = []
    onstk = set()
    out = []
    cnt = [0]
    sys.setrecursionlimit(10000)

    def strong(v):
        index[v] = low[v] = cnt[0]; cnt[0] += 1
        stack.append(v); onstk.add(v)
        m = rows[v] & alive
        while m:
            w = (m & -m).bit_length() - 1
            m &= m - 1
            if w not in index:
                strong(w)
                low[v] = min(low[v], low[w])
            elif w in onstk:
                low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            comp = 0
            while True:
                w = stack.pop(); onstk.discard(w)
                comp |= 1 << w
                if w == v: break
            out.append(comp)

    m = alive
    while m:
        v = (m & -m).bit_length() - 1
        m &= m - 1
        if v not in index: strong(v)
    return out


def reducible(rows, n, h, alive=None):
    """T1/T2 collapsibility of the flow graph (alive, h); vertices of alive
    not reachable from h make it NOT a flow graph -- caller ensures."""
    if alive is None: alive = (1 << n) - 1
    rr = list(rows)
    live = alive
    hb = 1 << h
    while live != hb:
        prog = False
        av = live & ~hb
        while av:
            v = (av & -av).bit_length() - 1
            av &= av - 1
            vb = 1 << v
            p = cntp = 0
            uu = live & ~vb
            while uu:
                u = (uu & -uu).bit_length() - 1
                uu &= uu - 1
                if rr[u] & vb:
                    p = u; cntp += 1
                    if cntp > 1: break
            if cntp == 0:
                return False  # unreachable piece (not a flow graph)
            if cntp == 1:
                rr[p] = (rr[p] | (rr[v] & live)) & ~vb & ~(1 << p)
                live &= ~vb
                prog = True
        if not prog:
            return False
    return True


def reach(rows, n, src_mask, alive):
    r = src_mask & alive
    while True:
        nr = r
        m = r
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            nr |= rows[v] & alive
        if nr == r: return r
        r = nr


def strong_graphs(n):
    """All strongly connected digraphs on n labeled vertices, no loops."""
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    for bits in range(1 << len(pairs)):
        rows = [0] * n
        b = bits
        for (i, j) in pairs:
            if b & 1: rows[i] |= 1 << j
            b >>= 1
        full = (1 << n) - 1
        if reach(rows, n, 1, full) != full: continue
        # strong iff also co-reachable: reverse reach from 0
        rev = [0] * n
        for i in range(n):
            m = rows[i]
            while m:
                j = (m & -m).bit_length() - 1
                m &= m - 1
                rev[j] |= 1 << i
        if reach(rev, n, 1, full) != full: continue
        yield rows


def entry_targets(rows, n, comp, extra_src_mask, alive):
    """Vertices of comp receiving an edge from (alive|extra)\\comp."""
    tg = 0
    srcs = (alive | extra_src_mask) & ~comp
    m = srcs
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        tg |= rows[u] & comp
    return tg


def popcount(x): return bin(x).count("1")


def test_T1_hier(nmax=5):
    """HIER: for reducible (D,h): recursive unique targets; header dominates;
    and SCCs of S - e_S coincide with SCCs of D - e_S inside S."""
    bad = 0
    for n in range(2, nmax + 1):
        for rows in strong_graphs(n):
            full = (1 << n) - 1
            for h in range(n):
                if not reducible(rows, n, h): continue
                # walk hierarchy
                stack = [(full & ~(1 << h), 1 << h)]
                while stack:
                    region, root_mask = stack.pop()
                    for comp in sccs(rows, n, region):
                        tg = entry_targets(rows, n, comp, full & ~region,
                                           region)
                        if popcount(tg) != 1:
                            bad += 1; continue
                        e = tg.bit_length() - 1
                        # dominance of e over comp w.r.t. h: remove e,
                        # nothing in comp reachable from h
                        alive = full & ~(1 << e)
                        r = reach(rows, n, 1 << h, alive)
                        if r & comp & ~(1 << e):
                            bad += 1
                        # SCC coincidence: SCCs of comp-e == SCCs of
                        # (D - e) restricted to comp
                        inner = sccs(rows, n, comp & ~(1 << e))
                        outer = [c for c in sccs(rows, n, full & ~(1 << e))
                                 if c & comp]
                        if sorted(inner) != sorted(outer):
                            bad += 1
                        if popcount(comp) > 1:
                            stack.append((comp & ~(1 << e), 1 << e))
        print("T1 HIER n=%d bad=%d" % (n, bad), flush=True)
    return bad == 0


def flat_strong_graphs(n):
    """Strong digraphs, vertex 0 = h, D - 0 acyclic."""
    for rows in strong_graphs(n):
        if any(c & ~1 and popcount(c) > 1
               for c in sccs(rows, n, ((1 << n) - 1) & ~1)):
            continue
        yield rows


def test_T2_cocone(nmax=5):
    """Flat D (h=0), any x != 0: no edge from the co-cone (reachable from h
    avoiding x, but reaching h only via x) into T_h (SCC of h in D-x)."""
    bad = 0
    for n in range(2, nmax + 1):
        for rows in flat_strong_graphs(n):
            full = (1 << n) - 1
            rev = [0] * n
            for i in range(n):
                m = rows[i]
                while m:
                    j = (m & -m).bit_length() - 1
                    m &= m - 1
                    rev[j] |= 1 << i
            for x in range(1, n):
                alive = full & ~(1 << x)
                rfrom = reach(rows, n, 1, alive)
                rto = reach(rev, n, 1, alive)
                th = rfrom & rto  # SCC of h in D-x (as vertex set)
                cocone = rfrom & ~rto & ~(1 << x)
                m = cocone
                while m:
                    v = (m & -m).bit_length() - 1
                    m &= m - 1
                    if rows[v] & th & ~1:
                        pass
                    if rows[v] & th:
                        bad += 1
        print("T2 co-cone n=%d bad=%d" % (n, bad), flush=True)
    return bad == 0


def test_T3_gap(nmax=5):
    """GAP probe for RET/peel(=>): D reducible at h AND at x (x in block B
    of D-h, x != b).  T_D = SCC of h in D-x with b in T_D.  Scenario that
    would break unique targets of the r-block of B^r - x:
      (alpha) some edge s -> k with s in (B \\ T_D) or s = x, k in B cap T_D
              [a B^r-visible entry into T cap B]
      (beta)  some exit u in B \\ T_D \\ {x} with an external out-edge
              [a dying exit: u -> r becomes a second entry target]
    Expect ZERO instances; print any near-misses."""
    inst = 0
    for n in range(3, nmax + 1):
        for rows in strong_graphs(n):
            full = (1 << n) - 1
            rev = [0] * n
            for i in range(n):
                m = rows[i]
                while m:
                    j = (m & -m).bit_length() - 1
                    m &= m - 1
                    rev[j] |= 1 << i
            for h in range(n):
                if not reducible(rows, n, h): continue
                for B in sccs(rows, n, full & ~(1 << h)):
                    if popcount(B) < 2: continue
                    tg = entry_targets(rows, n, B, 1 << h, full & ~(1 << h))
                    b = tg.bit_length() - 1
                    m2 = B & ~(1 << b)
                    while m2:
                        x = (m2 & -m2).bit_length() - 1
                        m2 &= m2 - 1
                        if not reducible(rows, n, x): continue
                        alive = full & ~(1 << x)
                        rfrom = reach(rows, n, 1 << h, alive)
                        rto = reach(rev, n, 1 << h, alive)
                        td = rfrom & rto
                        if not (td >> b) & 1: continue
                        # (alpha)
                        alpha = False
                        srcs = ((B & ~td) | (1 << x)) & ~(1 << x) | (1 << x)
                        mm = srcs
                        while mm:
                            s = (mm & -mm).bit_length() - 1
                            mm &= mm - 1
                            if rows[s] & td & B:
                                alpha = True; break
                        if not alpha: continue
                        # (beta)
                        mm = B & ~td & ~(1 << x)
                        while mm:
                            u = (mm & -mm).bit_length() - 1
                            mm &= mm - 1
                            if rows[u] & ~B & ~(0):
                                if rows[u] & (full & ~B):
                                    inst += 1
                                    print("GAP INSTANCE n=%d rows=%s h=%d "
                                          "B=%x b=%d x=%d u=%d"
                                          % (n, rows, h, B, b, x, u),
                                          flush=True)
                                    break
        print("T3 gap n=%d instances=%d" % (n, inst), flush=True)
    return inst == 0


def sem_cond(rows, n):
    full = (1 << n) - 1
    for x in range(n):
        alive = full & ~(1 << x)
        for comp in sccs(rows, n, alive):
            tg = entry_targets(rows, n, comp, 1 << x, alive)
            if popcount(tg) > 1:
                return False
    return True


def test_T4_semrev(nmax=5):
    """SEM(D) <=> SEM(D reversed)."""
    bad = 0
    for n in range(2, nmax + 1):
        for rows in strong_graphs(n):
            rev = [0] * n
            for i in range(n):
                m = rows[i]
                while m:
                    j = (m & -m).bit_length() - 1
                    m &= m - 1
                    rev[j] |= 1 << i
            if sem_cond(rows, n) != sem_cond(rev, n):
                bad += 1
                print("T4 MISMATCH", n, rows, flush=True)
        print("T4 sem-reversal n=%d bad=%d" % (n, bad), flush=True)
    return bad == 0


if __name__ == "__main__":
    t0 = time.time()
    ok1 = test_T1_hier(5)
    ok2 = test_T2_cocone(5)
    ok3 = test_T3_gap(5)
    ok4 = test_T4_semrev(5)
    print("RESULTS hier=%s cocone=%s gap=%s semrev=%s  (%.0fs)"
          % (ok1, ok2, ok3, ok4, time.time() - t0), flush=True)
