#!/usr/bin/env python3
"""Count-certified sibling order under deletions: flat-regime prototype.

Model.  One flat piece: a root R and vertices 0..k-1 whose immediate
dominator is R.  Edges are R->v ("direct", written (-1, v)) and u->v.
A sibling order is VALID when every vertex has a direct edge, or an
in-neighbour earlier in the order AND an in-neighbour later in it.  A valid
order is a low-high order, hence a certificate that the piece is flat.

Regime.  Only deletions that keep the piece flat are played.  No dominator
depth rises, so nothing in the classical account pays for work here.  A
deletion that leaves the current order valid costs nothing.  Otherwise an
EXACT search returns a valid order differing from the old one by a
minimum-weight set of moved vertices (weight = current degree).  That is
the myopically optimal repair, not a proposed data structure: it shows what
any order-based scheme is forced to pay one step at a time.

The adversary picks the flat-preserving deletion with the largest immediate
repair cost.  Among equal costs it prefers the deletion leaving the most
vertices with a single low or single high supporter, then a seeded choice.

Nothing here is a proof.  Flatness is rechecked from the definition after
every step (reachability avoiding each single vertex), independently of the
order, and the order is rechecked against the graph.
"""

import argparse
import json
import random
import sys


def popcount(x):
    return bin(x).count("1")


def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b


class Piece:
    def __init__(self, k, direct, edges):
        self.k = k
        self.direct = [False] * k
        self.inm = [0] * k
        self.outm = [0] * k
        self.extra = [0] * k
        self.alive = (1 << k) - 1
        self.cnt = {}
        for v in direct:
            self.add((-1, v))
        for e in edges:
            self.add(e)

    def add(self, e):
        u, v = e
        self.cnt[e] = self.cnt.get(e, 0) + 1
        if u < 0:
            self.direct[v] = True
        else:
            self.inm[v] |= 1 << u
            self.outm[u] |= 1 << v

    def remove(self, e):
        """Delete one copy; the pair disappears with its last copy."""
        u, v = e
        left = self.cnt[e] - 1
        if left:
            self.cnt[e] = left
            return
        del self.cnt[e]
        if u < 0:
            self.direct[v] = False
        else:
            self.inm[v] &= ~(1 << u)
            self.outm[u] &= ~(1 << v)

    def kill(self, v):
        """Drop v and every edge at v from the piece."""
        for e in [e for e in self.cnt if v in e]:
            self.cnt[e] = 1
            self.remove(e)
        self.alive &= ~(1 << v)
        self.extra[v] = 0

    def copy(self):
        h = Piece(self.k, [], [])
        h.direct = list(self.direct)
        h.inm = list(self.inm)
        h.outm = list(self.outm)
        h.extra = list(self.extra)
        h.alive = self.alive
        h.cnt = dict(self.cnt)
        if hasattr(self, "names"):
            h.names = self.names
        return h

    def key(self):
        return (tuple(self.direct), tuple(self.inm))

    def edges(self):
        out = [(-1, v) for v in range(self.k) if self.direct[v]]
        for u in range(self.k):
            m = self.outm[u]
            while m:
                b = m & -m
                out.append((u, b.bit_length() - 1))
                m ^= b
        return out

    def size(self):
        return sum(self.cnt.values())

    def deg(self, v):
        return sum(c for e, c in self.cnt.items() if v in e) + self.extra[v]

    def reach(self, ban):
        seen = 0
        for v in range(self.k):
            if self.direct[v]:
                seen |= 1 << v
        seen &= ~ban
        todo = seen
        while todo:
            b = todo & -todo
            todo ^= b
            new = self.outm[b.bit_length() - 1] & ~ban & ~seen
            seen |= new
            todo |= new
        return seen

    def is_flat(self):
        full = self.alive
        if self.reach(0) != full:
            return False
        for w in bits(full):
            if self.reach(1 << w) != full ^ (1 << w):
                return False
        return True

    def valid(self, order):
        seen = 0
        for v in order:
            if not self.direct[v] and not self.inm[v] & seen:
                return False
            seen |= 1 << v
        seen = 0
        for v in reversed(order):
            if not self.direct[v] and not self.inm[v] & seen:
                return False
            seen |= 1 << v
        return True

    def slack(self, order):
        """Per vertex (low supporters, high supporters); direct = k each."""
        below = 0
        lo = {}
        for v in order:
            lo[v] = self.k if self.direct[v] else popcount(self.inm[v] & below)
            below |= 1 << v
        above = 0
        hi = {}
        for v in reversed(order):
            hi[v] = self.k if self.direct[v] else popcount(self.inm[v] & above)
            above |= 1 << v
        return lo, hi

    def fragile(self, order):
        lo, hi = self.slack(order)
        return sum((lo[v] == 1) + (hi[v] == 1) for v in order)


def placements(fixed, movers):
    """Every interleaving of the movers into the fixed sequence, once each."""
    if not movers:
        yield tuple(fixed)
        return
    v = movers[0]
    rest = movers[1:]
    for i in range(len(fixed) + 1):
        yield from placements(fixed[:i] + [v] + fixed[i:], rest)


def robust_key(g, order):
    lo, hi = g.slack(order)
    mins = [min(lo[v], hi[v]) for v in order]
    return (min(mins), sum(mins))


def tie_key(g, old, new, tie):
    """Larger is better.  'minflips' = fewest inverted pairs versus old."""
    if tie == "robust":
        return robust_key(g, new)
    pos = {v: i for i, v in enumerate(new)}
    inv = 0
    for i in range(len(old)):
        pi = pos[old[i]]
        for j in range(i + 1, len(old)):
            if pos[old[j]] < pi:
                inv += 1
    return (-inv,)


def min_repair(g, order, tie, max_movers):
    """Minimum-weight mover set and a valid order realising it."""
    k = g.k
    w = [g.deg(v) for v in range(k)]
    subsets = []
    for mask in range(1, 1 << k):
        size = popcount(mask)
        if size > max_movers:
            continue
        subsets.append((sum(w[v] for v in range(k) if mask >> v & 1), size, mask))
    subsets.sort()
    best = None
    for cost, _size, mask in subsets:
        if best is not None and cost > best[0]:
            break
        fixed = [v for v in order if not mask >> v & 1]
        movers = [v for v in order if mask >> v & 1]
        for cand in placements(fixed, movers):
            if not g.valid(cand):
                continue
            if tie == "first":
                return cost, cand, mask
            key = tie_key(g, order, cand, tie)
            if best is None or key > best[3]:
                best = (cost, cand, mask, key)
    if best is None:
        raise RuntimeError("no repair within max_movers=%d" % max_movers)
    return best[0], best[1], best[2]


def first_violation(g, order):
    """(vertex, 'lo'|'hi', index) for a violated vertex with fewest in-edges."""
    best = None
    below = 0
    for i, v in enumerate(order):
        if not g.direct[v] and not g.inm[v] & below:
            c = popcount(g.inm[v])
            if best is None or c < best[0]:
                best = (c, v, "lo", i)
        below |= 1 << v
    above = 0
    for i in range(len(order) - 1, -1, -1):
        v = order[i]
        if not g.direct[v] and not g.inm[v] & above:
            c = popcount(g.inm[v])
            if best is None or c < best[0]:
                best = (c, v, "hi", i)
        above |= 1 << v
    return None if best is None else best[1:]


def min_repair_bb(g, order, tie, max_movers):
    """Branch and bound over 'who moves next'; same optimum as min_repair.

    Completeness.  Fix any valid target order and process its movers one at
    a time.  If some vertex f is violated in an intermediate arrangement,
    the target differs only by unprocessed movers, so either f itself is an
    unprocessed mover, or f stays put and an unprocessed in-neighbour of f
    ends on the missing side of f.  Both cases are branched on.
    """
    k = g.k
    w = [g.deg(v) for v in range(k)]
    best = [None, None, None, None]  # cost, order, mask, key

    def rec(cur, mask, cost, depth):
        viol = first_violation(g, cur)
        if viol is None:
            key = None if tie == "first" else tie_key(g, order, cur, tie)
            if (best[0] is None or cost < best[0]
                    or (tie != "first" and cost == best[0] and key > best[3])):
                best[0], best[1], best[2], best[3] = cost, tuple(cur), mask, key
            return
        if depth == max_movers:
            return
        f, side, fi = viol
        cands = []
        if not mask >> f & 1:
            cands.append(f)
        m = g.inm[f] & ~mask
        while m:
            b = m & -m
            cands.append(b.bit_length() - 1)
            m ^= b
        cands.sort(key=lambda x: (w[x], x))
        for x in cands:
            c = cost + w[x]
            if best[0] is not None and (c > best[0] or (c == best[0] and tie == "first")):
                continue
            xi = cur.index(x)
            rest = cur[:xi] + cur[xi + 1:]
            if x == f:
                slots = range(len(rest) + 1)
            else:
                fpos = rest.index(f)
                slots = range(fpos + 1) if side == "lo" else range(fpos + 1, len(rest) + 1)
            for i in slots:
                if x == f and i == xi:
                    continue
                rec(rest[:i] + [x] + rest[i:], mask | 1 << x, c, depth + 1)

    rec(list(order), 0, 0, 0)
    if best[0] is None:
        raise RuntimeError("no repair within max_movers=%d" % max_movers)
    return best[0], best[1], best[2]


def low_batches(g, order):
    """Delay each vertex to the first old prefix in which it is reachable.

    Scanning the old order bottom-up, a vertex joins as soon as it has a
    direct edge or an in-neighbour already joined.  The vertices joining at
    the same old position form a batch.  With no low violation every batch
    is a single vertex and the order is unchanged.
    """
    reach = 0
    pending = []
    batches = []
    for x in order:
        batch = []
        if g.direct[x] or g.inm[x] & reach:
            batch.append(x)
            reach |= 1 << x
        else:
            pending.append(x)
        grew = bool(batch)
        while grew and pending:
            grew = False
            for d in pending:
                if g.inm[d] & reach:
                    batch.append(d)
                    reach |= 1 << d
                    grew = True
            pending = [d for d in pending if not reach >> d & 1]
        if batch:
            batches.append(batch)
    if pending:
        raise RuntimeError("unreachable vertices: piece not flat")
    return batches


def batch_orders(g, batch, below, above, limit):
    """Valid internal orders of one batch, given the anchor masks."""
    out = []
    n = len(batch)
    bmask = 0
    for v in batch:
        bmask |= 1 << v

    def rec(seq, placed):
        if len(out) >= limit:
            return
        if len(seq) == n:
            out.append(tuple(seq))
            return
        for v in batch:
            if placed >> v & 1:
                continue
            if not g.direct[v]:
                if not g.inm[v] & (below | placed):
                    continue
                if not g.inm[v] & (above | (bmask & ~placed & ~(1 << v))):
                    continue
            seq.append(v)
            rec(seq, placed | 1 << v)
            seq.pop()

    rec([], 0)
    return out


def keep_set(old, new, w):
    """Max-weight set of vertices whose relative order is the same in both."""
    pos = {v: i for i, v in enumerate(old)}
    best = []
    for i, v in enumerate(new):
        bw, bset = w[v], 1 << v
        for j in range(i):
            if pos[new[j]] < pos[v] and best[j][0] + w[v] > bw:
                bw, bset = best[j][0] + w[v], best[j][1] | 1 << v
        best.append((bw, bset))
    return max(best)


def delay_order(g, src, w, limit=200):
    """Low-normalise 'src' (its high side must be valid).  (order, #delayed)."""
    full = (1 << g.k) - 1
    new = []
    below = 0
    delayed = 0
    for b in low_batches(g, src):
        bmask = 0
        for v in b:
            bmask |= 1 << v
        if len(b) == 1:
            new.append(b[0])
        else:
            delayed += len(b) - 1
            opts = batch_orders(g, b, below, full & ~below & ~bmask, limit)
            if not opts:
                raise RuntimeError("no internal order for batch %r" % (b,))
            old_in = [v for v in src if bmask >> v & 1]
            new.extend(max(opts, key=lambda o: keep_set(old_in, o, w)[0]))
        below |= bmask
    return tuple(new), delayed


LAST_CANON2 = [None, None]


def canon2_repair(g, order):
    """Cheaper of 'push dependents up' and 'pull an entry down'.

    For a low loss at y: (1) the delay rule; (2) for each in-neighbour c of
    y above y that already has a supporter below y, move c to just below y
    and then repair the high side by the mirrored delay rule.  After (2)
    the low side is valid, so the mirrored rule applies.  High losses are
    handled on the reversed order.  Returns (cost, order, movers, #cands).
    """
    k = g.k
    w = [g.deg(v) for v in range(k)]
    y, side, _i = first_violation(g, order)
    rev = side == "hi"
    src = tuple(reversed(order)) if rev else tuple(order)
    j = src.index(y)
    below = 0
    for v in src[:j]:
        below |= 1 << v
    cands = [delay_order(g, src, w)[0]]
    entries = [None]
    for b in low_batches(g, src):
        if len(b) > 1:
            entries[0] = b[0]
    for c in src[j + 1:]:
        if not g.inm[y] >> c & 1:
            continue
        if not (g.direct[c] or g.inm[c] & below):
            continue
        t = [v for v in src if v != c]
        t.insert(t.index(y), c)
        t = tuple(t)
        if not g.valid(t):
            t = tuple(reversed(delay_order(g, tuple(reversed(t)), w)[0]))
        cands.append(t)
        entries.append(c)
    best = None
    for idx, t in enumerate(cands):
        new = tuple(reversed(t)) if rev else t
        if not g.valid(new):
            raise RuntimeError("canon2 candidate invalid")
        kw, kset = keep_set(order, new, w)
        cost = sum(w) - kw
        if best is None or cost < best[0]:
            best = (cost, new, ((1 << k) - 1) & ~kset, len(cands))
            LAST_CANON2[0], LAST_CANON2[1] = y, entries[idx]
    return best


def late_repair(g, order):
    """Later-only repair: every vertex that moves, moves later.

    Low loss: the delay rule.  High loss at y: take the latest earlier
    in-neighbour c of y that is direct or has an in-neighbour after y, move
    c to just after y (the high side is then intact), and apply the delay
    rule to the low side.  If no such c exists, fall back to the mirrored
    delay rule, which moves vertices earlier; that case is flagged.

    Returns (cost, new order, mask of vertices that moved later, fallback).
    Cost is the full weight of the later-moved vertices: no lighter-side
    discount, because this is the quantity a monotone label would pay for.
    """
    k = g.k
    w = [g.deg(v) for v in range(k)]
    y, side, _i = first_violation(g, order)
    fallback = 0
    if side == "lo":
        src = tuple(order)
        pulled = None
    else:
        j = order.index(y)
        above = 0
        for v in order[j + 1:]:
            above |= 1 << v
        pulled = None
        for c in reversed(order[:j]):
            if g.inm[y] >> c & 1 and (g.direct[c] or g.inm[c] & above):
                pulled = c
                break
        if pulled is None:
            new = tuple(reversed(delay_order(g, tuple(reversed(order)), w)[0]))
            fallback = 1
        else:
            t = [v for v in order if v != pulled]
            t.insert(t.index(y) + 1, pulled)
            src = tuple(t)
    if not fallback:
        new = delay_order(g, src, w)[0]
    if not g.valid(new):
        raise RuntimeError("later-only repair produced an invalid order")
    # moved later = not the first vertex of its batch, plus the pulled one;
    # for a fallback, charge the complement of the best kept set instead
    if fallback:
        mask = ((1 << k) - 1) & ~keep_set(order, new, w)[1]
    else:
        mask = 0 if pulled is None else 1 << pulled
        for b in low_batches(g, src):
            for v in b[1:]:
                mask |= 1 << v
    return sum(w[v] for v in bits(mask)), new, mask, fallback


def canon_repair(g, order, limit=200):
    """Canonical delay (low loss) or advance (high loss) repair.

    Returns (cost, new order, mover mask, number delayed).  Cost is the
    minimum weight of vertices to move to turn the old order into the new
    one, so a block passing a lighter block is charged the lighter block.
    """
    k = g.k
    w = [g.deg(v) for v in range(k)]
    viol = first_violation(g, order)
    rev = viol[1] == "hi"
    src = tuple(reversed(order)) if rev else tuple(order)
    batches = low_batches(g, src)
    full = (1 << k) - 1
    new = []
    below = 0
    delayed = 0
    for b in batches:
        bmask = 0
        for v in b:
            bmask |= 1 << v
        if len(b) == 1:
            new.append(b[0])
        else:
            delayed += len(b) - 1
            opts = batch_orders(g, b, below, full & ~below & ~bmask, limit)
            if not opts:
                raise RuntimeError("no internal order for batch %r" % (b,))
            old_in = [v for v in src if bmask >> v & 1]
            new.extend(max(opts, key=lambda o: keep_set(old_in, o, w)[0]))
        below |= bmask
    new = tuple(reversed(new)) if rev else tuple(new)
    if not g.valid(new):
        raise RuntimeError("canonical repair produced an invalid order")
    kw, kset = keep_set(order, new, w)
    return sum(w) - kw, new, full & ~kset, delayed


def random_flat(k, p, q, rng, heavy=0, heavy_frac=0.0):
    """Random piece built around a hidden valid order (so it is flat)."""
    order = list(range(k))
    rng.shuffle(order)
    direct = [v for v in range(k) if rng.random() < q]
    edges = [(u, v) for u in range(k) for v in range(k) if u != v and rng.random() < p]
    g = Piece(k, direct, edges)
    for i, v in enumerate(order):
        if g.direct[v]:
            continue
        below = sum(1 << u for u in order[:i])
        above = sum(1 << u for u in order[i + 1:])
        if i == 0 or i == k - 1:
            g.add((-1, v))
            continue
        if not g.inm[v] & below:
            g.add((rng.choice(order[:i]), v))
        if not g.inm[v] & above:
            g.add((rng.choice(order[i + 1:]), v))
    for v in rng.sample(range(k), int(round(heavy_frac * k))):
        g.extra[v] = heavy
    return g, tuple(order)


def ladder(r, pairs, fan, heavy, tree):
    """Rigid ladder, sweeping drivers, tethered fans, optional tethered root.

    Rungs form a bidirected path with both ends direct, so their order is
    forced and no rung edge can be deleted.  Every driver has an in-edge
    from every rung and starts in the lowest gap; deleting its lowest rung
    edge forces it up one gap.  Each fan vertex has exactly two in-edges,
    from the two drivers of its pair, so it must lie between them.  With
    tree=True one extra vertex is tethered to the first fan vertex of
    pairs 0 and 1.  'heavy' is added to the weight of fan and root vertices
    and stands for out-edges to passive vertices that are not modelled.
    """
    names = ["b%d" % i for i in range(r)]
    edges = []
    for i in range(r - 1):
        edges += [(i, i + 1), (i + 1, i)]
    order = [0]
    nxt = r
    firsts = []
    heavy_ids = []
    for j in range(pairs):
        x, y = nxt, nxt + 1
        nxt += 2
        names += ["x%d" % j, "y%d" % j]
        for b in range(r):
            edges += [(b, x), (b, y)]
        fans = list(range(nxt, nxt + fan))
        nxt += fan
        names += ["t%d_%d" % (j, i) for i in range(fan)]
        for t in fans:
            edges += [(x, t), (y, t)]
        heavy_ids += fans
        firsts.append(fans[0] if fans else None)
        block = [x] + fans + [y]
        if tree and j == 1:
            u = nxt
            nxt += 1
            names.append("u")
            edges += [(firsts[0], u), (firsts[1], u)]
            heavy_ids.append(u)
            block = [u] + block
        order += block
    order += list(range(1, r))
    g = Piece(nxt, [0, r - 1], edges)
    for v in heavy_ids:
        g.extra[v] = heavy
    g.names = names
    return g, tuple(order)


def twoblock(r, fan, heavy):
    """Two heavy blocks that the delay rule makes leapfrog up a ladder.

    Rungs 0..r-1 form a bidirected path with both ends direct.  Driver y
    has in-edges from rung 0 and the odd rungs, driver h from rung 0 and
    the even rungs >= 2.  Each block has 'fan' weighted followers whose
    only in-edges are their driver and the top rung, so a follower may sit
    anywhere above its driver.  Both blocks start in the lowest gap.
    """
    names = ["b%d" % i for i in range(r)]
    edges = []
    for i in range(r - 1):
        edges += [(i, i + 1), (i + 1, i)]
    y, h = r, r + 1
    names += ["y", "h"]
    edges += [(0, y), (0, h)]
    edges += [(i, y) for i in range(1, r, 2)]
    edges += [(i, h) for i in range(2, r, 2)]
    fy = list(range(r + 2, r + 2 + fan))
    fh = list(range(r + 2 + fan, r + 2 + 2 * fan))
    names += ["F%d" % i for i in range(fan)] + ["H%d" % i for i in range(fan)]
    for v in fy:
        edges += [(y, v), (r - 1, v)]
    for v in fh:
        edges += [(h, v), (r - 1, v)]
    g = Piece(r + 2 + 2 * fan, [0, r - 1], edges)
    for v in fy + fh:
        g.extra[v] = heavy
    g.names = names
    order = [0, y] + fy + [h] + fh + list(range(1, r))
    return g, tuple(order)


def tether(k, drivers, p, rng, heavy):
    """Mostly tethered piece: heavy vertices pinned between two in-neighbours.

    A hidden order is drawn.  Its first and last vertices are direct.
    'drivers' vertices get an in-edge from every other vertex with
    probability p (at least one on each side); these are the only vertices
    whose in-edges can be deleted while the piece stays flat.  Every other
    vertex is tethered: exactly two in-neighbours, one earlier and one
    later in the hidden order, and carries weight 'heavy'.
    """
    order = list(range(k))
    rng.shuffle(order)
    inner = order[1:-1]
    drv = set(rng.sample(inner, min(drivers, len(inner))))
    edges = []
    for i, v in enumerate(order):
        if i == 0 or i == k - 1:
            continue
        lo, hi = order[:i], order[i + 1:]
        if v in drv:
            ins = [u for u in lo + hi if rng.random() < p]
            if not set(ins) & set(lo):
                ins.append(rng.choice(lo))
            if not set(ins) & set(hi):
                ins.append(rng.choice(hi))
        else:
            ins = [rng.choice(lo), rng.choice(hi)]
        edges += [(u, v) for u in ins]
    g = Piece(k, [order[0], order[-1]], edges)
    names = []
    for v in range(k):
        if v in (order[0], order[-1]):
            names.append("r%d" % v)
        elif v in drv:
            names.append("d%d" % v)
        else:
            names.append("t%d" % v)
            g.extra[v] = heavy
    g.names = names
    return g, tuple(order)


def complete(k):
    edges = [(u, v) for u in range(k) for v in range(k) if u != v]
    return Piece(k, [0, k - 1], edges), tuple(range(k))


def run(g, order, tie, rng, max_movers, strategy, search="bb", crosscheck=False,
        policy="exact", compare=False):
    k = g.k
    m0 = g.size()
    assert g.is_flat() and g.valid(order)
    total = steps = repairs = max_step = max_movers_seen = movers_sum = 0
    moves = [0] * k
    flips = {}
    hflips = {}
    costs = []
    hist = {}
    repair = min_repair_bb if search == "bb" else min_repair
    exact_cost = delayed_sum = delayed_max = multi = 0
    # label = largest initial position among the vertices at or before v;
    # under later-only repairs it never decreases and is at most k
    label = {v: i for i, v in enumerate(order)}
    paid_moves = unpaid_moves = paid_w = unpaid_w = fallbacks = 0
    unpaid_by_vertex = [0] * k
    ess = {}
    ess_w = pair_w = ess_repairs = 0
    while True:
        cands = []
        roles = {}
        for e in g.edges():
            g.remove(e)
            if g.is_flat():
                if g.valid(order):
                    cands.append((0, g.fragile(order), e, order, 0, 0, 0))
                else:
                    if policy == "exact":
                        c, new, mask = repair(g, order, tie, max_movers)
                        dl = ce = 0
                    else:
                        if policy == "canon2":
                            c, new, mask, dl = canon2_repair(g, order)
                            roles[e] = tuple(LAST_CANON2)
                        elif policy == "late":
                            c, new, mask, dl = late_repair(g, order)
                        else:
                            c, new, mask, dl = canon_repair(g, order)
                        ce = 0
                        if policy == "both" or compare:
                            ce = repair(g, order, "first", max_movers)[0]
                            assert policy == "late" or ce <= c, (ce, c)
                    if crosscheck:
                        c2 = min_repair(g, order, "first", max_movers)[0]
                        assert c == c2, (c, c2, e, order)
                    assert g.valid(new)
                    cands.append((c, g.fragile(new), e, new, mask, dl, ce))
            g.add(e)
        if not cands:
            break
        if strategy == "random":
            pick = rng.choice(cands)
        else:
            top = max(c[:2] for c in cands)
            pick = rng.choice([c for c in cands if c[:2] == top])
        cost, _frag, e, new, mask, dl, ce = pick
        g.remove(e)
        if cost:
            exact_cost += ce
            delayed_sum += dl
            delayed_max = max(delayed_max, dl)
            multi += dl > 1
        if cost:
            old_pos = {v: i for i, v in enumerate(order)}
            new_pos = {v: i for i, v in enumerate(new)}
            special = set(roles.get(e, ()))
            had_ess = False
            for u in range(k):
                for v in range(u + 1, k):
                    if (old_pos[u] < old_pos[v]) != (new_pos[u] < new_pos[v]):
                        flips[(u, v)] = flips.get((u, v), 0) + 1
                        pw = g.deg(u) * g.deg(v)
                        pair_w += pw
                        if e in roles and u not in special and v not in special:
                            ess[(u, v)] = ess.get((u, v), 0) + 1
                            ess_w += pw
                            had_ess = True
                        if g.extra[u] and g.extra[v]:
                            hflips[(u, v)] = hflips.get((u, v), 0) + 1
            ess_repairs += had_ess
            for v in range(k):
                if mask >> v & 1:
                    moves[v] += 1
            repairs += 1
            nm = popcount(mask)
            movers_sum += nm
            hist[nm] = hist.get(nm, 0) + 1
            max_movers_seen = max(max_movers_seen, nm)
        if policy == "late" and cost:
            fallbacks += dl
            run_max = -1
            new_label = {}
            for v in new:
                run_max = max(run_max, label[v])
                new_label[v] = run_max
            for v in bits(mask):
                if new_label[v] > label[v]:
                    paid_moves += 1
                    paid_w += g.deg(v)
                else:
                    unpaid_moves += 1
                    unpaid_w += g.deg(v)
                    unpaid_by_vertex[v] += 1
            if not dl:
                label = new_label
        order = new
        assert g.is_flat() and g.valid(order)
        total += cost
        max_step = max(max_step, cost)
        costs.append(cost)
        steps += 1
    return {
        "k": k,
        "m0": m0,
        "steps": steps,
        "repairs": repairs,
        "total": total,
        "ratio_total_over_m0k": round(total / (m0 * k), 4),
        "max_step": max_step,
        "max_step_over_k": round(max_step / k, 3),
        "max_movers": max_movers_seen,
        "movers_sum": movers_sum,
        "movers_hist": {str(a): b for a, b in sorted(hist.items())},
        "avg_step_over_k": round(total / (steps * k), 4) if steps else 0.0,
        "max_moves_vertex": max(moves),
        "moves": {getattr(g, "names", list(map(str, range(k))))[v]: moves[v]
                  for v in range(k) if moves[v]},
        "max_flips_pair": max(flips.values()) if flips else 0,
        "heavy": sum(1 for v in range(k) if g.extra[v]),
        "heavy_moves": sorted((moves[v] for v in range(k) if g.extra[v]), reverse=True),
        "heavy_pair_flips": sorted(hflips.values(), reverse=True)[:6],
        "steps_over_2k": sum(1 for c in costs if c > 2 * k),
        "excess_over_2k": sum(max(0, c - 2 * k) for c in costs),
        "final_m": g.size(),
        "policy": policy,
        "exact_cost_same_steps": exact_cost,
        "delayed_sum": delayed_sum,
        "delayed_max": delayed_max,
        "repairs_delaying_more_than_one": multi,
        "essential_pair_flips_max": max(ess.values()) if ess else 0,
        "essential_pair_flips_total": sum(ess.values()),
        "essential_pairs_distinct": len(ess),
        "essential_repairs": ess_repairs,
        "essential_pair_weight": ess_w,
        "all_pair_weight": pair_w,
        "label_paid_moves": paid_moves,
        "label_unpaid_moves": unpaid_moves,
        "label_paid_weight": paid_w,
        "label_unpaid_weight": unpaid_w,
        "label_unpaid_max_vertex": max(unpaid_by_vertex),
        "late_fallbacks": fallbacks,
    }


def essential_flips(old, new, special):
    """Pairs whose relative order changed, neither vertex being special."""
    pos = {v: i for i, v in enumerate(new)}
    out = []
    for i in range(len(old)):
        u = old[i]
        if u in special:
            continue
        for j in range(i + 1, len(old)):
            v = old[j]
            if v not in special and pos[v] < pos[u]:
                out.append((min(u, v), max(u, v)))
    return out


def beam(g0, order0, policy, width, max_movers, rng, objective="cost"):
    """Beam search over flat-preserving deletion sequences.

    Keeps the 'width' partial sequences with the largest objective so far.
    objective 'cost' = total repair cost; 'heavy' = number of moves made by
    weighted vertices.  Returns the best finished sequence found.  This is
    a search heuristic for bad inputs, not a bound of any kind.
    """
    k = g0.k
    m0 = g0.size()
    states = [(0, 0, 0, g0.copy(), tuple(order0), ())]
    best = None
    levels = 0
    while states:
        children = {}
        for score, total, heavy, g, order, hist in states:
            alive = False
            for e in g.edges():
                g.remove(e)
                if g.is_flat():
                    alive = True
                    step_ess = ()
                    if g.valid(order):
                        c, new, mask = 0, order, 0
                    elif policy == "canon2" and objective == "ess":
                        c, new, mask, _dl = canon2_repair(g, order)
                        step_ess = tuple(essential_flips(order, new, set(LAST_CANON2)))
                    elif policy == "canon":
                        c, new, mask, _dl = canon_repair(g, order)
                    elif policy == "canon2":
                        c, new, mask, _dl = canon2_repair(g, order)
                    elif policy == "late":
                        c, new, mask, _dl = late_repair(g, order)
                    else:
                        c, new, mask = min_repair_bb(g, order, "first", max_movers)
                    if objective == "ess":
                        hv = heavy + len(step_ess)
                    else:
                        hv = heavy + sum(1 for v in range(k) if mask >> v & 1 and g.extra[v])
                    t = total + c
                    sc = hv if objective in ("heavy", "ess") else t
                    key = (g.key(), new)
                    old = children.get(key)
                    if old is None or old[0] < sc:
                        children[key] = (sc, t, hv, g.copy(), new,
                                         hist + ((e, c, mask, step_ess),))
                g.add(e)
            if not alive and (best is None or score > best[0]):
                best = (score, total, heavy, hist)
        ranked = sorted(children.values(), key=lambda c: (c[0], c[1], rng.random()), reverse=True)
        states = ranked[:width]
        levels += 1
    score, total, heavy, hist = best
    return {
        "k": k,
        "m0": m0,
        "steps": len(hist),
        "repairs": sum(1 for h in hist if h[1]),
        "heavy_moves_by_vertex": sorted(
            (sum(1 for h in hist if h[2] >> v & 1)
             for v in range(k) if g0.extra[v]), reverse=True),
        "max_moves_vertex": max(sum(1 for h in hist if h[2] >> v & 1)
                                for v in range(k)),
        "essential_pair_flips_total": sum(len(h[3]) for h in hist),
        "essential_pair_flips_max": max(
            (sum(h[3].count(pr) for h in hist)
             for pr in {pr for h in hist for pr in h[3]}), default=0),
        "essential_pairs_distinct": len({pr for h in hist for pr in h[3]}),
        "essential_repairs": sum(1 for h in hist if h[3]),
        "total": total,
        "heavy_moves_total": heavy,
        "ratio_total_over_m0k": round(total / (m0 * k), 4),
        "avg_step_over_k": round(total / (len(hist) * k), 4) if hist else 0.0,
        "max_step_over_k": round(max((h[1] for h in hist), default=0) / k, 3),
        "word": [list(h[0]) for h in hist],
        "costs": [h[1] for h in hist],
    }


def collapse(g):
    """Apply a dominator change to the piece.

    Unreachable vertices die.  A vertex dominated by a sibling leaves the
    piece: it now lives in the subtree of the undominated sibling 'a' that
    dominates it, so its out-edges to surviving vertices become edges of
    class a and its in-edges leave the piece.  Returns ({gone: a or None},
    paid) where 'paid' is the degree of the vertices whose depth rose or
    which died, the part the depth-rise budget covers.
    """
    r0 = g.reach(0)
    gone = {v: None for v in bits(g.alive & ~r0)}
    live = list(bits(r0))
    domby = {w: r0 & ~g.reach(1 << w) & ~(1 << w) for w in live}
    dominated = 0
    for w in live:
        dominated |= domby[w]
    for v in live:
        if dominated >> v & 1:
            tops = [w for w in live if domby[w] >> v & 1 and not dominated >> w & 1]
            assert len(tops) == 1, (v, tops)
            gone[v] = tops[0]
    paid = sum(g.deg(v) for v in gone)
    for v, a in gone.items():
        if a is None:
            continue
        for x in list(bits(g.outm[v])):
            if x in gone or x == a:
                continue
            for _ in range(g.cnt[(v, x)]):
                g.add((a, x))
    for v in gone:
        g.kill(v)
    return gone, paid


def run_merge(g, order, rng, max_movers, prefer="cost"):
    """Greedy adversary over ALL deletions, dominator changes included.

    Unpaid cost of a step = weight of surviving vertices that must move in
    the sibling order.  Flat-preserving steps use the two-sided rule; after
    a dominator change several vertices can be violated at once, so the
    exact minimum-weight repair is used there.
    """
    k = g.k
    m0 = g.size()
    assert g.is_flat() and g.valid(order)
    flat_cost = coll_cost = paid_total = merges = steps = 0
    coll_max = flat_max = coll_events = 0
    moves = [0] * k
    while g.cnt and g.alive:
        cands = []
        for e in list(g.cnt):
            h = g.copy()
            h.remove(e)
            if h.is_flat():
                if h.valid(order):
                    cands.append((0, 0, e, h, order, 0, 0))
                else:
                    c, new, mask, _n = canon2_repair(h, order)
                    cands.append((c, 0, e, h, new, mask, 0))
            else:
                gone, paid = collapse(h)
                assert h.is_flat()
                o2 = tuple(v for v in order if v not in gone)
                if not o2 or h.valid(o2):
                    c, new, mask = 0, o2, 0
                else:
                    c, new, mask = min_repair_bb(h, o2, "first", max_movers)
                cands.append((c, paid, e, h, new, mask, len(gone)))
        if prefer == "merge":
            # costly dominator changes first, then flat steps, then free ones
            rank = lambda x: (x[6] > 0 and x[0] > 0, x[6] == 0, x[0])
        else:
            rank = lambda x: (x[0],)
        top = max(rank(x) for x in cands)
        c, paid, e, g, order, mask, ngone = rng.choice([x for x in cands if rank(x) == top])
        assert not g.alive or (g.is_flat() and g.valid(order))
        steps += 1
        paid_total += paid
        for v in bits(mask):
            moves[v] += 1
        if ngone:
            merges += ngone
            coll_cost += c
            coll_events += bool(c)
            coll_max = max(coll_max, c)
        else:
            flat_cost += c
            flat_max = max(flat_max, c)
    return {
        "k": k,
        "m0": m0,
        "steps": steps,
        "left_piece": merges,
        "flat_unpaid": flat_cost,
        "merge_unpaid": coll_cost,
        "merge_steps_with_unpaid": coll_events,
        "paid_by_depth_rise": paid_total,
        "unpaid_over_m0k": round((flat_cost + coll_cost) / (m0 * k), 4),
        "max_flat_step_over_k": round(flat_max / k, 3),
        "max_merge_step_over_k": round(coll_max / k, 3),
        "max_moves_vertex": max(moves),
    }


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--family", choices=["random", "complete", "ladder", "twoblock", "tether"],
                    default="random")
    ap.add_argument("--rungs", type=int, default=5)
    ap.add_argument("--drivers", type=int, default=3)
    ap.add_argument("--pairs", type=int, default=1)
    ap.add_argument("--fan", type=int, default=2)
    ap.add_argument("--heavy", type=int, default=0)
    ap.add_argument("--heavy-frac", type=float, default=0.0)
    ap.add_argument("--tree", action="store_true")
    ap.add_argument("--k", type=int, nargs="+", default=[6, 7, 8])
    ap.add_argument("--p", type=float, default=0.5)
    ap.add_argument("--q", type=float, default=0.15)
    ap.add_argument("--seeds", type=int, default=5)
    ap.add_argument("--seed0", type=int, default=20261123)
    ap.add_argument("--tie", choices=["first", "robust", "minflips"], default="minflips")
    ap.add_argument("--strategy", choices=["greedy", "random", "beam"], default="greedy")
    ap.add_argument("--beam", type=int, default=30)
    ap.add_argument("--objective", choices=["cost", "heavy", "ess"], default="cost",
                    help="ess (canon2 only) = pair swaps avoiding the violated vertex and entry")
    ap.add_argument("--max-movers", type=int, default=6)
    ap.add_argument("--search", choices=["bb", "brute"], default="bb")
    ap.add_argument("--policy", choices=["exact", "canon", "canon2", "late", "both"],
                    default="exact",
                    help="canon = delay rule; canon2 = cheaper of delay and pull-down; "
                         "both = canon, also report exact cost")
    ap.add_argument("--merge", action="store_true",
                    help="play all deletions, dominator changes included")
    ap.add_argument("--prefer", choices=["cost", "merge"], default="cost",
                    help="with --merge: 'merge' takes costly dominator changes first")
    ap.add_argument("--compare", action="store_true",
                    help="with canon/canon2: also compute the exact cost of each repair")
    ap.add_argument("--crosscheck", action="store_true",
                    help="assert branch-and-bound cost equals brute force")
    ap.add_argument("--output")
    a = ap.parse_args(argv)
    rows = []
    for k in a.k:
        for s in range(a.seeds):
            rng = random.Random(a.seed0 + 1000 * k + s)
            if a.family == "complete":
                g, order = complete(k)
            elif a.family == "ladder":
                g, order = ladder(a.rungs, a.pairs, a.fan, a.heavy, a.tree)
            elif a.family == "twoblock":
                g, order = twoblock(a.rungs, a.fan, a.heavy)
            elif a.family == "tether":
                g, order = tether(k, a.drivers, a.p, rng, a.heavy)
            else:
                g, order = random_flat(k, a.p, a.q, rng, a.heavy, a.heavy_frac)
            if a.merge:
                row = run_merge(g, order, rng, max(a.max_movers, k), a.prefer)
                row["policy"] = "canon2+exact"
            elif a.strategy == "beam":
                pol = "canon" if a.policy == "both" else a.policy
                row = beam(g, order, pol, a.beam, a.max_movers, rng, a.objective)
                row["policy"] = pol
            else:
                row = run(g, order, a.tie, rng, a.max_movers, a.strategy, a.search,
                          a.crosscheck, a.policy, a.compare)
            row.update(family=a.family, seed=s, tie=a.tie, strategy=a.strategy)
            rows.append(row)
            print(json.dumps(row, sort_keys=True))
            sys.stdout.flush()
    if a.output:
        with open(a.output, "x", newline="\n") as f:
            json.dump({"args": vars(a), "rows": rows}, f, indent=1, sort_keys=True)
            f.write("\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
