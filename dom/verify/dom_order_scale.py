#!/usr/bin/env python3
"""Scaling and exact-structure probes for the two-sided repair rule.

Companion to dom_order_counts.py (same piece model, loaded by path).

scale   Polynomial version of canon2.  The internal order of a delayed
        batch is built by the greedy step of Lemma 3 instead of by
        backtracking, degrees are kept incrementally, and flatness after
        deleting (x, y) is tested at y only.  Adversary: greedy over the
        critical edges (a unique low or high supporter), else a quiet
        deletion that makes some vertex tight.
exact   Small k only.  Tabulates the family F of two-sided root-connected
        sets, hence the number of valid orders and the forced pairs, and
        reports for every repair how many swapped pairs are forced
        afterwards and how far the number of valid orders dropped.
resample  Small k only.  Keeps a uniformly random valid order and redraws
        it when a deletion kills it; compares the number of redraws with
        ln(valid orders before / after) for a deletion sequence fixed in
        advance and for an adversary that watches the order.
harmonic  Orders the piece by harmonic labels (each label a weighted mean
        of the labels of the in-neighbours) and recomputes them after
        every deletion.
lex, lex2  The same with the lexicographically first valid order for
        random vertex keys, grown from the bottom (lex) or from both ends
        alternately (lex2).
examples  Hand-built pieces evaluated exactly, ends held fixed.
redraw  Keeps a random valid order from a chosen sampler and redraws it
        only when a deletion of a sequence fixed in advance kills it.
replay  Runs a repair rule (canon2p, or the random re-attachment rule
        "attach") against a deletion sequence fixed in advance.
wtopo   The order kept as a topological order of the witness graph (two
        witness edges per vertex).  Repairs cost O(k) unless every
        in-neighbour of the violated vertex depends on it through witness
        chains ("hard"); only those are counted.
wset    The same with up to --wit witnesses per side: a vertex moves
        with the violated one only if all its earlier witnesses do.
keys    Tests whether sorting by a key computed from the monotone depths
        (Lemma 2a) gives a valid order; k <= 10 or so.
witness  The witness-certificate algorithm: two witness in-edges per
        vertex, the delay rule run on those alone, in-edges scanned only
        for a vertex whose two witnesses are separated by a repair.

--ply2 makes the scale adversary look one step ahead: a deletion, quiet or
not, is valued by its own repair plus the dearest repair it leaves.
--lookahead adds two-step attacks to the scale adversary: a deletion that
breaks nothing but leaves another in-edge of the same head critical, valued
by the repair that edge then forces.  --unit counts moved vertices instead
of their degrees.  --family blocks starts from tight head and anchor chains;
--family chain and chain2 are the pieces of ex_chain, --family ring those of
ex_ring; --family dag draws pieces whose sibling graph is acyclic (ex_dag).

Evidence only, never a bound.  See ../DOM_ORDER_CERTIFICATE.md.
Run from dom/:  python -I verify/dom_order_scale.py --k 16 24 32
"""
import argparse
import importlib.util
import json
import math
import os
import random
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location(
    "dom_order_counts", os.path.join(_HERE, "dom_order_counts.py"))
doc = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(doc)
bits = doc.bits
popcount = doc.popcount


def weights(g):
    w = list(g.extra)
    for (u, v), c in g.cnt.items():
        w[v] += c
        if u >= 0:
            w[u] += c
    return w


def shift(w, e, d):
    """Change the weights of the ends of e by d (0 under --unit)."""
    if d:
        w[e[1]] += d
        if e[0] >= 0:
            w[e[0]] += d


def head_free(g, y):
    """Is the piece still flat after an in-edge of y was deleted?

    By locality only y can gain a dominator.  A sibling that dominates y
    lies on every root path to y, so the vertices of one path are enough.
    """
    if g.direct[y]:
        return True
    par = {}
    seen = 0
    frontier = []
    for v in range(g.k):
        if g.direct[v]:
            par[v] = -1
            seen |= 1 << v
            frontier.append(v)
    while frontier and y not in par:
        nxt = []
        for u in frontier:
            new = g.outm[u] & ~seen
            seen |= new
            for v in bits(new):
                par[v] = u
                nxt.append(v)
        frontier = nxt
    if y not in par:
        return False
    u = par[y]
    while u != -1:
        if not g.reach(1 << u) >> y & 1:
            return False
        u = par[u]
    return True


def greedy_batch(g, batch, below, full):
    """Internal order of a delayed batch (given in old relative order).

    Greedy step of Lemma 3: the next vertex needs a supporter already
    placed, and the unplaced rest must stay root-connected.  The lemma
    says some vertex always qualifies; the earliest in old order is taken.
    """
    out = []
    placed = below
    rest = list(batch)
    while rest:
        for i, v in enumerate(rest):
            if not (g.direct[v] or g.inm[v] & placed):
                continue
            t = placed | 1 << v
            if g.reach(t) == full & ~t:
                break
        else:
            raise RuntimeError("greedy batch step stuck: %r" % (rest,))
        out.append(v)
        placed |= 1 << v
        del rest[i]
    return out


def delay_p(g, src):
    """Delay rule in polynomial time.  (order, entry, riders) of the last
    multi-vertex batch; a single low loss has exactly one such batch."""
    full = g.alive
    new = []
    below = 0
    entry = None
    riders = ()
    for b in doc.low_batches(g, src):
        if len(b) == 1:
            new.append(b[0])
            below |= 1 << b[0]
            continue
        bm = 0
        for v in b:
            bm |= 1 << v
        new.extend(greedy_batch(g, [v for v in src if bm >> v & 1], below, full))
        below |= bm
        entry, riders = b[0], tuple(b[1:])
    return tuple(new), entry, riders


def movers(old, new, w):
    """(cost, mask): a minimum-weight set of vertices whose removal leaves
    the two orders equal (weighted longest common subsequence)."""
    n = len(old)
    a = 0
    while a < n and old[a] == new[a]:
        a += 1
    if a == n:
        return 0, 0
    b = n
    while old[b - 1] == new[b - 1]:
        b -= 1
    pos = {v: i for i, v in enumerate(old[a:b])}
    mid = new[a:b]
    best = []
    tot = allm = 0
    for i, v in enumerate(mid):
        tot += w[v]
        allm |= 1 << v
        bw, bs = w[v], 1 << v
        pv = pos[v]
        for j in range(i):
            c = best[j]
            if pos[mid[j]] < pv and c[0] + w[v] > bw:
                bw, bs = c[0] + w[v], c[1] | 1 << v
        best.append((bw, bs))
    kw, ks = max(best)
    return tot - kw, allm & ~ks


def canon2p(g, order, w, y, side, push_only=False):
    """Two-sided rule.  (cost, new, mover mask, kind, entry, riders, passed).
    With push_only it is the delay rule alone."""
    rev = side == "hi"
    src = tuple(reversed(order)) if rev else tuple(order)
    j = src.index(y)
    below = 0
    for v in src[:j]:
        below |= 1 << v
    t, entry, riders = delay_p(g, src)
    rset = set(riders)
    passed = tuple(v for v in src[j + 1:src.index(entry)] if v not in rset)
    cands = [(t, entry, "push")]
    for c in () if push_only else src[j + 1:]:
        if g.inm[y] >> c & 1 and (g.direct[c] or g.inm[c] & below):
            u = [v for v in src if v != c]
            u.insert(j, c)
            u = tuple(u)
            if not g.valid(u):
                u = tuple(reversed(delay_p(g, tuple(reversed(u)))[0]))
            cands.append((u, c, "pull"))
    best = None
    for t, c, kind in cands:
        new = tuple(reversed(t)) if rev else t
        cost, mask = movers(order, new, w)
        if best is None or cost < best[0]:
            best = (cost, new, mask, kind, c)
    if not g.valid(best[1]):
        raise RuntimeError("canon2p produced an invalid order")
    return best + (riders, passed)


def exact_repair(g, order, w, y, side, max_movers):
    cost, new, mask = doc.min_repair_bb(g, order, "first", max_movers)
    return cost, tuple(new), mask, "exact", None, (), ()


def critical(g, order):
    """Edges whose deletion invalidates the order, with the side lost."""
    out = []
    for seq, side in ((order, "lo"), (order[::-1], "hi")):
        seen = 0
        for v in seq:
            m = g.inm[v] & seen
            if g.direct[v]:
                e = (-1, v)
                ok = not m
            else:
                e = (m.bit_length() - 1, v)
                ok = m & (m - 1) == 0
            if ok and g.cnt[e] == 1:
                out.append((e, side))
            seen |= 1 << v
    return out


def quiet_classes(g, order):
    """Edges whose deletion keeps the order valid, by the number of sides
    on which the head is then left with a single supporter (0, 1 or 2)."""
    pos = {v: i for i, v in enumerate(order)}
    lo, hi = {}, {}
    seen = 0
    for v in order:
        lo[v] = popcount(g.inm[v] & seen)
        seen |= 1 << v
    seen = 0
    for v in reversed(order):
        hi[v] = popcount(g.inm[v] & seen)
        seen |= 1 << v
    classes = ([], [], [])
    for e in g.edges():
        u, v = e
        if g.cnt[e] > 1:
            gain = 0
        elif u < 0:
            if not lo[v] or not hi[v]:
                continue
            gain = (lo[v] == 1) + (hi[v] == 1)
        elif g.direct[v]:
            gain = 0
        else:
            c = lo[v] if pos[u] < pos[v] else hi[v]
            if c == 1:
                continue
            gain = 1 if c == 2 else 0
        classes[gain].append(e)
    return classes


def quiet_edge(g, order, rng):
    """Delete a flat-preserving edge that keeps the order valid, preferring
    one that leaves its head with a single supporter on some side."""
    classes = quiet_classes(g, order)
    for gain in (2, 1, 0):
        rng.shuffle(classes[gain])
        for e in classes[gain]:
            g.remove(e)
            if head_free(g, e[1]):
                return e
            g.add(e)
    return None


def tables(g, keep=False):
    """(number of valid orders, can-precede masks, |F|, depths, chain
    counts or None) by a subset table.

    F = sets S with S and its complement root-connected.  Valid orders are
    the maximal chains of F (Lemma 1); v can precede u in some valid order
    iff some S in F contains v and not u (Lemma 3 extends S to a chain).
    depth[v] is the size of the smallest set of F containing v, i.e. the
    least distance of v from the nearer end over all valid orders.
    """
    k = g.k
    n = 1 << k
    full = n - 1
    dmask = 0
    for v in range(k):
        if g.direct[v]:
            dmask |= 1 << v
    inm = g.inm
    rc = bytearray(n)
    rc[0] = 1
    for s in range(1, n):
        m = s
        while m:
            b = m & -m
            m ^= b
            t = s ^ b
            if rc[t] and (dmask & b or inm[b.bit_length() - 1] & t):
                rc[s] = 1
                break
    cnt = [0] * n
    cnt[0] = 1
    canp = [0] * k
    depth = [k] * k
    size = 0
    for s in range(1, n):
        if not (rc[s] and rc[full ^ s]):
            continue
        size += 1
        c = 0
        m = s
        co = full ^ s
        pc = popcount(s)
        while m:
            b = m & -m
            m ^= b
            c += cnt[s ^ b]
            i = b.bit_length() - 1
            canp[i] |= co
            if pc < depth[i]:
                depth[i] = pc
        if not c:
            raise RuntimeError("a set of F lies on no chain: Lemma 3 fails")
        cnt[s] = c
    return cnt[full], canp, size, depth, cnt if keep else None


def sample_order(g, cnt, rng):
    """A uniformly random valid order: walk a maximal chain of F down from
    the full set, each step weighted by the number of chains below it."""
    s = (1 << g.k) - 1
    out = []
    while s:
        r = rng.randrange(cnt[s])
        for v in bits(s):
            c = cnt[s ^ 1 << v]
            if r < c:
                break
            r -= c
        out.append(v)
        s ^= 1 << v
    return tuple(reversed(out))


def repair(g, order, w, y, side, a):
    if a.policy == "exact":
        return exact_repair(g, order, w, y, side, a.max_movers)
    return canon2p(g, order, w, y, side, a.policy == "delay")


class Witnesses:
    """One earlier and one later in-neighbour kept per non-direct vertex.

    This is the bookkeeping an implementation needs instead of two
    counters.  Moving a vertex then costs O(1); a vertex pays only when a
    witness of its own is deleted or ends up on the wrong side of it, and
    then it scans its in-edges once (cost: its in-degree) and takes a new
    witness: the farthest in-neighbour on that side ("far"), the nearest
    ("near") or a uniformly random one ("rand").  The choice never
    influences the order, so an adversary cannot see it.
    """

    def __init__(self, g, order, policy, seed):
        self.policy = policy
        self.rng = random.Random(seed)
        self.lo = [None] * g.k
        self.hi = [None] * g.k
        self.cross = self.ncross = self.gone = self.ngone = 0
        self.per = [0] * g.k
        self.edge = {}
        self.settle(g, order, False)

    def lost(self, g, pos, v):
        """(a witness changed sides, a witness was deleted or is missing)."""
        crossed = missing = False
        for u, low in ((self.lo[v], True), (self.hi[v], False)):
            if u is None or not g.inm[v] >> u & 1:
                missing = True
            elif (pos[u] < pos[v]) != low:
                crossed = True
        return crossed, missing

    def scan_cost(self, g, order):
        """In-degree sum of the vertices a new order would make scan
        because a witness changed sides (nothing is updated)."""
        pos = {v: i for i, v in enumerate(order)}
        return sum(popcount(g.inm[v]) for v in order
                   if not g.direct[v] and self.lost(g, pos, v)[0])

    def settle(self, g, order, count=True):
        pos = {v: i for i, v in enumerate(order)}
        for v in order:
            if g.direct[v]:
                self.lo[v] = self.hi[v] = None
                continue
            crossed, missing = self.lost(g, pos, v)
            if not (crossed or missing):
                continue
            if count:
                d = popcount(g.inm[v])
                if crossed:
                    self.cross += d
                    self.ncross += 1
                    self.per[v] += 1
                    for u, low in ((self.lo[v], True), (self.hi[v], False)):
                        if (u is not None and g.inm[v] >> u & 1
                                and (pos[u] < pos[v]) != low):
                            self.edge[u, v] = self.edge.get((u, v), 0) + 1
                else:
                    self.gone += d
                    self.ngone += 1
            for low in (True, False):
                side = [u for u in bits(g.inm[v]) if (pos[u] < pos[v]) == low]
                if self.policy == "rand":
                    u = self.rng.choice(side)
                elif (self.policy == "far") == low:
                    u = min(side, key=pos.__getitem__)
                else:
                    u = max(side, key=pos.__getitem__)
                if low:
                    self.lo[v] = u
                else:
                    self.hi[v] = u


def score(g, w, e, res, a):
    """What a repair is worth to the adversary: (objective, tie-break)."""
    if a.objective == "wit":
        return (a.wit.scan_cost(g, res[1]), res[0])
    if a.objective == "ecost":
        em = res[2] & ~(1 << e[1])
        if res[4] is not None:
            em &= ~(1 << res[4])
        return (sum(w[v] for v in bits(em)), res[0])
    return (res[0], g.fragile(res[1]))


def best_critical(g, order, w, a, rng, dw, head=None):
    """Most valuable flat-preserving critical deletion (score, edge, repair),
    optionally among the in-edges of one head only."""
    best = None
    crit = critical(g, order)
    rng.shuffle(crit)
    tried = 0
    for e, side in crit:
        if head is not None and e[1] != head:
            continue
        if a.sample and tried >= a.sample:
            break
        g.remove(e)
        if head_free(g, e[1]):
            tried += 1
            shift(w, e, -dw)
            res = repair(g, order, w, e[1], side, a)
            shift(w, e, dw)
            key = score(g, w, e, res, a)
            if best is None or key > best[0]:
                best = (key, e, res)
        g.add(e)
    return best


def best_setup(g, order, w, a, rng, dw):
    """Two-step attack: a deletion f that breaks nothing but leaves another
    in-edge of its head critical, valued by the repair that edge forces."""
    classes = quiet_classes(g, order)
    pool = classes[2] + classes[1]
    rng.shuffle(pool)
    best = None
    tried = 0
    for f in pool:
        if a.sample and tried >= a.sample:
            break
        g.remove(f)
        if head_free(g, f[1]):
            tried += 1
            shift(w, f, -dw)
            nxt = best_critical(g, order, w, a, rng, dw, head=f[1])
            shift(w, f, dw)
            if nxt is not None and (best is None or nxt[0] > best[0]):
                best = (nxt[0], f)
        g.add(f)
    return best


def best_two_ply(g, order, w, a, rng, dw):
    """Deletion worth most over two steps: the cost of its own repair plus
    the dearest repair it leaves available.  Critical and quiet deletions
    compete.  Returns (key, edge, repair or None)."""
    cands = critical(g, order)
    rng.shuffle(cands)
    quiet = []
    for cls in reversed(quiet_classes(g, order)):
        rng.shuffle(cls)
        quiet.extend(cls)
    cands += [(e, None) for e in quiet[:a.quiet if a.quiet else g.k]]
    best = None
    tried = 0
    for e, side in cands:
        if a.sample and tried >= a.sample:
            break
        g.remove(e)
        if head_free(g, e[1]):
            tried += 1
            shift(w, e, -dw)
            res = repair(g, order, w, e[1], side, a) if side else None
            now = score(g, w, e, res, a)[0] if res else 0
            nxt = best_critical(g, res[1] if res else order, w, a, rng, dw)
            shift(w, e, dw)
            key = (now + (nxt[0][0] if nxt else 0), now)
            if best is None or key > best[0]:
                best = (key, e, res)
        g.add(e)
    return best


def play(g, order, rng, a, log=None):
    k = g.k
    m0 = g.size()
    w = [1] * k if a.unit else weights(g)
    dw = 0 if a.unit else 1
    assert g.is_flat() and g.valid(order)
    exact = a.mode == "exact"
    tab = tables(g) if exact else None
    log0 = math.log2(tab[0]) if exact else 0.0
    forced0 = sum(k - 1 - popcount(c) for c in tab[1]) if exact else 0
    depth0 = sum(tab[3]) if exact else 0
    total = ecost = steps = repairs = big = setups = 0
    moves = [0] * k
    emoves = [0] * k
    flips, ess, eflips = {}, {}, {}
    kinds = {}
    max_riders = max_passed = 0
    costs = []
    sw = sw_forced = esw = esw_forced = 0
    swm = swm_forced = 0
    detail = []
    trail = []
    quiet_dlog = 0.0
    wits = [Witnesses(g, order, p, 7 + i) for i, p in enumerate(("far", "near", "rand"))]
    a.wit = wits[0]
    who, whod = {}, {}
    ein = 0
    while True:
        if a.ply2:
            best = best_two_ply(g, order, w, a, rng, dw)
        else:
            best = best_critical(g, order, w, a, rng, dw)
        e = None
        if a.lookahead:
            setup = best_setup(g, order, w, a, rng, dw)
            if setup is not None and setup[0][0] > 0 and (
                    best is None or setup[0][0] > 2 * best[0][0]):
                e = setup[1]
                res = None
                g.remove(e)
                setups += 1
        if e is None:
            if best is None:
                e = quiet_edge(g, order, rng)
                if e is None:
                    break
                res = None
            else:
                e = best[1]
                res = best[2]
                g.remove(e)
        shift(w, e, -dw)
        if log is not None:
            log.append(e)
        if a.check:
            assert g.is_flat(), e
        steps += 1
        new_tab = tables(g) if exact else None
        dlog = math.log2(tab[0]) - math.log2(new_tab[0]) if exact else 0.0
        ddepth = sum(new_tab[3]) - sum(tab[3]) if exact else 0
        if res is not None:
            # who has to scan (farthest witnesses): the violated vertex, the
            # entry, another moved vertex, or a vertex that stayed put
            npos = {v: i for i, v in enumerate(res[1])}
            for v in res[1]:
                if not g.direct[v] and wits[0].lost(g, npos, v)[0]:
                    kind = ("violated" if v == e[1] else "entry" if v == res[4]
                            else "moved" if res[2] >> v & 1 else "stayed")
                    who[kind] = who.get(kind, 0) + 1
                    whod[kind] = whod.get(kind, 0) + popcount(g.inm[v])
        for wt in wits:
            wt.settle(g, order if res is None else res[1])
        if res is None:
            costs.append(0)
            tab = new_tab
            quiet_dlog += dlog
            continue
        cost, new, mask, kind, entry, riders, passed = res
        y = e[1]
        special = {y, entry}
        emask = mask
        for v in special:
            if v is not None:
                emask &= ~(1 << v)
        ec = sum(w[v] for v in bits(emask))
        ein += sum(popcount(g.inm[v]) for v in bits(emask))
        for v in bits(mask):
            moves[v] += 1
        for v in bits(emask):
            emoves[v] += 1
        if kind == "push":
            max_riders = max(max_riders, len(riders))
            max_passed = max(max_passed, len(passed))
        kinds[kind] = kinds.get(kind, 0) + 1
        npos = {v: i for i, v in enumerate(new)}
        s_all = s_f = 0
        for i in range(k):
            u = order[i]
            for jj in range(i + 1, k):
                v = order[jj]
                if npos[v] > npos[u]:
                    continue
                pr = (u, v) if u < v else (v, u)
                flips[pr] = flips.get(pr, 0) + 1
                for ed in ((u, v), (v, u)):
                    if g.inm[ed[1]] >> ed[0] & 1:
                        eflips[ed] = eflips.get(ed, 0) + 1
                is_ess = u not in special and v not in special
                if is_ess:
                    ess[pr] = ess.get(pr, 0) + 1
                if exact:
                    # u was before v and is now after it; forced iff u can
                    # no longer precede v in any valid order
                    f = not new_tab[1][u] >> v & 1
                    s_all += 1
                    s_f += f
                    swm += w[u] * w[v]
                    swm_forced += w[u] * w[v] * f
                    esw += is_ess
                    esw_forced += is_ess and f
        sw += s_all
        sw_forced += s_f
        if exact:
            detail.append([cost, popcount(mask), round(dlog, 3), s_all, s_f, ddepth])
            trail.append((order, cost, list(w)))
        order = new
        tab = new_tab
        total += cost
        ecost += ec
        big += ec > 2 * k
        repairs += 1
        costs.append(cost)
    row = {
        "k": k, "m0": m0, "steps": steps, "repairs": repairs, "total": total,
        "ratio_total_over_m0k": round(total / (m0 * k), 4),
        "ecost": ecost, "ratio_ecost_over_m0k": round(ecost / (m0 * k), 4),
        "repairs_ecost_over_2k": big,
        "steps_over_2k": sum(1 for c in costs if c > 2 * k),
        "excess_over_2k": sum(max(0, c - 2 * k) for c in costs),
        "max_step": max(costs) if costs else 0,
        "max_moves_vertex": max(moves), "max_emoves_vertex": max(emoves),
        "sum_emoves": sum(emoves), "sum_moves": sum(moves),
        "pair_flips_max": max(flips.values()) if flips else 0,
        "ess_pair_flips_max": max(ess.values()) if ess else 0,
        "ess_pair_flips_total": sum(ess.values()),
        "kinds": kinds, "max_riders": max_riders, "max_passed": max_passed,
        "edge_flips_total": sum(eflips.values()),
        "edge_flips_max": max(eflips.values()) if eflips else 0,
        "ratio_edge_flips_over_m0k": round(sum(eflips.values()) / (m0 * k), 4),
        "objective": a.objective,
        "final_m": g.size(), "policy": a.policy, "sample": a.sample,
        "moves_over_k2": round(sum(moves) / (k * k), 4),
        "unit": a.unit, "lookahead": a.lookahead, "setups": setups,
        "ply2": bool(a.ply2),
        "family": a.family,
    }
    for wt in wits:
        row.update({
            "wit_%s_cross" % wt.policy: wt.cross,
            "wit_%s_cross_over_m0k" % wt.policy: round(wt.cross / (m0 * k), 4),
            "wit_%s_cross_over_m0" % wt.policy: round(wt.cross / m0, 3),
            "wit_%s_scans" % wt.policy: wt.ncross,
            "wit_%s_max_scans_vertex" % wt.policy: max(wt.per),
            "wit_%s_max_crossings_edge" % wt.policy: max(wt.edge.values(), default=0),
            "wit_%s_scans_over_m0" % wt.policy: round(wt.ncross / m0, 4),
            "wit_%s_deleted" % wt.policy: wt.gone,
        })
    del a.wit
    row["wit_far_who"] = who
    row["emoved_indegree"] = ein
    row["emoved_indegree_over_m0k"] = round(ein / (m0 * k), 4)
    row["wit_far_who_indegree"] = whod
    if exact:
        sep = None
        orders = [t[0] for t in trail] + [order]
        for i, (o, c, w_then) in enumerate(trail):
            for later in orders[i + 1:]:
                r = movers(o, later, w_then)[0] / c
                sep = r if sep is None else min(sep, r)
        row.update({
            "log2_valid_start": round(log0, 3),
            "log2_valid_end": round(math.log2(tab[0]), 3),
            "forced_pairs_start": forced0 // 1,
            "forced_pairs_end": sum(k - 1 - popcount(c) for c in tab[1]),
            "swapped_pairs": sw, "swapped_forced": sw_forced,
            "ess_swapped": esw, "ess_swapped_forced": esw_forced,
            "swapped_mass": swm, "swapped_mass_forced": swm_forced,
            "min_later_distance_over_cost": None if sep is None else round(sep, 3),
            "repairs_detail": detail,
            "quiet_dlog": round(quiet_dlog, 3),
            "depth_sum_start": depth0, "depth_sum_end": sum(tab[3]),
        })
    return row


def blocks(h, d, r, s):
    """Tight blocks built to make both sides of a repair heavy.

    Bottom vertex a and top vertex t are direct.  Head block l: a head y
    with in-edges from a, t and every anchor, then r riders, each with
    in-edges from its predecessor in the block and from t.  Anchor block
    i: s followers, each with in-edges from its predecessor (a for the
    first) and from the anchor c_i, then the direct anchor c_i.  Start:
    a, the head blocks, the anchor blocks, t.  A head that loses its low
    supporter needs an anchor below it; that anchor cannot come down
    without its followers and the head cannot go up without its riders.
    """
    a, t = 0, 1
    nxt = 2
    edges = []
    order = [a]
    heads = []
    for _ in range(h):
        y = nxt
        nxt += 1
        heads.append(y)
        edges += [(a, y), (t, y)]
        order.append(y)
        prev = y
        for _ in range(r):
            edges += [(prev, nxt), (t, nxt)]
            order.append(nxt)
            prev = nxt
            nxt += 1
    anchors = []
    for _ in range(d):
        c = nxt + s
        prev = a
        for u in range(nxt, c):
            edges += [(prev, u), (c, u)]
            order.append(u)
            prev = u
        order.append(c)
        anchors.append(c)
        nxt = c + 1
    order.append(t)
    for y in heads:
        edges += [(c, y) for c in anchors]
    return doc.Piece(nxt, [a, t] + anchors, edges), tuple(order)


def harmonic_order(g, par, prev=None, exact=False):
    """Order by harmonic labels.

    lam[v] is the weighted mean of the labels of the in-neighbours of v
    and, when v is direct, of a boundary value rho[v]; equivalently the
    expected boundary value at which a backward random walk from v leaves
    the piece.  A non-direct vertex whose in-neighbours do not all share
    one label lies strictly between two of them, so sorting by lam gives a
    valid order.  Ties keep the previous relative order.
    """
    wt, wd, rho = par
    k = g.k
    rows = []
    for v in range(k):
        row = [0] * (k + 1)
        tot = 0
        for u in bits(g.inm[v]):
            row[u] = -wt[u][v]
            tot += wt[u][v]
        if g.direct[v]:
            tot += wd[v]
            row[k] = wd[v] * rho[v]
        row[v] = tot
        rows.append(row)
    if exact:
        # fraction-free Gauss-Jordan on integers: ends with det * [I | lam]
        last = 1
        for c in range(k):
            rc = rows[c]
            p = rc[c]
            for i in range(k):
                if i == c:
                    continue
                ri = rows[i]
                f = ri[c]
                if f:
                    rows[i] = [(p * x - f * y) // last for x, y in zip(ri, rc)]
                elif p != last:
                    rows[i] = [p * x // last for x in ri]
            last = p
        det = rows[0][0]
        if det == 0:
            raise RuntimeError("singular harmonic system")
        lam = [rows[v][k] if det > 0 else -rows[v][k] for v in range(k)]
    else:
        rows = [[float(x) for x in row] for row in rows]
        for i in range(k):
            ri = rows[i]
            p = ri[i]
            nz = [c for c in range(i + 1, k + 1) if ri[c]]
            for j in range(i + 1, k):
                rj = rows[j]
                f = rj[i]
                if f:
                    f = f / p
                    for c in nz:
                        rj[c] -= f * ri[c]
                    rj[i] = 0.0
        lam = [0.0] * k
        for i in range(k - 1, -1, -1):
            ri = rows[i]
            x = ri[k]
            for c in range(i + 1, k):
                if ri[c]:
                    x -= ri[c] * lam[c]
            lam[i] = x / ri[i]
    rank = {v: i for i, v in enumerate(prev)} if prev else {}
    return tuple(sorted(range(k), key=lambda v: (lam[v], rank.get(v, v))))


def harmonic_par(k, rng):
    return ([[rng.randint(1, 1000) for _ in range(k)] for _ in range(k)],
            [rng.randint(1, 1000) for _ in range(k)],
            rng.sample(range(1, 100 * k + 1), k))


def ranked_par(g, rng, base, depth):
    """Steeply ranked weights for the harmonic order: every vertex ranks
    its in-edges (the direct edge included) uniformly at random, and the
    edge of rank j weighs base ** (depth - min(j, depth)), times a random
    factor below 2 that keeps the system generic.  For a large
    base a vertex sits next to its first-ranked in-neighbour, on the side
    decided by the following ranks."""
    k = g.k
    wt = [[1] * k for _ in range(k)]
    wd = [1] * k
    for v in range(k):
        ins = list(bits(g.inm[v]))
        if g.direct[v]:
            ins.append(-1)
        rng.shuffle(ins)
        for j, u in enumerate(ins):
            x = base ** (depth - min(j, depth)) * rng.randint(1000, 1999)
            if u < 0:
                wd[v] = x
            else:
                wt[u][v] = x
    return wt, wd, rng.sample(range(1, 100 * k + 1), k)


def lex_order(g, key, two_ended):
    """Lexicographically first valid order for the vertex keys.

    Bottom-up: the next vertex is the one of least key whose addition
    keeps the placed prefix in F (Lemma 3 says any such prefix extends).
    Two-ended: bottom and top are grown alternately, each time with the
    vertex of least key that keeps the placed prefix, resp. suffix, in F.
    """
    full = g.alive
    low = high = 0
    bottom, top = [], []
    rest = sorted(range(g.k), key=key.__getitem__)
    at_top = False
    while rest:
        side = high if at_top else low
        for i, v in enumerate(rest):
            if not (g.direct[v] or g.inm[v] & side):
                continue
            t = side | 1 << v
            if g.reach(t) == full & ~t:
                break
        else:
            raise RuntimeError("no vertex extends the placed sets")
        del rest[i]
        if at_top:
            top.append(v)
            high = t
        else:
            bottom.append(v)
            low = t
        if two_ended:
            at_top = not at_top
    return tuple(bottom) + tuple(reversed(top))


def play_harmonic(g, rng, a):
    """A canonical order recomputed after every deletion: harmonic labels,
    or the lexicographically first order for random keys.  The adversary
    takes the costliest of a sample of flat-preserving deletions."""
    k = g.k
    m0 = g.size()
    par = harmonic_par(k, rng)
    key = list(range(k))
    rng.shuffle(key)
    w = [1] * k if a.unit else weights(g)
    dw = 0 if a.unit else 1
    fallbacks = [0]

    def hsort(prev):
        if a.mode != "harmonic":
            new = lex_order(g, key, a.mode == "lex2")
            if not g.valid(new):
                raise RuntimeError("lexicographic order is not valid")
            return new
        new = harmonic_order(g, par, prev)
        if not g.valid(new):
            fallbacks[0] += 1
            new = harmonic_order(g, par, prev, exact=True)
            if not g.valid(new):
                raise RuntimeError("exact harmonic order is not valid")
        return new

    order = hsort(None)
    total = steps = changed = 0
    moves = [0] * k
    costs = []
    while True:
        edges = g.edges()
        rng.shuffle(edges)
        best = None
        tried = 0
        for e in edges:
            if tried >= (a.sample or 12):
                break
            g.remove(e)
            if head_free(g, e[1]):
                tried += 1
                shift(w, e, -dw)
                new = hsort(order)
                cost, mask = movers(order, new, w)
                shift(w, e, dw)
                if best is None or cost > best[0]:
                    best = (cost, e, new, mask)
            g.add(e)
        if best is None:
            break
        cost, e, order, mask = best
        g.remove(e)
        shift(w, e, -dw)
        steps += 1
        total += cost
        changed += cost > 0
        costs.append(cost)
        for v in bits(mask):
            moves[v] += 1
    return {
        "k": k, "m0": m0, "steps": steps, "repairs": changed, "total": total,
        "ratio_total_over_m0k": round(total / (m0 * k), 4),
        "sum_moves": sum(moves), "moves_over_k2": round(sum(moves) / (k * k), 4),
        "max_moves_vertex": max(moves), "max_step": max(costs) if costs else 0,
        "exact_fallbacks": fallbacks[0], "final_m": g.size(),
        "policy": a.mode, "sample": a.sample or 12, "unit": a.unit,
        "family": a.family,
    }


def resample_demo(g, rng, a):
    """Uniformly random valid order, redrawn when a deletion kills it."""
    seq = []
    h = g.copy()
    cnts = [tables(h, keep=True)[4]]
    while True:
        edges = h.edges()
        rng.shuffle(edges)
        for e in edges:
            h.remove(e)
            if head_free(h, e[1]):
                break
            h.add(e)
        else:
            break
        seq.append(e)
        cnts.append(tables(h, keep=True)[4])
    full = (1 << g.k) - 1
    redraws = 0
    worst = 0
    for _ in range(a.trials):
        h = g.copy()
        order = sample_order(h, cnts[0], rng)
        mine = 0
        for i, e in enumerate(seq):
            h.remove(e)
            if not h.valid(order):
                order = sample_order(h, cnts[i + 1], rng)
                mine += 1
        redraws += mine
        worst = max(worst, mine)
    # the same rule against an adversary that sees the order
    h = g.copy()
    cnt = cnts[0]
    order = sample_order(h, cnt, rng)
    seen = 0
    while True:
        crit = [e for e, _side in critical(h, order)]
        rng.shuffle(crit)
        for e in crit:
            h.remove(e)
            if head_free(h, e[1]):
                break
            h.add(e)
        else:
            break
        cnt = tables(h, keep=True)[4]
        order = sample_order(h, cnt, rng)
        seen += 1
    return {
        "k": g.k, "m0": g.size(), "deletions": len(seq), "trials": a.trials,
        "ln_valid_start": round(math.log(cnts[0][full]), 3),
        "ln_valid_end": round(math.log(cnts[-1][full]), 3),
        "bound_ln_ratio": round(math.log(cnts[0][full] / cnts[-1][full]), 3),
        "mean_redraws_fixed_sequence": round(redraws / a.trials, 3),
        "max_redraws_fixed_sequence": worst,
        "redraws_watching_adversary": seen,
        "bound_watching": round(math.log(cnts[0][full] / cnt[full]), 3),
        "policy": "resample", "family": a.family,
    }


def deletion_sequence(g, order, rng, a):
    """Deletions fixed before any order is drawn.

    random    a random flat-preserving edge each time
    lowfirst  a random head loses the in-edge that is lowest in the
              hidden order the piece was built around (direct edge first)
    canon2p   the sequence the greedy adversary plays against canon2p
    """
    h = g.copy()
    seq = []
    if a.sequence == "canon2p":
        b = argparse.Namespace(**vars(a))
        b.mode, b.policy, b.objective = "scale", "canon2p", "cost"
        b.unit = b.lookahead = b.check = False
        play(h, order, rng, b, log=seq)
        return seq
    pos = {v: i for i, v in enumerate(order)}
    while True:
        found = None
        if a.sequence == "lowfirst":
            heads = list(range(h.k))
            rng.shuffle(heads)
            for y in heads:
                ins = sorted(bits(h.inm[y]), key=pos.__getitem__)
                for e in ([(-1, y)] if h.direct[y] else []) + [(u, y) for u in ins]:
                    h.remove(e)
                    if head_free(h, y):
                        found = e
                        break
                    h.add(e)
                if found:
                    break
        else:
            edges = h.edges()
            rng.shuffle(edges)
            for e in edges:
                h.remove(e)
                if head_free(h, e[1]):
                    found = e
                    break
                h.add(e)
        if found is None:
            return seq
        seq.append(found)


def draw_order(h, rng, a):
    """A fresh random valid order of h from the chosen sampler."""
    if a.sampler == "uniform":
        return sample_order(h, tables(h, keep=True)[4], rng)
    if a.sampler in ("lex", "lex2"):
        key = list(range(h.k))
        rng.shuffle(key)
        return lex_order(h, key, a.sampler == "lex2")
    for _ in range(20):
        if a.sampler == "ranked":
            par = ranked_par(h, rng, a.base, a.depth)
        else:
            par = harmonic_par(h.k, rng)
        new = harmonic_order(h, par, exact=True)
        if h.valid(new):
            return new
    raise RuntimeError("no valid harmonic order in 20 draws")


def redraw_runs(g, order, rng, a):
    """Keep a random valid order; redraw it from the sampler whenever a
    deletion of the fixed sequence kills it.  Counts the redraws."""
    seq = deletion_sequence(g, order, rng, a)
    k = g.k
    ones = [1] * k
    counts = []
    moved = 0
    for _ in range(a.trials):
        h = g.copy()
        cur = draw_order(h, rng, a)
        n = 0
        for e in seq:
            h.remove(e)
            if not h.valid(cur):
                new = draw_order(h, rng, a)
                moved += movers(cur, new, ones)[0]
                cur = new
                n += 1
        counts.append(n)
    total = sum(counts)
    return {
        "k": k, "m0": g.size(), "deletions": len(seq), "trials": a.trials,
        "sampler": a.sampler, "sequence": a.sequence,
        "mean_redraws": round(total / a.trials, 3),
        "min_redraws": min(counts), "max_redraws": max(counts),
        "mean_moved_per_redraw": round(moved / total, 2) if total else 0.0,
        "k_ln_k": round(k * math.log(k), 1),
        "ln_k_factorial": round(math.lgamma(k + 1), 1),
        "base": a.base, "depth": a.depth, "policy": "redraw", "family": a.family,
    }


def attach_repair(g, order, start, rng, variant):
    """Random re-attachment.  A violated vertex is taken out and put back
    at a random place strictly between its lowest and its highest
    in-neighbour; every out-neighbour it passed is then checked and, if
    violated, treated the same way.  Returns (new order, list of the
    vertices re-placed, with repetition).

    gap       a uniformly random gap between consecutive in-neighbours,
              then a uniformly random slot inside that gap
    slot      a uniformly random slot of the whole span
    adjacent  a uniformly random gap, directly above its lower in-neighbour
    """
    cur = list(order)
    queue = list(start)
    moved = []
    while queue:
        v = queue.pop(rng.randrange(len(queue)))
        if g.direct[v]:
            continue
        pos = {u: i for i, u in enumerate(cur)}
        i = pos[v]
        ins = sorted(pos[u] for u in bits(g.inm[v]))
        if ins[0] < i < ins[-1]:
            continue
        del cur[i]
        ins = [q - (q > i) for q in ins]
        if variant == "slot":
            t = rng.randint(ins[0] + 1, ins[-1])
        else:
            j = rng.randrange(len(ins) - 1)
            t = ins[j] + 1 if variant == "adjacent" else rng.randint(ins[j] + 1, ins[j + 1])
        passed = cur[i:t] if t > i else cur[t:i]
        cur.insert(t, v)
        moved.append(v)
        if len(moved) > 500 * len(cur):
            raise RuntimeError("re-attachment does not settle")
        out = g.outm[v]
        queue += [u for u in passed if out >> u & 1 and u not in queue]
    return tuple(cur), moved


def replay_runs(g, order, rng, a):
    """A repair rule against a deletion sequence fixed in advance (or,
    with --sequence watch, against an adversary that deletes a random
    critical edge of the current order whenever one keeps the piece flat).
    Cost counts every re-placement of a vertex."""
    k = g.k
    m0 = g.size()
    watch = a.sequence == "watch"
    seq = None if watch else deletion_sequence(g, order, rng, a)
    key = list(range(k))
    tot = moves = viol = steps = worst = 0
    most = 0
    for _ in range(a.trials):
        h = g.copy()
        w = [1] * k if a.unit else weights(h)
        dw = 0 if a.unit else 1
        rng.shuffle(key)
        cur = lex_order(h, key, False)
        if a.policy == "attach":
            # start from the rule's own kind of order: re-place every vertex once
            for v in rng.sample(range(k), k):
                if not h.direct[v]:
                    pos = cur.index(v)
                    cur = cur[:pos] + cur[pos + 1:] + (v,)
                    cur = attach_repair(h, cur, [v] + list(bits(h.outm[v])), rng, a.variant)[0]
            assert h.valid(cur)
        count = [0] * k
        i = 0
        while True:
            if watch:
                crit = [e for e, _side in critical(h, cur)]
                rng.shuffle(crit)
                for e in crit:
                    h.remove(e)
                    if head_free(h, e[1]):
                        break
                    h.add(e)
                else:
                    e = quiet_edge(h, cur, rng)
                    if e is None:
                        break
            else:
                if i == len(seq):
                    break
                e = seq[i]
                i += 1
                h.remove(e)
            shift(w, e, -dw)
            steps += 1
            if h.valid(cur):
                continue
            y = e[1]
            if a.policy == "attach":
                cur, moved = attach_repair(h, cur, [y], rng, a.variant)
                if not h.valid(cur):
                    raise RuntimeError("re-attachment left an invalid order")
                cost = sum(w[v] for v in moved)
            else:
                pos = cur.index(y)
                below = 0
                for v in cur[:pos]:
                    below |= 1 << v
                res = canon2p(h, cur, w, y, "hi" if h.inm[y] & below else "lo")
                cost, cur, moved = res[0], res[1], list(bits(res[2]))
            for v in moved:
                count[v] += 1
            tot += cost
            moves += len(moved)
            viol += 1
            worst = max(worst, len(moved))
        most = max(most, max(count))
    n = a.trials
    return {
        "k": k, "m0": m0, "trials": n, "deletions": round(steps / n, 1),
        "policy": a.policy, "variant": a.variant if a.policy == "attach" else "",
        "sequence": a.sequence, "unit": a.unit, "family": a.family,
        "violations": round(viol / n, 2), "moves": round(moves / n, 2),
        "total": round(tot / n, 1),
        "ratio_total_over_m0k": round(tot / n / (m0 * k), 4),
        "total_over_m0": round(tot / n / m0, 3),
        "moves_over_k2": round(moves / n / (k * k), 4),
        "moves_over_k": round(moves / n / k, 3),
        "moved_per_violation": round(moves / viol, 2) if viol else 0.0,
        "max_moved_one_repair": worst, "max_moves_vertex": most,
    }


def far_witness(g, pos, v, low):
    """Farthest in-neighbour of v on one side (None if that side is empty)."""
    side = [u for u in bits(g.inm[v]) if (pos[u] < pos[v]) == low]
    if not side:
        return None
    return min(side, key=pos.__getitem__) if low else max(side, key=pos.__getitem__)


def witness_push(g, src, y, lo, hi):
    """The delay rule run on the witness certificate alone.

    src is the order read so that y lacks an EARLIER in-neighbour; lo[v]
    and hi[v] are the earlier and later witness of v in that reading and
    are updated in place.  Every vertex after y whose earlier witness
    rides also rides, at O(1), up to the entry c: the first later
    in-neighbour of y that does not ride.  In-edges are scanned only

    - for a rider whose later witness stays behind ("pinched"): it stays
      if it has an earlier in-neighbour that does not ride, and rides on
      if it has a later in-neighbour beyond c or among the riders after it;
    - when a pinched vertex can do neither, or when every later
      in-neighbour of y rides: some rider rode without needing to, and a
      backward search from the stuck vertex finds one and makes it stay.

    Returns (new order, riders, in-degree sum of all scanned vertices,
    number of scanned vertices), or None when the riders would need a
    different internal order; the caller then uses the exact delay rule.
    """
    pos = {v: i for i, v in enumerate(src)}
    j = pos[y]
    stay = set()
    tally = [0, 0]

    def scan(v):
        tally[0] += popcount(g.inm[v])
        tally[1] += 1
        return [u for u in bits(g.inm[v]) if pos[u] < pos[v]]

    def release(v, inside, below):
        """Make v stay: through an earlier in-neighbour that does not ride,
        or through a rider below it that can itself be made to stay."""
        seen = {v}
        stack = [(v, below)]
        while stack:
            top, cand = stack[-1]
            free = [u for u in cand if u not in inside]
            if free:
                child = min(free, key=pos.__getitem__)
                for t, _c in reversed(stack):
                    lo[t] = child
                    stay.add(t)
                    child = t
                return True
            nxt = None
            for u in sorted(cand, key=pos.__getitem__, reverse=True):
                if u not in seen and u != y and not g.direct[u]:
                    nxt = u
                    break
            if nxt is None:
                stack.pop()
                continue
            seen.add(nxt)
            stack.append((nxt, scan(nxt)))
        return False

    while True:
        inside = {y}
        riders = []
        c = None
        for v in src[j + 1:]:
            if not g.direct[v] and lo[v] in inside and v not in stay:
                inside.add(v)
                riders.append(v)
            elif g.inm[y] >> v & 1:
                c = v
                break
        if c is None:
            # every later in-neighbour of y rides: release the nearest one that can stay
            for x in riders:
                if g.inm[y] >> x & 1 and release(x, inside, scan(x)):
                    break
            else:
                return None
            continue
        pc = pos[c]
        bad = None
        for v in riders:
            h = hi[v]
            if h not in inside and pos[h] <= pc:
                bad = v
                break
        if bad is None:
            break
        v = bad
        below = scan(v)
        ahead = [u for u in bits(g.inm[v])
                 if pos[u] > pc or (u in inside and pos[u] > pos[v])]
        if [u for u in below if u not in inside]:
            release(v, inside, below)
        elif ahead:
            hi[v] = max(ahead, key=lambda u: (pos[u] > pc, pos[u]))
        elif not release(v, inside, below):
            return None
    new = src[:j] + tuple(v for v in src[j + 1:pc] if v not in inside) + (c, y) + tuple(riders) + src[pc + 1:]
    lo[y] = c
    return new, riders, tally[0], tally[1]


def witness_play(g, order, rng, a):
    """The witness-certificate algorithm against an adversary.

    Kept: the order, and for every non-direct vertex one earlier and one
    later in-neighbour (the farthest at the time of its last scan).
    Deleting a non-witness edge costs nothing.  Deleting a witness of y
    scans the in-edges of y (at most k, within the per-deletion budget).
    If y is then left without an in-neighbour on that side, witness_push
    repairs the order.  The cost that has no payer yet is the in-degree
    sum of the pinched vertices.

    Adversary: among the critical edges of the current order, the one
    whose repair pinches the most in-degree (--objective wit), moves the
    most vertices (--objective cost), or a random one (--sequence watch);
    otherwise a quiet deletion.
    """
    k = g.k
    m0 = g.size()
    order = tuple(order)
    pos = {v: i for i, v in enumerate(order)}
    lo = [None] * k
    hi = [None] * k
    for v in range(k):
        if not g.direct[v]:
            lo[v] = far_witness(g, pos, v, True)
            hi[v] = far_witness(g, pos, v, False)
    steps = repairs = free = pinch = npinch = fall = fallcost = moved = most = 0
    per = [0] * k

    def attempt(cur, lo_, hi_, y, low):
        """Repair a violation at y; (order, riders, cost, pinched, fell)."""
        if low:
            out = witness_push(g, cur, y, lo_, hi_)
        else:
            out = witness_push(g, cur[::-1], y, hi_, lo_)
        if out is not None:
            new = out[0] if low else out[0][::-1]
            return (new,) + out[1:] + (False,)
        # exact delay rule; every vertex of the stretch is charged
        src = cur if low else cur[::-1]
        t, entry, riders = delay_p(g, src)
        new = t if low else t[::-1]
        stretch = src[src.index(y):src.index(entry) + 1]
        return new, list(riders), sum(popcount(g.inm[v]) for v in stretch), len(stretch), True

    def refresh(cur, lo_, hi_, only=None):
        """Re-scan every vertex whose witness is no longer valid."""
        ps = {v: i for i, v in enumerate(cur)}
        extra = 0
        for v in (cur if only is None else only):
            if g.direct[v]:
                lo_[v] = hi_[v] = None
                continue
            a_, b_ = lo_[v], hi_[v]
            ok = (a_ is not None and g.inm[v] >> a_ & 1 and ps[a_] < ps[v]
                  and b_ is not None and g.inm[v] >> b_ & 1 and ps[b_] > ps[v])
            if not ok:
                extra += popcount(g.inm[v])
                lo_[v] = far_witness(g, ps, v, True)
                hi_[v] = far_witness(g, ps, v, False)
        return extra

    def delete(e, cur, lo_, hi_):
        """Apply a deletion already made in g.  Returns the new order and
        (free scans, pinch cost, pinched, riders, fell, fallback cost)."""
        y = e[1]
        fr = pc = pn = rd = 0
        fell = False
        fc = 0
        if g.direct[y]:
            lo_[y] = hi_[y] = None
            return cur, (0, 0, 0, 0, False, 0)
        if e[0] < 0 or lo_[y] == e[0] or hi_[y] == e[0] or lo_[y] is None:
            fr += popcount(g.inm[y])
            ps = {v: i for i, v in enumerate(cur)}
            lo_[y] = far_witness(g, ps, y, True)
            hi_[y] = far_witness(g, ps, y, False)
        if lo_[y] is None or hi_[y] is None:
            new, riders, c_, n_, fell = attempt(cur, lo_, hi_, y, lo_[y] is None)
            rd = len(riders)
            if fell:
                fc = c_
                fr += refresh(new, lo_, hi_)
            else:
                pc, pn = c_, n_
                fr += refresh(new, lo_, hi_, [y])
            cur = new
        return cur, (fr, pc, pn, rd, fell, fc)

    watch = a.sequence == "watch"
    while True:
        best = None
        crit = critical(g, order)
        rng.shuffle(crit)
        tried = 0
        for e, _side in crit:
            if a.sample and tried >= a.sample:
                break
            g.remove(e)
            if head_free(g, e[1]):
                tried += 1
                lo2, hi2 = list(lo), list(hi)
                new, st = delete(e, order, lo2, hi2)
                key = (st[1] + st[5], st[3]) if a.objective == "wit" else (st[3], st[1] + st[5])
                if watch:
                    key = (0, 0)
                if best is None or key > best[0]:
                    best = (key, e, new, st, lo2, hi2)
                if watch:
                    g.add(e)
                    break
            g.add(e)
        if best is None:
            e = quiet_edge(g, order, rng)
            if e is None:
                break
            order, st = delete(e, order, lo, hi)
        else:
            _key, e, order, st, lo, hi = best
            g.remove(e)
        steps += 1
        free += st[0]
        if st[3] or st[1] or st[4] or best is not None:
            repairs += best is not None
        pinch += st[1]
        npinch += st[2]
        moved += st[3]
        most = max(most, st[3])
        fall += st[4]
        fallcost += st[5]
        if a.check:
            assert g.valid(order), e
            ps = {v: i for i, v in enumerate(order)}
            for v in order:
                if not g.direct[v]:
                    assert g.inm[v] >> lo[v] & 1 and ps[lo[v]] < ps[v], (e, v)
                    assert g.inm[v] >> hi[v] & 1 and ps[hi[v]] > ps[v], (e, v)
    return {
        "k": k, "m0": m0, "steps": steps, "repairs": repairs,
        "policy": "witness", "objective": "watch" if watch else a.objective,
        "family": a.family, "sample": a.sample,
        "pinched": npinch, "pinch_cost": pinch,
        "pinch_cost_over_m0k": round(pinch / (m0 * k), 5),
        "pinch_cost_over_m0": round(pinch / m0, 4),
        "pinched_per_repair": round(npinch / max(1, repairs), 4),
        "fallbacks": fall, "fallback_cost": fallcost,
        "fallback_cost_over_m0k": round(fallcost / (m0 * k), 5),
        "free_scan_cost": free, "free_scan_cost_over_m0k": round(free / (m0 * k), 4),
        "free_scan_cost_per_step_over_k": round(free / max(1, steps) / k, 3),
        "riders_moved": moved, "riders_per_repair": round(moved / max(1, repairs), 2),
        "max_riders": most, "final_m": g.size(),
    }


def w_desc(src, y, lo, hi):
    """Descendants of y in the witness graph W (edges lo[v]->v and
    v->hi[v]), y included."""
    kids = {}
    for v in src:
        if lo[v] is not None:
            kids.setdefault(lo[v], []).append(v)
    seen = {y}
    stack = [y]
    while stack:
        x = stack.pop()
        nxt = list(kids.get(x, ()))
        if hi[x] is not None:
            nxt.append(hi[x])
        for v in nxt:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return seen


def wtopo_play(g, order, rng, a):
    """The order kept as a topological order of the witness graph W.

    Kept: the order and, for every non-direct vertex, one earlier and one
    later in-neighbour.  W has the edges lo[v]->v and v->hi[v], at most 2k
    of them, and the order is a topological order of W.  A vertex y that
    loses its last earlier in-neighbour takes a later in-neighbour c that
    is not a W-descendant of y as its new earlier witness, and the
    W-descendants of y between y and c are moved, in their old order,
    to just after c.  That is a search in a graph with 2k edges and at
    most k list moves: O(k), inside the per-deletion budget.  No other
    witness changes and none ends up on the wrong side ("easy" repair).

    The only work with no payer is the "hard" repair: every in-neighbour
    of y is a W-descendant of y.  With --release the in-neighbours of y
    are then scanned, nearest first, for one with an earlier in-neighbour
    that is not a W-descendant of y; it takes that as its earlier witness
    and becomes eligible.  If none is found (or without --release) the
    exact delay rule is used, and the in-edges of the W-descendants in
    the stretch and of every vertex whose witness is no longer valid are
    counted as scanned.  The later witness of y itself is ignored in the
    search: y is scanned anyway and takes a new one.

    --entry picks c among the eligible in-neighbours (near, mid, far in
    the order); --wchoice picks a new witness after a scan (far, near).
    """
    k = g.k
    m0 = g.size()
    order = tuple(order)
    far = a.wchoice != "near"

    def chain(wl, u):
        d = 0
        while wl[u] is not None and d <= k:
            u = wl[u]
            d += 1
        return d

    def pick(ps, v, low, wl):
        side = [u for u in bits(g.inm[v]) if (ps[u] < ps[v]) == low]
        if not side:
            return None
        if a.wchoice == "shallow":
            # the in-neighbour with the shortest witness chain to a direct
            # vertex; ties to the farthest
            return min(side, key=lambda u: (chain(wl, u), ps[u] if low else -ps[u]))
        if low == far:
            return min(side, key=ps.__getitem__)
        return max(side, key=ps.__getitem__)

    pos = {v: i for i, v in enumerate(order)}
    lo = [None] * k
    hi = [None] * k
    for v in order:
        if not g.direct[v]:
            lo[v] = pick(pos, v, True, lo)
    for v in reversed(order):
        if not g.direct[v]:
            hi[v] = pick(pos, v, False, hi)

    def delete(e, cur, lo_, hi_):
        """Apply a deletion already made in g.  Returns the new order and
        [repair, hard, moved, scanned in-degree, scans, stretch in-degree,
        eligible entries, release scans, their in-degree]."""
        y = e[1]
        st = [0] * 9
        if g.direct[y]:
            lo_[y] = hi_[y] = None
            return cur, st
        if not (e[0] < 0 or lo_[y] == e[0] or hi_[y] == e[0]):
            return cur, st
        ps = {v: i for i, v in enumerate(cur)}
        if e[0] < 0 or lo_[y] == e[0]:
            lo_[y] = pick(ps, y, True, lo_)
        if e[0] < 0 or hi_[y] == e[0]:
            hi_[y] = pick(ps, y, False, hi_)
        if lo_[y] is not None and hi_[y] is not None:
            return cur, st
        low = lo_[y] is None
        src = cur if low else cur[::-1]
        el, eh = (lo_, hi_) if low else (hi_, lo_)
        sp = {v: i for i, v in enumerate(src)}
        j = sp[y]
        saved = eh[y]
        eh[y] = None    # y is scanned anyway and takes a new later witness
        desc = w_desc(src, y, el, eh)
        ins = sorted(bits(g.inm[y]), key=sp.__getitem__)
        cands = [c for c in ins if c not in desc]
        st[0] = 1
        st[6] = len(cands)
        if not cands and a.release:
            # every in-neighbour of y hangs below y in W: scan them, nearest
            # first, for an earlier in-neighbour that does not
            for c in ins:
                st[7] += 1
                st[8] += popcount(g.inm[c])
                free = [u for u in bits(g.inm[c]) if sp[u] < sp[c] and u not in desc]
                if not free:
                    continue
                el[c] = (min if far else max)(free, key=sp.__getitem__)
                desc = w_desc(src, y, el, eh)
                if c not in desc:
                    cands = [c]
                    break
        new = None
        if cands:
            pref = cands[0]
            if a.entry == "far":
                pref = cands[-1]
            elif a.entry == "mid":
                pref = cands[(len(cands) - 1) // 2]
            for c in (pref, cands[0]):
                pc = sp[c]
                region = src[j:pc + 1]
                ride = tuple(v for v in region if v in desc)
                rest = tuple(v for v in region if v not in desc)
                new = src[:j] + rest + ride + src[pc + 1:]
                nps = {v: i for i, v in enumerate(new)}
                above = [u for u in bits(g.inm[y]) if nps[u] > nps[y]]
                if above:
                    break
            el[y] = c
            eh[y] = saved if saved in above else (max if far else min)(above, key=nps.__getitem__)
            st[2] = min(len(ride), len(rest))
        else:
            eh[y] = saved
            new, entry, _riders = delay_p(g, src)
            stretch = src[j:sp[entry] + 1]
            st[1] = 1
            st[5] = sum(popcount(g.inm[v]) for v in stretch)
            for v in stretch:
                if v in desc:
                    st[3] += popcount(g.inm[v])
                    st[4] += 1
            nps = {v: i for i, v in enumerate(new)}
            for v in new:
                if g.direct[v]:
                    continue
                p, q = el[v], eh[v]
                if (p is not None and g.inm[v] >> p & 1 and nps[p] < nps[v]
                        and q is not None and g.inm[v] >> q & 1 and nps[q] > nps[v]):
                    continue
                if v not in desc or v not in stretch:
                    st[3] += popcount(g.inm[v])
                    st[4] += 1
                side = [u for u in bits(g.inm[v]) if nps[u] < nps[v]]
                el[v] = (min if far else max)(side, key=nps.__getitem__)
                side = [u for u in bits(g.inm[v]) if nps[u] > nps[v]]
                eh[v] = (max if far else min)(side, key=nps.__getitem__)
            st[2] = movers(src, new, [1] * k)[0]
        return (new if low else new[::-1]), st

    watch = a.sequence == "watch"
    tot = [0] * 9
    steps = most = mostrel = 0
    relhist = {}
    own = [0] * k
    while True:
        best = None
        crit = critical(g, order)
        rng.shuffle(crit)
        tried = 0
        for e, _side in crit:
            if a.sample and tried >= a.sample:
                break
            g.remove(e)
            if head_free(g, e[1]):
                tried += 1
                lo2, hi2 = list(lo), list(hi)
                new, st = delete(e, order, lo2, hi2)
                key = ((st[3], st[1], st[8], st[2]) if a.objective == "wit"
                       else (st[2], st[3]))
                if watch:
                    key = (0,)
                if best is None or key > best[0]:
                    best = (key, e, new, st, lo2, hi2)
                if watch:
                    g.add(e)
                    break
            g.add(e)
        if best is None:
            e = quiet_edge(g, order, rng)
            if e is None:
                break
            order, st = delete(e, order, lo, hi)
        else:
            _key, e, order, st, lo, hi = best
            g.remove(e)
            own[e[1]] += 1
        steps += 1
        for i in range(9):
            tot[i] += st[i]
        most = max(most, st[2])
        mostrel = max(mostrel, st[7])
        if st[0]:
            relhist[st[7]] = relhist.get(st[7], 0) + 1
        if a.check:
            assert g.valid(order), e
            ps = {v: i for i, v in enumerate(order)}
            for v in order:
                if not g.direct[v]:
                    assert g.inm[v] >> lo[v] & 1 and ps[lo[v]] < ps[v], (e, v)
                    assert g.inm[v] >> hi[v] & 1 and ps[hi[v]] > ps[v], (e, v)
    reps = max(1, tot[0])
    return {
        "k": k, "m0": m0, "steps": steps, "repairs": tot[0],
        "policy": "wtopo", "entry": a.entry, "wchoice": a.wchoice,
        "objective": "watch" if watch else a.objective,
        "family": a.family, "sample": a.sample,
        "hard": tot[1], "hard_share": round(tot[1] / reps, 4),
        "hard_scans": tot[4], "hard_scan_cost": tot[3],
        "hard_scan_cost_over_m0k": round(tot[3] / (m0 * k), 5),
        "hard_stretch_cost_over_m0k": round(tot[5] / (m0 * k), 5),
        "hard_scans_over_m0": round(tot[4] / m0, 4),
        "moved": tot[2], "moved_per_repair": round(tot[2] / reps, 2),
        "moved_over_k2": round(tot[2] / (k * k), 4), "max_moved": most,
        "eligible_entries_per_repair": round(tot[6] / reps, 2),
        "release": bool(a.release), "release_scans": tot[7],
        "release_scans_per_repair": round(tot[7] / reps, 3),
        "release_scan_cost_over_m0k": round(tot[8] / (m0 * k), 5),
        "max_release_scans": mostrel,
        "release_scans_histogram": {str(q): relhist[q] for q in sorted(relhist)},
        "max_repairs_vertex_over_k": round(max(own) / k, 3),
        "repairs_over_m0": round(tot[0] / m0, 3), "final_m": g.size(),
    }


def wset_closure(src, sp, y, el, eh):
    """Vertices that have to move with y when y moves later in src, judged
    by the stored witnesses alone.  One pass over the vertices after y:
    v is in iff all its earlier witnesses are in (A), or v is the last
    later witness of a member none of whose later witnesses is in (B).
    The later witnesses of y itself are ignored (y is scanned anyway).
    Returns (set, number of vertices that entered by (B))."""
    tail = src[sp[y] + 1:]
    users = {}
    last = {}
    for x in tail:
        if eh[x]:
            last[x] = max(eh[x], key=sp.__getitem__)
            for h in eh[x]:
                users.setdefault(h, []).append(x)
    din = {y}
    sat = set()
    forced = 0
    for v in tail:
        us = users.get(v, ())
        ok = bool(el[v]) and all(u in din for u in el[v])
        if not ok:
            for x in us:
                if x in din and x not in sat and last[x] == v:
                    ok = True
                    forced += 1
                    break
        if ok:
            din.add(v)
            for x in us:
                if x in din:
                    sat.add(x)
    return din, forced


def wset_play(g, order, rng, a):
    """Witness sets: up to --wit earlier and --wit later in-neighbours per
    vertex (0 = all of them, which is not maintainable for free and is
    run only as the limit).  The order stays valid by the stored
    witnesses: every non-direct vertex keeps at least one on each side.

    A vertex y that loses its last earlier in-neighbour moves to just
    after a later in-neighbour c, together with the vertices between
    them that the stored witnesses force along: wset_closure.  With one
    witness per side that is the set of W-descendants of mode wtopo.
    With two, a vertex moves only if both its earlier witnesses move.
    A witness that ends on the other side of its vertex is dropped, or
    kept as a witness of that other side if there is room.  All of this
    is O(k * wit) and uses no in-edge scan except that of y.

    Paid scans: y at its own repair; with --refresh the head of every
    deleted edge (both are one scan of at most k in-edges per deletion).
    A scan takes the farthest in-neighbours of each side.

    Unpaid, and the only thing counted: a "hard" repair, in which every
    in-neighbour of y is forced along.  --release then scans the
    in-neighbours of y, nearest first, for one with an earlier
    in-neighbour that is not forced (at most --rcap of them).  If that
    fails the exact delay rule runs; the in-edges of the forced vertices
    in the stretch and of every vertex left without a witness on some
    side are counted, or with --rebuild every vertex is rescanned.
    --krepair replaces the move by the exact delay rule run inside the
    subgraph K of the stored witness edges plus all in-edges of y (and of
    the vertices a release scanned).  K has at most 2 * wit * k edges
    besides those, the old order is valid for it everywhere but at y, so
    the rule applies iff K is flat, and its result is valid for the piece.
    Witnesses only change sides.  Hard then means: K is not flat; every
    vertex is rescanned.

    --objective hard makes the adversary greedy on the number of hard
    repairs instead of the scanned in-degree; hard2 also looks one step
    ahead (a deletion is valued by the number of hard repairs it leaves
    available) and lets quiet deletions compete.
    """
    k = g.k
    m0 = g.size()
    order = tuple(order)
    n = a.wit

    def far_side(ps, v, low):
        side = [u for u in bits(g.inm[v]) if (ps[u] < ps[v]) == low]
        side.sort(key=ps.__getitem__, reverse=not low)
        return side[:n] if n else side

    pos = {v: i for i, v in enumerate(order)}
    lo = [[] for _ in range(k)]
    hi = [[] for _ in range(k)]
    for v in order:
        if not g.direct[v]:
            lo[v] = far_side(pos, v, True)
            hi[v] = far_side(pos, v, False)

    def delete(e, cur, lo_, hi_):
        """Apply a deletion already made in g.  Returns the new order and
        [repair, hard, moved, hard scanned in-degree, hard scans, stretch
        in-degree, eligible entries, release scans, their in-degree,
        vertices forced by (B), witnesses that changed side]."""
        y = e[1]
        st = [0] * 11
        if g.direct[y]:
            lo_[y] = []
            hi_[y] = []
            return cur, st
        ps = {v: i for i, v in enumerate(cur)}
        if (e[0] < 0 or a.refresh
                or (a.krepair and (e[0] in lo_[y] or e[0] in hi_[y]))):
            # y is scanned: with --krepair both sides are taken afresh, so
            # that y never holds more than 2 * wit edges of K
            lo_[y] = far_side(ps, y, True)
            hi_[y] = far_side(ps, y, False)
        elif e[0] in lo_[y]:
            lo_[y] = far_side(ps, y, True)
        elif e[0] in hi_[y]:
            hi_[y] = far_side(ps, y, False)
        else:
            return cur, st
        if lo_[y] and hi_[y]:
            return cur, st
        low = not lo_[y]
        src = cur if low else cur[::-1]
        el, eh = (lo_, hi_) if low else (hi_, lo_)
        sp = {v: i for i, v in enumerate(src)}
        j = sp[y]
        if a.krepair:
            # the stored witness edges form a subgraph K; with all in-edges
            # of y added it is flat iff y has no dominator in it, and then
            # the exact delay rule runs inside K: no scan besides that of y
            st[0] = 1
            scanned = {y}

            def kpiece():
                kp = doc.Piece(k, [v for v in range(k) if g.direct[v]], [])
                for v in src:
                    if v in scanned:
                        for u in bits(g.inm[v]):
                            kp.add((u, v))
                    else:
                        for u in el[v]:
                            kp.add((u, v))
                        for u in eh[v]:
                            kp.add((u, v))
                return kp

            kp = kpiece()
            ok = head_free(kp, y)
            if a.check and not ok:
                # Lemma 10: K' can fail only if all in-neighbours of y
                # but at most one are reachable from y inside it
                seen = todo = 1 << y
                while todo:
                    b = todo & -todo
                    todo ^= b
                    new = kp.outm[b.bit_length() - 1] & ~seen
                    seen |= new
                    todo |= new
                assert popcount(g.inm[y] & ~seen) <= 1, e
            if not ok and a.release:
                for c in sorted(bits(g.inm[y]), key=sp.__getitem__):
                    if a.rcap and st[7] >= a.rcap:
                        break
                    st[7] += 1
                    st[8] += popcount(g.inm[c])
                    scanned.add(c)
                    kp = kpiece()
                    if head_free(kp, y):
                        ok = True
                        break
            if ok:
                new = delay_p(kp, src)[0]
                assert kp.valid(new), e
            else:
                st[1] = 1
                new = delay_p(g, src)[0]
                scanned = set(src)
                for v in src:
                    if not g.direct[v]:
                        st[3] += popcount(g.inm[v])
                        st[4] += 1
            nps = {v: i for i, v in enumerate(new)}
            for v in new:
                if g.direct[v]:
                    continue
                if v in scanned:
                    el[v] = far_side(nps, v, True)
                    eh[v] = far_side(nps, v, False)
                else:
                    known = el[v] + eh[v]
                    el[v] = [u for u in known if nps[u] < nps[v]]
                    eh[v] = [u for u in known if nps[u] > nps[v]]
                    assert el[v] and eh[v], (e, v)
            st[2] = movers(src, new, [1] * k)[0]
            return (new if low else new[::-1]), st
        din, forced = wset_closure(src, sp, y, el, eh)
        if a.check and n == 1:
            one = [x[0] if x else None for x in eh]
            one[y] = None
            assert din == w_desc(src, y, [x[0] if x else None for x in el], one), e
        ins = sorted(bits(g.inm[y]), key=sp.__getitem__)
        cands = [c for c in ins if c not in din]
        st[0] = 1
        st[6] = len(cands)
        if not cands and a.release:
            for c in ins:
                if a.rcap and st[7] >= a.rcap:
                    break
                st[7] += 1
                st[8] += popcount(g.inm[c])
                side = sorted((u for u in bits(g.inm[c]) if sp[u] < sp[c]),
                              key=sp.__getitem__)
                free = [u for u in side if u not in din]
                if not free:
                    continue
                side = free + [u for u in side if u in din]
                el[c] = side[:n] if n else side
                din, forced = wset_closure(src, sp, y, el, eh)
                if c not in din:
                    cands = [c]
                    break
        if cands:
            pref = cands[0]
            if a.entry == "far":
                pref = cands[-1]
            elif a.entry == "mid":
                pref = cands[(len(cands) - 1) // 2]
            for c in (pref, cands[0]):
                pc = sp[c]
                region = src[j:pc + 1]
                ride = tuple(v for v in region if v in din)
                rest = tuple(v for v in region if v not in din)
                new = src[:j] + rest + ride + src[pc + 1:]
                nps = {v: i for i, v in enumerate(new)}
                if any(nps[u] > nps[y] for u in bits(g.inm[y])):
                    break
            rs = set(ride)
            inreg = set(region)
            for v in rest:
                gone = [u for u in el[v] if u in rs]
                if gone:
                    el[v] = [u for u in el[v] if u not in rs]
                    assert el[v] or g.direct[v], (e, v)
                    for u in gone:
                        if not n or len(eh[v]) < n:
                            eh[v].append(u)
                            st[10] += 1
            for x in ride:
                if x == y:
                    continue
                gone = [h for h in eh[x] if h in inreg and h not in rs]
                if gone:
                    eh[x] = [h for h in eh[x] if h not in gone]
                    assert eh[x], (e, x)
                    for h in gone:
                        if not n or len(el[x]) < n:
                            el[x].append(h)
                            st[10] += 1
            el[y] = far_side(nps, y, True)
            eh[y] = far_side(nps, y, False)
            st[2] = min(len(ride), len(rest))
            st[9] = forced
        else:
            new, entry, _riders = delay_p(g, src)
            stretch = set(src[j:sp[entry] + 1])
            st[1] = 1
            st[5] = sum(popcount(g.inm[v]) for v in stretch)
            nps = {v: i for i, v in enumerate(new)}
            for v in new:
                if g.direct[v]:
                    continue
                if a.rebuild:
                    st[3] += popcount(g.inm[v])
                    st[4] += 1
                    el[v] = far_side(nps, v, True)
                    eh[v] = far_side(nps, v, False)
                    continue
                keepl = [u for u in el[v] if g.inm[v] >> u & 1 and nps[u] < nps[v]]
                keeph = [u for u in eh[v] if g.inm[v] >> u & 1 and nps[u] > nps[v]]
                scanned = v in din and v in stretch
                if n and keepl and keeph and not scanned:
                    el[v], eh[v] = keepl, keeph
                    continue
                if n or scanned or not (keepl and keeph):
                    st[3] += popcount(g.inm[v])
                    st[4] += 1
                el[v] = far_side(nps, v, True)
                eh[v] = far_side(nps, v, False)
            st[2] = movers(src, new, [1] * k)[0]
        return (new if low else new[::-1]), st

    def armed(cur, lo_, hi_):
        """Critical edges whose deletion would now be a hard repair."""
        cnt = 0
        for e, _side in critical(g, cur):
            g.remove(e)
            if head_free(g, e[1]):
                cnt += delete(e, cur, [list(x) for x in lo_],
                              [list(x) for x in hi_])[1][1]
            g.add(e)
        return cnt

    watch = a.sequence == "watch"
    ahead = a.objective == "hard2"
    tot = [0] * 11
    steps = most = mostrel = 0
    relhist = {}
    own = [0] * k
    short = sides = 0
    while True:
        best = None
        crit = critical(g, order)
        rng.shuffle(crit)
        tried = 0
        pool = [e for e, _side in crit]
        if ahead:
            # quiet deletions compete too: they can set a hard repair up
            more = []
            for cls in reversed(quiet_classes(g, order)):
                rng.shuffle(cls)
                more.extend(cls)
            pool += more[:a.quiet if a.quiet else k]
        for e in pool:
            if a.sample and tried >= a.sample:
                break
            g.remove(e)
            if head_free(g, e[1]):
                tried += 1
                lo2 = [list(x) for x in lo]
                hi2 = [list(x) for x in hi]
                new, st = delete(e, order, lo2, hi2)
                if a.objective == "wit":
                    key = (st[3], st[1], st[8], st[2])
                elif a.objective == "hard":
                    key = (st[1], st[7], st[0], -st[6], st[2])
                elif ahead:
                    key = (st[1], armed(new, lo2, hi2), st[7], st[0])
                else:
                    key = (st[2], st[3])
                if watch:
                    key = (0,)
                if best is None or key > best[0]:
                    best = (key, e, new, st, lo2, hi2)
                if watch:
                    g.add(e)
                    break
            g.add(e)
        if best is None:
            e = quiet_edge(g, order, rng)
            if e is None:
                break
            order, st = delete(e, order, lo, hi)
        else:
            _key, e, order, st, lo, hi = best
            g.remove(e)
            own[e[1]] += 1
        steps += 1
        for i in range(11):
            tot[i] += st[i]
        most = max(most, st[2])
        mostrel = max(mostrel, st[7])
        if st[0]:
            relhist[st[7]] = relhist.get(st[7], 0) + 1
        ps = {v: i for i, v in enumerate(order)}
        seen = 0
        for v in order:
            if not g.direct[v]:
                have = popcount(g.inm[v] & seen)
                if have >= 2:
                    sides += 1
                    short += len(lo[v]) == 1
                have = popcount(g.inm[v] & ~seen & ~(1 << v))
                if have >= 2:
                    sides += 1
                    short += len(hi[v]) == 1
            seen |= 1 << v
        if a.check:
            assert g.valid(order), e
            for v in order:
                if g.direct[v]:
                    continue
                assert lo[v] and hi[v], (e, v)
                assert len(set(lo[v])) == len(lo[v]) and len(set(hi[v])) == len(hi[v]), (e, v)
                assert not n or len(lo[v]) + len(hi[v]) <= 2 * n, (e, v)
                assert not n or a.krepair or max(len(lo[v]), len(hi[v])) <= n, (e, v)
                for u in lo[v]:
                    assert g.inm[v] >> u & 1 and ps[u] < ps[v], (e, v, u)
                for u in hi[v]:
                    assert g.inm[v] >> u & 1 and ps[u] > ps[v], (e, v, u)
                if not n:
                    assert len(lo[v]) + len(hi[v]) == popcount(g.inm[v]), (e, v)
    reps = max(1, tot[0])
    return {
        "k": k, "m0": m0, "steps": steps, "repairs": tot[0],
        "policy": "wset", "wit": n, "refresh": bool(a.refresh), "entry": a.entry,
        "rcap": a.rcap, "rebuild": bool(a.rebuild or a.krepair),
        "krepair": bool(a.krepair),
        "hard_over_k": round(tot[1] / k, 3),
        "hard_over_klnk": round(tot[1] / (k * math.log(k)), 4),
        "release_scans_over_steps": round(tot[7] / max(1, steps), 4),
        "objective": "watch" if watch else a.objective,
        "family": a.family, "sample": a.sample,
        "hard": tot[1], "hard_share": round(tot[1] / reps, 4),
        "hard_scans": tot[4], "hard_scan_cost": tot[3],
        "hard_scan_cost_over_m0k": round(tot[3] / (m0 * k), 5),
        "hard_stretch_cost_over_m0k": round(tot[5] / (m0 * k), 5),
        "hard_scans_over_m0": round(tot[4] / m0, 4),
        "moved": tot[2], "moved_per_repair": round(tot[2] / reps, 2),
        "moved_over_k2": round(tot[2] / (k * k), 4), "max_moved": most,
        "eligible_entries_per_repair": round(tot[6] / reps, 2),
        "release": bool(a.release), "release_scans": tot[7],
        "release_scans_per_repair": round(tot[7] / reps, 3),
        "release_scan_cost_over_m0k": round(tot[8] / (m0 * k), 5),
        "unpaid_over_m0k": round((tot[3] + tot[8]) / (m0 * k), 5),
        "max_release_scans": mostrel,
        "release_scans_histogram": {str(q): relhist[q] for q in sorted(relhist)},
        "forced_by_later_witness": tot[9], "witnesses_changed_side": tot[10],
        "single_witness_share": round(short / max(1, sides), 4),
        "max_repairs_vertex_over_k": round(max(own) / k, 3),
        "repairs_over_m0": round(tot[0] / m0, 3), "final_m": g.size(),
    }


def oriented(g, sigma, a, b):
    """Exact data for the valid orders that start with a and end with b:
    (their number, beta, theta, least number of vertices to move from
    sigma to one of them).  beta[v] is the least position of v, theta[v]
    its least distance from the top."""
    k = g.k
    n = 1 << k
    full = n - 1
    cnt = tables(g, keep=True)[4]
    ok = bytearray(n)
    ok[0] = ok[full] = 1
    for s in range(1, full):
        if cnt[s] and s >> a & 1 and not s >> b & 1:
            ok[s] = 1
    down = [0] * n
    down[0] = 1
    for s in range(1, n):
        if ok[s]:
            down[s] = sum(down[s ^ 1 << v] for v in bits(s))
    up = [0] * n
    up[full] = 1
    for s in range(full - 1, -1, -1):
        if ok[s] and down[s]:
            up[s] = sum(up[s | 1 << v] for v in bits(full ^ s))
    beta = [k] * k
    theta = [k] * k
    pos = {v: i + 1 for i, v in enumerate(sigma)}
    best = {0: {0: 0}}
    kept = 0
    live = [s for s in range(n) if ok[s] and down[s] and up[s]]
    live.sort(key=popcount)
    on = set(live)
    for s in live:
        p = popcount(s)
        if 0 < s < full:
            for v in bits(s):
                if p < beta[v]:
                    beta[v] = p
            for v in bits(full ^ s):
                if k - p < theta[v]:
                    theta[v] = k - p
        cur = best.pop(s, None)
        if cur is None:
            continue
        if s == full:
            kept = max(cur.values())
            continue
        # longest common subsequence with sigma over all chains through s
        for v in bits(full ^ s):
            t = s | 1 << v
            if t in on:
                d = best.setdefault(t, {})
                for j, ln in cur.items():
                    if d.get(j, -1) < ln:
                        d[j] = ln
                    if pos[v] > j and d.get(pos[v], -1) < ln + 1:
                        d[pos[v]] = ln + 1
    return down[full], beta, theta, k - kept


def named_piece(direct, edges, sigma):
    """Piece whose vertices are numbered in the order sigma (a name list)."""
    ix = {q: i for i, q in enumerate(sigma)}
    g = doc.Piece(len(sigma), [ix[q] for q in direct],
                  [(ix[p], ix[q]) for p, q in edges])
    return g, tuple(range(len(sigma))), ix


def ex_flip(r, s):
    """Head y with r riders against s followers of the anchor c."""
    ds = ["d%d" % i for i in range(1, r + 1)]
    us = ["u%d" % i for i in range(1, s + 1)]
    edges = [("x", "y"), ("c", "y"), ("t", "y")]
    for p, q in zip(["y"] + ds, ds):
        edges += [(p, q), ("t", q)]
    for p, q in zip(us, us[1:]):
        edges += [(p, q), ("c", q)]
    g, sigma, ix = named_piece(["a", "b", "x", "u1", "c", "t"], edges,
                               ["a", "x", "y"] + ds + us + ["c", "t", "b"])
    return g, sigma, ix, ("x", "y")


def ex_atyp(length, n, r):
    """Three bidirected chains X, N, D between the ends; the head of D is
    fed by the top of X and the top of N.  The order has D above X."""
    xs = ["x%d" % i for i in range(1, length + 1)]
    ns = ["n%d" % i for i in range(1, n + 1)]
    ds = ["d%d" % i for i in range(1, r + 1)]
    edges = [(ns[-1], ds[0])]
    for chain, low in ((xs, "a"), (ns, "a"), (ds, xs[-1])):
        for p, q, nx in zip([low] + chain, chain, chain[1:] + ["b"]):
            edges += [(p, q), (nx, q)]
    g, sigma, ix = named_piece(["a", "b"], edges, ["a"] + xs + ds + ns + ["b"])
    return g, sigma, ix, (xs[-1], ds[0])


def ex_three(r, n, longer):
    """Chain D (head y) below one bidirected chain made of N then M; y is
    fed by a free direct x, by the top of N and by its chain successor."""
    ds = ["d%d" % i for i in range(1, r + 1)]
    cs = ["n%d" % i for i in range(1, n + 1)] + ["m%d" % i for i in range(1, longer + 1)]
    edges = [("x", ds[0]), ("n%d" % n, ds[0]), (ds[1], ds[0])]
    for p, q, nx in zip(ds, ds[1:], ds[2:] + ["b"]):
        edges += [(p, q), (nx, q)]
    for p, q, nx in zip(["a"] + cs, cs, cs[1:] + ["b"]):
        edges += [(p, q), (nx, q)]
    g, sigma, ix = named_piece(["a", "b", "x"], edges, ["a", "x"] + ds + cs + ["b"])
    return g, sigma, ix, ("x", ds[0])


def examples():
    """Hand-built pieces, evaluated exactly before and after one deletion,
    with the ends a and b held fixed."""
    for title, (g, sigma, ix, cut) in (
            ("three chains r=3 n=3 M=2", ex_three(3, 3, 2)),
            ("three chains r=3 n=3 M=6", ex_three(3, 3, 6)),
            ("three chains r=3 n=3 M=8", ex_three(3, 3, 8)),
            ("flip r=3 s=3", ex_flip(3, 3)), ("flip r=4 s=4", ex_flip(4, 4)),
            ("atypical L=2 n=3 r=3", ex_atyp(2, 3, 3)),
            ("atypical L=6 n=3 r=3", ex_atyp(6, 3, 3)),
            ("atypical L=8 n=3 r=3", ex_atyp(8, 3, 3))):
        assert g.is_flat() and g.valid(sigma), title
        a, b = ix["a"], ix["b"]
        n0, beta0, theta0, _ = oriented(g, sigma, a, b)
        beta_ok = g.valid(tuple(sorted(sigma, key=lambda v: (beta0[v], v))))
        g.remove((ix[cut[0]], ix[cut[1]]))
        assert g.is_flat() and not g.valid(sigma), title
        n1, beta1, theta1, move = oriented(g, sigma, a, b)
        changed = sum(beta0[v] != beta1[v] or theta0[v] != theta1[v] for v in sigma)
        print(json.dumps({
            "example": title, "k": g.k, "deleted": "%s->%s" % cut,
            "orders_before": n0, "orders_after": n1,
            "ln_lost": round(math.log(n0 / n1), 4),
            "k_times_ln_lost": round(g.k * math.log(n0 / n1), 2),
            "depth_sum_before": sum(beta0) + sum(theta0),
            "depth_sum_after": sum(beta1) + sum(theta1),
            "vertices_with_changed_depth": changed,
            "least_vertices_to_move": move,
            "sorting_by_beta_was_valid": beta_ok,
        }, sort_keys=True))
    for r in (3, 6, 10):
        moved = []
        for seed in range(40):
            g, sigma, ix, cut = ex_flip(r, r)
            par = harmonic_par(g.k, random.Random(seed))
            before = harmonic_order(g, par, exact=True)
            g.remove((ix[cut[0]], ix[cut[1]]))
            after = harmonic_order(g, par, before, exact=True)
            assert g.valid(after), (r, seed)
            moved.append(movers(before, after, [1] * g.k)[0])
        print(json.dumps({
            "example": "flip r=s=%d under the harmonic order" % r, "k": g.k,
            "draws": len(moved), "mean_vertices_moved": round(sum(moved) / len(moved), 2),
            "max_vertices_moved": max(moved),
        }, sort_keys=True))
    examples_more()
    return 0


KEYS = {
    "beta": lambda b, t: b,
    "beta-theta": lambda b, t: b - t,
    "beta,-theta": lambda b, t: 1000 * b - t,
    "beta/(beta+theta)": lambda b, t: round(b / (b + t), 9),
}


def key_orders(g, rng, a):
    """Is an order sorted by a key computed from the monotone depths valid?

    At every step of a random deletion sequence and for up to three pairs
    of end candidates: beta and theta of Lemma 2a, then for each key
    whether every vertex has an in-neighbour of smaller and one of larger
    key ("strict"), and if not whether at least some valid order is
    non-decreasing in the key.
    """
    k = g.k
    full = (1 << k) - 1
    stat = {q: [0, 0, 0] for q in KEYS}
    while True:
        cnt = tables(g, keep=True)[4]
        fam = [t for t in range(1, full) if cnt[t]]
        inf = set(fam) | {0, full}
        ends = [v for v in range(k) if cnt[1 << v]]
        pairs = [(x, y) for x in ends for y in ends if x != y]
        rng.shuffle(pairs)
        for lo, hi in pairs[:3]:
            beta = [k] * k
            theta = [k] * k
            for t in fam:
                if t >> lo & 1 and not t >> hi & 1:
                    size = popcount(t)
                    for v in range(k):
                        if t >> v & 1:
                            beta[v] = min(beta[v], size)
                        else:
                            theta[v] = min(theta[v], k - size)
            for q, f in KEYS.items():
                key = [f(beta[v], theta[v]) for v in range(k)]
                key[lo], key[hi] = -10 ** 9, 10 ** 9
                stat[q][0] += 1
                if all(g.direct[v]
                       or (any(key[u] < key[v] for u in bits(g.inm[v]))
                           and any(key[u] > key[v] for u in bits(g.inm[v])))
                       for v in range(k)):
                    continue
                stat[q][1] += 1
                cur = {0}
                for _ in range(k):
                    nxt = set()
                    for t in cur:
                        rest = [v for v in range(k) if not t >> v & 1]
                        least = min(key[v] for v in rest)
                        nxt.update(t | 1 << v for v in rest
                                   if key[v] == least and (t | 1 << v) in inf)
                    cur = nxt
                stat[q][2] += full not in cur
        es = g.edges()
        rng.shuffle(es)
        for e in es:
            g.remove(e)
            if g.is_flat():
                break
            g.add(e)
        else:
            break
    row = {"k": k}
    for q, (n, strict, none) in stat.items():
        row[q] = {"tests": n, "not_strict": strict, "no_valid_order_sorted_by_key": none}
    return row


def ex_heads(h, r):
    """h heads under a chain that every head feeds.  Each head has its own
    feeder below and its own entry above the chain; the entries are made
    heavier than the heads so that the two-sided rule pushes."""
    xs = ["x%d" % i for i in range(h)]
    ys = ["y%d" % i for i in range(h)]
    ns = ["n%d" % i for i in range(r)]
    cs = ["c%d" % i for i in range(h)]
    zs = ["z%d" % i for i in range(r + 6)]
    edges = []
    for i in range(h):
        edges += [(xs[i], ys[i]), (cs[i], ys[i]), ("t", ys[i])]
        edges += [(cs[i], z) for z in zs]
        edges += [(ys[i], n) for n in ns[1:]]
    for q, n in zip(ns, ns[1:]):
        edges += [(q, n), ("t", n)]
    g, sigma, ix = named_piece(xs + [ns[0]] + cs + ["t"] + zs, edges,
                               xs + ys + ns + cs + ["t"] + zs)
    return g, sigma, ix, list(zip(xs, ys))


def ex_chain(h, r, deep=False):
    """Family aimed at the sparse subgraph of mode wset --krepair.

    h heads: the first fed by a direct u, each next one by the head
    before it.  r children: every head feeds every child and every child
    feeds every head.  Above them w1 and a direct w; w feeds w1 and every
    child, w1 feeds every child and is fed by the last child.  Each child
    j has one more in-neighbour, a direct a_j placed between the children
    and w1.  The two farthest later in-neighbours of a child are w and
    w1, so the edge a_j -> child is the one a sparse subgraph never
    holds, and without it the children hang on the chain of heads.
    With deep, a_j feeds a vertex d_j instead, d_j feeds the child and
    is fed by every head, w1 and w: the missing edge is one step further
    from the heads.  Returns (piece, order)."""
    ys = ["y%d" % i for i in range(h)]
    cs = ["c%d" % j for j in range(r)]
    as_ = ["a%d" % j for j in range(r)]
    ds = ["d%d" % j for j in range(r)] if deep else []
    edges = [("w", "w1"), (cs[-1], "w1"), ("u", ys[0])]
    edges += list(zip(ys, ys[1:]))
    for j, c in enumerate(cs):
        edges += [("w", c), ("w1", c)]
        for y in ys:
            edges += [(y, c), (c, y)]
        if deep:
            edges += [(as_[j], ds[j]), (ds[j], c), ("w", ds[j]), ("w1", ds[j])]
            edges += [(y, ds[j]) for y in ys]
        else:
            edges.append((as_[j], c))
    g, sigma, _ix = named_piece(["u", "w"] + as_, edges,
                                ["u"] + ys + cs + ds + as_ + ["w1", "w"])
    return g, sigma


def ex_ring(layers, size):
    """Layers V_0 .. V_{L-1} of the given size; every vertex of a layer
    feeds every vertex of the next one and the last layer feeds the
    first.  A direct u feeds V_0 and a direct w feeds the other layers.
    All of it is one strongly connected block, and an in-edge that a
    stored subgraph misses is found only two steps back from the vertex
    that needs it (for three layers).  Returns (piece, order)."""
    vs = [["v%d_%d" % (i, j) for j in range(size)] for i in range(layers)]
    edges = [("u", q) for q in vs[0]]
    for i in range(layers):
        for q in vs[i]:
            edges += [(q, t) for t in vs[(i + 1) % layers]]
        if i:
            edges += [("w", q) for q in vs[i]]
    g, sigma, _ix = named_piece(["u", "w"], edges,
                                ["u"] + [q for row in vs for q in row] + ["w"])
    return g, sigma


def ex_dag(k, p, q, rng):
    """Random flat piece whose sibling graph is acyclic: vertex i takes
    in-edges from earlier-numbered vertices only, and is direct if it
    would otherwise have fewer than two of them.  The order is built as
    in the acyclic case of the literature: a vertex is inserted between
    two of its in-neighbours.  Returns (piece, order)."""
    direct = []
    edges = []
    order = []
    for v in range(k):
        ins = [u for u in range(v) if rng.random() < p]
        if len(ins) < 2 or rng.random() < q:
            direct.append(v)
        edges += [(u, v) for u in ins]
        if v in direct:
            order.insert(rng.randrange(len(order) + 1), v)
        else:
            a, b = sorted(order.index(u) for u in rng.sample(ins, 2))
            order.insert(rng.randrange(a + 1, b + 1), v)
    return doc.Piece(k, direct, edges), tuple(order)


def sccs(g):
    """Strongly connected components of the sibling graph, as bit masks."""
    out = []
    left = g.alive
    while left:
        v = (left & -left).bit_length() - 1
        fwd = bwd = 1 << v
        for masks, seen in ((g.outm, "f"), (g.inm, "b")):
            cur = todo = 1 << v
            while todo:
                b = todo & -todo
                todo ^= b
                new = masks[b.bit_length() - 1] & left & ~cur
                cur |= new
                todo |= new
            if seen == "f":
                fwd = cur
            else:
                bwd = cur
        out.append(fwd & bwd)
        left &= ~(fwd & bwd)
    return out


def flat_by_components(g):
    """Lemma 10(3): flatness decided component by component.

    A component needs a direct vertex or two different in-neighbours
    outside it, and inside it every vertex must be reachable from the
    entries (direct vertices and heads of edges from outside) when any
    other vertex of the component is removed."""
    for comp in sccs(g):
        members = list(bits(comp))
        outside = 0
        entries = 0
        has_direct = False
        for v in members:
            ext = g.inm[v] & ~comp
            outside |= ext
            if g.direct[v]:
                has_direct = True
            if g.direct[v] or ext:
                entries |= 1 << v
        if not has_direct and popcount(outside) < 2:
            return False
        for w in members:
            seen = todo = entries & ~(1 << w)
            while todo:
                b = todo & -todo
                todo ^= b
                new = g.outm[b.bit_length() - 1] & comp & ~(1 << w) & ~seen
                seen |= new
                todo |= new
            if seen != comp & ~(1 << w):
                return False
    return True


def reach_from(g, start, ban):
    """Vertices reachable from the set start without entering ban."""
    seen = todo = start & ~ban
    while todo:
        b = todo & -todo
        todo ^= b
        new = g.outm[b.bit_length() - 1] & ~ban & ~seen
        seen |= new
        todo |= new
    return seen


def dominates_by_pivots(g, pivots, w, v):
    """Lemma 11: does w lie on every root path to v, decided from paths
    sorted by the last pivot they visit?  pivots is a bit mask that does
    not contain v.

    A path that visits no pivot must avoid w inside the piece without
    the pivots.  A path whose last pivot is q needs q reachable without
    w, and then v reachable from q without w and without any pivot."""
    ban = pivots | 1 << w
    if g.reach(ban) >> v & 1:
        return False
    alive = g.reach(1 << w)
    for q in bits(pivots & ~(1 << w)):
        if alive >> q & 1 and reach_from(g, g.outm[q], ban) >> v & 1:
            return False
    return True


def reach_by_pivots(g, pivots, w, v):
    """Lemma 11 applied to the pivots as well: is v (not a pivot)
    reachable from the root without w?  Every question asked is about
    walks that avoid w and meet no pivot on the way, from the root or
    from one pivot; if the pivots meet every cycle these live in acyclic
    graphs.  The pivots reachable without w are a least fixed point."""
    ban = pivots | 1 << w
    base = g.reach(ban)
    if base >> v & 1:
        return True
    live = 0
    todo = []
    for q in bits(pivots & ~(1 << w)):
        if g.direct[q] or g.inm[q] & base:
            live |= 1 << q
            todo.append(q)
    while todo:
        q = todo.pop()
        far = reach_from(g, g.outm[q], ban)
        if far >> v & 1:
            return True
        for t in bits(pivots & ~(1 << w) & ~live):
            if g.outm[q] >> t & 1 or g.inm[t] & far:
                live |= 1 << t
                todo.append(t)
    return False


def examples_more():
    """flip without its isolated ends; fragile and robust orders of flip;
    the heads family under the two-sided rule with far witnesses."""
    for r in (2, 3, 4, 5, 6):
        ds = ["d%d" % i for i in range(1, r + 1)]
        us = ["u%d" % i for i in range(1, r + 1)]
        edges = [("x", "y"), ("c", "y"), ("t", "y")]
        for q, v in zip(["y"] + ds, ds):
            edges += [(q, v), ("t", v)]
        for q, v in zip(us, us[1:]):
            edges += [(q, v), ("c", v)]
        g, sigma, ix = named_piece(["x", "u1", "c", "t"], edges,
                                   ["x", "y"] + ds + us + ["c", "t"])
        n0, _c, _s, depth0, _n = tables(g)
        g.remove((ix["x"], ix["y"]))
        assert g.is_flat() and not g.valid(sigma)
        n1, _c, _s, depth1, _n = tables(g)
        print(json.dumps({
            "example": "flip without ends r=s=%d" % r, "k": g.k,
            "must_move": r, "ln_lost": round(math.log(n0 / n1), 4),
            "k_times_ln_lost": round(g.k * math.log(n0 / n1), 2),
            "depth_sum_before": sum(depth0), "depth_sum_after": sum(depth1),
        }, sort_keys=True))
    for r in (3, 4):
        g, sigma, ix, _cut = ex_flip(r, r)
        ds = ["d%d" % i for i in range(1, r + 1)]
        us = ["u%d" % i for i in range(1, r + 1)]
        robust = tuple(ix[q] for q in ["a", "x"] + us + ["c", "y"] + ds + ["t", "b"])
        assert g.valid(robust)
        worst = {"given": 0, "robust": 0}
        for e in g.edges():
            g.remove(e)
            if g.is_flat():
                for name, order in (("given", sigma), ("robust", robust)):
                    if not g.valid(order):
                        worst[name] = max(worst[name], oriented(g, order, ix["a"], ix["b"])[3])
            g.add(e)
        print(json.dumps({
            "example": "flip r=s=%d, worst single deletion" % r, "k": g.k,
            "must_move_from_given_order": worst["given"],
            "must_move_from_robust_order": worst["robust"],
        }, sort_keys=True))
    for h, r in ((4, 8), (8, 16), (16, 32)):
        g, order, ix, cuts = ex_heads(h, r)
        assert g.is_flat() and g.valid(order)
        m0 = g.size()
        wit = Witnesses(g, order, "far", 0)
        kinds = set()
        for x, y in cuts:
            g.remove((ix[x], ix[y]))
            assert g.is_flat()
            res = canon2p(g, order, weights(g), ix[y], "lo")
            order = res[1]
            kinds.add(res[3])
            wit.settle(g, order)
        print(json.dumps({
            "example": "heads h=%d r=%d" % (h, r), "k": g.k, "m0": m0,
            "deletions": h, "repairs": "/".join(sorted(kinds)),
            "scans": wit.ncross, "scans_per_deletion": round(wit.ncross / h, 1),
            "scans_over_m0": round(wit.ncross / m0, 3),
            "scan_cost_over_m0k": round(wit.cross / (m0 * g.k), 4),
        }, sort_keys=True))


def selftest(seeds=40, k=7):
    """Brute-force cross-check of tables(), head_free(), canon2p(), the
    uniform sampler, the harmonic order and flat_by_components()."""
    import itertools
    checked = harm = 0
    comp_tests = comp_flat = piv_tests = 0
    prng = random.Random(5 * 10 ** 6)
    for seed in range(seeds):
        rng = random.Random(10 ** 6 + seed)
        for dens in (0.15, 0.3, 0.5):
            h = doc.Piece(k, [], [])
            for v in range(k):
                if rng.random() < 0.3:
                    h.add((-1, v))
                for u in range(k):
                    if u != v and rng.random() < dens:
                        h.add((u, v))
            for _ in range(12):
                assert flat_by_components(h) == h.is_flat(), (seed, dens)
                comp_tests += 1
                comp_flat += h.is_flat()
                es = h.edges()
                if not es:
                    break
                h.remove(rng.choice(es))
        h = doc.random_flat(k, 0.5, 0.15, rng)[0]
        for _ in range(25):
            assert flat_by_components(h) == h.is_flat(), seed
            comp_tests += 1
            comp_flat += h.is_flat()
            if not h.cnt:
                break
            h.remove(rng.choice(h.edges()))
            if _ % 6 == 0:
                everything = h.reach(0)
                piv = 0
                for q in range(k):
                    if prng.random() < 0.3:
                        piv |= 1 << q
                for v in bits(everything & ~piv):
                    for w in range(k):
                        if w != v:
                            cut = not h.reach(1 << w) >> v & 1
                            assert dominates_by_pivots(h, piv, w, v) == cut, (seed, piv, w, v)
                            assert reach_by_pivots(h, piv, w, v) != cut, (seed, piv, w, v)
                            piv_tests += 1
        d, dorder = ex_dag(k + 5, 0.4, 0.15, rng)
        assert d.is_flat() and d.valid(dorder) and flat_by_components(d), seed
        assert all(popcount(c) == 1 for c in sccs(d)), seed
        rng = random.Random(seed)
        g, order = doc.random_flat(k, 0.5, 0.15, rng)
        par = harmonic_par(k, rng)
        valid = [p for p in itertools.permutations(range(k)) if g.valid(p)]
        n, canp, _size, depth, cnt = tables(g, keep=True)
        assert n == len(valid), (seed, n, len(valid))
        for v in range(k):
            m = 0
            for p in valid:
                for u in p[p.index(v) + 1:]:
                    m |= 1 << u
            assert m == canp[v], (seed, v)
            assert depth[v] == min(min(p.index(v) + 1, k - p.index(v)) for p in valid), (seed, v)
        assert g.valid(sample_order(g, cnt, rng)), seed
        assert g.valid(harmonic_order(g, par, exact=True)), seed
        harm += 1
        crit = dict(critical(g, order))
        for e in g.edges():
            g.remove(e)
            flat = g.is_flat()
            assert flat == head_free(g, e[1]), (seed, e)
            if flat:
                left = [p for p in valid if g.valid(p)]
                assert tables(g)[0] == len(left), (seed, e)
                assert g.valid(harmonic_order(g, par, exact=True)), (seed, e)
                harm += 1
                assert (e in crit) == (not g.valid(order)), (seed, e)
                if e in crit:
                    w = weights(g)
                    cost, new = canon2p(g, order, w, e[1], crit[e])[:2]
                    opt = min(movers(order, p, w)[0] for p in left)
                    assert g.valid(new) and cost >= opt, (seed, e)
                    checked += 1
            g.add(e)
    print("selftest ok: %d pieces, %d repairs compared with brute force, "
          "%d harmonic orders valid, %d component tests (%d flat), "
          "%d pivot tests" % (seeds, checked, harm, comp_tests, comp_flat, piv_tests))
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--mode", default="scale",
                    choices=["scale", "exact", "selftest", "resample", "harmonic",
                             "lex", "lex2", "examples", "redraw", "replay",
                             "witness", "keys", "wtopo", "wset"])
    ap.add_argument("--wit", type=int, default=2,
                    help="mode wset: witnesses kept per side (0 = all in-neighbours)")
    ap.add_argument("--refresh", action="store_true",
                    help="mode wset: every deletion rescans its head")
    ap.add_argument("--rcap", type=int, default=0,
                    help="mode wset: most release scans in one repair (0 = no cap)")
    ap.add_argument("--rebuild", action="store_true",
                    help="mode wset: a hard repair rescans every vertex")
    ap.add_argument("--krepair", action="store_true",
                    help="mode wset: repair with the exact delay rule inside the "
                         "subgraph of stored witness edges; hard = that subgraph "
                         "is not flat, and then every vertex is rescanned")
    ap.add_argument("--entry", default="near", choices=["near", "mid", "far"],
                    help="mode wtopo: which eligible in-neighbour becomes the new witness")
    ap.add_argument("--release", action="store_true",
                    help="mode wtopo: before the exact rule, scan the in-neighbours "
                         "of the violated vertex for one that can be made eligible")
    ap.add_argument("--wchoice", default="far", choices=["far", "near", "shallow"],
                    help="mode wtopo: which in-neighbour a scan takes as witness")
    ap.add_argument("--variant", default="gap", choices=["gap", "slot", "adjacent"],
                    help="policy attach: where a re-attached vertex lands")
    ap.add_argument("--sampler", default="ranked",
                    choices=["uniform", "ranked", "harmonic", "lex", "lex2"],
                    help="redraw mode: where a fresh order comes from")
    ap.add_argument("--sequence", default="random",
                    choices=["random", "lowfirst", "canon2p", "watch"],
                    help="redraw and replay modes: the fixed deletion sequence "
                         "(watch, replay only: an adversary that sees the order)")
    ap.add_argument("--base", type=int, default=16,
                    help="ranked sampler: weight ratio between consecutive ranks")
    ap.add_argument("--depth", type=int, default=12,
                    help="ranked sampler: ranks beyond this share one weight")
    ap.add_argument("--family", default="random",
                    choices=["random", "blocks", "chain", "chain2", "ring", "dag"])
    ap.add_argument("--ring", type=int, nargs=2, default=[3, 8],
                    metavar=("LAYERS", "SIZE"), help="family ring (see ex_ring)")
    ap.add_argument("--chain", type=int, nargs=2, default=[8, 8],
                    metavar=("HEADS", "CHILDREN"),
                    help="families chain and chain2 (see ex_chain)")
    ap.add_argument("--blocks", type=int, nargs=4, default=[4, 4, 6, 6],
                    metavar=("HEADS", "ANCHORS", "RIDERS", "FOLLOWERS"))
    ap.add_argument("--unit", action="store_true",
                    help="every vertex weighs 1: cost = number of vertices moved")
    ap.add_argument("--ply2", action="store_true",
                    help="scale adversary: value every deletion, quiet ones too, by "
                         "its repair plus the dearest repair it leaves available")
    ap.add_argument("--lookahead", action="store_true",
                    help="let the adversary set up a critical edge first")
    ap.add_argument("--trials", type=int, default=200,
                    help="resample mode: runs over the fixed deletion sequence")
    ap.add_argument("--policy", choices=["canon2p", "exact", "attach", "delay"], default="canon2p")
    ap.add_argument("--k", type=int, nargs="+", default=[8, 12, 16])
    ap.add_argument("--p", type=float, default=0.5)
    ap.add_argument("--q", type=float, default=0.15)
    ap.add_argument("--heavy", type=int, default=0)
    ap.add_argument("--heavy-frac", type=float, default=0.0)
    ap.add_argument("--seeds", type=int, default=3)
    ap.add_argument("--seed0", type=int, default=20261123)
    ap.add_argument("--sample", type=int, default=0,
                    help="critical edges evaluated per step (0 = all)")
    ap.add_argument("--max-movers", type=int, default=8)
    ap.add_argument("--quiet", type=int, default=0,
                    help="mode wset, objective hard2: quiet deletions tried per "
                         "step (0 = k)")
    ap.add_argument("--objective", choices=["cost", "ecost", "wit", "hard", "hard2"],
                    default="cost",
                    help="ecost = weight moved besides the violated vertex and the "
                         "entry; wit = in-degrees of the vertices whose farthest "
                         "witness changes sides")
    ap.add_argument("--check", action="store_true",
                    help="assert full flatness after every deletion")
    ap.add_argument("--output")
    a = ap.parse_args(argv)
    if a.mode == "selftest":
        return selftest()
    if a.mode == "examples":
        return examples()
    rows = []
    for k in a.k if a.family in ("random", "dag") else [0]:
        for s in range(a.seeds):
            rng = random.Random(a.seed0 + 1000 * k + s)
            if a.family == "blocks":
                g, order = blocks(*a.blocks)
            elif a.family == "ring":
                g, order = ex_ring(*a.ring)
            elif a.family == "dag":
                g, order = ex_dag(k, a.p, a.q, rng)
            elif a.family != "random":
                g, order = ex_chain(a.chain[0], a.chain[1], a.family == "chain2")
            else:
                g, order = doc.random_flat(k, a.p, a.q, rng, a.heavy, a.heavy_frac)
            if a.mode == "resample":
                row = resample_demo(g, rng, a)
            elif a.mode == "redraw":
                row = redraw_runs(g, order, rng, a)
            elif a.mode == "replay":
                row = replay_runs(g, order, rng, a)
            elif a.mode == "witness":
                row = witness_play(g, order, rng, a)
            elif a.mode == "keys":
                row = key_orders(g, rng, a)
            elif a.mode == "wtopo":
                row = wtopo_play(g, order, rng, a)
            elif a.mode == "wset":
                row = wset_play(g, order, rng, a)
            elif a.mode in ("harmonic", "lex", "lex2"):
                row = play_harmonic(g, rng, a)
            else:
                row = play(g, order, rng, a)
            row.update(seed=s, mode=a.mode)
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
