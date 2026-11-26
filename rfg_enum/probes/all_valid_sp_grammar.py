"""Discover a finite two-terminal automaton for all-valid SP blocks.

This is an exact structural experiment.  It enumerates directed simple
two-terminal series-parallel networks (three possible nonempty states per
edge), canonically up to permutations of the internal vertices while keeping
the ordered poles fixed.  It then records which pole-edge closures are strong,
biconnected and everywhere reducible.

The next stage refines networks by all series/parallel contexts.  A small,
stable quotient is the technology-cell alphabet needed by an all-orders
unlabelled cycle-index generator; a growing quotient is an exact diagnostic
that the interface signature needs more state.
"""

from __future__ import annotations

import argparse
import itertools
import math
import pathlib
import sys
import time
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache


try:
    from rfg_enum import core as C
except ModuleNotFoundError:
    # Keep the provenance probe directly runnable from a repository checkout,
    # as well as through ``python -m rfg_enum.probes.all_valid_sp_grammar``.
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
    from rfg_enum import core as C


def arc(mask: int, n: int, a: int, b: int) -> int:
    return (mask >> (a * n + b)) & 1


def relabel(mask: int, n: int, old_at_new: tuple[int, ...]) -> int:
    out = 0
    for i, oi in enumerate(old_at_new):
        for j, oj in enumerate(old_at_new):
            if i != j and arc(mask, n, oi, oj):
                out |= 1 << (i * n + j)
    return out


@lru_cache(None)
def canonical(mask: int, n: int) -> int:
    """Canonicalize with ordered poles 0,1 fixed."""
    if n <= 3:
        return mask
    best = None
    for p in itertools.permutations(range(2, n)):
        q = relabel(mask, n, (0, 1) + p)
        if best is None or q < best:
            best = q
    return best


def remap_union(mask: int, n: int, mapping: tuple[int, ...], nn: int) -> int:
    out = 0
    for i in range(n):
        for j in range(n):
            if i != j and arc(mask, n, i, j):
                out |= 1 << (mapping[i] * nn + mapping[j])
    return out


@lru_cache(None)
def parallel(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    ma, na = a
    mb, nb = b
    nn = na + nb - 2
    amap = (0, 1) + tuple(range(2, na))
    bmap = (0, 1) + tuple(range(na, nn))
    m = remap_union(ma, na, amap, nn) | remap_union(mb, nb, bmap, nn)
    return canonical(m, nn), nn


@lru_cache(None)
def series(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    ma, na = a
    mb, nb = b
    nn = na + nb - 1
    # new ordered poles are A.source=0 and B.sink=1; junction is 2
    amap = (0, 2) + tuple(range(3, na + 1))
    bmap = (2, 1) + tuple(range(na + 1, nn))
    m = remap_union(ma, na, amap, nn) | remap_union(mb, nb, bmap, nn)
    return canonical(m, nn), nn


def series_raw(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    """Series composition without canonicalization (for invariant probes)."""
    ma, na = a
    mb, nb = b
    nn = na + nb - 1
    amap = (0, 2) + tuple(range(3, na + 1))
    bmap = (2, 1) + tuple(range(na + 1, nn))
    return (remap_union(ma, na, amap, nn) |
            remap_union(mb, nb, bmap, nn), nn)


def reverse_poles(net: tuple[int, int]) -> tuple[int, int]:
    m, n = net
    return canonical(relabel(m, n, (1, 0) + tuple(range(2, n))), n), n


def support_rows(mask: int, n: int) -> list[int]:
    rows = C._rows(mask, n)
    u = [0] * n
    for a in range(n):
        for b in range(a + 1, n):
            if ((rows[a] >> b) & 1) or ((rows[b] >> a) & 1):
                u[a] |= 1 << b
                u[b] |= 1 << a
    return u


def connected(u: list[int], banned: int = -1) -> bool:
    n = len(u)
    allowed = (1 << n) - 1
    if banned >= 0:
        allowed &= ~(1 << banned)
    if not allowed:
        return True
    seen = todo = allowed & -allowed
    while todo:
        bit = todo & -todo
        todo ^= bit
        v = bit.bit_length() - 1
        nxt = u[v] & allowed & ~seen
        seen |= nxt
        todo |= nxt
    return seen == allowed


@lru_cache(None)
def closure_signature(net: tuple[int, int]) -> int:
    """Three-bit acceptance signature for pole edge states 1,2,3."""
    mask, n = net
    out = 0
    for state in (1, 2, 3):
        q = mask
        if state & 1:
            q |= 1 << 1                 # 0 -> 1
        if state & 2:
            q |= 1 << n                 # 1 -> 0
        rows = C._rows(q, n)
        if len(C._mask_sccs(rows, n)) != 1:
            continue
        u = support_rows(q, n)
        if not connected(u) or not all(connected(u, v) for v in range(n)):
            continue
        if C._mask_all_valid_local(q, n):
            out |= 1 << state
    return out


def edge_net(state: int) -> tuple[int, int]:
    mask = 0
    if state & 1:
        mask |= 1 << 1
    if state & 2:
        mask |= 1 << 2
    return mask, 2


def enumerate_networks(max_internal: int) -> list[set[tuple[int, int]]]:
    by_k = [set() for _ in range(max_internal + 1)]
    by_k[0].update(edge_net(s) for s in (1, 2, 3))
    changed = True
    rounds = 0
    while changed:
        changed = False
        rounds += 1
        snapshot = [tuple(x) for x in by_k]
        for ka, aa in enumerate(snapshot):
            for kb, bb in enumerate(snapshot):
                kp = ka + kb
                if kp <= max_internal:
                    for a in aa:
                        for b in bb:
                            q = parallel(a, b)
                            if q not in by_k[kp]:
                                by_k[kp].add(q)
                                changed = True
                ks = ka + kb + 1
                if ks <= max_internal:
                    for a in aa:
                        for b in bb:
                            q = series(a, b)
                            if q not in by_k[ks]:
                                by_k[ks].add(q)
                                changed = True
        print("round", rounds, "counts", [len(x) for x in by_k], flush=True)
    return by_k


def enumerate_closable_networks(max_internal: int) -> list[set[tuple[int, int]]]:
    """Generate using only intermediates having a nonzero closure signature."""
    by_k = [set() for _ in range(max_internal + 1)]
    by_k[0].update(edge_net(s) for s in (1, 2, 3))
    changed = True
    while changed:
        changed = False
        snapshot = [tuple(x) for x in by_k]
        for ka, aa in enumerate(snapshot):
            for kb, bb in enumerate(snapshot):
                for op, k in ((parallel, ka + kb),
                              (series, ka + kb + 1)):
                    if k > max_internal:
                        continue
                    for a in aa:
                        for b in bb:
                            q = op(a, b)
                            if (q not in by_k[k] and
                                    closure_signature(q) != 0):
                                by_k[k].add(q)
                                changed = True
    return by_k


def refine(nets: list[tuple[int, int]], rounds: int, max_internal: int) -> list[int]:
    """Exact finite-universe context refinement.

    Partners are kept as actual canonical networks, not merely current color;
    hence equality after stabilization proves indistinguishability by every
    one-step context drawn from the enumerated universe.
    """
    index = {q: i for i, q in enumerate(nets)}
    colors = [closure_signature(q) for q in nets]
    # Normalize arbitrary integer signatures to dense colors.
    def dense(xs):
        ids = {}
        return [ids.setdefault(x, len(ids)) for x in xs]
    colors = dense(colors)
    print("refine 0 states", len(set(colors)), flush=True)
    for r in range(1, rounds + 1):
        signatures = []
        for i, a in enumerate(nets):
            row = [colors[i], colors[index[reverse_poles(a)]]]
            for b in nets:
                ka, kb = a[1] - 2, b[1] - 2
                if ka + kb <= max_internal:
                    q = parallel(a, b)
                    row.append(colors[index[q]])
                else:
                    row.append(-1)
                if ka + kb + 1 <= max_internal:
                    q = series(a, b)
                    row.append(colors[index[q]])
                    q = series(b, a)
                    row.append(colors[index[q]])
                else:
                    row.extend((-1, -1))
            signatures.append(tuple(row))
        new = dense(signatures)
        print("refine", r, "states", len(set(new)), flush=True)
        if new == colors:
            break
        colors = new
    return colors


def refine_by_edge_contexts(
        nets: list[tuple[int, int]], rounds: int, max_internal: int) -> list[int]:
    """Myhill--Nerode refinement by the generating one-edge contexts.

    Every SP one-hole context is a nesting of parallel(E,*), series(E,*) and
    series(*,E), with E one of the three directed edge states.  Refining by
    precisely these nine generators therefore avoids the quadratic all-pairs
    pass.  The size ceiling creates a boundary color; results at least r
    vertices below that ceiling are exact through refinement depth r.
    """
    index = {q: i for i, q in enumerate(nets)}
    edges = [edge_net(s) for s in (1, 2, 3)]

    def dense(xs):
        ids = {}
        return [ids.setdefault(x, len(ids)) for x in xs]

    colors = dense([closure_signature(q) for q in nets])
    print("edge-refine 0 states", len(set(colors)), flush=True)
    for r in range(1, rounds + 1):
        signatures = []
        for i, a in enumerate(nets):
            rr = reverse_poles(a)
            row = [colors[i], colors[index[rr]] if rr in index else -2]
            k = a[1] - 2
            for e in edges:
                q = parallel(a, e)
                row.append(colors[index[q]] if q in index else -2)
                if k < max_internal:
                    q = series(a, e)
                    row.append(colors[index[q]] if q in index else -2)
                    q = series(e, a)
                    row.append(colors[index[q]] if q in index else -2)
                else:
                    row.extend((-1, -1))
            signatures.append(tuple(row))
        new = dense(signatures)
        by_k = defaultdict(set)
        for q, c in zip(nets, new):
            by_k[q[1] - 2].add(c)
        print("edge-refine", r, "states", len(set(new)),
              "by-k", [len(by_k[k]) for k in range(max_internal + 1)],
              flush=True)
        colors = new
    return colors


def transition_ambiguity(by_k: list[set[tuple[int, int]]], colors=None) -> None:
    """Report whether the proposed colors form a congruence for S/P."""
    nets = sorted(set().union(*by_k), key=lambda q: (q[1], q[0]))
    if colors is None:
        col = {q: closure_signature(q) for q in nets}
        label = "closure"
    else:
        col = dict(zip(nets, colors))
        label = "refined"
    max_internal = len(by_k) - 1
    out = defaultdict(set)
    for ka, aa in enumerate(by_k):
        for kb, bb in enumerate(by_k):
            if ka + kb <= max_internal:
                for a in aa:
                    for b in bb:
                        q = parallel(a, b)
                        out[("P", col[a], col[b])].add(closure_signature(q)
                                                        if colors is None
                                                        else col.get(q, -2))
            if ka + kb + 1 <= max_internal:
                for a in aa:
                    for b in bb:
                        q = series(a, b)
                        out[("S", col[a], col[b])].add(closure_signature(q)
                                                        if colors is None
                                                        else col.get(q, -2))
    bad = [(k, v) for k, v in out.items() if len(v) > 1]
    print(label, "transitions", len(out), "ambiguous", len(bad), flush=True)
    for k, v in sorted(bad)[:30]:
        print(" ambiguity", k, sorted(v), flush=True)


def pole_state(net: tuple[int, int]) -> int:
    mask, n = net
    return arc(mask, n, 0, 1) | (arc(mask, n, 1, 0) << 1)


def reach_bits_without_pole_edge(net: tuple[int, int]) -> int:
    mask, n = net
    mask &= ~(1 << 1)
    mask &= ~(1 << n)
    rows = C._rows(mask, n)
    out = 0
    for bit, (s, t) in enumerate(((0, 1), (1, 0))):
        seen = todo = 1 << s
        while todo:
            b = todo & -todo
            todo ^= b
            x = b.bit_length() - 1
            nxt = rows[x] & ~seen
            seen |= nxt
            todo |= nxt
        if (seen >> t) & 1:
            out |= 1 << bit
    return out


def deletion_scc_count(net: tuple[int, int], x: int) -> int:
    mask, n = net
    rows = C._rows(mask, n)
    dx = [rows[v] & ~(1 << x) if v != x else 0 for v in range(n)]
    return sum(not ((comp >> x) & 1) for comp in C._mask_sccs(dx, n))


def nine_state(net: tuple[int, int]):
    """Nine-state boundary profile suggested by the exact 3-vertex cells."""
    sig = closure_signature(net)
    if sig == 0:
        return (0, 0)
    edge = pole_state(net)
    if sig == 2:
        if edge & 1:
            sub = 1                    # direct closure-direction arc
        elif deletion_scc_count(net, 0) > 1:
            sub = 0                    # split at closure tail
        else:
            sub = 2                    # split at closure head
        return sig, sub
    if sig == 4:
        if edge & 2:
            sub = 1
        elif deletion_scc_count(net, 1) > 1:
            sub = 0
        else:
            sub = 2
        return sig, sub
    return sig, 0


@lru_cache(None)
def promotion_state(net: tuple[int, int]):
    """Whether one opposite directed edge promotes a one-way closure."""
    sig = closure_signature(net)
    if sig == 2:
        return sig, int(closure_signature(series(edge_net(2), net)) == 10)
    if sig == 4:
        return sig, int(closure_signature(series(edge_net(1), net)) == 12)
    return sig, 0


@lru_cache(None)
def constructor_state(net: tuple[int, int]):
    """Promotion state plus the only domain-relevant top-kind split."""
    state = promotion_state(net)
    if state in ((2, 0), (4, 0)):
        return state + (canonical_decomposition(net)[0],)
    return state


@lru_cache(None)
def survival_rank(net: tuple[int, int], cap: int = 32):
    """Number of bidirected-edge prefixes surviving in one-way state 0."""
    state = promotion_state(net)
    if state not in ((2, 0), (4, 0)):
        return -1
    q = net
    rank = 0
    while rank < cap:
        q = series_raw(edge_net(3), q)
        if closure_signature(q) not in (2, 4):
            break
        rank += 1
    return rank


def residual_state(net: tuple[int, int]):
    state = promotion_state(net)
    if state in ((2, 0), (4, 0)):
        return state + (canonical_decomposition(net)[0], survival_rank(net))
    return state


def transition_feature_test(by_k: list[set[tuple[int, int]]]) -> None:
    """Try small semantic state signatures and report congruence failures."""
    nets = sorted(set().union(*by_k), key=lambda q: (q[1], q[0]))
    max_internal = len(by_k) - 1
    candidates = [
        ("closure", lambda q: closure_signature(q)),
        ("closure+edge", lambda q: (closure_signature(q), pole_state(q))),
        ("closure+reach", lambda q: (closure_signature(q),
                                      reach_bits_without_pole_edge(q))),
        ("closure+edge+reach", lambda q: (closure_signature(q), pole_state(q),
                                           reach_bits_without_pole_edge(q))),
        ("nine-state", nine_state),
        ("promotion-state", promotion_state),
    ]
    for label, fn in candidates:
        out = defaultdict(set)
        for ka, aa in enumerate(by_k):
            for kb, bb in enumerate(by_k):
                if ka + kb <= max_internal:
                    for a in aa:
                        for b in bb:
                            out[("P", fn(a), fn(b))].add(fn(parallel(a, b)))
                if ka + kb + 1 <= max_internal:
                    for a in aa:
                        for b in bb:
                            out[("S", fn(a), fn(b))].add(fn(series(a, b)))
        bad = [(k, v) for k, v in out.items() if len(v) > 1]
        print("feature", label, "states", len({fn(q) for q in nets}),
              "transitions", len(out), "ambiguous", len(bad), flush=True)
        for k, v in sorted(bad)[:8]:
            print(" feature-ambiguity", k, sorted(v), flush=True)


def edge_state(mask: int, n: int, a: int, b: int) -> int:
    return arc(mask, n, a, b) | (arc(mask, n, b, a) << 1)


def describe(net: tuple[int, int]):
    mask, n = net
    return tuple((a, b, edge_state(mask, n, a, b))
                 for a in range(n) for b in range(a + 1, n)
                 if edge_state(mask, n, a, b))


def deletion_profile(net: tuple[int, int], x: int):
    mask, n = net
    rows = C._rows(mask, n)
    dx = [rows[v] & ~(1 << x) if v != x else 0 for v in range(n)]
    result = []
    for comp in C._mask_sccs(dx, n):
        if (comp >> x) & 1:
            continue
        ent = 0
        for u in range(n):
            if not ((comp >> u) & 1):
                ent |= rows[u] & comp
        result.append((comp.bit_count(), ent.bit_count(),
                       bool(comp & 1), bool(comp & 2)))
    return tuple(sorted(result))


def print_small_witnesses(by_k: list[set[tuple[int, int]]]) -> None:
    small = sorted(by_k[1], key=lambda q: (closure_signature(q), q[0]))
    for i, q in enumerate(small):
        print("W", i, "sig", closure_signature(q), "edges", describe(q),
              "del0", deletion_profile(q, 0),
              "del1", deletion_profile(q, 1))
    print("series matrix (rows then columns)")
    print("    ", " ".join(f"{i:2d}" for i in range(len(small))))
    for i, a in enumerate(small):
        vals = [closure_signature(series(a, b)) for b in small]
        print(f"{i:2d}:", " ".join(f"{x:2d}" for x in vals))


def induced_net(net: tuple[int, int], vertices: set[int], s: int, t: int,
                clear_pole_edge: bool = False) -> tuple[int, int]:
    mask, n = net
    order = (s, t) + tuple(sorted(vertices - {s, t}))
    nn = len(order)
    out = 0
    for i, oi in enumerate(order):
        for j, oj in enumerate(order):
            if i != j and arc(mask, n, oi, oj):
                if clear_pole_edge and {i, j} == {0, 1}:
                    continue
                out |= 1 << (i * nn + j)
    return canonical(out, nn), nn


def support_components(net: tuple[int, int], banned: set[int]):
    mask, n = net
    u = support_rows(mask, n)
    allowed = ((1 << n) - 1)
    for x in banned:
        allowed &= ~(1 << x)
    comps = []
    rem = allowed
    while rem:
        seen = todo = rem & -rem
        while todo:
            bit = todo & -todo
            todo ^= bit
            v = bit.bit_length() - 1
            nxt = u[v] & allowed & ~seen
            seen |= nxt
            todo |= nxt
        comps.append({v for v in range(n) if (seen >> v) & 1})
        rem &= ~seen
    return comps


@lru_cache(None)
def canonical_decomposition(net: tuple[int, int]):
    """Unique normalized E/P/S decomposition, verified by reconstruction."""
    mask, n = net
    if n == 2:
        return "E", (edge_net(pole_state(net)),)

    # Maximal parallel branches: each component after deleting the poles,
    # plus the optional direct pole edge as its own branch.
    branches = []
    pe = pole_state(net)
    if pe:
        branches.append(edge_net(pe))
    for comp in support_components(net, {0, 1}):
        q = induced_net(net, comp | {0, 1}, 0, 1, clear_pole_edge=True)
        branches.append(q)
    if len(branches) >= 2:
        q = branches[0]
        for b in branches[1:]:
            q = parallel(q, b)
        assert q == net, ("parallel reconstruction", net, q, branches)
        return "P", tuple(sorted(branches, key=lambda x: (x[1], x[0])))

    # Otherwise split at the articulation closest to the source pole.  This
    # makes the left factor series-prime and the right factor arbitrary.
    candidates = []
    for v in range(2, n):
        comps = support_components(net, {v})
        cs = next((c for c in comps if 0 in c), None)
        ct = next((c for c in comps if 1 in c), None)
        if cs is None or ct is None or cs is ct:
            continue
        left_vertices = set(cs) | {v}
        right_vertices = set(range(n)) - set(cs)
        a = induced_net(net, left_vertices, 0, v)
        b = induced_net(net, right_vertices, v, 1)
        if series(a, b) == net:
            candidates.append((len(left_vertices), a, b))
    if not candidates:
        raise AssertionError(("not SP-decomposable", net, describe(net)))
    _, a, b = min(candidates, key=lambda x: (x[0], x[1], x[2]))
    return "S", (a, b)


def analyze_canonical_grammar(by_k: list[set[tuple[int, int]]],
                              print_tables: bool = False) -> None:
    exact = sorted(set().union(*by_k), key=lambda q: (q[1], q[0]))
    closable = {q for q in exact if closure_signature(q)}
    factor_failure = []
    transition = defaultdict(set)
    kinds = defaultdict(int)
    for q in closable:
        kind, factors = canonical_decomposition(q)
        kinds[kind] += 1
        bad = [f for f in factors if not closure_signature(f)]
        if bad:
            factor_failure.append((q, kind, factors, bad))
        if kind == "E":
            key = (kind, pole_state(q))
        elif kind == "P":
            key = (kind, tuple(sorted(closure_signature(f) for f in factors)))
        else:
            key = (kind,) + tuple(closure_signature(f) for f in factors)
        transition[key].add(closure_signature(q))
    ambiguous = [(k, v) for k, v in transition.items() if len(v) > 1]
    print("canonical kinds", dict(kinds), "factor-failures", len(factor_failure),
          "transitions", len(transition), "ambiguous", len(ambiguous), flush=True)
    for q, kind, factors, bad in factor_failure[:5]:
        print(" factor-failure", closure_signature(q), kind,
              [closure_signature(x) for x in factors], describe(q), flush=True)
    for k, v in sorted(ambiguous)[:20]:
        print(" canonical-ambiguity", k, sorted(v), flush=True)
        shown = 0
        for q in closable:
            kind, factors = canonical_decomposition(q)
            if kind != "S":
                continue
            kk = (kind,) + tuple(closure_signature(f) for f in factors)
            if kk != k:
                continue
            print("  witness parent", closure_signature(q), "n", q[1],
                  "left", nine_state(factors[0]), pole_state(factors[0]),
                  deletion_scc_count(factors[0], 0),
                  deletion_scc_count(factors[0], 1), describe(factors[0]),
                  "right", nine_state(factors[1]), pole_state(factors[1]),
                  deletion_scc_count(factors[1], 0),
                  deletion_scc_count(factors[1], 1), describe(factors[1]),
                  flush=True)
            shown += 1
            if shown >= 8:
                break

    for label, statefn in (("promotion", promotion_state),
                           ("residual", residual_state),
                           ("nine", nine_state)):
        trans = defaultdict(set)
        for q in closable:
            kind, factors = canonical_decomposition(q)
            if kind == "E":
                key = (kind, pole_state(q))
            elif kind == "P":
                key = (kind, tuple(sorted(statefn(f) for f in factors)))
            else:
                key = (kind,) + tuple(statefn(f) for f in factors)
            trans[key].add(statefn(q))
        bad = [(k, v) for k, v in trans.items() if len(v) > 1]
        print("canonical-state", label,
              "states", len({statefn(q) for q in closable}),
              "transitions", len(trans), "ambiguous", len(bad), flush=True)
        for k, v in sorted(bad)[:12]:
            print(" state-ambiguity", k, sorted(v), flush=True)
        if print_tables and label in ("promotion", "residual"):
            print(label, "transition table")
            for k, v in sorted(trans.items(), key=lambda kv: repr(kv[0])):
                print(" ", k, "->", next(iter(v)))


STATES = ((2, 0), (2, 1), (4, 0), (4, 1),
          (10, 0), (12, 0), (14, 0))
A0, A1, B0, B1, CC, DD, EE = STATES


def zser(n):
    return [Fraction(0) for _ in range(n + 1)]


def sadd(*args):
    return [sum(x) for x in zip(*args)]


def sscale(a, c):
    return [c * x for x in a]


def smul(a, b):
    n = len(a) - 1
    out = zser(n)
    for i, x in enumerate(a):
        if x:
            for j in range(n + 1 - i):
                if b[j]:
                    out[i + j] += x * b[j]
    return out


def sx(a):
    return [Fraction(0)] + a[:-1]


def mset_ogf(a):
    """OGF of MSET(A): exp(sum_{k>=1} A(x^k)/k)."""
    nmax = len(a) - 1
    h = zser(nmax)
    for k in range(1, nmax + 1):
        for j in range(1, nmax // k + 1):
            h[j * k] += a[j] / k
    out = zser(nmax)
    out[0] = 1
    for n in range(1, nmax + 1):
        out[n] = sum(k * h[k] * out[n - k]
                     for k in range(1, n + 1)) / n
    return out


SERIES_TRANSITIONS = {
    (CC, CC): CC, (CC, EE): A0, (CC, A0): A0, (CC, A1): CC,
    (DD, DD): DD, (DD, EE): B0, (DD, B0): B0, (DD, B1): DD,
    (EE, CC): A1, (EE, DD): B1, (EE, A0): A0, (EE, B0): B0,
    (A0, CC): A1, (A0, A0): A0,
    (B0, DD): B1, (B0, B0): B0,
}

RAP = (2, 0, "P", 0)
RAS0 = (2, 0, "S", 0)
RAS1 = (2, 0, "S", 1)
RA1 = (2, 1)
RBP = (4, 0, "P", 0)
RBS0 = (4, 0, "S", 0)
RBS1 = (4, 0, "S", 1)
RB1 = (4, 1)
RSTATES = (RAP, RAS0, RAS1, RA1, RBP, RBS0, RBS1, RB1, CC, DD, EE)

RESIDUAL_SERIES_TRANSITIONS = {
    (CC, CC): CC,
    (CC, EE): RAS1, (CC, RAP): RAS1,
    (CC, RAS0): RAS1, (CC, RAS1): RAS1,
    (CC, RA1): CC,
    (DD, DD): DD,
    (DD, EE): RBS1, (DD, RBP): RBS1,
    (DD, RBS0): RBS1, (DD, RBS1): RBS1,
    (DD, RB1): DD,
    (EE, CC): RA1, (EE, DD): RB1,
    (EE, RAS1): RAS0, (EE, RBS1): RBS0,
    (RAP, CC): RA1, (RAP, RAS1): RAS0,
    (RBP, DD): RB1, (RBP, RBS1): RBS0,
}


def allvalid_sp_network_ogfs(nmax: int):
    """Seven-state unlabelled OGFs for ordered-pole closable SP networks."""
    S = {q: zser(nmax) for q in STATES}
    one = zser(nmax); one[0] = 1
    for _ in range(nmax + 2):
        MC, MD = mset_ogf(S[CC]), mset_ogf(S[DD])
        P = {q: zser(nmax) for q in STATES}
        P[A0] = smul(sadd(S[A0], S[A1]), sadd(sscale(MD, 2),
                                                     sscale(one, -1)))
        P[B0] = smul(sadd(S[B0], S[B1]), sadd(sscale(MC, 2),
                                                     sscale(one, -1)))
        P[CC] = sadd(sscale(MC, 2), sscale(one, -2), sscale(S[CC], -1))
        P[DD] = sadd(sscale(MD, 2), sscale(one, -2), sscale(S[DD], -1))
        P[EE] = sadd(sscale(smul(MC, MD), 4), sscale(MC, -2),
                     sscale(MD, -2))
        A = {q: list(P[q]) for q in STATES}
        for q in (CC, DD, EE):
            A[q][0] += 1
        D = {q: sadd(A[q], S[q]) for q in STATES}
        newS = {q: zser(nmax) for q in STATES}
        for (left, right), target in SERIES_TRANSITIONS.items():
            newS[target] = sadd(newS[target], sx(smul(A[left], D[right])))
        if newS == S:
            break
        S = newS
    # Recompute P/A/D at the fixed point.
    MC, MD = mset_ogf(S[CC]), mset_ogf(S[DD])
    P = {q: zser(nmax) for q in STATES}
    P[A0] = smul(sadd(S[A0], S[A1]), sadd(sscale(MD, 2), sscale(one, -1)))
    P[B0] = smul(sadd(S[B0], S[B1]), sadd(sscale(MC, 2), sscale(one, -1)))
    P[CC] = sadd(sscale(MC, 2), sscale(one, -2), sscale(S[CC], -1))
    P[DD] = sadd(sscale(MD, 2), sscale(one, -2), sscale(S[DD], -1))
    P[EE] = sadd(sscale(smul(MC, MD), 4), sscale(MC, -2), sscale(MD, -2))
    D = {q: sadd(P[q], S[q]) for q in STATES}
    for q in (CC, DD, EE):
        D[q][0] += 1
    return D, S, P


def allvalid_sp_network_ogfs_exact(nmax: int):
    """Eleven-state exact OGF, including constructor-domain residuals."""
    S = {q: zser(nmax) for q in RSTATES}
    one = zser(nmax); one[0] = 1
    for _ in range(nmax + 2):
        MC, MD = mset_ogf(S[CC]), mset_ogf(S[DD])
        P = {q: zser(nmax) for q in RSTATES}
        P[RAP] = smul(sadd(S[RAS0], S[RAS1], S[RA1]),
                        sadd(sscale(MD, 2), sscale(one, -1)))
        P[RBP] = smul(sadd(S[RBS0], S[RBS1], S[RB1]),
                        sadd(sscale(MC, 2), sscale(one, -1)))
        P[CC] = sadd(sscale(MC, 2), sscale(one, -2), sscale(S[CC], -1))
        P[DD] = sadd(sscale(MD, 2), sscale(one, -2), sscale(S[DD], -1))
        P[EE] = sadd(sscale(smul(MC, MD), 4), sscale(MC, -2),
                     sscale(MD, -2))
        A = {q: list(P[q]) for q in RSTATES}
        for q in (CC, DD, EE):
            A[q][0] += 1
        D = {q: sadd(A[q], S[q]) for q in RSTATES}
        newS = {q: zser(nmax) for q in RSTATES}
        for (left, right), target in RESIDUAL_SERIES_TRANSITIONS.items():
            newS[target] = sadd(newS[target], sx(smul(A[left], D[right])))
        if newS == S:
            break
        S = newS
    MC, MD = mset_ogf(S[CC]), mset_ogf(S[DD])
    P = {q: zser(nmax) for q in RSTATES}
    P[RAP] = smul(sadd(S[RAS0], S[RAS1], S[RA1]),
                    sadd(sscale(MD, 2), sscale(one, -1)))
    P[RBP] = smul(sadd(S[RBS0], S[RBS1], S[RB1]),
                    sadd(sscale(MC, 2), sscale(one, -1)))
    P[CC] = sadd(sscale(MC, 2), sscale(one, -2), sscale(S[CC], -1))
    P[DD] = sadd(sscale(MD, 2), sscale(one, -2), sscale(S[DD], -1))
    P[EE] = sadd(sscale(smul(MC, MD), 4), sscale(MC, -2), sscale(MD, -2))
    D = {q: sadd(P[q], S[q]) for q in RSTATES}
    for q in (CC, DD, EE):
        D[q][0] += 1
    return D, S, P


def ci_clean(a, nmax):
    return {p: v for p, v in a.items() if v and sum(p) <= nmax}


def ci_add(nmax, *args):
    out = {}
    for a in args:
        for p, v in a.items():
            out[p] = out.get(p, Fraction(0)) + v
    return ci_clean(out, nmax)


def ci_scale(a, c, nmax):
    return ci_clean({p: c * v for p, v in a.items()}, nmax)


def ci_mul(a, b, nmax):
    out = {}
    for p, x in a.items():
        dp = sum(p)
        for q, y in b.items():
            if dp + sum(q) <= nmax:
                r = tuple(sorted(p + q))
                out[r] = out.get(r, Fraction(0)) + x * y
    return ci_clean(out, nmax)


def ci_adams(a, k, nmax):
    return ci_clean({tuple(k * x for x in p): v for p, v in a.items()
                     if k * sum(p) <= nmax}, nmax)


def ci_exp(a, nmax):
    one = {(): Fraction(1)}
    out = dict(one)
    power = dict(one)
    fact = 1
    for k in range(1, nmax + 1):
        power = ci_mul(power, a, nmax)
        fact *= k
        out = ci_add(nmax, out, ci_scale(power, Fraction(1, fact), nmax))
    return out


def ci_mset(a, nmax):
    exponent = {}
    for k in range(1, nmax + 1):
        exponent = ci_add(nmax, exponent,
                          ci_scale(ci_adams(a, k, nmax), Fraction(1, k), nmax))
    return ci_exp(exponent, nmax)


def allvalid_sp_network_cycle_indices(nmax: int):
    """Eleven-state normalized cycle indices for pole-fixing networks."""
    one = {(): Fraction(1)}
    X = {(1,): Fraction(1)}
    S = {q: {} for q in RSTATES}
    for _ in range(nmax + 2):
        MC, MD = ci_mset(S[CC], nmax), ci_mset(S[DD], nmax)
        P = {q: {} for q in RSTATES}
        P[RAP] = ci_mul(ci_add(nmax, S[RAS0], S[RAS1], S[RA1]),
                        ci_add(nmax, ci_scale(MD, 2, nmax),
                               ci_scale(one, -1, nmax)), nmax)
        P[RBP] = ci_mul(ci_add(nmax, S[RBS0], S[RBS1], S[RB1]),
                        ci_add(nmax, ci_scale(MC, 2, nmax),
                               ci_scale(one, -1, nmax)), nmax)
        P[CC] = ci_add(nmax, ci_scale(MC, 2, nmax),
                       ci_scale(one, -2, nmax), ci_scale(S[CC], -1, nmax))
        P[DD] = ci_add(nmax, ci_scale(MD, 2, nmax),
                       ci_scale(one, -2, nmax), ci_scale(S[DD], -1, nmax))
        P[EE] = ci_add(nmax, ci_scale(ci_mul(MC, MD, nmax), 4, nmax),
                       ci_scale(MC, -2, nmax), ci_scale(MD, -2, nmax))
        A = {q: dict(P[q]) for q in RSTATES}
        for q in (CC, DD, EE):
            A[q] = ci_add(nmax, A[q], one)
        D = {q: ci_add(nmax, A[q], S[q]) for q in RSTATES}
        newS = {q: {} for q in RSTATES}
        for (left, right), target in RESIDUAL_SERIES_TRANSITIONS.items():
            term = ci_mul(X, ci_mul(A[left], D[right], nmax), nmax)
            newS[target] = ci_add(nmax, newS[target], term)
        if newS == S:
            break
        S = newS
    # Fixed-point P, A, D.
    MC, MD = ci_mset(S[CC], nmax), ci_mset(S[DD], nmax)
    P = {q: {} for q in RSTATES}
    P[RAP] = ci_mul(ci_add(nmax, S[RAS0], S[RAS1], S[RA1]),
                    ci_add(nmax, ci_scale(MD, 2, nmax),
                           ci_scale(one, -1, nmax)), nmax)
    P[RBP] = ci_mul(ci_add(nmax, S[RBS0], S[RBS1], S[RB1]),
                    ci_add(nmax, ci_scale(MC, 2, nmax),
                           ci_scale(one, -1, nmax)), nmax)
    P[CC] = ci_add(nmax, ci_scale(MC, 2, nmax),
                   ci_scale(one, -2, nmax), ci_scale(S[CC], -1, nmax))
    P[DD] = ci_add(nmax, ci_scale(MD, 2, nmax),
                   ci_scale(one, -2, nmax), ci_scale(S[DD], -1, nmax))
    P[EE] = ci_add(nmax, ci_scale(ci_mul(MC, MD, nmax), 4, nmax),
                   ci_scale(MC, -2, nmax), ci_scale(MD, -2, nmax))
    D = {q: ci_add(nmax, P[q], S[q]) for q in RSTATES}
    for q in (CC, DD, EE):
        D[q] = ci_add(nmax, D[q], one)
    return D, S, P


def pole_exchange_parallel_cycle_index(S, nmax):
    """Pole-exchanging P_EE index; no symmetric series network exists."""
    # A pole-swapped pair of series branches is closable iff its two
    # orientations have the complementary CC/DD residual states.  The other
    # reversal orbits are rejected by the parallel constructor, so the
    # unfiltered SP-network formula would overcount here.
    pairedS = ci_add(nmax, S[CC], S[DD])
    exponent = {}
    for k in range(1, nmax // 2 + 1):
        exponent = ci_add(
            nmax, exponent,
            ci_scale(ci_adams(pairedS, 2 * k, nmax),
                     Fraction(1, 2 * k), nmax))
    one = {(): Fraction(1)}
    return ci_add(nmax, ci_scale(ci_exp(exponent, nmax), 2, nmax),
                  ci_scale(one, -2, nmax))


def ci_ogf(a, nmax):
    out = [Fraction(0)] * (nmax + 1)
    for p, v in a.items():
        out[sum(p)] += v
    return out


def validate_cycle_indices(by_k: list[set[tuple[int, int]]]) -> None:
    nmax = len(by_k) - 1
    D, S, P = allvalid_sp_network_cycle_indices(nmax)
    ok = True
    observed = {q: [0] * (nmax + 1) for q in RSTATES}
    bar_observed = [0] * (nmax + 1)
    for k, nets in enumerate(by_k):
        for net in nets:
            observed[residual_state(net)][k] += 1
            if (canonical_decomposition(net)[0] == "P" and
                    has_pole_swap(net)):
                bar_observed[k] += 1
    for q in RSTATES:
        got = ci_ogf(D[q], nmax)
        ints = [int(x) if x.denominator == 1 else x for x in got]
        ok &= ints == observed[q]
        print("cycle-index", q, ints, "observed", observed[q])
    bar = ci_ogf(pole_exchange_parallel_cycle_index(S, nmax), nmax)
    barints = [int(x) if x.denominator == 1 else x for x in bar]
    ok &= barints == bar_observed
    print("cycle-index pole-swap-P", barints, "observed", bar_observed)
    print("CYCLE-INDEX-VALID", ok)
    if not ok:
        raise AssertionError("cycle-index mismatch")


def _totient(n: int) -> int:
    out, q, p = n, n, 2
    while p * p <= q:
        if q % p == 0:
            while q % p == 0:
                q //= p
            out -= out // p
        p += 1
    if q > 1:
        out -= out // q
    return out


def _ci_matmul(a, b, nmax):
    out = [[{} for _ in range(2)] for _ in range(2)]
    for i in range(2):
        for j in range(2):
            out[i][j] = ci_add(
                nmax, *(ci_mul(a[i][h], b[h][j], nmax)
                        for h in range(2)))
    return out


def allvalid_ring_brick_cycle_index(A, nmax):
    """Ring-rooted all-valid blocks.

    In one cyclic orientation, CC is the empty edge state and RAP or EE is
    an occupied state; occupied positions are nonadjacent.  Pole reversal
    bijects this family with the DD/RBP/EE orientation and fixes no member,
    so quotienting the union by the dihedral action is the cyclic quotient
    of this one orientation.  The 2x2 transfer matrix is the hard-core
    automaton, lifted equivariantly by each Adams operation.
    """
    out = {}
    for k in range(1, nmax + 1):
        pk = {(k,): Fraction(1)}
        empty = ci_mul(pk, ci_adams(A[CC], k, nmax), nmax)
        occupied = ci_mul(
            pk, ci_adams(ci_add(nmax, A[RAP], A[EE]), k, nmax), nmax)
        T = [[empty, occupied], [empty, {}]]
        power = [[{(): Fraction(1)}, {}], [{}, {(): Fraction(1)}]]
        for m in range(1, nmax // k + 1):
            power = _ci_matmul(power, T, nmax)
            if k * m < 3:
                continue
            trace = ci_add(nmax, power[0][0], power[1][1])
            out = ci_add(
                nmax, out,
                ci_scale(trace, Fraction(_totient(k), k * m), nmax))
    return out


def allvalid_block_cycle_index(nmax: int):
    """Cycle index of unrooted biconnected all-valid directed blocks."""
    _, S, P = allvalid_sp_network_cycle_indices(nmax)
    one = {(): Fraction(1)}
    A = {q: dict(P[q]) for q in RSTATES}
    for q in (CC, DD, EE):
        A[q] = ci_add(nmax, A[q], one)

    p11 = {(1, 1): Fraction(1)}
    p2 = {(2,): Fraction(1)}
    link = ci_scale(ci_add(nmax, p11, p2), Fraction(1, 2), nmax)

    # Multiedge-rooted RMT bricks have degree at least three.  Canonical P
    # networks only require two parallel factors, so filter out the degree-2
    # cases explicitly.  For a class Q, M2(Q) is a two-element multiset.
    def mset2(q):
        return ci_scale(
            ci_add(nmax, ci_mul(q, q, nmax), ci_adams(q, 2, nmax)),
            Fraction(1, 2), nmax)

    MC, MD = ci_mset(S[CC], nmax), ci_mset(S[DD], nmax)
    A0 = ci_add(nmax, S[RAS0], S[RAS1], S[RA1])
    B0 = ci_add(nmax, S[RBS0], S[RBS1], S[RB1])
    PM = {q: {} for q in RSTATES}
    PM[RAP] = ci_mul(
        A0, ci_add(nmax, ci_scale(MD, 2, nmax),
                   ci_scale(one, -2, nmax), ci_scale(S[DD], -1, nmax)),
        nmax)
    PM[RBP] = ci_mul(
        B0, ci_add(nmax, ci_scale(MC, 2, nmax),
                   ci_scale(one, -2, nmax), ci_scale(S[CC], -1, nmax)),
        nmax)
    cross = ci_mul(ci_add(nmax, MC, ci_scale(one, -1, nmax)),
                   ci_add(nmax, MD, ci_scale(one, -1, nmax)), nmax)
    ge2C = ci_add(nmax, MC, ci_scale(one, -1, nmax),
                  ci_scale(S[CC], -1, nmax))
    ge2D = ci_add(nmax, MD, ci_scale(one, -1, nmax),
                  ci_scale(S[DD], -1, nmax))
    PM[EE] = ci_add(
        nmax, ci_scale(cross, 4, nmax),
        ci_scale(ci_mul(S[CC], S[DD], nmax), -1, nmax),
        ci_scale(ge2C, 2, nmax), ci_scale(ge2D, 2, nmax))
    Pgood = ci_add(nmax, PM[RAP], PM[RBP], PM[EE])

    paired = ci_add(nmax, S[CC], S[DD])
    all_pairs = ci_scale(
        ci_add(nmax, pole_exchange_parallel_cycle_index(S, nmax),
               ci_scale(one, 2, nmax)), Fraction(1, 2), nmax)
    one_pair = ci_scale(ci_adams(paired, 2, nmax), Fraction(1, 2), nmax)
    barP = ci_add(nmax, ci_scale(all_pairs, 2, nmax),
                  ci_scale(one, -2, nmax), ci_scale(one_pair, -1, nmax))
    BM = ci_scale(
        ci_add(nmax, ci_mul(p11, Pgood, nmax),
               ci_mul(p2, barP, nmax)), Fraction(1, 2), nmax)

    # Ring--multiedge incidence rooted bricks.  There is no pole-exchanging
    # contribution because no closable series network is pole-symmetric.
    compatible = [
        (RAS0, DD), (RAS1, DD), (RA1, DD),
        (RBS0, CC), (RBS1, CC), (RB1, CC),
        (CC, RBP), (CC, DD), (CC, EE),
        (DD, RAP), (DD, CC), (DD, EE),
    ]
    SP = ci_add(nmax, *(ci_mul(S[s], P[p], nmax)
                        for s, p in compatible))
    BRM = ci_scale(ci_mul(p11, SP, nmax), Fraction(1, 2), nmax)

    BR = allvalid_ring_brick_cycle_index(A, nmax)
    B = ci_add(nmax, link, BR, BM, ci_scale(BRM, -1, nmax))
    return B, (link, BR, BM, BRM)


@lru_cache(None)
def canonical_unrooted(mask: int, n: int) -> int:
    best = None
    for p in itertools.permutations(range(n)):
        q = relabel(mask, n, p)
        if best is None or q < best:
            best = q
    return best


def validate_block_cycle_index(by_k: list[set[tuple[int, int]]]) -> None:
    nmax = len(by_k) + 1
    B, pieces = allvalid_block_cycle_index(nmax)
    predicted = ci_ogf(B, nmax)
    observed = [0] * (nmax + 1)
    classes = [set() for _ in range(nmax + 1)]
    for nets in by_k:
        for mask, n in nets:
            if n <= nmax and network_is_block((mask, n)):
                classes[n].add(canonical_unrooted(mask, n))
    for n in range(nmax + 1):
        observed[n] = len(classes[n])
    ints = [int(x) if x.denominator == 1 else x for x in predicted]
    piece_ogfs = [[int(x) if x.denominator == 1 else x
                   for x in ci_ogf(q, nmax)] for q in pieces]
    print("block-cycle-index", ints, "observed", observed)
    print("block-pieces link/BR/BM/BRM", *piece_ogfs, sep="\n ")
    ok = ints == observed
    print("BLOCK-CYCLE-INDEX-VALID", ok)
    if not ok:
        raise AssertionError("block cycle-index mismatch")


def ci_derivative_p1(a, nmax):
    out = {}
    for part, value in a.items():
        m = part.count(1)
        if not m:
            continue
        q = list(part)
        q.remove(1)
        q = tuple(q)
        out[q] = out.get(q, Fraction(0)) + m * value
    return ci_clean(out, nmax)


def ci_compose(f, g, nmax):
    """Plethystic substitution f(g), truncated by total vertex degree."""
    out = {}
    one = {(): Fraction(1)}
    adams = {k: ci_adams(g, k, nmax) for k in range(1, nmax + 1)}
    for part, value in f.items():
        term = one
        for k in part:
            term = ci_mul(term, adams[k], nmax)
            if not term:
                break
        out = ci_add(nmax, out, ci_scale(term, value, nmax))
    return out


def allvalid_unrooted_cycle_index(nmax: int):
    """All-orders cycle index of connected/strong all-valid digraphs.

    All-validity is block local, and the support blocks are exactly the
    directed SP blocks counted by ``allvalid_block_cycle_index``.  Apply the
    standard block-stable species equations

        C^bullet = X SET(B'(C^bullet)),
        C = C^bullet + B(C^bullet) - C^bullet B'(C^bullet).
    """
    B, _ = allvalid_block_cycle_index(nmax)
    Bp = ci_derivative_p1(B, nmax)
    X = {(1,): Fraction(1)}
    Croot = dict(X)
    for _ in range(nmax + 2):
        Bpr = ci_compose(Bp, Croot, nmax)
        nxt = ci_mul(X, ci_mset(Bpr, nmax), nmax)
        if nxt == Croot:
            break
        Croot = nxt
    Bpr = ci_compose(Bp, Croot, nmax)
    Bsub = ci_compose(B, Croot, nmax)
    Cplain = ci_add(nmax, Croot, Bsub,
                    ci_scale(ci_mul(Croot, Bpr, nmax), -1, nmax))
    return Cplain, Croot, B


def validate_allvalid_unrooted(nmax: int) -> None:
    expected = [0, 1, 1, 3, 15, 96, 812, 7444, 74085, 772473,
                8366195, 93261995]
    Cplain, _, _ = allvalid_unrooted_cycle_index(nmax)
    gotq = ci_ogf(Cplain, nmax)
    got = [int(x) if x.denominator == 1 else x for x in gotq]
    want = expected[:nmax + 1]
    print("all-valid-unrooted", got)
    print("known", want)
    ok = got == want
    print("ALL-VALID-UNROOTED-VALID", ok)
    if not ok:
        raise AssertionError("all-valid unrooted cycle-index mismatch")


def sexp(h):
    """Formal exp(h), with h[0]=0."""
    nmax = len(h) - 1
    out = zser(nmax)
    out[0] = 1
    for n in range(1, nmax + 1):
        out[n] = sum(k * h[k] * out[n - k]
                     for k in range(1, n + 1)) / n
    return out


def sxk(a, k):
    nmax = len(a) - 1
    out = zser(nmax)
    for j in range(nmax // k + 1):
        out[j * k] = a[j]
    return out


def _dadd(*args):
    return sadd(*(a[0] for a in args)), sadd(*(a[1] for a in args))


def _dscale(a, c):
    return sscale(a[0], c), sscale(a[1], c)


def _dmul(a, b):
    return smul(a[0], b[0]), sadd(smul(a[1], b[0]), smul(a[0], b[1]))


def _network_alphabet_levels(rooted):
    """Evaluate every network state at alphabets rooted(x^d).

    Each dual derivative is with respect to the local p_1 of that level;
    higher Adams levels are constants for this derivative.  This directly
    supplies B' without constructing partition-index dictionaries.
    """
    nmax = len(rooted) - 1
    X = [None] + [sxk(rooted, d) for d in range(1, nmax + 1)]
    values, derivs, pvalues, pderivs, avalues, aderivs = ({}, {}, {}, {}, {}, {})
    zero, one = zser(nmax), zser(nmax)
    one[0] = 1
    for d in range(nmax, 0, -1):
        S = {q: zser(nmax) for q in RSTATES}
        dS = {q: zser(nmax) for q in RSTATES}
        # The marked derivative can survive one composition layer after the
        # corresponding unmarked value has moved beyond the x-degree cutoff;
        # use the global nilpotence bound rather than nmax//d here.
        for _ in range(nmax + 3):
            hC, hD = zser(nmax), zser(nmax)
            for k in range(1, nmax // d + 1):
                src = S if k == 1 else values[d * k]
                hC = sadd(hC, sscale(src[CC], Fraction(1, k)))
                hD = sadd(hD, sscale(src[DD], Fraction(1, k)))
            MCv, MDv = sexp(hC), sexp(hD)
            MC = (MCv, smul(MCv, dS[CC]))
            MD = (MDv, smul(MDv, dS[DD]))
            sd = {q: (S[q], dS[q]) for q in RSTATES}
            ONE = (one, zero)
            P = {q: (zser(nmax), zser(nmax)) for q in RSTATES}
            P[RAP] = _dmul(_dadd(sd[RAS0], sd[RAS1], sd[RA1]),
                            _dadd(_dscale(MD, 2), _dscale(ONE, -1)))
            P[RBP] = _dmul(_dadd(sd[RBS0], sd[RBS1], sd[RB1]),
                            _dadd(_dscale(MC, 2), _dscale(ONE, -1)))
            P[CC] = _dadd(_dscale(MC, 2), _dscale(ONE, -2),
                           _dscale(sd[CC], -1))
            P[DD] = _dadd(_dscale(MD, 2), _dscale(ONE, -2),
                           _dscale(sd[DD], -1))
            P[EE] = _dadd(_dscale(_dmul(MC, MD), 4), _dscale(MC, -2),
                           _dscale(MD, -2))
            A = dict(P)
            for q in (CC, DD, EE):
                A[q] = _dadd(A[q], ONE)
            D = {q: _dadd(A[q], sd[q]) for q in RSTATES}
            new = {q: (zser(nmax), zser(nmax)) for q in RSTATES}
            XD = (X[d], one)
            for (left, right), target in RESIDUAL_SERIES_TRANSITIONS.items():
                new[target] = _dadd(
                    new[target], _dmul(XD, _dmul(A[left], D[right])))
            nS = {q: new[q][0] for q in RSTATES}
            ndS = {q: new[q][1] for q in RSTATES}
            if nS == S and ndS == dS:
                S, dS = nS, ndS
                break
            S, dS = nS, ndS
        values[d], derivs[d] = S, dS
        pvalues[d] = {q: P[q][0] for q in RSTATES}
        pderivs[d] = {q: P[q][1] for q in RSTATES}
        avalues[d] = {q: A[q][0] for q in RSTATES}
        aderivs[d] = {q: A[q][1] for q in RSTATES}
    return X, values, derivs, pvalues, pderivs, avalues, aderivs


def _dmatmul(a, b):
    out = [[None, None], [None, None]]
    for i in range(2):
        for j in range(2):
            out[i][j] = _dadd(*(_dmul(a[i][h], b[h][j]) for h in range(2)))
    return out


def _block_alphabet_levels(rooted):
    """Return scalar evaluations B(rooted_d) and B'(rooted_d)."""
    nmax = len(rooted) - 1
    X, S, dS, P, dP, A, dA = _network_alphabet_levels(rooted)
    zero, one = zser(nmax), zser(nmax)
    one[0] = 1
    out, prime = {}, {}
    for d in range(nmax, 0, -1):
        ONE, XD = (one, zero), (X[d], one)
        sd = {q: (S[d][q], dS[d][q]) for q in RSTATES}
        pd = {q: (P[d][q], dP[d][q]) for q in RSTATES}

        # Local MSET values and derivatives.
        hC, hD = zser(nmax), zser(nmax)
        for k in range(1, nmax // d + 1):
            hC = sadd(hC, sscale(S[d * k][CC], Fraction(1, k)))
            hD = sadd(hD, sscale(S[d * k][DD], Fraction(1, k)))
        MCv, MDv = sexp(hC), sexp(hD)
        MC = (MCv, smul(MCv, dS[d][CC]))
        MD = (MDv, smul(MDv, dS[d][DD]))
        A0 = _dadd(sd[RAS0], sd[RAS1], sd[RA1])
        B0 = _dadd(sd[RBS0], sd[RBS1], sd[RB1])
        PMR = _dmul(A0, _dadd(_dscale(MD, 2), _dscale(ONE, -2),
                              _dscale(sd[DD], -1)))
        PMB = _dmul(B0, _dadd(_dscale(MC, 2), _dscale(ONE, -2),
                              _dscale(sd[CC], -1)))
        cross = _dmul(_dadd(MC, _dscale(ONE, -1)),
                      _dadd(MD, _dscale(ONE, -1)))
        ge2C = _dadd(MC, _dscale(ONE, -1), _dscale(sd[CC], -1))
        ge2D = _dadd(MD, _dscale(ONE, -1), _dscale(sd[DD], -1))
        PME = _dadd(_dscale(cross, 4),
                     _dscale(_dmul(sd[CC], sd[DD]), -1),
                     _dscale(ge2C, 2), _dscale(ge2D, 2))
        Pgood = _dadd(PMR, PMB, PME)

        # Pole-exchanging degree>=3 multiedge brick (derivative zero).
        hpair = zser(nmax)
        for k in range(1, nmax // (2 * d) + 1):
            pair = sadd(S[2 * d * k][CC], S[2 * d * k][DD])
            hpair = sadd(hpair, sscale(pair, Fraction(1, 2 * k)))
        H = sexp(hpair)
        onepair = (sadd(S[2 * d][CC], S[2 * d][DD])
                   if 2 * d <= nmax else zero)
        onepair = sscale(onepair, Fraction(1, 2))
        barPM = sadd(sscale(H, 2), sscale(one, -2), sscale(onepair, -1))

        x2 = sxk(rooted, 2 * d) if 2 * d <= nmax else zero
        BM = _dscale(_dadd(_dmul(_dmul(XD, XD), Pgood),
                            (smul(x2, barPM), zero)), Fraction(1, 2))

        compatible = [
            (RAS0, DD), (RAS1, DD), (RA1, DD),
            (RBS0, CC), (RBS1, CC), (RB1, CC),
            (CC, RBP), (CC, DD), (CC, EE),
            (DD, RAP), (DD, CC), (DD, EE),
        ]
        SP = _dadd(*(_dmul(sd[s], pd[p]) for s, p in compatible))
        BRM = _dscale(_dmul(_dmul(XD, XD), SP), Fraction(1, 2))

        # Hard-core cyclic ring brick; only relative Adams k=1 depends on
        # this level's p_1, so higher-k transfer matrices have zero dual part.
        BR = (zser(nmax), zser(nmax))
        for k in range(1, nmax // d + 1):
            if k == 1:
                E = _dmul(XD, (A[d][CC], dA[d][CC]))
                V = _dmul(XD, _dadd((A[d][RAP], dA[d][RAP]),
                                     (A[d][EE], dA[d][EE])))
            else:
                E = (smul(X[d * k], A[d * k][CC]), zero)
                V = (smul(X[d * k], sadd(A[d * k][RAP], A[d * k][EE])), zero)
            T = [[E, V], [E, (zero, zero)]]
            I = [[(one, zero), (zero, zero)],
                 [(zero, zero), (one, zero)]]
            power = I
            # A p_1 derivative removes one ring vertex, so at relative
            # Adams level one a cycle one position beyond the unmarked
            # degree cutoff can still contribute to B'.
            max_m = nmax // (d * k) + (1 if k == 1 else 0)
            for m in range(1, max_m + 1):
                power = _dmatmul(power, T)
                if k * m >= 3:
                    BR = _dadd(BR, _dscale(
                        _dadd(power[0][0], power[1][1]),
                        Fraction(_totient(k), k * m)))

        link = _dscale(_dadd(_dmul(XD, XD), (x2, zero)), Fraction(1, 2))
        total = _dadd(link, BR, BM, _dscale(BRM, -1))
        out[d], prime[d] = total
    return out, prime


def allvalid_unrooted_ogf_fast(nmax: int):
    """Partition-free ordinary-series evaluator of the exact block species."""
    x = zser(nmax)
    if nmax:
        x[1] = 1
    rooted = list(x)
    for _ in range(nmax + 2):
        _, bp = _block_alphabet_levels(rooted)
        h = zser(nmax)
        for k in range(1, nmax + 1):
            h = sadd(h, sscale(bp[k], Fraction(1, k)))
        nxt = smul(x, sexp(h))
        if nxt == rooted:
            break
        rooted = nxt
    b, bp = _block_alphabet_levels(rooted)
    plain = sadd(rooted, b[1], sscale(smul(rooted, bp[1]), -1))
    return plain, rooted


def validate_ogf(by_k: list[set[tuple[int, int]]]) -> None:
    nmax = len(by_k) - 1
    D, _, _ = allvalid_sp_network_ogfs_exact(nmax)
    observed = {q: [0] * (nmax + 1) for q in RSTATES}
    for k, nets in enumerate(by_k):
        for net in nets:
            observed[residual_state(net)][k] += 1
    ok = True
    for q in RSTATES:
        predicted = [int(x) if x.denominator == 1 else x for x in D[q]]
        print("ogf", q, "predicted", predicted, "observed", observed[q])
        ok &= predicted == observed[q]
    print("OGF-VALID", ok, "totals",
          [sum(int(D[q][k]) for q in RSTATES) for k in range(nmax + 1)])
    if not ok:
        raise AssertionError("eleven-state OGF mismatch")


def analyze_constructor_totality(by_k: list[set[tuple[int, int]]]) -> None:
    """Include rejection in canonical constructor transitions."""
    max_internal = len(by_k) - 1
    nets = sorted(set().union(*by_k), key=lambda q: (q[1], q[0]))
    left = [q for q in nets if canonical_decomposition(q)[0] in ("E", "P")]
    for label, statefn in (("promotion", promotion_state),
                           ("constructor", constructor_state),
                           ("residual", residual_state)):
        out = defaultdict(lambda: defaultdict(list))
        for a in left:
            ka = a[1] - 2
            for b in nets:
                kb = b[1] - 2
                if ka + kb + 1 > max_internal:
                    continue
                q = series(a, b)
                result = statefn(q) if closure_signature(q) else (0, 0)
                key = (statefn(a), statefn(b))
                if len(out[key][result]) < 3:
                    out[key][result].append((a, b, q))
        bad = [(k, v) for k, v in out.items() if len(v) > 1]
        print("constructor-totality", label, "states",
              len({statefn(q) for q in nets}), "series pairs", len(out),
              "ambiguous", len(bad))
        for key, results in sorted(bad, key=lambda kv: repr(kv[0])):
            print(" totality-ambiguity", key, "->", sorted(results))
            for result, witnesses in results.items():
                a, b, _ = witnesses[0]
                print("  result", result,
                      "left-n/kind/edges", a[1], canonical_decomposition(a)[0],
                      describe(a), "right-n/kind/edges", b[1],
                      canonical_decomposition(b)[0], describe(b))


def print_rank_census(by_k: list[set[tuple[int, int]]]) -> None:
    tab = defaultdict(int)
    for k, nets in enumerate(by_k):
        for q in nets:
            if promotion_state(q) in ((2, 0), (4, 0)):
                tab[(k, promotion_state(q)[0], canonical_decomposition(q)[0],
                     survival_rank(q))] += 1
    for key, count in sorted(tab.items()):
        print("rank", key, count)


@lru_cache(None)
def network_is_block(net: tuple[int, int]) -> bool:
    mask, n = net
    rows = C._rows(mask, n)
    if len(C._mask_sccs(rows, n)) != 1:
        return False
    u = support_rows(mask, n)
    return (connected(u) and all(connected(u, v) for v in range(n)) and
            C._mask_all_valid_local(mask, n))


def test_block_acceptance(by_k: list[set[tuple[int, int]]]) -> None:
    tab = defaultdict(lambda: [0, 0])
    witnesses = defaultdict(list)
    for nets in by_k:
        for q in nets:
            state = residual_state(q)
            good = int(network_is_block(q))
            tab[state][good] += 1
            if len(witnesses[(state, good)]) < 1:
                witnesses[(state, good)].append(q)
    for state, counts in sorted(tab.items(), key=lambda kv: repr(kv[0])):
        print("block-state", state, "bad/good", counts)
        if counts[0] and counts[1]:
            print(" block-ambiguous", describe(witnesses[(state, 0)][0]),
                  describe(witnesses[(state, 1)][0]))


@lru_cache(None)
def has_pole_swap(net: tuple[int, int]) -> bool:
    return reverse_poles(net) == net


def analyze_pole_symmetric_series(by_k: list[set[tuple[int, int]]]) -> None:
    nmax = len(by_k) - 1
    nets = sorted(set().union(*by_k), key=lambda q: (q[1], q[0]))
    symmetric_A = [q for q in nets
                   if canonical_decomposition(q)[0] in ("E", "P")
                   and has_pole_swap(q)]
    print("pole-symmetric A", len(symmetric_A),
          "states", sorted({residual_state(q) for q in symmetric_A}, key=repr))
    even = defaultdict(set)
    odd = defaultdict(set)
    for h in nets:
        k = h[1] - 2
        if 2 * k + 1 <= nmax:
            q = series(reverse_poles(h), h)
            even[residual_state(h)].add(residual_state(q)
                                         if closure_signature(q) else (0, 0))
        for a in symmetric_A:
            ka = a[1] - 2
            if 2 * k + ka + 2 > nmax:
                continue
            q = series(reverse_poles(h), series(a, h))
            odd[(residual_state(h), residual_state(a))].add(
                residual_state(q) if closure_signature(q) else (0, 0))
    print("symmetric-even")
    for key, value in sorted(even.items(), key=lambda kv: repr(kv[0])):
        print(" ", key, "->", sorted(value, key=repr))
    print("symmetric-odd")
    for key, value in sorted(odd.items(), key=lambda kv: repr(kv[0])):
        print(" ", key, "->", sorted(value, key=repr))


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--internal", type=int, default=3)
    ap.add_argument("--refine", type=int, default=0)
    ap.add_argument("--edge-refine", type=int, default=0)
    ap.add_argument("--test-closable", action="store_true")
    ap.add_argument("--refine-closable", type=int, default=0)
    ap.add_argument("--transition-test", action="store_true")
    ap.add_argument("--feature-test", action="store_true")
    ap.add_argument("--small-witnesses", action="store_true")
    ap.add_argument("--canonical-grammar", action="store_true")
    ap.add_argument("--print-tables", action="store_true")
    ap.add_argument("--closable-only", action="store_true")
    ap.add_argument("--validate-ogf", action="store_true")
    ap.add_argument("--validate-cycle-index", action="store_true")
    ap.add_argument("--validate-block-cycle-index", action="store_true")
    ap.add_argument("--validate-allvalid-unrooted", type=int, default=0)
    ap.add_argument("--constructor-totality", action="store_true")
    ap.add_argument("--rank-census", action="store_true")
    ap.add_argument("--block-acceptance", action="store_true")
    ap.add_argument("--symmetric-series", action="store_true")
    ns = ap.parse_args()
    t0 = time.time()
    by_k = (enumerate_closable_networks(ns.internal) if ns.closable_only
            else enumerate_networks(ns.internal))
    nets = sorted(set().union(*by_k), key=lambda q: (q[1], q[0]))
    print("total", len(nets), "seconds", time.time() - t0)
    census = defaultdict(int)
    for q in nets:
        census[(q[1] - 2, closure_signature(q))] += 1
    print("closure census")
    for key, value in sorted(census.items()):
        print(key, value)
    if ns.refine:
        refine(nets, ns.refine, ns.internal)
    if ns.edge_refine:
        refine_by_edge_contexts(nets, ns.edge_refine, ns.internal)
    if ns.test_closable and not ns.closable_only:
        viable = enumerate_closable_networks(ns.internal)
        for k in range(ns.internal + 1):
            exact = {q for q in by_k[k] if closure_signature(q)}
            missing = exact - viable[k]
            extra = viable[k] - exact
            print("closable", k, "exact", len(exact), "generated",
                  len(viable[k]), "missing", len(missing), "extra", len(extra),
                  flush=True)
    if ns.refine_closable:
        viable = enumerate_closable_networks(ns.internal)
        vn = sorted(set().union(*viable), key=lambda q: (q[1], q[0]))
        print("closable-total", len(vn), flush=True)
        colors = refine_by_edge_contexts(vn, ns.refine_closable, ns.internal)
        transition_ambiguity(viable, colors)
    if ns.transition_test:
        viable = enumerate_closable_networks(ns.internal)
        transition_ambiguity(viable)
    if ns.feature_test:
        viable = enumerate_closable_networks(ns.internal)
        transition_feature_test(viable)
    if ns.small_witnesses:
        viable = enumerate_closable_networks(ns.internal)
        print_small_witnesses(viable)
    if ns.canonical_grammar:
        analyze_canonical_grammar(by_k, ns.print_tables)
    if ns.validate_ogf:
        validate_ogf(by_k)
    if ns.validate_cycle_index:
        validate_cycle_indices(by_k)
    if ns.validate_block_cycle_index:
        validate_block_cycle_index(by_k)
    if ns.validate_allvalid_unrooted:
        validate_allvalid_unrooted(ns.validate_allvalid_unrooted)
    if ns.constructor_totality:
        analyze_constructor_totality(by_k)
    if ns.rank_census:
        print_rank_census(by_k)
    if ns.block_acceptance:
        test_block_acceptance(by_k)
    if ns.symmetric_series:
        analyze_pole_symmetric_series(by_k)


if __name__ == "__main__":
    main()
