"""Loop forest of a piece: a flatness certificate made of counters only.

Prototype for Lemma 12 of ../DOM_ORDER_CERTIFICATE.md (section 6).  It
recomputes the forest after every deletion; it measures how much of the
forest an adversary can force to change, it is not an algorithm.

A loop is a strongly connected set of at least two siblings.  Its
entries are its vertices with an edge from the root or from outside the
loop.  Pick any nonempty set of entries as headers, remove them, and
recurse into the strongly connected components that remain.  Lemma 12:
the piece is flat iff every loop has a direct entry or entry edges from
two different vertices, and every vertex in no deeper loop is direct or
has two different in-neighbours.  No order is involved.

    python -I dom_loop_forest.py --selftest
    python -I dom_loop_forest.py --family toggle --size 16 16 16 --headers all
    python -I dom_loop_forest.py --family toggle --size 16 16 16 --headers sticky
    python -I dom_loop_forest.py --family random --k 40 --p 0.3 --headers sticky

--headers all     every entry is a header (the forest is then a function
                  of the graph alone)
--headers sticky  a header stays until its last entry edge is gone; a
                  loop left without one promotes the entry with the most
                  entry sources

Reported per run, each divided by (initial edges) * (vertices):
  sink     degree-weighted count of vertices that end up one loop deeper
  touch    degree-weighted count of (vertex, level) pairs whose loop at
           that level is new or grew: the cost of rebuilding every loop
           that is not a shrunken old one
  relabel  degree-weighted count of vertices whose innermost loop
           changed, the largest group of every new loop keeping its label
"""
import argparse
import importlib.util
import os
import random
import sys

_spec = importlib.util.spec_from_file_location(
    "dom_order_scale", os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                    "dom_order_scale.py"))
dos = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(dos)
doc = dos.doc
popcount, bits = doc.popcount, doc.bits


def comps(g, region):
    """Strongly connected components of the sibling graph induced on
    region, as bit masks."""
    out = []
    left = region
    while left:
        v = (left & -left).bit_length() - 1
        both = []
        for masks in (g.outm, g.inm):
            cur = todo = 1 << v
            while todo:
                b = todo & -todo
                todo ^= b
                new = masks[b.bit_length() - 1] & left & ~cur
                cur |= new
                todo |= new
            both.append(cur)
        c = both[0] & both[1]
        out.append(c)
        left &= ~c
    return out


def forest(g, choose):
    """choose(loop, entries, nsrc) returns a nonempty subset of entries.
    Returns (ok, loops, headers): ok is the counters test of Lemma 12,
    loops is a list of (mask, entries, level)."""
    ok = True
    loops = []
    heads = 0
    stack = [(g.alive, 0)]
    while stack:
        region, level = stack.pop()
        for c in comps(g, region):
            if c & (c - 1) == 0:
                v = c.bit_length() - 1
                if not g.direct[v] and popcount(g.inm[v]) < 2:
                    ok = False
                continue
            entries = sources = 0
            direct = False
            nsrc = {}
            for v in bits(c):
                ext = g.inm[v] & ~c
                sources |= ext
                if g.direct[v]:
                    direct = True
                if g.direct[v] or ext:
                    entries |= 1 << v
                    nsrc[v] = popcount(ext) + g.direct[v]
            if not direct and popcount(sources) < 2:
                ok = False
            loops.append((c, entries, level))
            if not entries:
                ok = False
                continue
            h = choose(c, entries, nsrc)
            assert h and not h & ~entries
            heads |= h
            stack.append((c & ~h, level + 1))
    return ok, loops, heads


def all_entries(state):
    return lambda c, entries, nsrc: entries


def sticky(state):
    def choose(c, entries, nsrc):
        h = state[0] & entries
        if not h:
            h = 1 << max(nsrc, key=lambda q: (nsrc[q], -q))
        return h
    return choose


RULES = {"all": all_entries, "sticky": sticky}


def step(g, state, rule):
    ok, loops, heads = forest(g, RULES[rule](state))
    state[0] = heads
    return ok, loops


def chains(g, loops):
    """Per vertex: the loops that contain it, outermost first."""
    out = [[] for _ in range(g.k)]
    for c, _e, _lvl in sorted(loops, key=lambda t: t[2]):
        for v in bits(c):
            out[v].append(c)
    return out


def work(g, before, after):
    """(sink, touch, relabel) between two forests of the same vertices."""
    sink = touch = 0
    groups = {}
    for v in bits(g.alive):
        d = popcount(g.inm[v]) + popcount(g.outm[v]) + g.direct[v]
        a, b = before[v], after[v]
        sink += max(0, len(b) - len(a)) * d
        for j, c in enumerate(b):
            if j >= len(a) or c & ~a[j]:
                touch += d
        part = groups.setdefault(b[-1] if b else 0, {})
        old = a[-1] if a else 0
        part[old] = part.get(old, 0) + d
    rel = sum(sum(p.values()) - max(p.values()) for new, p in groups.items() if new)
    return sink, touch, rel


def ex_toggle(n, r, t):
    """Two dense blocks X and Y joined one way, a switch e_p from Y back
    to X per pass, feeders z_i of the switches and gates f_p of the
    feeders.  Returns the piece and a deletion script that keeps it flat
    and makes the all-entries forest merge and split X and Y r times per
    pass."""
    xs = ["x%d" % i for i in range(n)]
    ys = ["y%d" % i for i in range(n)]
    zs = ["z%d" % i for i in range(r)]
    fs = ["f%d" % p for p in range(t)]
    es = ["e%d" % p for p in range(t)]
    names = ["c1", "c2", "u1", "u2"] + xs + ys + zs + fs + es
    ix = {s: i for i, s in enumerate(names)}
    edges = []
    for blk in (xs, ys):
        edges += [(a, b) for a in blk for b in blk if a != b]
        edges += [(u, a) for u in ("u1", "u2") for a in blk]
    edges += [("x0", "y0"), ("y2", "c1"), ("y2", "c2"), ("y2", "u1"), ("y2", "u2"),
              ("c1", "u1"), ("c2", "u2")]
    script = []
    for f, e in zip(fs, es):
        edges += [("y3", f), ("y5", f), ("y1", e), ("y4", e), (e, "x1")]
        script.append((-1, ix[f]))
        for z in zs:
            edges += [(f, z), (z, e)]
            script += [(ix[f], ix[z]), (ix[z], ix[e])]
        script.append((ix[e], ix["x1"]))
    edges += [(c, z) for c in ("c1", "c2") for z in zs]
    g = doc.Piece(len(names), [ix[s] for s in ["c1", "c2"] + fs],
                  [(ix[a], ix[b]) for a, b in edges])
    return g, script


def follow(g, script, rule, check):
    """Apply a fixed deletion script; returns (steps, merges, totals)."""
    state = [0]
    ok, loops = step(g, state, rule)
    assert ok and (not check or g.is_flat())
    cur = chains(g, loops)
    tot = [0, 0, 0]
    hits = 0
    for e in script:
        g.remove(e)
        ok, loops = step(g, state, rule)
        assert ok, e
        if check:
            assert g.is_flat(), e
        nxt = chains(g, loops)
        w = work(g, cur, nxt)
        tot = [x + y for x, y in zip(tot, w)]
        hits += w[1] > 0
        cur = nxt
    return len(script), hits, tot


def greedy(g, rng, rule, sample, check):
    """Delete, among `sample` random deletions that keep the piece flat,
    the one with the largest relabel count, until none keeps it flat."""
    state = [0]
    ok, loops = step(g, state, rule)
    assert ok
    cur = chains(g, loops)
    tot = [0, 0, 0]
    steps = hits = 0
    while True:
        cand = sorted(g.cnt)
        rng.shuffle(cand)
        best = None
        seen = 0
        for e in cand:
            cnt = g.cnt[e]
            g.cnt[e] = 1
            g.remove(e)
            st = [state[0]]
            ok, loops = step(g, st, rule)
            if check:
                assert ok == g.is_flat(), e
            if ok:
                nxt = chains(g, loops)
                w = work(g, cur, nxt)
                seen += 1
                if best is None or w[2] > best[1][2]:
                    best = (e, w, nxt, st)
            g.add(e)
            g.cnt[e] = cnt
            if seen >= sample:
                break
        if best is None:
            break
        e, w, cur, st = best
        g.cnt[e] = 1
        g.remove(e)
        state[0] = st[0]
        steps += 1
        hits += w[1] > 0
        tot = [x + y for x, y in zip(tot, w)]
    return steps, hits, tot


def selftest(seeds=150, k=8):
    n = flat = 0
    for seed in range(seeds):
        rng = random.Random(11 * 10 ** 6 + seed)
        g, _ = doc.random_flat(k, rng.choice([0.1, 0.2, 0.35]), 0.15, rng)

        def anyc(c, entries, nsrc):
            es = list(bits(entries))
            return sum(1 << v for v in rng.sample(es, rng.randint(1, len(es))))
        st = [0]
        while g.cnt:
            want = g.is_flat()
            assert forest(g, anyc)[0] == want, seed
            assert forest(g, all_entries(None))[0] == want, seed
            assert step(g, st, "sticky")[0] == want, seed
            n += 1
            flat += want
            g.remove(rng.choice(sorted(g.cnt)))
    g, script = ex_toggle(6, 4, 3)
    follow(g, script, "all", True)
    g, script = ex_toggle(6, 4, 3)
    follow(g, script, "sticky", True)
    print("selftest ok: %d graphs (%d flat), counters test equals brute force for "
          "random, all-entries and sticky headers; toggle script flat at every step"
          % (n, flat))


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--family", choices=["random", "ring", "chain", "toggle"], default="random")
    ap.add_argument("--headers", choices=sorted(RULES), default="sticky")
    ap.add_argument("--k", type=int, nargs="+", default=[20, 30, 40])
    ap.add_argument("--p", type=float, default=0.3)
    ap.add_argument("--q", type=float, default=0.15)
    ap.add_argument("--ring", type=int, nargs=2, default=[3, 8], metavar=("LAYERS", "SIZE"))
    ap.add_argument("--chain", type=int, nargs=2, default=[16, 16], metavar=("H", "R"))
    ap.add_argument("--size", type=int, nargs=3, default=[8, 8, 8], metavar=("N", "R", "T"))
    ap.add_argument("--seeds", type=int, default=3)
    ap.add_argument("--sample", type=int, default=12)
    ap.add_argument("--check", action="store_true",
                    help="compare the counters test with brute force at every step")
    a = ap.parse_args(argv)
    if a.selftest:
        selftest()
        return
    fmt = ("%s headers=%s k %d m0 %d steps %d merges %d sink %.3f touch %.3f "
           "relabel %.3f")
    if a.family == "toggle":
        g, script = ex_toggle(*a.size)
        k, m0 = g.k, g.size()
        steps, hits, tot = follow(g, script, a.headers, a.check)
        print(fmt % (("toggle", a.headers, k, m0, steps, hits)
                     + tuple(x / (m0 * k) for x in tot)))
        return
    for k in a.k if a.family == "random" else [0]:
        for seed in range(a.seeds):
            rng = random.Random(9 * 10 ** 6 + seed)
            if a.family == "random":
                g = doc.random_flat(k, a.p, a.q, rng)[0]
            elif a.family == "ring":
                g = dos.ex_ring(*a.ring)[0]
            else:
                g = dos.ex_chain(*a.chain)[0]
            kk, m0 = popcount(g.alive), g.size()
            steps, hits, tot = greedy(g, rng, a.headers, a.sample, a.check)
            print(fmt % ((a.family, a.headers, kk, m0, steps, hits)
                         + tuple(x / (m0 * kk) for x in tot)))


if __name__ == "__main__":
    main()
