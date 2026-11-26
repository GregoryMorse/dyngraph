"""Experimental all-order fiber tower over finite colored partitions.

This version retains the production focus tables as an independent
structural source and replaces only the fiber/open-degree state.  It is a
research validator for small extra-label orders, not an OEIS generator yet.
"""

from functools import lru_cache
from math import comb, factorial
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from rfg_enum import core as c
from colored_fiber_generic import ColoredFiber


class Tower:
    def __init__(self, extra):
        weights = tuple(c.count_labeled_reducible_strong(a + 1)
                        for a in range(extra + 1))
        self.ring = ColoredFiber(extra, weights)

    @staticmethod
    def clean(table):
        return {key: {tag: v for tag, v in msg.items() if v}
                for key, msg in table.items() if any(msg.values())}

    def add(self, table, key, msg, scale=1):
        self.ring.add(table, key, msg, scale)

    @lru_cache(None)
    def return_projected(self, m, J, sigma):
        out = {}
        for (qh, tg, fm), weight in c._ffd_M_orbit_table(
                m, J, sigma).items():
            opened = tuple(d for d, rf in fm if rf)
            settled = tuple(d for d, rf in fm if not rf)
            self.add(out, (qh, tg, len(opened)),
                     self.ring.from_degrees((opened,), settled), weight)
        return self.clean(out)

    @lru_cache(None)
    def root_projected(self, m, J, sigma):
        out = {}
        for (ts, degrees), weight in c._ffd_R_orbit_table(
                m, J, sigma).items():
            self.add(out, ts, self.ring.from_degrees((), degrees),
                     weight)
        return self.clean(out)

    def rename_open(self, msg, new_location):
        out = {}
        for (settled, blocks), value in msg.items():
            moved = tuple(sorted((mask, new_location if loc == 1 else loc)
                                 for mask, loc in blocks))
            out[(settled, moved)] = out.get((settled, moved), 0) + value
        return out

    def coverage_lift(self, msg, counts, t, a_h, b_h):
        depth = len(counts) - 1
        out = {}
        for v in range(t + 1):
            factor = ((-1) ** (t - v) * comb(t, v)
                      * 2 ** (v * a_h) * (2 ** v - 1) ** b_h)
            if not factor:
                continue
            cur = msg
            for loc, count in enumerate(counts, 1):
                cur = self.ring.lift_bin(
                    cur, count, loc, v, loc == depth + 1)
            cur = self.ring.settle_bin(cur, depth + 1)
            self.add(out, (), cur, factor)
        return self.clean(out).get((), {})

    @lru_cache(None)
    def W(self, size, em, depth, z):
        out = {}
        for sigma, J, sing in c._ttd_W_f1q_optional_tasks(size, em):
            for state, msg in self.W_stratum(
                    size, em, depth, sigma, J, sing, z).items():
                self.add(out, state, msg)
        return self.clean(out)

    @lru_cache(None)
    def child_options_raw(self, sz, depth, t_c, g_c, z):
        out = {}
        for em_c in (0, 1):
            scale = sz * z if em_c else 1
            if not scale:
                continue
            for (hv, counts), msg in self.W(
                    sz, em_c, depth + 1, z).items():
                a_h = sum(hv[:depth])
                b_h = hv[depth]
                a_c = a_h + sum(counts[:depth])
                if int(a_c > 0) != g_c:
                    continue
                lifted = self.coverage_lift(
                    msg, counts, t_c, a_h, b_h)
                if lifted:
                    key = (tuple(hv[:depth]), tuple(counts[:depth]))
                    self.add(out, key, lifted, scale)
        return self.clean(out)

    @lru_cache(None)
    def child_options(self, sz, depth, t_c, g_c, z):
        if z == 0:
            return {}
        raw = self.child_options_raw(sz, depth, t_c, g_c, z)
        constant = self.child_options_raw(sz, depth, t_c, g_c, 0)
        out = {}
        for key in set(raw) | set(constant):
            self.add(out, key, raw.get(key, {}))
            self.add(out, key, constant.get(key, {}), -1)
        return self.clean(out)

    @lru_cache(None)
    def children(self, sz_tot, J, depth, tg, z):
        state0 = ((0,) * depth, (0,) * depth)
        if J == 0:
            return {state0: self.ring.unit} if sz_tot == 0 else {}
        states = {(sz_tot, state0): self.ring.unit}
        for slot in range(J):
            nxt = {}
            t_c, g_c = tg[slot]
            for (szr, acc), state_msg in states.items():
                for sz in range(2, szr + 1):
                    opts = self.child_options(sz, depth, t_c, g_c, z)
                    if not opts:
                        continue
                    lfc = comb(szr, sz)
                    for (hadd, oadd), option_msg in opts.items():
                        ah, ov = acc
                        nh = tuple(ah[i] + hadd[i]
                                   for i in range(depth))
                        no = tuple(ov[i] + oadd[i]
                                   for i in range(depth))
                        key = (szr - sz, (nh, no))
                        self.add(nxt, key, self.ring.multiply(
                            state_msg, option_msg), lfc)
            states = self.clean(nxt)
        out = {}
        for (szr, acc), msg in states.items():
            if szr == 0:
                self.add(out, acc, msg)
        return self.clean(out)

    @lru_cache(None)
    def W_stratum(self, size, em, depth, sigma, J, sing, z):
        if em:
            available = size - 1
            if sigma + sing > available:
                return {}
            root_lf = comb(available, sigma) * comb(
                available - sigma, sing)
            sz_rem = available - sigma - sing
        else:
            ownfree = sing + 1
            if sigma + ownfree > size:
                return {}
            root_lf = (comb(size, sigma) * comb(size - sigma, ownfree)
                       * ownfree)
            sz_rem = size - sigma - ownfree
        if sz_rem < 2 * J or (J == 0 and sz_rem != 0):
            return {}
        m = 1 + sigma + sing + J
        tab = self.return_projected(m, J, sigma)
        denominator = factorial(J)
        tmp = {}
        for (qh, tg, opened), own_msg in tab.items():
            combs = self.children(sz_rem, J, depth, tg, z)
            if not combs:
                continue
            if depth == 0:
                if opened:
                    continue
                splits = {(): own_msg}
            else:
                source = depth + 1
                renamed = self.rename_open(own_msg, source)
                splits = {}
                for (counts, tag), value in self.ring.split_bin(
                        renamed, opened, source,
                        range(1, depth + 1)).items():
                    entry = splits.setdefault(counts, {})
                    entry[tag] = entry.get(tag, 0) + value
            for h in c._sc_hists(qh, depth):
                ways = factorial(qh)
                for x in h:
                    ways //= factorial(x)
                factor = root_lf * ways * z ** sigma
                if not factor:
                    continue
                for own_counts, split_msg in splits.items():
                    for (hv, child_counts), child_msg in combs.items():
                        nh = tuple(h[i] + hv[i]
                                   for i in range(depth))
                        no = tuple(own_counts[i] + child_counts[i]
                                   for i in range(depth))
                        self.add(tmp, (nh, no),
                                 self.ring.multiply(split_msg, child_msg),
                                 factor)
        out = {}
        for state, msg in tmp.items():
            divided = {}
            for tag, value in msg.items():
                q, r = divmod(value, denominator)
                assert r == 0, (size, em, depth, sigma, J, sing,
                                z, state, tag)
                if q:
                    divided[tag] = q
            self.add(out, state, divided)
        return self.clean(out)

    def core_stratum(self, n, sigma, J, sing, z):
        available = n - 1
        sz_rem = available - sigma - sing
        root_lf = comb(available, sigma) * comb(
            available - sigma, sing)
        m = 1 + sigma + sing + J
        tab = self.root_projected(m, J, sigma)
        denominator = factorial(J)
        numerator = {}
        for ts, own_msg in tab.items():
            tg = tuple((t, 0) for t in ts)
            for (_hv, _ov), child_msg in self.children(
                    sz_rem, J, 0, tg, z).items():
                self.add(numerator, (), self.ring.multiply(
                    own_msg, child_msg), root_lf * z ** sigma)
        out = {}
        for tag, value in numerator.get((), {}).items():
            q, r = divmod(value, denominator)
            assert r == 0, (n, sigma, J, sing, z, tag)
            if q:
                out[tag] = q
        return out

    def evaluate(self, n, z):
        total = 0
        for sigma, J, sing in c._ttd_core_fiber1_optional_tasks(n):
            total += self.ring.terminal(
                self.core_stratum(n, sigma, J, sing, z))
        return total


if __name__ == "__main__":
    n, extra, z = (int(v) for v in sys.argv[1:4])
    tower = Tower(extra)
    start = time.perf_counter()
    actual = tower.evaluate(n, z)
    new_elapsed = time.perf_counter() - start
    start = time.perf_counter()
    expected = c.count_labeled_core_fiber_optional_eval(n, extra, z)
    old_elapsed = time.perf_counter() - start
    assert actual == expected, (n, extra, z, actual, expected)
    print("PASS", (n, extra, z), actual, "new_seconds",
          round(new_elapsed, 3), "old_seconds", round(old_elapsed, 3))
