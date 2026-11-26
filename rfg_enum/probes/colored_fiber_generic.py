"""Finite colored-partition semiring for an arbitrary small fiber order.

Labels in ``settled_mask`` have already attached to vertices whose degree
cannot change.  Each ``(mask, location)`` open block is *one* free vertex
carrying the indicated nonempty subset of labeled extras.  The blocks are
disjoint and sorted.  Thus this finite state records precisely the color
partition needed for future degree lifts, never the degrees themselves.
"""

from itertools import product
from math import comb, factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))


def compositions(n, parts):
    if parts == 1:
        yield (n,)
    else:
        for first in range(n + 1):
            for tail in compositions(n - first, parts - 1):
                yield (first,) + tail


class ColoredFiber:
    def __init__(self, extra, weights):
        if extra < 0 or len(weights) != extra + 1:
            raise ValueError((extra, weights))
        self.extra = extra
        self.weights = tuple(weights)  # weights[a] = W(a+1)
        self.full = (1 << extra) - 1
        self.unit = {(0, ()): 1}

    @staticmethod
    def assigned(state):
        settled, blocks = state
        mask = settled
        for labels, _location in blocks:
            mask |= labels
        return mask

    @staticmethod
    def add(out, key, msg, scale=1):
        if not scale:
            return
        target = out.setdefault(key, {})
        for tag, value in msg.items():
            target[tag] = target.get(tag, 0) + scale * value

    @staticmethod
    def clean(msg):
        return {key: value for key, value in msg.items() if value}

    def atom(self, degree, location):
        out = dict(self.unit)
        for mask in range(1, self.full + 1):
            size = mask.bit_count()
            weight = self.weights[size] * ((1 << (size + 1)) - 1) ** degree
            state = ((mask, ()) if location == 0 else
                     (0, ((mask, location),)))
            out[state] = weight
        return out

    def multiply(self, left, right):
        out = {}
        for a, va in left.items():
            ma = self.assigned(a)
            for b, vb in right.items():
                if ma & self.assigned(b):
                    continue
                key = (a[0] | b[0], tuple(sorted(a[1] + b[1])))
                out[key] = out.get(key, 0) + va * vb
        return self.clean(out)

    def from_degrees(self, open_bins, settled=()):
        msg = self.unit
        for degree in settled:
            msg = self.multiply(msg, self.atom(degree, 0))
        for location, degrees in enumerate(open_bins, 1):
            for degree in degrees:
                msg = self.multiply(msg, self.atom(degree, location))
        return msg

    def lift_bin(self, msg, count, location, v, mandatory):
        base = lambda q: (1 + q) ** v - int(mandatory)
        uncolored = base(1)
        out = {}
        for state, value in msg.items():
            blocks = [mask for mask, loc in state[1] if loc == location]
            if len(blocks) > count:
                raise ValueError((count, location, state))
            factor = uncolored ** (count - len(blocks))
            for mask in blocks:
                q = (1 << (mask.bit_count() + 1)) - 1
                factor *= base(q)
            if factor:
                out[state] = value * factor
        return out

    def settle_bin(self, msg, location):
        out = {}
        for (settled, blocks), value in msg.items():
            remain = []
            for mask, loc in blocks:
                if loc == location:
                    settled |= mask
                else:
                    remain.append((mask, loc))
            key = (settled, tuple(remain))
            out[key] = out.get(key, 0) + value
        return self.clean(out)

    def split_bin(self, msg, count, source, destinations):
        destinations = tuple(destinations)
        if not destinations or source in destinations:
            raise ValueError((source, destinations))
        out = {}
        for (settled, blocks), value in msg.items():
            selected = tuple(mask for mask, loc in blocks if loc == source)
            other = tuple(pair for pair in blocks if pair[1] != source)
            free = count - len(selected)
            if free < 0:
                raise ValueError((count, source, blocks))
            for placed in product(destinations, repeat=len(selected)):
                relocated = tuple(sorted(
                    other + tuple(zip(selected, placed))))
                colored_counts = tuple(placed.count(loc)
                                       for loc in destinations)
                for free_counts in compositions(free, len(destinations)):
                    ways = factorial(free)
                    for multiplicity in free_counts:
                        ways //= factorial(multiplicity)
                    counts = tuple(a + b for a, b in zip(
                        colored_counts, free_counts))
                    key = (counts, (settled, relocated))
                    out[key] = out.get(key, 0) + value * ways
        return self.clean(out)

    def terminal(self, msg):
        return msg.get((self.full, ()), 0)


def verify(weights):
    ring = ColoredFiber(3, weights)
    checked = 0
    for n in range(4):
        for degrees in product(range(3), repeat=n):
            msg = ring.from_degrees((), settled=degrees)
            from rfg_enum import core
            assert ring.terminal(msg) == core._ttd_degree_poly(degrees, 3)[3]
            initial = ring.from_degrees((degrees,))
            for v in range(3):
                for mandatory in (False, True):
                    actual = ring.lift_bin(initial, n, 1, v, mandatory)
                    expected = {}
                    choices = range(int(mandatory), v + 1)
                    for added in product(choices, repeat=n):
                        weight = 1
                        for j in added:
                            weight *= comb(v, j)
                        lifted = tuple(a + b for a, b in zip(degrees, added))
                        for state, value in ring.from_degrees(
                                (lifted,)).items():
                            expected[state] = expected.get(state, 0) + \
                                weight * value
                    assert actual == ring.clean(expected), (
                        degrees, v, mandatory)
                    checked += 1
            for parts in (1, 2, 3):
                dest = tuple(range(2, parts + 2))
                actual = ring.split_bin(initial, n, 1, dest)
                expected = {}
                for placement in product(dest, repeat=n):
                    bins = tuple(tuple(degree for degree, loc in
                                       zip(degrees, placement) if loc == d)
                                 for d in dest)
                    counts = tuple(map(len, bins))
                    direct = ring.unit
                    for location, ds in zip(dest, bins):
                        for degree in ds:
                            direct = ring.multiply(
                                direct, ring.atom(degree, location))
                    for state, value in direct.items():
                        key = (counts, state)
                        expected[key] = expected.get(key, 0) + value
                assert actual == ring.clean(expected), (degrees, parts)
                checked += 1
    return checked


if __name__ == "__main__":
    from rfg_enum import core
    weights = tuple(core.count_labeled_reducible_strong(a + 1)
                    for a in range(4))
    print("PASS", verify(weights), "three-label local cases")
