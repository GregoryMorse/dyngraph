"""Candidate weighted unrooted T2 recurrence, with independent controls.

No stored frontier terms are used to compute a count.  This is a research
prototype until the contraction and inverse-forest argument is certified.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, factorial
from pathlib import Path
import sys
import time


def submultisets(weights):
    counts = sorted(Counter(weights).items())
    for multiplicities in product(*(range(c + 1) for _, c in counts)):
        sub = tuple(w for (w, _), c in zip(counts, multiplicities) for _ in range(c))
        factor = 1
        for (_, available), selected in zip(counts, multiplicities):
            factor *= comb(available, selected)
        yield sub, factor


def subtract(weights, sub):
    counts = Counter(weights)
    counts.subtract(sub)
    return tuple(w for w in sorted(counts) for _ in range(counts[w]))


@lru_cache(None)
def block_kernel(weights):
    """Sum rooted parent forests and optional excluded leaf sets."""
    a = len(weights)
    if a == 1:
        return ((weights[0], 1),)
    out = Counter()
    for retained, multiplicity in submultisets(weights):
        if not retained:
            continue
        mass = sum(retained)
        qsum = sum((1 << w) - 1 for w in retained)
        root_sum = sum(((1 << w) - 1) << (mass - w) for w in retained)
        sign = -1 if (a - len(retained)) % 2 else 1
        out[mass] += sign * multiplicity * qsum ** (a - 2) * root_sum
    return tuple(sorted((mass, value) for mass, value in out.items() if value))


@lru_cache(None)
def assemblies(weights):
    if not weights:
        return (((), 1),)
    anchor, rest = weights[0], weights[1:]
    out = Counter()
    for selected, multiplicity in submultisets(rest):
        block = tuple(sorted((anchor,) + selected))
        remainder = subtract(rest, selected)
        for mass, value in block_kernel(block):
            for masses, suffix in assemblies(remainder):
                key = tuple(sorted((mass,) + masses))
                out[key] += multiplicity * value * suffix
    return tuple(sorted((masses, value) for masses, value in out.items() if value))


@lru_cache(None)
def weighted_some(weights):
    n = len(weights)
    if n == 1:
        return 1
    cycle = factorial(n - 1)
    for w in weights:
        cycle *= (1 << w) - 1
    total = cycle if n % 2 else -cycle
    for masses, coefficient in assemblies(weights):
        m = len(masses)
        if m == n:
            assert masses == weights and coefficient == 1
            continue
        sign = -1 if (n - m) % 2 == 0 else 1
        total += sign * coefficient * weighted_some(masses)
    assert total >= 0, (weights, total)
    return total


def brute(weights, core):
    n = len(weights)
    result = 0
    for mask in core._iter_masks(n):
        rows = core._rows(mask, n)
        if len(core._mask_sccs(rows, n)) != 1:
            continue
        if not any(core._mask_reducible_dom(mask, n, root) for root in range(n)):
            continue
        value = 1
        for w, row in zip(weights, rows):
            value *= ((1 << w) - 1) ** bin(row).count("1")
        result += value
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repository", type=Path,
                        default=Path(__file__).resolve().parents[2])
    parser.add_argument("--nmax", type=int, default=12)
    parser.add_argument("--reference-max", type=int, default=6)
    parser.add_argument("--expected-final", type=int)
    args = parser.parse_args()
    sys.path.insert(0, str(args.repository))
    from rfg_enum import core
    started = time.perf_counter()
    checks = 0
    for total in range(1, 9):
        for raw in core._parts(total):
            weights = tuple(sorted(raw))
            if len(weights) > 4:
                continue
            actual = weighted_some(weights)
            expected = brute(weights, core)
            assert actual == expected, (weights, actual, expected)
            checks += 1
    print("PASS_WEIGHTED_DOMINATOR_CONTROLS", checks, flush=True)
    for n in range(1, args.nmax + 1):
        value = weighted_some((1,) * n)
        if n <= args.reference_max:
            expected = core.count_labeled_strong_valid_headers(n, "some")
            assert value == expected, (n, value, expected)
        print("TERM", n, value, "SECONDS", round(time.perf_counter() - started, 3),
              "STATES", weighted_some.cache_info(), flush=True)
    if args.expected_final is not None:
        assert value == args.expected_final, (args.nmax, value, args.expected_final)
    print("ASSEMBLY_STATES", assemblies.cache_info(), "BLOCK_STATES",
          block_kernel.cache_info(), flush=True)


if __name__ == "__main__":
    main()
