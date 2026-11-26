"""Research prototype: equivariant inverse-T2 forest contraction.

An orbit is (vertex-cycle length, local payload cycle type).  Initial
payloads are (1,).  No fixed-mask counts are inputs to the recurrence.
"""
from collections import Counter
from functools import lru_cache
from math import factorial, gcd
import argparse
from pathlib import Path
import sys
import time
import json
import importlib

from probe_unrooted_mass_recurrence import submultisets, subtract, weighted_some, block_kernel


def canonical(orbits):
    return tuple(sorted((length, tuple(sorted(payload))) for length, payload in orbits))


def phi(n):
    value, divisor = n, 2
    while divisor * divisor <= n:
        if n % divisor == 0:
            value -= value // divisor
            while n % divisor == 0:
                n //= divisor
        divisor += 1
    if n > 1:
        value -= value // n
    return value


def determinant(matrix):
    """Exact Bareiss elimination; integer quotients are checked."""
    a = [list(row) for row in matrix]
    n = len(a)
    if not n:
        return 1
    previous, sign = 1, 1
    for k in range(n - 1):
        if not a[k][k]:
            pivot_row = next((i for i in range(k + 1, n) if a[i][k]), None)
            if pivot_row is None:
                return 0
            a[k], a[pivot_row] = a[pivot_row], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                numerator = pivot * a[i][j] - a[i][k] * a[k][j]
                a[i][j], remainder = divmod(numerator, previous)
                assert not remainder, (matrix, k, previous, numerator)
            a[i][k] = 0
        previous = pivot
    return sign * a[-1][-1]


def forest_weight(root, retained, excluded):
    vertices = (root,) + retained + excluded
    size = len(vertices)
    allowed_parents = len(retained) + 1
    matrix = [[0] * (size - 1) for _ in range(size - 1)]
    for child in range(1, size):
        target_length = vertices[child][0]
        for parent in range(allowed_parents):
            if child == parent:
                continue
            length, payload = vertices[parent]
            if target_length % length:
                continue
            ratio = target_length // length
            capacity = sum(gcd(part, ratio) for part in payload)
            weight = length * ((1 << capacity) - 1)
            matrix[child - 1][child - 1] += weight
            if parent:
                matrix[child - 1][parent - 1] -= weight
    value = determinant(matrix)
    assert value >= 0, (root, retained, excluded, value)
    return value


@lru_cache(None)
def orbit_block_kernel(orbits):
    if len(orbits) == 1:
        return ((orbits[0], 1),)
    if all(length == 1 and all(p == 1 for p in gamma) for length, gamma in orbits):
        masses = tuple(sorted(len(gamma) for _, gamma in orbits))
        return tuple(((1, (1,) * mass), value) for mass, value in block_kernel(masses))
    out = Counter()
    for root, root_choices in Counter(orbits).items():
        length, payload = root
        if any(part % length for part, _ in orbits):
            continue
        rest = subtract(orbits, (root,))
        for retained, multiplicity in submultisets(rest):
            excluded = subtract(rest, retained)
            trees = forest_weight(root, retained, excluded)
            if not trees:
                continue
            new_payload = list(payload)
            for part, gamma in retained:
                new_payload.extend((part // length) * g for g in gamma)
            new_orbit = (length, tuple(sorted(new_payload)))
            returns = 1 << sum(len(gamma) for _, gamma in retained)
            sign = -1 if len(excluded) % 2 else 1
            out[new_orbit] += sign * root_choices * multiplicity * trees * returns
    return tuple(sorted((orbit, value) for orbit, value in out.items() if value))


@lru_cache(None)
def orbit_assemblies(orbits):
    if not orbits:
        return (((), 1),)
    anchor, rest = orbits[0], orbits[1:]
    out = Counter()
    for selected, multiplicity in submultisets(rest):
        block = tuple(sorted((anchor,) + selected))
        for orbit, value in orbit_block_kernel(block):
            for suffix, coefficient in orbit_assemblies(subtract(rest, selected)):
                state = tuple(sorted((orbit,) + suffix))
                # The ascending anchor forces every prefix root to be fixed
                # whenever this suffix is all-fixed.  All its future targets
                # have length one, so only payload cycle counts can be read.
                if all(length == 1 for length, _ in state):
                    state = tuple(sorted((1, (1,) * len(gamma)) for _, gamma in state))
                out[state] += multiplicity * value * coefficient
    return tuple(sorted((state, value) for state, value in out.items() if value))


@lru_cache(None)
def fixed_some(orbits):
    if all(length == 1 for length, _ in orbits):
        return weighted_some(tuple(sorted(len(payload) for _, payload in orbits)))
    k = len(orbits)
    lengths = {length for length, _ in orbits}
    cycle = 0
    if len(lengths) == 1:
        length = orbits[0][0]
        cycle = phi(length) * factorial(k - 1) * length ** (k - 1)
        for _, payload in orbits:
            cycle *= (1 << len(payload)) - 1
    total = cycle if k % 2 else -cycle
    for state, coefficient in orbit_assemblies(orbits):
        m = len(state)
        if m == k:
            assert state == orbits and coefficient == 1
            continue
        sign = -1 if (k - m) % 2 == 0 else 1
        total += sign * coefficient * fixed_some(state)
    assert total >= 0, (orbits, total)
    return total


def initial(part):
    return tuple((length, (1,)) for length in sorted(part))


def brute(part, core):
    n = sum(part)
    perm = core._cycle_type_perm(part)
    orbit_masks = tuple(item[0] for item in core._perm_arc_orbits(perm, n))
    result, mask = 0, 0
    for index in range(1 << len(orbit_masks)):
        if index:
            mask ^= orbit_masks[(index & -index).bit_length() - 1]
        rows = core._rows(mask, n)
        if len(core._mask_sccs(rows, n)) != 1:
            continue
        if any(core._mask_reducible(mask, n, root) for root in range(n)):
            result += 1
    return result


def weighted_brute(orbits, core):
    part = tuple(length for length, _ in orbits)
    n = sum(part)
    perm = core._cycle_type_perm(part)
    arc_orbits = core._perm_arc_orbits(perm, n)
    vertex_orbit = []
    for index, (length, _) in enumerate(orbits):
        vertex_orbit.extend([index] * length)
    masks, capacities = [], []
    for mask, *_ in arc_orbits:
        bit = (mask & -mask).bit_length() - 1
        # core masks store rows in contiguous n-bit blocks.
        source, target = divmod(bit, n)
        si, ti = vertex_orbit[source], vertex_orbit[target]
        length, payload = orbits[si]
        ratio = orbits[ti][0] // gcd(length, orbits[ti][0])
        capacity = sum(gcd(p, ratio) for p in payload)
        masks.append(mask)
        capacities.append((1 << capacity) - 1)
    result = 0
    for subset in range(1 << len(masks)):
        mask, weight = 0, 1
        for i, orbit_mask in enumerate(masks):
            if subset >> i & 1:
                mask |= orbit_mask
                weight *= capacities[i]
        rows = core._rows(mask, n)
        if len(core._mask_sccs(rows, n)) == 1 and any(
                core._mask_reducible_dom(mask, n, root) for root in range(n)):
            result += weight
    return result


def election_functions(core):
    @lru_cache(None)
    def blocks(V):
        if not V:
            return {(): -1}
        L, Vp = V[-1], V[:-1]
        out = Counter()
        for length in range(1, L + 1):
            if L % length:
                continue
            divisible = tuple(v for v in Vp if v % length == 0)
            for U in core._ms_subs(divisible):
                gamma = tuple(sorted((L // length,) + tuple(u // length for u in U)))
                ordinary = core._eq_content(length, gamma)
                source = length ** (len(gamma) - 1) * fixed_some(initial(gamma))
                marked = source - ordinary
                if not ordinary and not marked:
                    continue
                choice = core._ms_choice(Vp, U)
                for Ku, value in blocks(core._ms_sub(Vp, U)).items():
                    if ordinary:
                        out[tuple(sorted(Ku + (length,)))] -= choice * ordinary * value
                    if marked:
                        out[Ku] -= choice * marked * value
        return {key: value for key, value in out.items() if value}

    @lru_cache(None)
    def assemble(V):
        if not V:
            return {(): 1}
        out = Counter()
        for P in core._ms_subs(V):
            if not P:
                continue
            R, choice = core._ms_sub(V, P), core._ms_choice(V, P)
            for Kpu, b in blocks(P).items():
                for Kru, d in assemble(R).items():
                    key = tuple(sorted(Kpu + Kru))
                    out[key] += choice * b * d * (1 << core._ms_kappa(P, Kru))
        return {key: value for key, value in out.items() if value}

    def unlabeled(n, loops=False):
        total = 0
        for part in core._parts(n):
            part = tuple(sorted(part))
            fixed = sum(assemble(part).values())
            assert fixed >= 0, (part, fixed)
            total += core._permcount(part) * (fixed << (len(part) if loops else 0))
        quotient, remainder = divmod(total, factorial(n))
        assert not remainder, (n, total)
        return quotient

    return unlabeled


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repository", type=Path,
                        default=Path(__file__).resolve().parents[2])
    parser.add_argument("--nmax", type=int, default=6)
    parser.add_argument("--max-orbits", type=int, default=16)
    parser.add_argument("--election-max", type=int, default=0)
    parser.add_argument("--catalog", type=Path)
    parser.add_argument("--core-module", default="rfg_enum.core")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    sys.path.insert(0, str(args.repository))
    core = importlib.import_module(args.core_module)
    started = time.perf_counter()
    checks = 0
    for orbits in (
            ((1, (2,)), (2, (1,))),
            ((1, (1, 2)), (2, (1, 1))),
            ((1, (1,)), (1, (2,)), (2, (1,))),
            ((2, (1, 2)), (2, (1,))),
            ((1, (1, 1)), (3, (1, 2))),
            ((1, (2,)), (1, (1, 1)), (1, (1, 2))),
    ):
        orbits = canonical(orbits)
        actual = fixed_some(orbits)
        expected = weighted_brute(orbits, core)
        assert actual == expected, (orbits, actual, expected)
        print("PASS_DECORATED", orbits, actual, flush=True)
    for n in range(1, args.nmax + 1):
        for raw in core._parts(n):
            part = tuple(sorted(raw))
            arc_orbits = len(core._perm_arc_orbits(core._cycle_type_perm(part), n))
            if arc_orbits > args.max_orbits:
                print("SKIP", part, "ARC_ORBITS", arc_orbits, flush=True)
                continue
            value = fixed_some(initial(part))
            expected = brute(part, core)
            assert value == expected, (part, value, expected)
            checks += 1
            print("PASS", part, value, "SECONDS", round(time.perf_counter() - started, 3),
                  flush=True)
    print("CHECKS", checks, "STATES", fixed_some.cache_info(), flush=True)
    if args.election_max:
        known = (json.loads(args.catalog.read_text(encoding="utf-8"))["families"]
                 if args.catalog else {})
        unlabeled = election_functions(core)
        results = {
            "unlabeled_reducible_digraphs_some": [],
            "unlabeled_reducible_digraphs_some_loops": [],
            "labeled_strong_some_valid_header": [],
        }
        for n in range(1, args.election_max + 1):
            results["labeled_strong_some_valid_header"].append(weighted_some((1,) * n))
            for loops, family in (
                    (False, "unlabeled_reducible_digraphs_some"),
                    (True, "unlabeled_reducible_digraphs_some_loops")):
                value = unlabeled(n, loops)
                if family in known and n <= len(known[family]["terms"]):
                    expected = known[family]["terms"][n - 1]
                    assert value == expected, (family, n, value, expected)
                print("ELECTION", family, n, value, "SECONDS",
                      round(time.perf_counter() - started, 3), flush=True)
                results[family].append(value)
        for family, terms in results.items():
            print("DATA_CHARS", family, len(", ".join(map(str, terms))), flush=True)
        if args.output:
            args.output.write_text(json.dumps({"families": results}, indent=2) + "\n",
                                   encoding="utf-8")


if __name__ == "__main__":
    main()
