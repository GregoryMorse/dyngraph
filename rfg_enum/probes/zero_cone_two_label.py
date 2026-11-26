"""Exact second-moment quotient for zero-cone, zero-return assembly tables.

The four free populations are previous/old times zero/positive degree.  For
two labeled extras, a state's complete degree information is its mass, four
first moments of 3**d, four first moments of 7**d, and sixteen ordered pair
moments of 3**d on distinct vertices.  Every edge-choice transition acts
linearly on those 25 coordinates.  No degree list is constructed.
"""

from functools import lru_cache
from itertools import product
from math import comb, factorial


ZERO = (0, (0,) * 4, (0,) * 4, (0,) * 16)


def _mulnom(counts):
    if any(value < 0 for value in counts):
        return 0
    number = factorial(sum(counts))
    for value in counts:
        number //= factorial(value)
    return number


def _marked_coefficient(counts, cells, selected, base):
    remaining = list(counts)
    for position in selected:
        remaining[position] -= 1
    if any(value < 0 for value in remaining):
        return 0
    value = _mulnom(remaining)
    for index, count in enumerate(remaining):
        value *= cells[index][0] ** count
    for position in selected:
        value *= cells[position][base]
    return value


@lru_cache(None)
def _class_transitions(count, targets, initially_zero):
    if initially_zero:
        cells = ((1, 1, 1),
                 ((1 << targets) - 1, 4 ** targets - 1,
                  8 ** targets - 1))
    else:
        cells = ((0, 0, 0),
                 (1 << targets, 4 ** targets, 8 ** targets))
    result = []
    for nzero in range(count + 1):
        counts = (nzero, count - nzero)
        mass = _marked_coefficient(counts, cells, (), 0)
        if mass == 0:
            continue
        one3 = tuple(_marked_coefficient(counts, cells, (j,), 1)
                     for j in range(2))
        one7 = tuple(_marked_coefficient(counts, cells, (j,), 2)
                     for j in range(2))
        pair = tuple(_marked_coefficient(counts, cells, (j, k), 1)
                     for j in range(2) for k in range(2))
        result.append((counts, mass, one3, one7, pair))
    return tuple(result)


def _add(out, key, message, scale=1):
    old = out.get(key, ZERO)
    out[key] = tuple(
        old[i] + scale * message[i] if i == 0 else
        tuple(x + scale * y for x, y in zip(old[i], message[i]))
        for i in range(4))


def _fresh(count, mass):
    one = (mass * count, 0, 0, 0)
    pair = [0] * 16
    pair[0] = mass * count * (count - 1)
    return mass, one, one, tuple(pair)


def _product_except(factors, *excluded):
    result = 1
    for index, factor in enumerate(factors):
        if index not in excluded:
            result *= factor
    return result


def _advance(message, options, fresh):
    """Apply four independent population transitions and create a new layer."""
    mass, p3, p7, pair = message
    factors = tuple(option[1] for option in options)
    output_mass = mass * _product_except(factors)
    out3 = [0, 0]
    out7 = [0, 0]
    outpair = [[0, 0], [0, 0]]
    for g, (_counts, _factor, t3, t7, tpair) in enumerate(options):
        other = _product_except(factors, g)
        for h in range(2):
            out3[h] += p3[g] * t3[h] * other
            out7[h] += p7[g] * t7[h] * other
            for k in range(2):
                outpair[h][k] += pair[4 * g + g] * \
                    tpair[2 * h + k] * other
    for g, j in product(range(4), repeat=2):
        if g == j:
            continue
        other = _product_except(factors, g, j)
        for h, k in product(range(2), repeat=2):
            outpair[h][k] += pair[4 * g + j] * options[g][2][h] \
                * options[j][2][k] * other
    counts = (sum(option[0][0] for option in options),
              sum(option[0][1] for option in options))
    new3 = [output_mass * fresh, 0, out3[0], out3[1]]
    new7 = [output_mass * fresh, 0, out7[0], out7[1]]
    newpair = [0] * 16
    newpair[0] = output_mass * fresh * (fresh - 1)
    for h in range(2):
        pos = h + 2
        newpair[pos] = fresh * out3[h]
        newpair[4 * pos] = fresh * out3[h]
        for k in range(2):
            newpair[4 * pos + k + 2] = outpair[h][k]
    return counts, (output_mass, tuple(new3), tuple(new7),
                    tuple(newpair))


def _terminal(message, counts):
    """Add mandatory escape edges for zero degrees and optional for positive."""
    mass, p3, p7, pair = message
    factors = tuple(1 if i % 2 == 0 else 2 for i in range(4))
    t3 = tuple(3 if i % 2 == 0 else 4 for i in range(4))
    t7 = tuple(7 if i % 2 == 0 else 8 for i in range(4))

    def others(*selected):
        left = list(counts)
        for i in selected:
            left[i] -= 1
        if any(value < 0 for value in left):
            return 0
        result = 1
        for count, factor in zip(left, factors):
            result *= factor ** count
        return result

    total_mass = mass * others()
    total3 = sum(p3[i] * t3[i] * others(i)
                 for i in range(4))
    total7 = sum(p7[i] * t7[i] * others(i)
                 for i in range(4))
    totalpair = sum(
        pair[4 * i + j] * t3[i] * t3[j]
        * others(i, j)
        for i, j in product(range(4), repeat=2))
    return total_mass, total3, 15 * total7 + totalpair


def zero_cone_assembly(free):
    """Return packed assembly rows keyed like ``asm_projected(0,free,0,0)``."""
    if free < 0:
        raise ValueError(free)
    if free == 0:
        return {(0, 0, 0, 0, 0): (1, 0, 0, 0, 0, 0, 0)}
    states = {}
    for first in range(1, free + 1):
        scale = comb(free, first)
        states[(first, 0, 0, 0, free - first, first)] = \
            _fresh(first, scale)
    result = {}
    while states:
        nxt = {}
        for state, message in states.items():
            prev0, prev1, old0, old1, unplaced, d = state
            counts = (prev0, prev1, old0, old1)
            if unplaced == 0:
                total_mass, total3, total2 = _terminal(message, counts)
                key = (d, 0, 0, 0, 0)
                old = result.get(key, (0, 0, 0))
                result[key] = (old[0] + total_mass,
                               old[1] + total3, old[2] + total2)
                continue
            for fresh in range(1, unplaced + 1):
                for u0 in range(fresh + 1):
                    for u1 in range(fresh - u0 + 1):
                        for p0 in range(fresh - u0 - u1 + 1):
                            p1 = fresh - u0 - u1 - p0
                            cell = (u0, u1, p0, p1)
                            scale = comb(unplaced, fresh) \
                                * _mulnom(cell) * (-1) ** (p0 + p1)
                            tu = u0 + u1
                            told = tu + p0 + p1
                            families = tuple(_class_transitions(
                                counts[i], tu if i < 2 else told,
                                i % 2 == 0) for i in range(4))
                            for options in product(*families):
                                (next0, next1), new_message = _advance(
                                    message, options, fresh)
                                key = (fresh, 0, next0, next1,
                                       unplaced - fresh, d + u1 + p1)
                                _add(nxt, key, new_message, scale)
        states = {key: value for key, value in nxt.items()
                  if any(value[0:1]) or any(value[1]) or any(value[2])
                  or any(value[3])}
    return {key: (mass, first3, 0, two, 0, 0, 0)
            for key, (mass, first3, two) in result.items()
            if mass or first3 or two}
