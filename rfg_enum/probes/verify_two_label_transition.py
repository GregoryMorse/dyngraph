"""Verify the second-moment transfer needed by a two-extra focus quotient.

All vertices in one input category have the same future choices, although
their accumulated degrees may differ.  Their entire contribution to two
labeled extras is determined by mass, the first sums of 3**d and 7**d,
and the ordered distinct-pair sum of 3**(d_i+d_j).  This file checks the
closed transfer coefficients against explicit edge-choice assignments.
"""

from collections import defaultdict
from itertools import product
from math import factorial


def multinomial(counts):
    if any(x < 0 for x in counts):
        return 0
    value = factorial(sum(counts))
    for x in counts:
        value //= factorial(x)
    return value


def decremented(counts, *positions):
    result = list(counts)
    for position in positions:
        result[position] -= 1
    return tuple(result)


def transfer(m, cells):
    """Return occupancy-indexed mass and marked-vertex transfer tensors.

    ``cells[j]`` is a tuple of possible degree increments for output class j.
    Repeated increments encode distinct edge subsets with the same increment.
    The coefficient for each first/pair moment is the count of choices for
    all *unmarked* vertices times the increment weight of the marked ones.
    """
    q = len(cells)
    a = tuple(len(choices) for choices in cells)
    b3 = tuple(sum(3 ** delta for delta in choices) for choices in cells)
    b7 = tuple(sum(7 ** delta for delta in choices) for choices in cells)
    out = {}
    for occupancy in product(range(m + 1), repeat=q):
        if sum(occupancy) != m:
            continue

        def unmarked(counts):
            ways = multinomial(counts)
            for size, choices in zip(counts, a):
                ways *= choices ** size
            return ways

        mass = unmarked(occupancy)
        first3 = tuple(b3[j] * unmarked(decremented(occupancy, j))
                       for j in range(q))
        first7 = tuple(b7[j] * unmarked(decremented(occupancy, j))
                       for j in range(q))
        pair33 = tuple(tuple(
            b3[j] * b3[k]
            * unmarked(decremented(occupancy, j, k))
            for k in range(q)) for j in range(q))
        out[occupancy] = mass, first3, first7, pair33
    return out


def explicit(degrees, cells):
    m, q = len(degrees), len(cells)
    options = [(j, delta) for j, choices in enumerate(cells)
               for delta in choices]
    out = defaultdict(lambda: [0, [0] * q, [0] * q,
                               [[0] * q for _ in range(q)]])
    for assignment in product(options, repeat=m):
        occupancy = tuple(sum(j == k for j, _delta in assignment)
                          for k in range(q))
        mass, first3, first7, pair33 = out[occupancy]
        mass += 1
        for i, (j, delta) in enumerate(assignment):
            weight3 = 3 ** (degrees[i] + delta)
            first3[j] += weight3
            first7[j] += 7 ** (degrees[i] + delta)
            for h, (k, delta2) in enumerate(assignment):
                if i != h:
                    pair33[j][k] += weight3 * 3 ** (degrees[h] + delta2)
        out[occupancy][0] = mass
    return out


def verify():
    tested = 0
    cell_families = (
        ((0,), (1,)),
        ((0, 1), (2,)),
        ((0, 1), (1, 1), (2,)),
        ((0, 1, 2), (0,), (1, 2)),
    )
    for cells in cell_families:
        for m in range(5):
            for degrees in product(range(3), repeat=m):
                p3 = sum(3 ** d for d in degrees)
                p7 = sum(7 ** d for d in degrees)
                ordered33 = sum(3 ** (degrees[i] + degrees[j])
                                for i in range(m) for j in range(m)
                                if i != j)
                direct = explicit(degrees, cells)
                for occupancy, (mass, t3, t7, t33) in \
                        transfer(m, cells).items():
                    expected = direct[occupancy]
                    assert mass == expected[0], (cells, degrees, occupancy)
                    assert [p3 * x for x in t3] == expected[1], \
                        (cells, degrees, occupancy, "first3")
                    assert [p7 * x for x in t7] == expected[2], \
                        (cells, degrees, occupancy, "first7")
                    assert [[ordered33 * x for x in row] for row in t33] \
                        == expected[3], (cells, degrees, occupancy, "pair")
                tested += 1
    return tested


if __name__ == "__main__":
    print("PASS", verify(), "second-moment transfer controls")
