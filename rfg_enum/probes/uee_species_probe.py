#!/usr/bin/env python3
"""Refute the naive unlabeled ``SET(SEQ(X*A))`` lift of the UEE EGF.

The labeled EGF has that formal shape, but labeled EGFs do not determine a
species action.  The candidate below gives ``1,1,3,...`` while the exact
Burnside UEE prefix (indexed by the non-root size) gives ``1,1,2,...``.
Keeping this tiny probe prevents the rejected shortcut from being reused.
"""

from __future__ import annotations

import argparse
from fractions import Fraction


def mul(a, b, n):
    out = [Fraction(0) for _ in range(n + 1)]
    for i, x in enumerate(a):
        if not x:
            continue
        for j, y in enumerate(b[:n + 1 - i]):
            out[i + j] += x * y
    return out


def inv_one_minus(c, n):
    out = [Fraction(0) for _ in range(n + 1)]
    out[0] = 1
    for degree in range(1, n + 1):
        out[degree] = sum(c[k] * out[degree - k]
                          for k in range(1, degree + 1))
    return out


def exp_series(s, n):
    assert s[0] == 0
    out = [Fraction(0) for _ in range(n + 1)]
    out[0] = 1
    for degree in range(1, n + 1):
        out[degree] = sum(k * s[k] * out[degree - k]
                          for k in range(1, degree + 1)) / degree
    return out


def uee_species(n):
    a = [Fraction(1)] + [Fraction(0)] * n
    for _ in range(n + 1):
        exponent = [Fraction(0) for _ in range(n + 1)]
        for k in range(1, n + 1):
            c = [Fraction(0) for _ in range(n + 1)]
            for degree, value in enumerate(a):
                target = k * (degree + 1)
                if target <= n:
                    c[target] = value
            seq = mul(c, inv_one_minus(c, n), n)
            for degree in range(n + 1):
                exponent[degree] += seq[degree] / k
        nxt = exp_series(exponent, n)
        if nxt == a:
            break
        a = nxt
    assert all(value.denominator == 1 for value in a)
    return tuple(value.numerator for value in a)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--through", type=int, default=12)
    args = parser.parse_args()
    candidate = uee_species(args.through)
    exact = (1, 1, 2, 4, 9, 26, 78, 267, 957)
    mismatch = next((i for i, (left, right) in enumerate(
        zip(candidate, exact)) if left != right), None)
    print({"candidate": candidate, "exact_prefix": exact,
           "first_mismatch": mismatch})


if __name__ == "__main__":
    main()
