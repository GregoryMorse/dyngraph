"""Compare the zero-extra statistic quotient with the legacy grammar."""

from __future__ import annotations

import argparse
from fractions import Fraction
import os
import sys


HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from rfg_enum import core


def trim(polynomial):
    values = list(polynomial)
    while values and values[-1] == 0:
        values.pop()
    return tuple(values) if values else (0,)


def signed(n, polynomial):
    value = sum(((-1) ** p * Fraction(n * polynomial[p], p + 1)
                 for p in range(1, len(polynomial))), Fraction(0))
    assert value.denominator == 1
    return value.numerator


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-order", type=int, default=6)
    args = parser.parse_args()

    tests = 0
    for n in range(2, args.max_order + 1):
        legacy = core.count_labeled_core_fiber_optional(n, 0)
        quotient = core.count_labeled_core_fiber0_optional_f1qs(
            n, bounded=True)
        if trim(legacy) != trim(quotient):
            raise AssertionError((n, legacy, quotient))
        legacy_signed = core.count_labeled_core_fiber_optional_signed(n, 0)
        if legacy_signed != signed(n, quotient):
            raise AssertionError((n, legacy_signed, signed(n, quotient)))
        tests += 1
        core.clear_ttd_fiber_caches()

    print("ALL-OK zero-extra sufficient-statistic quotient",
          f"orders={tests}")


if __name__ == "__main__":
    main()
