"""Independent controls for the shared zero-extra mass-polynomial grammar.

Run from the repository root::

    python -B rfg_enum/probes/validate_zero_extra_mass_polynomial.py
    python -B rfg_enum/probes/validate_zero_extra_mass_polynomial.py --full
    python -B rfg_enum/probes/validate_zero_extra_mass_polynomial.py --frontier

The quick tier is suitable for routine checks.  The full tier includes the
order-9 fixed-mark coefficient and OEIS-program regressions.  The frontier
tier evaluates order 10 locally and checks its closed endpoints plus one
interior fixed-mark core by an independent recurrence; it takes minutes.
"""

import argparse
import json
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from rfg_enum import core
from rfg_enum import valid_header_elections as public


def expected_coefficients(n):
    return (
        core.count_labeled_flat_strong(n),
        *(comb(n - 1, p) * core.count_labeled_s_cores(n, p + 1)
          for p in range(1, n)),
    )


def signed(poly, n):
    total = 0
    for p, coefficient in enumerate(poly[1:], 1):
        numerator = (-1) ** p * n * coefficient
        quotient, remainder = divmod(numerator, p + 1)
        assert remainder == 0
        total += quotient
    return total


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--frontier", action="store_true")
    args = parser.parse_args()

    largest = 9 if args.full else 8
    for n in range(2, largest + 1):
        got = core.count_labeled_core_fiber0_optional_mass_poly(n)
        expected = expected_coefficients(n)
        assert got == expected, (n, got, expected)
        if n <= 6:
            # Ground-up polynomial grammar rather than only archived tables.
            assert got == core.count_labeled_core_fiber0_optional_f1qs(n)
        print(f"core n={n}: {len(got)} coefficients, signed={signed(got,n)}",
              flush=True)

    with open(ROOT / "rfg_enum" / "sequence_data.json", encoding="utf-8") as f:
        catalogue = json.load(f)["families"]
    known = catalogue["labeled_strong_some_valid_header"]["terms"]
    target = 9 if args.full else 8
    assert public.valid_header_sequence(
        "labeled_strong_some_valid_header", target)[-1] == known[target - 1]
    print(f"standalone V_some({target}) matches catalogue", flush=True)

    if args.frontier:
        n = 10
        got = core.count_labeled_core_fiber0_optional_mass_poly(n)
        assert got[0] == core.count_labeled_flat_strong(n)
        assert got[1] == (n - 1) * core.count_labeled_selfcores(n)
        assert got[-2] == (n - 1) * core.count_labeled_s_cores(n, n - 1)
        assert got[-1] == core.count_all_valid_flat_composition(n)
        print(f"core n=10: endpoints and s=9 agree, signed={signed(got,n)}",
              flush=True)

    print("ALL-OK shared mass polynomial", flush=True)


if __name__ == "__main__":
    main()
