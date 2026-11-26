"""Independent histogram/fixed-mark controls for zero-extra mass projection.

Run from the repository root::

    python -B rfg_enum/probes/validate_zero_extra_mass_character.py
    python -B rfg_enum/probes/validate_zero_extra_mass_character.py --full

The fast tier checks local characters and signed counts through core order 5.
The full tier extends the signed comparison to order 6 and checks the
standalone OEIS program through order 7; it can take a few minutes.
"""

import argparse
import math
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from rfg_enum import core
from rfg_enum import valid_header_elections as public


def reference_character(size, em, depth, sigma, J, sing, focus,
                        z, hard, mandatory):
    """Contract the older explicit histogram, independently of the character."""
    rows = core._ttd_W_f1qs_optional_eval_stratum_c(
        size, em, depth, sigma, J, sing, focus, z, 0)
    total = 0
    for (hv, counts), (mass, _settled, _opens) in rows.items():
        term = mass
        for i in range(depth):
            term *= hard[i] ** hv[i] * mandatory[i] ** counts[i]
        total += term
    core._ttd_clear_f1qs_optional_eval_caches()
    return total


def reference_signed(order):
    return sum(
        (-1) ** (s + 1) * math.comb(order, s)
        * core.count_labeled_s_cores(order, s)
        for s in range(2, order + 1))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    cells = 0
    for size in range(2, 6):
        for em in (0, 1):
            for sigma, J, sing in core._ttd_W_f1q_optional_tasks(size, em):
                for focus in range(2 + sigma + sing + J):
                    for z in (-1, 0, 1):
                        for hard, mandatory in (((1,), (1,)),
                                                ((3,), (2,))):
                            key = (size, em, 1, sigma, J, sing, focus,
                                   z, hard, mandatory)
                            got = core._ttd_ffmass_w_stratum(*key)
                            want = reference_character(*key)
                            assert got == want, (key, got, want)
                            cells += 1
    core._ttd_ffmass_clear()

    limit = 6 if args.full else 5
    for order in range(2, limit + 1):
        want = reference_signed(order)
        for implementation in (core, public):
            got = implementation.count_labeled_core_fiber0_optional_signed_eval(
                order)
            assert got == want, (order, implementation.__name__, got, want)
        print(f"core order {order}: signed={want}", flush=True)
    if args.full:
        for order in range(2, 8):
            got = public.valid_header_sequence(
                "labeled_strong_some_valid_header", order)[-1]
            want = core.count_labeled_strong_valid_headers(order, "some")
            assert got == want, (order, got, want)
        print("standalone V_some(2..7) agrees with core", flush=True)
    print(f"ALL-OK mass-character cells={cells}")


if __name__ == "__main__":
    main()
