"""Exact controls for scalar interpolation of zero-extra inner cells."""
from __future__ import annotations

import os
import sys
import math
import argparse

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from rfg_enum import core as C


def _trim(poly):
    poly = tuple(poly)
    while len(poly) > 1 and poly[-1] == 0:
        poly = poly[:-1]
    return poly


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--roots-only", action="store_true")
    args = parser.parse_args()
    if not args.roots_only:
        checked = 0
        for n in range(3, 7):
            for sigma, J, sing in C._ttd_core_fiber1_optional_tasks(n):
                if J != 1:
                    continue
                m = 1 + sigma + sing + J
                for outer_c in range(m):
                    count = \
                        C._ttd_core_fiber1_optional_signature_count_c_f1qs(
                            n, sigma, J, sing, outer_c)
                    for signature_index in range(count):
                        for inner in \
                                C._ttd_core_fiber1_optional_signature_inner_tasks(
                                    n, sigma, sing):
                            em_c, inner_sigma, inner_J, inner_sing = inner
                            inner_m = 1 + inner_sigma + inner_sing + inner_J
                            for inner_c in range(inner_m + 1):
                                exact = \
                                    C._ttd_core_fiber0_optional_signature_inner_numerator_c_f1qs(
                                        n, sigma, sing, outer_c,
                                        signature_index, em_c, inner_sigma,
                                        inner_J, inner_sing, inner_c,
                                        bounded=True)
                                got = \
                                    C._ttd_core_fiber0_optional_signature_inner_numerator_interp_f1qs(
                                        n, sigma, sing, outer_c,
                                        signature_index, em_c, inner_sigma,
                                        inner_J, inner_sing, inner_c,
                                        bounded=True)
                                assert _trim(got) == _trim(exact), (
                                    n, sigma, sing, outer_c, signature_index,
                                    inner, inner_c, exact, got)
                                checked += 1
        print(f"ALL-OK zero-extra inner scalar cells={checked}")

    roots = 0
    for n in range(3, 6):
        nodes = C._ttd_fiber1_optional_eval_nodes(n - 1)
        for sigma, J, sing in C._ttd_core_fiber1_optional_tasks(n):
            if J != 1:
                continue
            numerator = ()
            m = 1 + sigma + sing + J
            for outer_c in range(m):
                numerator = C._ff_poly_add(
                    numerator,
                    C._ttd_core_fiber0_optional_stratum_numerator_c_f1qs(
                        n, sigma, J, sing, outer_c, bounded=True))
            exact = tuple(value // math.factorial(J)
                          for value in numerator)
            values = tuple(
                C._ttd_core_fiber0_optional_eval_root_f1qs(
                    n, sigma, J, sing, z, bounded=True)
                for z in nodes)
            got = C._ttd_interpolate_integer_polynomial(nodes, values)
            assert _trim(got) == _trim(exact), (
                n, sigma, J, sing, exact, got)
            roots += 1
    print(f"ALL-OK zero-extra scalar roots={roots}")

    child_cases = 0
    for size in range(2, 6):
        for z in (-2, -1, 1, 2):
            got = {1: 0, 2: 0}
            for em_c in (0, 1):
                for sigma, J, sing in C._ttd_W_f1q_optional_tasks(
                        size, em_c):
                    if em_c + sigma + J == 0:
                        continue
                    m = 1 + sigma + sing + J
                    for focus in range(m + 1):
                        part = \
                            C._ttd_child_options_f1qs_optional_eval_mass_many_raw_stratum_bounded(
                                size, (1, 2), z, em_c, sigma, J, sing,
                                focus)
                        for target in got:
                            got[target] += part[target]
            exact = C._ttd_child_options_f1qs_optional_eval_mass_many_bounded(
                size, (1, 2), z)
            assert got == exact, (size, z, exact, got)
            child_cases += 1
    print(f"ALL-OK optional constant cancellation cases={child_cases}")

    aggregate_cases = 0
    for size in range(2, 5):
        for z in (-1, 1):
            for em_c in (0, 1):
                for sigma, J, sing in C._ttd_W_f1q_optional_tasks(
                        size, em_c):
                    expected = {1: 0, 2: 0}
                    m = 1 + sigma + sing + J
                    for focus in range(m + 1):
                        part = \
                            C._ttd_child_options_f1qs_optional_eval_mass_many_raw_stratum_bounded(
                                size, (1, 2), z, em_c, sigma, J, sing,
                                focus)
                        for target in expected:
                            expected[target] += part[target]
                    got = \
                        C._ttd_child_options_f1qs_optional_eval_mass_many_raw_root_stratum_bounded(
                            size, (1, 2), z, em_c, sigma, J, sing)
                    assert got == expected, (
                        size, z, em_c, sigma, J, sing, expected, got)
                    aggregate_cases += 1
    print(f"ALL-OK focus aggregation cases={aggregate_cases}")

    polynomial_cases = 0
    for size in range(2, 6):
        for target in (1, 2):
            for z in (-1, 1):
                expected = C._ttd_child_options_f1qs_optional_eval_bounded(
                    size, 0, target, 0, z)
                got = C._ttd_child_options_f1qs_optional_eval_polynomial(
                    size, 0, target, 0, z)
                assert got == expected, (size, target, z, expected, got)
                polynomial_cases += 1
    print(f"ALL-OK polynomial child evaluation cases={polynomial_cases}")


if __name__ == "__main__":
    main()
