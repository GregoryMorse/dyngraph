"""Cross-check the sufficient-statistic focus-forest quotient.

The production grammar discards complete free-degree multisets and retains
only the counts and sums of ``3**degree`` consumed by the one-label lift.
This probe compares that path with the legacy exact degree-multiset oracle at
four successively larger interfaces: layer DP, recursive focus levels,
optional tower strata, and complete two-level numerator cells.
"""

from __future__ import annotations

import argparse
import os
import sys


HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from rfg_enum import core


def aggregate_exact(table):
    out = {}
    for (d, exm, rin, rd, degrees), weight in table.items():
        n0 = sum(1 for _degree, shoots_return in degrees
                 if not shoots_return)
        n1 = len(degrees) - n0
        key = (d, exm, rin, rd, n0, n1)
        mass, sum0, sum1 = out.get(key, (0, 0, 0))
        out[key] = (
            mass + weight,
            sum0 + weight * sum(3**degree for degree, shoots_return
                                in degrees if not shoots_return),
            sum1 + weight * sum(3**degree for degree, shoots_return
                                in degrees if shoots_return),
        )
    return {key: value for key, value in out.items() if any(value)}


def aggregate_level(table):
    out = {}
    for (d, rd, targets, hard, stats), weight in table.items():
        n0, sum0, n1, sum1 = stats
        key = (d, rd, targets, hard, n0, n1)
        mass, old0, old1 = out.get(key, (0, 0, 0))
        out[key] = (mass + weight,
                    old0 + weight * sum0,
                    old1 + weight * sum1)
    return {key: value for key, value in out.items() if any(value)}


def trim(poly):
    values = list(poly)
    while len(values) > 1 and values[-1] == 0:
        values.pop()
    return tuple(values)


def normalize_tower(table):
    return {
        key: (trim(mass), trim(settled), tuple(trim(p) for p in opens))
        for key, (mass, settled, opens) in table.items()
    }


def compare(label, expected, actual):
    if expected == actual:
        return
    missing = expected.keys() - actual.keys()
    extra = actual.keys() - expected.keys()
    wrong = {key: (expected[key], actual[key])
             for key in expected.keys() & actual.keys()
             if expected[key] != actual[key]}
    raise AssertionError((label, list(missing)[:3], list(extra)[:3],
                          list(wrong.items())[:3]))


def clear_recursive_caches():
    """Keep the verifier cellwise instead of retaining its whole census."""
    for function in (
            core._ffd_M_orbit_table_f1qs_c,
            core._ffd_R_orbit_table_f1qs_c,
            core._ffd_levelG_f1qs_c,
            core._ffd_levelG_f1qs,
            core._ffd_mapped_slot_f1qs,
            core._ttd_core_fiber1_optional_signature_rows_c_f1qs,
            core._ttd_core_fiber1_optional_signature_numerator_c_f1qs,
            core._ttd_W_f1qs_optional_stratum_c,
            core._ttd_child_options_f1qs_optional,
            core._ttd_children_f1qs_optional,
            core._ttd_child_options_f1q_optional,
            core._ttd_children_f1q_optional,
            core._ttd_W_f1q_optional):
        function.cache_clear()
    core._ffdp_stat_tree.cache_clear()
    core._ffdp_solve_stat_c0.cache_clear()
    core._ff_state.clear()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--base-free-max", type=int, default=4)
    parser.add_argument("--level-max", type=int, default=4)
    parser.add_argument("--tower-max", type=int, default=5)
    parser.add_argument("--numerator-max", type=int, default=6)
    args = parser.parse_args()

    base_tests = 0
    for cones in range(4):
        free_max = (args.base_free_max if cones == 0
                    else min(args.base_free_max, 4))
        for frees in range(free_max + 1):
            for return_flag in (0, 1):
                if frees < return_flag:
                    continue
                for embedded in range(1 << cones):
                    core._ff_state.clear()
                    exact = core._ffdp_solve(
                        cones, frees, embedded, return_flag, refined=True)
                    core._ff_state.clear()
                    summary = core._ffdp_solve(
                        cones, frees, embedded, return_flag,
                        stat_refined=True)
                    compare(("base", cones, frees, embedded, return_flag),
                            aggregate_exact(exact), summary)
                    base_tests += 1

    level_tests = 0
    for width in range(args.level_max + 1):
        for marks in range(width + 1):
            for children in range(width - marks + 1):
                for hard in range(width - marks - children + 1):
                    for child_count in range(width + 1):
                        exact = core._ffd_levelG_f1q_c(
                            width, marks, children, hard, child_count)
                        summary = core._ffd_levelG_f1qs_c(
                            width, marks, children, hard, child_count)
                        compare(("level", width, marks, children, hard,
                                 child_count), aggregate_level(exact), summary)
                        level_tests += 1

    tower_tests = 0
    for size in range(1, args.tower_max + 1):
        for entry_marked in (0, 1):
            for depth in range(3):
                for sigma, children, singletons in \
                        core._ttd_W_f1q_optional_tasks(size, entry_marked):
                    m = 1 + sigma + singletons + children
                    for child_count in range(m + 1):
                        arguments = (size, entry_marked, depth, sigma,
                                     children, singletons, child_count)
                        exact = core._ttd_W_f1q_optional_stratum_c(*arguments)
                        summary = core._ttd_W_f1qs_optional_stratum_c(
                            *arguments)
                        compare(("tower",) + arguments,
                                normalize_tower(exact),
                                normalize_tower(summary))
                        tower_tests += 1
                        clear_recursive_caches()

    numerator_tests = 0
    for n in range(2, args.numerator_max + 1):
        for sigma, children, singletons in \
                core._ttd_core_fiber1_optional_tasks(n):
            if children != 1:
                continue
            m = 2 + sigma + singletons
            for outer_count in range(m):
                row_count = core._ttd_core_fiber1_optional_signature_count_c(
                    n, sigma, children, singletons, outer_count)
                for signature_index in range(row_count):
                    for inner in \
                            core._ttd_core_fiber1_optional_signature_inner_tasks(
                                n, sigma, singletons):
                        em, inner_sigma, inner_children, inner_singletons = inner
                        inner_m = (1 + inner_sigma + inner_singletons
                                   + inner_children)
                        for inner_count in range(inner_m + 1):
                            arguments = (
                                n, sigma, singletons, outer_count,
                                signature_index, em, inner_sigma,
                                inner_children, inner_singletons, inner_count)
                            exact = \
                                core._ttd_core_fiber1_optional_signature_inner_numerator_c(
                                    *arguments)
                            summary = \
                                core._ttd_core_fiber1_optional_signature_inner_numerator_c_f1qs(
                                    *arguments)
                            if trim(exact) != trim(summary):
                                raise AssertionError(
                                    ("numerator", arguments, exact, summary))
                            numerator_tests += 1
                            clear_recursive_caches()

    root_tests = 0
    root_signature_tests = 0
    for n in range(2, args.numerator_max + 1):
        for sigma, children, singletons in \
                core._ttd_core_fiber1_optional_tasks(n):
            if children == 1:
                continue
            m = 1 + sigma + singletons + children
            for child_count in range(m):
                arguments = (
                    n, sigma, children, singletons, child_count)
                exact = \
                    core._ttd_core_fiber1_optional_stratum_numerator_c(
                        *arguments)
                summary = \
                    core._ttd_core_fiber1_optional_stratum_numerator_c_f1qs(
                        *arguments)
                if trim(exact) != trim(summary):
                    raise AssertionError(
                        ("root-numerator", arguments, exact, summary))
                root_tests += 1
                split = ()
                count = \
                    core._ttd_core_fiber1_optional_signature_count_c_f1qs(
                        *arguments)
                for signature_index in range(count):
                    split = core._ff_poly_add(
                        split,
                        core._ttd_core_fiber1_optional_signature_numerator_c_f1qs(
                            *arguments, signature_index))
                if trim(summary) != trim(split):
                    raise AssertionError(
                        ("root-signatures", arguments, summary, split))
                root_signature_tests += count
                clear_recursive_caches()

    print("ALL-OK sufficient-statistic quotient",
          f"base={base_tests}", f"levels={level_tests}",
          f"towers={tower_tests}", f"numerators={numerator_tests}",
          f"roots={root_tests}",
          f"root_signatures={root_signature_tests}")


if __name__ == "__main__":
    main()
