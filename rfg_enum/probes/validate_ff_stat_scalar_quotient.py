"""Exact cellwise checks for the scalar sufficient-statistic evaluator.

Every comparison clears its transient caches before moving to the next cell.
That makes this probe useful as a correctness oracle without turning the test
suite itself into a retained-table memory benchmark.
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


def _clear_legacy_scalar():
    for function in (
            core._ttd_child_options_f1q_optional_eval_raw,
            core._ttd_child_options_f1q_optional_eval,
            core._ttd_children_f1q_optional_eval,
            core._ttd_W_f1q_optional_eval_stratum,
            core._ttd_W_f1q_optional_eval):
        function.cache_clear()
    core._ff_state.clear()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-order", type=int, default=5)
    parser.add_argument("--nodes", default="-1,0,1")
    args = parser.parse_args()
    nodes = tuple(int(value) for value in args.nodes.split(","))

    tests = 0
    for n in range(2, args.max_order + 1):
        for sigma, children, singletons in \
                core._ttd_core_fiber1_optional_tasks(n):
            for z in nodes:
                exact = core._ttd_core_fiber1_optional_eval_stratum(
                    n, sigma, children, singletons, z, bounded=True)
                _clear_legacy_scalar()
                summary = core._ttd_core_fiber1_optional_eval_stratum_f1qs(
                    n, sigma, children, singletons, z, bounded=True)
                core._ttd_clear_f1qs_optional_eval_caches()
                if exact != summary:
                    raise AssertionError((
                        n, sigma, children, singletons, z,
                        exact, summary))
                tests += 1

    print("ALL-OK scalar sufficient-statistic quotient", f"cells={tests}")


if __name__ == "__main__":
    main()
