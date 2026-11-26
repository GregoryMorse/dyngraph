"""Exact regression checks for the memory-bounded focus-child split."""
from __future__ import annotations

import argparse
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from rfg_enum import core as C


def _norm(tab):
    return {
        state: (C._ff_poly_add((), mass),
                C._ff_poly_add((), settled),
                tuple(C._ff_poly_add((), p) for p in opens))
        for state, (mass, settled, opens) in tab.items()
    }


def validate(through: int) -> None:
    for n in range(3, through + 1):
        for sigma, J, sing in C._ttd_core_fiber1_optional_tasks(n):
            m = 1 + sigma + sing + J
            whole_rows = dict(
                C._ttd_core_fiber1_optional_signature_rows(m, J, sigma))
            split_rows = {}
            numerator = ()
            for focus_children in range(m):
                rows = C._ttd_core_fiber1_optional_signature_rows_c(
                    m, J, sigma, focus_children)
                for key, value in rows:
                    split_rows[key] = split_rows.get(key, 0) + value
                numerator = C._ff_poly_add(
                    numerator,
                    C._ttd_core_fiber1_optional_stratum_numerator_c(
                        n, sigma, J, sing, focus_children))
            assert split_rows == whole_rows, (n, sigma, J, sing, "rows")
            divisor = C.math.factorial(J)
            split = tuple(value // divisor for value in numerator)
            assert all(value % divisor == 0 for value in numerator)
            whole = C._ttd_core_fiber1_optional_stratum(
                n, sigma, J, sing)
            assert split == whole, (n, sigma, J, sing, "stratum")
        print("outer-ok", n, flush=True)

    for size in range(2, through + 1):
        for em in (0, 1):
            for sigma, J, sing in C._ttd_W_f1q_optional_tasks(size, em):
                whole = C._ttd_W_f1q_optional_stratum(
                    size, em, 1, sigma, J, sing)
                m = 1 + sigma + sing + J
                split = {}
                for focus_children in range(m + 1):
                    part = C._ttd_W_f1q_optional_stratum_c(
                        size, em, 1, sigma, J, sing, focus_children)
                    for state, (mass, settled, opens) in part.items():
                        C._ttd_stat_poly_add(
                            split, state, mass, settled, opens)
                assert _norm(split) == _norm(whole), (
                    size, em, sigma, J, sing, "inner")
        print("inner-ok", size, flush=True)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--through", type=int, default=6)
    args = parser.parse_args()
    validate(args.through)
    print("ALL-OK")


if __name__ == "__main__":
    main()
