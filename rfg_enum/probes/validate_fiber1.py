"""Validate the one-extra-label sufficient-statistic tower recurrence."""

from __future__ import annotations

import argparse
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from rfg_enum import core as C


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--through", type=int, default=9)
    parser.add_argument("--extra-through", type=int, default=1)
    args = parser.parse_args()

    checks = 0
    for n in range(3, args.through + 1):
        for s in range(2, n + 1):
            degree_table = C.count_labeled_s_core_degrees(n, s)
            for extra in range(args.extra_through + 1):
                got = C.count_labeled_s_core_fiber(n, s, extra)
                want = sum(
                    count * C.core_fiber(list(degrees), extra)
                    for degrees, count in degree_table.items()
                )
                if got != want:
                    raise AssertionError((n, s, extra, got, want))
                if extra == 1:
                    got1 = C.count_labeled_s_core_fiber1(n, s)
                    if got1 != got:
                        raise AssertionError((n, s, "fiber1", got1, got))
                    gotq = C.count_labeled_s_core_fiber1_quotient(n, s)
                    if gotq != got:
                        raise AssertionError(
                            (n, s, "fiber1_complete_quotient", gotq, got)
                        )
                checks += 1
                print(
                    f"n={n} s={s} extra={extra} value={got}",
                    flush=True,
                )
    print(f"validated={checks}")


if __name__ == "__main__":
    main()
