"""Key-exact validation of the quotiented refined focus-forest layer."""

from __future__ import annotations

import argparse
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from rfg_enum import core as C


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--through", type=int, default=5)
    parser.add_argument("--top-through", type=int, default=8)
    args = parser.parse_args()
    started = time.time()
    checks = 0
    for k in range(args.through + 1):
        for marked in range(k + 1):
            for children in range(k - marked + 1):
                for hard in range(k - marked - children + 1):
                    want = {}
                    for (d, rd, targets, qhard, degrees), weight in \
                            C._ffd_levelG(k, marked, children, hard).items():
                        key = (d, rd, targets, qhard,
                               C._ffd_fm_stat(degrees))
                        want[key] = want.get(key, 0) + weight
                    got = C._ffd_levelG_f1q(k, marked, children, hard)
                    if got != want:
                        raise AssertionError(
                            (k, marked, children, hard, len(got), len(want))
                        )
                    checks += 1
    top_checks = 0
    inner_checks = 0
    inner_focus_checks = 0
    for n in range(3, args.top_through + 1):
        for s in range(2, n + 1):
            for sigma, J, sing in C._ttd_fiber1q_top_tasks(n, s):
                m = 1 + sigma + sing + J
                want = C._ttd_fiber1q_top_stratum(n, s, sigma, J, sing)
                got = sum(C._ttd_fiber1q_top_stratum_c(
                    n, s, sigma, J, sing, child_count)
                    for child_count in range(m))
                got_bounded = sum(C._ttd_fiber1q_top_stratum_c(
                    n, s, sigma, J, sing, child_count, bounded=True)
                    for child_count in range(m))
                if got != want or got_bounded != want:
                    raise AssertionError(
                        (n, s, sigma, J, sing, got, got_bounded, want)
                    )
                top_checks += 1
                if J == 1:
                    sz_rem = n - 1 - sigma - sing
                    mk_rem = s - 1 - sigma
                    inner = 0
                    for child_count in range(m):
                        for em_c in (0, 1):
                            ownmk = 1 if em_c else 0
                            for inner_sigma in range(
                                    max(0, mk_rem - ownmk) + 1):
                                for inner_J in range(
                                    max(0, mk_rem - ownmk) + 1):
                                    for inner_sing in range(sz_rem):
                                        piece = C._ttd_fiber1q_top1_inner_stratum(
                                            n, s, sigma, sing, child_count,
                                            em_c, inner_sigma, inner_J,
                                            inner_sing)
                                        inner_m = (1 + inner_sigma + inner_J
                                                   + inner_sing)
                                        focused = sum(
                                            C._ttd_fiber1q_top1_inner_stratum(
                                                n, s, sigma, sing,
                                                child_count, em_c,
                                                inner_sigma, inner_J,
                                                inner_sing, focus_children)
                                            for focus_children in
                                            range(inner_m + 1))
                                        if focused != piece:
                                            raise AssertionError(
                                                ("inner_focus", n, s,
                                                 sigma, sing, child_count,
                                                 em_c, inner_sigma, inner_J,
                                                 inner_sing, focused, piece))
                                        inner += piece
                                        inner_focus_checks += 1
                    if inner != want:
                        raise AssertionError(
                            (n, s, sigma, J, sing, inner, want)
                        )
                    inner_checks += 1
    print(f"validated={checks} through={args.through} "
          f"top_strata={top_checks} top_through={args.top_through} "
          f"one_child_strata={inner_checks} "
          f"inner_focus_strata={inner_focus_checks} "
          f"elapsed_seconds={time.time() - started:.6f}")


if __name__ == "__main__":
    main()
