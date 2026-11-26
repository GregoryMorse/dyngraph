"""Measure quotient key collapse on an existing exact return table.

This intentionally builds the legacy table first; it is only a census of
the proposed state, not a faster implementation.
"""

import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from rfg_enum import core
from open_degree_moment_quotient import (
    coverage_lift_message, message_for_bins)


def verify_core_lift():
    checked = 0
    for t in range(4):
        for pass_bins in (((),), ((0,),), ((0, 1),), ((1,), (0,))):
            for mand in ((), (0,), (0, 1)):
                for ah, bh in ((0, 0), (1, 0), (0, 1)):
                    expected = {}
                    for (new_bins, settled), weight in core._ttd_lift(
                            t, pass_bins, bh, ah, mand).items():
                        for tag, value in message_for_bins(
                                new_bins, settled).items():
                            expected[tag] = (
                                expected.get(tag, 0) + weight * value)
                    expected = {k: v for k, v in expected.items() if v}
                    actual = coverage_lift_message(
                        pass_bins, mand, t, ah, bh)
                    assert actual == expected, (
                        t, pass_bins, mand, ah, bh)
                    checked += 1
    print("PASS", checked, "production _ttd_lift projections")


def census(m, J, sigma):
    start = time.perf_counter()
    legacy = core._ffd_M_orbit_table(m, J, sigma)
    elapsed = time.perf_counter() - start
    projected = {}
    for (qh, tg, fm), weight in legacy.items():
        opened = tuple(d for d, rf in fm if rf)
        settled = tuple(d for d, rf in fm if not rf)
        key = (qh, tg, len(opened))
        msg = message_for_bins((opened,), settled)
        target = projected.setdefault(key, {})
        for tag, value in msg.items():
            target[tag] = target.get(tag, 0) + weight * value
    nonzero = {k: {tag: v for tag, v in msg.items() if v}
               for k, msg in projected.items() if any(msg.values())}
    print("m,J,sigma", m, J, sigma, "legacy_rows", len(legacy),
          "projected_rows", len(nonzero), "factor",
          round(len(legacy) / len(nonzero), 2) if nonzero else 0,
          "legacy_seconds", round(elapsed, 3))


if __name__ == "__main__":
    verify_core_lift()
    census(*(int(v) for v in sys.argv[1:4]))
