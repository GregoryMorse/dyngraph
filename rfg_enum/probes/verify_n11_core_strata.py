"""Independently verify the order-11 zero-extra signed core stratum.

This uses the production mass-character root-stratum engine rather than the
mass-only rooted-tree-orbit quotient.  It contains no stored sequence term.
The 106 strata take about 29 minutes on the reference workstation.

Run from the repository root:
    python -B rfg_enum/probes/verify_n11_core_strata.py
"""

from fractions import Fraction
import os
from pathlib import Path
import sys
import time


sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from rfg_enum import core  # noqa: E402


def verify(n=11):
    tasks = list(core._ttd_core_fiber1_optional_tasks(n))
    total = [0] * n
    print("PID", os.getpid(), "ORDER", n, "STRATA", len(tasks), flush=True)
    start = time.perf_counter()
    for index, task in enumerate(tasks):
        begun = time.perf_counter()
        part = core._ttd_ffpoly_root_stratum(n, *task)
        for degree, coefficient in enumerate(part):
            total[degree] += coefficient
        signed = sum((Fraction((-1) ** degree * n * coefficient,
                               degree + 1)
                      for degree, coefficient in enumerate(part)
                      if degree and coefficient), Fraction(0))
        print("STRATUM", index + 1, len(tasks), task,
              "seconds", round(time.perf_counter() - begun, 3),
              "signed", str(signed),
              "elapsed", round(time.perf_counter() - start, 3), flush=True)
    signed_total = sum((Fraction((-1) ** degree * n * coefficient,
                                 degree + 1)
                        for degree, coefficient in enumerate(total)
                        if degree and coefficient), Fraction(0))
    assert signed_total.denominator == 1, signed_total
    print("INDEPENDENT_SIGNED", n, signed_total.numerator,
          "constant", total[0],
          "seconds", round(time.perf_counter() - start, 3), flush=True)
    return signed_total.numerator, total[0]


if __name__ == "__main__":
    verify(int(sys.argv[1]) if len(sys.argv) > 1 else 11)
