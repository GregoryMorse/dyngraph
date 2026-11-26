"""Compare mass-only focus levels with the independent first-moment levels.

Run from the repository root::

    python -B rfg_enum/probes/verify_zero_extra_mass_level.py

The control covers every M and R focus table through m=7 (406 tables).
"""

from collections import defaultdict
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from rfg_enum import core


def check(mmax=5):
    cells = 0
    began = time.perf_counter()
    for m in range(1, mmax + 1):
        for J in range(m + 1):
            for sigma in range(m + 1):
                old_m = defaultdict(int)
                for child_count in range(m + 1):
                    table = core._ffd_M_orbit_table_f1qs_c(
                        m, J, sigma, child_count)
                    for (qh, tg, _n0, opened), stat in table.items():
                        old_m[(qh, tg, opened)] += stat[0]
                old_m = {key: value for key, value in old_m.items() if value}
                got_m = core._ffmass_M_orbit_table(m, J, sigma)
                assert old_m == got_m, ("M", m, J, sigma,
                                        set(old_m) ^ set(got_m))
                cells += 1
                old_r = defaultdict(int)
                for child_count in range(m):
                    table = core._ffd_R_orbit_table_f1qs_c(
                        m, J, sigma, child_count)
                    for key, stat in table.items():
                        old_r[key] += stat[0]
                old_r = {key: value for key, value in old_r.items() if value}
                got_r = core._ffmass_R_orbit_table(m, J, sigma)
                assert old_r == got_r, ("R", m, J, sigma,
                                        set(old_r) ^ set(got_r))
                cells += 1
        print("m", m, "cells", cells,
              "seconds", round(time.perf_counter() - began, 2), flush=True)
    print("PASS", cells, "focus tables", flush=True)


if __name__ == "__main__":
    check(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
