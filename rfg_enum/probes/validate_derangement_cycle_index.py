"""Independent checks for the one-pass all-valid derangement cycle index.

Usage from repository root:
  python -B rfg_enum/probes/validate_derangement_cycle_index.py 8 --legacy
  python -B rfg_enum/probes/validate_derangement_cycle_index.py 15 --color

The first option compares every fixed class with the old bounded-mask and
palette oracle. The second uses an independent unused twisted-color action.
"""

import sys
import time
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import core


def verify(n, legacy=False, color=False):
    start = time.monotonic()
    ci = core.all_valid_derangement_cycle_index(n)
    expected_mass = core.all_valid_derangement_burnside_total(n)[n]
    assert sum(ci.values(), Fraction(0)) == expected_mass
    print("PASS mass", n, expected_mass,
          round(time.monotonic() - start, 3), flush=True)

    if legacy:
        old = core._election_eq_derangement_sources_legacy(n)
        new = core._election_eq_derangement_sources(n)
        assert new == old
        print("PASS legacy class counts", n,
              round(time.monotonic() - start, 3), flush=True)

    if color:
        action = (2, 3)
        rooted = core.all_valid_rooted_cycle_index(n-1)
        weighted = sum((coeff * core._election_eq_color_weight(part, action)
                        for part, coeff in ci.items()), Fraction(0))
        for rest, coeff in rooted.items():
            if sum(rest) != n-1: continue
            part = tuple(sorted((1,) + rest))
            weighted += (coeff / part.count(1)
                         * core._election_eq_color_weight(part, action))
        direct = core.unlabeled_strong_all_valid_color_action(n, action)[n]
        assert weighted == direct, (n, weighted, direct)
        print("PASS twisted-color action", n, action,
              round(time.monotonic() - start, 3), flush=True)


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    verify(n, "--legacy" in sys.argv, "--color" in sys.argv)
