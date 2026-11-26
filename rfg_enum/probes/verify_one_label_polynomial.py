"""Independent controls for the production one-label mark polynomial.

The new compact message semiring is checked coefficient by coefficient
against the older optional-mark tower through order eight.  The older tower
uses degree-multiset states and is algorithmically independent.

Run from the repository root::

    python -B rfg_enum/probes/verify_one_label_polynomial.py
"""

from pathlib import Path
import sys
import time


sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from rfg_enum import core  # noqa: E402


def main(nmax=8):
    for n in range(3, nmax + 1):
        started = time.perf_counter()
        actual = core._f1poly_optional_poly(n)
        expected = core.count_labeled_core_fiber1_optional(n, bounded=True)
        assert actual == expected, (n, actual, expected)
        assert len(actual) <= n - 1, (n, "positive-extra degree", actual)
        generic = core.count_labeled_core_fiber_optional(n, 2)
        assert not generic[-1], (n, "two-extra top coefficient", generic)
        print("PASS", n, "coefficients", len(actual),
              "seconds", round(time.perf_counter() - started, 3),
              flush=True)
        core._f1poly_clear()
    print("ALL-OK one-label polynomial", flush=True)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
