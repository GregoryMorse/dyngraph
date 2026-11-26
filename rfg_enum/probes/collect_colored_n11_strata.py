"""Recompute a range of colored core-order strata, without constants.

The default is the core-order 2..9 part of V_some(11); a larger order and
maximum core order may be supplied explicitly.  The top one-extra and
zero-extra strata require separate methods.  This is a provenance/cross-check
aid, not a sequence table.
"""

from math import comb
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from rfg_enum import core
import fiber2_colored_tower as fiber2
from fiber_colored_tower_generic import Tower


def signed(c, extra):
    if c <= 5:
        return sum((-1) ** (s + 1) * comb(c, s)
                   * core.count_labeled_s_core_fiber(c, s, extra)
                   for s in range(2, c + 1))
    # Every positive-extra fiber needs one unmarked attachment vertex, so its
    # optional-mark polynomial has degree at most c-2.
    nodes = core._ttd_fiber1_optional_eval_nodes(c - 2)
    if extra == 2:
        fiber2.DIRECT_FOCUS = True
        values = {}
        for z in nodes:
            values[z] = fiber2.evaluate(c, z)
            # Only the scalar evaluations are needed for interpolation.  The
            # tower itself is node-specific, so retaining it would make live
            # memory grow linearly with the number of completed nodes.
            fiber2.clear_evaluation_caches()
    else:
        tower = Tower(extra)
        values = {z: tower.evaluate(c, z) for z in nodes}
    return core.count_labeled_core_fiber_optional_signed_eval(
        c, extra, evaluations=values)


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 11
    max_core = int(sys.argv[2]) if len(sys.argv) > 2 else 9
    if not 2 <= max_core <= n - 2:
        raise ValueError((n, max_core))
    started = time.perf_counter()
    total = 0
    for c in range(2, max_core + 1):
        extra = n - c
        value = signed(c, extra)
        contribution = comb(n, c) * value
        total += contribution
        print("core", c, "extra", extra, "signed", value,
              "weighted", contribution, flush=True)
    print("partial n", n, "c=2..", max_core, total, "seconds",
          round(time.perf_counter() - started, 3), flush=True)
    print("remaining core orders:", tuple(range(max_core + 1, n + 1)))
