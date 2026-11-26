"""Independent controls for the zero-cone two-extra moment quotient."""

from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from rfg_enum import core
import ffd_colored_message_quotient as focus
import zero_cone_two_label as candidate


def verify():
    started = time.perf_counter()
    for free in range(1, 9):
        derived = candidate.zero_cone_assembly(free)
        indexed = focus.asm_projected(0, free, 0, 0)
        assert derived == indexed, (free, derived, indexed)

    # Width nine has no archived two-extra table.  Its mass and first moment
    # are independently computable by the older one-label sufficient-stat
    # recurrence, and must match all nine newly derived rows.
    derived = candidate.zero_cone_assembly(9)
    one_label = core._ffdp_stat_tree(0, 9, 0, ())
    assert len(derived) == len(one_label) == 9
    for ((d, rin, rd), (_n0, _n1)), (mass, first, _opened) \
            in one_label.items():
        assert rin == rd == 0
        assert derived[(d, 0, 0, 0, 0)][:2] == (mass, first)
    return round(time.perf_counter() - started, 3)


if __name__ == "__main__":
    print("PASS zero-cone two-label widths 1..8 and independent width-9"
          " mass/first moments; seconds", verify())
