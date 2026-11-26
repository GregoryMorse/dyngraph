"""Compare the full SCC-orbit state with its signed/unmarked quotient.

The quotient is an exact sufficient statistic: marked orbit types can never
receive later cross-SCC edges, so only their inclusion-exclusion sign matters.
Run from the repository root with, for example,
``python -B rfg_enum/probes/validate_election_projection.py 10``.
"""

import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import core


def verify(n):
    start = time.monotonic()
    full_states = projected_states = 0
    for p in core._parts(n):
        part = tuple(sorted(p))
        full = core._election_eq_assemble(part)
        projected = core._election_eq_assemble_unmarked(part)
        expected = {}
        for (unmarked, _marked), count in full.items():
            expected[unmarked] = expected.get(unmarked, 0) + count
        expected = {key: value for key, value in expected.items() if value}
        assert projected == expected, (n, part, projected, expected)
        full_states += len(full)
        projected_states += len(projected)
    print("PASS", "n", n, "classes", len(list(core._parts(n))),
          "full_states", full_states, "projected_states", projected_states,
          "seconds", round(time.monotonic() - start, 3), flush=True)


if __name__ == "__main__":
    verify(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
