"""Exhaustive small-mask check for the shape-filtered one-label assembly."""

from collections import defaultdict
from pathlib import Path
import sys
import time

STAGE = Path(__file__).resolve().parent
REPO = STAGE.parents[1]
sys.path[:0] = [str(STAGE), str(REPO),
                str(REPO / "rfg_enum" / "probes")]

import ffd_colored_message_quotient as candidate


started = time.perf_counter()
tested = 0
for width in range(6):
    for child_count in range(width + 1):
        free = width - child_count
        for embedded in range(1 << child_count):
            for required in range(1 << child_count):
                for rflag in range(min(free, 1) + 1):
                    key = (child_count, free, embedded, rflag)
                    oracle = defaultdict(lambda: (0, 0, 0))
                    for (dk, exm, rin, rd, opened), vec in \
                            candidate.asm_projected(*key).items():
                        if exm & required != required:
                            continue
                        okey = (dk, rin, rd, opened)
                        old = oracle[okey]
                        oracle[okey] = tuple(
                            old[i] + vec[i] for i in range(3))
                    oracle = {k: v for k, v in oracle.items() if any(v)}
                    actual = {
                        (dk, rin, rd, opened): vec[:3]
                        for (dk, exm, rin, rd, opened), vec
                        in candidate.asm_eligible_one_label(
                            *key, required).items()}
                    assert actual == oracle, (
                        key, required, len(actual), len(oracle),
                        set(actual) ^ set(oracle))
                    tested += 1
print("PASS", tested, "all-mask comparisons; seconds",
      round(time.perf_counter() - started, 3))
