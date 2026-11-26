"""Compare shape-filtered two-label assembly with the indexed full table."""

from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import ffd_colored_message_quotient as f


def verify(max_width=6):
    started = time.perf_counter()
    tested = 0
    for width in range(max_width + 1):
        for child_count in range(width + 1):
            free = width - child_count
            for embedded in range(1 << child_count):
                for required in range(1 << child_count):
                    for rflag in range(min(free, 1) + 1):
                        key = (child_count, free, embedded, rflag)
                        oracle = {}
                        for (dk, exm, rin, rd, opened), vec in \
                                f.asm_projected(*key).items():
                            if exm & required == required:
                                f.add_scaled(oracle,
                                             (dk, required, rin, rd, opened),
                                             vec)
                        oracle = f.cleaned(oracle)
                        actual = f.asm_eligible_two_label(*key, required)
                        assert actual == oracle, (
                            key, required, len(actual), len(oracle),
                            set(actual) ^ set(oracle))
                        tested += 1
    return tested, round(time.perf_counter() - started, 3)


if __name__ == "__main__":
    print("PASS", *verify(int(sys.argv[1]) if len(sys.argv) > 1 else 6),
          "shape-filtered two-label assembly comparisons")
