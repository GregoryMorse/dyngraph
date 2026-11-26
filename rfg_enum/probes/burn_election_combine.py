"""Combine ``burn_election_scan`` class counts into four Burnside terms."""

import math
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from rfg_enum.core import _permcount, count_labeled_election_exact


def main() -> None:
    n = int(sys.argv[1])
    classes = []
    done = False
    pattern = re.compile(
        r"PART ([\d,]+) some=(\d+) every=(\d+) visited=(\d+) "
        r"orbits=(\d+)")
    with open(sys.argv[2], encoding="utf-8") as stream:
        for line in stream:
            match = pattern.match(line)
            if match:
                part = tuple(int(x) for x in match.group(1).split(","))
                classes.append((part, int(match.group(2)), int(match.group(3))))
            if line.startswith("SCAN-DONE"):
                done = True
    expected = sum(1 for _ in partitions(n)) - 1
    assert done, "scan incomplete"
    assert len(classes) == expected, (len(classes), expected)
    for family, index in (("some", 1), ("every", 2)):
        identity = count_labeled_election_exact(n, family)
        for loops in (False, True):
            total = identity << (n if loops else 0)
            for row in classes:
                fixed = row[index] << (len(row[0]) if loops else 0)
                total += _permcount(row[0]) * fixed
            value, remainder = divmod(total, math.factorial(n))
            assert remainder == 0, (family, loops, total)
            suffix = "_loops" if loops else ""
            print(f"unlabeled {family}{suffix}({n}) = {value}")
    print("COMBINE-DONE")


def partitions(n: int, maximum: int | None = None):
    maximum = n if maximum is None else maximum
    if n == 0:
        yield ()
        return
    for part in range(min(n, maximum), 0, -1):
        for rest in partitions(n - part, part):
            yield (part,) + rest


if __name__ == "__main__":
    main()
