"""Independently compare SCC-orbit assembly to the completed n=8 scan."""

import re
import sys
import math
from pathlib import Path

sys.path.insert(0, str(Path.cwd()))
from rfg_enum import core

data = Path(sys.argv[1]).read_text(encoding="utf-8")
pattern = re.compile(r"^PART ([\d,]+) some=(\d+) every=(\d+) visited=(\d+) orbits=(\d+)", re.M)
rows = {}
for match in pattern.finditer(data):
    part = tuple(sorted(map(int, match[1].split(","))))
    rows[part] = int(match[3])
assert len(rows) == 21, len(rows)
for part, expected in rows.items():
    actual = core._election_eq_fixed(part)
    assert actual == expected, (part, actual, expected)
print("PASS: all 21 n=8 nonidentity Burnside classes match independent scan")
assert core._election_eq_fixed((1,) * 8) == core.count_labeled_election_exact(8, "every")
print("PASS: identity agrees with independent labeled two-color recurrence")
print("n8 simple", core.count_nonisomorphic_by_burnside(8, "every"))
print("n8 loops", core.count_nonisomorphic_by_burnside(8, "every_loops"))

if "--frontier12" in sys.argv[2:]:
    # The recovery uses q=1,2,3 and a two-color swap. q=4 is unused.
    source_sum = sum(
        core._permcount(part) * 4 ** len(part)
        * core._election_eq_source_fixed(tuple(sorted(part)))
        for part in core._parts(12)
    )
    species_sum = (
        core.unlabeled_strong_all_valid_colored_closed(12, 4)[12]
        * math.factorial(12)
    )
    assert source_sum == species_sum, (source_sum, species_sum)
    assert core.count_nonisomorphic_by_burnside(12, "every") == \
        76857206944562435668
    assert core.count_nonisomorphic_by_burnside(12, "every_loops") == \
        314487226164961559919173
    print("PASS: unused fourth-color Burnside equation at n=12")
    print("n12 simple", core.count_nonisomorphic_by_burnside(12, "every"))
    print("n12 loops", core.count_nonisomorphic_by_burnside(12, "every_loops"))


def check_unused_action(n, action):
    source_sum = sum(
        core._permcount(part)
        * core._election_eq_color_weight(part, action)
        * core._election_eq_source_fixed(tuple(sorted(part)))
        for part in core._parts(n)
    )
    species_sum = (
        core.unlabeled_strong_all_valid_color_action(n, action)[n]
        * math.factorial(n)
    )
    assert source_sum == species_sum, (n, action, source_sum, species_sum)
    print("PASS: unused color action", n, action)


if "--frontier13" in sys.argv[2:]:
    check_unused_action(13, (1, 1, 1))
    check_unused_action(13, (1, 1, 1, 1))
    assert core.count_nonisomorphic_by_burnside(13, "every") == \
        330683541721526699491183
    assert core.count_nonisomorphic_by_burnside(13, "every_loops") == \
        2707516294431833177721644490
    print("n13 simple", core.count_nonisomorphic_by_burnside(13, "every"))
    print("n13 loops", core.count_nonisomorphic_by_burnside(13, "every_loops"))


if "--frontier14" in sys.argv[2:]:
    check_unused_action(14, (1, 1, 1, 1, 1))
    check_unused_action(14, (1, 1, 2))
    assert core.count_nonisomorphic_by_burnside(14, "every") == \
        2874274900856282558062061211
    assert core.count_nonisomorphic_by_burnside(14, "every_loops") == \
        47078951198111442434893270139516
    print("n14 simple", core.count_nonisomorphic_by_burnside(14, "every"))
    print("n14 loops", core.count_nonisomorphic_by_burnside(14, "every_loops"))


if "--projection" in sys.argv[2:]:
    for n in range(2, 9):
        expected = sum(
            core._permcount(part)
            * core._election_eq_source_fixed(tuple(sorted(part)))
            for part in core._parts(n) if 1 not in part
        )
        actual = (core.all_valid_derangement_burnside_total(n)[n]
                  * math.factorial(n))
        assert actual == expected, (n, actual, expected)
    print("PASS: p_1=0 block-species projection matches all classes n<=8")
    for n in (13, 17, 19, 23):
        total = (core.all_valid_derangement_burnside_total(n)[n]
                 * math.factorial(n))
        cycle = core._count_fixed_masks(
            n, (n,), [("all_valid", lambda m:
                      core._mask_all_valid_local(m, n))],
            maxedges=2*(n-1))["all_valid"]
        residual = total - core._permcount((n,))*cycle
        assert cycle == n-1 and residual == 0, (n, cycle, residual)
        print("PASS: prime-order derangement residual", n)
