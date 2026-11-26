"""Exhaustive small diagnostic for fixed valid headers under automorphisms.

This is not an assumed theorem or a sequence generator.  Every graph is
enumerated within the explicitly reported arc-orbit workload cap.
"""
import argparse
from pathlib import Path
import sys
import time
from collections import Counter


def unrooted_t2(rows, reverse=False):
    """Greedy unpointed T2, used only as a conjecture diagnostic."""
    n = len(rows)
    succ = {v: {w for w in range(n) if w != v and rows[v] >> w & 1}
            for v in range(n)}
    pred = {v: {w for w in range(n) if v in succ[w]} for v in range(n)}
    while len(succ) > 1:
        eligible = [v for v in succ if len(pred[v]) == 1]
        if not eligible:
            break
        v = max(eligible) if reverse else min(eligible)
        p = next(iter(pred[v]))
        succ[p].discard(v)
        for w in succ[v]:
            pred[w].discard(v)
            if w != p:
                succ[p].add(w)
                pred[w].add(p)
        del succ[v]
        del pred[v]
    return len(succ) == 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repository", type=Path,
                        default=Path(__file__).resolve().parents[2])
    parser.add_argument("--nmax", type=int, default=6)
    parser.add_argument("--nmin", type=int, default=2)
    parser.add_argument("--max-orbits", type=int, default=15)
    args = parser.parse_args()
    sys.path.insert(0, str(args.repository))
    from rfg_enum import core
    started = time.perf_counter()
    graphs = positive = counterexamples = 0
    rootless_exceptions = 0
    if not 2 <= args.nmin <= args.nmax or args.max_orbits < 0:
        parser.error("require 2 <= nmin <= nmax and max-orbits >= 0")
    for n in range(args.nmin, args.nmax + 1):
        for raw in core._parts(n):
            part = tuple(sorted(raw))
            if 1 not in part or all(length == 1 for length in part):
                continue
            perm = core._cycle_type_perm(part)
            orbit_masks = tuple(item[0] for item in core._perm_arc_orbits(perm, n))
            if len(orbit_masks) > args.max_orbits:
                print("SKIP", part, "ARC_ORBITS", len(orbit_masks), flush=True)
                continue
            fixed = {v for v in range(n) if perm[v] == v}
            mask = strong = some = no_fixed_header = 0
            histogram = Counter()
            first = None
            for index in range(1 << len(orbit_masks)):
                if index:
                    mask ^= orbit_masks[(index & -index).bit_length() - 1]
                graphs += 1
                rows = core._rows(mask, n)
                if len(core._mask_sccs(rows, n)) != 1:
                    continue
                strong += 1
                valid = {v for v in range(n) if core._mask_reducible(mask, n, v)}
                fixed_count = len(valid & fixed)
                histogram[fixed_count] += 1
                for reverse in (False, True):
                    rootless = unrooted_t2(rows, reverse)
                    if rootless != bool(valid):
                        rootless_exceptions += 1
                        raise AssertionError(("unrooted T2", part, mask,
                                              reverse, valid, rootless))
                if not valid:
                    continue
                some += 1
                positive += 1
                assert {perm[v] for v in valid} == valid, (part, mask, valid)
                if some <= 16:
                    assert all(core._mask_reducible_dom(mask, n, v) == (v in valid)
                               for v in range(n)), (part, mask, valid)
                if valid.isdisjoint(fixed):
                    no_fixed_header += 1
                    counterexamples += 1
                    if first is None:
                        # Check a negative/positive root with the independent
                        # dominator-and-retreating-edge characterization.
                        assert all(core._mask_reducible_dom(mask, n, v) == (v in valid)
                                   for v in range(n)), (part, mask, valid)
                        first = (mask, tuple(sorted(valid)))
            first_moment = sum(k * value for k, value in histogram.items())
            expected_moment = len(fixed) * core._eq_W(core._ms_sub(part, (1,)))
            assert first_moment == expected_moment, (part, first_moment,
                                                     expected_moment)
            print("CLASS", part, "ARC_ORBITS", len(orbit_masks), "STRONG", strong,
                  "SOME", some, "NO_FIXED_VALID_HEADER", no_fixed_header,
                  "FIXED_HEADER_HISTOGRAM", sorted(histogram.items()),
                  "FIRST_MOMENT", first_moment, "FIRST", first, flush=True)
    print("TOTAL", "GRAPHS", graphs, "SOME", positive,
          "COUNTEREXAMPLES", counterexamples,
          "UNROOTED_T2_EXCEPTIONS", rootless_exceptions,
          "SECONDS", round(time.perf_counter() - started, 3), flush=True)


if __name__ == "__main__":
    main()
