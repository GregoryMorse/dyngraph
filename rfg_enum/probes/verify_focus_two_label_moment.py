"""Compare the second-moment focus DP with the degree-refined oracle."""

from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from rfg_enum import core as c
from open_degree_packed import asm_atom
import focus_two_label_moment as candidate


def verify(max_cones=2, max_free=4):
    started = time.perf_counter()
    tested = 0
    for cones in range(max_cones + 1):
        shapes = c._ff_rooted_tree_shapes(cones + 1) if cones else (None,)
        for shape in shapes:
            if cones:
                targets, _profile = c._ff_shape_focus_data(shape)
                fpred = [0] * cones
                for i, target in enumerate(targets):
                    if target >= 0:
                        fpred[target] |= 1 << i
                fpred = tuple(fpred)
            else:
                fpred = ()
            for free in range(max_free + 1):
                for rflag in range(min(free, 1) + 1):
                    exact = c._FFDP(cones, free, rflag, refined=True)._dp(
                        fpred)
                    oracle = {}
                    for ((d, rin, rd), degrees), weight in exact.items():
                        n1 = sum(shoots for _degree, shoots in degrees)
                        key = ((d, rin, rd), (len(degrees) - n1, n1))
                        vec = asm_atom(degrees)
                        old = oracle.get(key, (0,) * 7)
                        oracle[key] = tuple(old[i] + weight * vec[i]
                                            for i in range(7))
                    oracle = {key: value for key, value in oracle.items()
                              if any(value)}
                    actual = candidate.tree(cones, free, rflag, fpred)
                    assert actual == oracle, (
                        cones, free, rflag, fpred,
                        set(actual) ^ set(oracle),
                        [(key, actual.get(key), oracle.get(key))
                         for key in set(actual) & set(oracle)
                         if actual[key] != oracle[key]][:1])
                    tested += 1
    return tested, round(time.perf_counter() - started, 3)


if __name__ == "__main__":
    print("PASS", *verify(), "two-label focus-tree comparisons")
