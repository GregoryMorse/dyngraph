"""Verify the additive target-signature split of quotient root layers."""

from __future__ import annotations

import argparse
import os
import sys


HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from rfg_enum import core


def trim(polynomial):
    values = list(polynomial)
    while values and values[-1] == 0:
        values.pop()
    return tuple(values) if values else (0,)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-order", type=int, default=5)
    args = parser.parse_args()

    layers = rows = compositions = 0
    for n in range(2, args.max_order + 1):
        for sigma, children, singletons in \
                core._ttd_core_fiber1_optional_tasks(n):
            if children == 1:
                continue
            m = 1 + sigma + children + singletons
            for focus_child_count in range(m):
                arguments = (n, sigma, children, singletons,
                             focus_child_count)
                whole = \
                    core._ttd_core_fiber1_optional_stratum_numerator_c_f1qs(
                        *arguments, bounded=True)
                split = ()
                count = \
                    core._ttd_core_fiber1_optional_signature_count_c_f1qs(
                        *arguments)
                for signature_index in range(count):
                    signature = \
                        core._ttd_core_fiber1_optional_signature_numerator_c_f1qs(
                            *arguments, signature_index, bounded=True)
                    split = core._ff_poly_add(
                        split, signature)
                    by_sizes = ()
                    sz_rem = n - 1 - sigma - singletons
                    for sizes in core._ttd_child_size_compositions(
                            sz_rem, children):
                        by_sizes = core._ff_poly_add(
                            by_sizes,
                            core._ttd_core_fiber1_optional_signature_composition_numerator_c_f1qs(
                                *arguments, signature_index, sizes,
                                bounded=True))
                        compositions += 1
                    if trim(signature) != trim(by_sizes):
                        raise AssertionError((
                            "composition", arguments, signature_index,
                            signature, by_sizes))
                if trim(whole) != trim(split):
                    raise AssertionError((arguments, whole, split))
                layers += 1
                rows += count

    print("ALL-OK quotient root-signature split",
          f"layers={layers}", f"rows={rows}",
          f"compositions={compositions}")


if __name__ == "__main__":
    main()
