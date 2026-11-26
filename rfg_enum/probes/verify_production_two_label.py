"""Compare the self-contained two-label path with independent old contractions."""
import argparse
import importlib.util
from pathlib import Path
import sys
import time

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repository", type=Path,
                        default=Path(__file__).resolve().parents[2])
    parser.add_argument("--implementation", type=Path)
    parser.add_argument("--reference-implementation", type=Path)
    args = parser.parse_args()
    sys.path.insert(0, str(args.repository))
    if args.reference_implementation:
        spec = importlib.util.spec_from_file_location("two_label_reference", args.reference_implementation)
        reference = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(reference)
    else:
        from rfg_enum import core as reference
    actual = reference
    if args.implementation:
        sys.path.insert(0, str(args.implementation.resolve().parent))
        spec = importlib.util.spec_from_file_location("two_label_candidate", args.implementation)
        actual = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(actual)
    started = time.perf_counter()
    checks = 0
    for modulus in (0, 101):
        evaluate, clear, stratum = actual._f2_tower(modulus)
        for order in range(2, 7):
            for node in (-2, -1, 0, 1, 2):
                value = evaluate(order, node)
                expected = reference.count_labeled_core_fiber_optional_eval(order, 2, node)
                if modulus:
                    expected %= modulus
                assert value == expected, (order, node, modulus, value, expected)
                checks += 1
                clear()
        actual.clear_two_label_fiber_caches()
    for order in range(2, 8):
        value = actual.count_labeled_core_fiber2_optional_signed(order)
        expected = reference.count_labeled_core_fiber_optional_signed_eval(order, 2)
        assert value == expected, ("signed", order, value, expected)
        checks += 1
        reference.clear_ttd_fiber_caches()
    for extra in (3, 4):
        for order in range(2, 7):
            value = actual.count_labeled_core_fiber_optional_signed_colored(order, extra)
            expected = reference.count_labeled_core_fiber_optional_signed_eval(order, extra)
            assert value == expected, ("colored signed", order, extra, value, expected)
            checks += 1
            reference.clear_ttd_fiber_caches()
    value = actual.count_labeled_strong_some_valid_by_core(8)
    expected = reference.count_labeled_strong_some_valid_by_core(8)
    assert value == expected == 220385638395840, ("public", value, expected)
    checks += 1
    print("PASS", checks, "independent two-label node/signed comparisons",
          "SECONDS", round(time.perf_counter() - started, 3), flush=True)


if __name__ == "__main__":
    main()
