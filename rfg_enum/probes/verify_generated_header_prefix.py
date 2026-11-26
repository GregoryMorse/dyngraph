"""Fresh end-to-end generated-program test; expected values are comparisons only.

The public program receives no known values or checkpoint paths.  Optional
JSON output is a derived small result artifact, never an input to counting.
"""
import argparse
import importlib
import json
from pathlib import Path
import sys
import time


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("nmax", type=int)
    parser.add_argument("--module-directory", type=Path,
                        default=Path(__file__).resolve().parents[1])
    parser.add_argument("--catalog", type=Path)
    parser.add_argument("--expected-final", type=int)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    sys.path.insert(0, str(args.module_directory.resolve()))
    program = importlib.import_module("valid_header_elections")
    known = (json.loads(args.catalog.read_text(encoding="utf-8"))["families"]
             if args.catalog else {})
    results = {}
    started = time.perf_counter()
    for family in ("labeled_strong_some_valid_header",
                   "labeled_strong_no_valid_header",
                   "labeled_reducible_digraphs_some"):
        if family == "labeled_strong_some_valid_header":
            for order in range(1, args.nmax + 1):
                values = program.valid_header_sequence(family, order)
                if family in known and order <= len(known[family]["terms"]):
                    assert values[-1] == known[family]["terms"][order - 1], (family, order)
                print("TERM", order, values[-1], "ELAPSED",
                      round(time.perf_counter() - started, 3), flush=True)
        else:
            values = program.valid_header_sequence(family, args.nmax)
        if family in known:
            prefix = known[family]["terms"][:len(values)]
            assert list(values[:len(prefix)]) == prefix, family
        if family == "labeled_strong_some_valid_header" and args.expected_final is not None:
            assert values[-1] == args.expected_final, (family, values[-1])
        results[family] = list(values)
        print("PASS", family, "TERMS", len(values), "FINAL", values[-1],
              "DATA_CHARS", len(", ".join(map(str, values))),
              "ELAPSED", round(time.perf_counter() - started, 3), flush=True)
    if args.output:
        args.output.write_text(json.dumps({"nmax": args.nmax, "families": results},
                                         indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
