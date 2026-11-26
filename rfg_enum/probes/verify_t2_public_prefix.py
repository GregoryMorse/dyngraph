"""Fresh public-family verification of the inverse-T2 production closure.

Catalogue rows are comparison-only, not input to either generator.  No
counting cache, certificate, checkpoint, or sequence seed is loaded.
"""
import argparse
import importlib
import json
from pathlib import Path
import sys
import time


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--module-directory", type=Path,
                        default=Path(__file__).resolve().parents[1])
    parser.add_argument("--catalog", type=Path, required=True)
    parser.add_argument("--nmax", type=int, default=16)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    sys.path.insert(0, str(args.module_directory.resolve()))
    valid = importlib.import_module("valid_header_elections")
    unlabeled = importlib.import_module("unlabeled_reducible_elections")
    known = json.loads(args.catalog.read_text(encoding="utf-8"))["families"]
    started = time.perf_counter()
    results = {}
    labeled_families = (
        "labeled_strong_some_valid_header",
        "labeled_strong_no_valid_header",
        "labeled_reducible_digraphs_some",
    )
    unlabeled_families = (
        "unlabeled_reducible_digraphs_some",
        "unlabeled_reducible_digraphs_some_loops",
    )
    for family in labeled_families + unlabeled_families:
        function = (valid.valid_header_sequence if family in labeled_families
                    else unlabeled.unlabeled_election_sequence)
        for order in range(1, args.nmax + 1):
            terms = function(family, order)
            if order <= len(known[family]["terms"]):
                assert terms[-1] == known[family]["terms"][order - 1], (family, order)
            print("TERM", family, order, terms[-1], "SECONDS",
                  round(time.perf_counter() - started, 3), flush=True)
        results[family] = list(terms)
        print("PASS", family, "DATA_CHARS", len(", ".join(map(str, terms))),
              "SECONDS", round(time.perf_counter() - started, 3), flush=True)
    # The every/all-valid/UEE paths must remain unchanged by the mode-aware
    # shared SCC assembly, even though they do not use the new source kernel.
    for family in (
        "unlabeled_reducible_digraphs_every",
        "unlabeled_reducible_digraphs_every_loops",
        "unlabeled_strong_all_valid",
        "unlabeled_strong_uee",
    ):
        if family not in known:
            continue
        order = min(8, len(known[family]["terms"]))
        terms = unlabeled.unlabeled_election_sequence(family, order)
        assert list(terms) == known[family]["terms"][:order], family
        print("PASS_UNCHANGED", family, order, flush=True)
    if args.output:
        args.output.write_text(json.dumps({"nmax": args.nmax, "families": results},
                                         indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
