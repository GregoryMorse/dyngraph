"""Compute one exact one-extra-label core-fiber sufficient statistic."""

from __future__ import annotations

import argparse
import json
import os
import resource
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from rfg_enum import core as C


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--n", type=int, required=True)
    parser.add_argument("--s", type=int, required=True)
    parser.add_argument("--legacy", action="store_true",
                        help="retain open degree multisets (validation only)")
    parser.add_argument("--bounded", action="store_true",
                        help="release large quotient tables by top stratum")
    args = parser.parse_args()

    started = time.time()
    value = (C.count_labeled_s_core_fiber1(args.n, args.s)
             if args.legacy
             else C.count_labeled_s_core_fiber1_quotient(
                 args.n, args.s, bounded=args.bounded))
    print(json.dumps({
        "event": "result",
        "n": args.n,
        "s": args.s,
        "value": str(value),
        "elapsed_seconds": time.time() - started,
        "max_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
    }, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
