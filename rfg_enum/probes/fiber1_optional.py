"""Compute every one-extra-label core moment in one optional-mark pass.

The output polynomial has coefficient

    C(n-1,p) * F(n,p+1,1),

and its exact signed contraction is the complete contribution of core order
``n`` to existential valid-header inclusion--exclusion.  The tiny JSON
certificate is written atomically so interrupted frontier runs cannot leave a
plausible-looking partial result.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import time

try:
    import resource
except ImportError:  # pragma: no cover - Windows development host
    resource = None

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from rfg_enum import core as C


def _atomic_json(path: str, payload: dict[str, object]) -> None:
    tmp = f"{path}.tmp.{os.getpid()}"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(payload, fh, sort_keys=True)
        fh.write("\n")
        fh.flush()
        os.fsync(fh.fileno())
    os.replace(tmp, path)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--n", type=int, required=True)
    parser.add_argument("--output")
    parser.add_argument("--bounded", action="store_true")
    args = parser.parse_args()

    started = time.perf_counter()
    print(json.dumps({"event": "start", "n": args.n, "pid": os.getpid()}),
          flush=True)
    poly = C.count_labeled_core_fiber1_optional(
        args.n, bounded=args.bounded)
    signed = C.count_labeled_core_fiber1_optional_signed(
        args.n, bounded=args.bounded)
    elapsed = time.perf_counter() - started
    payload = {
        "event": "result",
        "n": args.n,
        "polynomial": [str(x) for x in poly],
        "signed": str(signed),
        "elapsed_seconds": elapsed,
        "max_rss_kib": (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
                        if resource is not None else None),
        "bounded": args.bounded,
    }
    if args.output:
        _atomic_json(args.output, payload)
    print(json.dumps(payload, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
