"""Checkpointed core-major computation of the existential-header sequence.

Each core order is an independent inclusion--exclusion cell.  In particular,
the difficult one-extra-label cell consumes the fused optional-mark
certificate instead of computing one moment for every header-set size.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import math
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


def _cell(task: tuple[int, int, bool]) -> dict[str, object]:
    n, core_order, bivariate = task
    extra = n - core_order
    started = time.perf_counter()
    if extra == 1:
        signed = C.count_labeled_core_fiber1_optional_signed_eval(
            core_order, bounded=True)
        method = "optional-one-label-scalar-interpolation"
    elif bivariate:
        signed = C.count_labeled_core_fiber_optional_signed(
            core_order, extra)
        method = "optional-bivariate"
    else:
        signed = 0
        for s in range(2, core_order + 1):
            if extra == 0:
                fiber = C.count_labeled_s_cores(core_order, s)
            else:
                fiber = C.count_labeled_s_core_fiber(
                    core_order, s, extra)
            signed += (-1) ** (s + 1) * math.comb(
                core_order, s) * fiber
            C.clear_ttd_fiber_caches()
        method = "fixed-mark-reference"
    return {
        "core_order": core_order,
        "extra": extra,
        "signed": str(signed),
        "method": method,
        "elapsed_seconds": time.perf_counter() - started,
        "max_rss_kib": (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
                        if resource is not None else None),
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--n", type=int, required=True)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--checkpoint", required=True)
    parser.add_argument("--import-checkpoint", action="append", default=[])
    parser.add_argument("--exclude-core", type=int, action="append", default=[])
    parser.add_argument("--fiber1-certificate")
    parser.add_argument("--bivariate", action="store_true")
    parser.add_argument("--list-pending", action="store_true")
    args = parser.parse_args()

    state: dict[str, object] = {
        "n": args.n, "results": {}, "failures": {}}
    if os.path.exists(args.checkpoint):
        with open(args.checkpoint, encoding="utf-8") as fh:
            state = json.load(fh)
        if state.get("n") != args.n:
            raise ValueError((state.get("n"), args.n))
    results = state.setdefault("results", {})
    failures = state.setdefault("failures", {})

    for path in args.import_checkpoint:
        with open(path, encoding="utf-8") as fh:
            imported = json.load(fh)
        if imported.get("n") != args.n:
            raise ValueError((path, imported.get("n"), args.n))
        for core_order, row in imported.get("results", {}).items():
            prior = results.get(core_order)
            if prior is not None and prior.get("signed") != row.get("signed"):
                raise ValueError(("conflicting core certificate", core_order))
            results[core_order] = row

    if args.fiber1_certificate:
        with open(args.fiber1_certificate, encoding="utf-8") as fh:
            cert = json.load(fh)
        if cert.get("n") != args.n - 1 or "signed" not in cert:
            raise ValueError("fiber-one certificate has wrong order")
        results[str(args.n - 1)] = {
            "core_order": args.n - 1,
            "extra": 1,
            "signed": str(cert["signed"]),
            "method": "imported-optional-one-label",
            "elapsed_seconds": cert.get("elapsed_seconds"),
            "max_rss_kib": cert.get("max_rss_kib"),
        }

    excluded = set(args.exclude_core)
    pending = [c for c in range(2, args.n + 1)
               if str(c) not in results and c not in excluded]
    if args.list_pending:
        print(json.dumps({"n": args.n, "pending": pending,
                          "complete": sorted(map(int, results))}))
        return
    print(json.dumps({"event": "resume", "n": args.n,
                      "complete": len(results), "pending": pending}),
          flush=True)

    with concurrent.futures.ProcessPoolExecutor(
        max_workers=args.workers) as pool:
        todo = {pool.submit(_cell, (args.n, c, args.bivariate)): c
                for c in pending}
        for future in concurrent.futures.as_completed(todo):
            c = todo[future]
            try:
                row = future.result()
            except BaseException as exc:
                failures[str(c)] = {
                    "exception": type(exc).__name__, "message": str(exc)}
                print(json.dumps({"event": "failure", "core_order": c,
                                  **failures[str(c)]}), flush=True)
            else:
                results[str(c)] = row
                failures.pop(str(c), None)
                print(json.dumps({"event": "cell", **row}, sort_keys=True),
                      flush=True)
            _atomic_json(args.checkpoint, state)

    missing = [c for c in range(2, args.n + 1) if str(c) not in results]
    if missing:
        print(json.dumps({"event": "incomplete", "missing": missing}),
              flush=True)
        return
    value = args.n * C.count_labeled_reducible_strong(args.n)
    value += sum(math.comb(args.n, c) * int(results[str(c)]["signed"])
                 for c in range(2, args.n + 1))
    state["value"] = str(value)
    _atomic_json(args.checkpoint, state)
    print(json.dumps({"event": "result", "n": args.n,
                      "value": str(value)}), flush=True)


if __name__ == "__main__":
    main()
