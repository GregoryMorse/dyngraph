"""Checkpointed parallel fused optional-mark one-label core polynomial."""

from __future__ import annotations

import argparse
import concurrent.futures
from fractions import Fraction
import json
import math
import os
import sys
import time

try:
    import resource
except ImportError:  # pragma: no cover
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


def _key(task: tuple[int, ...]) -> str:
    return ":".join(map(str, task))


def _cell(item: tuple[int, tuple[int, ...]]) -> dict[str, object]:
    n, task = item
    sigma, J, sing, signature_index = task[:4]
    started = time.perf_counter()
    if len(task) == 8:
        em_c, inner_sigma, inner_J, inner_sing = task[4:]
        poly = C._ttd_core_fiber1_optional_signature_inner_numerator(
            n, sigma, sing, signature_index, em_c,
            inner_sigma, inner_J, inner_sing, bounded=True)
        numerator = True
    elif signature_index < 0:
        poly = C._ttd_core_fiber1_optional_stratum(
            n, sigma, J, sing, bounded=True)
        numerator = False
    else:
        poly = C._ttd_core_fiber1_optional_signature_numerator(
            n, sigma, J, sing, signature_index, bounded=True)
        numerator = True
        C._ttd_core_fiber1_optional_signature_rows.cache_clear()
        C._ffd_R_orbit_table_f1q.cache_clear()
    return {
        "task": _key(task),
        "sigma": sigma,
        "J": J,
        "sing": sing,
        "signature_index": signature_index,
        "numerator": numerator,
        "polynomial": [str(x) for x in poly],
        "elapsed_seconds": time.perf_counter() - started,
        "max_rss_kib": (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
                        if resource is not None else None),
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--n", type=int, required=True)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--checkpoint", required=True)
    parser.add_argument("--output")
    parser.add_argument("--split-signature", action="store_true")
    parser.add_argument("--split-inner-one", action="store_true")
    parser.add_argument("--import-whole-checkpoint")
    parser.add_argument("--list-pending", action="store_true")
    args = parser.parse_args()
    if args.split_inner_one and not args.split_signature:
        parser.error("--split-inner-one requires --split-signature")

    state: dict[str, object] = {
        "n": args.n, "split_signature": args.split_signature,
        "split_inner_one": args.split_inner_one,
        "results": {}, "failures": {}}
    if os.path.exists(args.checkpoint):
        with open(args.checkpoint, encoding="utf-8") as fh:
            state = json.load(fh)
        if state.get("n") != args.n:
            raise ValueError((state.get("n"), args.n))
        if state.get("split_signature", False) != args.split_signature:
            raise ValueError("checkpoint split mode does not match command")
        if state.get("split_inner_one", False) != args.split_inner_one:
            raise ValueError("checkpoint inner-split mode does not match command")
    results = state.setdefault("results", {})
    failures = state.setdefault("failures", {})
    whole_results = state.setdefault("whole_results", {})
    if args.import_whole_checkpoint:
        if not args.split_signature:
            raise ValueError("whole-checkpoint import requires signature split")
        with open(args.import_whole_checkpoint, encoding="utf-8") as fh:
            imported = json.load(fh)
        if imported.get("n") != args.n:
            raise ValueError((imported.get("n"), args.n))
        for old_key, row in imported.get("results", {}).items():
            parts = old_key.split(":")
            if len(parts) == 4 and parts[-1] == "-1":
                parts = parts[:3]
            if len(parts) != 3:
                continue
            key3 = ":".join(parts)
            prior = whole_results.get(key3)
            if (prior is not None
                    and prior.get("polynomial") != row.get("polynomial")):
                raise ValueError(("conflicting whole stratum", key3))
            whole_results[key3] = row
    def estimated_width(task: tuple[int, ...]) -> tuple[int, ...]:
        sigma, J, sing, signature_index = task[:4]
        remaining = args.n - 1 - sigma - sing
        root_width = 1 + sigma + sing + J
        # Cost is large at either extreme: small root_width leaves a large
        # recursive child allocator, while small remaining leaves a large
        # fully marked root focus table.  Balance the two frontiers first.
        if len(task) == 8:
            em_c, inner_sigma, inner_J, inner_sing = task[4:]
            child_remaining = remaining - em_c - inner_sigma - inner_sing
            child_root = 1 + inner_sigma + inner_sing + inner_J
            return (max(child_remaining, child_root),
                    child_remaining * child_root, inner_J,
                    max(remaining, root_width), signature_index)
        return (max(remaining, root_width), remaining * root_width,
                J, signature_index)

    strata = tuple(C._ttd_core_fiber1_optional_tasks(args.n))
    if args.split_signature:
        task_list = []
        for sigma, J, sing in strata:
            if _key((sigma, J, sing)) in whole_results:
                continue
            if J == 0:
                # With no children there is no recursive allocator to split;
                # expanding the already-flat root table row by row only
                # creates thousands of tiny checkpoint records.
                task_list.append((sigma, J, sing, -1))
                continue
            count = C._ttd_core_fiber1_optional_signature_count(
                args.n, sigma, J, sing)
            if J == 1 and args.split_inner_one:
                inner = tuple(
                    C._ttd_core_fiber1_optional_signature_inner_tasks(
                        args.n, sigma, sing))
                task_list.extend(
                    (sigma, J, sing, signature_index, *inner_task)
                    for signature_index in range(count)
                    for inner_task in inner)
            else:
                task_list.extend((sigma, J, sing, signature_index)
                                 for signature_index in range(count))
            C._ttd_core_fiber1_optional_signature_rows.cache_clear()
            C._ffd_R_orbit_table_f1q.cache_clear()
        tasks = tuple(task_list)
    else:
        tasks = tuple((sigma, J, sing, -1)
                      for sigma, J, sing in strata)
    tasks = tuple(sorted(tasks, key=estimated_width))
    pending = [task for task in tasks if _key(task) not in results]
    if args.list_pending:
        print(json.dumps({"n": args.n, "complete": len(results),
                          "pending": [_key(task) for task in pending]}))
        return
    print(json.dumps({"event": "resume", "n": args.n,
                      "complete": len(results), "pending": len(pending)}),
          flush=True)
    with concurrent.futures.ProcessPoolExecutor(
        max_workers=args.workers) as pool:
        todo = {pool.submit(_cell, (args.n, task)): task for task in pending}
        for future in concurrent.futures.as_completed(todo):
            task = todo[future]
            key = _key(task)
            try:
                row = future.result()
            except BaseException as exc:
                failures[key] = {
                    "exception": type(exc).__name__, "message": str(exc)}
                print(json.dumps({"event": "failure", "task": key,
                                  **failures[key]}), flush=True)
            else:
                results[key] = row
                failures.pop(key, None)
                print(json.dumps({"event": "cell", **row}, sort_keys=True),
                      flush=True)
            _atomic_json(args.checkpoint, state)

    missing = [task for task in tasks if _key(task) not in results]
    if missing:
        print(json.dumps({"event": "incomplete",
                          "missing": [_key(task) for task in missing]}),
              flush=True)
        return
    poly: tuple[int, ...] = ()
    if args.split_signature:
        for sigma, J, sing in strata:
            whole = whole_results.get(_key((sigma, J, sing)))
            if whole is None:
                whole = results.get(_key((sigma, J, sing, -1)))
            if whole is not None:
                row = tuple(map(int, whole["polynomial"]))
                poly = C._ff_poly_add(poly, row)
                continue
            numerator: tuple[int, ...] = ()
            signature_count = C._ttd_core_fiber1_optional_signature_count(
                args.n, sigma, J, sing)
            for signature_index in range(signature_count):
                signature_poly: tuple[int, ...] = ()
                if J == 1 and args.split_inner_one:
                    for inner_task in \
                        C._ttd_core_fiber1_optional_signature_inner_tasks(
                            args.n, sigma, sing):
                        task = (sigma, J, sing, signature_index, *inner_task)
                        row = tuple(map(
                            int, results[_key(task)]["polynomial"]))
                        signature_poly = C._ff_poly_add(
                            signature_poly, row)
                else:
                    task = (sigma, J, sing, signature_index)
                    signature_poly = tuple(map(
                        int, results[_key(task)]["polynomial"]))
                numerator = C._ff_poly_add(numerator, signature_poly)
            divisor = math.factorial(J)
            divided = []
            for coefficient in numerator:
                q, r = divmod(coefficient, divisor)
                assert r == 0, (sigma, J, sing)
                divided.append(q)
            poly = C._ff_poly_add(poly, tuple(divided))
            C._ttd_core_fiber1_optional_signature_rows.cache_clear()
            C._ffd_R_orbit_table_f1q.cache_clear()
    else:
        for task in tasks:
            row = tuple(map(int, results[_key(task)]["polynomial"]))
            poly = C._ff_poly_add(poly, row)
    signed = sum((-1) ** p * Fraction(args.n * poly[p], p + 1)
                 for p in range(1, len(poly)))
    assert signed.denominator == 1, signed
    payload = {
        "event": "result", "n": args.n,
        "polynomial": [str(x) for x in poly],
        "signed": str(signed.numerator),
    }
    state.update(payload)
    _atomic_json(args.checkpoint, state)
    if args.output:
        _atomic_json(args.output, payload)
    print(json.dumps(payload, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
