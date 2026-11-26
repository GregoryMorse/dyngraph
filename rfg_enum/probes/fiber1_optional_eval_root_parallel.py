#!/usr/bin/env python3
"""Scalar interpolation by quotiented root cells and polynomial certificates.

Completed whole-root polynomial cells are evaluated directly.  Each missing
root cell computes every interpolation node in one worker, so its structural
orbit tables are built once and reused.  A childless root is a monomial and
therefore needs only its value at one.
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
except ImportError:  # pragma: no cover
    resource = None

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from rfg_enum import core as C


def _atomic_json(path, payload):
    tmp = f"{path}.tmp.{os.getpid()}"
    with open(tmp, "w", encoding="utf-8") as stream:
        json.dump(payload, stream, sort_keys=True)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(tmp, path)


def _key(task):
    return ":".join(map(str, task))


def _eval_poly(poly, node, mod=0):
    value = sum(int(coefficient) * node ** degree
                for degree, coefficient in enumerate(poly))
    return value % mod if mod else value


def _focus_root_polynomials(n, state):
    """Assemble every complete root polynomial in a focus-split checkpoint."""
    fine = state.get("results", {})
    whole = state.get("whole_results", {})
    assembled = {}
    for sigma, J, sing in C._ttd_core_fiber1_optional_tasks(n):
        root_key = _key((sigma, J, sing))
        if root_key in whole:
            assembled[root_key] = whole[root_key]["polynomial"]
            continue
        numerator = ()
        m = 1 + sigma + sing + J
        if J != 1:
            keys = [_key(("R", sigma, J, sing, outer_c))
                    for outer_c in range(m)]
        else:
            keys = []
            for outer_c in range(m):
                count = C._ttd_core_fiber1_optional_signature_count_c(
                    n, sigma, J, sing, outer_c)
                for signature_index in range(count):
                    for inner in \
                            C._ttd_core_fiber1_optional_signature_inner_tasks(
                                n, sigma, sing):
                        em_c, inner_sigma, inner_J, inner_sing = inner
                        inner_m = (1 + inner_sigma + inner_sing
                                   + inner_J)
                        keys.extend(_key((
                            "I", sigma, sing, outer_c, signature_index,
                            em_c, inner_sigma, inner_J, inner_sing, inner_c))
                                    for inner_c in range(inner_m + 1))
        if not all(key in fine for key in keys):
            continue
        for key in keys:
            numerator = C._ff_poly_add(
                numerator, tuple(map(int, fine[key]["polynomial"])))
        divisor = math.factorial(J)
        polynomial = []
        for value in numerator:
            quotient, remainder = divmod(value, divisor)
            assert remainder == 0, (sigma, J, sing)
            polynomial.append(str(quotient))
        assembled[root_key] = polynomial
    return assembled


def _node_cell(item):
    n, task, node, mod = item
    sigma, J, sing = task
    started = time.perf_counter()
    if J == 0:
        at_one = C._ttd_core_fiber1_optional_eval_stratum_f1qs(
            n, sigma, J, sing, 1, bounded=True, mod=mod)
        value = ((at_one * node ** sigma) % mod if mod
                 else at_one * node ** sigma)
    else:
        value = C._ttd_core_fiber1_optional_eval_stratum_f1qs(
            n, sigma, J, sing, node, bounded=True, mod=mod)
    return {
        "task": _key(task), "sigma": sigma, "J": J, "sing": sing,
        "node": node, "value": str(value),
        "elapsed_seconds": time.perf_counter() - started,
        "max_rss_kib": (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
                        if resource is not None else None),
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--n", type=int, required=True)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--checkpoint", required=True)
    parser.add_argument("--output")
    parser.add_argument("--import-polynomial-checkpoint")
    parser.add_argument("--mod", type=int, default=0,
                        help="reduce every scalar statistic modulo this prime")
    parser.add_argument("--list-pending", action="store_true")
    parser.add_argument(
        "--max-cells", type=int,
        help="process at most this many pending root cells before exiting")
    parser.add_argument(
        "--max-nodes", type=int,
        help="process at most this many pending interpolation nodes")
    args = parser.parse_args()

    method = ("scalar-stat-root-cells-mod" if args.mod
              else "scalar-stat-root-cells")
    state = {"n": args.n, "mod": args.mod, "method": method,
             "results": {}, "node_results": {},
             "polynomial_roots": {}, "failures": {}}
    if os.path.exists(args.checkpoint):
        with open(args.checkpoint, encoding="utf-8") as stream:
            state = json.load(stream)
        if state.get("n") != args.n:
            raise ValueError((state.get("n"), args.n))
        if state.get("mod", 0) != args.mod:
            raise ValueError((state.get("mod", 0), args.mod))
    results = state.setdefault("results", {})
    node_results = state.setdefault("node_results", {})
    polynomial_roots = state.setdefault("polynomial_roots", {})
    failures = state.setdefault("failures", {})

    if args.import_polynomial_checkpoint:
        with open(args.import_polynomial_checkpoint, encoding="utf-8") as stream:
            imported = json.load(stream)
        if imported.get("n") != args.n:
            raise ValueError("polynomial checkpoint has wrong order")
        if imported.get("focus_split"):
            imported_roots = _focus_root_polynomials(args.n, imported)
        else:
            imported_roots = {}
            for old_key, row in imported.get("results", {}).items():
                parts = old_key.split(":")
                if len(parts) == 4 and parts[-1] == "-1":
                    parts.pop()
                if len(parts) != 3:
                    continue
                imported_roots[":".join(parts)] = row["polynomial"]
        for key, polynomial in imported_roots.items():
            old = polynomial_roots.get(key)
            if old is not None and old != polynomial:
                raise ValueError(("conflicting polynomial root", key))
            polynomial_roots[key] = polynomial

    tasks = tuple(C._ttd_core_fiber1_optional_tasks(args.n))
    pending = [task for task in tasks
               if _key(task) not in results
               and _key(task) not in polynomial_roots]
    pending.sort(key=lambda task: (
        max(args.n - 1 - task[0] - task[2],
            1 + task[0] + task[1] + task[2]), task[1]))
    if args.list_pending:
        print(json.dumps({"n": args.n, "complete": len(results),
                          "imported": len(polynomial_roots),
                          "pending": [_key(task) for task in pending]}))
        return
    if args.max_cells is not None:
        if args.max_cells < 1:
            raise ValueError("--max-cells must be positive")
        pending = pending[:args.max_cells]
    nodes = C._ttd_fiber1_optional_eval_nodes(args.n - 1)
    pending_nodes = [
        (task, node) for task in pending for node in nodes
        if str(node) not in node_results.get(_key(task), {})]
    if args.max_nodes is not None:
        if args.max_nodes < 1:
            raise ValueError("--max-nodes must be positive")
        pending_nodes = pending_nodes[:args.max_nodes]
    print(json.dumps({"event": "resume", "n": args.n,
                      "complete": len(results),
                      "imported": len(polynomial_roots),
                      "pending": [_key(task) for task in pending],
                      "pending_nodes": [
                          f"{_key(task)}@{node}"
                          for task, node in pending_nodes]}),
          flush=True)
    with concurrent.futures.ProcessPoolExecutor(
            max_workers=args.workers) as pool:
        todo = {
            pool.submit(_node_cell, (args.n, task, node, args.mod)):
            (task, node) for task, node in pending_nodes}
        for future in concurrent.futures.as_completed(todo):
            task, node = todo[future]
            key = _key(task)
            node_key = str(node)
            failure_key = f"{key}@{node_key}"
            try:
                row = future.result()
            except BaseException as exc:
                failures[failure_key] = {
                    "exception": type(exc).__name__, "message": str(exc)}
                print(json.dumps({"event": "failure", "task": key,
                                  "node": node,
                                  **failures[failure_key]}), flush=True)
            else:
                node_results.setdefault(key, {})[node_key] = row
                failures.pop(failure_key, None)
                print(json.dumps({"event": "node", **row},
                                 sort_keys=True), flush=True)
                completed = node_results[key]
                if all(str(candidate) in completed for candidate in nodes):
                    values = {str(candidate): completed[str(candidate)]["value"]
                              for candidate in nodes}
                    rows = [completed[str(candidate)] for candidate in nodes]
                    results[key] = {
                        "task": key, "sigma": task[0], "J": task[1],
                        "sing": task[2], "values": values,
                        "elapsed_seconds": sum(
                            item["elapsed_seconds"] for item in rows),
                        "max_rss_kib": max(
                            (item["max_rss_kib"] or 0) for item in rows),
                    }
                    print(json.dumps({"event": "root", **results[key]},
                                     sort_keys=True), flush=True)
            _atomic_json(args.checkpoint, state)

    missing = [task for task in tasks
               if _key(task) not in results
               and _key(task) not in polynomial_roots]
    if missing:
        print(json.dumps({"event": "incomplete",
                          "missing": [_key(task) for task in missing]}),
              flush=True)
        return
    evaluations = {node: 0 for node in nodes}
    for task in tasks:
        key = _key(task)
        if key in polynomial_roots:
            poly = polynomial_roots[key]
            for node in nodes:
                evaluations[node] += _eval_poly(poly, node, args.mod)
        else:
            row = results[key]
            for node in nodes:
                evaluations[node] += int(row["values"][str(node)])
        if args.mod:
            for node in nodes:
                evaluations[node] %= args.mod
    if args.mod:
        signed = C.count_labeled_core_fiber1_optional_signed_eval_mod(
            args.n, args.mod, evaluations=evaluations)
    else:
        signed = C.count_labeled_core_fiber1_optional_signed_eval(
            args.n, evaluations=evaluations)
    payload = {
        "event": "result", "n": args.n,
        "method": method, "mod": args.mod, "signed": str(signed),
        "evaluations": {str(node): str(evaluations[node])
                        for node in nodes},
    }
    state.update(payload)
    _atomic_json(args.checkpoint, state)
    if args.output:
        _atomic_json(args.output, payload)
    print(json.dumps(payload, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
