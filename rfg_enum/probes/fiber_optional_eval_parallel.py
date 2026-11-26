#!/usr/bin/env python3
"""Checkpoint mark-scalar evaluations for an arbitrary extra-label count."""

from __future__ import annotations

import argparse
import concurrent.futures
import json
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


def _cell(item):
    n, extra, node, mod = item
    started = time.perf_counter()
    value = C.count_labeled_core_fiber_optional_eval(
        n, extra, node, mod)
    return {
        "node": node, "value": str(value),
        "elapsed_seconds": time.perf_counter() - started,
        "max_rss_kib": (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
                        if resource is not None else None),
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--n", type=int, required=True)
    parser.add_argument("--extra", type=int, required=True)
    parser.add_argument("--mod", type=int, default=0)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--checkpoint", required=True)
    parser.add_argument("--output")
    parser.add_argument("--list-pending", action="store_true")
    args = parser.parse_args()

    method = "mark-scalar-egf-mod" if args.mod else "mark-scalar-egf"
    state = {
        "n": args.n, "extra": args.extra, "mod": args.mod,
        "method": method, "results": {}, "failures": {}}
    if os.path.exists(args.checkpoint):
        with open(args.checkpoint, encoding="utf-8") as stream:
            state = json.load(stream)
        expected = (args.n, args.extra, args.mod)
        observed = (state.get("n"), state.get("extra"),
                    state.get("mod", 0))
        if observed != expected:
            raise ValueError((observed, expected))
    results = state.setdefault("results", {})
    failures = state.setdefault("failures", {})
    nodes = C._ttd_fiber1_optional_eval_nodes(args.n - 1)
    pending = [node for node in nodes if str(node) not in results]
    if args.list_pending:
        print(json.dumps({"n": args.n, "extra": args.extra,
                          "mod": args.mod, "complete": len(results),
                          "pending": pending}))
        return
    print(json.dumps({"event": "resume", "n": args.n,
                      "extra": args.extra, "mod": args.mod,
                      "complete": len(results), "pending": pending}),
          flush=True)
    with concurrent.futures.ProcessPoolExecutor(
            max_workers=args.workers) as pool:
        todo = {pool.submit(
            _cell, (args.n, args.extra, node, args.mod)): node
            for node in pending}
        for future in concurrent.futures.as_completed(todo):
            node = todo[future]
            key = str(node)
            try:
                row = future.result()
            except BaseException as exc:
                failures[key] = {
                    "exception": type(exc).__name__, "message": str(exc)}
                print(json.dumps({"event": "failure", "node": node,
                                  **failures[key]}), flush=True)
            else:
                results[key] = row
                failures.pop(key, None)
                print(json.dumps({"event": "node", **row},
                                 sort_keys=True), flush=True)
            _atomic_json(args.checkpoint, state)

    missing = [node for node in nodes if str(node) not in results]
    if missing:
        print(json.dumps({"event": "incomplete", "missing": missing}),
              flush=True)
        return
    evaluations = {node: int(results[str(node)]["value"])
                   for node in nodes}
    signed = C.count_labeled_core_fiber_optional_signed_eval(
        args.n, args.extra, args.mod, evaluations)
    payload = {
        "event": "result", "n": args.n, "extra": args.extra,
        "mod": args.mod, "method": method, "signed": str(signed),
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
