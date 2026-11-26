"""Parallel exact evaluator for the complete one-extra-label quotient."""

from __future__ import annotations

import argparse
import json
import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction

try:
    import resource
except ImportError:                     # Windows validation
    resource = None

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from rfg_enum import core as C


def _task_key(task):
    kind, _n, _s, *coords = task
    return kind + ":" + ":".join(str(value) for value in coords)


def _load_values(path, n, s):
    if not path or not os.path.exists(path):
        return {}
    with open(path, encoding="utf-8") as fh:
        row = json.load(fh)
    if row.get("n") != n or row.get("s") != s:
        raise ValueError((path, row.get("n"), row.get("s"), n, s))
    return {str(key): int(value) for key, value in row["strata"].items()}


def _save_values(path, n, s, values):
    if not path:
        return
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump({"n": n, "s": s,
                   "strata": {key: str(value)
                               for key, value in sorted(values.items())}},
                  fh, indent=2, sort_keys=True)
        fh.write("\n")
    os.replace(tmp, path)


def _emit(row):
    """Write one JSON record atomically even while workers share stdout."""
    line = json.dumps(row, sort_keys=True) + "\n"
    os.write(sys.stdout.fileno(), line.encode("utf-8"))


def _import_log(path, values):
    if not path or not os.path.exists(path):
        return
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            if not line.startswith("{"):
                continue
            try:
                row = json.loads(line)
            except json.JSONDecodeError:
                continue
            if row.get("event") != "stratum":
                continue
            if row["kind"] == "base":
                key = f"base:{row['child_count']}:0:0"
            elif row["kind"] in ("top1i", "top1ic", "topsig"):
                key = row["task"]
            elif row["kind"] == "topc":
                key = (f"topc:{row['sigma']}:{row['J']}:{row['sing']}:"
                       f"{row['root_child_count']}")
            else:
                key = f"top:{row['sigma']}:{row['J']}:{row['sing']}"
            values[key] = int(row["value"])


def _worker(args):
    kind, n, s, a, b, c, *rest = args
    started = time.time()
    _emit({"event": "start", "task": _task_key(args),
           "pid": os.getpid()})
    if kind == "base":
        value = C._ttd_fiber1q_base_c(n, s, a)
        sigma = J = sing = None
        child_count = a
        root_child_count = None
    elif kind in ("top1i", "top1ic"):
        (root_child_count, em_c, inner_sigma,
         inner_J, inner_sing, *inner_tail) = rest
        sigma, J, sing = a, b, c
        assert J == 1
        child_count = None
        value = C._ttd_fiber1q_top1_inner_stratum(
            n, s, sigma, sing, root_child_count, em_c,
            inner_sigma, inner_J, inner_sing,
            inner_tail[0] if inner_tail else None)
    elif kind == "topc":
        root_child_count, = rest
        sigma, J, sing = a, b, c
        child_count = None
        value = C._ttd_fiber1q_top_stratum_c(
            n, s, sigma, J, sing, root_child_count, bounded=True)
    elif kind == "topsig":
        root_child_count, signature_index = rest
        sigma, J, sing = a, b, c
        child_count = None
        value = C._ttd_fiber1q_top_stratum_c_signature(
            n, s, sigma, J, sing, root_child_count,
            signature_index, bounded=True)
    else:
        sigma, J, sing = a, b, c
        child_count = None
        root_child_count = None
        value = C._ttd_fiber1q_top_stratum(n, s, sigma, J, sing)
    rss = (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
           if resource is not None else 0)
    C.clear_ttd_fiber_caches()
    return (kind, sigma, J, sing, child_count, root_child_count, value,
            time.time() - started, rss)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--n", type=int, required=True)
    parser.add_argument("--s", type=int, required=True)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--max-tasks-per-child", type=int,
                        help="recycle workers after this many strata")
    parser.add_argument("--split-top", action="store_true",
                        help="split every unfinished top stratum by the "
                             "root focus-forest child count")
    parser.add_argument("--split-inner-one", action="store_true",
                        help="also split unfinished one-child top cells by "
                             "their nested tower stratum")
    parser.add_argument("--split-inner-focus", action="store_true",
                        help="split unfinished nested one-child cells again "
                             "by return-level focus-root child count")
    parser.add_argument("--split-top-signature", action="store_true",
                        help="split unfinished J>=2 root-child cells by "
                             "their root orbit-table signature; each task "
                             "stores an undivided numerator")
    parser.add_argument("--list-pending", action="store_true",
                        help="print the exact unfinished task keys and exit")
    parser.add_argument("--checkpoint",
                        help="atomically persist each completed stratum")
    parser.add_argument("--resume-log", action="append", default=[],
                        help="import completed stratum JSON from an old log")
    args = parser.parse_args()
    if not 2 <= args.s <= args.n:
        parser.error("require 2 <= s <= n")

    started = time.time()
    values = _load_values(args.checkpoint, args.n, args.s)
    for path in args.resume_log:
        _import_log(path, values)
    tasks = [("base", args.n, args.s, child_count, 0, 0)
             for child_count in range(args.n)]
    for sigma, J, sing in C._ttd_fiber1q_top_tasks(args.n, args.s):
        full_key = f"top:{sigma}:{J}:{sing}"
        if not args.split_top or full_key in values:
            tasks.append(("top", args.n, args.s, sigma, J, sing))
            continue
        m = 1 + sigma + sing + J
        for child_count in range(m):
            topc_key = f"topc:{sigma}:{J}:{sing}:{child_count}"
            if topc_key in values:
                tasks.append(("topc", args.n, args.s, sigma, J, sing,
                              child_count))
                continue
            if args.split_top_signature and J >= 2:
                nsig = C._ttd_fiber1q_top_signature_count(
                    args.n, args.s, sigma, J, sing, child_count)
                for signature_index in range(nsig):
                    tasks.append((
                        "topsig", args.n, args.s, sigma, J, sing,
                        child_count, signature_index))
                continue
            if not (args.split_inner_one and J == 1):
                tasks.append(("topc", args.n, args.s, sigma, J, sing,
                              child_count))
                continue
            sz_rem = args.n - 1 - sigma - sing
            mk_rem = args.s - 1 - sigma
            for em_c in (0, 1):
                ownmk = 1 if em_c else 0
                for inner_sigma in range(max(0, mk_rem - ownmk) + 1):
                    for inner_J in range(max(0, mk_rem - ownmk) + 1):
                        inner_mk_rem = (mk_rem - ownmk - inner_sigma)
                        if inner_J == 0 and inner_mk_rem != 0:
                            continue
                        if inner_J > 0 and inner_mk_rem < inner_J:
                            continue
                        for inner_sing in range(sz_rem):
                            inner_size_rem = (sz_rem - 1 - inner_sigma
                                              - inner_sing)
                            if inner_size_rem < 2 * inner_J:
                                continue
                            if inner_J == 0 and inner_size_rem != 0:
                                continue
                            inner = (
                                "top1i", args.n, args.s,
                                sigma, J, sing, child_count, em_c,
                                inner_sigma, inner_J, inner_sing)
                            inner_key = _task_key(inner)
                            if (inner_key in values or
                                    not args.split_inner_focus):
                                tasks.append(inner)
                                continue
                            inner_m = (1 + inner_sigma + inner_sing
                                       + inner_J)
                            for inner_child_count in range(inner_m + 1):
                                tasks.append((
                                    "top1ic", args.n, args.s,
                                    sigma, J, sing, child_count, em_c,
                                    inner_sigma, inner_J, inner_sing,
                                    inner_child_count))
    task_keys = {_task_key(task) for task in tasks}
    # Older checkpoints may contain zero-valued coordinates that a sharper
    # grammar predicate now proves structurally impossible.  They are not
    # part of the current additive partition and must not upset completeness.
    values = {key: value for key, value in values.items()
              if key in task_keys}
    _save_values(args.checkpoint, args.n, args.s, values)
    pending = [task for task in tasks if _task_key(task) not in values]
    _emit({"event": "resume", "n": args.n, "s": args.s,
           "complete": len(tasks) - len(pending),
           "pending": len(pending)})
    if args.list_pending:
        for task in pending:
            _emit({"event": "pending", "task": _task_key(task)})
        return
    failures = []
    with ProcessPoolExecutor(
            max_workers=args.workers,
            max_tasks_per_child=args.max_tasks_per_child) as pool:
        futures = {pool.submit(_worker, task): task for task in pending}
        for future in as_completed(futures):
            task = futures[future]
            try:
                (kind, sigma, J, sing, child_count, root_child_count, value,
                 elapsed, rss) = future.result()
            except BaseException as exc:
                failures.append((_task_key(task), type(exc).__name__,
                                 str(exc)))
                _emit({"event": "failure", "task": _task_key(task),
                       "exception": type(exc).__name__,
                       "message": str(exc)})
                continue
            values[_task_key(task)] = value
            _save_values(args.checkpoint, args.n, args.s, values)
            _emit({
                "event": "stratum",
                "task": _task_key(task),
                "kind": kind,
                "sigma": sigma,
                "J": J,
                "sing": sing,
                "child_count": child_count,
                "root_child_count": root_child_count,
                "value": str(value),
                "elapsed_seconds": elapsed,
                "max_rss_kib": rss,
            })
    if len(values) != len(tasks):
        raise RuntimeError(("incomplete", len(values), len(tasks), failures))
    total = Fraction(0)
    for task in tasks:
        contribution = Fraction(values[_task_key(task)])
        if task[0] == "topsig":
            contribution /= math.factorial(task[4])
        total += contribution
    assert total.denominator == 1, total
    value = C.count_labeled_reducible_strong(2) * total.numerator
    _emit({
        "event": "result",
        "n": args.n,
        "s": args.s,
        "workers": args.workers,
        "strata": len(tasks),
        "value": str(value),
        "elapsed_seconds": time.time() - started,
        "max_rss_kib": (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
                         if resource is not None else 0),
    })


if __name__ == "__main__":
    main()
