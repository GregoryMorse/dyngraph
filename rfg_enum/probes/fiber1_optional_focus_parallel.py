"""Memory-bounded exact order-frontier campaign.

This is the focus-child refinement of ``fiber1_optional_parallel.py``.  It
never materializes the union of all focus-forest child-count layers: outer
``J != 1`` strata are one task per layer, while the difficult ``J == 1``
strata are split by outer signature, inner tower stratum, and inner layer.
All tasks return additive numerators; the common ``J!`` division is performed
only after the complete checkpoint has been assembled.
"""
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


def _atomic_json(path, payload):
    tmp = f"{path}.tmp.{os.getpid()}"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(payload, fh, sort_keys=True)
        fh.write("\n")
        fh.flush()
        os.fsync(fh.fileno())
    os.replace(tmp, path)


def _key(task):
    return ":".join(map(str, task))


def _cell(item):
    n, task, extra = item
    started = time.perf_counter()
    if task[0] == "R":
        _, sigma, J, sing, outer_c = task
        poly = C._ttd_core_fiber1_optional_stratum_numerator_c_f1qs(
            n, sigma, J, sing, outer_c, bounded=True)
    elif task[0] == "Q":
        _, sigma, J, sing, outer_c, signature_index = task
        poly = C._ttd_core_fiber1_optional_signature_numerator_c_f1qs(
            n, sigma, J, sing, outer_c, signature_index, bounded=True)
    elif task[0] == "P":
        (_, sigma, J, sing, outer_c, signature_index,
         *child_sizes) = task
        if extra == 0:
            function = \
                C._ttd_core_fiber0_optional_signature_composition_numerator_c_f1qs
        else:
            function = \
                C._ttd_core_fiber1_optional_signature_composition_numerator_c_f1qs
        poly = function(
            n, sigma, J, sing, outer_c, signature_index,
            tuple(child_sizes), bounded=True)
    elif task[0] == "I":
        (_, sigma, sing, outer_c, signature_index, em_c,
         inner_sigma, inner_J, inner_sing, inner_c) = task
        function = (
            C._ttd_core_fiber0_optional_signature_inner_numerator_interp_f1qs
            if extra == 0 else
            C._ttd_core_fiber1_optional_signature_inner_numerator_c_f1qs)
        poly = function(
            n, sigma, sing, outer_c, signature_index, em_c,
            inner_sigma, inner_J, inner_sing, inner_c, bounded=True)
    elif task[0] == "E":
        (_, sigma, sing, outer_c, signature_index, em_c,
         inner_sigma, inner_J, inner_sing, inner_c, z) = task
        value = \
            C._ttd_core_fiber0_optional_signature_inner_numerator_eval_f1qs(
                n, sigma, sing, outer_c, signature_index, em_c,
                inner_sigma, inner_J, inner_sing, inner_c, z,
                bounded=True)
        return {
            "task": _key(task),
            "value": str(value),
            "elapsed_seconds": time.perf_counter() - started,
            "max_rss_kib": (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
                            if resource is not None else None),
        }
    elif task[0] == "Z":
        _, sigma, J, sing, z = task
        value = C._ttd_core_fiber0_optional_eval_root_f1qs(
            n, sigma, J, sing, z, bounded=True)
        return {
            "task": _key(task),
            "value": str(value),
            "elapsed_seconds": time.perf_counter() - started,
            "max_rss_kib": (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
                            if resource is not None else None),
        }
    elif task[0] == "S":
        (_, sz, em_c, inner_sigma, inner_J, inner_sing,
         inner_c, z) = task
        masses = \
            C._ttd_child_options_f1qs_optional_eval_mass_many_raw_stratum_bounded(
                sz, (1, 2), z, em_c, inner_sigma, inner_J,
                inner_sing, inner_c)
        return {
            "task": _key(task),
            "masses": {str(target): str(value)
                       for target, value in masses.items()},
            "elapsed_seconds": time.perf_counter() - started,
            "max_rss_kib": (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
                            if resource is not None else None),
        }
    elif task[0] == "A":
        _, sz, em_c, inner_sigma, inner_J, inner_sing, z = task
        masses = \
            C._ttd_child_options_f1qs_optional_eval_mass_many_raw_root_stratum_bounded(
                sz, (1, 2), z, em_c, inner_sigma, inner_J,
                inner_sing)
        return {
            "task": _key(task),
            "masses": {str(target): str(value)
                       for target, value in masses.items()},
            "elapsed_seconds": time.perf_counter() - started,
            "max_rss_kib": (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
                            if resource is not None else None),
        }
    else:  # pragma: no cover
        raise ValueError(task)
    return {
        "task": _key(task),
        "polynomial": [str(x) for x in poly],
        "elapsed_seconds": time.perf_counter() - started,
        "max_rss_kib": (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
                        if resource is not None else None),
    }


def _tasks(n, whole_results):
    tasks = []
    for sigma, J, sing in C._ttd_core_fiber1_optional_tasks(n):
        if _key((sigma, J, sing)) in whole_results:
            continue
        m = 1 + sigma + sing + J
        if J != 1:
            tasks.extend(("R", sigma, J, sing, outer_c)
                         for outer_c in range(m))
            continue
        for outer_c in range(m):
            count = C._ttd_core_fiber1_optional_signature_count_c(
                n, sigma, J, sing, outer_c)
            for signature_index in range(count):
                for em_c, inner_sigma, inner_J, inner_sing in \
                        C._ttd_core_fiber1_optional_signature_inner_tasks(
                            n, sigma, sing):
                    inner_m = 1 + inner_sigma + inner_sing + inner_J
                    tasks.extend(
                        ("I", sigma, sing, outer_c, signature_index, em_c,
                         inner_sigma, inner_J, inner_sing, inner_c)
                        for inner_c in range(inner_m + 1))
            C._ttd_core_fiber1_optional_signature_rows_c.cache_clear()
            C._ffd_R_orbit_table_f1q_c.cache_clear()
    return tuple(tasks)


def _zero_extra_tasks(n, whole_results):
    """Every root focus layer; no one-child derivative split is needed."""
    tasks = []
    for sigma, J, sing in C._ttd_core_fiber1_optional_tasks(n):
        if _key((sigma, J, sing)) in whole_results:
            continue
        m = 1 + sigma + sing + J
        tasks.extend(("R", sigma, J, sing, outer_c)
                     for outer_c in range(m))
    return tuple(tasks)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--n", type=int, required=True)
    parser.add_argument(
        "--extra", type=int, choices=(0, 1), default=1,
        help="fiber extra-label count (default: one-extra frontier)")
    parser.add_argument(
        "--workers", type=int, default=1,
        help="worker processes; use 0 for an in-process diagnostic run")
    parser.add_argument("--checkpoint", required=True)
    parser.add_argument("--output")
    parser.add_argument("--import-whole-checkpoint")
    parser.add_argument(
        "--root",
        help="restrict this invocation to one sigma:J:sing root stratum")
    parser.add_argument(
        "--band",
        help="restrict to one child_total:J band, sharing child tables")
    parser.add_argument("--list-pending", action="store_true")
    parser.add_argument(
        "--max-cells", type=int,
        help="process at most this many pending cells before exiting")
    args = parser.parse_args()

    state = {"n": args.n, "extra": args.extra, "focus_split": True,
             "results": {}, "signature_results": {},
             "composition_results": {}, "inner_results": {},
             "eval_results": {},
             "root_eval_results": {},
             "child_stratum_results": {},
             "child_root_stratum_results": {},
             "failures": {}, "whole_results": {}}
    if os.path.exists(args.checkpoint):
        with open(args.checkpoint, encoding="utf-8") as fh:
            state = json.load(fh)
        if (state.get("n") != args.n
                or state.get("extra", 1) != args.extra
                or not state.get("focus_split")):
            raise ValueError("checkpoint does not match focus-split campaign")
    results = state.setdefault("results", {})
    signature_results = state.setdefault("signature_results", {})
    composition_results = state.setdefault("composition_results", {})
    inner_results = state.setdefault("inner_results", {})
    eval_results = state.setdefault("eval_results", {})
    root_eval_results = state.setdefault("root_eval_results", {})
    child_stratum_results = state.setdefault("child_stratum_results", {})
    child_root_stratum_results = state.setdefault(
        "child_root_stratum_results", {})
    failures = state.setdefault("failures", {})
    whole_results = state.setdefault("whole_results", {})
    # Repair checkpoints written by the first scalar-stratum prototype,
    # whose generic record branch classified S rows as ordinary R cells.
    for old_key in tuple(results):
        if old_key.startswith("S:") and "masses" in results[old_key]:
            child_stratum_results[old_key] = results.pop(old_key)

    if args.import_whole_checkpoint:
        if args.extra != 1:
            raise ValueError("whole-checkpoint import is only valid at extra=1")
        with open(args.import_whole_checkpoint, encoding="utf-8") as fh:
            imported = json.load(fh)
        if imported.get("n") != args.n:
            raise ValueError((imported.get("n"), args.n))
        for old_key, row in imported.get("whole_results", {}).items():
            whole_results[old_key] = row
        # A completed unsplit stratum has signature index -1.
        for old_key, row in imported.get("results", {}).items():
            parts = old_key.split(":")
            if len(parts) == 4 and parts[-1] == "-1":
                whole_results[":".join(parts[:3])] = row

    tasks = (_zero_extra_tasks(args.n, whole_results)
             if args.extra == 0 else _tasks(args.n, whole_results))
    if args.root and args.band:
        raise ValueError("--root and --band are mutually exclusive")
    root_filter = None
    band_filter = None
    scalar_root = False
    if args.root:
        try:
            root_filter = tuple(map(int, args.root.split(":")))
        except ValueError as exc:
            raise ValueError("--root must have the form sigma:J:sing") from exc
        if len(root_filter) != 3:
            raise ValueError("--root must have the form sigma:J:sing")
        tasks = tuple(
            task for task in tasks
            if tuple(task[1:4]) == root_filter)
        if args.extra == 0 and root_filter[1] == 0:
            sigma, _J, sing = root_filter
            if sigma + sing != args.n - 1:
                raise ValueError((args.n, root_filter))
            root_key = _key(root_filter)
            if root_key not in whole_results:
                value = (math.comb(args.n - 1, sigma)
                         * C.count_labeled_flat_p_marked_closed(
                             args.n, sigma))
                polynomial = (0,) * sigma + (value,)
                whole_results[root_key] = {
                    "task": root_key,
                    "polynomial": [str(x) for x in polynomial],
                    "elapsed_seconds": 0.0,
                    "max_rss_kib": None,
                    "method": "closed-flat-level",
                }
                _atomic_json(args.checkpoint, state)
            print(json.dumps({"event": "root-complete",
                              "root": args.root,
                              "method": "closed-flat-level"}),
                  flush=True)
            return
        if (args.extra == 0 and root_filter[1] == 1
                and args.n - 1 - root_filter[0] - root_filter[2] >= 9):
            root_key = _key(root_filter)
            if root_key in whole_results:
                print(json.dumps({"event": "root-complete",
                                  "root": args.root,
                                  "method": "scalar-interpolation"}),
                      flush=True)
                return
            sigma, J, sing = root_filter
            scalar_root = True
            child_size = args.n - 1 - sigma - sing
            scalar_tasks = []
            for z in C._ttd_fiber1_optional_eval_nodes(args.n - 1):
                for em_c in (0, 1):
                    for inner_sigma, inner_J, inner_sing in \
                            C._ttd_W_f1q_optional_tasks(child_size, em_c):
                        inner_m = 1 + inner_sigma + inner_sing + inner_J
                        scalar_tasks.append(
                            ("A", child_size, em_c, inner_sigma, inner_J,
                             inner_sing, z))
            tasks = tuple(scalar_tasks)
    elif args.band:
        try:
            band_filter = tuple(map(int, args.band.split(":")))
        except ValueError as exc:
            raise ValueError("--band must have the form child_total:J") \
                from exc
        if len(band_filter) != 2:
            raise ValueError("--band must have the form child_total:J")
        child_total, child_count = band_filter
        tasks = tuple(
            task for task in tasks
            if (args.n - 1 - task[1] - task[3], task[2])
            == (child_total, child_count))
    pending = []
    auto_zero_changed = False
    for task in tasks:
        if task[0] == "A":
            key = _key(task)
            (_, _sz, em_c, inner_sigma, inner_J, _inner_sing, z) = task
            mark_degree = em_c + inner_sigma + inner_J
            if mark_degree == 0 or z == 0:
                replacement = {
                    "task": key,
                    "masses": {"1": "0", "2": "0"},
                    "elapsed_seconds": 0.0,
                    "max_rss_kib": None,
                    "method": ("optional-constant-cancellation"
                               if mark_degree == 0 else
                               "positive-mark-degree"),
                }
                if child_root_stratum_results.get(key) != replacement:
                    child_root_stratum_results[key] = replacement
                    auto_zero_changed = True
            elif key not in child_root_stratum_results:
                pending.append(task)
            continue
        if task[0] == "S":
            key = _key(task)
            (_, _sz, em_c, inner_sigma, inner_J, _inner_sing,
             _inner_c, z) = task
            mark_degree = em_c + inner_sigma + inner_J
            if mark_degree == 0:
                replacement = {
                    "task": key,
                    "masses": {"1": "0", "2": "0"},
                    "elapsed_seconds": 0.0,
                    "max_rss_kib": None,
                    "method": "optional-constant-cancellation",
                }
                if child_stratum_results.get(key) != replacement:
                    child_stratum_results[key] = replacement
                    auto_zero_changed = True
                continue
            if key in child_stratum_results:
                continue
            if z == 0:
                child_stratum_results[key] = {
                    "task": key,
                    "masses": {"1": "0", "2": "0"},
                    "elapsed_seconds": 0.0,
                    "max_rss_kib": None,
                    "method": "positive-mark-degree",
                }
                auto_zero_changed = True
            else:
                pending.append(task)
            continue
        if task[0] == "Z":
            if _key(task) not in root_eval_results:
                pending.append(task)
            continue
        if _key(task) in results:
            continue
        if task[0] != "R":
            pending.append(task)
            continue
        _, sigma, J, sing, outer_c = task
        count = C._ttd_core_fiber1_optional_signature_count_c_f1qs(
            args.n, sigma, J, sing, outer_c)
        if count == 0:
            key = _key(task)
            results[key] = {
                "task": key, "polynomial": ["0"],
                "elapsed_seconds": 0.0, "max_rss_kib": None,
                "signature_count": 0,
            }
            continue
        sz_rem = args.n - 1 - sigma - sing
        child_sizes = C._ttd_child_size_compositions(sz_rem, J)
        for signature_index in range(count):
            signature = ("Q", sigma, J, sing, outer_c,
                         signature_index)
            if _key(signature) in signature_results:
                continue
            if args.extra == 0 and J == 1 and sz_rem >= 9:
                for inner in \
                        C._ttd_core_fiber1_optional_signature_inner_tasks(
                            args.n, sigma, sing):
                    em_c, inner_sigma, inner_J, inner_sing = inner
                    inner_m = 1 + inner_sigma + inner_sing + inner_J
                    for inner_c in range(inner_m + 1):
                        candidate = (
                            "I", sigma, sing, outer_c, signature_index,
                            *inner, inner_c)
                        candidate_key = _key(candidate)
                        if candidate_key in inner_results:
                            continue
                        # An optional child must contain at least one
                        # selected mark.  With no marked entry, no sigma
                        # marks, and no marked child blocks, this complete
                        # inner family is identically zero; avoid rebuilding
                        # its focus table once per child-count layer.
                        if em_c + inner_sigma + inner_J == 0:
                            inner_results[candidate_key] = {
                                "task": candidate_key,
                                "polynomial": ["0"],
                                "elapsed_seconds": 0.0,
                                "max_rss_kib": None,
                                "method": "no-selected-mark",
                            }
                            auto_zero_changed = True
                        else:
                            nodes = C._ttd_fiber1_optional_eval_nodes(
                                args.n - 1)
                            pending.extend(
                                ("E", *candidate[1:], z)
                                for z in nodes
                                if _key(("E", *candidate[1:], z))
                                not in eval_results)
            else:
                pending.extend(
                    ("P", sigma, J, sing, outer_c, signature_index, *sizes)
                    for sizes in child_sizes
                    if _key(("P", sigma, J, sing, outer_c,
                             signature_index, *sizes))
                    not in composition_results)
    # Childless root strata use no recursive child allocator and are both
    # safer and cheaper.  Finish them before the few genuinely recursive
    # J >= 2 roots so a partial checkpoint maximizes reusable root
    # polynomials for the scalar-interpolation fallback.
    pending.sort(key=lambda task: (
        0 if task[0] in ("A", "S") else
        (1 if task[0] in ("R", "Q") and task[2] == 0 else 2),
        tuple(task[1:-1]) if task[0] in ("A", "S") else (),
        (0 if task[-1] == 0 else 1, abs(task[-1]), task[-1])
        if task[0] in ("A", "S") else (0, 0, 0),
        _key(task)))
    if auto_zero_changed:
        _atomic_json(args.checkpoint, state)
    if args.list_pending:
        print(json.dumps({"total": len(tasks), "complete": len(results),
                          "signature_complete": len(signature_results),
                          "composition_complete": len(composition_results),
                          "pending": len(pending),
                          "whole": len(whole_results)}))
        return
    if args.max_cells is not None:
        if args.max_cells < 1:
            raise ValueError("--max-cells must be positive")
        pending = pending[:args.max_cells]
    print(json.dumps({"event": "resume", "n": args.n,
                      "total": len(tasks), "complete": len(results),
                      "pending": len(pending),
                      "whole": len(whole_results)}), flush=True)

    def assemble_root(sigma, J, sing, outer_c):
        count = C._ttd_core_fiber1_optional_signature_count_c_f1qs(
            args.n, sigma, J, sing, outer_c)
        signature_tasks = [
            ("Q", sigma, J, sing, outer_c, index)
            for index in range(count)]
        if not all(_key(candidate) in signature_results
                   for candidate in signature_tasks):
            return
        polynomial = ()
        elapsed = 0.0
        peak = 0
        for candidate in signature_tasks:
            item = signature_results[_key(candidate)]
            polynomial = C._ff_poly_add(
                polynomial, tuple(map(int, item["polynomial"])))
            elapsed += item["elapsed_seconds"]
            peak = max(peak, item["max_rss_kib"] or 0)
        parent = ("R", sigma, J, sing, outer_c)
        parent_key = _key(parent)
        results[parent_key] = {
            "task": parent_key,
            "polynomial": [str(value) for value in polynomial],
            "elapsed_seconds": elapsed,
            "max_rss_kib": peak or None,
            "signature_count": count,
        }
        print(json.dumps({"event": "cell", **results[parent_key]},
                         sort_keys=True), flush=True)

    def record(task, row=None, exc=None):
        key = _key(task)
        if exc is not None:
            failures[key] = {"exception": type(exc).__name__,
                             "message": str(exc)}
            print(json.dumps({"event": "failure", "task": key,
                              **failures[key]}), flush=True)
        elif task[0] not in ("Q", "P", "I", "E", "Z", "S", "A"):
            results[key] = row
            failures.pop(key, None)
            print(json.dumps({"event": "cell", **row},
                             sort_keys=True), flush=True)
        elif task[0] == "Q":
            signature_results[key] = row
            failures.pop(key, None)
            print(json.dumps({"event": "signature", **row},
                             sort_keys=True), flush=True)
            _, sigma, J, sing, outer_c, _signature_index = task
            assemble_root(sigma, J, sing, outer_c)
        elif task[0] == "P":
            composition_results[key] = row
            failures.pop(key, None)
            print(json.dumps({"event": "composition", **row},
                             sort_keys=True), flush=True)
            (_, sigma, J, sing, outer_c, signature_index,
             *_child_sizes) = task
            sz_rem = args.n - 1 - sigma - sing
            composition_tasks = [
                ("P", sigma, J, sing, outer_c, signature_index, *sizes)
                for sizes in C._ttd_child_size_compositions(sz_rem, J)]
            if all(_key(candidate) in composition_results
                   for candidate in composition_tasks):
                polynomial = ()
                elapsed = 0.0
                peak = 0
                for candidate in composition_tasks:
                    item = composition_results[_key(candidate)]
                    polynomial = C._ff_poly_add(
                        polynomial, tuple(map(int, item["polynomial"])))
                    elapsed += item["elapsed_seconds"]
                    peak = max(peak, item["max_rss_kib"] or 0)
                signature = ("Q", sigma, J, sing, outer_c,
                             signature_index)
                signature_key = _key(signature)
                signature_results[signature_key] = {
                    "task": signature_key,
                    "polynomial": [str(value) for value in polynomial],
                    "elapsed_seconds": elapsed,
                    "max_rss_kib": peak or None,
                    "composition_count": len(composition_tasks),
                }
                print(json.dumps({"event": "signature",
                                  **signature_results[signature_key]},
                                 sort_keys=True), flush=True)
                assemble_root(sigma, J, sing, outer_c)
        elif task[0] == "A":
            child_root_stratum_results[key] = row
            failures.pop(key, None)
            print(json.dumps({"event": "child-root-stratum", **row},
                             sort_keys=True), flush=True)
        elif task[0] == "S":
            child_stratum_results[key] = row
            failures.pop(key, None)
            print(json.dumps({"event": "child-stratum", **row},
                             sort_keys=True), flush=True)
        elif task[0] == "Z":
            root_eval_results[key] = row
            failures.pop(key, None)
            print(json.dumps({"event": "root-evaluation", **row},
                             sort_keys=True), flush=True)
            _, sigma, J, sing, _z = task
            nodes = C._ttd_fiber1_optional_eval_nodes(args.n - 1)
            evaluation_tasks = [("Z", sigma, J, sing, z) for z in nodes]
            if all(_key(candidate) in root_eval_results
                   for candidate in evaluation_tasks):
                values = tuple(
                    int(root_eval_results[_key(candidate)]["value"])
                    for candidate in evaluation_tasks)
                polynomial = C._ttd_interpolate_integer_polynomial(
                    nodes, values)
                elapsed = sum(
                    root_eval_results[_key(candidate)]["elapsed_seconds"]
                    for candidate in evaluation_tasks)
                peak = max(
                    (root_eval_results[_key(candidate)]["max_rss_kib"] or 0)
                    for candidate in evaluation_tasks)
                root_key = _key((sigma, J, sing))
                whole_results[root_key] = {
                    "task": root_key,
                    "polynomial": [str(value) for value in polynomial],
                    "elapsed_seconds": elapsed,
                    "max_rss_kib": peak or None,
                    "evaluation_count": len(evaluation_tasks),
                    "method": "scalar-interpolation",
                }
                print(json.dumps({"event": "whole-root",
                                  **whole_results[root_key]},
                                 sort_keys=True), flush=True)
        elif task[0] == "E":
            eval_results[key] = row
            failures.pop(key, None)
            print(json.dumps({"event": "evaluation", **row},
                             sort_keys=True), flush=True)
            inner = ("I", *task[1:-1])
            nodes = C._ttd_fiber1_optional_eval_nodes(args.n - 1)
            evaluation_tasks = [("E", *inner[1:], z) for z in nodes]
            if all(_key(candidate) in eval_results
                   for candidate in evaluation_tasks):
                values = tuple(int(eval_results[_key(candidate)]["value"])
                               for candidate in evaluation_tasks)
                polynomial = C._ttd_interpolate_integer_polynomial(
                    nodes, values)
                elapsed = sum(
                    eval_results[_key(candidate)]["elapsed_seconds"]
                    for candidate in evaluation_tasks)
                peak = max(
                    (eval_results[_key(candidate)]["max_rss_kib"] or 0)
                    for candidate in evaluation_tasks)
                inner_row = {
                    "task": _key(inner),
                    "polynomial": [str(value) for value in polynomial],
                    "elapsed_seconds": elapsed,
                    "max_rss_kib": peak or None,
                    "evaluation_count": len(evaluation_tasks),
                    "method": "scalar-interpolation",
                }
                inner_results[_key(inner)] = inner_row
                print(json.dumps({"event": "inner", **inner_row},
                                 sort_keys=True), flush=True)
                (_, sigma, sing, outer_c, signature_index,
                 _em_c, _inner_sigma, _inner_J, _inner_sing,
                 _inner_c) = inner
                inner_tasks = []
                for inner_spec in \
                        C._ttd_core_fiber1_optional_signature_inner_tasks(
                            args.n, sigma, sing):
                    em_i, sigma_i, J_i, sing_i = inner_spec
                    inner_m = 1 + sigma_i + sing_i + J_i
                    inner_tasks.extend(
                        ("I", sigma, sing, outer_c, signature_index,
                         *inner_spec, inner_c)
                        for inner_c in range(inner_m + 1))
                if all(_key(candidate) in inner_results
                       for candidate in inner_tasks):
                    signature_poly = ()
                    signature_elapsed = 0.0
                    signature_peak = 0
                    for candidate in inner_tasks:
                        item = inner_results[_key(candidate)]
                        signature_poly = C._ff_poly_add(
                            signature_poly,
                            tuple(map(int, item["polynomial"])))
                        signature_elapsed += item["elapsed_seconds"]
                        signature_peak = max(
                            signature_peak, item["max_rss_kib"] or 0)
                    signature = (
                        "Q", sigma, 1, sing, outer_c, signature_index)
                    signature_key = _key(signature)
                    signature_results[signature_key] = {
                        "task": signature_key,
                        "polynomial": [str(value)
                                       for value in signature_poly],
                        "elapsed_seconds": signature_elapsed,
                        "max_rss_kib": signature_peak or None,
                        "inner_count": len(inner_tasks),
                    }
                    print(json.dumps(
                        {"event": "signature",
                         **signature_results[signature_key]},
                        sort_keys=True), flush=True)
                    assemble_root(sigma, 1, sing, outer_c)
        else:
            inner_results[key] = row
            failures.pop(key, None)
            print(json.dumps({"event": "inner", **row},
                             sort_keys=True), flush=True)
            (_, sigma, sing, outer_c, signature_index,
             _em_c, _inner_sigma, _inner_J, _inner_sing,
             _inner_c) = task
            inner_tasks = []
            for inner in C._ttd_core_fiber1_optional_signature_inner_tasks(
                    args.n, sigma, sing):
                em_c, inner_sigma, inner_J, inner_sing = inner
                inner_m = 1 + inner_sigma + inner_sing + inner_J
                inner_tasks.extend(
                    ("I", sigma, sing, outer_c, signature_index,
                     *inner, inner_c)
                    for inner_c in range(inner_m + 1))
            if all(_key(candidate) in inner_results
                   for candidate in inner_tasks):
                polynomial = ()
                elapsed = 0.0
                peak = 0
                for candidate in inner_tasks:
                    item = inner_results[_key(candidate)]
                    polynomial = C._ff_poly_add(
                        polynomial, tuple(map(int, item["polynomial"])))
                    elapsed += item["elapsed_seconds"]
                    peak = max(peak, item["max_rss_kib"] or 0)
                signature = ("Q", sigma, 1, sing, outer_c,
                             signature_index)
                signature_key = _key(signature)
                signature_results[signature_key] = {
                    "task": signature_key,
                    "polynomial": [str(value) for value in polynomial],
                    "elapsed_seconds": elapsed,
                    "max_rss_kib": peak or None,
                    "inner_count": len(inner_tasks),
                }
                print(json.dumps({"event": "signature",
                                  **signature_results[signature_key]},
                                 sort_keys=True), flush=True)
                assemble_root(sigma, 1, sing, outer_c)
        _atomic_json(args.checkpoint, state)

    if args.workers == 0:
        for task in pending:
            if ((task[0] == "S"
                 and _key(task) in child_stratum_results)
                    or (task[0] == "A"
                        and _key(task) in child_root_stratum_results)):
                continue
            try:
                row = _cell((args.n, task, args.extra))
            except BaseException as exc:
                record(task, exc=exc)
            else:
                record(task, row=row)
    else:
        with concurrent.futures.ProcessPoolExecutor(
                max_workers=args.workers) as pool:
            todo = {pool.submit(_cell, (args.n, task, args.extra)): task
                    for task in pending}
            for future in concurrent.futures.as_completed(todo):
                task = todo[future]
                try:
                    row = future.result()
                except BaseException as exc:
                    record(task, exc=exc)
                else:
                    record(task, row=row)

    if scalar_root:
        root_key = _key(root_filter)
        missing_scalar = [task for task in tasks
                          if _key(task) not in child_root_stratum_results]
        if missing_scalar:
            print(json.dumps({"event": "incomplete",
                              "missing": len(missing_scalar)}),
                  flush=True)
            return
        sigma, J, sing = root_filter
        child_size = args.n - 1 - sigma - sing
        nodes = C._ttd_fiber1_optional_eval_nodes(args.n - 1)
        raw_by_z = {}
        for z in nodes:
            raw = {1: 0, 2: 0}
            for task in tasks:
                if task[-1] != z:
                    continue
                row = child_root_stratum_results[_key(task)]
                for target in raw:
                    raw[target] += int(row["masses"][str(target)])
            raw_by_z[z] = raw
        m = 1 + sigma + sing + J
        target_weights = {}
        for outer_c in range(m):
            for ts, (count, _own_sum, return_sum) in \
                    C._ffd_R_orbit_table_f1qs_c(
                        m, J, sigma, outer_c).items():
                assert return_sum == 0 and len(ts) == 1
                target_weights[ts[0]] = \
                    target_weights.get(ts[0], 0) + count
        root_lf = (math.comb(args.n - 1, sigma)
                   * math.comb(args.n - 1 - sigma, sing))
        values = []
        for z in nodes:
            child_masses = {
                target: raw_by_z[z][target] - raw_by_z[0][target]
                for target in raw_by_z[z]}
            values.append(
                root_lf * z ** sigma
                * sum(weight * child_masses[target]
                      for target, weight in target_weights.items()))
        polynomial = C._ttd_interpolate_integer_polynomial(
            nodes, tuple(values))
        elapsed = sum(
            child_root_stratum_results[_key(task)]["elapsed_seconds"]
            for task in tasks)
        peak = max(
            (child_root_stratum_results[_key(task)]["max_rss_kib"] or 0)
            for task in tasks)
        whole_results[root_key] = {
            "task": root_key,
            "polynomial": [str(value) for value in polynomial],
            "elapsed_seconds": elapsed,
            "max_rss_kib": peak or None,
            "evaluation_count": len(nodes),
            "child_stratum_count": len(tasks),
            "method": "scalar-stratum-interpolation",
        }
        _atomic_json(args.checkpoint, state)
        print(json.dumps({"event": "whole-root",
                          **whole_results[root_key]},
                         sort_keys=True), flush=True)
        print(json.dumps({"event": "root-complete", "root": args.root,
                          "method": "scalar-stratum-interpolation"}),
              flush=True)
        return

    missing = [task for task in tasks if _key(task) not in results]
    if missing:
        print(json.dumps({"event": "incomplete", "missing": len(missing)}),
              flush=True)
        return
    if root_filter is not None or band_filter is not None:
        payload = ({"event": "root-complete", "root": args.root}
                   if root_filter is not None else
                   {"event": "band-complete", "band": args.band})
        print(json.dumps(payload), flush=True)
        return

    total = ()
    for sigma, J, sing in C._ttd_core_fiber1_optional_tasks(args.n):
        whole = whole_results.get(_key((sigma, J, sing)))
        if whole is not None:
            total = C._ff_poly_add(
                total, tuple(map(int, whole["polynomial"])))
            continue
        numerator = ()
        m = 1 + sigma + sing + J
        # Every non-imported layer is assembled into an R cell from its
        # signature/composition children before reaching this point.  The
        # former J == 1 branch referenced the superseded inner-task layout
        # and was therefore invalid for both the composition split and the
        # zero-extra specialization.
        for outer_c in range(m):
            row = results[_key(("R", sigma, J, sing, outer_c))]
            numerator = C._ff_poly_add(
                numerator, tuple(map(int, row["polynomial"])))
        divisor = math.factorial(J)
        divided = []
        for value in numerator:
            q, r = divmod(value, divisor)
            assert r == 0, (sigma, J, sing)
            divided.append(q)
        total = C._ff_poly_add(total, tuple(divided))

    signed = sum((-1) ** p * Fraction(args.n * total[p], p + 1)
                 for p in range(1, len(total)))
    assert signed.denominator == 1, signed
    payload = {"event": "result", "n": args.n, "extra": args.extra,
               "polynomial": [str(x) for x in total],
               "signed": str(signed.numerator)}
    state.update(payload)
    _atomic_json(args.checkpoint, state)
    if args.output:
        _atomic_json(args.output, payload)
    print(json.dumps(payload, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
