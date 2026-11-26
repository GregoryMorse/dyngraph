"""Checkpoint one scalar two-extra node after every top core stratum.

The checkpoint is append-only JSONL and is safe to resume after a memory
watchdog stops the process.  Pass the dyngraph checkout explicitly so the
same driver can run from a staging directory or the repository itself.
"""

import argparse
import json
import os
from pathlib import Path
import sys
import time


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("repository", type=Path)
    parser.add_argument("order", type=int)
    parser.add_argument("node", type=int)
    parser.add_argument("modulus", type=int)
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--trace-w", action="store_true")
    parser.add_argument("--force-eligible", action="store_true")
    parser.add_argument("--shape-min-width", type=int)
    parser.add_argument("--w-cache-dir", type=Path)
    parser.add_argument("--tree-cache-dir", type=Path)
    parser.add_argument("--implementation-dir", type=Path,
                        help="load experimental probe modules from this directory")
    args = parser.parse_args()
    if args.trace_w:
        os.environ["RFG_TRACE_W"] = "1"
    if args.force_eligible:
        os.environ["RFG_FORCE_SHAPE_ELIGIBLE"] = "1"
    if args.shape_min_width is not None:
        os.environ["RFG_SHAPE_MIN_WIDTH"] = str(args.shape_min_width)
    if args.w_cache_dir is not None:
        os.environ["RFG_W_CACHE_DIR"] = str(args.w_cache_dir.resolve())
    if args.tree_cache_dir is not None:
        os.environ["RFG_TREE_CACHE_DIR"] = str(args.tree_cache_dir.resolve())
    repo = args.repository.resolve()
    sys.path[:0] = ([str(args.implementation_dir.resolve())]
                    if args.implementation_dir else []) + [
                        str(repo / "rfg_enum" / "probes"), str(repo)]
    from rfg_enum import core
    import fiber2_colored_tower as fiber2

    fiber2.DIRECT_FOCUS = True
    fiber2.set_modulus(args.modulus)
    tasks = tuple(core._ttd_core_fiber1_optional_tasks(args.order))
    header = {"order": args.order, "node": args.node,
              "modulus": args.modulus, "task_count": len(tasks)}
    done = {}
    if args.checkpoint.exists():
        with args.checkpoint.open(encoding="utf-8") as stream:
            records = [json.loads(line) for line in stream if line.strip()]
        if not records or records[0] != header:
            raise ValueError("checkpoint metadata mismatch")
        for record in records[1:]:
            index = record["index"]
            if index in done or not 0 <= index < len(tasks):
                raise ValueError(("bad checkpoint index", index))
            if record["task"] != list(tasks[index]):
                raise ValueError(("bad checkpoint task", index))
            done[index] = record["value"]
    else:
        args.checkpoint.parent.mkdir(parents=True, exist_ok=True)
        with args.checkpoint.open("x", encoding="utf-8") as stream:
            stream.write(json.dumps(header) + "\n")

    print("START", header, "REUSED", len(done), flush=True)
    started = time.perf_counter()
    tag = (0, 0, False)
    for index, task in enumerate(tasks):
        if index in done:
            continue
        step_start = time.perf_counter()
        value = fiber2.core_stratum(args.order, *task, args.node).get(tag, 0)
        record = {"index": index, "task": task, "value": value,
                  "seconds": round(time.perf_counter() - step_start, 3)}
        with args.checkpoint.open("a", encoding="utf-8") as stream:
            stream.write(json.dumps(record) + "\n")
            stream.flush()
        done[index] = value
        print("STRATUM", index, list(task), value,
              record["seconds"], "ELAPSED",
              round(time.perf_counter() - started, 3), flush=True)
    result = sum(done.values()) % args.modulus
    print("NODE", args.node, result, "STRATA", len(done), "SECONDS",
          round(time.perf_counter() - started, 3), flush=True)


if __name__ == "__main__":
    main()
