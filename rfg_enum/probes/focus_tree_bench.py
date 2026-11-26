"""Reproduce the rooted-tree orbit-compression assembly benchmarks."""

import argparse
import hashlib
import json
import os
import sys
import time

try:
  import resource
except ImportError:                       # Windows: use /usr/bin/time externally
  resource = None

if __package__ in (None, ""):
  sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(
    os.path.abspath(__file__)))))

from rfg_enum import core


def _digest(table):
  return hashlib.sha256(repr(sorted(table.items())).encode("ascii")).hexdigest()


def main():
  parser = argparse.ArgumentParser()
  parser.add_argument("--c", type=int, required=True)
  parser.add_argument("--ff", type=int, default=1)
  parser.add_argument("--rflag", type=int, default=0)
  parser.add_argument("--refined", action="store_true")
  parser.add_argument("--embits", type=lambda s: int(s, 0))
  args = parser.parse_args()
  embits = args.embits if args.embits is not None else (1 << args.c) - 1
  core._ff_state.clear()
  started = time.time()
  table = core._ffdp_solve(args.c, args.ff, embits, args.rflag,
                           args.refined)
  elapsed = time.time() - started
  table = {key: value for key, value in table.items() if value}
  print(json.dumps({
    "c": args.c,
    "ff": args.ff,
    "embits": embits,
    "rflag": args.rflag,
    "refined": args.refined,
    "tree_shapes": len(core._ff_rooted_tree_shapes(args.c + 1)),
    "profile_groups": len(core._ffdp_shape_groups(
      args.c, args.ff, args.rflag, args.refined)),
    "output_keys": len(table),
    "output_sum": sum(table.values()),
    "sha256": _digest(table),
    "elapsed_seconds": elapsed,
    "max_rss_kib": (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
                    if resource is not None else None),
  }, sort_keys=True))


if __name__ == "__main__":
  main()
