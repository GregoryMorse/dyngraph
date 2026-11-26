"""Compute one valid-header moment for bounded server campaigns.

The historical filename is retained because order 11 was the first frontier;
``--n`` now makes the checkpointed driver reusable at later orders.
"""

import argparse
import gc
import json
import os
import sys
import time
from math import comb

try:
  import resource
except ImportError:                     # Windows artifact verification
  resource = None

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
  sys.path.insert(0, ROOT)

import rfg_enum.core as C


def max_rss_kib():
  return (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
          if resource is not None else 0)


def _load_checkpoint(path, n, s):
  if not path or not os.path.exists(path):
    return {}
  with open(path, encoding="utf-8") as fh:
    row = json.load(fh)
  if row.get("n") != n or row.get("s") != s:
    raise ValueError((path, row.get("n"), row.get("s"), n, s))
  return {int(c): int(v) for c, v in row.get("strata", {}).items()}


def _save_checkpoint(path, n, s, strata):
  if not path:
    return
  tmp = path + ".tmp"
  with open(tmp, "w", encoding="utf-8") as fh:
    json.dump({"n": n, "s": s,
               "strata": {str(c): str(v)
                           for c, v in sorted(strata.items())}},
              fh, indent=2, sort_keys=True)
    fh.write("\n")
  os.replace(tmp, path)


def moment_with_progress(n, s, checkpoint_path=None, bounded_one_extra=False):
  """The production moment sum, with one durable line per core stratum."""
  saved = _load_checkpoint(checkpoint_path, n, s)
  total = 0
  for c in range(s, n):
    stratum_started = time.time()
    mode = "truncated_fiber_polynomial"
    if c in saved:
      contribution = saved[c]
      degree_states = None
      mode = "checkpoint"
    elif n - c == 1:
      # The one-free-label fiber depends on a core only through
      # sum_d 3**d.  Its tower quotient avoids retaining complete degree
      # multisets, which was the dominant R_3(11) memory wall at c=10.
      fiber_sum = C.count_labeled_s_core_fiber1_quotient(
          c, s, bounded=bounded_one_extra)
      degree_states = None
      mode = "fiber1_complete_quotient"
    else:
      fiber_sum = C.count_labeled_s_core_fiber(c, s, n - c)
      degree_states = None
    if mode != "checkpoint":
      contribution = comb(n - s, c - s) * fiber_sum
      saved[c] = contribution
      _save_checkpoint(checkpoint_path, n, s, saved)
    total += contribution
    print(json.dumps({
        "event": "stratum",
        "n": n,
        "s": s,
        "c": c,
        "degree_states": degree_states,
        "mode": mode,
        "contribution": str(contribution),
        "partial": str(total),
        "elapsed_seconds": time.time() - stratum_started,
        "max_rss_kib": max_rss_kib(),
    }, sort_keys=True), flush=True)
    if mode != "checkpoint":
      C.clear_ttd_fiber_caches()
  top = C.count_labeled_s_cores(n, s)
  total += top
  print(json.dumps({
      "event": "stratum",
      "n": n,
      "s": s,
      "c": n,
      "degree_states": 1,
      "contribution": str(top),
      "partial": str(total),
      "elapsed_seconds": 0.0,
      "max_rss_kib": max_rss_kib(),
  }, sort_keys=True), flush=True)
  return total


def main():
  parser = argparse.ArgumentParser()
  parser.add_argument("--n", type=int, default=11)
  parser.add_argument("--s", type=int, required=True)
  parser.add_argument("--checkpoint")
  parser.add_argument("--bounded-one-extra", action="store_true",
                      help="trade some recomputation for a lower peak RSS")
  args = parser.parse_args()
  if not 2 <= args.s < args.n:
    parser.error("require 2 <= s < n")
  # The recurrence builds only acyclic tuple/dict/list objects.  Cyclic GC
  # was a visible hot frame in live samples and cannot reclaim these states;
  # reference counting remains active.
  gc.disable()
  started = time.time()
  value = moment_with_progress(args.n, args.s, args.checkpoint,
                               args.bounded_one_extra)
  print(json.dumps({
    "event": "result",
    "n": args.n,
    "s": args.s,
    "value": str(value),
    "elapsed_seconds": time.time() - started,
    "max_rss_kib": max_rss_kib(),
  }, sort_keys=True), flush=True)


if __name__ == "__main__":
  main()
