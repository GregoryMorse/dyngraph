"""Recompute one self-core term with timing for frontier campaigns."""

import argparse
import gc
import json
import os
import sys
import time

try:
  import resource
except ImportError:
  resource = None

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
  sys.path.insert(0, ROOT)

import rfg_enum.core as C


def main():
  parser = argparse.ArgumentParser()
  parser.add_argument("--n", type=int, required=True)
  args = parser.parse_args()
  if args.n < 2:
    parser.error("require n >= 2")
  gc.disable()
  started = time.time()
  # Override the historical seed dictionary: this driver is specifically a
  # recurrence recomputation and new-frontier tool.
  value = C.count_labeled_selfcores(args.n, {})
  cache_hits, cache_misses, cache_size = C._sc_fsum_cache_info()
  print(json.dumps({
      "n": args.n,
      "value": str(value),
      "elapsed_seconds": time.time() - started,
      "max_rss_kib": (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
                      if resource is not None else 0),
      "boundary_cache_hits": cache_hits,
      "boundary_cache_misses": cache_misses,
      "boundary_cache_size": cache_size,
      "boundary_contexts": len(C._sc_fsum_contexts),
  }, sort_keys=True), flush=True)


if __name__ == "__main__":
  main()
