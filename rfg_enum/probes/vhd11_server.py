"""Compute the order-11 valid-header moments, serially and checkpointed.

The rooted-tree orbit algorithm shares its shape/profile tables across the
nine interior moments, so one process is preferable to independent jobs.
Each completed R_s(11) is written atomically before the next moment starts.
Run from a checkout root with, for example,

    python -u -B rfg_enum/probes/vhd11_server.py
"""

import json
import gc
import math
import os
import resource
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
  sys.path.insert(0, ROOT)

import rfg_enum.core as C

N = 11
CKPT = os.environ.get("RFG_VHD11_CHECKPOINT",
                      os.path.join(HERE, "vhd11_partial.json"))


def _save(values):
  tmp = CKPT + ".tmp"
  with open(tmp, "w", encoding="utf-8") as fh:
    json.dump({str(k): str(v) for k, v in sorted(values.items())}, fh,
              indent=2, sort_keys=True)
    fh.write("\n")
  os.replace(tmp, CKPT)


def main():
  # Heavy DP states are acyclic; avoid repeated, unproductive cyclic scans.
  gc.disable()
  values = {}
  if os.path.exists(CKPT):
    with open(CKPT, encoding="utf-8") as fh:
      values = {int(k): int(v) for k, v in json.load(fh).items()}
    print("resumed:", sorted(values), flush=True)

  for s in range(N - 1, 1, -1):
    if s in values:
      continue
    started = time.time()
    value = C.count_labeled_strong_s_valid(N, s)
    values[s] = value
    _save(values)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"R_{s}({N}) = {value}  "
          f"[{time.time() - started:.1f}s; peak_rss={rss} KiB]", flush=True)

  print("R_2..R_10(11):", [values[s] for s in range(2, N)], flush=True)
  moments = {1: C.count_labeled_reducible_strong(N),
             N: C.count_all_valid_flat_composition(N), **values}
  binomial_moments = [C._strong_labeled(N)] + [
    math.comb(N, s) * moments[s] for s in range(1, N + 1)]
  dist = [sum((-1) ** (s - j) * math.comb(s, j) *
              binomial_moments[s] for s in range(j, N + 1))
          for j in range(N + 1)]
  assert all(v >= 0 for v in dist), dist
  assert dist[1] == 0, dist
  assert sum(dist) == binomial_moments[0]
  assert dist[N] == moments[N]
  print("N_0..N_11(11):", dist, flush=True)
  print("V_some(11) =", sum(dist[1:]), flush=True)
  print("VHD11-DONE", flush=True)


if __name__ == "__main__":
  main()
