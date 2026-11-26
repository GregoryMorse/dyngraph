"""Merge parallel order-11 moment logs and invert the completed distribution."""

import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
  sys.path.insert(0, ROOT)

import rfg_enum.core as C

CKPT = os.environ.get("RFG_VHD11_CHECKPOINT",
                      os.path.join(HERE, "vhd11_partial.json"))
LOG_DIR = os.environ.get("RFG_VHD11_LOG_DIR", HERE)
OUTPUT = os.environ.get("RFG_VHD11_OUTPUT",
                        os.path.join(HERE, "vhd11_complete.json"))


def _result_json(path):
  result = None
  with open(path, encoding="utf-8") as fh:
    for line in fh:
      line = line.strip()
      if line.startswith("{"):
        try:
          row = json.loads(line)
        except json.JSONDecodeError:
          continue
        if row.get("event") == "result" or "value" in row:
          result = row
  return result


def _save(values):
  tmp = CKPT + ".tmp"
  with open(tmp, "w", encoding="utf-8") as fh:
    json.dump({str(k): str(v) for k, v in sorted(values.items())}, fh,
              indent=2, sort_keys=True)
    fh.write("\n")
  os.replace(tmp, CKPT)


def _complete_one_moment_from_n1(values, n=11):
  """Use the independently proved N_1(n)=0 identity when one R_s is absent."""
  missing = [s for s in range(2, n) if s not in values]
  if len(missing) != 1:
    return None
  q = missing[0]
  moments = {1: C.count_labeled_reducible_strong(n),
             n: C.count_all_valid_flat_composition(n), **values}
  known = sum((-1) ** (s - 1) * s * math.comb(n, s) * moments[s]
              for s in range(1, n + 1) if s != q)
  coefficient = (-1) ** (q - 1) * q * math.comb(n, q)
  value, remainder = divmod(-known, coefficient)
  assert remainder == 0 and value >= 0, (q, known, coefficient)
  values[q] = value
  return q


def main():
  values = {}
  if os.path.exists(CKPT):
    with open(CKPT, encoding="utf-8") as fh:
      values.update({int(k): int(v) for k, v in json.load(fh).items()})
  for s in range(2, 11):
    for suffix in ("", "_new", "_bounded"):
      path = os.path.join(LOG_DIR, f"vhd11_s{s}{suffix}.log")
      if not os.path.exists(path):
        continue
      row = _result_json(path)
      if row is None:
        continue
      assert row["n"] == 11 and row["s"] == s, (path, row)
      values[s] = int(row["value"])
  inferred = _complete_one_moment_from_n1(values)
  _save(values)
  print("completed moments:", sorted(values))
  if inferred is not None:
    print("R_%d(11) inferred exactly from the proved N_1(11)=0 identity"
          % inferred)
  if len(values) != 9:
    return

  n = 11
  moments = {1: C.count_labeled_reducible_strong(n),
             n: C.count_all_valid_flat_composition(n), **values}
  B = [C._strong_labeled(n)] + [math.comb(n, s) * moments[s]
                                 for s in range(1, n + 1)]
  dist = [sum((-1) ** (s - j) * math.comb(s, j) * B[s]
              for s in range(j, n + 1)) for j in range(n + 1)]
  assert all(v >= 0 for v in dist), dist
  assert dist[1] == 0 and dist[n] == moments[n]
  assert sum(dist) == B[0]
  payload = {
      "n": n,
      "moments": {str(s): str(moments[s]) for s in range(1, n + 1)},
      "distribution": [str(v) for v in dist],
      "some_valid": str(sum(dist[1:])),
  }
  tmp = OUTPUT + ".tmp"
  with open(tmp, "w", encoding="utf-8") as fh:
    json.dump(payload, fh, indent=2, sort_keys=True)
    fh.write("\n")
  os.replace(tmp, OUTPUT)
  print("R_2..R_10(11):", [values[s] for s in range(2, n)])
  print("N_0..N_11(11):", dist)
  print("V_some(11) =", sum(dist[1:]))


if __name__ == "__main__":
  main()
