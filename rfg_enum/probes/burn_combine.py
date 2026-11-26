"""Combine burn_scan.c class counts into the unlabeled Burnside totals.

Usage: python3 burn_combine.py <n> <scan_log>

Reads the PART lines of a burn_scan run, checks the two zero-witnesses,
adds the closed-form identity terms, and divides by n! -- the native
counterpart of rfg_enum.core.count_nonisomorphic_by_burnside(n, family)
for the strong families (all_valid / uee, plus their loopy variants).
"""
import math
import re
import sys

from rfg_enum.core import (_permcount, count_all_valid_flat_composition,
                           count_labeled_strong_uee)


def main():
  n = int(sys.argv[1])
  classes = []
  done = False
  for line in open(sys.argv[2]):
    m = re.match(r"PART ([\d,]+) av=(\d+) uee=(\d+) uee_not_av=(\d+)"
                 r" av_over_bound=(\d+)", line)
    if m:
      part = tuple(int(x) for x in m.group(1).split(","))
      av, uee, unav, avob = (int(m.group(i)) for i in range(2, 6))
      assert unav == 0 and avob == 0, (part, unav, avob)
      classes.append((part, av, uee))
    if line.startswith("SCAN-DONE"):
      done = True
  nparts = sum(1 for _ in _partitions_count(n)) - 1
  assert done, "scan incomplete"
  assert len(classes) == nparts, (len(classes), nparts)
  ident = {"all_valid": count_all_valid_flat_composition(n),
           "uee": count_labeled_strong_uee(n)}
  fact = math.factorial(n)
  for fam, idx in (("all_valid", 1), ("uee", 2)):
    for loops in (False, True):
      total = ident[fam] << (n if loops else 0)
      for cls in classes:
        total += _permcount(cls[0]) * (cls[idx] << (len(cls[0]) if loops
                                                    else 0))
      q, r = divmod(total, fact)
      assert r == 0, (fam, loops, total)
      print("unlabeled %s%s(%d) = %d" % (fam, "_loops" if loops else "",
                                         n, q))
  print("COMBINE-DONE")


def _partitions_count(n, maxp=None):
  if maxp is None: maxp = n
  if n == 0:
    yield ()
    return
  for p in range(min(n, maxp), 0, -1):
    for rest in _partitions_count(n - p, p):
      yield (p,) + rest


if __name__ == "__main__":
  main()
