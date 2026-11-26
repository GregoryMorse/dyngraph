"""Verify the dual inclusion-exclusion form of the self-core histogram sum."""

from itertools import product, combinations
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
  sys.path.insert(0, ROOT)

import rfg_enum.core as C


def dual(k, qgts, tvec):
  qgts = tuple(tuple(x) for x in qgts)
  tvec = tuple(tvec)
  zeros = tuple(i for i in range(1, k)
                if len(qgts[i - 1]) > 1 and qgts[i - 1][1] == 0)
  ones = tuple(i for i in range(1, k)
               if len(qgts[i - 1]) > 1 and qgts[i - 1][1] == 1)
  total = 0
  for vs in product(*(range(t + 1) for t in tvec)):
    sign = -1 if sum(tvec[i] - vs[i] for i in range(k)) & 1 else 1
    choose = 1
    for i in range(k):
      choose *= C.comb(tvec[i], vs[i])
    inner = 0
    for r in range(len(ones) + 1):
      for picked in combinations(ones, r):
        forbidden = zeros + picked
        term = 1
        for j in range(1, k + 1):
          lower = max((i for i in forbidden if i < j), default=0)
          shooter_sum = 0
          suffix = 0
          for f in range(j - 1, lower - 1, -1):
            shooter_sum += ((1 << vs[f]) - 1) * (1 << suffix)
            suffix += vs[f]
          term *= shooter_sum ** qgts[j - 1][0]
        inner += (-1 if r & 1 else 1) * term
    total += sign * choose * inner
  return total


def main():
  checked = 0
  for k in range(1, 5):
    mids = k - 1
    for qs in product(range(3), repeat=k):
      for gs in product(range(2), repeat=mids):
        qgts = tuple((qs[j], gs[j]) if j < mids else (qs[j],)
                     for j in range(k))
        for tvec in product(range(3), repeat=k):
          a = C._sc_fsum(k, qgts, tvec)
          b = dual(k, qgts, tvec)
          assert a == b, (k, qgts, tvec, a, b)
          checked += 1
  print("dual exact on", checked, "small boundary instances")


if __name__ == "__main__":
  main()
