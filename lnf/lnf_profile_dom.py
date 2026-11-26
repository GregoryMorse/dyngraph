"""Profiling harness (not a permanent module): finds where lnf_dom.py's fused
cost exceeds domonly+red run separately (see lnf_bench_compare.py's
dom/(domonly+red) column, measured 1.15-1.75x this session). Scratch tool.
"""
import os as _os, sys as _sys
_HERE = _os.path.dirname(_os.path.abspath(__file__))
for _p in (_HERE, _os.path.dirname(_HERE)):
  if _p not in _sys.path: _sys.path.insert(0, _p)
del _os, _sys, _HERE, _p
import cProfile, pstats, io
import lnf_bench_compare as B

n = 320
ops = B.gen_ops(1, n, 4000, seed=1000 * n, add_prob=0.6)

st = B._dom_init(1)
pr = cProfile.Profile()
pr.enable()
for op, a, b in ops:
  if op == "add": B._dom_add(st, a, b)
  else: B._dom_rem(1, st, a, b)
pr.disable()
s = io.StringIO()
ps = pstats.Stats(pr, stream=s).sort_stats("cumulative")
ps.print_stats(25)
print("=== lnf_dom fused (cumulative) ===")
print(s.getvalue())

s2 = io.StringIO()
ps2 = pstats.Stats(pr, stream=s2).sort_stats("tottime")
ps2.print_stats(20)
print("=== lnf_dom fused (self time) ===")
print(s2.getvalue())
