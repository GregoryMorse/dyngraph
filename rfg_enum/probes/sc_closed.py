"""Self-core counts SC(n) to arbitrary n: graph_enum's verified tower
grammar driver, fed by the CLOSED alphabet tables."""
import sys, time
sys.path.insert(0, r"C:\Users\Gregory\AppData\Local\Temp\claude\d--Source-Repos-dyngraph\06f70074-51f8-493c-aa24-1c0cb3019dd8\scratchpad")
sys.path.insert(0, r"d:\Source\Repos\dyngraph")
import graph_enum as g
import closed_tables as ct

_closed_cache = {}
def sc_table_closed(kind, s):
  key = (kind, s)
  if key not in _closed_cache:
    if kind == "A": _closed_cache[key] = ct.A_closed(s)
    elif kind == "M": _closed_cache[key] = ct.M_closed(s)
    elif kind == "Is": _closed_cache[key] = ct.Is_closed(s)
    elif kind == "FS": _closed_cache[key] = ct.FS(s + 1)
    elif kind == "FL": _closed_cache[key] = ct.FL_closed(s)
    else: raise ValueError(kind)
  return _closed_cache[key]

g._sc_table = sc_table_closed          # swap in the closed alphabet

def count_selfcores(n):
  #graph_enum.count_labeled_selfcores without the n <= 6 guard
  from math import comb
  total = sc_table_closed("FL", n)
  for k in range(1, n - 1):
    for ts in g._compositions_pos(n, k + 1):
      if ts[k] < 2: continue
      svec = [t - 1 for t in ts]
      for mpos in ("entry", "single"):
        if mpos == "single" and ts[k] < 2: continue
        pools = [svec[0]] + [ts[j] for j in range(1, k)] + [ts[k] - 1]
        lf = 1
        rem = n - 2
        for p in pools:
          lf *= comb(rem, p); rem -= p
        for j in range(1, k):
          lf *= ts[j]
        if mpos == "single":
          lf *= ts[k] - 1
        sub = 0
        for t0, c0 in sc_table_closed("A", svec[0]).items():
          sub += c0 * g._sc_mid(n, k, svec, mpos, [t0])
        total += lf * sub
  return total

if __name__ == "__main__":
  t0 = time.time()
  ref = {2: 1, 3: 13, 4: 434, 5: 32122, 6: 5306624}
  for n in range(2, 11):
    v = count_selfcores(n)
    tag = ""
    if n in ref:
      tag = "OK" if v == ref[n] else ("FAIL expected %d" % ref[n])
    print("SC(%d) = %d %s [%ds]" % (n, v, tag, time.time() - t0), flush=True)
