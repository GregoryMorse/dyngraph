"""Machine verification of the one-edge perturbation corollaries.

  DEL  (deletion monotonicity): (G,h) reducible, e an edge with G - e
       still a flow graph from h  =>  (G - e, h) reducible.
  ADD  (back-edge insertion): (G,h) reducible, u,v vertices with
       v dominating u and (u,v) not an edge  =>  (G + uv, h) reducible.
  ADDN (non-necessity witness count): additions u -> v that preserve
       reducibility although v does NOT dominate u (expected plentiful:
       the sufficient condition is not necessary).

Exhaustive over all loop-free digraphs on n <= NMAX vertices and all
roots with full reachability.  Run from the repo root:
  python -m rfg_enum.probes.edge_perturb_probe
"""
from rfg_enum.core import _mask_reducible, _rows, _transpose

NMAX = 4


def reach(rows, n, start):
  seen = 1 << start
  frontier = seen
  while frontier:
    nxt = 0
    f = frontier
    while f:
      v = (f & -f).bit_length() - 1
      nxt |= rows[v]
      f &= f - 1
    nxt &= ~seen
    seen |= nxt
    frontier = nxt
  return seen


def dominators(rows, n, root):
  """dom[v] = bitmask of dominators of v w.r.t. root (naive iterative);
  only meaningful for v reachable from root."""
  full = (1 << n) - 1
  cols = _transpose(rows, n)
  dom = [full] * n
  dom[root] = 1 << root
  changed = True
  while changed:
    changed = False
    for v in range(n):
      if v == root:
        continue
      p = cols[v]
      new = full
      pp = p
      while pp:
        u = (pp & -pp).bit_length() - 1
        new &= dom[u]
        pp &= pp - 1
      new |= 1 << v
      if new != dom[v]:
        dom[v] = new
        changed = True
  return dom


def main():
  stats = {"cases": 0, "del": 0, "add": 0, "addn": 0, "fail": 0}
  for n in range(2, NMAX + 1):
    offdiag = [(i, j) for i in range(n) for j in range(n) if i != j]
    full = (1 << n) - 1
    for bits in range(1 << len(offdiag)):
      mask = 0
      for b, (i, j) in enumerate(offdiag):
        if (bits >> b) & 1:
          mask |= 1 << (i * n + j)
      rows = _rows(mask, n)
      for h in range(n):
        if reach(rows, n, h) != full:
          continue
        if not _mask_reducible(mask, n, h):
          continue
        stats["cases"] += 1
        dom = dominators(rows, n, h)

        # DEL: every single-edge deletion keeping reachability
        for (i, j) in offdiag:
          bpos = 1 << (i * n + j)
          if not mask & bpos:
            continue
          m2 = mask & ~bpos
          r2 = _rows(m2, n)
          if reach(r2, n, h) != full:
            continue
          stats["del"] += 1
          if not _mask_reducible(m2, n, h):
            print(f"DEL FAIL n={n} mask={mask} h={h} e=({i},{j})")
            stats["fail"] += 1

        # ADD: v dom u  =>  still reducible
        for (u, v) in offdiag:
          bpos = 1 << (u * n + v)
          if mask & bpos:
            continue
          m2 = mask | bpos
          red2 = _mask_reducible(m2, n, h)
          if (dom[u] >> v) & 1:
            stats["add"] += 1
            if not red2:
              print(f"ADD FAIL n={n} mask={mask} h={h} e=({u},{v})")
              stats["fail"] += 1
          elif red2:
            stats["addn"] += 1
    print(f"n={n}: {stats}", flush=True)
  print("EDGE-PERTURB-PROBE " + ("FAIL" if stats["fail"] else "ALL-OK"),
        flush=True)


if __name__ == "__main__":
  main()
