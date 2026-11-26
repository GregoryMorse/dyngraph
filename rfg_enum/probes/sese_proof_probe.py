r"""Machine verification of the SESE proof (root-switch argument).

The proof under test (unique-return lemma, the pure form SESE reduces
to via RET + return augmentation):

  D strong, x with T = D - x strong and indeg(x) >= 2.  Let l be ANY
  out-neighbor of x, U the in-neighbors of x.
  Step 1: there is u* in U and u1 in U \ {u*} with an l ~> u1 path in
          T - u*  (if l in U: any u* != l works with u1 = l).
  Steps 2-4: with root u2 = u*, the SCC S2 of x in D - u2 contains
          {x, l, u1}; S2 \ {x} is nonempty and proper in T, so
          strongness of T yields an edge t -> s into S2 \ {x} from
          outside S2 (or from u2); together with the root edge
          u2 -> x the SCC S2 has TWO entry targets => (D, u2) is
          irreducible (Lemma uentry).

Checks, exhaustive over all loop-free digraphs on n <= NMAX vertices
(plus a random n = 6 sample):
  P1  Step-1 choice exists for every strong T, every l, every U with
      |U| >= 2 (standalone combinatorial claim).
  P2  For every strong D and every x with D - x strong, indeg(x) >= 2:
      for EVERY out-neighbor l of x and EVERY valid Step-1 pair
      (u*, u1): x, l, u1 all lie in S2; S2 has >= 2 entry targets at
      root u*; and the T1/T2 oracle confirms (D, u*) irreducible.
  P3  Consistency: every everywhere-valid D has, at every root x,
      only single-exit-source SCCs in D - x (the SESE statement).

Run from the repo root:  python -m rfg_enum.probes.sese_proof_probe
"""
import random
import sys

from rfg_enum.core import _mask_reducible, _rows, _transpose

NMAX = 5


def rows_of(mask, n):
  return _rows(mask, n)


def reach(rows, n, start, forbidden=-1):
  """Bitmask of vertices reachable from start (start included), never
  entering `forbidden`."""
  block = 0 if forbidden < 0 else (1 << forbidden)
  seen = (1 << start) & ~block
  if not seen:
    return 0
  frontier = seen
  while frontier:
    nxt = 0
    f = frontier
    while f:
      v = (f & -f).bit_length() - 1
      nxt |= rows[v]
      f &= f - 1
    nxt &= ~seen & ~block
    seen |= nxt
    frontier = nxt
  return seen


def is_strong(rows, n, verts):
  """verts = bitmask of a vertex subset; strong on the induced subgraph?"""
  if verts == 0:
    return False
  v0 = (verts & -verts).bit_length() - 1
  sub = [rows[v] & verts if (verts >> v) & 1 else 0 for v in range(n)]
  fwd = reach(sub, n, v0)
  if fwd != verts:
    return False
  cols = _transpose(sub, n)
  bwd = reach(cols, n, v0)
  return bwd == verts


def scc_of(rows, n, verts, v):
  """SCC of v inside the induced subgraph on bitmask verts."""
  sub = [rows[u] & verts if (verts >> u) & 1 else 0 for u in range(n)]
  fwd = reach(sub, n, v)
  cols = _transpose(sub, n)
  bwd = reach(cols, n, v)
  return fwd & bwd


def entry_targets(rows, n, root, scc):
  """Entry targets of the SCC (bitmask, inside D - root) at the given
  root: vertices of scc receiving an edge from outside scc, the root's
  out-edges counted (Lemma uentry / SEM convention)."""
  tgts = 0
  for t in range(n):
    if (scc >> t) & 1:
      continue  # inside the SCC (root is never inside: scc lives in D-root)
    r = rows[t] & scc
    tgts |= r
  return tgts


def check_digraph(mask, n, counters):
  rows = rows_of(mask, n)
  allv = (1 << n) - 1
  if not is_strong(rows, n, allv):
    return
  counters["strong"] += 1
  cols = _transpose(rows, n)
  ever_valid = all(_mask_reducible(mask, n, r) for r in range(n))

  for x in range(n):
    T = allv & ~(1 << x)
    scc_x_gone = is_strong(rows, n, T)
    U = cols[x] & ~(1 << x)
    indeg = bin(U).count("1")

    if ever_valid:
      # P3: every SCC of D - x has at most one exit source
      rem = T
      while rem:
        v = (rem & -rem).bit_length() - 1
        comp = scc_of(rows, n, T, v)
        rem &= ~comp
        srcs = 0
        c = comp
        while c:
          u = (c & -c).bit_length() - 1
          if rows[u] & ~comp & allv:
            srcs |= 1 << u
          c &= c - 1
        if bin(srcs).count("1") > 1:
          print(f"P3 FAIL mask={mask} n={n} x={x} comp={comp:b}")
          counters["fail"] += 1
      # a two-in-degree vertex with strong complement must not exist
      if scc_x_gone and indeg >= 2:
        print(f"P3b FAIL: everywhere-valid with witness x={x} mask={mask}")
        counters["fail"] += 1

    if not (scc_x_gone and indeg >= 2):
      continue
    counters["pure"] += 1

    # P2 over EVERY out-neighbor l and every valid Step-1 pair
    outs = rows[x] & ~(1 << x)
    assert outs, "strong D: x must have an out-neighbor"
    lset = outs
    found_any_pair = False
    while lset:
      l = (lset & -lset).bit_length() - 1
      lset &= lset - 1
      pairs = []
      uu = U
      while uu:
        ustar = (uu & -uu).bit_length() - 1
        uu &= uu - 1
        if ustar == l:
          continue  # Step 1 never picks u* = l
        sub = [rows[v] & T & ~(1 << ustar) for v in range(n)]
        rch = reach(sub, n, l)
        cand = rch & U & ~(1 << ustar)
        c = cand
        while c:
          u1 = (c & -c).bit_length() - 1
          pairs.append((ustar, u1))
          c &= c - 1
      if not pairs:
        print(f"P1 FAIL mask={mask} n={n} x={x} l={l}")
        counters["fail"] += 1
        continue
      found_any_pair = True
      for ustar, u1 in pairs:
        S2 = scc_of(rows, n, allv & ~(1 << ustar), x)
        need = (1 << x) | (1 << l) | (1 << u1)
        if S2 & need != need:
          print(f"P2a FAIL (S2 misses x/l/u1) mask={mask} x={x} l={l} "
                f"u*={ustar} u1={u1}")
          counters["fail"] += 1
          continue
        tgts = entry_targets(rows, n, ustar, S2)
        if bin(tgts).count("1") < 2:
          print(f"P2b FAIL (single entry target) mask={mask} x={x} "
                f"l={l} u*={ustar} u1={u1} S2={S2:b}")
          counters["fail"] += 1
        if _mask_reducible(mask, n, ustar):
          print(f"P2c FAIL (oracle says reducible at u*) mask={mask} "
                f"x={x} u*={ustar}")
          counters["fail"] += 1
    if found_any_pair:
      counters["p2ok"] += 1


def p1_standalone(n, counters):
  """P1 over all strong T on n vertices, all l, all U with |U| >= 2."""
  allv = (1 << n) - 1
  offdiag = [(i, j) for i in range(n) for j in range(n) if i != j]
  for bits in range(1 << len(offdiag)):
    mask = 0
    for b, (i, j) in enumerate(offdiag):
      if (bits >> b) & 1:
        mask |= 1 << (i * n + j)
    rows = rows_of(mask, n)
    if not is_strong(rows, n, allv):
      continue
    for l in range(n):
      for U in range(1 << n):
        if bin(U).count("1") < 2:
          continue
        ok = False
        uu = U
        while uu and not ok:
          ustar = (uu & -uu).bit_length() - 1
          uu &= uu - 1
          if ustar == l:
            continue
          sub = [rows[v] & allv & ~(1 << ustar) for v in range(n)]
          rch = reach(sub, n, l)
          if rch & U & ~(1 << ustar):
            ok = True
        if not ok:
          print(f"P1s FAIL n={n} mask={mask} l={l} U={U:b}")
          counters["fail"] += 1
  counters[f"p1s{n}"] = "done"


def main():
  counters = {"strong": 0, "pure": 0, "p2ok": 0, "fail": 0}
  for n in range(2, NMAX + 1):
    offdiag = [(i, j) for i in range(n) for j in range(n) if i != j]
    for bits in range(1 << len(offdiag)):
      mask = 0
      for b, (i, j) in enumerate(offdiag):
        if (bits >> b) & 1:
          mask |= 1 << (i * n + j)
      check_digraph(mask, n, counters)
    print(f"n={n} done: strong={counters['strong']} "
          f"pure-form instances={counters['pure']} "
          f"p2-verified={counters['p2ok']} fails={counters['fail']}",
          flush=True)
  for k in (3, 4):
    p1_standalone(k, counters)
    print(f"P1 standalone n={k} done, fails={counters['fail']}",
          flush=True)

  # n = 6 random sample
  random.seed(20260715)
  n = 6
  sample = 400000
  for _ in range(sample):
    mask = 0
    dens = random.choice((0.25, 0.4, 0.6))
    for i in range(n):
      for j in range(n):
        if i != j and random.random() < dens:
          mask |= 1 << (i * n + j)
    check_digraph(mask, n, counters)
  print(f"n=6 sample done: totals {counters}", flush=True)
  print("SESE-PROOF-PROBE " + ("FAIL" if counters["fail"] else "ALL-OK"),
        flush=True)


if __name__ == "__main__":
  main()
