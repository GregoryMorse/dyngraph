"""Exhaustive cross-check: Wei et al.'s loop algorithm (`new_algo_loops`) against a direct
transcription of the paper's marking collapse construction (Definition `def:collapse`).

For EVERY labeled digraph on the fixed vertex set {1..n}, 1 <= n <= N (self edges and
multi-source states included; the DFS jungle is the one `dfs.do_dfs([1], succ)` builds, rooted
at the virtual root 0), the script compares, vertex by vertex:

  * the header map H (0 = none),
  * the header types (NONHEADER / SELF / REDUCIBLE / IRREDUCIBLE),
  * the re-entry records E_h(u) (sets of sources w), for every header h and entry vertex u.

The collapse transcription below follows the definition literally (reverse preorder, groups with
representatives, seeds from back-edge predecessors, closure over non-back non-self predecessors,
re-entry recording, unconditional re-examination of the records of every joining group); it shares
no code with `new_algo_loops` or with the dynamic routines.  Exit status is nonzero on the first
mismatch, which is printed.

Usage: python check_wei_collapse.py [N [SAMPLE]]   (default N = 4, SAMPLE = 0)

With SAMPLE > 0 it additionally checks SAMPLE seeded random labeled digraphs (seed 0, each cell
present with probability 1/4, plus probability 1/2 per vertex of a self edge) for every n in
N+1..8.
"""
import os, sys
_root = str(__import__("pathlib").Path(__file__).resolve().parents[2])
sys.path.insert(0, _root)
sys.path.insert(0, os.path.join(_root, "lnf"))
import random
import dfs
from lnf_offline import new_algo_loops
from lnf_common import NONHEADER, SELF, REDUCIBLE, IRREDUCIBLE


def collapse(succ, dfs_int):
  verts = [v for v in succ if v != 0]
  pred = {v: set() for v in verts}
  for a in verts:
    for b in succ[a]:
      pred[b].add(a)
  pre = {v: dfs_int[v][0] for v in verts}
  post = {v: dfs_int[v][1] for v in verts}
  def anc(a, b):  # a is an ancestor-or-self of b
    return pre[a] <= pre[b] and post[b] <= post[a]
  rep = {v: v for v in verts}
  def rho(v):
    while rep[v] != v:
      v = rep[v]
    return v
  H = {v: 0 for v in verts}
  T = {v: NONHEADER for v in verts}
  E = {}  # E[h][u] = set of sources w
  for h in sorted(verts, key=lambda v: -pre[v]):
    S = {rho(v) for v in pred[h] if v != h and anc(h, v)}
    if not S:
      if h in pred[h]:
        T[h] = SELF
      continue
    B, work, irr = set(), list(S), False
    rec = {}
    def record(w, u):
      rec.setdefault(u, set()).add(w)
    def join(g):
      if g in B:
        return
      B.add(g)
      work.append(g)
    for g in list(S):
      B.add(g)
    while work:
      u = work.pop()
      # direct predecessors of the joining group's members are read through u's original edges:
      # the closure rule is stated per vertex u in B and its non-back, non-self in-edges (w, u)
      for w in pred[u]:
        if w == u or anc(u, w):
          continue  # self edge or back edge into u
        r = rho(w)
        if anc(h, r):
          if r != h:
            join(r)
        else:
          record(w, u)
          irr = True
      # re-examination of the records already stored at the joining group u
      for u2, ws in E.get(u, {}).items():
        for w2 in ws:
          if not anc(h, w2):
            record(w2, u2)
            irr = True
          else:
            r2 = rho(w2)
            if r2 != h:
              join(r2)
    for u in B:
      H[u] = h
      rep[u] = h
    T[h] = IRREDUCIBLE if irr else REDUCIBLE
    if rec:
      E[h] = rec
  return H, T, E


def wei(succ, dfs_int):
  hdr, typ, ent = new_algo_loops(succ, dfs_int)
  H = {v: hdr.get(v, 0) for v in succ if v != 0}
  T = {v: typ.get(v, NONHEADER) for v in succ if v != 0}
  E = {h: {u: set(ws) for u, ws in d.items() if ws} for h, d in ent.items()}
  E = {h: d for h, d in E.items() if d}
  return H, T, E


def check(n, succ):
  _, dfs_int, _ = dfs.do_dfs([1], succ)
  c, w = collapse(succ, dfs_int), wei(succ, dfs_int)
  for name, x, y in zip(("headers", "types", "records"), c, w):
    if x != y:
      print("MISMATCH n=%d edges=%s %s: collapse %s, Wei %s" %
            (n, sorted((a, b) for a in succ for b in succ[a]), name, x, y))
      raise SystemExit(1)


def main(N, sample=0):
  total = 0
  for n in range(1, N + 1):
    cells = [(a, b) for a in range(1, n + 1) for b in range(1, n + 1)]
    count = 0
    for mask in range(1 << len(cells)):
      succ = {v: set() for v in range(1, n + 1)}
      for i, (a, b) in enumerate(cells):
        if (mask >> i) & 1:
          succ[a].add(b)
      check(n, succ)
      count += 1
    total += count
    print("n=%d: %d labeled digraphs, headers/types/re-entry records of Wei et al. = marking collapse"
          % (n, count))
  rng = random.Random(0)
  for n in range(N + 1, 9) if sample else ():
    for _ in range(sample):
      succ = {v: set() for v in range(1, n + 1)}
      for a in range(1, n + 1):
        for b in range(1, n + 1):
          if (a == b and rng.random() < 0.5) or (a != b and rng.random() < 0.25):
            succ[a].add(b)
      check(n, succ)
    total += sample
    print("n=%d: %d seeded random labeled digraphs, headers/types/re-entry records agree" % (n, sample))
  print("ALL OK (%d graphs)" % total)


if __name__ == "__main__":
  main(int(sys.argv[1]) if len(sys.argv) > 1 else 4, int(sys.argv[2]) if len(sys.argv) > 2 else 0)
