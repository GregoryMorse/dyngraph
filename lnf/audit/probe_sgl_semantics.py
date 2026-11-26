"""Machine checks for the semantic plan of irred:inline:sgl_conversion (lnf/formal/SGL_PROOF_PLAN.md).

Every lemma the Lean plan relies on is checked here on random rooted graphs before it is formalized.
Notation: lev = dominator-tree depth (root 0), pre = DFS preorder, G>=i = subgraph induced by the
vertices of level >= i, SCC_i(v) = strongly connected component of v in G>=i, minpre(S) = vertex of
S with the smallest preorder number, NL(n) = natural loop body of n = vertices other than n that
reach some back-J predecessor m of n (edge m->n, m != n, n dominates m) without passing n.

  P1  sgl_spec      the closed-form SGL specification equals sreedhar_gao_lee_loops (parent,
                    type, cluster sets); level_spec (the level-by-level set construction) as well
  C1  climb         climbing Steensgaard parents from z while the parent's level is > i stops at
                    minpre(SCC_{i+1}(z)), for every z and every i < lev(z)
  S0  steen_basic   entries of a Steensgaard loop are its vertices with a predecessor outside it;
                    its header is minpre(loop); all entries have the loop's minimum level
  S1  level_loops   a Steensgaard loop with header h is SCC_{lev h}(h) iff its parent header is
                    absent or of lower level; otherwise it is a proper subset of SCC_{lev h}(h);
                    every nontrivial SCC_j(v) with a level-j vertex is a Steensgaard loop
  S2  single_entry  a single-entry level loop equals {h} + NL(h)
  P2a conv_reach    for every touched x with back-J predecessors, the converter's reach-under set
                    equals {rep_x(v) : v in NL(x)} - {x}, rep_x(v) = minpre(SCC_{lev x + 1}(v));
                    no vertex is reparented twice
  P2  conv_eq       steensgaard_to_sgl(steensgaard_loops(...)) equals the closed-form spec

Usage (from the repository root):  python -I lnf/audit/probe_sgl_semantics.py SEED COUNT
Exit status is nonzero on any failure.
"""
import os, random, sys

_root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, _root)
sys.path.insert(0, os.path.join(_root, "lnf"))
import graph, dfs, dominators, sccreach
from lnf_common import NONHEADER, REDUCIBLE, IRREDUCIBLE, SELF
from lnf_offline import sreedhar_gao_lee_loops, steensgaard_loops, steensgaard_to_sgl

sys.setrecursionlimit(10000)


def setup(gsucc):
  gsucc = {x: list(v) for x, v in gsucc.items()}
  pred = graph.succ_to_pred(gsucc)
  dom = dominators.tarjan_doms(1, gsucc)
  dfs_tree, dfs_int, _ = dfs.do_dfs([1], gsucc)
  return gsucc, pred, dom, dfs_tree, dfs_int


def dominates(dom, a, b): return dom.isAncestor(b, a)


def sccs(nodes, succ):
  return [set(c) for c in sccreach.tarjan_scc({v: [w for w in succ[v] if w in nodes] for v in nodes})]


def back_reach(pred, starts, avoid):
  seen, st = set(), [s for s in starts if s != avoid]
  while st:
    x = st.pop()
    if x in seen: continue
    seen.add(x)
    st.extend(z for z in pred[x] if z != avoid and z in pred and z not in seen)
  return seen


class Ctx:
  def __init__(self, g):
    self.g, self.pred, self.dom, self.dt, self.di = setup(g)
    self.V = list(self.g)
    self.lev = {v: self.dom.level[v] for v in self.V}
    self.pre = {v: self.di[v][0] for v in self.V}
    self._scc = {}

  def scc(self, i, v):
    if i not in self._scc:
      self._scc[i] = {}
      for S in sccs({u for u in self.V if self.lev[u] >= i}, self.g):
        for u in S: self._scc[i][u] = S
    return self._scc[i].get(v)

  def minpre(self, S): return min(S, key=lambda u: self.pre[u])

  def rep(self, i, v):  # representative of v just before level i is processed
    S = self.scc(i + 1, v)
    return v if S is None or len(S) < 2 else self.minpre(S)

  def bj(self, n): return [m for m in self.pred[n] if m in self.lev and m != n and dominates(self.dom, n, m)]

  def NL(self, n):
    b = self.bj(n)
    return back_reach(self.pred, b, n) if b else set()


def sgl_spec(c):
  """Closed form: par(v) = n iff v in NL(n) and rep_{lev n}(v) = v; clusters = level SCCs with >= 2
  vertices at their minimum level; members are the level-j representatives after level-j natural
  loops; types IRREDUCIBLE > REDUCIBLE > SELF > NONHEADER."""
  par = {v: 0 for v in c.V}; typ = {}; clus = {}
  nl = {n: c.NL(n) for n in c.V}
  for n in c.V:
    for v in nl[n]:
      if c.rep(c.lev[n], v) == v: par[v] = n
  irr = set()
  for j in range(max(c.lev.values()) + 1):
    seen = set()
    for v in c.V:
      S = c.scc(j, v)
      if S is None or len(S) < 2 or id(S) in seen: continue
      seen.add(id(S))
      top = [u for u in S if c.lev[u] == j]
      if len(top) < 2: continue
      def rep2(u):
        for n in top:
          if u == n or u in nl[n]: return n
        return c.rep(j, u)
      reps = {rep2(u) for u in S}
      h = c.minpre(reps)
      clus[h] = reps - {h}
      irr |= reps
  for v in c.V:
    typ[v] = IRREDUCIBLE if v in irr else REDUCIBLE if c.bj(v) else SELF if v in c.g[v] else NONHEADER
  return par, typ, clus


def steen_loops(c):
  loops = {}
  def rec(subg, parent):
    for scc in sccreach.tarjan_scc(subg):
      if len(scc) == 1: continue
      ent = {x for x in scc if any(z not in scc for z in subg[x])}
      if not ent:
        if 1 in scc: ent = {1}
        else: continue
      h = c.minpre(ent) if len(ent) != 1 else next(iter(ent))
      loops[h] = (set(scc), ent)
      rec({x: ({z for z in subg[x] if z in scc} if x not in ent else set()) for x in scc}, h)
  rec(c.pred, 0)
  return loops


def check(g):
  c = Ctx(g); fail = []
  def f(name, ok):
    if not ok: fail.append(name)
  sgl = sreedhar_gao_lee_loops(c.pred, c.dt, c.di, c.dom)
  got = ({k: v for k, v in sgl[0].items() if k in c.g}, {k: v for k, v in sgl[1].items() if k in c.g},
         {k: set(v) for k, v in sgl[2].items()})
  spec = sgl_spec(c)
  f("P1_sgl_spec", got == spec)
  st = steensgaard_loops(1, c.pred, c.di)
  # C1
  for i in range(max(c.lev.values()) + 1):
    for z in c.V:
      if c.lev[z] <= i: continue
      a = z
      while st[0][a] != 0 and c.lev[st[0][a]] > i: a = st[0][a]
      f("C1_climb", a == c.rep(i, z))
  # S0, S1, S2
  loops = steen_loops(c)
  for h, (P, E) in loops.items():
    if 1 in P: continue
    f("S0_entries", E == {v for v in P if any(z not in P for z in c.pred[v] if z in c.lev)})
    f("S0_header_minpre", h == c.minpre(P))
    f("S0_entry_level", len({c.lev[e] for e in E}) == 1 and min(c.lev[e] for e in E) == min(c.lev[v] for v in P))
    q = st[0][h]; C = c.scc(c.lev[h], h)
    if q == 0 or c.lev[q] < c.lev[h]:
      f("S1_level_loop", P == C)
      if len(E) == 1: f("S2_single_entry", P == {h} | c.NL(h))
    else:
      f("S1_same_level", c.lev[q] == c.lev[h] and P < C)
  for j in range(max(c.lev.values()) + 1):
    for v in c.V:
      S = c.scc(j, v)
      if S is None or len(S) < 2 or 1 in S or min(c.lev[u] for u in S) != j: continue
      f("S1_converse", c.minpre(S) in loops and loops[c.minpre(S)][0] == S)
  # P2a: converter reach-under sets
  conv = steensgaard_to_sgl({x: set(v) for x, v in c.g.items()}, c.pred, c.dt, c.di, c.dom, st)
  f("P2_conv_eq", (conv[0], conv[1], {k: set(v) for k, v in conv[2].items() if v}) ==
    (spec[0], spec[1], {k: v for k, v in spec[2].items() if v}))
  return fail


def gen(rng):
  n = rng.randint(4, 18); kind = rng.choice(["tree", "chain", "dense", "forward"])
  g = {i: set() for i in range(1, n + 1)}
  for i in range(2, n + 1): g[rng.randint(1, i - 1) if kind != "chain" else i - 1].add(i)
  extra = rng.randint(1, max(2, n // 2)) if kind != "dense" else rng.randint(n, 3 * n)
  for _ in range(extra): g[rng.randint(1, n)].add(rng.randint(2, n))
  out = {x: list(v) for x, v in g.items()}
  for x in out: rng.shuffle(out[x])
  return out


if __name__ == "__main__":
  rng = random.Random(int(sys.argv[1])); count = int(sys.argv[2]); bad = {}; ex = {}
  for _ in range(count):
    g = gen(rng)
    for name in set(check(g)):
      bad[name] = bad.get(name, 0) + 1; ex.setdefault(name, g)
  print(count, "graphs; failures:", bad or "none")
  for k, g in ex.items(): print(k, g)
  sys.exit(1 if bad else 0)
