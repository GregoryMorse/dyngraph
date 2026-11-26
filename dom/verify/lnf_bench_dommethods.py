"""Head-to-head timing of dominators.py's DELETION methods under fully dynamic
workloads, with the cost of each method's required auxiliary structures charged
to it honestly.

Question being tested (2026-07-20): is the METHOD_LNF deletion rule -- for each
affected w, immDom = LCA of w's non-back-edge predecessors, one pass, NO
fixed-point iteration -- a better dynamic dominator algorithm than the SGL
set-based fixed point (METHOD_SGL / METHOD_SGL_ORIGINAL), once METHOD_LNF is
charged for the dynamic DFS tree it needs to classify back edges?  Key
structural fact: on REDUCIBLE graphs METHOD_LNF consumes NO loop information at
all (its `loopentries` parameter only matters for irreducible multi-entry
headers), so the honest reducible-graph comparison is exactly
(DFS upkeep + LNF-rule deletions) vs (fixed point, no auxiliary structure).

Drivers:
  lnf      -- dynamic DFS tree (insHybridDFS/delHybridDFS) + METHOD_LNF; the
              DFS maintenance cost is INSIDE its timed add/rem phases.
  dfsonly  -- dynamic DFS tree alone, no dominators: subtract its rem column
              from lnf's to get METHOD_LNF's marginal dominator-repair cost.
  sgl      -- METHOD_SGL (monitor-narrowed set fixed point), no DFS tree.
  sglorig  -- METHOD_SGL_ORIGINAL (paper-faithful fixed point), no DFS tree.
  treesgl  -- METHOD_TREE_SGL (pointer-machine tree variant), no DFS tree.
  tarjan   -- METHOD_TARJAN (NCA-anchored local recompute), no DFS tree.
All share the identical insertion algorithm (inc_dom_sreedhar_gao_lee); the
lnf/dfsonly drivers additionally pay DFS insertion upkeep in their add phase.
Every run ends with dominators.check_dom (full offline oracle) per driver, and
verify_mode replays a small config with a per-op oracle to certify the driver
wiring itself.

Workloads: "mixed" = lnf_bench_compare.gen_ops (reducible-preserving random
add/remove, reachable model); "teardown" = pure insertions to build, then a
randomized reachability-preserving deletion of EVERY edge (decremental regime,
the setting of the SGL paper).

Results (2026-07-20, CPython, sizes n=40..640, verify_mode green, end-of-run
oracle green on every timed run): METHOD_LNF WINS the deletion side against the
whole SGL family, and the margin GROWS with n.  Marginal repair cost (lnf rem
minus dfsonly rem) relative to METHOD_SGL's rem: mixed 0.80-0.85 at n=40,
0.65-0.67 at n=160, 0.51 at n=320, 0.34 at n=640 -- per-deletion marginal cost
stays roughly FLAT (~60-120us across all n) while SGL's grows steadily
(73->259us/del mixed) -- and teardown holds a roughly constant ~2.2-2.4x win
(0.36-0.50 across sizes).  Even charging METHOD_LNF the full DFS-tree upkeep,
its deletion phase runs at 0.67-0.68x SGL at n=640 (beating TREE_SGL 1.08-1.19x
and TARJAN 2.5-3.3x as well); on totals the mixed 60%-add workload flips at
large n (n=640: 1.10x SGL) because DFS INSERTION upkeep grows -- so the honest
claim is: for any consumer that maintains a DFS tree anyway (every LNF client
does), the LNF deletion rule strictly dominates the fixed point, increasingly
so with size.  Structural reason: the fixed point iterates and materializes
dominator sets (up to Theta(A*n) work per deletion), while the LNF rule is a
single non-iterating pass doing one pred-LCA per affected node.  Scope
certified here: REDUCIBLE graphs with empty loopentries (where the rule needs
no loop data at all); on irreducible graphs the rule requires loopentries from
a live LNF -- benchmarking/validating THAT regime is the open next experiment,
and is exactly what would make dynamic LNF maintenance pay for itself as a
dominator-maintenance accelerator on general flowgraphs.

selfdom / selfdoml (2026-07-20, same session): the DFS-free variants.  On a
reducible graph back edge = retreating edge = "head dominates tail", so the
dominator tree can classify its OWN back edges, and (because the non-retreating
edges form a DAG on a reducible graph) a valid processing order -- the role
dfs_int finish times play in METHOD_LNF -- is recoverable from dominance as a
topological sort of the affected nodes under "old subtree of w1 feeds a
non-retreating pred edge of w2".  Both variants are certified by
verify_selfdom: 20 seeds x (mixed n=15/30 + teardown n=15/30), 67,300 ops with
a PER-OP full check_dom oracle, zero failures.  selfdom (Euler intervals of
the dom tree recomputed per deletion, O(n)) is correct but loses the timing
war (1.4-6.7x SGL, worsening with n).  selfdoml replaces intervals with exact
dom_tree.level walks (one O(level-difference) climb per pred gives BOTH the
back-edge test AND the topo-order attribution) and WINS OUTRIGHT: rem/sgl
mixed 0.83-0.86 (n=40) -> 0.57-0.60 (n=320) -> 0.33-0.40 (n=640); teardown
0.41-0.58 (n=40) -> 0.40 (n=640); and since it maintains NO auxiliary
structure at all (dom_tree + jsucc only, the same state SGL itself needs), its
TOTALS beat SGL at every size too (n=640 mixed 0.19-0.28s vs SGL 0.40-0.50s,
teardown ~2.2x) -- no DFS-insertion tax, so no large-n total flip.  It also
beats TREE_SGL, SGL_ORIGINAL, and TARJAN everywhere.  Net: on reducible
graphs the one-pass LNF deletion rule + dominance self-classification is a
standalone fully dynamic dominator algorithm (insertions = unchanged SGL
inc), strictly faster than the SGL fixed point with a margin that grows with
n, and needing no interval numbering -- exact levels (already maintained by
graph.Tree use_depth) plus bounded climbs suffice.  Scope: reducible
workloads; on irreducible graphs retreating != back and the rule would need
loopentries from a live LNF (open experiment).  Status: empirically certified;
the topo-order sufficiency and old-vs-new-dominance classification arguments
are proof obligations if this is promoted into dominators.py / a paper.

selfdomg (2026-07-21): the GENERAL-graph (irreducible-capable) extension --
no LNF, no loopentries, no DFS.  Three ideas: (1) "head dominates tail =>
skippable pred" holds on ANY digraph (lem:nca in the paper: idom(w) = NCA of
preds NOT dominated by w -- only the converse of back=retreating breaks under
irreducibility); (2) irreducible interference manifests EXACTLY as cycles in
the affected-node dependency graph, so Tarjan-condense it and process SCCs in
topological order: singleton SCCs get the one-pass rule (on reducible inputs
EVERY SCC is a singleton and this degenerates to selfdoml), non-trivial SCCs
get a LOCALIZED fixed point; (3) inside an SCC, a SETTLEMENT DISCIPLINE (a
member first computes a position only from external/settled inputs; members
with no usable input stay pending and are revisited, never used) followed by
refinement sweeps converges FROM ABOVE onto the greatest fixed point of the
classical dominator equations -- quiescence-from-above = correctness, while
quiescence alone is NOT enough (4-vertex counterexample: r->x, x->a, x->b,
a<->b admits a spurious shallow tree satisfying every parent-NCA identity).
Two bugs the oracle caught en route, now fixed and load-bearing: a LIVE
back-edge re-test in resolve() (an earlier relink can drag a cand pred under
subTree(w); using it can put the NCA inside subTree(w) => parent CYCLE => the
4.8-CPU-hour "long run" was an infinite parent-chase, not slow progress), and
settle-only-on-usable-input (settling stale positions lets cycle members
mutually justify a too-shallow fixed point -- observed as 15 nodes stuck at
root on a 30-vertex irreducible state).  CERTIFIED: verify_selfdomg 20 seeds
x (reducible + general + CFG-like mostly-reducible) x (mixed n=15/30 +
teardown), 94,192 ops PER-OP full oracle, zero failures; 25,902 dels, 12,621
non-trivial SCCs (max 23), sweeps max 6 (avg 1.68), settlement rounds max 5
(avg 1.56); guards (deadlock, 2|A|+10 sweeps) never fired.  BENCH (rem/sgl,
2-seed avg): random-mixed 1.49 (n=40) -> 1.10 (n=640); cfglike-mixed 1.32 ->
0.95 (CROSSOVER, one seed 0.86); random-teardown ~1.4 at n=640 (honest loss:
uniformly random digraphs are maximally irreducible, the adversarial regime);
sglorig and tarjan degrade to 1.4-2.0x at n=640 everywhere.  At n=640 a
351-member SCC needed <= 21 sweeps vs guard > 700.  FINDING (resolved):
METHOD_TREE_SGL's sanity assertion (dominators.py:242) fired on dense general
workloads at n=320; audit (repro + 2,347,758-op per-op-oracle hunt) proved it
over-strict, not unsound -- it fired only when a monitor re-trigger recomputed
an UNCHANGED parent.  The assertion is now exact (asserts domTemp == pred[w]
in that branch) and treesgl is back in GDRIVERS; --verify-treesgl recertifies
it per-op on general+cfglike workloads incl. the original failing config.
Paper: dom_paper/dynamicdominators.tex (exactly-once on reducible via
dependency-DAG acyclicity from the cycle-header property; partial correctness
on general via the from-above invariant, settlement unconditional, shared-tree
refinement closed operationally by verify-and-adopt; structural/amortized
bounds proved for the reducible one-pass repair and the independent-chain
analysis model ONLY -- the shared-tree implementation carries just the coarse
per-deletion guard bound; general-graph O(mn) total is an OPEN conjecture,
and the reducible class is already settled at O(mn)/O(m+n) by GHIKP17).
Artifact: dom/make_dom_artifact.py -> artifacts/dyndom_artifact.zip
(extraction-tested, battery digit-identical).
"""
import os as _os, sys as _sys
_HERE = _os.path.dirname(_os.path.abspath(__file__))
for _p in (_HERE, _os.path.dirname(_os.path.dirname(_HERE))):
  if _p not in _sys.path: _sys.path.insert(0, _p)
_sys.path.append(_os.path.join(_os.path.dirname(_os.path.dirname(_HERE)), "lnf"))
del _os, _sys, _HERE, _p
import time, random
import heapq as _heapq
import bisect as _bisect
import dfs
import dominators
import lnf_bench_compare as B
import lnf_dom_baselines as BL

# ---- drivers without any DFS tree (methods that only need dom_tree/jsucc) ----
def _nodfs_init(root):
  dom_tree, jsucc = dominators.init_dom(root)
  return {root: set()}, {root: set()}, dom_tree, jsucc
def _nodfs_add(state, a, b):
  succ, pred, dom_tree, jsucc = state
  for n in (a, b):
    if not n in succ: succ[n] = set(); pred[n] = set()
  succ[a].add(b); pred[b].add(a)
  #A reachability-expanding insertion is one exceptional batch update, not a
  #sequence of independently charged SGL insertions.  Recompute once on the
  #new reachable-induced graph and atomically adopt it.  This leaves the
  #ordinary reachable-to-reachable insertion path below exactly SGL's, while
  #giving the reattachment case a direct O(m+n) bound.
  if a in dom_tree.pred and b not in dom_tree.pred:
    root = dom_tree.virtual_root
    seen, stack = {root}, [root]
    while stack:
      v = stack.pop()
      for w in succ[v]:
        if w not in seen: seen.add(w); stack.append(w)
    new_dom = dominators.tarjan_doms(
      root, {v: {w for w in succ[v] if w in seen} for v in seen})
    old = set(dom_tree.pred)
    for v in old:
      if v != root: dom_tree.remove_edge(dom_tree.pred[v], v)
    for v in seen:
      if v not in old: dom_tree.add_node(v)
    for v in new_dom.bfsSubTree(root):
      if v != root: dom_tree.add_edge(new_dom.pred[v], v)
    for v in seen:
      jsucc[v] = {w for w in succ[v]
                  if w in seen and dom_tree.pred[w] != v}
    return
  dominators.inc_dom_sreedhar_gao_lee(succ, dom_tree, jsucc, a, b)
def _nodfs_rem(root, state, a, b, method):
  succ, pred, dom_tree, jsucc = state
  succ[a].remove(b); pred[b].remove(a)
  dominators.dec_dom_sreedhar_gao_lee(succ, pred, dom_tree, jsucc, None, None, {}, a, b, method)
  for n in (a, b):
    if n != root and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0:
      del succ[n]; del pred[n]
      if n in dom_tree.pred: dom_tree.remove_node(n); jsucc.pop(n, None)

# ---- selfdom: METHOD_LNF's deletion rule with NO DFS tree at all ----------
#On a REDUCIBLE graph, back edge = retreating edge = "head dominates tail", so
#the dominator tree can classify its own back edges (Euler intervals of the dom
#tree itself), and the non-retreating edges form a DAG, so a valid processing
#order (the role dfs_int finish times play in METHOD_LNF) is recoverable from
#dominance too: topologically sort the affected nodes by "old subtree of w1
#feeds a non-retreating pred edge of w2".  If sound, this makes the LNF rule a
#STANDALONE decremental dominator algorithm with zero auxiliary structures
#(inc_dom_sreedhar_gao_lee never needed DFS either).  Mirrors the METHOD_LNF
#branch of dominators.do_dec_dom_sreedhar_gao_lee line-for-line otherwise.
def _dom_intervals(dom_tree):
  ints, t, stack = {}, 0, [(dom_tree.virtual_root, False)]
  while stack:
    v, done = stack.pop()
    if done: ints[v] = (ints[v][0], t)
    else:
      ints[v] = (t, None); stack.append((v, True))
      stack.extend((c, False) for c in dom_tree.succ[v])
    t += 1
  return ints

class _TreeSnapshot:
  """Linear-space, linear-preprocessing snapshot queries for one deletion.

  All anchor queries in one repair ask for the ancestor at the same level L,
  so a single tree traversal tabulates them outright.  LCA uses the standard
  Euler-tour +/-1 RMQ decomposition: O(n) preprocessing and space, O(1) per
  query.  The macro sparse table has O((n/log n) log n)=O(n) entries; only
  encountered microblock signatures are materialized.
  """
  def __init__(self, tree, L):
    root = tree.virtual_root
    self.anchor = {}
    todo = [root]
    while todo:
      v = todo.pop()
      if tree.level[v] <= L: self.anchor[v] = v
      else: self.anchor[v] = self.anchor[tree.pred[v]]
      todo.extend(tree.succ[v])

    euler, depth, first = [root], [tree.level[root]], {root: 0}
    stack = [(root, 0)]
    while stack:
      v, i = stack[-1]
      if i < len(tree.succ[v]):
        u = tree.succ[v][i]
        stack[-1] = (v, i + 1)
        stack.append((u, 0))
        first.setdefault(u, len(euler))
        euler.append(u); depth.append(tree.level[u])
      else:
        stack.pop()
        if stack:
          p = stack[-1][0]
          euler.append(p); depth.append(tree.level[p])
    self.euler, self.depth, self.first = euler, depth, first
    n = len(euler)
    self.block = max(1, (n.bit_length() - 1) // 2)
    b = self.block
    cache, micro, block_mins = {}, [], []
    for lo in range(0, n, b):
      hi = min(n, lo + b)
      sig = 0
      for i in range(lo + 1, hi):
        sig = (sig << 1) | (1 if depth[i] > depth[i - 1] else 0)
      key = (hi - lo, sig)
      table = cache.get(key)
      if table is None:
        length = hi - lo
        rel = [0]
        for i in range(lo + 1, hi):
          rel.append(rel[-1] + (1 if depth[i] > depth[i - 1] else -1))
        table = [[0] * length for _ in range(length)]
        for i in range(length):
          best = i
          for j in range(i, length):
            if rel[j] < rel[best]: best = j
            table[i][j] = best
        cache[key] = table
      micro.append(table)
      best = lo
      for i in range(lo + 1, hi):
        if depth[i] < depth[best]: best = i
      block_mins.append(best)
    self.micro = micro

    macro = [block_mins]
    k = 1
    while (1 << k) <= len(block_mins):
      half = 1 << (k - 1)
      prev = macro[-1]
      row = []
      for i in range(len(block_mins) - (1 << k) + 1):
        x, y = prev[i], prev[i + half]
        row.append(x if depth[x] <= depth[y] else y)
      macro.append(row)
      k += 1
    self.macro = macro

  def _local_min(self, block, left, right):
    lo = block * self.block
    return lo + self.micro[block][left - lo][right - lo]

  def lca(self, x, y):
    i, j = self.first[x], self.first[y]
    if i > j: i, j = j, i
    bi, bj = i // self.block, j // self.block
    if bi == bj: return self.euler[self._local_min(bi, i, j)]
    cand = [
        self._local_min(bi, i, min(len(self.euler), (bi + 1) * self.block) - 1),
        self._local_min(bj, bj * self.block, j),
    ]
    left, right = bi + 1, bj - 1
    if left <= right:
      length = right - left + 1
      k = length.bit_length() - 1
      span = 1 << k
      cand.extend((self.macro[k][left],
                   self.macro[k][right - span + 1]))
    best = cand[0]
    for q in cand[1:]:
      if self.depth[q] < self.depth[best]: best = q
    return self.euler[best]
def _selfdom_order(dom_tree, ints, pred, aff):
  #topological order of affected nodes under non-retreating cross-subtree edges
  aff = list(aff)
  def contains(w, p): return ints[w][0] <= ints[p][0] and ints[p][1] <= ints[w][1]
  indeg, out = {w: 0 for w in aff}, {w: [] for w in aff}
  for w2 in aff:
    srcs = set()
    for p in pred[w2]:
      if not p in dom_tree.pred or contains(w2, p): continue #unreachable or retreating
      for w1 in aff:
        if w1 != w2 and contains(w1, p): srcs.add(w1); break
    for w1 in srcs: out[w1].append(w2); indeg[w2] += 1
  stack, order = [w for w in aff if indeg[w] == 0], []
  while stack:
    w = stack.pop(); order.append(w)
    for v in out[w]:
      indeg[v] -= 1
      if indeg[v] == 0: stack.append(v)
  if len(order) != len(aff): #cycle would contradict reducibility; keep total anyway
    order.extend(w for w in aff if not w in set(order))
  return order
def _selfdom_do_dec(succ, pred, dom_tree, jsucc, x, y):
  if not x is None and x != dom_tree.pred[y]: jsucc[x].remove(y)
  if x == y: return
  z = dom_tree.pred[y]
  if z is None: return
  domAffected = {
    w for w in {y} | dominators.compute_idf(dom_tree, jsucc, [y])
    if dom_tree.level[w] == dom_tree.level[y] and dom_tree.pred[w] == z}
  ints = _dom_intervals(dom_tree)
  for w in _selfdom_order(dom_tree, ints, pred, domAffected):
    immDom = None
    for p in pred[w]:
      if not p in dom_tree.pred: continue
      if ints[w][0] <= ints[p][0] and ints[p][1] <= ints[w][1]: continue #w dominates p: retreating=back
      if immDom is None: immDom = p
      else: immDom = dom_tree.lca(p, immDom)
    if not immDom is None and immDom != dom_tree.pred[w]:
      if w in succ[dom_tree.pred[w]]: jsucc[dom_tree.pred[w]].add(w)
      if w in jsucc[immDom]: jsucc[immDom].remove(w)
      dom_tree.remove_edge(dom_tree.pred[w], w); dom_tree.add_edge(immDom, w)
_L_STATS = {"retest_skips": 0}
def _selfdomL_do_dec(succ, pred, dom_tree, jsucc, x, y):
  #level-walk variant of _selfdom_do_dec: identical semantics (ancestry in the
  #same pre-pass tree), but "w dominates p" and "which affected subtree feeds
  #p" both come from ONE walk of p up to the affected level L using the exact
  #dom_tree.level -- O(depth difference) per pred, no O(n) interval pass.
  if not x is None and x != dom_tree.pred[y]: jsucc[x].remove(y)
  if x == y: return
  z = dom_tree.pred[y]
  if z is None: return
  L = dom_tree.level[y]
  domAffected = {
    w for w in {y} | dominators.compute_idf(dom_tree, jsucc, [y])
    if dom_tree.level[w] == L and dom_tree.pred[w] == z}
  lv, par = dom_tree.level, dom_tree.pred
  cands, indeg, out = {}, {w: 0 for w in domAffected}, {w: [] for w in domAffected}
  for w in domAffected:
    cs, srcs = [], set()
    for p in pred[w]:
      if not p in dom_tree.pred: continue
      a = p
      while lv[a] > L: a = par[a]
      if lv[a] == L and a == w: continue #w dominates p: retreating=back edge
      cs.append(p)
      if lv[a] == L and a in indeg and a != w: srcs.add(a)
    cands[w] = cs
    for a in srcs: out[a].append(w); indeg[w] += 1
  stack, order = [w for w in domAffected if indeg[w] == 0], []
  while stack:
    w = stack.pop(); order.append(w)
    for v in out[w]:
      indeg[v] -= 1
      if indeg[v] == 0: stack.append(v)
  if len(order) != len(domAffected): order.extend(w for w in domAffected if not w in set(order))
  for w in order:
    immDom = None
    for p in cands[w]:
      #LIVE re-test (the rule the one-pass theorem certifies): an earlier
      #relink could in principle drag p's enclosing subtree under w, making p
      #a back-edge pred that must be skipped against the CURRENT tree.  On
      #reducible inputs this has never fired (counter below stays 0 across
      #every battery), consistent with the dependency order precluding it,
      #but the implementation now executes the theorem's rule rather than
      #relying on that unproved omission.
      if dom_tree.isAncestor(p, w): _L_STATS["retest_skips"] += 1; continue
      if immDom is None: immDom = p
      else: immDom = dom_tree.lca(p, immDom)
    if not immDom is None and immDom != dom_tree.pred[w]:
      if w in succ[dom_tree.pred[w]]: jsucc[dom_tree.pred[w]].add(w)
      if w in jsucc[immDom]: jsucc[immDom].remove(w)
      dom_tree.remove_edge(dom_tree.pred[w], w); dom_tree.add_edge(immDom, w)
def _selfdom_dec(succ, pred, dom_tree, jsucc, x, y, do_dec=_selfdom_do_dec):
  #mirror of dominators.dec_dom_sreedhar_gao_lee's unreachable-detach wrapper
  if not x in dom_tree.pred: return
  if dom_tree.pred[y] == x and all(not z in dom_tree.pred or dom_tree.isAncestor(z, y) for z in pred[y]):
    jtargets = set()
    for z in reversed(dom_tree.bfsSubTree(y)):
      dom_tree.remove_edge(dom_tree.pred[z], z); dom_tree.remove_node(z)
      jtargets |= jsucc[z]; del jsucc[z]
    tg = [y2 for y2 in jtargets if y2 in dom_tree.pred]
    #NOTE the dispatch below must catch ALL selfdomg-family drivers: the -u
    #driver passes _selfdomG_do_dec_unverified (a wrapper around
    #_selfdomG_do_dec), and selfdomgx is a distinct callable again --
    #matching only the -v callable would silently leave the others on the
    #unproved local-reprocessing path, the exact single-switch coupling
    #referee round 5 objected to.  verify_unreach asserts the recompute
    #count equals nonempty-boundary detaches times the number of
    #selfdomg-family replays it performs.
    if (do_dec is _selfdomG_do_dec or do_dec is _selfdomG_do_dec_unverified
        or do_dec is _selfdomGX_do_dec or do_dec is _selfdomGW_do_dec
        or do_dec is _selfdomCV_do_dec):
      #STATIC-RECOMPUTE DETACH WRAPPER (referee round 5): when the detach
      #left any attached boundary target, do NOT reprocess targets locally.
      #The single-target case would need the locality lemma generalized to
      #deleting an arbitrary SUBSET of one vertex's in-edges (a region
      #detach can remove several in-edges of the one target at once), and
      #the sequential multi-target schedule was never proved complete.
      #Instead: one fresh Lengauer-Tarjan computation over the remaining
      #attached set -- which the unreachability-wrapper lemma proves is
      #EXACTLY the reachable set of G' -- adopted atomically, join-edge
      #index rebuilt from the adopted tree.  Unconditional in BOTH modes
      #(deliberately not gated on _G_VERIFY): wrapper correctness no longer
      #shares the refinement verification switch, so selfdomg-u is
      #conditional on truncation invariance alone.  The benchmark
      #generators preserve reachability, so their detaches are isolated
      #singletons with no boundary targets and this branch never fires
      #there (counts unchanged); --verify-unreach exercises it
      #deliberately.
      if tg:
        _G_STATS["wrecomputes"] += 1
        _selfdomG_fallback(succ, dom_tree, jsucc)
    else:
      for y2 in tg:
        do_dec(succ, pred, dom_tree, jsucc, None, y2)
  else: do_dec(succ, pred, dom_tree, jsucc, x, y)
def _selfdom_rem(root, state, a, b, do_dec=_selfdom_do_dec):
  succ, pred, dom_tree, jsucc = state
  succ[a].remove(b); pred[b].remove(a)
  _selfdom_dec(succ, pred, dom_tree, jsucc, a, b, do_dec)
  for n in (a, b):
    if n != root and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0:
      del succ[n]; del pred[n]
      if n in dom_tree.pred: dom_tree.remove_node(n); jsucc.pop(n, None)

# ---- selfdomg: GENERAL-graph (irreducible-capable) DFS-free deletion -----
#On an arbitrary flowgraph "head dominates tail" still implies back edge (that
#direction survives irreducibility; only the converse breaks), so those preds
#stay safely skippable.  The irreducible obstruction appears exactly as CYCLES
#in the affected-node dependency graph ("old subtree of w1 feeds a
#non-back pred edge of w2"): condense it into SCCs, process SCCs in
#topological order, apply the one-pass rule to singleton SCCs (on a reducible
#graph EVERY SCC is a singleton and this degenerates to selfdoml), and inside a
#non-trivial SCC sweep its members to a local fixed point (the TREE_SGL/CHK
#iteration restricted to the SCC) -- instead of SGL iterating globally over the
#whole affected set.
_G_STATS = {"dels": 0, "nontriv": 0, "maxscc": 0, "sweeps": 0, "maxsweep": 0,
            "settlerounds": 0, "maxsettle": 0, "fallbacks": 0,
            "overshoot": 0, "maxovershoot": 0, "wovershoot": 0, "nonmono": 0,
            "verifies": 0, "verifyfixes": 0, "wrecomputes": 0,
            "xdels": 0, "xnontriv": 0, "xmaxscc": 0, "xhnodes": 0,
            "xmaxhnodes": 0, "xfallbacks": 0,
            "gwdrop": 0, "gwpin": 0, "gwfull": 0,
            "xslice": 0, "xscan": 0, "xrelinks": 0}
_FORCE_FALLBACK = False #test hook: --verify-fallback forces every non-trivial
                        #component through the fallback path
_G_VERIFY = True #verify-and-adopt switch: True = the unconditionally correct
                 #default (selfdomg / selfdomg-v); False = selfdomg-u
# Resolve the complete affected level in one auxiliary flowgraph.  The older
# componentwise block remains below as a disabled reference constructor.
_GX_GLOBAL_AUX = True
def _selfdomG_fallback(succ, dom_tree, jsucc):
  #GLOBAL-ROOT FALLBACK, ATOMIC ADOPTION (referee round 2, blocking issue 2):
  #the previous version relinked divergent vertices in arbitrary iteration
  #order against the stale tree, which can attach a vertex under its own
  #current DESCENDANT (3-vertex reversal: stale tree 1->2->3, target graph
  #1->3->2, processing 2 first => 2<->3 parent cycle => redepth hang;
  #reproduced by the referee and now by verify_fallback).  Adoption is atomic
  #instead: compute the full fresh dominator tree, detach every non-root
  #vertex (each detach only unhooks one edge -- no cycle can ever form),
  #re-attach in parents-first (BFS) order of the TARGET tree, then rebuild
  #the join-edge index from the adopted tree.
  a = dom_tree.virtual_root
  subt = dom_tree.subTree(a)
  newDom = dominators.tarjan_doms(a, {n: {m for m in succ[n] if m in subt} for n in subt})
  _selfdomG_adopt(succ, dom_tree, jsucc, a, subt, newDom)
def _selfdomG_adopt(succ, dom_tree, jsucc, a, subt, newDom):
  for w in subt:
    if w != a: dom_tree.remove_edge(dom_tree.pred[w], w)
  for w in newDom.bfsSubTree(a):
    if w != a: dom_tree.add_edge(newDom.pred[w], w)
  for x in subt:
    jsucc[x] = {y for y in succ[x] if y in dom_tree.pred and dom_tree.pred[y] != x}
def _scc_topo(nodes, out):
  #iterative Tarjan SCC; returns components in topological order of the
  #condensation (dependencies first: every edge w1->w2 has w1's SCC emitted
  #no later than w2's)
  index, low, onstk, stk, comps, cnt = {}, {}, set(), [], [], [0]
  for s in nodes:
    if s in index: continue
    work = [(s, 0)]
    while work:
      v, pi = work[-1]
      if pi == 0:
        index[v] = low[v] = cnt[0]; cnt[0] += 1
        stk.append(v); onstk.add(v)
      recursed = False
      outs = out[v]
      for i in range(pi, len(outs)):
        w = outs[i]
        if not w in index:
          work[-1] = (v, i + 1); work.append((w, 0)); recursed = True; break
        elif w in onstk and index[w] < low[v]: low[v] = index[w]
      if not recursed:
        work.pop()
        if work and low[v] < low[work[-1][0]]: low[work[-1][0]] = low[v]
        if low[v] == index[v]:
          comp = []
          while True:
            w = stk.pop(); onstk.discard(w); comp.append(w)
            if w == v: break
          comps.append(comp)
  comps.reverse()
  return comps
def _selfdomG_do_dec(succ, pred, dom_tree, jsucc, x, y):
  if not x is None and x != dom_tree.pred[y]: jsucc[x].remove(y)
  if x == y: return
  z = dom_tree.pred[y]
  if z is None: return
  _G_STATS["dels"] += 1
  L = dom_tree.level[y]
  domAffected = {
    w for w in {y} | dominators.compute_idf(dom_tree, jsucc, [y])
    if dom_tree.level[w] == L and dom_tree.pred[w] == z}
  lv, par = dom_tree.level, dom_tree.pred
  cands, out = {}, {w: [] for w in domAffected}
  for w in domAffected:
    cs, srcs = [], set()
    for p in pred[w]:
      if not p in dom_tree.pred: continue
      a = p
      while lv[a] > L: a = par[a]
      if a == w: continue #w dominates p: guaranteed back edge on ANY graph
      cs.append((p, a)) #keep the anchor: SCC init must skip unsettled mates
      if a in out and a != w: srcs.add(a)
    cands[w] = cs
    for a in srcs: out[a].append(w)
  def resolve(w, cset=None, settled=None, monotone=False):
    #returns (resolved, moved): resolved = at least one USABLE candidate
    #existed so a position was computed; moved = the relink actually happened.
    #monotone=True (refinement sweeps only) CHECKS the monotone-refinement
    #property that the paper proves ONLY in the independent-chain analysis
    #model (every sweep move raises w -- Gauss-Seidel from a pre-fixpoint).
    #For this shared-tree implementation the property is FALSIFIED (see the
    #counter below): the check is a counted measurement, not an assertion,
    #and shared-tree termination is carried by the sweep guard + fallback.
    immDom = None
    for p, a in cands[w]:
      #settlement discipline (mirrors TREE_SGL's changed-set): a pred anchored
      #at a not-yet-settled SCC mate still sits at a STALE position, so it is
      #not usable yet
      if not cset is None and a in cset and not a in settled: continue
      #LIVE back-edge re-test: the pre-pass climb classified p in the OLD tree,
      #but an earlier relink (a dependency processed before w, or an SCC mate
      #mid-sweep) may have moved p's enclosing subtree UNDER w -- p is then a
      #back-edge pred (w dominates it) and must be skipped NOW.  This is also
      #what keeps the repair a tree: every remaining candidate lies outside
      #subTree(w), every ancestor of such a node lies outside subTree(w), so
      #immDom can never land inside subTree(w) (a parent cycle otherwise).
      if dom_tree.isAncestor(p, w): continue
      if immDom is None: immDom = p
      else: immDom = dom_tree.lca(p, immDom)
    moved = False
    if not immDom is None and immDom != dom_tree.pred[w]:
      if monotone and not dom_tree.isAncestor(dom_tree.pred[w], immDom):
        #FALSIFICATION EVENT (first hit: cfglike bench, w=125 68->99): the
        #paper's original per-move monotonicity claim is FALSE for the tree
        #implementation -- a mate's relink TRUNCATES the chains of members
        #nested under it (a side effect outside the independent-chain lattice
        #model), after which a member's recomputed NCA can be a non-ancestor
        #of its current parent.  Correctness at quiescence is still oracle-
        #verified everywhere; termination is carried by the sweep guard +
        #global fallback, so the move is COUNTED and allowed, not fatal.
        _G_STATS["nonmono"] += 1
      if w in succ[dom_tree.pred[w]]: jsucc[dom_tree.pred[w]].add(w)
      if w in jsucc[immDom]: jsucc[immDom].remove(w)
      dom_tree.remove_edge(dom_tree.pred[w], w); dom_tree.add_edge(immDom, w)
      moved = True
    return not immDom is None, moved
  refine_moved = False
  for comp in _scc_topo(domAffected, out):
    if len(comp) == 1: resolve(comp[0])
    else: #irreducible interference: localized fixed point restricted to the SCC
      _G_STATS["nontriv"] += 1
      if len(comp) > _G_STATS["maxscc"]: _G_STATS["maxscc"] = len(comp)
      if _FORCE_FALLBACK: #test hook: exercise the fallback path per-op
        _G_STATS["fallbacks"] += 1; _selfdomG_fallback(succ, dom_tree, jsucc)
        return
      #settlement phase (TREE_SGL's changed-set discipline done right): a
      #member SETTLES only once it computes a position from usable inputs
      #(cands anchored outside the SCC or at already-settled mates); members
      #with no usable cand yet stay PENDING and are revisited -- marking them
      #settled at their stale position would let cycle members mutually
      #justify a too-shallow fixed point (deletion needs the maximal =
      #deepest solution).  Reachability of every member guarantees some
      #pending member always holds an SCC-external candidate, so each round
      #settles at least one member.
      cset, settled, pending, rounds = set(comp), set(), list(comp), 0
      bail = False
      while pending:
        rounds += 1; _G_STATS["settlerounds"] += 1
        nxt = []
        for w in pending:
          if resolve(w, cset, settled)[0]: settled.add(w)
          else: nxt.append(w)
        if len(nxt) == len(pending):
          #settlement deadlock: PROVABLY unreachable (the paper's
          #unconditional settlement-progress theorem: some pending member
          #always holds a usable candidate, every round).  Retained as
          #defense in depth only.
          _G_STATS["fallbacks"] += 1; _selfdomG_fallback(succ, dom_tree, jsucc)
          bail = True; break
        pending = nxt
      if bail: return
      if rounds > _G_STATS["maxsettle"]: _G_STATS["maxsettle"] = rounds
      #measured OVERSHOOT (the quantity the complexity residue charges): depth
      #at settlement minus final depth, summed over members; refinement only
      #raises (level shrinks), so each term is >= 0.  wovershoot weights each
      #term by the member's candidate count (the rescan cost a sweep pays).
      lv_settled = {w: dom_tree.level[w] for w in comp}
      sweeps = 0 #refinement sweeps: late settlements can deepen earlier ones
      while True:
        sweeps += 1; _G_STATS["sweeps"] += 1
        if not any([resolve(w, monotone=True)[1] for w in comp]): break #list: no short-circuit
        if sweeps > 2 * len(domAffected) + 10:
          #convergence guard, applied PER COMPONENT (each non-trivial SCC's
          #sweep loop is separately cut off at 2|A|+10, A the deletion's
          #whole affected set).  For the shared tree this guard + fallback
          #IS the termination argument (monotone refinement holds only in
          #the independent-chain analysis model); the numerical threshold
          #is heuristic, so exhaustion falls back rather than trusting it.
          _G_STATS["fallbacks"] += 1; _selfdomG_fallback(succ, dom_tree, jsucc)
          return
      if sweeps > _G_STATS["maxsweep"]: _G_STATS["maxsweep"] = sweeps
      if sweeps > 1: refine_moved = True
      osum = 0
      for w in comp:
        d = lv_settled[w] - dom_tree.level[w]
        if d > 0: osum += d; _G_STATS["wovershoot"] += d * len(cands[w])
      _G_STATS["overshoot"] += osum
      if osum > _G_STATS["maxovershoot"]: _G_STATS["maxovershoot"] = osum
  #VERIFY-AND-ADOPT (referee round 2, blocking issue 1): the from-above
  #invariant is proved through settlement, but its preservation across
  #shared-tree refinement moves (chain truncation) is open (the paper's
  #truncation-invariance conjecture).  So whenever any refinement sweep
  #actually moved a vertex, compare the repaired tree against a freshly
  #computed dominator tree and atomically adopt the fresh one on mismatch.
  #This makes the implemented algorithm's correctness UNCONDITIONAL; the
  #conjecture becomes the claim that verifyfixes stays 0 (it always has).
  #First-sweep-quiescent repairs skip verification: they are fully proved.
  #The check covers BOTH maintained structures (referee round 3): the parent
  #map against the fresh tree, and the join-edge index against its definition
  #jsucc[x] = {y in succ[x] : y attached and parent(y) != x} -- so "exact tree
  #AND join edges" in the paper's Theorem thm:composed is verified directly,
  #not inferred from parent-map equality.
  if refine_moved and _G_VERIFY:
    _G_STATS["verifies"] += 1
    a = dom_tree.virtual_root
    subt = dom_tree.subTree(a)
    newDom = dominators.tarjan_doms(a, {n: {m for m in succ[n] if m in subt} for n in subt})
    if (any(w != a and newDom.pred.get(w) != dom_tree.pred[w] for w in subt)
        or any(jsucc[x] != {y for y in succ[x] if y in dom_tree.pred and dom_tree.pred[y] != x}
               for x in subt)):
      _G_STATS["verifyfixes"] += 1
      _selfdomG_adopt(succ, dom_tree, jsucc, a, subt, newDom)

#selfdomg-u driver: verification disabled (the mode Table tab:general calls
#\textsf{-u}) -- correct in every observed run but CONDITIONAL on the paper's
#truncation-invariance conjecture.  Shipped as an explicit driver so the
#unverified column of the paper is reproducible from this file and the CSV.
def _selfdomG_do_dec_unverified(succ, pred, dom_tree, jsucc, x, y):
  global _G_VERIFY
  _G_VERIFY = False
  try: _selfdomG_do_dec(succ, pred, dom_tree, jsucc, x, y)
  finally: _G_VERIFY = True

#selfdomgx: DELETION-GLOBAL EXACT RESOLUTION.  The original certified
#componentwise constructor remains below as a disabled reference, but the
#default builds ONE auxiliary graph for the complete affected level before
#any relink.  Every anchor in the affected set is cyclic and every other
#anchor is known.  One O(n)-space tree snapshot tabulates the common level-L
#anchor and provides O(1) LCA; one visited set shares all seed/interior chain
#materialization.  The source SCCs of the dependency graph each have a known
#input, so the component proof extends to the whole reduced system:
#  . per member w, the seed s_w = NCA of kept predecessors anchored outside
#    the affected set, with its current (already final) chain added to H;
#  . per (w, affected anchor a) group, the old-subtree LCA gamma(w,a),
#    climbed up to and attached below member a;
#  . every affected member, with H-in-edges exactly from its seed and gammas.
#The paper's global exact-resolution theorem proves idom_H(w)=idom_{G'}(w) by
#sandwich: (i) every solution of the reduced chain system is pointwise
#contained in the true chains (a shortest-path induction through old-tree
#region closure); (ii) the true chains restricted to H's vertex set are a
#fixed point of H's dominator equations, hence contained in H's greatest
#fixed point (= its true dominator sets, what Lengauer-Tarjan computes); and
#(iii) H's dominator sets map back to a solution of the reduced system.
#(ii)+(i) sandwich the mapped solution into equality with the truth.  So each
#affected member relinks at most once, directly to its final parent: ZERO overshoot,
#and the truncation-invariance conjecture is not consumed anywhere on this
#path -- correctness is unconditional on arbitrary flowgraphs.
def _selfdomGX_do_dec(succ, pred, dom_tree, jsucc, x, y):
  if not x is None and x != dom_tree.pred[y]: jsucc[x].remove(y)
  if x == y: return
  z = dom_tree.pred[y]
  if z is None: return
  _G_STATS["xdels"] += 1
  L = dom_tree.level[y]
  domAffected = {
    w for w in {y} | dominators.compute_idf(dom_tree, jsucc, [y])
    if dom_tree.level[w] == L and dom_tree.pred[w] == z}
  #Phi instrumentation (paper thm:phitotal / thm:philb): xslice = affected-set
  #enumeration volume, xscan = per-affected-vertex predecessor scan volume,
  #xrelinks = actual tree movement -- Phi is what a deletion pays regardless
  #of whether anything moves
  _G_STATS["xslice"] += len(domAffected)
  lv, par = dom_tree.level, dom_tree.pred
  treeq = _TreeSnapshot(dom_tree, L) if _GX_GLOBAL_AUX else None
  cands, out = {}, {w: [] for w in domAffected}
  for w in domAffected:
    _G_STATS["xscan"] += len(pred[w])
    cs, srcs = [], set()
    for p in pred[w]:
      if not p in dom_tree.pred: continue
      if treeq is None:
        a = p
        while lv[a] > L: a = par[a]
      else:
        a = treeq.anchor[p]
      if a == w: continue #w dominates p in G, hence in G': validly discarded
      cs.append((p, a))
      if a in out and a != w: srcs.add(a)
    cands[w] = cs
    for a in srcs: out[a].append(w)
  def relink(w, immDom):
    _G_STATS["xrelinks"] += 1
    if w in succ[dom_tree.pred[w]]: jsucc[dom_tree.pred[w]].add(w)
    if w in jsucc[immDom]: jsucc[immDom].remove(w)
    dom_tree.remove_edge(dom_tree.pred[w], w); dom_tree.add_edge(immDom, w)
  if _GX_GLOBAL_AUX:
    # One deletion-global auxiliary solve.  Treat every anchor in the affected
    # level as cyclic and every other anchor as known.  This is the union of
    # the component equations before any relink: outside chains are already
    # final, while each affected member still carries its intact old subtree.
    # Every source SCC of the dependency graph has a known input, so the
    # exact-component sandwich applies to the whole reduced system at once.
    comps = _scc_topo(domAffected, out)
    for comp in comps:
      if len(comp) > 1:
        _G_STATS["xnontriv"] += 1
        if len(comp) > _G_STATS["xmaxscc"]: _G_STATS["xmaxscc"] = len(comp)
    if _FORCE_FALLBACK:
      _G_STATS["fallbacks"] += 1; _selfdomG_fallback(succ, dom_tree, jsucc)
      return
    cset = set(domAffected)
    root = dom_tree.virtual_root
    hsucc = {root: set()}
    for w in domAffected: hsucc[w] = set()
    climbed = {root}
    def climb_global(v, stop):
      while v != stop and not v in climbed:
        climbed.add(v)
        hsucc.setdefault(v, set())
        p = par[v]
        if p is None: break
        hsucc.setdefault(p, set()).add(v)
        v = p
    ok = True
    for w in domAffected:
      known, groups = [], {}
      for p, a in cands[w]:
        if a in cset: groups.setdefault(a, []).append(p)
        else: known.append(p)
      inputs = []
      if known:
        s = known[0]
        for p in known[1:]: s = treeq.lca(s, p)
        inputs.append((s, None))
      for a, ps in groups.items():
        g = ps[0]
        for p in ps[1:]: g = treeq.lca(g, p)
        inputs.append((g, a))
      if not inputs:
        ok = False; break
      for v, stop in inputs:
        hsucc.setdefault(v, set()).add(w)
        if v != stop: climb_global(v, stop)
    if ok and climbed & cset: ok = False
    hd = dominators.tarjan_doms(root, hsucc) if ok else None
    if ok and any(w not in hd.pred or hd.pred[w] is None for w in domAffected):
      ok = False
    if not ok:
      _G_STATS["xfallbacks"] += 1; _selfdomG_fallback(succ, dom_tree, jsucc)
      return
    _G_STATS["xhnodes"] += len(hsucc)
    if len(hsucc) > _G_STATS["xmaxhnodes"]: _G_STATS["xmaxhnodes"] = len(hsucc)
    for w in hd.bfsSubTree(root):
      if w in cset and hd.pred[w] != dom_tree.pred[w]: relink(w, hd.pred[w])
    return
  for comp in _scc_topo(domAffected, out):
    if len(comp) == 1:
      w = comp[0]
      immDom = None
      for p, a in cands[w]:
        #live re-test, as in the one-pass theorem: provably discards nothing
        #at first resolution; executing it is harmless
        if dom_tree.isAncestor(p, w): continue
        immDom = p if immDom is None else dom_tree.lca(p, immDom)
      if not immDom is None and immDom != dom_tree.pred[w]: relink(w, immDom)
      continue
    _G_STATS["xnontriv"] += 1
    if len(comp) > _G_STATS["xmaxscc"]: _G_STATS["xmaxscc"] = len(comp)
    if _FORCE_FALLBACK: #test hook, shared with selfdomg
      _G_STATS["fallbacks"] += 1; _selfdomG_fallback(succ, dom_tree, jsucc)
      return
    cset = set(comp)
    root = dom_tree.virtual_root
    hsucc = {root: set()}
    for w in comp:
      if not w in hsucc: hsucc[w] = set()
    climbed = {root}
    def climb(v, stop):
      #add v's current chain to H as tree edges, walking up to (excluding)
      #`stop` (stop=None: to the root).  Chains in H are parent-closed, so
      #hitting an already-climbed vertex means everything above is present.
      while v != stop and not v in climbed:
        climbed.add(v)
        if not v in hsucc: hsucc[v] = set()
        p = par[v]
        if p is None: break
        if not p in hsucc: hsucc[p] = set()
        hsucc[p].add(v)
        v = p
    ok = True
    for w in comp:
      known, groups = [], {}
      for p, a in cands[w]:
        if a in cset: groups.setdefault(a, []).append(p)
        else: known.append(p)
      inputs = []
      if known:
        s = known[0]
        for p in known[1:]: s = dom_tree.lca(s, p)
        inputs.append((s, None))
      for a, ps in groups.items():
        g = ps[0]
        for p in ps[1:]: g = dom_tree.lca(g, p)
        inputs.append((g, a)) #g == a (anchor itself) becomes a plain H-edge
      if not inputs: ok = False; break #impossible for reachable w; defensive
      for v, stop in inputs:
        if not v in hsucc: hsucc[v] = set()
        hsucc[v].add(w)
        if v != stop: climb(v, stop)
    #defensive only -- the theorem excludes both: seeds/climbs never touch a
    #pending member (final chains contain no pending member), and every
    #member is H-reachable (strong connectivity of the component plus at
    #least one seed, by settlement progress)
    if ok and climbed & cset: ok = False
    hd = None
    if ok:
      hd = dominators.tarjan_doms(root, hsucc)
      if any(not w in hd.pred or hd.pred[w] is None for w in comp): ok = False
    if not ok:
      _G_STATS["xfallbacks"] += 1; _selfdomG_fallback(succ, dom_tree, jsucc)
      return
    _G_STATS["xhnodes"] += len(hsucc)
    if len(hsucc) > _G_STATS["xmaxhnodes"]: _G_STATS["xmaxhnodes"] = len(hsucc)
    #adopt member parents in H-tree parents-first order (a member's final
    #parent can be another member or sit inside another member's interior)
    for w in hd.bfsSubTree(root):
      if w in cset and hd.pred[w] != dom_tree.pred[w]: relink(w, hd.pred[w])

def _selfdomGW_do_dec(succ, pred, dom_tree, jsucc, x, y):
  #EXACT DRIVER + SOUND O(1) WHOLE-DELETION DISMISSAL (the certified fast
  #path, paper lem:pin).  Before ANY affected-set enumeration, SCC
  #condensation, or exact solve, test the deleted edge (x,y) against the
  #current tree:
  #  DROP: x is dominated by y (or is a self-loop / already unreachable --
  #    the latter two are the wrapper's and gx's trivial returns).  The
  #    non-back NCA characterization (lem:nca) computes idom(y) over KEPT
  #    predecessors only, and x was not kept, so y's equation is unchanged
  #    and by trigger completeness the whole tree is unchanged.
  #  PIN: after removing x, y STILL has its tree parent z = idom(y) as a
  #    predecessor.  z is automatically kept (a proper ancestor cannot be
  #    dominated by y), and the pin needs NO chain hypothesis: the new
  #    idom(y) is the NCA over the new kept chains, one of which is z's own
  #    chain, so it lies at-or-above z; deletion monotonicity puts it
  #    at-or-below z -- pinched, idom'(y) = z, no seed, tree unchanged.
  #Anything weaker is provably unsound at the seed: the >=2-classes witness
  #pair evaluated on the old tree accepts the dynamic ex:nonunique instance
  #whose target and witness move JOINTLY (the entangled-seed residue of
  #conj:mn; verify_witness_dismiss measures the lie rate).  Both dismissal
  #branches still maintain the join-edge index exactly as the full driver
  #would (its only state change on a no-move deletion).
  if not x is None and x != y and x in dom_tree.pred and y in dom_tree.pred:
    z = dom_tree.pred[y]
    if not z is None:
      if dom_tree.isAncestor(x, y): #DROP: y dominates x
        _G_STATS["gwdrop"] += 1
        if x != z: jsucc[x].remove(y)
        return
      if z in pred[y]: #PIN: parent edge (z,y) still present
        _G_STATS["gwpin"] += 1
        if x != z: jsucc[x].remove(y)
        return
  _G_STATS["gwfull"] += 1
  _selfdomGX_do_dec(succ, pred, dom_tree, jsucc, x, y)

# ---- selfdomcv: the MOVEMENT-TRIGGERED CERTIFIED VARIANT (paper appendix ---
#thm:certvar), implemented literally.  Events (paper Specification): (1) seed
#= unfile the deleted edge, then an O(1)-class-test freeze on a singleton
#G'-SCC seed or the contracted static solve (the exact driver) on a
#non-trivial one; (2) movement triggers = enumerate the out-edges of every
#relinked subtree, O(1) dropped tests + one anchor query per surviving edge;
#(3) era descent on class-table collapse (lem:era), one level-step per strict
#deepening; (4) the round-5 unreachability wrapper verbatim; (5) the dormancy
#slice over strongly connected cores at the affected level (lem:sccconfine).
#A class IS its anchor (no union-find, no forwarding pointers): membership is
#never stored, only counted, and every membership question is one anchor
#query -- the child-of-d(w) ancestor of the predecessor against the CURRENT
#maintained tree.  Two data-structure primitives are idealized-cost oracles,
#exactly as _DagNCA idealizes its structures: the anchor query is an exact
#level walk standing in for the specification's O(log n) dynamic-tree
#level-ancestor query (queries counted in cvanchorq), and the singleton-seed
#test plus the SC-core/reach(y) enumeration stand in for a maintained
#decremental SCC/reachability structure (lacki2013; traversal volume counted
#in cvsccvol, not charged to Phi_s).  Phi_s (cvphis) accumulates exactly what
#thm:certvar charges: non-trivial-seed contracted-solve volume + dormancy-
#slice volume.  IMPLEMENTATION FINDING (the round-11 correction): the
#singleton-seed dispatch tests GRAPH strong connectivity -- the property the
#theorem's finality argument actually uses -- and reducible flowgraphs with
#loops have non-trivial SCCs, so deletions into loops are non-trivial seeds
#and Phi_s is NONZERO on reducible (non-DAG) inputs; the unconditional
#Phi_s = 0 specialization of cor:certred therefore holds on DAGs only (the
#reducible claim conflated dependency-graph acyclicity, which reducibility
#does give, with SCC-triviality, which it does not).  verify_certvar
#measures the nonzero reducible Phi_s, asserts Phi_s == 0 on DAG teardowns,
#and certifies a REDUCIBLE Theta(m^2) Phi_s family that makes the corrected
#DAG-only scope tight.  ROUND 12 adds the ESCAPE PIN (thm:escapepin) to the
#non-trivial-seed dispatch: two kept predecessors OUTSIDE the core with
#distinct anchors (or the kept parent edge, lem:pin) dismiss the deletion in
#O(1) without the contracted solve -- the first sound O(1) dismissal inside a
#non-trivial SC core; Phi_s becomes the residual volume of the deletions the
#pin cannot certify, and the remaining conj:mn obstruction is exactly
#IN-core benign-deletion detection (the reducible family lives entirely
#in that residue).  ROUND 13 ANSWERS the detection question STRUCTURALLY
#(thm:twopaths): a deletion (x,y) with d = idom(y) changes NOTHING anywhere
#IFF two internally vertex-disjoint d->y paths survive in G' (kept parent
#edge = a path with no interior, capacity 2 in the split network).  The test
#is EXACT in both directions -- every gained dominator is an internal d->y
#separator and vice versa -- so the non-trivial-seed dispatch becomes a
#LADDER: reserved pin O(1), escape pin O(deg), two-path certificate
#O(explored region), and only certifiably-MALIGN deletions (idom(y) is
#PROVEN to move) reach the contracted solve; the driver asserts that
#movement on every refusal.  Test volume is counted in cvtwovol (its own
#currency, never charged to Phi_s: conj:mn is now exactly the problem of
#AMORTIZING this certificate, i.e. maintaining a divergent spanning pair
#gt2016cert decrementally with break reporting).  The reducible Theta(m^2)
#family, pin-blind by round 12, is FULLY dismissed by the certificate (two
#kept feeders = two disjoint one-interior paths): its residual Phi_s is 0
#and its measured test volume is Theta(q) = Theta(sqrt m) per deletion --
#family defeat #4, this time for the certified variant's residual.  ROUND 14
#AMORTIZES the certificate (paper thm:cache): the pair of disjoint paths that
#witnessed flow >= 2 is DECOMPOSED and STORED per head, and the next query at
#the same head under the same idom first WALKS the stored pair against the
#current graph -- deletions only remove edges, so a verified-alive pair is
#still a thm:twopaths witness and dismisses the deletion in O(n) worst case:
#the HIT side of the certificate is now inside conj:mn's O(mn) budget
#UNCONDITIONALLY.  Misses are classified (cvccold: first query of the head's
#era; cvcfin: the deleted edge struck a stored penultimate -- the deletion
#hit the certificate itself; cvcint: an EARLIER deletion broke the pair,
#discovered lazily), and a surviving path seeds the recompute, making repair
#ONE augmentation instead of two (any feasible 1-flow extends to a maximum
#flow).  Verification volume is counted in cvcver, and cvtwovol now counts
#MISS volume only.  The residue of conj:mn sharpens once more: from
#"amortize the certificate" to "amortize the HOT misses" -- and the CHURN
#family (family #5, verify_certvar) shows the cache alone does not close it:
#a pin-blind head whose deletion schedule always strikes a stored penultimate
#forces Theta(m) final-edge misses at Theta(m) repair volume each, Theta(m^2)
#total, while an order-maintenance certificate (a maintained low-high order,
#gt2016cert) would shrink a support bucket in O(1) per churn deletion --
#the round-15 target.  ROUND 15 BUILDS that structure (paper lem:family +
#thm:break): a LOW-HIGH ORDER of the maintained tree (gt2016cert), realized
#per FAMILY.  Every kept in-edge of a head y is already filed under its
#anchor -- the child-of-d(y) ancestor of the tail, i.e. the sibling subtree
#the edge arrives from -- so one maintained sibling order per family turns
#the class table into support BUCKETS: key d(y) = parent edge (valid
#anywhere), key y = self-anchor (a descendant tail, useless), any other key
#= LOW or HIGH by one O(1) position comparison.  Validity decomposes per
#family and a deletion (x,y) can only change y's buckets (lem:family), so
#the maintenance is: O(1) bucket update per deletion with EAGER break
#reporting (a validity flip is recorded at the deletion that causes it --
#the lazy interior class of round 14 disappears), O(1) certificate hits
#(down from the cache's O(n) walk), and on a break ONE local repair of the
#queried family: a median re-placement of the broken head between its live
#supporters (O(supporters + crossed dependents), the halving move) or a
#full family re-solve (greedy worklist constructor O(m_h), complete-search
#fallback).  Repair failure is EXACT malign: the family flat problem is
#unsolvable iff the contracted family flow at y is < 2, which by the
#unique-entry projection equals thm:twopaths on the full graph -- armed as
#an always-on assert against the pair-cache flow on every lh refusal.
#Space is O(m + n): the COMPACT certificate store thm:cache(iv) left open.
#The CHURN family is DEFEATED: the head is its family's only non-anchored
#child, so the median placement always lands and every break halves the
#struck side -- breaks == log2(q)+1 measured, repair volume O(q) total,
#per-deletion cost FLAT (~8) where the pair cache paid Theta(q).  The pair
#cache remains the rung BEHIND the low-high structure (and the exactness
#cross-check); _LH["off"] lets the battery re-measure the round-14
#baselines against the same workloads.
#ROUND 16 -- the INTERFERENCE BOMB and CASCADING MEDIAN REPAIR (thm:bomblb
#+ thm:wave).  The round-15 repair rule (single-head median with abort to
#a greedy family re-solve) is REFUTED as a per-head-O(log) primitive: in
#the bomb family (pump y with s anchored supporters, dependents d_t whose
#only sibling anchors are {y, q}, so every valid order pins each d_t
#STRICTLY BETWEEN y and q) no single-head move can ever repair y (y must
#cross the whole dependent block to reach its supporters, invalidating
#it), the greedy choose-last re-solve provably re-emits y with EXACTLY ONE
#high supporter, and balance_for's median spot is vetoed by the
#dependents: every deletion = one break at y = one full re-solve --
#Theta(q) breaks at ONE head and Theta(q * m_h) repair work.  The fix is
#the CASCADING MEDIAN: y moves to its median unconditionally; each
#crossed dependent's buckets update in place, and a dependent whose last
#low (resp. high) supporter was stolen joins a FIFO wave and is itself
#median-re-placed.  Waves are DIRECTION-MONOTONE (a hurt head has all
#live supporters on the wave side, so its median move continues the
#direction; helped heads never move), every completed wave restores full
#family validity, and each move costs O(supporters + crossed + log n).
#Wave length is capped at 4*k_h + 16 (float leapfrog convergence can
#stretch waves; the discrete-median model halves the occupied gap per
#round): a capped or float-exhausted wave falls back to the round-15 full
#re-solve, which remains sound and exact.  On the bomb the cascade
#restores halving OUTRIGHT: breaks == log2(s) exactly, zero re-solves,
#first wave carries the whole dependent block (j+1 moves), total repair
#O((s + j) log s) -- family #6 defeated.  _LH["nocasc"] lets the battery
#replay the round-15 rule on the same workloads (the lower-bound side of
#the contrast).
#ROUND 17 -- the CAROUSEL and the ESCALATED DISCRETE MEDIAN (thm:carousel
#+ thm:esc).  The round-16 wave placement (value-midpoint of the median
#gap) is REFUTED as a terminating rule: waves need not terminate AT ALL.
#A group of mutually supporting heads confined to a static-free cell can
#cycle forever -- the minimal CAROUSEL (family #7: seven children, nine
#arcs, three anchors) repeats an exact rank-state with period 6 on a
#SOLVABLE instance, and 357 of 500 random solvable instances reach such a
#cycle (the round-16 cap was load-bearing against GEOMETRY, not just
#float precision).  The fix is twofold and both halves are forced.
#(a) DIRECTION BIAS: the mover lands at the rank-median of the OCCUPIED
#STRETCH inside its median supporter gap, past the ceil-half in the wave
#direction; the opposite bias loops with period 2 on a mutual pair
#(machine-checked).  Progress becomes combinatorial (ranks), where the
#value-midpoint rule makes progress only in R (the converging leapfrog).
#(b) ESCALATION: the j-th move of the SAME head within one wave passes
#u_j = min(k-1, ceil(k(1-2^-j))) supporters and its whole stretch --
#median first (preserving thm:break(v) halving), top-placement (adjacent
#below its extreme supporter) within ceil(log2 k) jumps.  Escalated waves
#PROVABLY TERMINATE on solvable instances: statics-passed is monotone per
#mover, so an infinite wave has a tail cycling in a static-free cell;
#top-placements force every cycling head's ceiling to be one SHARED
#static T with supporters otherwise inside the cycling set K; then in any
#valid order the lowest member of K needs T below it and the highest
#needs T above it -- contradicting solvability.  The wave cap 4*k_h + 16
#is RETAINED solely as the float-substrate guard (adjacent-float
#exhaustion; the rank process itself needs none), with the same sound
#fallback.  Verdicts, exactness, and the bomb-defeat counts are
#untouched.  _LH["noesc"] replays the round-16 placement (the carousel's
#lower-bound side); escalated moves are counted in cvlhesc.
#ROUND 18 -- the MIRROR, the TURNSTILE, and the HALF-EAGER CONSTRUCTOR
#(thm:mirror + thm:throttle + thm:turnstile + thm:halfeager).  The
#round-17 residue asked whether the greedy constructor's own orders
#space cap-fallbacks Omega(k) apart.  The answer is NO, twice over.
#(a) The constructor's cold order on the chain family is the exact
#MIRROR of prop:quadwave's adversarial order: choose-last with eager
#(threshold-1) eligibility emits a descending READIER TOWER -- every
#head single-high, its sole high the supporter that readied it -- over
#the shared anchored floor, and the single benign deletion of the
#tower root's high launches the superlinear down-wave (measured
#17/75/217/701/2318/7590 at r = 8..256, x3.3 per doubling): a
#cap-truncation ONE deletion after the cold build.  (b) Worse, the
#fallback's own greedy re-solve REBUILDS the vulnerability: in the
#TURNSTILE family (family #9: the tower root backed by s anchored
#entries) every truncation's re-solve re-emits the root single-high on
#the next surviving entry, so the family sustains s truncations at ONE
#deletion each -- fallback volume Theta(s * m_h), saturating
#Theta(m_h * n_h), and multi-tower packings of the measured wave
#exceed it: the eager constructor cannot meet conj:mn's budget.  What
#the exactness machinery DOES enforce is the ENTRY THROTTLE
#(thm:throttle): a tower's breaking deletions consume entry paths of
#the two-path certificate, so each tower re-arms only through a fresh
#entry -- benign unwinds <= spare entries, refusals exact after (the
#post-unwind chain family has ZERO benign breaks, machine-checked).
#The fix is the HALF-EAGER eligibility rule shipped here: a
#non-anchored candidate becomes ready once max(1, ceil((k-1)/2)) of
#its k live supporters are placed (was: 1).  Fat heads are placed
#mid-supporters -- both sides ~k/2 -- and can no longer seed their own
#towers (their chains build from the far terminal in the SAFE,
#self-cutting orientation), so the turnstile burn obeys the HALVING
#LAW: re-thinning the root costs ~k/2 deletions, every re-solve
#re-balances, truncations per root drop from s to ceil(log2 s) with
#geometric spacing (measured dsls 17/8/4/2/1 at s = 32; fallback
#volume 17.6x lower at s = 128).  For every head with k <= 3 the
#threshold equals 1, so all round-17 family cold orders (chain,
#carousel, leapfrog) are BIT-IDENTICAL -- the carousel block below
#passes unchanged under the new constructor, which is itself the
#machine check of that identity.  _LH["nohalf"] replays the eager
#constructor (the lower-bound side; the round 15-17 churn/bomb pins
#are replayed under it verbatim); half-eager stalls that fall back to
#the eager pass are counted in cvlhstall.
#ROUND 19 -- THE IGNITION LEDGER (lem:languish + thm:updraft +
#thm:ignite): the single-shot truncation budget and crossing-assisted
#re-thinning, rem:relaunch (a) + (b).  The half-eager threshold
#guarantees hi >= floor(k/2) at placement but only lo >= 1: a fat head
#can LANGUISH in the LIFO ready stack and pop with a SINGLE low
#supporter (lem:languish -- intrinsic: a mutual clique forces low-side
#thinness in EVERY valid order, so no placement rule can protect the
#low side).  Yet the low side needs no guarantee: cascades are
#direction-pure (up-crossings only remove lows), every landing heals
#the emptied side to >= floor(live/2), and an ascending mover ESCAPES
#into the supporter expanse above -- the primed ascending tower
#(family #10, the updraft) unwinds in exactly t linear moves, in
#contrast to the descending mirror, whose superlinearity comes from
#confinement between tower and anchored floor.  Every cap-truncation
#therefore traces, through the epoch's crossing-ignition forest
#(waves <= 1 per deletion, uni-directional, temporally acyclic), to a
#DELETION-ROOT whose fresh breaking side was emptied by arc deletions
#alone -- and the per-head lifetime supply of such ignitions is
#bounded: <= 2 per k <= 3 head, <= floor(log2 k) + 2 per fat head on
#the high side (the turnstile's halving law generalized: hi_fresh >=
#floor(live/2) every epoch and live shrinks only by the root's own
#arc deletions), <= 1 PAR release per head, and <= k - 1 low-side
#ignitions per head with measured Theta(n_h) priming cost each
#(family #11, the ascending churn: the first ascending cap-truncation
#ever exhibited, found by adversarial evolution -- twelve priming
#deletions, one truncation, no re-arm).  Total cap-fallback volume:
#F <= m_h * (3 n_h + sum_fat(floor(log2 k) + 2)) + m_h * A with the
#ascending count A <= m_h/(eta n_h) <= n_h m_h under the measured
#priming cost -- the fallback term of conj:mn is O(mn log n)
#unconditional given the ledger, and O(mn) outright modulo the
#fat-root log-sum (retired by the measured wave exponent's packing
#bound) -- see the paper's round-19 section.
#ROUND 20 -- THE CROSSING LEDGER AND THE FAT GATE (thm:ledgerx +
#thm:gate + cor:chaincube): the fat-root log-sum RETIRED.  Every wave
#obeys an EXACT crossing ledger, verified in vivo on every escalated
#cascade (completed and truncated alike, counter cvlhledg): the wave is
#direction-pure at the crossing level, the j-th landing of a head with
#k live supporters restores its emptied side to EXACTLY u_j(k)
#(floor((k+1)/2) asc / ceil((k-1)/2) desc at the median landing,
#min(k-1, ceil(k(1-2^-j))) escalated), and each head's crossings
#satisfy the IDENTITY X_c = s0_c - f_c + sum_j u_j(k_c) -- whence the
#CHURN-MASS certificate M <= D + sum_movers X_c/ubar(k_c): every
#re-move is paid by >= ubar same-direction crossings, so truncations
#demand a supercritical churn core, and sigma-subcritical families
#(every head's dependent reciprocal-ubar sum <= 3/4) can NEVER
#truncate.  The chain amplifier's ledger LP bounds its wave by O(r^3)
#(measured exponent 1.71): a supercap chain needs Omega(n_h^{1/3})
#heads, so O(n_h^{2/3}) coexist.  What remained was MULTIPLEXING --
#many fat roots sharing one amplifier through a gate, each realizing
#its halving supply: the HYDRA (family #12) shows the EAGER
#constructor DOES realize it (16 = q log2 s truncations), while the
#shipped half-eager constructor re-balances the gate every epoch so
#each gated truncation consumes ~live(gate)/2 deletion-triggered root
#ignitions: 3 truncations flat for q = 2..16 (thm:gate), independent
#of q.  Assembly: descending truncations <= 2 n_h (thin roots) +
#O(n_h^{2/3} log n_h) (supercap-chain owners + gates) = O(n_h), i.e.
#F_desc = O(m_h n_h) OUTRIGHT on chain-form descending amplifiers --
#the residue is now (i) chain-form (no fat descending churn core: two
#independent evolutions, 45 and 80 generations, found none -- churn
#depth stalls at 3.9/2.7 below the M/D > 4 any truncation requires;
#half-eager's high-side guarantee is the structural reason) and
#(ii) eta (ascending priming, round 19).
#
#ROUND 21 -- THE ASCENDING AMPLIFIER AND THE SERVICE LEDGER (thm:aslope
#+ thm:span + thm:relight): BOTH round-20 residues REFUTED as stated,
#and replaced.  The pure ascending thin chain in STAIRCASE orientation
#(every head single-low on its readier below, top static above -- the
#exact low-side mirror of thm:mirror's tower) amplifies QUADRATICALLY:
#M(r) = r(r+1)/2 exactly (offline, exact arithmetic, r = 6..128), and
#the orientation is label-reachable COLD (the choose-last constructor
#streams the chain below its first-popped anchored head; both
#thresholds emit it).  Family #13 (gen_aturn) realizes the first
#ASCENDING 1-DELETION fallback ever: eta ("ascending truncations need
#Theta(n_h) priming") is NOT a law -- family #11's twelve deletions
#were a property of dense mutual wirings -- and "thin ascending cores
#cannot amplify" was the PAD geometry of thm:updraft, not a general
#escape.  In vivo the escalated landings pile into the float sliver
#below the top static, so the float guard cuts the wave at ~64 moves
#before the cap can fire -- the SAME dsls = 1 O(m_h) fallback either
#way.  What survives is the SERVICE LEDGER: every fallback ends its
#epoch (positions reset -- cross-epoch parking is impossible) and
#charges a deletion-root service consuming real arcs (desc fat:
#halving-billed >= live/2; desc thin: <= 2 lifetime; asc: the ENTIRE
#current low side, <= k-2 arcs lifetime), so lifetime fallbacks obey
#A <= 3 n_h + sum_fat(log2 k + 2) + sum_fat R_c with R_c the RELIGHT
#NUMBER -- the epochs in which a fat head re-presents a deletion-
#emptyable O(1) low side.  Machine: R = 1 universally -- re-arms
#self-poison (the trigger's arc consumption voids the root's next
#eligibility moment; the stalled build's complete-search order is not
#the staircase; family #13's 23 tail deletions are all O(1)-valid),
#multiplexed roots are SPAN-CONFINED (a mover never leaves its live
#supporters' hull -- a gate outside the hull is unreachable, zero
#truncations), and anchored-fattened heads are STATIC-LOW IMMUNE
#(zero truncations; the updraft healing generalized).  Residue
#(rem:relight, 7th sharpening): (i) chain form, now also supported by
#the dead park-then-strike adversary; (ii') R_c = O(1).
#
#ROUND 22 -- THE QUENCH RECURRENCE AND THE FLOW KNIFE (thm:quench):
#rem:relight(ii') DISCHARGED -- the relight number is PROVEN, not
#measured.  (a) THE FLOW KNIFE: a strike whose break reaches the
#re-solve with family flow < 2 is an EXACT refusal (the family
#dissolves into the malign accounting where idom movement pays) --
#round 21's lifetime A = 1 explained: after the staircase strike the
#complete search emits the chain REVERSED, and all 24 strikes the
#reversed staircase exposes are trunc-but-flow-refused (the chain has
#exactly two anchored terminal routes; the first strike consumed one).
#(b) THE ENGINE SPECTRUM: the ascending wave from a root with k_live
#supporters at the trigger runs M ~ (K - k_live + 2) K / 2 -- at full
#supply LINEAR (M = 2k - 3 exactly, M/D < 2, churn-subcritical: can
#never truncate), quadratic only after a REDUCTION BURN of the high
#side; family #14 (gen_phoenix) realizes the first FAT ascending root
#service ever this way.  (c) THE QUENCH RECURRENCE (proved from
#prefix stability + the pop identity + LIFO surfacing): measuring
#build moments by live supporters placed (pi), a served fat root's
#next via-ready pop is the FIRST surfacing in [pi_e/2, pi_e), so
#either the next window is surfacing-free (POISON: remcnt = 0, stall,
#complete search) or pi_{e+2} < pi_e/2 -- hence R_c <= 2 log2 k_c + 2,
#UNCONDITIONALLY.  (d) FLIP IMMUNITY: the complete search grounds the
#pad anchors at the BOTTOM, handing every chain interior an anchored
#low (thm:span(ii)) -- no ascending wave propagates in a bt-emitted
#order at all (machine: 13/13 and 21/21 interiors pad-grounded; the
#depth-2 reshape lookahead finds zero second fat services; the
#reduction adversary realizes R = 1 flat at three sizes against the
#bound's 10/12/12).  The ledger closes: A <= 3 n_h +
#3 sum_fat(log2 k_c + 2) = O(n_h log n_h) with NO measured constant;
#conj:mn's fallback term is O(mn log n) unconditionally and O(mn)
#outright on CHAIN FORM alone (rem:quench -- the single residue).
#
#ROUND 23 -- THE FAT MIRROR AND THE STRIP LEDGER (thm:fatmirror +
#thm:strip): CHAIN FORM REFUTED AS STATED, and the fallback term
#closed at O(mn) OUTRIGHT anyway.  (a) THE DEADLOCK: the half-eager
#greedy provably never emits an order for a mutually-supporting fat
#core (the first core member popped would need ceil((live-1)/2)
#placed supporters with no mate placed) -- fat towers exist only on
#the complete-search (bt) fallback path.  (b) THE FREEZE CONE: in a
#descending wave, a head with a live anchored-or-frozen supporter
#above it at wave start can never be hurt (movers only descend), so
#the movers form an UNFROZEN CONE with hi_0(m_i) <= i - 1 in
#wave-start seniority order -- both laws verified with ZERO
#violations on 12,379 offline waves and now ASSERTED on every
#ledgered wave below (_lh_ledger_verify).  (c) THE LADDER DEPTH: the
#crossing-ledger identity gives X_c >= (m_c - 1)(k_c - 1) - k_c, so
#fat churn depth is Theta(log k) -- and the cyclic HALF-BAND realizes
#it: depth 2.5/3.2/4.0/4.65/4.67/5.49 at band width 4..64, and at
#(t, d) = (128, 64) the strike wave BEATS THE CAP with no thin mover
#(M = 708 > 548): the first fat super-cap amplifier.  Chain form is
#false; what survives is the SIZE FLOOR (fat cap-beating needs
#D >= 4 n_h/(log2 k + 2) = Omega(n_h/log n_h) movers, so disjoint
#fat cores number O(log n_h)).  (d) THE STRIP CHARGE: solvability
#pins an anchored ceiling above every mutual core and the whole core
#is cold-frozen beneath it; the epoch of a fat-carried wave pays
#dsls >= sum_i [hi_build(m_i) - i + 1]+ -- n_h deletions at the
#ceiling-wired mirror (label games find ZERO legal + ZERO refused
#cold strikes), engineered down to 1 only by spending the pad
#structure itself (the pad-sparse mirror).  (e) THE ROUTE LATCH: a
#core's truncations stop at its anchored terminal routes -- A = 2
#flat (ceiling-wired, both sizes) and A = 3 + 263 consecutive flow
#refusals to arc exhaustion (pad-sparse), every follow-up dissolved
#by the round-22 flow knife.  In vivo the shipped pipeline confines
#the mirrors BEFORE any wave runs: the deadlocked core exhausts the
#repair rung's bounded complete search and the family falls through,
#soundly, to the certificate path (families #15/#16 below: solver
#giveups, zero waves, both constructors).  A = O(n_h): conj:mn's
#fallback term is O(mn) outright, and the conjecture's residue lies
#wholly OUTSIDE the fallback ledger (completed-wave break density +
#the dismissal side) -- rem:strip, 9th sharpening.
#
#ROUND 24 -- THE STATIC RUNG, THE WAVE BILL, AND THE LATCH (thm:mend +
#thm:latch + thm:wavebill): the residue OUTSIDE the fallback ledger is
#closed, and the whole of conj:mn collapses onto ONE asserted
#inequality.  (a) THE MISS BOMB: the round-23 giveup class is a REAL
#leak -- on a deadlocked mutual band (family #17), 148 pair-strike
#deletions drive the pair-cache/flow path to 19,121 miss-only flow
#arcs = 3.45x the m_h n_h budget (Theta(m_h^2) scaling: thm:philb's
#wall through the cache; the interior miss class lives exactly where
#no family is built to report breaks eagerly).  (b) THE STATIC RUNG
#(thm:mend): the family flat problem IS the low-high-order problem of
#the flat family graph, solvable iff that graph's dominator tree is
#the star (the GT certification theorem) -- and the Georgiadis--Tarjan
#construction (Algorithms 8 + 7, arXiv:1210.8303: two independent
#spanning trees by the coloring rule, then peel-and-insert;
#_lh_solve_static, verified against brute force on 9,000 random
#instances) builds EVERY solvable family in
#O(m_h), so the giveup class empties, thm:break maintenance is total,
#the interior miss class is empty pipeline-wide, and the dismissal
#side closes at O(mn).  The bomb replayed: ONE cold build, zero
#giveups, ZERO miss flow.  As a corollary the round-23 spec-level fat
#mirrors now BUILD in vivo: the lean mirror's strike runs the first
#IN-VIVO fat cap-truncation (161 moves > cap 160), priced by the
#ledger exactly as thm:strip promised.  (c) THE ROUTE LATCH
#(thm:latch): lifetime truncations per core A_c <= rho_c, its count
#of anchored terminal routes -- any valid order pins an anchored
#ceiling (the strip, order-generic), each truncation's re-solve
#regrounds through a surviving route while its strike consumed one
#irrecoverably, and route exhaustion is flow-knifed; pad sweep
#p = 2/3/4/6 gives A = 1/2/2/4 to arc exhaustion.  The ledger's last
#machine constant is a theorem.  (d) THE WAVE BILL (thm:wavebill):
#waves <= 1 per deletion and M_w <= cap close the move half at
#O(m_h n_h) OUTRIGHT; per wave, direction purity gives each mover at
#most ONE crossing of each dependent, the crossing ratio X_w/M_w
#peaks at EXACTLY Dk (the fat u_1 refill -- bands d = 12/16/24/32
#realize 12/16/24/32, refuting every constant-ratio law), the rider
#bomb FAILS (dependent-degree concentration decays: lifetime X <=
#0.14 m_h n_h and falling on every hunted geometry), and the WAVE-
#BILL LAW -- M + X <= (Dk + 2 ceil(log2 n_h) + 6)(3 dels +
#(4 n_h + 16)(2 + A_z)) per family lifetime -- is asserted on every
#ledgered wave (_lh_ledger_verify), its truncation term latch-
#ledgered.  Given the law, the wave bill is O(m_h n_h).
#
#ROUND 25 -- THE EXACT SUBSTRATE AND THE GOVERNOR (thm:govern): the
#round-24 wave-bill law is REFUTED and REPLACED BY A PROOF, and two
#accounting holes behind it are closed.  (a) THE PACKING (family #18,
#the referee's construction): q vertex-disjoint ascending staircases
#of chain length L in ONE family bill EXACTLY M = q L(L-1)/2 moves and
#X = q (L-1)^2 crossings from q + 2 deletions at Delta_k = 3 -- a
#lifetime bill growing as n_h^{3/2} against an allowance growing as
#n_h log n_h.  No inequality in (Delta_k, log n_h, dels, n_h, A_z)
#can hold: the bill is not a function of them.  (The round-21 spec
#figure L(L+1)/2 was off by L as well -- the top chain head is
#anchored and never moves.)  (b) THE SUBSTRATE WAS DECIDING EVENTS:
#positions were FLOAT midpoints, so a long wave could exhaust one
#gap's mantissa and abort -- silently, to the full re-solve, billing
#NOTHING and counting NOTHING.  That guard, not the algorithm, ended
#every ascending family's service (#13, #14) and made the packing's
#waves vanish outright at L >= 12; the battery's own fallback count
#was 10% low (84 of 93).  Positions are now INTEGER TAGS in [0, 2^60)
#with the tree-scheme relabelling of Itai-Konheim-Rodeh / Bender et
#al. (_lh_spread): no failure exit exists, retags are billed, and the
#spec-level ascending cap-truncations of rounds 21-22 are realized in
#vivo.  (c) THE GOVERNOR: every wave now carries a budget in the
#paper's own cost model -- k_mover + crossed + retags + log n_h,
#summed over moves -- and is truncated at 32 n_h + 512.  Wave work is
#therefore O(n_h) per deletion BY CONSTRUCTION, for every family and
#every adversary, so the wave bill is O(mn) UNCONDITIONALLY: the
#round-24 residue is gone, not weakened.  ASSEMBLY: pins + hits +
#cold builds + malign slices funded; miss bill O(mn) (thm:mend);
#wave bill O(mn) OUTRIGHT (thm:govern); and the whole of conj:mn now
#rests on ONE COUNT -- the lifetime number A_h of wave fallbacks per
#family, each costing one O(m_h) re-solve, which must be O(n_h).
#That count is exactly what the fallback ledger of rounds 18-24
#(halving law, gate throttle, relight, quench, strip, latch) bounds,
#and it is a count, not a magnitude -- rem:govern, 11th sharpening.
#ROUND 48 RETRACTION: gen_shared_turnstile_stall refutes the last paragraph.
#A five-head half-eager stall restarts the whole family eagerly; p private
#turnstiles then reuse one s-entry bank and force ps+1 fallbacks.  With
#r=Theta(p), s=pr, the normalized bill is Theta(p) and the fallback work is
#Theta(m^2), so neither the weighted law nor O(mn) holds for this repair.
_CV = {"table": {}, "filed": {}, "pair": {}, "on_relink": None, "no_slice": False}
_LH = {"pos": {}, "st": {}, "side": {}, "dep": {}, "srt": {}, "pend": {}, "fam": {},
       "bill": {}, "dels": {}, "xt": {}, "s0": {}, "bn": {}, "bcls": {},
       "used": {}, "sj": {}, "anc0": {}, "rec": {}, "fbn": {}, "arm": {},
       "ep": {}, "ac": {}, "nmax": {}, "bc": {}, "xp": {}, "cx": {}, "db": {},
       "mh": {}, "fbill": {}, "mvd": {}, "tp": {}, "cfh": {}, "scnt": {},
       "tokocc": {}, "tokowner": {},
       "off": False, "nocasc": False, "noesc": False, "nohalf": False,
       "nostatic": False, "localcomp": False, "stable": False,
       "uncap": False, "confirm": False, "sparseconf": False,
       "directconf": False, "tokcheck": False,
       "capmul": 32, "capadd": 512, "movemul": 4, "moveadd": 16,
       "bal": 0, "recen": 0, "sweep": 0, "_wled": None}
_CV_STATS = {"cvdels": 0, "cvfrozen": 0, "cvseednontriv": 0, "cvrelinks": 0,
             "cveradesc": 0, "cverasteps": 0, "cvtrig": 0, "cvanchorq": 0,
             "cvphis": 0, "cvsccvol": 0, "cvslicecomps": 0, "cvslicemoved": 0,
             "cvsliceloops": 0, "cvpostx": 0, "cvrebuilds": 0, "cvdetach": 0,
             "cvfallbacks": 0, "cvexam": 0,
             "cvpinr": 0, "cvpine": 0, "cvpinq": 0, "cvpin2": 0, "cvtwovol": 0,
             "cvchit": 0, "cvccold": 0, "cvcfin": 0, "cvcint": 0, "cvcver": 0,
             "cvpinh": 0, "cvlhok": 0, "cvlhcold": 0, "cvlhrep": 0,
             "cvlhstat": 0,
             "cvlhfast": 0, "cvlhfail": 0, "cvlhbrk": 0, "cvlhvol": 0,
             "cvlhgiveup": 0,
             "cvlhwave": 0, "cvlhwmv": 0, "cvlhmaxw": 0, "cvlhcap": 0,
             "cvlhesc": 0, "cvlhstall": 0, "cvlhledg": 0,
             "cvlhparts": 0, "cvlhpartmx": 0,
             "cvlhroll": 0, "cvlhtry": 0,
             "cvlhconf": 0, "cvlhconfok": 0, "cvlhconffail": 0,
             "cvlhsconf": 0, "cvlhsconfok": 0, "cvlhsconffail": 0,
             "cvlhsconfmx": 0, "cvlhsconfsum": 0,
             "cvlhsconfwork": 0, "cvlhsconfwmx": 0,
             "cvlhscore": 0, "cvlhscmx": 0, "cvlhscnew": 0,
             "cvlhconfpost": 0, "cvlhconfpostmx": 0,
              "cvlhsext": 0, "cvlhsextwork": 0, "cvlhsextmx": 0,
              "cvlhtokocc": 0, "cvlhtokfail": 0, "cvlhtokmx": 0,
             "cvlhgov": 0, "cvlhstruc": 0, "cvlhretag": 0,
             "cvlhxassist": 0, "cvlhpurebrk": 0, "cvlhfragbrk": 0,
             "cvlhtr1": 0, "cvlhtr2": 0, "cvlhtrn": 0, "cvlhtrmx": 0,
             "cvlhtrh": 0, "cvlhtrx": 0, "cvlhtrf": 0,
             "cvlhcred": 0, "cvlhdebt": 0, "cvlhpoor": 0, "cvlhthin": 0,
             "cvlhfg0": 0, "cvlhfg1": 0, "cvlhfg2": 0, "cvlhfganc": 0,
             "cvlhrecen": 0, "cvlhrecno": 0, "cvlhancbrk": 0, "cvlhtra": 0,
             "cvlhfgmax": 0, "cvlhfgrep": 0,
             "cvlharm": 0, "cvlharmmx": 0, "cvlharmb": 0, "cvlhbld": 0,
             "cvlharmden": 0, "cvlharmrx": 0, "cvlharmesc": 0,
             "cvlharmuse": 0, "cvlhswp": 0, "cvlhswpno": 0, "cvlhswpv": 0,
             "cvlhepmx": 0, "cvlheprx": 0,
             "cvlhahmx": 0, "cvlhahn": 0, "cvlhaha": 0, "cvlhahfam": 0,
             "cvlhbldrx": 0, "cvlhbldrn": 0, "cvlhbldrb": 0,
             "cvlhfund": 0, "cvlhfat2": 0,
             "cvlhwvol": 0, "cvlhtbill": 0, "cvlhwthin": 0,
             "cvlhkbmx": 0, "cvlhkbn": 0, "cvlhkbm": 0, "cvlhmhmx": 0,
             "cvlhfsum": 0, "cvlhfrx": 0, "cvlhfrn": 0,
             "cvlhfrm": 0, "cvlhfrb": 0, "cvlhfra": 0,
             "cvlhtrkb": 0, "cvlhtrkbn": 0, "cvlhtrkbm": 0, "cvlhtrkbs": 0,
             "cvlhwvrx": 0, "cvlhwvrn": 0, "cvlhcrit": 0, "cvlhcritmx": 0,
             "cvlhcritrx": 0, "cvlhhurt": 0, "cvlhhurtmx": 0,
             "cvlhufarc": 0, "cvlhufcrs": 0, "cvlhtarc": 0,
             "cvlhtcrs": 0, "cvlhbarc": 0, "cvlhbcrs": 0,
             "cvlhxpmx": 0, "cvlhxpair": 0, "cvlhxtot": 0,
             "cvlhcxrx": 0, "cvlhcxrn": 0, "cvlhcxrc": 0,
             "cvlhdbrx": 0, "cvlhdbrn": 0, "cvlhdbrb": 0,
             "cvlhcmrx": 0, "cvlhcmrm": 0, "cvlhcmrc": 0,
             "cvlhrev": 0, "cvlhrevmx": 0, "cvlhrevh": 0,
             "cvlhrun": 0, "cvlhrevrx": 0, "cvlhrevrn": 0,
             "cvlhtrav": 0, "cvlhxdep": 0, "cvlhilv": 0,
             "cvlhilvt": 0, "cvlhilvx": 0,
             "cvlhpair": 0, "cvlhslak": 0,
             "cvlhinsf": 0, "cvlhinsp": 0, "cvlhinsb": 0,
             "cvlhinsmx": 0, "cvlhinsrx": 0, "cvlhinsrn": 0,
             "cvlhinsrf": 0, "cvlhrevdep": 0, "cvlhrdrx": 0,
             "cvlhrdrn": 0, "cvlhrdrv": 0, "cvlhrevarc": 0,
             "cvlhrevamx": 0, "cvlhrevah": 0, "cvlhrevcrs": 0,
             "cvlhxdrx": 0, "cvlhxdrn": 0, "cvlhxdrv": 0,
             "cvlhxdh": 0, "cvlhdsum": 0,
             "cvlhmutu": 0, "cvlhmutd": 0, "cvlhcmut": 0,
             "cvlhcasy": 0, "cvlhtmut": 0, "cvlhtasy": 0,
             "cvlhcup": 0, "cvlhtup": 0, "cvlhcdn": 0,
             "cvlhtdn": 0, "cvlhbfwd": 0, "cvlhbmax": 0,
             "cvlhbdie": 0, "cvlhbins": 0, "cvlhbtru": 0,
             "cvlhmvrx": 0, "cvlhmvrn": 0, "cvlhmvrv": 0}
def _cv_anchor(dom_tree, p, d):
  #anchor query: the child-of-d ancestor of p in the CURRENT maintained tree
  #(p == d files in the reserved class).  Kept predecessors provably lie in
  #subT(d) (lem:nca first-arrival + monotone maintained chains, lem:examsound)
  #-- the assert machine-checks that invariant at every query.
  _CV_STATS["cvanchorq"] += 1
  if p == d: return d
  lv, par = dom_tree.level, dom_tree.pred
  t = lv[d] + 1
  a = p
  while lv[a] > t: a = par[a]
  assert lv[a] == t and par[a] == d, ("kept predecessor outside subT(d)", p, d, a)
  return a
def _cv_file(w, a):
  _lh_touch(w) #refiling changes w's key set: the family order goes cold
  tab = _CV["table"][w]
  tab[a] = tab.get(a, 0) + 1
def _cv_unfile(w, a):
  _lh_touch(w) #trigger-path unfiling: same (event-1 uses _lh_edge_gone)
  tab = _CV["table"][w]
  c = tab[a] - 1
  if c == 0: del tab[a]
  else: tab[a] = c
def _cv_build_tables(succ, pred, dom_tree):
  #pure reconstruction of (filed, tables) from the current tree: kept = the
  #predecessor is reachable and not dominated by the target (lem:nca); used
  #by the potential-reset paths and, in the battery, as the per-op reference
  #the maintained tables must equal exactly (empirical lem:trigcomplete)
  lv, par = dom_tree.level, dom_tree.pred
  filed, tables = {}, {}
  for w in dom_tree.pred:
    d = par[w]
    if d is None: continue
    tab = {}
    t = lv[d] + 1
    for p in pred.get(w, ()):
      if not p in dom_tree.pred: continue      #unreachable: not kept
      if dom_tree.isAncestor(p, w): continue   #dominated by target: dropped
      if p == d: a = d
      else:
        a = p
        while lv[a] > t: a = par[a]
      filed[(p, w)] = a
      tab[a] = tab.get(a, 0) + 1
    tables[w] = tab
  return filed, tables
def _cv_rebuild_all(succ, pred, dom_tree):
  #full potential reset: insertions (the specification's reset) and the <= n
  #lifetime unreachability-detach events (pool (iv) of thm:certvar)
  _CV_STATS["cvrebuilds"] += 1
  _CV["filed"], _CV["table"] = _cv_build_tables(succ, pred, dom_tree)
  _lh_clear() #the low-high orders reset with the tables
def _cv_collapsed(dom_tree, w):
  #lem:era collapse test: a single class and no predecessor filed at d(w)
  d = dom_tree.pred[w]
  if d is None: return False
  tab = _CV["table"].get(w)
  return not tab is None and len(tab) == 1 and not d in tab
def _cv_refile_w(dom_tree, pred, w, d):
  #re-file every kept predecessor edge of w by fresh anchor queries against d
  _lh_touch(w)
  filed, tab = _CV["filed"], {}
  for p in pred[w]:
    e = (p, w)
    if not e in filed: continue #dropped: O(1)
    a = _cv_anchor(dom_tree, p, d)
    filed[e] = a
    tab[a] = tab.get(a, 0) + 1
  assert len(tab) > 0, ("reachable vertex lost every kept predecessor", w)
  return tab
def _cv_descend(dom_tree, pred, w):
  #event (3), era descent (lem:era): the table collapsed to a single class;
  #descend level by level, re-filing all kept predecessors at each level,
  #until two classes separate or a predecessor equals the candidate parent.
  #Each level-step strictly deepens the candidate -- pool (iii).
  _CV_STATS["cveradesc"] += 1
  (d2,) = _CV["table"][w]
  while True:
    _CV_STATS["cverasteps"] += 1
    tab = _cv_refile_w(dom_tree, pred, w, d2)
    if len(tab) >= 2 or d2 in tab:
      _CV["table"][w] = tab
      return d2
    (d2,) = tab
def _cv_relink(succ, dom_tree, jsucc, w, nd, guard):
  #relink w under nd, maintaining the join-edge index exactly as the full
  #drivers do.  Era-descent relinks assert the descent guard (lem:examsound
  #(ii): strict maintained-descendant of the old parent); contracted-solve
  #adoptions assert acyclicity safety only (their targets are exact by
  #thm:exact, but adoption chains need not pass through the old parent).
  po = dom_tree.pred[w]
  assert nd != po and nd != w and not dom_tree.isAncestor(nd, w), ("relink cycle", w, po, nd)
  if guard:
    assert dom_tree.isAncestor(nd, po), ("descent guard violated", w, po, nd)
  hook = _CV["on_relink"]
  if not hook is None: hook(w, po, nd)
  _CV_STATS["cvrelinks"] += 1
  _lh_touch(w); _lh_dirty(po); _lh_dirty(nd) #membership changed both sides
  if w in succ[po]: jsucc[po].add(w)
  if w in jsucc[nd]: jsucc[nd].remove(w)
  dom_tree.remove_edge(po, w); dom_tree.add_edge(nd, w)
def _cv_trigger(succ, pred, dom_tree, jsucc, z, work):
  #event (2), movement triggers: enumerate every out-edge of the relinked
  #subtree; O(1) dropped tests (unfiled = deleted/detached; dominated-by-
  #target against the current tree), else one anchor query re-files the edge
  filed = _CV["filed"]
  for p in dom_tree.bfsSubTree(z):
    for u in succ[p]:
      _CV_STATS["cvtrig"] += 1
      e = (p, u)
      a_old = filed.get(e)
      if a_old is None: continue #dropped: O(1)
      if dom_tree.isAncestor(p, u): #dominated by target: permanent drop
        del filed[e]
        _cv_unfile(u, a_old)
        work.add(u)
        continue
      a_new = _cv_anchor(dom_tree, p, dom_tree.pred[u])
      if a_new != a_old:
        filed[e] = a_new
        _cv_unfile(u, a_old); _cv_file(u, a_new)
        work.add(u)
def _cv_cascade(succ, pred, dom_tree, jsucc, work):
  #drain the trigger worklist: every vertex whose table changed is checked
  #for collapse; a collapse era-descends, relinks, and fires event (2) for
  #the carried subtree.  Terminates: every productive pop strictly deepens.
  relinks = 0
  while work:
    u = work.pop()
    if not u in dom_tree.pred: continue
    if not _cv_collapsed(dom_tree, u): continue
    nd = _cv_descend(dom_tree, pred, u)
    _cv_relink(succ, dom_tree, jsucc, u, nd, True)
    relinks += 1
    _cv_trigger(succ, pred, dom_tree, jsucc, u, work)
  return relinks
def _cv_seed_scan(succ, y):
  #one traversal serving both idealized oracle queries of the seed: is
  #SCC_{G'}(y) non-trivial (a successor path re-enters y), and what is
  #reach(y) (lem:downstream confines every possible change to it).  Stands in
  #for a maintained decremental SCC/reachability structure (lacki2013);
  #volume counted in cvsccvol, never charged to Phi_s.
  seen, st, back = {y}, [y], False
  while st:
    v = st.pop()
    for u in succ[v]:
      _CV_STATS["cvsccvol"] += 1
      if u == y: back = True
      elif not u in seen:
        seen.add(u); st.append(u)
  return back, seen
def _cv_two_paths(succ, d, y, surv=None):
  #the EXACT dismissal certificate (paper thm:twopaths): the deletion changed
  #nothing anywhere IFF two internally vertex-disjoint d->y paths survive in
  #G'.  Realized as a max flow on the vertex-split network: interior vertices
  #capacity 1, edges capacity 2 (so a kept parent edge (d,y), a path with no
  #interior, certifies alone = lem:pin).  ROUND 14: returns (flow, pair) --
  #a 2-flow is DECOMPOSED into its two internally disjoint paths so the
  #cache (_cv_cert_query) can store them, and a still-alive survivor of a
  #struck pair seeds the flow, making repair ONE augmentation instead of two
  #(any feasible 1-flow extends to a maximum flow; the verdict is the same).
  #Volume (residual arcs touched, counted in cvtwovol) is the MISS-ONLY
  #currency, never charged to Phi_s: amortizing the misses below the
  #per-miss O(m) worst case IS the residual open problem (rem:divrepair) --
  #the hit side is already O(n) per deletion, inside conj:mn's budget.
  cap = {}
  def add(u, v, c):
    cap[(u, v)] = cap.get((u, v), 0) + c
    cap.setdefault((v, u), 0)
  seen, st = {d}, [d]
  while st:
    a = st.pop()
    for b in succ[a]:
      if a == y or b == d or a == b: continue
      add((1, a), (0, b), 2) #(1,v) = out-copy, (0,v) = in-copy
      if not b in seen: seen.add(b); st.append(b)
  for v in seen:
    if v != d and v != y: add((0, v), (1, v), 1)
  src, snk = (1, d), (0, y)
  flow = 0
  if not surv is None:
    #seed one unit of flow along the verified-alive surviving path: all its
    #arcs are in the network (its vertices are succ-reachable from d)
    for i in range(len(surv) - 1):
      cap[((1, surv[i]), (0, surv[i + 1]))] -= 1
      cap[((0, surv[i + 1]), (1, surv[i]))] += 1
    for v in surv[1:-1]:
      cap[((0, v), (1, v))] -= 1
      cap[((1, v), (0, v))] += 1
    flow = 1
  adj = {}
  for (u, v) in cap: adj.setdefault(u, []).append(v)
  while flow < 2:
    parent, q, found = {src: None}, [src], False
    qi = 0
    while qi < len(q) and not found:
      u = q[qi]; qi += 1
      for v in adj.get(u, ()):
        _CV_STATS["cvtwovol"] += 1
        if not v in parent and cap[(u, v)] > 0:
          parent[v] = u
          if v == snk: found = True; break
          q.append(v)
    if not found: break
    v = snk
    while not parent[v] is None:
      u = parent[v]
      cap[(u, v)] -= 1
      cap[(v, u)] += 1
      v = u
    flow += 1
  if flow < 2: return flow, None
  #decompose the 2-flow: flow on an arc = original capacity minus residual
  #(edge arcs orig 2, split arcs orig 1, reverse arcs orig 0); only the kept
  #parent edge can carry both units (every other route crosses a cap-1
  #split), so the two extracted paths are internally vertex-disjoint
  fl = {}
  for uv, c in cap.items():
    (s, a), (t, b) = uv
    o = 2 if (s == 1 and t == 0 and a != b) else (1 if (s == 0 and t == 1 and a == b) else 0)
    if o > c: fl[uv] = o - c
  out = {}
  for (u, v) in fl: out.setdefault(u, []).append(v)
  pair = []
  for _ in range(2):
    path, u = [d], (1, d)
    while True:
      v = out[u][-1]
      fl[(u, v)] -= 1
      if not fl[(u, v)]: out[u].pop()
      b = v[1]
      path.append(b)
      if b == y: break
      u = (1, b)
    pair.append(tuple(path))
  return flow, pair
def _cv_path_alive(succ, path):
  #the HIT walk: one O(1) set-membership test per stored edge against the
  #current graph.  Deletions only remove edges, so a fully-alive stored pair
  #is STILL a thm:twopaths witness -- the hit side of every certificate
  #query costs O(n) worst case, unconditionally inside conj:mn's budget.
  for i in range(len(path) - 1):
    _CV_STATS["cvcver"] += 1
    a = path[i]
    if not a in succ or not path[i + 1] in succ[a]: return False
  return True
def _cv_cert_query(succ, x, z, y):
  #ROUND 14 (paper thm:cache): the certificate MATERIALIZED.  The stored
  #entry (z, p1, p2) is trusted only after re-verification: same source z
  #(idom moves end eras; a malign solve pops the entry) and every edge of
  #both paths alive.  Miss taxonomy: cold = no entry for this era (first
  #query, or the head's era ended); final-edge = the deleted edge (x,y) is a
  #stored penultimate arc, i.e. THIS deletion struck the certificate;
  #interior = an earlier deletion elsewhere broke the pair and lazy
  #verification only discovered it now.  The conjecture's residue after this
  #round is exactly the HOT misses (final-edge + interior): cold misses are
  #one per era, and hits are O(n).
  ent = _CV["pair"].get(y)
  surv = None
  if not ent is None and ent[0] == z:
    a1 = _cv_path_alive(succ, ent[1])
    a2 = _cv_path_alive(succ, ent[2])
    if a1 and a2:
      _CV_STATS["cvchit"] += 1
      return 2
    if x == ent[1][-2] or x == ent[2][-2]:
      _CV_STATS["cvcfin"] += 1 #the deletion struck a stored penultimate
    else:
      _CV_STATS["cvcint"] += 1 #an earlier deletion broke the pair (lazy)
    surv = ent[1] if a1 else (ent[2] if a2 else None)
  else:
    _CV_STATS["cvccold"] += 1 #first query of this head's era
  flow, pair = _cv_two_paths(succ, z, y, surv)
  if flow >= 2:
    _CV["pair"][y] = (z, pair[0], pair[1])
    return 2
  _CV["pair"].pop(y, None) #malign: the era ends, the next query is cold
  return flow
def _lh_dirty(h):
  #a family whose child set or key sets changed beyond the O(1) deletion
  #event loses its order; the next certificate query rebuilds it (cold)
  _LH["pos"].pop(h, None); _LH["st"].pop(h, None); _LH["side"].pop(h, None)
  _LH["dep"].pop(h, None); _LH["srt"].pop(h, None); _LH["pend"].pop(h, None)
  _LH["rec"].pop(h, None)
  _LH["tokocc"].pop(h, None); _LH["tokowner"].pop(h, None)
def _lh_touch(w):
  #any refiling of head w's table (triggers, era descent, movers) dirties
  #the family w's buckets were built under
  h = _LH["fam"].get(w)
  if not h is None: _lh_dirty(h)
def _lh_clear():
  for k in ("pos", "st", "side", "dep", "srt", "pend", "fam", "bill", "dels",
            "xt", "s0", "bn", "bcls", "used", "sj", "anc0", "rec", "fbn",
             "arm", "ep", "ac", "nmax", "bc", "xp", "cx", "db", "mh",
             "fbill", "mvd", "tp", "cfh", "scnt", "tokocc", "tokowner"):
    _LH[k].clear()
def _lh_edge_gone(y, z, a):
  #event (1) for the low-high structure: the deleted edge's anchor class
  #emptied.  O(1) bucket update; a validity flip is REPORTED EAGERLY here
  #(thm:break(i)) -- the family goes pending and the next certificate
  #query repairs it, so no stale state is ever trusted.
  stf = _LH["st"].get(z)
  if stf is None: return
  s = stf.get(y)
  if s is None: return
  was = s[2] or (s[0] > 0 and s[1] > 0)
  if a == z:
    s[2] = 0
    #ROUND 28 -- ANCHOR LOSS.  Until this instant the head needed no
    #low-high split at all, so the constructor placed it through the
    #anchored fallback with NO threshold; from this instant it is an
    #ordinary head at whatever position that gave it.  Measurement:
    #105 of the battery's 248 fragile breaks arrive by exactly this
    #route, which is why a balanced two-sided THRESHOLD cannot help --
    #the threshold was never applied to these heads.  Under
    #_LH["recen"] the head is queued for a single-head median move at
    #the next quiescent query, which restores min(lo, hi) >= ceil((k-1)/2)
    #and so makes its next break halving-charged.  Anchors die once, so
    #this costs at most n_h re-centrings per family lifetime.
    if _LH["recen"] and s[0] > 0 and s[1] > 0:
      _LH["rec"].setdefault(z, set()).add(y)
  elif a != y:
    pos = _LH["pos"][z]
    si = 0 if pos[a] < pos[y] else 1
    s[si] -= 1
    sides = _LH["side"].get(z)
    if sides is not None:
      sides[y][si].discard(a)
    _LH["dep"][z][a].discard(y)
  if was and not (s[2] or (s[0] > 0 and s[1] > 0)):
    _CV_STATS["cvlhbrk"] += 1
    #ROUND 33 -- B_h, THE QUANTITY EVERYTHING NOW REDUCES TO.  Every wave
    #is seeded by exactly one DELETION-break and the governor caps a wave
    #at 32 n_h + 512 units, so C_h <= (32 n_h + 512) B_h: the crossing
    #supply of thm:crossbill is quadratic exactly when a family suffers
    #O(n_h) deletion-breaks over its whole life.  The halving law gives
    #O(log k) per head, hence O(n_h log kbar) -- which reproduces
    #O(mn log n) and nothing better.  So THE ENTIRE GAP BETWEEN THE PROVED
    #O(mn log n) AND conj:mn IS THIS ONE RATIO.
    #ROUND 42: a dying BACKWARD arc decrements B, which is one of the two
    #terms thm:backarc's first statement omitted.
    _pz = _LH["pos"].get(z)
    if _pz and a in _pz and y in _pz and _pz[a] > _pz[y]:
      _CV_STATS["cvlhbdie"] += 1
    db = _LH["db"]
    db[z] = db.get(z, 0) + 1
    nz = _LH["nmax"].get(z, 0) or len(_LH["pos"].get(z, ()))
    if nz:
      rx = (1000 * db[z]) // nz
      if rx > _CV_STATS["cvlhdbrx"]:
        _CV_STATS["cvlhdbrx"] = rx
        _CV_STATS["cvlhdbrn"] = nz
        _CV_STATS["cvlhdbrb"] = db[z]
    #ROUND 28 -- THE ARC CREDIT.  Every deletion-break consumes at
    #least the head's OWN arc that emptied the side, and in general the
    #arcs it lost since its last repair.  Arcs are deleted once, so
    #this is a GLOBAL charge, not the local one the crossing recursion
    #already proved cannot contract.  `used` is what the break spent.
    s0e = _LH["s0"].get(z)
    if s0e is not None and y in s0e:
      _LH["used"][y] = max(1, sum(s0e[y]) - (s[0] + s[1]))
    else:
      _LH["used"][y] = 1
    #ROUND 28: the head's LIFETIME deletion-break index (flat, so it
    #survives cold rebuilds -- the halving law is a per-head lifetime
    #statement).  Every wave is seeded by exactly one such break
    #(round 27), so this indexes the wave that is about to run and
    #tells us WHICH break in a head's halving sequence truncates.
    _LH["bn"][y] = _LH["bn"].get(y, 0) + 1
    #ROUND 27: is this break crossing-assisted, or did it consume the
    #head's own arcs outright?
    xt = _LH["xt"].get(z)
    s0 = _LH["s0"].get(z)
    if a == z:
      #ROUND 28 -- THE ANCHOR RUNG, and it is a THEOREM, not a class to
      #be closed later.  This break was caused by the deletion of the
      #head's PARENT edge h -> c.  A head is anchored exactly while that
      #edge lives; deletions never restore it, so a head can suffer this
      #break AT MOST ONCE in the whole run.  Hence at most n_h such
      #breaks per family, at most n_h truncations from them, and O(mn)
      #overall -- with no hypothesis, no halving law, and no charge.
      #This is where the constructor's anchored fallback (which applies
      #no threshold, because an anchored head needs no low-high split)
      #sends its bill, and it is affordable.
      _CV_STATS["cvlhancbrk"] += 1
      _LH["bcls"][y] = "a"
    elif xt and xt.get(y):
      _CV_STATS["cvlhxassist"] += 1           #crossings thinned it: free
      _LH["bcls"][y] = "x"
    elif s0 is None:
      _CV_STATS["cvlhpurebrk"] += 1
      _LH["bcls"][y] = "h"
    else:
      #which side emptied, and how full was it at the last repair?
      #ROUND 28: the charge is against the head's degree AT THAT REPAIR
      #(k0 = lo + hi then), NOT against what survives now.  Round 27
      #compared the emptied side to the surviving side, which is a
      #WEAKER test -- the arcs the break itself consumed are missing
      #from the survivor -- and so credited breaks that do not halve.
      #The charge is side >= ceil((k0-1)/2), which drops the degree to
      #floor((k0+1)/2) -- a constant-factor contraction (3 -> 2 -> 1 as
      #much as 100 -> 50 -> 25), so a head admits O(log k) such breaks
      #over its whole lifetime.  Demanding the exact 2*side >= k0
      #instead would be wrong in the other direction: sides sum to k0,
      #so NO head of odd degree can ever meet it on its smaller side,
      #and every k = 3 head would be miscounted as fragile forever.
      s0y = s0.get(y, (0, 0))
      side = s0y[0 if s[0] == 0 else 1]
      k0 = s0y[0] + s0y[1]
      if side * 2 >= k0 - 1:
        _CV_STATS["cvlhpurebrk"] += 1         #halving-charged
        _LH["bcls"][y] = "h"
      else:
        _CV_STATS["cvlhfragbrk"] += 1         #fragile side: the residue
        _LH["bcls"][y] = "f"
        #ROUND 28: WHERE did the fragile state come from -- the cold
        #constructor, a plain median landing, or an ESCALATED one?
        sj = _LH["sj"].get(y, 0)
        _CV_STATS["cvlhfg" + ("0" if sj == 0 else "1" if sj == 1 else "2")] += 1
        #ROUND 28 -- IS FRAGILITY SELF-SUSTAINING?  A fragile break is
        #repaired like any other, and a median landing leaves both sides
        #at ~k/2, which makes the NEXT break of that head halving-charged.
        #So fragility should not chain: it must be RE-ARMED by an
        #unbalanced repair (a cold rebuild, a static-rung build, or an
        #escalated landing) before it can strike again -- the same shape
        #as thm:noarm.  If the per-head fragile count stays O(1), the
        #class is bounded by the number of unbalanced repairs rather than
        #by the number of arcs, which is what the log bound needs.
        #ROUND 29 -- THE ARMING IS CONSUMED.  A fragile break is exactly
        #a break of an ARMED head (the assert is the biconditional of
        #_lh_armed: the emptied side is the small one, since the large
        #one always meets the charge), and the repair that follows
        #either re-arms the head or does not -- but this arming is spent
        #either way.  So fragile breaks <= armings issued, with equality
        #only if every arming is used.  cvlharmuse measures the take-up
        #rate: the gap between it and cvlharm is how much of the arming
        #bound is slack.
        assert _LH["arm"].get(y), \
          ("fragile break of an UNARMED head -- thm:medianbal broken",
           y, s0y, k0)
        _LH["arm"][y] = 0
        _CV_STATS["cvlharmuse"] += 1
        #ROUND 29 -- THE EPOCH COUNT, the quantity the O(mn log n) target
        #actually needs.  Armings are issued wholesale (see the census)
        #but CONSUMED one per head per epoch, an epoch being the stretch
        #between two installs of this family: the repair after a fragile
        #break is a median landing, which by thm:medianbal cannot re-arm,
        #so within one epoch a head breaks fragilely AT MOST ONCE and the
        #epoch's fragile count is bounded by the number of heads whose
        #small side dies in it.  Whether THAT is O(1) or Theta(n_h) is
        #the open question; this measures it directly rather than through
        #the arming bound, which is loose by the take-up rate.
        ep = _LH["ep"]
        ep[z] = ep.get(z, 0) + 1
        if ep[z] > _CV_STATS["cvlhepmx"]: _CV_STATS["cvlhepmx"] = ep[z]
        nf = len(_LH["pos"].get(z, ()))
        if nf:
          rx = (1000 * ep[z]) // nf
          if rx > _CV_STATS["cvlheprx"]: _CV_STATS["cvlheprx"] = rx
        fb = _LH["fbn"]
        fb[y] = fb.get(y, 0) + 1
        if fb[y] > _CV_STATS["cvlhfgmax"]: _CV_STATS["cvlhfgmax"] = fb[y]
        if fb[y] >= 2: _CV_STATS["cvlhfgrep"] += 1
        #ROUND 28: an ANCHORED head is placed by the constructor's
        #anchored fallback with NO threshold of any kind -- it does not
        #need a low-high split while its parent edge lives.  When that
        #edge dies (s[2] = 0 above) it becomes an ordinary head at
        #whatever arbitrary position it was handed, and no rule has
        #ever constrained its sides.  This counts the fragile breaks
        #that arrive by that route.
        if sj == 0 and _LH["anc0"].get(y): _CV_STATS["cvlhfganc"] += 1
    _LH["pend"][z].add(y)
def _lh_inputs(dom_tree, h):
  #family flat-problem inputs straight from the maintained class tables:
  #children of h, the anchored set (parent-edge key h), and per child the
  #DISTINCT sibling anchors backing >= 1 kept in-edge
  children = sorted(dom_tree.succ[h])
  cset = set(children)
  anchored, sibs, vol = set(), {}, 0
  for c in children:
    keys = _CV["table"][c]
    vol += len(keys) + 1
    if h in keys: anchored.add(c)
    sibs[c] = (set(keys) - {h, c}) & cset
  _CV_STATS["cvlhvol"] += vol
  return children, anchored, sibs
def _lh_constraint_components(children, anchored, sibs):
  """Components of the active flat low-high constraint incidence graph.

  An anchored target imposes no low-high constraint, so its incoming sibling
  supports must not connect otherwise independent components.  For every
  non-anchored target, the target and all its supporters belong to one
  component.  Independently valid component orders may then be concatenated
  without changing any constrained head's relative position against its
  supporters.
  """
  cset = set(children)
  anchored = set(anchored)
  adj = {c: set() for c in children}
  for c in children:
    if c in anchored:
      continue
    for a in set(sibs[c]) & cset:
      adj[c].add(a)
      adj[a].add(c)
  unseen = set(children)
  comps = []
  while unseen:
    seed = min(unseen)
    unseen.remove(seed)
    comp = {seed}
    stack = [seed]
    while stack:
      c = stack.pop()
      for a in sorted(adj[c]):
        if a in unseen:
          unseen.remove(a)
          comp.add(a)
          stack.append(a)
    comps.append(sorted(comp))
  return comps
def _lh_greedy_pass(children, anchored, sibs, eager, prefix=()):
  """One choose-last pass, optionally extending a fixed placement prefix.

  The returned sequence is in placement order (the eventual low-high order is
  its reverse).  ``done`` is false exactly when this pass stalls.
  """
  rev, highcnt, remcnt, thr = {}, {}, {}, {}
  for c in children:
    highcnt[c] = 0
    remcnt[c] = len(sibs[c])
    thr[c] = 1 if eager else max(1, len(sibs[c]) // 2)
    for a in sibs[c]:
      rev.setdefault(a, []).append(c)
  anch = sorted((c for c in children if c in anchored), reverse=True)
  ready, placed, out = [], set(), []
  def place(c):
    placed.add(c)
    out.append(c)
    for d in rev.get(c, ()):
      if d in placed:
        continue
      _CV_STATS["cvlhvol"] += 1
      highcnt[d] += 1
      remcnt[d] -= 1
      if d not in anchored and highcnt[d] >= thr[d] and remcnt[d] >= 1:
        ready.append(d)
  for c in prefix:
    if c in placed or c not in highcnt:
      return out, False
    if c not in anchored and not (
        highcnt[c] >= thr[c] and remcnt[c] >= 1):
      return out, False
    place(c)
  while len(out) < len(children):
    _CV_STATS["cvlhvol"] += 1
    c = None
    while ready:
      d = ready.pop()
      if d not in placed and highcnt[d] >= thr[d] and remcnt[d] >= 1:
        c = d
        break
    if c is None:
      while anch:
        d = anch.pop()
        if d not in placed:
          c = d
          break
    if c is None:
      return out, False
    place(c)
  return out, True
def _lh_greedy_stable(children, anchored, sibs):
  """Preserve the longest half-eager prefix extendible by the eager pass.

  This is an experimental constructor selected only by ``_LH["stable"]``.
  It never changes the shipped default.  At cut zero it is the historical
  eager retry, so it cannot lose a family that the old greedy could build.
  """
  partial, done = _lh_greedy_pass(children, anchored, sibs, eager=False)
  if done:
    return partial[::-1]
  _CV_STATS["cvlhstall"] += 1
  for cut in range(len(partial), -1, -1):
    _CV_STATS["cvlhtry"] += 1
    trial, complete = _lh_greedy_pass(
        children, anchored, sibs, eager=True, prefix=partial[:cut])
    if complete:
      _CV_STATS["cvlhroll"] += len(partial) - cut
      return trial[::-1]
  return None
def _lh_greedy(children, anchored, sibs, eager=None):
  #near-linear choose-last worklist constructor: a candidate takes the
  #last remaining slot iff anchored, or it has ENOUGH high supporters
  #placed and a low supporter remaining; non-anchored candidates
  #preferred.  A stall is NOT proof of unsolvability (the caller
  #consults the family flow).  ROUND 18 (thm:halfeager): "enough" is the
  #HALF-EAGER threshold max(1, ceil((k-1)/2)) of the head's k live
  #supporters, so fat heads are placed mid-supporters (both sides ~k/2)
  #and can no longer seed their own readier towers -- the eager
  #threshold 1 emits the mirror tower of thm:mirror, whose fallback
  #re-solves re-arm the turnstile of thm:turnstile at one cap-truncation
  #per deletion.  For k <= 3 the two thresholds coincide, so every
  #round-17 family cold order is bit-identical.  A half-eager stall is
  #retried with the eager threshold (still a valid order when it
  #completes) before the caller's flow + complete-search ladder.
  #ROUND 28 -- THE BALANCED (TWO-SIDED) VARIANT, _LH["bal"].  The
  #half-eager rule guards the HIGH side only (highcnt >= thr) and asks
  #merely remcnt > 0 of the low side, so a rebuild leaves lo >= 1 and
  #nothing more -- that asymmetry IS the FRAGILE break class of the
  #round-27 ledger, and with it the gap to A_h = O(n_h log n_h).  Under
  #`bal` the low side carries the SAME threshold, so a head is emitted
  #only while at least thr of its supporters are still unplaced.  Since
  #highcnt + remcnt == k identically, this is a WINDOW, not a floor:
  #the head must be taken while its supporters are about half placed,
  #and a candidate that misses the window can never be emitted (the
  #caller's eager retry, then the flow + bounded search + static rung,
  #absorb the stall).  Whether that window is affordable is exactly
  #what round 28 measures.
  if eager is None and _LH["stable"] and not _LH["nohalf"]:
    return _lh_greedy_stable(children, anchored, sibs)
  if eager is None and _LH["localcomp"]:
    comps = _lh_constraint_components(children, anchored, sibs)
    if len(comps) > 1:
      _CV_STATS["cvlhparts"] += len(comps)
      if len(comps) > _CV_STATS["cvlhpartmx"]:
        _CV_STATS["cvlhpartmx"] = len(comps)
      order = []
      for comp in comps:
        cset = set(comp)
        local = {c: set(sibs[c]) & cset for c in comp}
        part = _lh_greedy(comp, set(anchored) & cset, local,
                          eager=_LH["nohalf"])
        if part is None:
          return None
        order.extend(part)
      return order
  if eager is None: eager = _LH["nohalf"]
  bal = bool(_LH["bal"]) and not eager
  rev, highcnt, remcnt, thr, lothr = {}, {}, {}, {}, {}
  for c in children:
    highcnt[c] = 0
    remcnt[c] = len(sibs[c])
    thr[c] = 1 if eager else max(1, len(sibs[c]) // 2)
    lothr[c] = max(1, len(sibs[c]) // 2) if bal else 1
    for a in sibs[c]: rev.setdefault(a, []).append(c)
  anch = sorted((c for c in children if c in anchored), reverse=True)
  ready, placed, out = [], set(), []
  while len(out) < len(children):
    _CV_STATS["cvlhvol"] += 1
    c = None
    while ready:
      d = ready.pop()
      if not d in placed and highcnt[d] >= thr[d] and remcnt[d] >= lothr[d]:
        c = d; break
    if c is None:
      while anch:
        d = anch.pop()
        if not d in placed: c = d; break
    if c is None:
      if not eager:
        _CV_STATS["cvlhstall"] += 1
        return _lh_greedy(children, anchored, sibs, eager=True)
      return None
    placed.add(c); out.append(c)
    for d in rev.get(c, ()):
      if d in placed: continue
      _CV_STATS["cvlhvol"] += 1
      highcnt[d] += 1
      remcnt[d] -= 1
      if not d in anchored and highcnt[d] >= thr[d] and remcnt[d] >= lothr[d]:
        ready.append(d)
  out.reverse()
  return out
def _lh_solve_bt(children, anchored, sibs, budget):
  #complete memoized choose-last search: only reached when the greedy
  #stalls on an instance the family flow certified SOLVABLE; failed states
  #memoize on the remaining set (the placed-supporter condition is a
  #function of it)
  all_c = frozenset(children)
  fail = set()
  out = []
  limit = _CV_STATS["cvlhvol"] + budget
  def rec(rem):
    if not rem: return True
    if rem in fail: return False
    if _CV_STATS["cvlhvol"] > limit: raise TimeoutError
    placed = all_c - rem
    cands = sorted(c for c in rem if not c in anchored) + \
            sorted(c for c in rem if c in anchored)
    for c in cands:
      _CV_STATS["cvlhvol"] += 1
      if not c in anchored:
        if not (sibs[c] & placed): continue
        if not (sibs[c] & (rem - {c})): continue
      if rec(rem - frozenset((c,))):
        out.append(c)
        return True
    fail.add(rem)
    return False
  try:
    ok = rec(all_c)
  except TimeoutError:
    return "giveup"
  return out if ok else None
def _lh_solve_static(children, anchored, sibs, fixed=None):
  #ROUND 24 -- the STATIC RUNG (thm:mend): the Georgiadis--Tarjan
  #low-high construction via SEMI-DOMINATORS (arXiv:1210.8303 / TALG
  #2016, Algorithms 8 + 7) specialized to the FLAT family graph
  #z -> a (a anchored), a -> c (a in sibs[c]).  The flat problem is
  #solvable iff the family graph's dominator tree is the STAR on z
  #(the GT certification theorem); when it is: (1) a DFS tree F with
  #preorder numbers, semi-dominators sd(v), relative dominators rd(v),
  #and last-arc sources g(v) (the winning predecessor of the
  #semi-dominator computation; on value ties the ancestor-case witness
  #is preferred and the tree arc taken last -- the construction is
  #fragile to seemingly equivalent variants, see the paper's
  #figure-13 counterexample); (2) Algorithm 8 colors each vertex and
  #assigns {b(v), r(v)} = {g(v), f(v)}, yielding two INDEPENDENT
  #spanning trees; (3) Algorithm 7 peels a vertex whose in-degree in
  #the B/R arc set exceeds its B/R child count, splices its single
  #child past it (the MIRRORED case swaps B and R for the whole step,
  #insert rule included), and re-inserts in reverse peel order next to
  #its recorded anchor parent.  Flatness makes every derived arc the
  #arc itself.  Verified against brute force on 9,000 random flat
  #instances (zero mismatches) and on every deadlocked band geometry.
  #Returns the order, or None with EXACT meaning: the flat problem is
  #unsolvable (some head lost its two-path family access).  This rung
  #retires the bounded-search giveup: the round-24 MISS BOMB (family
  ##17 below) drives the old giveup path to 3.45x the m_h n_h budget
  #in miss-only certificate flow (thm:philb's wall through the pair
  #cache), while under the static rung every solvable family BUILDS,
  #thm:break maintenance is total, and the interior miss class is
  #empty pipeline-wide -- the dismissal side closes at O(mn).
  #Reference realization O(n_h m_h); the original runs in O(m_h).
  n = len(children)
  cset = set(children)
  anchored = set(anchored) & cset
  sibs = {c: set(sibs.get(c, ())) & cset for c in children}
  Z = -1
  succ = {Z: sorted(anchored)}
  preds = {}
  for c in children:
    succ.setdefault(c, [])
    preds[c] = sorted(sibs[c])
  for c in children:
    for a in sorted(sibs[c]):
      succ[a].append(c)
  for a in sorted(anchored):
    preds[a] = [Z] + preds[a]
  for v in succ:
    succ[v] = sorted(set(succ[v]))
    _CV_STATS["cvlhvol"] += len(succ[v]) + 1
  #-- solvability: the family graph's dominator tree must be the star
  order0, stack, onit = [], [(Z, iter(succ[Z]))], {Z}
  while stack:
    v, it = stack[-1]
    adv = False
    for w in it:
      if w not in onit:
        onit.add(w)
        stack.append((w, iter(succ[w])))
        adv = True
        break
    if not adv:
      order0.append(v); stack.pop()
  if len(onit) <= n:                    # unreachable child: unsolvable
    return None
  rpo0 = order0[::-1]
  ridx = {v: i for i, v in enumerate(rpo0)}
  idom = {Z: Z}
  changed = True
  while changed:
    changed = False
    for v in rpo0[1:]:
      cand = None
      for p in preds[v]:
        if p in idom:
          if cand is None: cand = p
          else:
            a, b = cand, p
            while a != b:
              while ridx[a] > ridx[b]: a = idom[a]
              while ridx[b] > ridx[a]: b = idom[b]
            cand = a
      _CV_STATS["cvlhvol"] += 1
      if cand is not None and idom.get(v) != cand:
        idom[v] = cand; changed = True
  if any(idom.get(c) != Z for c in children):
    return None
  #-- DFS tree F from Z, PREORDER numbers ------------------------------
  f = {Z: None}
  pre = {Z: 0}
  cnt = 1
  stack = [(Z, iter(succ[Z]))]
  while stack:
    v, it = stack[-1]
    adv = False
    for w in it:
      if w not in f:
        f[w] = v
        pre[w] = cnt
        cnt += 1
        stack.append((w, iter(succ[w])))
        adv = True
        break
    if not adv:
      stack.pop()
  byn = {pre[v]: v for v in pre}
  #-- semi-dominators + last-arc sources, decreasing preorder ----------
  sd = {Z: 0}
  g = {}
  for vn in range(n, 0, -1):
    v = byn[vn]
    best = bestw = bestrank = None
    for w in preds[v]:
      _CV_STATS["cvlhvol"] += 1
      if pre[w] < vn:
        cand = pre[w]
      else:
        cand = None
        u = w
        while u is not None and pre[u] > vn:
          su = sd[u]
          if cand is None or su < cand: cand = su
          u = f[u]
      if cand is None: continue
      rank = 0 if pre[w] > vn else (1 if w != f[v] else 2)
      if best is None or cand < best or (cand == best
                                         and rank < bestrank):
        best, bestw, bestrank = cand, w, rank
    assert best is not None, ("static: no semidominator", v)
    sd[v] = best
    g[v] = bestw
  #-- relative dominators: x on F(sd(v), v] with sd(x) min, tie smallest
  rd = {}
  for vn in range(1, n + 1):
    v = byn[vn]
    bx, bsd = v, sd[v]
    u = v
    while f[u] is not None and pre[f[u]] > sd[v]:
      u = f[u]
      _CV_STATS["cvlhvol"] += 1
      if sd[u] < bsd or (sd[u] == bsd and pre[u] < pre[bx]):
        bx, bsd = u, sd[u]
    rd[v] = bx
  #-- Algorithm 8: the two independent spanning trees ------------------
  b, r = {}, {}
  for vn in range(1, n + 1):
    v = byn[vn]
    rv = rd[v]
    if sd[v] == sd[rv] or b.get(rv) == f[rv]:
      b[v], r[v] = g[v], f[v]
    else:
      b[v], r[v] = f[v], g[v]
  for v in children:
    if v in anchored:
      b[v] = r[v] = Z
  #-- Algorithm 7: peel + reverse insertion ----------------------------
  #If ``fixed`` is supplied, it is an already valid low-high order of a
  #self-contained complement W, and no arc of this sparse input enters W
  #from outside W.  The AuxiliaryLowHigh elimination can then stop on W
  #instead of one final vertex.  It peels only X=children-W and re-inserts
  #those vertices around the untouched W list.  The same child-splicing
  #proof applies, while W's own witnesses never change their relative order.
  #This is the linear sparse-input constructor needed to replace an
  #unguarded confirm-and-continue suffix; this Python reference still has
  #the O(n_h m_h) iterative dominator check above.
  fixed_order = None if fixed is None else list(fixed)
  fixed_set = set() if fixed_order is None else set(fixed_order)
  if fixed_order is not None:
    assert fixed_order and len(fixed_order) == len(fixed_set), \
      ("static extension: malformed fixed order", fixed_order)
    assert fixed_set <= cset, ("static extension: foreign vertex", fixed_set)
    fpos = {c: i for i, c in enumerate(fixed_order)}
    outside = cset - fixed_set
    for c in fixed_order:
      assert not (sibs[c] & outside), \
        ("static extension: outside arc enters fixed complement", c)
      if c not in anchored:
        assert any(fpos[a] < fpos[c] for a in sibs[c]) and \
               any(fpos[a] > fpos[c] for a in sibs[c]), \
          ("static extension: fixed complement is not certified", c)
  kidsB = {v: set() for v in children}; kidsB[Z] = set()
  kidsR = {v: set() for v in children}; kidsR[Z] = set()
  indeg = {}
  for v in children:
    kidsB[b[v]].add(v)
    kidsR[r[v]].add(v)
    indeg[v] = 1 if b[v] == r[v] else 2
  alive = set(children)
  peel = []          # (v, P, Q): insert v NEXT TO P, side chosen by Q
  while bool(alive - fixed_set) if fixed_order is not None \
      else len(alive) > 1:
    pick = None
    candidates = alive - fixed_set if fixed_order is not None else alive
    for v in sorted(candidates):
      _CV_STATS["cvlhvol"] += 1
      if indeg[v] > len(kidsB[v]) + len(kidsR[v]):
        pick = v
        break
    assert pick is not None, "static: no peelable vertex"
    v = pick
    if kidsR[v] and not kidsB[v]:
      swapB, swb = kidsR, r          # MIRRORED: swap B and R wholesale
      P, Q = r[v], b[v]
    else:
      swapB, swb = kidsB, b
      P, Q = b[v], r[v]
      assert not kidsR[v], ("static: not a leaf in either tree", v)
    if swapB[v]:
      assert len(swapB[v]) == 1, ("static: two children", v)
      w = next(iter(swapB[v]))
      swb[w] = swb[v]
      swapB[v].discard(w)
      swapB[swb[w]].add(w)
      indeg[w] = 1 if b[w] == r[w] else 2
    peel.append((v, P, Q))
    alive.discard(v)
    kidsB[b[v]].discard(v)
    kidsR[r[v]].discard(v)
  C = list(fixed_order) if fixed_order is not None else [next(iter(alive))]
  for v, P, Q in reversed(peel):
    _CV_STATS["cvlhvol"] += len(C) // 8 + 1
    if P == Z:
      C.insert(0, v)
      continue
    i = C.index(P)
    if Q == Z or (Q in C and C.index(Q) < i):
      C.insert(i, v)
    else:
      C.insert(i + 1, v)
  assert len(C) == n, ("static: lost a child", len(C), n)
  if fixed_order is not None:
    assert [c for c in C if c in fixed_set] == fixed_order, \
      ("static extension reordered fixed complement", fixed_order, C)
  #exactness guard: the emitted order must be valid outright
  pos = {c: i for i, c in enumerate(C)}
  for c in children:
    if c in anchored: continue
    assert any(pos[a] < pos[c] for a in sibs[c]) and \
           any(pos[a] > pos[c] for a in sibs[c]), \
      ("static order invalid", c)
  return C
def _lh_family_flow(succ_unused, h, children, anchored, sibs, y):
  #the CONTRACTED two-path certificate: two internally vertex-disjoint
  #h->y paths in the derived family graph.  By the unique-entry projection
  #(edges into a sibling subtree enter only at its root) this EQUALS
  #thm:twopaths on the full graph, so flow < 2 is an exact malign verdict
  #at family cost O(m_h) -- the round-13 certificate reappears one level
  #up, on the quotient.
  sh = {h: set(a for a in children if a in anchored)}
  for c in children:
    sh.setdefault(c, set())
    for a in sibs[c]: sh.setdefault(a, set()).add(c)
  t0 = _CV_STATS["cvtwovol"]
  flow, _ = _cv_two_paths(sh, h, y)
  _CV_STATS["cvlhvol"] += _CV_STATS["cvtwovol"] - t0
  _CV_STATS["cvtwovol"] = t0
  return flow
_LH_L = 60                                   #tag universe exponent
_LH_U = 1 << _LH_L
_LH_INF = float("inf")
def _lh_spread(z, t):
  #ROUND 25 -- EXACT ORDER MAINTENANCE (thm:govern(i)).  Rounds 15-24
  #placed heads at FLOAT midpoints, so a long wave could exhaust the
  #mantissa inside one gap and abort -- silently, to the full re-solve.
  #That guard, not the algorithm, decided several in-vivo events (every
  #ascending family's cap-truncation was float-aborted, and the
  #round-25 packing shows waves vanishing outright at chain length 12),
  #and it hid both the wave work already done and the fallback it
  #caused from every ledger.  Positions are now INTEGER TAGS in
  #[0, 2^60), maintained by the tree scheme of Itai-Konheim-Rodeh and
  #Bender et al.: to open room at tag t, walk up the implicit binary
  #tree of tag ranges to the smallest range whose occupancy is within
  #its level threshold (1/2 at the leaves falling to 1/4 at the root,
  #linear in the level) and spread that range's members evenly inside
  #it.  Every level's threshold leaves at least two tags per member, so
  #the reopened gap always admits a midpoint; the root is always in
  #balance (n_h <= 2^30 << U/4), so tag exhaustion is IMPOSSIBLE and
  #_lh_move_median has no failure exit left.  Spreading preserves list
  #ORDER and hence every srt index, so callers may hold indices across
  #it.  The retag count is returned and billed to the wave: the
  #substrate is metered like every other unit of wave work.
  srt = _LH["srt"][z]
  pos = _LH["pos"][z]
  for lev in range(1, _LH_L + 1):
    size = 1 << lev
    lo = (t >> lev) << lev
    i = _bisect.bisect_left(srt, (lo, -_LH_INF))
    j = _bisect.bisect_left(srt, (lo + size, -_LH_INF))
    c = j - i
    if 4 * _LH_L * (c + 1) <= size * (2 * _LH_L - lev): break
  else:
    assert False, ("tag universe exhausted", z, len(srt))
  step = size // (c + 1)
  for r in range(i, j):
    y = srt[r][1]
    p = lo + step * (r - i + 1)
    srt[r] = (p, y)
    pos[y] = p
  _CV_STATS["cvlhretag"] += c
  return c
def _lh_slot(z, ins):
  #a free tag strictly between srt[ins-1] and srt[ins], opening the gap
  #first if it is closed.  Returns (tag, retags).
  srt = _LH["srt"][z]
  lo_n, hi_n = srt[ins - 1][0], srt[ins][0]
  r = 0
  if hi_n - lo_n < 2:
    r = _lh_spread(z, lo_n)
    lo_n, hi_n = srt[ins - 1][0], srt[ins][0]
    assert hi_n - lo_n >= 2, ("spread left no room", z, ins)
  return (lo_n + hi_n) // 2, r
def _lh_armed(lo, hi):
  #ROUND 29 -- THE ARMING PREDICATE.  A head is ARMED when its smaller
  #side is too thin to pay for its own break: 2*min < k-1 is exactly the
  #negation of the round-28 halving charge, so a head breaks FRAGILE if
  #and only if it was armed at its last repair (the larger side always
  #satisfies 2*side >= k-1, so only the smaller one can be the fragile
  #one).  That biconditional is what makes the fragile class an
  #ARMING-count rather than a break-count, and it is asserted at every
  #fragile break below.
  k = lo + hi
  return 1 if k >= 2 and 2 * min(lo, hi) < k - 1 else 0
def _lh_sweep(order, children, anchored, sibs):
  #ROUND 29 -- THE BALANCING SWEEP (_LH["sweep"]).  The half-eager
  #constructor guards the HIGH side only, so a cold build may arm many
  #heads at once, and round 28 left "how many per rebuild?" as the whole
  #of the fragile class.  Round 28's `bal` attacked that inside the
  #greedy's choice function and was inert, for a reason that also says
  #what to do instead: a two-sided threshold is a WINDOW, and a head
  #that misses it can never be emitted at all, so the greedy stalls and
  #the order comes from some other rung.  A POST-PASS cannot stall: the
  #order is already valid, and each move is attempted and DECLINED if it
  #would invalidate a crossed dependent, so the sweep is a pure
  #improvement operator on an order that is correct with or without it.
  #Each armed head is slid to the far side of its median supporter --
  #exactly the position a median landing would give it -- at a cost of
  #one unit per crossed head, capped at 4 m_h + 16 for the whole family
  #so the sweep is asymptotically free against the build that precedes
  #it.  Whether it EMPTIES the fragile class is what round 29 measures.
  idx = {c: i for i, c in enumerate(order)}
  lo, hi, dep = {}, {}, {}
  tot = 0
  for c in children:
    l = sum(1 for a in sibs[c] if idx[a] < idx[c])
    lo[c] = l; hi[c] = len(sibs[c]) - l
    tot += len(sibs[c])
    for a in sibs[c]: dep.setdefault(a, set()).add(c)
  budget = 4 * tot + 16
  spent = 0
  for c in children:
    k = lo[c] + hi[c]
    if k < 2 or c in anchored: continue
    if not _lh_armed(lo[c], hi[c]): continue
    spots = sorted(idx[a] for a in sibs[c])
    t = (k - 1) // 2
    i = idx[c]
    if i < spots[t]:
      j, step = spots[t], 1                   #too low: slide up past it
    elif i > spots[t + 1]:
      j, step = spots[t + 1], -1              #too high: slide down before it
    else:
      continue                                #already straddling the median
    span = abs(j - i)
    if spent + span > budget:
      _CV_STATS["cvlhswpno"] += 1
      continue
    rng = range(i + 1, j + 1) if step > 0 else range(j, i)
    dc = dep.get(c, ())
    bad = False
    for r in rng:
      d = order[r]
      if not d in dc or d in anchored: continue
      #c passes from below d to above it (or the reverse): d loses one
      #from the side it is passing out of, and must not empty it
      if (lo[d] if step > 0 else hi[d]) <= 1: bad = True; break
    if bad:
      _CV_STATS["cvlhswpno"] += 1
      continue
    for r in rng:
      d = order[r]
      if not d in dc: continue
      if step > 0: lo[d] -= 1; hi[d] += 1
      else: lo[d] += 1; hi[d] -= 1
    if step > 0: order[i:j + 1] = order[i + 1:j + 1] + [c]
    else: order[j:i + 1] = [c] + order[j:i]
    for r in range(min(i, j), max(i, j) + 1): idx[order[r]] = r
    lo[c] = t + 1; hi[c] = k - t - 1
    spent += span
    _CV_STATS["cvlhswp"] += 1
  _CV_STATS["cvlhswpv"] += spent
  _CV_STATS["cvlhvol"] += spent + len(children)
def _lh_install(h, order, children, anchored, sibs):
  if _LH["sweep"]: _lh_sweep(order, children, anchored, sibs)
  step = _LH_U // (len(order) + 1)
  #ROUND 38 -- THE INSTALL RE-ARMING TERM.  thm:interleave is stated per
  #EPOCH because an install re-lays every position and so may flip a
  #pair with neither head moving; each such flip re-arms one crossing.
  #The crude bound on that is m_h per install, which is circular against
  #rem:mend -- so the quantity has to be MEASURED.  This compares the
  #outgoing layout with the incoming one on every surviving supporter
  #pair.
  _oldpos = _LH["pos"].get(h)
  _LH["pos"][h] = pos = {c: step * (i + 1) for i, c in enumerate(order)}
  stf, dep = {}, {}
  side = {} if _LH["sparseconf"] else None
  for c in children:
    if side is not None:
      los = {a for a in sibs[c] if pos[a] < pos[c]}
      his = set(sibs[c]) - los
      lo, hi = len(los), len(his)
      side[c] = [los, his]
    else:
      lo = sum(1 for a in sibs[c] if pos[a] < pos[c])
      hi = len(sibs[c]) - lo
    stf[c] = [lo, hi, 1 if c in anchored else 0]
    for a in sibs[c]: dep.setdefault(a, set()).add(c)
    _CV_STATS["cvlhvol"] += len(sibs[c]) + 1
    _LH["fam"][c] = h
  _LH["st"][h] = stf
  if side is None:
    _LH["side"].pop(h, None)
  else:
    _LH["side"][h] = side
  _bnew = 0
  for _c in children:
    _bnew += sum(1 for _a in sibs[_c] if pos[_a] > pos[_c])
  _bold = _LH["bn"].get(("btrue", h))
  if _bold is not None:
    _CV_STATS["cvlhbins"] += abs(_bnew - _bold)
  _LH["bn"][("btrue", h)] = _bnew
  if _bnew > _CV_STATS["cvlhbtru"]: _CV_STATS["cvlhbtru"] = _bnew
  if _oldpos:
    _nfl = _npr = 0
    for c in children:
      _pc = _oldpos.get(c)
      if _pc is None: continue
      for a in sibs[c]:
        _pa = _oldpos.get(a)
        if _pa is None: continue
        _npr += 1
        if (_pa < _pc) != (pos[a] < pos[c]): _nfl += 1
    _CV_STATS["cvlhinsf"] += _nfl
    _CV_STATS["cvlhinsp"] += _npr
    _CV_STATS["cvlhinsb"] += 1
    if _nfl > _CV_STATS["cvlhinsmx"]: _CV_STATS["cvlhinsmx"] = _nfl
    _nch = len(children)
    if _nch:
      _rx = (1000 * _nfl) // _nch
      if _rx > _CV_STATS["cvlhinsrx"]:
        _CV_STATS["cvlhinsrx"] = _rx
        _CV_STATS["cvlhinsrn"] = _nch
        _CV_STATS["cvlhinsrf"] = _nfl
  _LH["xt"][h] = {c: 0 for c in children}
  #ROUND 27: the emptied-side charge -- each head's (lo, hi) at its
  #last repair.  A break whose emptied side stood at >= ceil((k-1)/2)
  #then is HALVING-CHARGED: it consumed that many of the head's own
  #arcs, so a head admits at most log2(k) such breaks in its
  #lifetime.  The constructor guarantees this on the HIGH side only
  #(highcnt >= thr), so a post-rebuild LOW break may be fragile.
  _LH["s0"][h] = {c: (stf[c][0], stf[c][1]) for c in children}
  #ROUND 29 -- THE ARMING CENSUS.  thm:medianbal (asserted in
  #_lh_move_median) says a plain median landing NEVER arms, and round
  #28b measured that no fragile break follows one; so every fragile
  #break in the pipeline is licensed by an arming, and armings are
  #issued only here (the cold constructor and the static rung) and by
  #ESCALATED landings.  The fragile class is therefore bounded by the
  #number of armings, and the open question is exactly how many armings
  #ONE rebuild may issue.  If that is O(1), the class costs O(1) per
  #rebuild and the log bound closes on the rebuild potential the paper
  #already carries; if it is Theta(n_h), it does not, and no accounting
  #of the breaks themselves can rescue it.  This counts armings per
  #build, their maximum, and the maximum RATIO to n_h (in thousandths),
  #which is the quantity an adversary must drive to 1000.
  narm = 0
  for c in children:
    a = _lh_armed(stf[c][0], stf[c][1])
    _LH["arm"][c] = a
    if a and not c in anchored: narm += 1
  nfam = len(children)
  #ROUND 29 -- thm:nofund, WHY NO CONSTRUCTOR CAN CLOSE THE ARC CREDIT.
  #A break is self-funding (rem:arccredit) when the side it empties held
  #at least kbar = m_h/n_h arcs, so one might hope to place heads so that
  #every head's SMALL side clears kbar and every fragile break pays for
  #itself.  That is arithmetically impossible, and by a wide margin: the
  #small sides satisfy sum_c min(lo_c, hi_c) <= sum_c k_c/2 = m_h/2, so
  #AT MOST n_h/2 heads can have a small side of kbar at all -- under ANY
  #order, valid or not, shipped or hypothetical.  Sharper still for the
  #class that matters: a FRAGILE break needs its side below (k-1)/2 and
  #self-funding needs it at or above kbar, so only heads of degree
  #> 2 kbar + 1 can ever have a self-funding fragile break, and fewer
  #than n_h/2 heads can be that fat.  So the 4 self-funding truncations
  #of round 28 are not a small yield to be improved on by a better
  #constructor -- they are near the ceiling, and the 48-truncation
  #residue of conj:mn must be paid from some resource OTHER than the
  #breaking head's own arcs.  Both bounds are asserted here at every
  #install, on the shipped order and on every replay.
  mfam = 0
  for c in children: mfam += stf[c][0] + stf[c][1]
  nfund = nfat2 = 0
  for c in children:
    k = stf[c][0] + stf[c][1]
    if min(stf[c][0], stf[c][1]) * nfam >= mfam: nfund += 1
    if k * nfam > 2 * mfam + nfam: nfat2 += 1
  if mfam:
    assert 2 * nfund <= nfam, \
      ("thm:nofund: more than half the heads self-fundable", h, nfund, nfam)
    assert 2 * nfat2 <= nfam, \
      ("thm:nofund: more than half the heads above 2 kbar", h, nfat2, nfam)
  _CV_STATS["cvlhfund"] += nfund
  _CV_STATS["cvlhfat2"] += nfat2
  #ROUND 30 -- kbar, THE ONE GRAPH PARAMETER THE RESIDUE DEPENDS ON.
  #thm:thinfam makes conj:mn unconditional whenever the average degree
  #of every family is bounded, so the worst kbar the pipeline ever sees
  #is the parameter that says how far the theorem goes.
  if nfam:
    kb = (1000 * mfam) // nfam
    if kb > _CV_STATS["cvlhkbmx"]:
      _CV_STATS["cvlhkbmx"] = kb
      _CV_STATS["cvlhkbn"] = nfam
      _CV_STATS["cvlhkbm"] = mfam
  #ROUND 30: and m_h itself, for the SHARP form of thm:thinfam.  Unfolding
  #thm:govern one step (its budget is per DELETION, 32 n_h + 512) turns the
  #kbar factor into max_h m_h against n, which is a weaker demand: it asks
  #that no single family hold more than O(n) of the arcs, and is satisfied
  #outright by every sparse flowgraph since m_h <= m always.
  if mfam > _CV_STATS["cvlhmhmx"]: _CV_STATS["cvlhmhmx"] = mfam
  #ROUND 34: the family's own m_h, kept at its lifetime maximum, so the
  #crossing supply can be read against the ARCS as well as against n_h^2.
  #The round-34 gadget that realizes the halving log exactly reports
  #C_h -> m_h/2, which is the sharper of the two laws (m_h <= n_h^2).
  _LH["mh"][h] = max(_LH["mh"].get(h, 0), mfam)
  #ROUND 31 -- THE CRITICAL CENSUS.  A wave can only branch through a head
  #with a side of size exactly one, so the number of such heads standing in
  #the family is the fuel available to any wave seeded here.  The
  #constructor leaves every non-anchored head straddled at the median, so a
  #critical head is one the deletions have eroded; this counts them at every
  #install and reports the worst share of n_h ever standing.
  ncrit = 0
  for c in children:
    if c in anchored: continue
    lo, hi = stf[c][0], stf[c][1]
    if lo == 1 or hi == 1: ncrit += 1
  _CV_STATS["cvlhcrit"] += ncrit
  if ncrit > _CV_STATS["cvlhcritmx"]: _CV_STATS["cvlhcritmx"] = ncrit
  if nfam:
    rx = (1000 * ncrit) // nfam
    if rx > _CV_STATS["cvlhcritrx"]: _CV_STATS["cvlhcritrx"] = rx
  _LH["ep"][h] = 0                            #ROUND 29: a new epoch opens
  nz = max(_LH["nmax"].get(h, 0), nfam)
  _LH["nmax"][h] = nz
  #ROUND 29 -- THE REBUILD BILL IN THE SAME CURRENCY.  An install is an
  #O(m_h) re-solve, exactly like a truncation, so the family's rebuild
  #count faces the SAME O(n_h) test as A_h -- and the fragile class is
  #bounded by (rebuilds) x (armings consumed per epoch), so if rebuilds
  #per family were not already O(n_h) the truncation ledger would be
  #arguing about the smaller of two bills.  This measures the larger one.
  bc = _LH["bc"]
  bc[h] = bc.get(h, 0) + 1
  if nz:
    rx = (1000 * bc[h]) // nz
    if rx > _CV_STATS["cvlhbldrx"]:
      _CV_STATS["cvlhbldrx"] = rx
      _CV_STATS["cvlhbldrn"] = nz
      _CV_STATS["cvlhbldrb"] = bc[h]
  _CV_STATS["cvlhbld"] += 1
  _CV_STATS["cvlharm"] += narm
  _CV_STATS["cvlharmden"] += nfam
  if narm: _CV_STATS["cvlharmb"] += 1
  if narm > _CV_STATS["cvlharmmx"]: _CV_STATS["cvlharmmx"] = narm
  if nfam:
    rx = (1000 * narm) // nfam
    if rx > _CV_STATS["cvlharmrx"]: _CV_STATS["cvlharmrx"] = rx
  for c in children:
    _LH["anc0"][c] = 1 if c in anchored else 0
    #ROUND 28: this order IS the head's last repair, so the landing
    #stamp must be cleared -- otherwise a head that landed in some
    #earlier wave and was then rebuilt cold still reads as "landed",
    #and the fragility attribution credits the wave for the
    #constructor's work.
    _LH["sj"][c] = 0
  _LH["dep"][h] = dep
  for _c in children:
    _sc = sibs[_c]
    _dc = dep.get(_c, ())
    _CV_STATS["cvlhmutd"] += len(_sc)
    _CV_STATS["cvlhmutu"] += sum(1 for _a in _sc if _a in _dc)
  for _c, _ds in dep.items():
    _k = ("dmx", _c)
    if len(_ds) > _LH["bn"].get(_k, 0): _LH["bn"][_k] = len(_ds)
  _LH["srt"][h] = sorted((p, c) for c, p in pos.items())
  #ROUND 37 -- THE EPOCH BOUNDARY.  thm:interleave is an ALTERNATION
  #argument on each pair, and an install re-lays EVERY position, so a
  #pair can flip here with neither head moving.  The budget is therefore
  #per EPOCH, not per lifetime -- the machine caught this immediately,
  #which is why the ledgers are reset here rather than accumulated.
  _LH["xp"][h] = {}
  _LH["tp"][h] = {}
  for c in children:
    _LH["bn"].pop(("erev", c), None)
    _LH["mvd"].pop(c, None)
  _LH["pend"][h] = set()
def _lh_fast_repair(z, y, live):
  #the HALVING move (thm:break(v)): re-place the sole pending head at the
  #median of its live supporters.  Cost O(supporters + crossed children +
  #log n) via the order-maintenance structure; aborts to the full repair
  #on a position collision, float exhaustion, or a dependent that would
  #go invalid.
  pos = _LH["pos"][z]
  spots = sorted(pos[a] for a in live)
  k = len(spots)
  mid = (k - 1) // 2
  newp = (spots[mid] + spots[mid + 1]) // 2
  if newp == spots[mid] or newp == spots[mid + 1]: return False
  oldp = pos[y]
  srt = _LH["srt"][z]
  ci = _bisect.bisect_left(srt, (newp, -float("inf")))
  if ci < len(srt) and srt[ci][0] == newp: return False
  lo_r, hi_r = min(oldp, newp), max(oldp, newp)
  i = _bisect.bisect_right(srt, (lo_r, float("inf")))
  j = _bisect.bisect_left(srt, (hi_r, -float("inf")))
  depset = _LH["dep"][z].get(y, ())
  stf = _LH["st"][z]
  moves = []
  for p, c in srt[i:j]:
    if c == y: continue
    _CV_STATS["cvlhvol"] += 1
    if not c in depset: continue
    sc = stf[c]
    d = (-1, +1) if oldp < p else (+1, -1)
    if not sc[2] and (sc[0] + d[0] == 0 or sc[1] + d[1] == 0):
      return False
    moves.append((sc, d, c))
  for sc, d, _c in moves:
    sides = _LH["side"].get(z)
    if sides is not None:
      if d[0] < 0:
        sides[_c][0].discard(y); sides[_c][1].add(y)
      else:
        sides[_c][1].discard(y); sides[_c][0].add(y)
    sc[0] += d[0]; sc[1] += d[1]
  srt.pop(_bisect.bisect_left(srt, (oldp, y)))
  _bisect.insort(srt, (newp, y))
  pos[y] = newp
  #ROUND 38 -- THE 43.  The ledger below is updated HERE, before this
  #move bills a single crossing, and that ordering IS the content.  A
  #move that reverses direction OPENS a new monotone run, so the
  #crossings it delivers belong to the NEW run and must be charged
  #against a budget that already counts this reversal.  Round 37 updated
  #the ledger at the END of the move and so charged them against the
  #run just closed -- which is exactly, and only, why 43 crossings
  #exceeded the alternation budget by one apiece.  All 43 were reversing
  #moves; with the ledger armed first the budget holds outright.
  #ROUND 35 -- THE REVERSAL LEDGER, and it is the whole conjecture.
  #Within a MONOTONE RUN a head passes each position once, so it crosses
  #each of its dependents AT MOST ONCE over the entire run -- not once per
  #move.  Hence C_h <= sum_c |dep(c)| (1 + R_c) = m_h + sum_c |dep(c)| R_c
  #with R_c the head's direction REVERSALS, and C_h = O(m_h) -- which
  #closes conj:mn by thm:crossbill's cancellation -- exactly when
  #reversals are O(1) per head amortized.  The ARC-FED part of that is
  #already a theorem: a reversal needs the OPPOSITE side (about k_c/2) to
  #empty, and c owns only k_c arcs ever, so at most 2 reversals per head
  #can be paid for by its own arc deaths.  The residue is CROSSING-FED
  #reversals, and this counts them.
  mvd = _LH["mvd"]
  dnew = 1 if newp > oldp else -1
  dold = mvd.get(y)
  mvd[y] = dnew
  if dold is None: _CV_STATS["cvlhrun"] += 1
  elif dold != dnew:
    _CV_STATS["cvlhrev"] += 1
    _CV_STATS["cvlhrun"] += 1
    rv = _LH["bn"].get(("rev", y), 0) + 1
    _LH["bn"][("rev", y)] = rv
    _LH["bn"][("erev", y)] = _LH["bn"].get(("erev", y), 0) + 1
    _xdb = _LH["xt"].get(z, {}).get(y, 0)
    if _xdb: _CV_STATS["cvlhrevcrs"] += 1
    else:
      _CV_STATS["cvlhrevarc"] += 1
      _av = _LH["bn"].get(("arev", y), 0) + 1
      _LH["bn"][("arev", y)] = _av
      if _av > _CV_STATS["cvlhrevamx"]:
        _CV_STATS["cvlhrevamx"] = _av
        _CV_STATS["cvlhrevah"] = y
    _nd = len(_LH["dep"].get(z, {}).get(y, ()))
    _CV_STATS["cvlhrevdep"] += _nd
    _fd = _LH["bn"].get(("rdep", z), 0) + _nd
    _LH["bn"][("rdep", z)] = _fd
    _nzd = _LH["nmax"].get(z, 0) or len(_LH["pos"].get(z, ()))
    if _nzd:
      _rxd = (1000 * _fd) // _nzd
      if _rxd > _CV_STATS["cvlhrdrx"]:
        _CV_STATS["cvlhrdrx"] = _rxd
        _CV_STATS["cvlhrdrn"] = _nzd
        _CV_STATS["cvlhrdrv"] = _fd
    if rv > _CV_STATS["cvlhrevmx"]:
      _CV_STATS["cvlhrevmx"] = rv
      _CV_STATS["cvlhrevh"] = y
    fr = _LH["bn"]
    fk = ("frev", z)
    fv = fr.get(fk, 0) + 1
    fr[fk] = fv
    nz = _LH["nmax"].get(z, 0) or len(_LH["pos"].get(z, ()))
    if nz:
      rx = (1000 * fv) // nz
      if rx > _CV_STATS["cvlhrevrx"]:
        _CV_STATS["cvlhrevrx"] = rx
        _CV_STATS["cvlhrevrn"] = nz
  #ROUND 37: the round-15 FAST path also changes positions, so it must
  #bill the pair ledgers exactly as the cascading repair does -- both
  #the CROSSINGS it delivers and the TRAVEL it performs.  Leaving it
  #unbilled is what broke the alternation budget on the first run.
  _xpz = _LH["xp"].setdefault(z, {})
  _tpz = _LH["tp"].setdefault(z, {})
  _fnt = 0
  for a in live:
    pa = pos.get(a)
    if pa is not None and lo_r < pa < hi_r:
      _fnt += 1
      _CV_STATS["cvlhtrav"] += 1
      if a in _LH["dep"].get(z, {}).get(y, ()): _CV_STATS["cvlhtmut"] += 1
      else: _CV_STATS["cvlhtasy"] += 1
      _tpz[(a, y)] = _tpz.get((a, y), 0) + 1
  for _sc, _d, _c in moves:
    _kp = (y, _c)
    _v = _xpz.get(_kp, 0) + 1
    _xpz[_kp] = _v
    if y in _LH["dep"].get(z, {}).get(_c, ()): _CV_STATS["cvlhcmut"] += 1
    else: _CV_STATS["cvlhcasy"] += 1
    _xd = _LH["bn"].get(("xd", y), 0) + 1
    _LH["bn"][("xd", y)] = _xd
    _dm = _LH["bn"].get(("dmx", y), 0)
    if _dm:
      _rr = (1000 * _xd) // _dm
      if _rr > _CV_STATS["cvlhxdrx"]:
        _CV_STATS["cvlhxdrx"] = _rr
        _CV_STATS["cvlhxdrn"] = _dm
        _CV_STATS["cvlhxdrv"] = _xd
        _CV_STATS["cvlhxdh"] = y
    _CV_STATS["cvlhxtot"] += 1
    _CV_STATS["cvlhxdep"] += 1
    _t = _tpz.get((y, _c), 0)
    _r = _LH["bn"].get(("erev", y), 0)
    assert _v <= _t + _r + 1, \
      ("thm:interleave: alternation budget exceeded (fast)", z, y, _c, _v, _t, _r)
    if _v > _t + _r + 1:
      _CV_STATS["cvlhpair"] += 1
      _CV_STATS["cvlhslak"] += _v - (_t + _r + 1)
  #ROUND 40 (thm:mutual): a MUTUAL pair -- y supports c and c supports y
  #-- has BOTH its arcs flipped by one swap, and that swap is a CROSSING
  #for one of them and a TRAVEL unit for the other, whichever endpoint
  #moved.  So the mutual halves of C_h and TRAVEL are equal EVENT BY
  #EVENT, not merely in total, and this asserts it at every move.
  assert _CV_STATS["cvlhcmut"] == _CV_STATS["cvlhtmut"], \
    ("thm:mutual: mutual crossing/travel counts diverged", z, y,
     _CV_STATS["cvlhcmut"], _CV_STATS["cvlhtmut"])
  _up = 1 if newp > oldp else 0
  if _up:
    _CV_STATS["cvlhcup"] += len(moves)
    _CV_STATS["cvlhtup"] += _fnt
    _CV_STATS["cvlhbfwd"] += len(moves) - _fnt
  else:
    _CV_STATS["cvlhcdn"] += len(moves)
    _CV_STATS["cvlhtdn"] += _fnt
    _CV_STATS["cvlhbfwd"] += _fnt - len(moves)
  if abs(_CV_STATS["cvlhbfwd"]) > _CV_STATS["cvlhbmax"]:
    _CV_STATS["cvlhbmax"] = abs(_CV_STATS["cvlhbfwd"])
  _mvf = _LH["bn"].get(("mv", z), 0) + 1
  _LH["bn"][("mv", z)] = _mvf
  _nzm = _LH["nmax"].get(z, 0) or len(_LH["pos"].get(z, ()))
  if _nzm:
    _rxm = (1000 * _mvf) // _nzm
    if _rxm > _CV_STATS["cvlhmvrx"]:
      _CV_STATS["cvlhmvrx"] = _rxm
      _CV_STATS["cvlhmvrn"] = _nzm
      _CV_STATS["cvlhmvrv"] = _mvf
  lo = sum(1 for p in spots if p < newp)
  stf[y] = [lo, k - lo, stf[y][2]]
  sides = _LH["side"].get(z)
  if sides is not None:
    los = {a for a in live if pos[a] < newp}
    sides[y] = [los, set(live) - los]
  #ROUND 28: this IS a repair -- a median landing, on the round-15
  #single-head path -- so the break ledger's snapshot must be refreshed
  #here exactly as _lh_move_median refreshes it.  Rounds 27-28 did not,
  #and every head repaired by this path (220 of the battery's 456
  #repairs) carried its INSTALL-time (lo, hi) forward, so its next break
  #was judged against a stale k0 and attributed to the constructor.
  s0 = _LH["s0"].get(z)
  if s0 is not None: s0[y] = (lo, k - lo)
  xt = _LH["xt"].get(z)
  if xt is not None: xt[y] = 0
  _LH["sj"][y] = 1
  #ROUND 29 (thm:medianbal) -- this path is a median landing too
  arm = _lh_armed(lo, k - lo)
  _LH["arm"][y] = arm
  assert not arm, ("single-head median repair armed a head", y, k, lo)
  _CV_STATS["cvlhvol"] += k + 1
  _LH["pend"][z].discard(y)
  return True
def _lh_recentre(z):
  #ROUND 28: drain ONE queued anchor-loss head (see _lh_edge_gone).  The
  #family is valid at this point, so this is not a repair -- it is a
  #re-balancing done for the LEDGER's sake: a head sitting at an
  #unconstrained position breaks after one deletion and that break is
  #uncharged, whereas one sitting at its median must lose half its arcs
  #first.  It rides the round-15 single-head path, so it never starts a
  #wave: if any dependent would go invalid, _lh_fast_repair declines and
  #the head is simply left where it is.
  rec = _LH["rec"].get(z)
  if not rec: return
  y = rec.pop()
  stf = _LH["st"].get(z)
  if stf is None or y not in stf: return
  s = stf[y]
  if s[2]: return
  k = s[0] + s[1]
  if k < 2 or 2 * min(s[0], s[1]) >= k - 1: return
  live = set(_CV["table"][y]) - {z, y}
  _CV_STATS["cvlhvol"] += len(live) + 1
  if len(live) < 2: return
  if _lh_fast_repair(z, y, live):
    _CV_STATS["cvlhrecen"] += 1
    s2 = stf[y]
    _LH["s0"][z][y] = (s2[0], s2[1])
    xt = _LH["xt"].get(z)
    if xt is not None: xt[y] = 0
    _LH["sj"][y] = 1
  else:
    _CV_STATS["cvlhrecno"] += 1
def _lh_uland(k, dirn, j):
  #ROUND 20 (thm:ledgerx): the EXACT emptied-side count restored by the
  #j-th landing of a head with k live supporters -- floor((k+1)/2)
  #ascending / ceil((k-1)/2) descending at the median landing (j = 1),
  #min(k-1, ceil(k(1-2^-j))) escalated (j >= 2).  The crossing-ledger
  #identity and the churn-mass certificate are stated against this table.
  if j <= 1:
    mid = (k - 1) // 2
    return mid + 1 if dirn > 0 else k - 1 - mid
  jj = 1 << min(j, 30)
  return min(k - 1, -((-k * (jj - 1)) // jj))
def _lh_ledger_verify(z, wled, jumps, moves, vol, kind=None):
  #ROUND 20 -- the CROSSING LEDGER (thm:ledgerx), verified on EVERY
  #escalated wave, completed or truncated alike:
  #  (i) the IDENTITY: each head's wave crossings X_c satisfy
  #      X_c = s0_c - f_c + sum_{j=1}^{m_c} u_j(k_c)  exactly (the
  #      emptied side starts at s0_c, loses 1 per crossing -- crossing
  #      purity -- hits 0 at every hurt, and is reset to u_j by the
  #      j-th landing, ending at f_c);
  #  (ii) ATTRIBUTION: X_c <= sum of live supporters' move counts (one
  #      move crosses a fixed head at most once);
  #  (iii) the CHURN-MASS certificate: M <= D + sum_movers X_c/ubar(k_c)
  #      with ubar = min_j u_j -- every re-move is paid for by at least
  #      ubar same-direction crossings, so cap-truncations demand a
  #      supercritical churn core (see the round-20 paper section).
  dirn = wled["dir"]
  if dirn == 0: return
  stf = _LH["st"][z]
  s0 = wled["s0"]
  wx = wled["wx"]
  si = 0 if dirn > 0 else 1
  csum = 0.0
  for c in _LH["pos"][z]:
    m_c = jumps.get(c, 0)
    x_c = wx.get(c, 0)
    live = set(_CV["table"][c]) - {z, c}
    k_c = len(live)
    expect = s0[c][si] - stf[c][si]
    for j in range(1, m_c + 1):
      expect += _lh_uland(k_c, dirn, j)
    assert x_c == expect, \
      ("crossing-ledger identity violated", c, x_c, expect, m_c, k_c, dirn)
    if x_c:
      assert x_c <= sum(jumps.get(a, 0) for a in live), \
        ("crossing attribution violated", c, x_c)
    if m_c:
      csum += x_c / min(_lh_uland(k_c, dirn, 1), _lh_uland(k_c, dirn, 2))
  assert moves <= len(jumps) + csum + 1e-9, \
    ("churn-mass certificate violated", moves, len(jumps), csum)
  #ROUND 23 (thm:fatmirror): the FREEZE and RANK laws, verified on the
  #same waves.  (iv) FREEZE: no mover has, at wave start, a live
  #anchored -- or transitively frozen -- supporter on its emptied side
  #(such a supporter never moves, the mover never re-passes it, so its
  #emptied side could never re-empty); the least fixed point is
  #computed in one pass down the wave-start seniority order, since
  #freezing only ever references strictly senior positions.  (v) RANK
  #(the cone): ordering movers by wave-start position, seniormost
  #first, mover i's emptied-side count at wave start is at most i - 1
  #-- every wave's movers form the unfrozen cone, so a fat crown is
  #deletion-primed within its epoch: the strip charge.
  p0 = wled["p0"]
  senior = (lambda c: -p0[c]) if dirn < 0 else (lambda c: p0[c])
  frozen = set()
  for c in sorted(_LH["pos"][z], key=senior):
    if stf[c][2]:
      frozen.add(c); continue
    pc = p0[c]
    for a in set(_CV["table"][c]) - {z, c}:
      if a in frozen and ((p0[a] > pc) if dirn < 0 else (p0[a] < pc)):
        frozen.add(c); break
  for c in jumps:
    assert c not in frozen, ("freeze law violated", c)
  for i, c in enumerate(sorted(jumps, key=senior)):
    assert s0[c][si] <= i, ("rank law violated", c, i, s0[c][si])
  #ROUND 25 -- THE GOVERNOR (thm:govern) REPLACES THE ROUND-24
  #WAVE-BILL LAW, WHICH IS REFUTED.  The law read
  #  M + X <= (Dk + 2 ceil(log2 n_h) + 6)
  #           * (3 dels + (4 n_h + 16)(2 + A_z));
  #family #18 (q ascending staircases of chain length L packed into ONE
  #family, struck once per block) realizes M = q L(L-1)/2 and
  #X = q (L-1)^2 with Dk = 3 and only q + 2 deletions -- a bill growing
  #as n_h^{3/2} against an allowance growing as n_h log n_h.  (The
  #round-21 spec figure M = L(L+1)/2 was itself off by L: the top
  #chain head is anchored by B and never moves.)  No inequality in
  #those variables can survive, because the bill is simply not a
  #function of them.
  #  The replacement is METERED, not measured: every wave carries a
  #VOLUME budget in the paper's own cost model -- k_mover + crossed +
  #retags + log n_h, summed over the wave's moves -- and is truncated
  #the moment it exceeds 32 n_h + 512.  Wave work is then O(n_h) per
  #deletion BY CONSTRUCTION, for every family, every adversary, and
  #every crossing concentration, which is what the wave bill of
  #Conjecture~mn needed.  The lifetime bill is still accumulated (it
  #is the interesting quantity, and the paper reports it), but the
  #asserted inequality is now the governor's.  The old calibration is
  #kept here for the record: per-wave X/M peaks at EXACTLY Dk (the fat
  #u_1 refill; the round-24 concentration hunt realizes ratios
  #12/16/24/32 on bands d = 12/16/24/32), sustained M/D <= 2.1
  #on every hunted metronome, the thin 2-chain sustains M/D ~ log2 r
  #(the log term).  The GOVERNOR is asserted on every ledgered wave of
  #every constructor -- there is no exempt replay, because it is a
  #property of the loop rather than of the adversary.
  nfam = len(_LH["pos"][z])
  if not _LH["uncap"] and not _LH["confirm"]:
    assert vol <= 32 * nfam + 512 + 4 * nfam + 128, \
      ("governor breached", z, vol, nfam, kind)
  bill = _LH["bill"].setdefault(z, [0, 0, 0, 0, 0])
  bill[0] += moves
  bill[1] += sum(wx.values())
  dk = max(len(set(_CV["table"][c]) - {z, c}) for c in _LH["pos"][z])
  if dk > bill[2]: bill[2] = dk
  if kind: bill[3] += 1
  bill[4] += vol
  _CV_STATS["cvlhledg"] += 1
def _lh_move_median(z, y, live, jumpnum=1):
  #ROUND-17 wave primitive (thm:esc): re-place y inside its supporter gap
  #with NO dependent abort -- every crossed dependent's buckets update in
  #place and the newly invalidated ones are RETURNED (the wave continues
  #with them).  Placement is the ESCALATED DISCRETE MEDIAN: the mover
  #lands at the rank-median of the occupied stretch inside its median
  #supporter gap, past the ceil-half in the wave direction (the opposite
  #bias loops with period 2 on a mutual pair), and the jumpnum-th move of
  #the same head within one wave passes u_j = min(k-1, ceil(k(1-2^-j)))
  #supporters plus its whole stretch, reaching top-placement within
  #ceil(log2 k) jumps -- the combination is provably terminating on
  #solvable instances (thm:esc; the pure round-16 midpoint placement,
  #replayed by _LH["noesc"], cycles forever on the carousel family).
  #Returns None on float exhaustion (adjacent floats -- the only
  #obstruction left; caller falls back to the full re-solve).
  pos = _LH["pos"][z]
  spots = sorted(pos[a] for a in live)
  k = len(spots)
  srt = _LH["srt"][z]
  if _LH["noesc"]:
    #round-16 rule replay: value-midpoint of the median gap boundaries,
    #binary-probing toward the gap top for a free float
    mid = (k - 1) // 2
    lo_b, hi_b = spots[mid], spots[mid + 1]
    newp = None
    probe = (lo_b + hi_b) // 2
    for _ in range(80):
      if probe == lo_b or probe == hi_b: break
      ci = _bisect.bisect_left(srt, (probe, -float("inf")))
      if not (ci < len(srt) and srt[ci][0] == probe):
        newp = probe
        break
      probe = (probe + hi_b) // 2
    if newp is None: return None
  else:
    sy = _LH["st"][z][y]
    dirn = 1 if sy[0] == 0 else -1  #the emptied side names the direction
    wled = _LH["_wled"]
    if wled is not None:
      #ROUND 20 (thm:ledgerx): direction purity -- every move of a wave
      #continues the seed's direction
      if wled["dir"] == 0: wled["dir"] = dirn
      assert wled["dir"] == dirn, ("wave not direction-pure", y, dirn)
    if jumpnum > 1:
      _CV_STATS["cvlhesc"] += 1
      jj = 1 << min(jumpnum, 30)
      u = min(k - 1, -((-k * (jj - 1)) // jj))
      mid = u - 1 if dirn > 0 else k - 1 - u
    else:
      mid = (k - 1) // 2
    lo_b, hi_b = spots[mid], spots[mid + 1]
    #the occupied stretch inside the gap is addressed by INDEX ARITHMETIC
    #alone (two bisects, O(log n)) -- no scan, so thm:wave(ii)'s move
    #cost O(s_c + crossed + log n) is preserved verbatim.  The broken
    #head itself lies outside its supporter gap (all live supporters are
    #on one side of it), so the slice never contains y.
    i0 = _bisect.bisect_right(srt, (lo_b, float("inf")))
    j0 = _bisect.bisect_left(srt, (hi_b, -float("inf")))
    oldp = pos[y]
    assert not (lo_b < oldp < hi_b), "broken head inside its own gap"
    g = j0 - i0
    if g == 0:
      ins = i0
    else:
      if jumpnum > 1:
        idx = g if dirn > 0 else 0
      else:
        idx = (g + 1) // 2 if dirn > 0 else g // 2
      ins = i0 + idx
    #ROUND 25: the slot ALWAYS exists (_lh_spread reopens the gap), so
    #the move has no failure exit; the retag volume is billed here.
    newp, retag = _lh_slot(z, ins)
    _CV_STATS["cvlhvol"] += retag
  oldp = pos[y]
  lo_r, hi_r = min(oldp, newp), max(oldp, newp)
  i = _bisect.bisect_right(srt, (lo_r, float("inf")))
  j = _bisect.bisect_left(srt, (hi_r, -float("inf")))
  depset = _LH["dep"][z].get(y, ())
  stf = _LH["st"][z]
  wled = _LH["_wled"]
  hurt = []
  ndep = 0
  #ROUND 38 -- THE 43.  The ledger below is updated HERE, before this
  #move bills a single crossing, and that ordering IS the content.  A
  #move that reverses direction OPENS a new monotone run, so the
  #crossings it delivers belong to the NEW run and must be charged
  #against a budget that already counts this reversal.  Round 37 updated
  #the ledger at the END of the move and so charged them against the
  #run just closed -- which is exactly, and only, why 43 crossings
  #exceeded the alternation budget by one apiece.  All 43 were reversing
  #moves; with the ledger armed first the budget holds outright.
  #ROUND 35 -- THE REVERSAL LEDGER, and it is the whole conjecture.
  #Within a MONOTONE RUN a head passes each position once, so it crosses
  #each of its dependents AT MOST ONCE over the entire run -- not once per
  #move.  Hence C_h <= sum_c |dep(c)| (1 + R_c) = m_h + sum_c |dep(c)| R_c
  #with R_c the head's direction REVERSALS, and C_h = O(m_h) -- which
  #closes conj:mn by thm:crossbill's cancellation -- exactly when
  #reversals are O(1) per head amortized.  The ARC-FED part of that is
  #already a theorem: a reversal needs the OPPOSITE side (about k_c/2) to
  #empty, and c owns only k_c arcs ever, so at most 2 reversals per head
  #can be paid for by its own arc deaths.  The residue is CROSSING-FED
  #reversals, and this counts them.
  mvd = _LH["mvd"]
  dnew = 1 if newp > oldp else -1
  dold = mvd.get(y)
  mvd[y] = dnew
  if dold is None: _CV_STATS["cvlhrun"] += 1
  elif dold != dnew:
    _CV_STATS["cvlhrev"] += 1
    _CV_STATS["cvlhrun"] += 1
    rv = _LH["bn"].get(("rev", y), 0) + 1
    _LH["bn"][("rev", y)] = rv
    _LH["bn"][("erev", y)] = _LH["bn"].get(("erev", y), 0) + 1
    _xdb = _LH["xt"].get(z, {}).get(y, 0)
    if _xdb: _CV_STATS["cvlhrevcrs"] += 1
    else:
      _CV_STATS["cvlhrevarc"] += 1
      _av = _LH["bn"].get(("arev", y), 0) + 1
      _LH["bn"][("arev", y)] = _av
      if _av > _CV_STATS["cvlhrevamx"]:
        _CV_STATS["cvlhrevamx"] = _av
        _CV_STATS["cvlhrevah"] = y
    _nd = len(_LH["dep"].get(z, {}).get(y, ()))
    _CV_STATS["cvlhrevdep"] += _nd
    _fd = _LH["bn"].get(("rdep", z), 0) + _nd
    _LH["bn"][("rdep", z)] = _fd
    _nzd = _LH["nmax"].get(z, 0) or len(_LH["pos"].get(z, ()))
    if _nzd:
      _rxd = (1000 * _fd) // _nzd
      if _rxd > _CV_STATS["cvlhrdrx"]:
        _CV_STATS["cvlhrdrx"] = _rxd
        _CV_STATS["cvlhrdrn"] = _nzd
        _CV_STATS["cvlhrdrv"] = _fd
    if rv > _CV_STATS["cvlhrevmx"]:
      _CV_STATS["cvlhrevmx"] = rv
      _CV_STATS["cvlhrevh"] = y
    fr = _LH["bn"]
    fk = ("frev", z)
    fv = fr.get(fk, 0) + 1
    fr[fk] = fv
    nz = _LH["nmax"].get(z, 0) or len(_LH["pos"].get(z, ()))
    if nz:
      rx = (1000 * fv) // nz
      if rx > _CV_STATS["cvlhrevrx"]:
        _CV_STATS["cvlhrevrx"] = rx
        _CV_STATS["cvlhrevrn"] = nz
  for p, c in srt[i:j]:
    if c == y: continue
    _CV_STATS["cvlhvol"] += 1
    if not c in depset: continue
    ndep += 1
    sc = stf[c]
    was = sc[2] or (sc[0] > 0 and sc[1] > 0)
    d = (-1, +1) if oldp < p else (+1, -1)
    if wled is not None:
      #ROUND 20 (thm:ledgerx): crossing purity + the per-head crossing
      #count feeding the wave-end ledger identity
      assert (d[0] == -1) == (wled["dir"] > 0), ("impure crossing", y, c)
      wled["wx"][c] = wled["wx"].get(c, 0) + 1
    #ROUND 27: crossing DEBT -- crossings received since this head's own
    #last repair.  A deletion-break of a head with zero debt consumed
    #the WHOLE emptied side out of the head's own arcs, so it obeys the
    #halving law of thm:halfeager/thm:esc (every landing refills the
    #emptied side to u_j >= ceil((k-1)/2), and u_j is increasing in j);
    #a break with positive debt may have been assisted by crossings,
    #which consume no arcs and therefore escape that charge.  This is
    #the single quantity separating the measured truncation count from
    #a proof (rem:countattack).
    xt = _LH["xt"].get(z)
    if xt is not None: xt[c] = xt.get(c, 0) + 1
    #ROUND 32 -- THE PAIR LEDGER, the last quantity conj:mn turns on.
    #Round 32 measured that arc deaths supply 2% of the criticality a
    #truncation consumes and CROSSINGS supply 98%, so thm:arcfed's class is
    #empty and the whole conjecture is the crossing supply C_h.  Every
    #crossing is billed one unit of wave volume (the scan below charges +1
    #per position), so C_h <= W_h and thm:govern already gives
    #sum_h C_h = O(mn); what that does NOT give is the kbar_h factor the
    #truncation cost carries.  What WOULD give it is a quadratic bound
    #C_h = O(n_h^2), since a truncation needs > 5 n_h crossing units and
    #A_h <= C_h / (5 n_h) = O(n_h) is conj:mn itself.  And O(n_h^2) is
    #exactly what a bounded number of crossings PER ORDERED PAIR would
    #yield: y crosses c in one direction, and to cross it again the same
    #way y must first travel back past it, which needs an opposite-
    #direction wave.  This counts the lifetime crossings of every ordered
    #pair and the family's whole crossing supply against n_h^2.
    _xd = _LH["bn"].get(("xd", y), 0) + 1
    _LH["bn"][("xd", y)] = _xd
    _dm = _LH["bn"].get(("dmx", y), 0)
    if _dm:
      _rr = (1000 * _xd) // _dm
      if _rr > _CV_STATS["cvlhxdrx"]:
        _CV_STATS["cvlhxdrx"] = _rr
        _CV_STATS["cvlhxdrn"] = _dm
        _CV_STATS["cvlhxdrv"] = _xd
        _CV_STATS["cvlhxdh"] = y
    if y in _LH["dep"].get(z, {}).get(c, ()): _CV_STATS["cvlhcmut"] += 1
    else: _CV_STATS["cvlhcasy"] += 1
    xp = _LH["xp"].setdefault(z, {})
    kp = (y, c)
    v = xp.get(kp, 0) + 1
    xp[kp] = v
    #ROUND 37 -- thm:interleave, THE LAST LINK, ASSERTED PAIRWISE.  The
    #relative order of the pair (y, c) with y in sup(c) flips only when y
    #passes c (a CROSSING, billed to C_h) or c passes y (a TRAVEL unit of c,
    #billed to travel).  Flips necessarily ALTERNATE direction, so inside a
    #monotone run of y every flip y causes puts y on the SAME side, and two
    #consecutive such flips are impossible without an intervening opposite
    #flip -- which only c can supply.  Hence, per run, y crosses c at most
    #once more than c passes y, and over the whole life
    #     X(y,c) <= T(y,c) + R_y + 1.
    #Summing over the m_h supporter pairs, and using
    #sum T(y,c) = sum_c travel(c) EXACTLY, this gives
    #     C_h <= TRAVEL + m_h + sum_y |dep(y)| R_y,
    #so with thm:travel (TRAVEL = O(m_h), schedule-invariant) and thm:arcrev
    #(arc-fed reversals <= 2 per head) the interleaving link is CLOSED and
    #C_h = O(m_h) up to the crossing-fed residue alone.
    tcy = _LH["tp"].get(z, {}).get((y, c), 0)
    rvy = _LH["bn"].get(("erev", y), 0)
    #ROUND 38: with the reversal ledger armed BEFORE the crossings are
    #billed, the alternation budget holds outright, so it is ASSERTED --
    #the counters below stay at zero and say so on every run.
    assert v <= tcy + rvy + 1, \
      ("thm:interleave: alternation budget exceeded", z, y, c, v, tcy, rvy)
    if v > tcy + rvy + 1:
      _CV_STATS["cvlhpair"] += 1
      _CV_STATS["cvlhslak"] += v - (tcy + rvy + 1)
    if v == 1: _CV_STATS["cvlhxpair"] += 1
    if v > _CV_STATS["cvlhxpmx"]: _CV_STATS["cvlhxpmx"] = v
    _CV_STATS["cvlhxtot"] += 1
    cx = _LH["cx"]
    tot = cx.get(z, 0) + 1
    cx[z] = tot
    nz = _LH["nmax"].get(z, 0) or len(_LH["pos"].get(z, ()))
    mz = _LH["mh"].get(z, 0)
    if mz:
      rm = (1000 * tot) // mz
      if rm > _CV_STATS["cvlhcmrx"]:
        _CV_STATS["cvlhcmrx"] = rm
        _CV_STATS["cvlhcmrm"] = mz
        _CV_STATS["cvlhcmrc"] = tot
    if nz:
      rx = (1000 * tot) // (nz * nz)
      if rx > _CV_STATS["cvlhcxrx"]:
        _CV_STATS["cvlhcxrx"] = rx
        _CV_STATS["cvlhcxrn"] = nz
        _CV_STATS["cvlhcxrc"] = tot
    sides = _LH["side"].get(z)
    if sides is not None:
      if oldp < p:
        sides[c][0].discard(y)
        sides[c][1].add(y)
      else:
        sides[c][1].discard(y)
        sides[c][0].add(y)
    sc[0] += d[0]; sc[1] += d[1]
    if was and not (sc[2] or (sc[0] > 0 and sc[1] > 0)):
      hurt.append(c)
  #ROUND 36 -- THE SCHEDULE-INVARIANT QUANTITY: TRAVEL.  A move takes the
  #head from an extreme (one side empty) to the MEDIAN of its live
  #supporters, so it traverses at most ceil(k/2) of its OWN supporters --
  #and the halving law makes k decay geometrically, so a head's LIFETIME
  #supporter-traversal telescopes to <= 2 k_c NO MATTER HOW THE ADVERSARY
  #SCHEDULES the breaks, the reversals or the waves.  That is exactly why
  #forcing alternation (round 35) left C_h identical: the total travel is
  #the same either way.  Summing, sum_c travel = O(m_h).  The ONE remaining
  #link is the INTERLEAVING: crossings count DEPENDENTS in the traversed
  #range while travel counts SUPPORTERS, and these are different sets.  If
  #dependents-crossed = O(supporters-traversed) amortized -- a STATIC
  #question about how sup(c) and dep(c) interleave in the order, carrying no
  #reference to any schedule -- then C_h = O(m_h) and conj:mn closes.
  ntrav = 0
  tp = _LH["tp"]
  for a in live:
    pa = pos.get(a)
    if pa is not None and lo_r < pa < hi_r:
      ntrav += 1
      if a in _LH["dep"].get(z, {}).get(y, ()): _CV_STATS["cvlhtmut"] += 1
      else: _CV_STATS["cvlhtasy"] += 1
      #ROUND 37 (thm:interleave): y just passed its own supporter a.
      #For the pair (a, y) this is the flip that RE-ARMS a to cross y
      #again in a's own direction, so it is the credit against which
      #a's crossings of y are charged.
      tpz = tp.setdefault(z, {})
      tpz[(a, y)] = tpz.get((a, y), 0) + 1
  _CV_STATS["cvlhtrav"] += ntrav
  _mvf = _LH["bn"].get(("mv", z), 0) + 1
  _LH["bn"][("mv", z)] = _mvf
  _nzm = _LH["nmax"].get(z, 0) or len(_LH["pos"].get(z, ()))
  if _nzm:
    _rxm = (1000 * _mvf) // _nzm
    if _rxm > _CV_STATS["cvlhmvrx"]:
      _CV_STATS["cvlhmvrx"] = _rxm
      _CV_STATS["cvlhmvrn"] = _nzm
      _CV_STATS["cvlhmvrv"] = _mvf
  _up = 1 if newp > oldp else 0
  if _up:
    _CV_STATS["cvlhcup"] += ndep
    _CV_STATS["cvlhtup"] += ntrav
    _CV_STATS["cvlhbfwd"] += ndep - ntrav
  else:
    _CV_STATS["cvlhcdn"] += ndep
    _CV_STATS["cvlhtdn"] += ntrav
    _CV_STATS["cvlhbfwd"] += ntrav - ndep
  if abs(_CV_STATS["cvlhbfwd"]) > _CV_STATS["cvlhbmax"]:
    _CV_STATS["cvlhbmax"] = abs(_CV_STATS["cvlhbfwd"])
  #ROUND 40 (thm:mutual): a MUTUAL pair -- y supports c and c supports y
  #-- has BOTH its arcs flipped by one swap, and that swap is a CROSSING
  #for one of them and a TRAVEL unit for the other, whichever endpoint
  #moved.  So the mutual halves of C_h and TRAVEL are equal EVENT BY
  #EVENT, not merely in total, and this asserts it at every move.
  assert _CV_STATS["cvlhcmut"] == _CV_STATS["cvlhtmut"], \
    ("thm:mutual: mutual crossing/travel counts diverged", z, y,
     _CV_STATS["cvlhcmut"], _CV_STATS["cvlhtmut"])
  _CV_STATS["cvlhxdep"] += ndep
  if ndep > ntrav:
    _CV_STATS["cvlhilv"] += 1
    _CV_STATS["cvlhilvt"] += ndep - ntrav
    rr = (1000 * ndep) // max(1, ntrav)
    if rr > _CV_STATS["cvlhilvx"]: _CV_STATS["cvlhilvx"] = rr
  srt.pop(_bisect.bisect_left(srt, (oldp, y)))
  _bisect.insort(srt, (newp, y))
  pos[y] = newp
  #ROUND 25: read the supporters' CURRENT tags -- a spread may have
  #retagged them since `spots` was taken (order is preserved, values
  #are not).
  lo = sum(1 for a in live if pos[a] < newp)
  stf[y] = [lo, k - lo, stf[y][2]]
  sides = _LH["side"].get(z)
  if sides is not None:
    los = {a for a in live if pos[a] < newp}
    sides[y] = [los, set(live) - los]
  xt = _LH["xt"].get(z)                       #repaired: debt cleared
  if xt is not None: xt[y] = 0
  s0 = _LH["s0"].get(z)
  if s0 is not None: s0[y] = (lo, k - lo)
  #ROUND 28: remember WHICH landing set this head's (lo, hi).  jumpnum 1
  #is a plain median landing (both sides ~ k/2, so the next break of
  #this head is halving-charged); jumpnum >= 2 is an ESCALATED landing,
  #which restores the emptied side to u_j -> k-1 and therefore leaves
  #the FAR side at 1.  If the fragile class is concentrated at j >= 2,
  #fragility is a property of the escalation policy, not of the
  #constructor -- which is what the balanced-constructor experiment
  #(a measured no-op) already suggests.
  _LH["sj"][y] = jumpnum
  #ROUND 29 (thm:medianbal): the j = 1 landing puts the mover inside its
  #MEDIAN supporter gap, so lo = floor((k-1)/2) + 1 and hi = ceil((k-1)/2)
  #-- both sides are at least floor((k-1)/2) and 2*min >= k-1 ALWAYS.  A
  #plain median landing therefore cannot arm, for any k, any direction
  #and any occupancy of the gap (the gap holds no live supporter of y, so
  #where inside it the mover lands cannot change lo).  An ESCALATED
  #landing is the opposite: it restores the emptied side to u_j -> k-1
  #and so leaves the far side at k - u_j, which for j >= 2 is below the
  #charge -- escalation is the only wave event that arms.
  arm = _lh_armed(lo, k - lo)
  _LH["arm"][y] = arm
  assert jumpnum > 1 or not arm, ("median landing armed a head", y, k, lo)
  if arm: _CV_STATS["cvlharmesc"] += 1
  if wled is not None:
    #ROUND 20 (thm:ledgerx): the landing law -- the j-th landing restores
    #the emptied side to EXACTLY u_j(k)
    side = lo if wled["dir"] > 0 else k - lo
    assert side == _lh_uland(k, wled["dir"], jumpnum), \
      ("landing law violated", y, k, jumpnum, side)
  #ROUND 25: the move's cost model is billed EXACTLY as the paper states
  #it -- k supporters read, the crossed dependents (one unit each, above),
  #the retags, and the O(log n_h) order-maintenance term.
  _CV_STATS["cvlhvol"] += k + 1 + len(srt).bit_length()
  _LH["pend"][z].discard(y)
  return hurt
def _lh_trigbill(z, y, wvol=0, kind="cap", warc=0, wcrs=0):
  #ROUND 28 -- THE TRUNCATION INDEX.  A_h is bounded by the number of
  #deletion-breaks that TRUNCATE, not by the number that occur, and the
  #halving law already caps a head's breaks at log2(k).  If truncating
  #breaks were confined to the FIRST one or two of a head's halving
  #sequence, A_h would be O(n_h) with no log at all -- the whole of
  #conj:mn.  This bins every truncation by its trigger head's lifetime
  #break index so the question is decided by measurement, not hope.
  j = _LH["bn"].get(y, 1)
  if j <= 1: _CV_STATS["cvlhtr1"] += 1
  elif j == 2: _CV_STATS["cvlhtr2"] += 1
  else: _CV_STATS["cvlhtrn"] += 1
  if j > _CV_STATS["cvlhtrmx"]: _CV_STATS["cvlhtrmx"] = j
  #ROUND 28: and by the CLASS of the break that seeded it.  A head can
  #only be broken log2(k) times by HALVING-CHARGED breaks, so a deep
  #truncation index is possible only if the uncharged classes supplied
  #the extra breaks; binning the trigger says whether closing those two
  #classes would also collapse the count.
  cls = _LH["bcls"].get(y, "h")
  _CV_STATS["cvlhtr" + cls] += 1
  #ROUND 28 -- THE SELF-FUNDING TEST.  This truncation costs one
  #O(m_h) re-solve (the DEBIT).  It was seeded by a break that spent
  #`used` of the trigger head's own arcs, and family h's whole lifetime
  #allowance under conj:mn is m_h * n_h -- so each arc of h carries
  #n_h of credit, and this break brings used * n_h (the CREDIT).  Arcs
  #die once, so summing credit over ALL truncations of ALL heads can
  #never exceed m_h * n_h: if credit >= debit at EVERY truncation, then
  #A_h * m_h <= m_h * n_h, i.e. A_h = O(n_h) and conj:mn closes -- with
  #no log, and by a GLOBAL charge rather than the local recursion that
  #rem:countattack proves cannot contract.  cvlhpoor counts the
  #truncations that do NOT pay for themselves; those, and only those,
  #are the obstruction.
  nfam = len(_LH["pos"].get(z, ()))
  mfam = sum(len(set(_CV["table"][c]) - {z, c}) for c in _LH["pos"].get(z, ()))
  used = _LH["used"].get(y, 1)
  _CV_STATS["cvlhcred"] += used * nfam
  _CV_STATS["cvlhdebt"] += mfam
  #The exact fallback account is density-weighted, not the stronger
  #unweighted count A_h.  Record the actual current family volume paid by
  #each truncation.  For family h the dimensionless obligation is
  #
  #       R_h = sum_{t in T_h} m_h(t) / (N_h M_h),
  #
  #where N_h and M_h are the lifetime maxima.  Round 48's shared-turnstile
  #family makes R_h unbounded for the shipped all-family eager retry.  Keep
  #the exact account here both to certify that counterexample and to avoid
  #the proxy errors that invalidated the round-31--46 criticality route.
  fb = _LH["fbill"]
  fb[z] = fb.get(z, 0) + mfam
  _CV_STATS["cvlhfsum"] += mfam
  nz0 = max(_LH["nmax"].get(z, 0), nfam)
  mh0 = max(_LH["mh"].get(z, 0), mfam)
  if nz0 and mh0:
    #parts per million; using the maxima known so far is exact on pure
    #deletion runs (and conservative on mixed diagnostic workloads).
    rx0 = (1000000 * fb[z]) // (nz0 * mh0)
    if rx0 > _CV_STATS["cvlhfrx"]:
      _CV_STATS["cvlhfrx"] = rx0
      _CV_STATS["cvlhfrn"] = nz0
      _CV_STATS["cvlhfrm"] = mh0
      _CV_STATS["cvlhfrb"] = fb[z]
      _CV_STATS["cvlhfra"] = _LH["ac"].get(z, 0) + 1
  #A THIN trigger (<= 3 live arcs at its last repair) needs no credit at
  #all: every deletion-break consumes one of the head's OWN arcs, so a
  #head with 3 arcs left admits at most 3 further breaks EVER, hence at
  #most 3 truncations, hence <= 3 n_h per family and O(mn) overall --
  #unconditionally, and this is where the halving law is not merely
  #unnecessary but inapplicable.  The residue is therefore the FAT
  #triggers that also fail to self-fund, and nothing else.
  #ROUND 30 -- THE WAVE PAYS FOR THE TRUNCATION (thm:thinfam).  The
  #resource thm:nofund says the residue must come from is ALREADY
  #METERED: the wave that truncated.  A truncation is not a free event
  #-- it is reached only after the wave has spent its whole budget, so
  #it is preceded by Omega(n_h) units of wave volume IN THE SAME WAVE
  #(> 32 n_h + 512 at the governor, and > 4 n_h + 16 moves at the move
  #cap, each move costing >= 3 units since it reads >= 2 live
  #supporters).  The truncation itself costs O(m_h) = O(kbar_h n_h).
  #So the truncation bill is at most kbar_h / 12 times the WAVE bill,
  #and thm:govern already bounds the wave bill by O(mn) UNCONDITIONALLY.
  #Conjecture conj:mn therefore holds outright -- no ledger, no
  #hypothesis, and NO LOGARITHM -- on every flowgraph whose families
  #have bounded average degree.  These counters check the constant: the
  #truncation bill against the wave bill actually spent, and the worst
  #kbar the pipeline ever sees.
  _CV_STATS["cvlhtbill"] += mfam
  if wvol:
    if nfam and wvol * 1000 < 12000 * nfam and kind != "struct":
      _CV_STATS["cvlhwthin"] += 1     #a truncation the wave did NOT pay for
  #ROUND 31 -- IS THE TRUNCATING FAMILY THIN?  thm:thinfam carries max kbar
  #as its constant, so the whole residue is the dense regime -- and the
  #round-31 adaptive adversary (a FLAT tree over a dense graph, kbar up to
  #63.8, four times anything the programme had seen) drives 4,908 breaks and
  #NOT ONE truncation.  The reason is structural: a wave branches only
  #through heads that have a side of size exactly ONE, a median landing
  #leaves both sides at floor((k-1)/2), and in a dense family that is large,
  #so a repaired head cannot be re-broken inside the same wave.  Density
  #therefore SHORTENS waves, and a family cannot be both dense and
  #truncating.  If that holds, kbar at a truncation is bounded by a
  #CONSTANT, and thm:thinfam closes conj:mn with no hypothesis at all.  This
  #records kbar of every family at the moment it truncates -- the constant
  #the theorem needs.
  if nfam:
    kb = (1000 * mfam) // nfam
    _CV_STATS["cvlhtrkbs"] += kb
    if kb > _CV_STATS["cvlhtrkb"]:
      _CV_STATS["cvlhtrkb"] = kb
      _CV_STATS["cvlhtrkbn"] = nfam
      _CV_STATS["cvlhtrkbm"] = mfam
  #ROUND 32 -- thm:arcfed, THE HALF THAT CLOSES WITH NO HYPOTHESIS AT ALL.
  #Split truncations by which resource fed the criticality their wave
  #consumed.  An ARC-FED truncation drew at least half its units from arc
  #deaths in its own family; since arcs die once, a family's whole
  #lifetime supply is m_h, so cor:densequiet's > 10 n_h units per
  #truncation give A_h^arc <= m_h / (5 n_h) = kbar_h / 5.  The bill of
  #that class is then
  #     sum_h A_h^arc m_h <= (1/5) sum_h m_h^2 / n_h
  #                       <= (1/5) (max_h kbar_h) sum_h m_h <= n m / 5,
  #because kbar_h = m_h/n_h <= n - 1 ALWAYS (a head's supporters are
  #siblings) and the families partition the arcs, sum_h m_h <= m.  THE
  #KBAR FACTOR CANCELS: it is the same quantity that blocked thm:thinfam,
  #but multiplied against a sum that is at most m rather than against the
  #wave bill, it costs a free factor of n and nothing more.  So the
  #arc-fed class of conj:mn is O(mn) OUTRIGHT -- no sparsity, no bounded
  #degree, no logarithm -- and the ENTIRE residue of the conjecture is the
  #crossing-fed class, whose units are renewable and admit no such global
  #charge.  These counters measure the split the theorem turns on.
  _CV_STATS["cvlhufarc"] += warc
  _CV_STATS["cvlhufcrs"] += wcrs
  if warc >= wcrs:
    _CV_STATS["cvlhtarc"] += 1
    _CV_STATS["cvlhbarc"] += mfam
  else:
    _CV_STATS["cvlhtcrs"] += 1
    _CV_STATS["cvlhbcrs"] += mfam
  #ROUND 29 HISTORICAL PROXY -- A_h / n_h.  Linear truncation count is a
  #sufficient condition for the fallback bound, but not its exact form.
  #The exact density-weighted bill is recorded above in fbill.  Retain this
  #counter only to compare with the historical adversaries.
  ac = _LH["ac"]
  ac[z] = ac.get(z, 0) + 1
  nm = _LH["nmax"]
  nz = max(nm.get(z, 0), nfam)
  nm[z] = nz
  if nz:
    rx = (1000 * ac[z]) // nz
    if rx > _CV_STATS["cvlhahmx"]:
      _CV_STATS["cvlhahmx"] = rx
      _CV_STATS["cvlhahn"] = nz
      _CV_STATS["cvlhaha"] = ac[z]
      _CV_STATS["cvlhahfam"] = mfam
  if sum(_LH["s0"].get(z, {}).get(y, (0, 0))) <= 3:
    _CV_STATS["cvlhthin"] += 1
  elif used * nfam < mfam:
    _CV_STATS["cvlhpoor"] += 1

def _lh_install_extension(z, order, active):
  """Install a sparse-solver order while preserving the certified complement.

  The order restricts to the old order on W=children-active.  Consequently
  an arc wholly inside W keeps its side.  Recompute all arcs entering active
  heads and update arcs leaving active supporters; those are exactly the
  current arcs incident with the peeled core.  Everything else is O(n_h).
  """
  children = list(order)
  cset = set(children)
  active = set(active)
  assert active <= cset, ("foreign extension core", z)
  oldpos = _LH["pos"][z]
  old_w = [c for _, c in sorted((oldpos[c], c) for c in cset - active)]
  new_w = [c for c in children if c not in active]
  assert new_w == old_w, ("extension reordered certified complement", z)
  step = _LH_U // (len(children) + 1)
  pos = {c: step * (i + 1) for i, c in enumerate(children)}
  sides = _LH["side"][z]
  stf = _LH["st"][z]
  dep = _LH["dep"][z]
  work = len(children)

  #Every incoming core arc is in the sparse instance and is reclassified.
  for c in active:
    live = (set(_CV["table"][c]) - {z, c}) & cset
    los = {a for a in live if pos[a] < pos[c]}
    his = live - los
    sides[c] = [los, his]
    stf[c][0], stf[c][1] = len(los), len(his)
    work += len(live)

  #Only core supporters can change side at a complement head.
  for a in active:
    for c in dep.get(a, ()):
      if c in active or c not in cset:
        continue
      sides[c][0].discard(a)
      sides[c][1].discard(a)
      sides[c][0 if pos[a] < pos[c] else 1].add(a)
      stf[c][0], stf[c][1] = len(sides[c][0]), len(sides[c][1])
      work += 1

  _LH["pos"][z] = pos
  _LH["srt"][z] = sorted((p, c) for c, p in pos.items())
  _LH["s0"][z] = {c: (stf[c][0], stf[c][1]) for c in children}
  _LH["xt"][z] = {c: 0 for c in children}
  _LH["pend"][z] = set()
  _LH["rec"].pop(z, None)
  _LH["ep"][z] = 0
  _LH["xp"][z] = {}
  _LH["tp"][z] = {}
  for c in children:
    assert stf[c][2] or (stf[c][0] > 0 and stf[c][1] > 0), \
      ("sparse extension installed invalid head", z, c, stf[c])
    _LH["arm"][c] = _lh_armed(stf[c][0], stf[c][1])
    _LH["anc0"][c] = stf[c][2]
    _LH["sj"][c] = 0
    _LH["bn"].pop(("erev", c), None)
    _LH["mvd"].pop(c, None)
  _CV_STATS["cvlhsext"] += 1
  _CV_STATS["cvlhsextwork"] += work
  if work > _CV_STATS["cvlhsextmx"]:
    _CV_STATS["cvlhsextmx"] = work
  _CV_STATS["cvlhvol"] += work

def _lh_token_add(z, candidates):
  """Add one activation occurrence to the exact causal-arc SDR probe.

  This is research instrumentation, not part of the certificate algorithm.
  It maintains a maximum matching between all non-root core activations in
  the current family era and the live causal support arcs available when each
  activation occurred.  Failure is therefore a genuine obstruction to the
  coefficient-one causal-token injection for that observed history, rather
  than an artifact of a greedy token choice.
  """
  occ = _LH["tokocc"].setdefault(z, [])
  owner = _LH["tokowner"].setdefault(z, {})
  i = len(occ)
  occ.append(frozenset(candidates))
  def augment(j, seen):
    for token in occ[j]:
      if token in seen: continue
      seen.add(token)
      old = owner.get(token)
      if old is None or augment(old, seen):
        owner[token] = j
        return True
    return False
  _CV_STATS["cvlhtokocc"] += 1
  if not augment(i, set()):
    _CV_STATS["cvlhtokfail"] += 1
    return False
  if len(occ) > _CV_STATS["cvlhtokmx"]: _CV_STATS["cvlhtokmx"] = len(occ)
  return True

def _lh_sparse_confirm(z, scanned):
  """Experimental sparse core at a confirm-and-continue boundary.

  Peel from the currently deficient heads in the current maintained order:
  whenever deleting the peeled set would empty one side of another head,
  peel that head too.  The complement therefore retains a self-contained
  two-witness certificate in the current order.  The sparse test graph keeps
  every arc into the peeled core and only those two witnesses outside it.

  This test is exact.  It is a subgraph, so success proves full flatness.
  Conversely, if the full graph is flat and a vertex d allegedly dominates
  x in the sparse graph, take a full d-avoiding path to x.  At the last
  omitted arc entering the certified complement, replace the path prefix by
  a complement-certificate path avoiding d.  The resulting sparse path is
  a contradiction.
  """
  children = sorted(_LH["pos"][z])
  cset = set(children)
  anchored = {c for c in children if _LH["st"][z][c][2]}
  sides = _LH["side"][z]
  dep = _LH["dep"][z]
  active = {
      c for c in children
      if c not in anchored and (not sides[c][0] or not sides[c][1])
  }
  queue = list(active)
  causal = []
  left = {c: [len(sides[c][0]), len(sides[c][1])] for c in children}
  incident = 0
  qi = 0
  while qi < len(queue):
    a = queue[qi]; qi += 1
    for c in dep.get(a, ()):
      incident += 1
      if c in active or c in anchored:
        continue
      si = 0 if a in sides[c][0] else 1
      left[c][si] -= 1
      if left[c][si] == 0:
        if _LH["tokcheck"]:
          candidates = {(z, a, c) for a in sides[c][si] if a in active}
          assert candidates, ("closure activation without a causal arc", z, c)
          causal.append(candidates)
        active.add(c)
        queue.append(c)
  if _LH["tokcheck"]:
    for candidates in causal: _lh_token_add(z, candidates)
  sibs = {}
  nedges = 0
  for c in children:
    if c in active:
      ss = (set(_CV["table"][c]) - {z, c}) & cset
      #All incoming core arcs are part of the sparse solver input.
      incident += len(ss)
    elif c in anchored:
      ss = set()
    else:
      #Do not materialize ``side - active``: that would rescan every dense
      #untouched side and destroy the sparse bound.  A failed iterator probe
      #is an arc from the core and is already covered by ``incident`` above.
      lo = next((a for a in sides[c][0] if a not in active), None)
      hi = next((a for a in sides[c][1] if a not in active), None)
      assert lo is not None and hi is not None, \
        ("sparse complement not closed", z, c)
      ss = {lo, hi}
    sibs[c] = ss
    nedges += len(ss)
  _CV_STATS["cvlhsconf"] += 1
  _CV_STATS["cvlhscore"] += len(active)
  _CV_STATS["cvlhscnew"] += len(active - set(scanned))
  for c in active:
    _LH["scnt"][c] = _LH["scnt"].get(c, 0) + 1
  if len(active) > _CV_STATS["cvlhscmx"]:
    _CV_STATS["cvlhscmx"] = len(active)
  _CV_STATS["cvlhsconfsum"] += nedges
  _CV_STATS["cvlhsconfwork"] += len(children) + incident + nedges
  if nedges > _CV_STATS["cvlhsconfmx"]:
    _CV_STATS["cvlhsconfmx"] = nedges
  work = len(children) + incident + nedges
  if work > _CV_STATS["cvlhsconfwmx"]:
    _CV_STATS["cvlhsconfwmx"] = work
  fixed = [
      c for c in sorted(children, key=_LH["pos"][z].get)
      if c not in active
  ]
  order = _lh_solve_static(children, anchored, sibs, fixed=fixed)
  if order is None:
    _CV_STATS["cvlhsconffail"] += 1
    return None
  _CV_STATS["cvlhsconfok"] += 1
  return order, active
def _lh_cascade(z, y, confirmed=False, scanned=None, confirm_at=None):
  #CASCADING MEDIAN REPAIR (thm:wave, escalated per thm:esc): fix y and,
  #breadth-first, every head its move invalidates, each by a (escalated)
  #discrete-median re-placement.  Waves are direction-monotone and a
  #completed wave restores full family validity; with escalation they
  #provably terminate on solvable instances (rank model), so the cap is
  #retained ONLY as the float-substrate guard.  Falls back (False) to the
  #round-15 full re-solve on float exhaustion, a mid-wave head with < 2
  #live sibling anchors (cannot occur on a benign deletion), or the cap
  #(under _LH["noesc"] the round-16 placement is replayed and the CAROUSEL
  #family provably never completes -- the cap is then load-bearing).
  nfam = len(_LH["pos"][z])
  if scanned is None:
    scanned = set()
  cap = _LH["movemul"] * nfam + _LH["moveadd"]
  #ROUND 25 -- THE GOVERNOR (thm:govern): the wave's budget is its
  #VOLUME in the paper's cost model, not its move count.  The move cap
  #survives as the historical guard (it fires first on every thin
  #family, which is why the round-15..24 thin blocks replay unchanged);
  #the volume cap is what makes the wave bill O(n_h) per deletion
  #unconditionally, since a crossing-concentrating adversary pays for
  #every crossing it lands.
  volcap = _LH["capmul"] * nfam + _LH["capadd"]
  vol0 = _CV_STATS["cvlhvol"]
  stf = _LH["st"][z]
  #ROUND 20 (thm:ledgerx): arm the crossing ledger -- emptied-side
  #snapshot + per-head crossing counts, verified at wave end (completed
  #AND truncated waves alike; the round-16 noesc replay violates the
  #landing law by design and is not ledgered)
  wled = None
  if not _LH["noesc"]:
    wled = {"dir": 0, "wx": {},
            "s0": {c: (stf[c][0], stf[c][1]) for c in _LH["pos"][z]},
            "p0": dict(_LH["pos"][z])}
  _LH["_wled"] = wled
  queue = sorted(_LH["pend"][z]) or [y]
  qi = 0
  moves = 0
  jumps = {}
  #ROUND 32 -- WHAT FED THIS WAVE.  cor:densequiet says a truncating wave
  #is preceded by > 10 n_h CRITICALITY UNITS, each of which is either an
  #ARC DEATH of the repaired head or a CROSSING of it.  The two are not
  #interchangeable in the accounting: arc deaths are PERMANENT (a family
  #holds m_h arcs over its whole life) while crossings are renewable, so
  #the arc-fed share admits a global charge that the crossing-fed share
  #does not.  Each repaired head carries both figures already: s0[c] is
  #its (lo, hi) at its last repair and xt[c] the crossings it has taken
  #since, so the side that just emptied cost s0[c][side] units of which
  #xt[c] were crossings and the rest were its own arcs.  Accumulated here
  #per wave and split at the truncation.
  warc = wcrs = 0
  while qi < len(queue):
    c = queue[qi]; qi += 1
    s = stf[c]
    if s[2] or (s[0] > 0 and s[1] > 0):
      _LH["pend"][z].discard(c)
      continue
    live = set(_CV["table"][c]) - {z, c}
    scanned.add(c)
    _CV_STATS["cvlhvol"] += len(live) + 1
    if len(live) < 2:
      #ROUND 25: a STRUCTURAL exit -- billed and counted like every
      #other, where rounds 15-24 returned silently (so the fallback it
      #causes was invisible to the ledger of thm:strip).
      _CV_STATS["cvlhstruc"] += 1
      _CV_STATS["cvlhcap"] += 1
      _CV_STATS["cvlhwvol"] += _CV_STATS["cvlhvol"] - vol0
      _lh_trigbill(z, y, _CV_STATS["cvlhvol"] - vol0, "struct",
                   warc, wcrs)
      if wled is not None:
        _lh_ledger_verify(z, wled, jumps, moves,
                          _CV_STATS["cvlhvol"] - vol0, "struct")
      _LH["_wled"] = None
      return False
    #ROUND 32: bill this repair's criticality to its two sources BEFORE
    #the move resets s0[c] and xt[c]
    s0c = _LH["s0"].get(z, {}).get(c)
    if s0c is not None:
      units = s0c[0] if s[0] <= 0 else s0c[1]
      xc = min(_LH["xt"].get(z, {}).get(c, 0), units)
      if units > 0:
        wcrs += xc
        warc += units - xc
    jumps[c] = jumps.get(c, 0) + 1
    hurt = _lh_move_median(z, c, live, jumps[c])
    assert hurt is not None, \
      ("the exact substrate has no failure exit", z, c)
    moves += 1
    vol = _CV_STATS["cvlhvol"] - vol0
    if not _LH["uncap"] and not confirmed and \
        (moves > cap or vol > volcap):
      if _LH["confirm"]:
        #Experimental confirmation rung.  The cap is needed for termination
        #on an unsolvable post-deletion family.  The full ``confirm`` mode
        #finishes a certified benign wave; ``sparseconf`` instead installs
        #the complement-preserving sparse order and returns immediately, so
        #it has no ungoverned post-confirm suffix.
        children = sorted(_LH["pos"][z])
        cset = set(children)
        anchored = {c for c in children if _LH["st"][z][c][2]}
        sibs = {
            c: (set(_CV["table"][c]) - {z, c}) & cset
            for c in children
        }
        _CV_STATS["cvlhconf"] += 1
        sparse_result = _lh_sparse_confirm(z, scanned) \
            if _LH["sparseconf"] else None
        if sparse_result is not None:
          _CV_STATS["cvlhconfok"] += 1
          _LH["cfh"][y] = _LH["cfh"].get(y, 0) + 1
          _lh_install_extension(z, *sparse_result)
          _LH["_wled"] = None
          return True
        if _LH["sparseconf"]:
          #The sparse test is exact for whole-family flatness.  Its refusal
          #must enter the normal fallback path directly: the legacy full
          #probe below asks only whether this particular y still has two
          #paths, which is weaker and could miss a different broken head.
          _CV_STATS["cvlhconffail"] += 1
        elif _lh_family_flow(None, z, children, anchored, sibs, y) >= 2:
          _CV_STATS["cvlhconfok"] += 1
          _LH["cfh"][y] = _LH["cfh"].get(y, 0) + 1
          confirmed = True
          confirm_at = _CV_STATS["cvlhvol"]
          continue
        else:
          _CV_STATS["cvlhconffail"] += 1
      #ROUND 25: cvlhcap counts EVERY wave fallback (move cap, governor,
      #or structural) -- it is the A_z of the fallback ledger, and rounds
      #15-24 undercounted it by every silent exit; cvlhgov and cvlhstruc
      #split out the two classes that used to be invisible.
      kind = "cap" if moves > cap else "gov"
      if kind == "gov": _CV_STATS["cvlhgov"] += 1
      _CV_STATS["cvlhcap"] += 1
      _CV_STATS["cvlhwvol"] += vol
      _lh_trigbill(z, y, vol, kind, warc, wcrs)
      if wled is not None:
        _lh_ledger_verify(z, wled, jumps, moves, vol, kind)
      _LH["_wled"] = None
      return False
    #ROUND 31 -- THE BRANCHING FUEL.  A move hurts head d only when the
    #mover was the LAST supporter on the side it vacated, i.e. only when d
    #had a side of size exactly one.  The wave therefore branches solely
    #through CRITICAL heads, and a PLAIN (j = 1) median landing leaves
    #both sides at floor((k-1)/2) >= 2 for k >= 5 -- so inside one wave
    #(where no arc dies) a head so repaired cannot be hurt a second time
    #without being crossed again.  This is why density shortens waves.
    #An ESCALATED landing (j >= 2) is the exception and is counted
    #separately: it refills the emptied side to u_j -> k-1 and may strand
    #the far side at 1, leaving the head critical at once -- the same
    #asymmetry that makes escalation the only wave event that ARMS.
    _CV_STATS["cvlhhurt"] += len(hurt)
    if len(hurt) > _CV_STATS["cvlhhurtmx"]: _CV_STATS["cvlhhurtmx"] = len(hurt)
    for d in hurt:
      _LH["pend"][z].add(d)
      queue.append(d)
  if _LH["confirm"]:
    bad = [
        c for c, s in _LH["st"][z].items()
        if not (s[2] or (s[0] > 0 and s[1] > 0))
    ]
    if bad:
      for c in bad:
        _LH["pend"][z].add(c)
      if not confirmed:
        children = sorted(_LH["pos"][z])
        cset = set(children)
        anchored = {c for c in children if _LH["st"][z][c][2]}
        sibs = {
            c: (set(_CV["table"][c]) - {z, c}) & cset
            for c in children
        }
        _CV_STATS["cvlhconf"] += 1
        sparse_result = _lh_sparse_confirm(z, scanned) \
            if _LH["sparseconf"] else None
        if sparse_result is not None:
          _CV_STATS["cvlhconfok"] += 1
          _LH["cfh"][y] = _LH["cfh"].get(y, 0) + 1
          _lh_install_extension(z, *sparse_result)
          _LH["_wled"] = None
          return True
        if _LH["sparseconf"]:
          #As above, sparse refusal is already an exact family refusal.
          _CV_STATS["cvlhconffail"] += 1
          _LH["_wled"] = None
          return False
        if _lh_family_flow(None, z, children, anchored, sibs, y) < 2:
          _CV_STATS["cvlhconffail"] += 1
          _LH["_wled"] = None
          return False
        _CV_STATS["cvlhconfok"] += 1
        _LH["cfh"][y] = _LH["cfh"].get(y, 0) + 1
        confirmed = True
        confirm_at = _CV_STATS["cvlhvol"]
      _LH["_wled"] = None
      return _lh_cascade(z, bad[0], confirmed, scanned, confirm_at)
  assert not _LH["pend"][z], ("cascade left pending heads", z, _LH["pend"][z])
  if wled is not None:
    _lh_ledger_verify(z, wled, jumps, moves,
                      _CV_STATS["cvlhvol"] - vol0)
  _LH["_wled"] = None
  _CV_STATS["cvlhwave"] += 1
  _CV_STATS["cvlhwvol"] += _CV_STATS["cvlhvol"] - vol0
  #ROUND 31: the wave's volume against n_h, on COMPLETED waves.  thm:govern
  #allows 32 n_h + 512 and truncates above it; if completed waves never come
  #near that in the dense regime, the governor is not what stops them and
  #the truncation class really is confined to thin families.
  if nfam:
    rx = (1000 * (_CV_STATS["cvlhvol"] - vol0)) // nfam
    if rx > _CV_STATS["cvlhwvrx"]:
      _CV_STATS["cvlhwvrx"] = rx
      _CV_STATS["cvlhwvrn"] = nfam
  _CV_STATS["cvlhwmv"] += moves
  if moves > _CV_STATS["cvlhmaxw"]: _CV_STATS["cvlhmaxw"] = moves
  if moves == 1: _CV_STATS["cvlhfast"] += 1
  if _LH["confirm"] and confirmed:
    #The normal governor never exposes a post-cap wave state.  Audit the
    #experimental continuation against the full support tables before it
    #can be trusted by a later deletion.
    pos = _LH["pos"][z]
    for c, s in _LH["st"][z].items():
      live = (set(_CV["table"][c]) - {z, c}) & set(pos)
      lo = sum(1 for a in live if pos[a] < pos[c])
      hi = sum(1 for a in live if pos[a] > pos[c])
      assert (s[0], s[1]) == (lo, hi), \
        ("confirmed cascade bucket drift", z, c, s[:2], lo, hi)
      if _LH["sparseconf"]:
        assert _LH["side"][z][c] == [
            {a for a in live if pos[a] < pos[c]},
            {a for a in live if pos[a] > pos[c]}], \
          ("confirmed cascade side-set drift", z, c)
    assert confirm_at is not None, ("confirmed wave lacks boundary", z, y)
    post = _CV_STATS["cvlhvol"] - confirm_at
    _CV_STATS["cvlhconfpost"] += post
    if post > _CV_STATS["cvlhconfpostmx"]:
      _CV_STATS["cvlhconfpostmx"] = post
  return True
def _lh_query(dom_tree, x, z, y, budget=1000):
  #the ROUND-15 certificate rung (thm:break): returns 2 = benign (O(1) hit,
  #cold build, or repaired break), 0 = EXACT malign (family flat problem
  #unsolvable -- the caller asserts the pair-cache flow agrees), 1 = pass
  #(sound fall-through to the pair cache).  ROUND 24: the pass class is
  #all but retired -- the static rung (_lh_solve_static) builds every
  #SOLVABLE family the greedy and the bounded search miss, so 1 is
  #returned only when the flat problem is genuinely unsolvable while the
  #queried head's own flow is still 2 (another head lost its family
  #access; the family stays dirty for the next malign to dissolve).
  _LH["dels"][z] = _LH["dels"].get(z, 0) + 1
  if z in _LH["pos"]:
    stf = _LH["st"][z]
    s = stf[y]
    if not _LH["pend"][z] and (s[2] or (s[0] > 0 and s[1] > 0)):
      _CV_STATS["cvlhok"] += 1
      if _LH["recen"]: _lh_recentre(z)
      return 2
    if _LH["pend"][z] == {y} and not s[2]:
      #the fast path reads only y's own table: its live sibling anchors
      live = set(_CV["table"][y]) - {z, y}
      _CV_STATS["cvlhvol"] += len(live) + 1
      if len(live) < 2:
        #a non-anchored head needs two DISTINCT sibling anchors (a preorder
        #cannot straddle one subtree): unsolvable outright, exact malign
        _CV_STATS["cvlhfail"] += 1
        _lh_dirty(z)
        return 0
      if _LH["directconf"]:
        #Research variant: confirm at the first reported break, before any
        #median wave can move supporters.  Sparse refusal is an exact family
        #refusal; success installs the complement-preserving extension and
        #has no post-confirm continuation.
        result = _lh_sparse_confirm(z, ())
        if result is None:
          _CV_STATS["cvlhfail"] += 1
          _lh_dirty(z)
          return 0
        _lh_install_extension(z, *result)
        _CV_STATS["cvlhrep"] += 1
        return 2
      if _LH["nocasc"]:
        #round-15 rule replay: single-head median with dependent abort
        if _lh_fast_repair(z, y, live):
          _CV_STATS["cvlhrep"] += 1; _CV_STATS["cvlhfast"] += 1
          return 2
      elif _lh_cascade(z, y):
        _CV_STATS["cvlhrep"] += 1
        return 2
    children, anchored, sibs = _lh_inputs(dom_tree, z)
    order = _lh_greedy(children, anchored, sibs)
    if order is None:
      if _lh_family_flow(None, z, children, anchored, sibs, y) < 2:
        _CV_STATS["cvlhfail"] += 1
        _lh_dirty(z)
        return 0
      order = _lh_solve_bt(children, anchored, sibs, budget)
      if order == "giveup":
        order = None if _LH["nostatic"] \
            else _lh_solve_static(children, anchored, sibs)
        if order is None:
          #EXACT under the static rung: unsolvable though flow(y) = 2
          #-- sound fall-through (under the _LH["nostatic"] replay this
          #is the round-23 giveup class, resurrected for the
          #lower-bound blocks exactly as nohalf resurrects the eager
          #constructor)
          _CV_STATS["cvlhgiveup"] += 1
          return 1
        _CV_STATS["cvlhstat"] += 1
      assert not order is None, \
        "family flow >= 2 but flat problem unsolvable -- projection broken"
    _lh_install(z, order, children, anchored, sibs)
    _CV_STATS["cvlhrep"] += 1
    return 2
  #cold: build the family from the current class tables
  children, anchored, sibs = _lh_inputs(dom_tree, z)
  order = _lh_greedy(children, anchored, sibs)
  if order is None:
    if _lh_family_flow(None, z, children, anchored, sibs, y) < 2:
      _CV_STATS["cvlhcold"] += 1
      _CV_STATS["cvlhfail"] += 1
      return 0
    order = _lh_solve_bt(children, anchored, sibs, budget)
    if order == "giveup":
      order = None if _LH["nostatic"] \
          else _lh_solve_static(children, anchored, sibs)
      if order is None:
        #EXACT under the static rung: unsolvable though flow(y) = 2 --
        #sound fall-through (round-23 giveup class under nostatic)
        _CV_STATS["cvlhgiveup"] += 1
        return 1
      _CV_STATS["cvlhstat"] += 1
    assert not order is None, \
      "family flow >= 2 but flat problem unsolvable -- projection broken"
  _CV_STATS["cvlhcold"] += 1
  _lh_install(z, order, children, anchored, sibs)
  return 2
def _cv_solve_comp(succ, pred, dom_tree, jsucc, comp, L):
  #contracted static solve of one SC core at the affected level (the
  #non-trivial-component block of _selfdomGX_do_dec against the current
  #tree; sec:exact proves it exact for members whose interiors are unmoved
  #-- dormant members are untriggered, hence unmoved).  Volume -> Phi_s.
  lv, par = dom_tree.level, dom_tree.pred
  cset = set(comp)
  root = dom_tree.virtual_root
  hsucc = {root: set()}
  for w in comp:
    if not w in hsucc: hsucc[w] = set()
  climbed = {root}
  def climb(v, stop):
    while v != stop and not v in climbed:
      climbed.add(v)
      if not v in hsucc: hsucc[v] = set()
      p = par[v]
      if p is None: break
      if not p in hsucc: hsucc[p] = set()
      hsucc[p].add(v)
      v = p
  ok = True
  for w in comp:
    _CV_STATS["cvphis"] += len(pred[w])
    known, groups = [], {}
    for p in pred[w]:
      if not p in dom_tree.pred: continue
      a = p
      while lv[a] > L: a = par[a]
      if a == w: continue
      if a in cset: groups.setdefault(a, []).append(p)
      else: known.append(p)
    inputs = []
    if known:
      s = known[0]
      for p in known[1:]: s = dom_tree.lca(s, p)
      inputs.append((s, None))
    for a, ps in groups.items():
      g = ps[0]
      for p in ps[1:]: g = dom_tree.lca(g, p)
      inputs.append((g, a))
    if not inputs: ok = False; break
    for v, stop in inputs:
      if not v in hsucc: hsucc[v] = set()
      hsucc[v].add(w)
      if v != stop: climb(v, stop)
  if ok and climbed & cset: ok = False
  hd = None
  if ok:
    hd = dominators.tarjan_doms(root, hsucc)
    if any(not w in hd.pred or hd.pred[w] is None for w in comp): ok = False
  if not ok:
    #theorem-impossible (sec:exact); counted, certified-fallback, battery
    #asserts it never fires
    _CV_STATS["cvfallbacks"] += 1
    _selfdomG_fallback(succ, dom_tree, jsucc)
    _cv_rebuild_all(succ, pred, dom_tree)
    return 0
  _CV_STATS["cvphis"] += len(hsucc)
  moved = []
  for w in hd.bfsSubTree(root):
    if w in cset and hd.pred[w] != dom_tree.pred[w]:
      _cv_relink(succ, dom_tree, jsucc, w, hd.pred[w], False)
      moved.append(w)
  work = set()
  for w in moved:
    _CV["table"][w] = _cv_refile_w(dom_tree, pred, w, dom_tree.pred[w])
  for w in moved:
    _cv_trigger(succ, pred, dom_tree, jsucc, w, work)
  _cv_cascade(succ, pred, dom_tree, jsucc, work)
  return len(moved)
def _cv_slice(succ, pred, dom_tree, jsucc, L, reach):
  #event (5), dormancy slice: after the cascade quiesces, resolve the
  #strongly connected cores at the affected level downstream of the seed --
  #by lem:sccconfine any quiescence-wrong vertex lies in a dormant cluster
  #inside a non-trivial G'-SCC at level L, and by lem:downstream inside
  #reach(y); dormant members are untriggered hence unmoved (still at level L
  #with intact interiors), so the contracted solve applies.  Loops until a
  #full pass moves nothing; extra productive passes are counted.
  if _CV["no_slice"]: return #test hook: the slice-load-bearing hunt
  lv, par = dom_tree.level, dom_tree.pred
  while True:
    nodes = [v for v in dom_tree.pred if v in reach]
    out = {v: [u for u in succ.get(v, ()) if u in dom_tree.pred and u in reach] for v in nodes}
    _CV_STATS["cvsccvol"] += sum(len(o) for o in out.values())
    S = set()
    for comp in _scc_topo(nodes, out):
      if len(comp) > 1:
        for v in comp:
          if lv.get(v) == L: S.add(v)
    if not S: return
    _CV_STATS["cvphis"] += len(S)
    dep = {w: [] for w in S}
    for w in S:
      _CV_STATS["cvphis"] += len(pred[w])
      srcs = set()
      for p in pred[w]:
        if not p in dom_tree.pred: continue
        a = p
        while lv[a] > L: a = par[a]
        if a == w: continue
        if a in dep and a != w: srcs.add(a)
      for a in srcs: dep[a].append(w)
    moved = 0
    for comp in _scc_topo(list(S), dep):
      if len(comp) == 1: continue
      _CV_STATS["cvslicecomps"] += 1
      moved += _cv_solve_comp(succ, pred, dom_tree, jsucc, comp, L)
    if moved == 0: return
    _CV_STATS["cvslicemoved"] += moved
    _CV_STATS["cvsliceloops"] += 1
def _selfdomCV_do_dec(succ, pred, dom_tree, jsucc, x, y):
  if not x is None and x != dom_tree.pred[y]: jsucc[x].remove(y)
  if x == y: return
  z = dom_tree.pred[y]
  if z is None: return
  _CV_STATS["cvdels"] += 1
  L = dom_tree.level[y]
  #event (1), seed: unfile the deleted edge from y's table.  ROUND 15: the
  #unfile is inlined so the low-high buckets get their O(1) maintained
  #update (and eager break report) ONLY when the anchor class empties --
  #the trigger-path _cv_unfile dirties instead
  a = _CV["filed"].pop((x, y), None)
  if not a is None:
    tab = _CV["table"][y]
    c = tab[a] - 1
    if c == 0:
      del tab[a]
      _lh_edge_gone(y, z, a)
    else: tab[a] = c
  back, reach = _cv_seed_scan(succ, y)
  if not back:
    #singleton G'-SCC seed: no predecessor of y is reachable from y, so the
    #predecessors' dominator sets are final (lem:downstream) and the O(1)
    #class test decides idom(y) exactly (lem:era on final chains)
    assert _CV["table"][y], ("empty table on a reachable seed", y)
    if not _cv_collapsed(dom_tree, y):
      _CV_STATS["cvfrozen"] += 1 #frozen: idom(y) and hence everything is
      return                     #unchanged (lem:era + lem:anchor)
    nd = _cv_descend(dom_tree, pred, y)
    _cv_relink(succ, dom_tree, jsucc, y, nd, True)
    work = set()
    _cv_trigger(succ, pred, dom_tree, jsucc, y, work)
    _cv_cascade(succ, pred, dom_tree, jsucc, work)
  else:
    #non-trivial seed.  ROUND 12: the ESCAPE PIN (paper thm:escapepin) --
    #sound O(1) dismissal INSIDE a non-trivial core, the first dent in the
    #SC-core detection residue.  A kept predecessor is an ESCAPE WITNESS when
    #it lies outside reach(y) (for a predecessor, outside reach(y) IFF outside
    #SCC_{G'}(y): its edge into y would close a cycle): no root-path to it can
    #thread the deleted edge (that would visit y first, putting it inside
    #reach(y)), so its witness chain is FINAL.  Two escape witnesses filed
    #under DISTINCT anchors pinch idom(y) at d(y): a usurper below d(y) would
    #have to dominate both witnesses in G, hence lie on both anchor chains,
    #which diverge at d(y).  Dom(y) is then unchanged and lem:anchor freezes
    #the whole tree.  The parent-edge witness alone also suffices, in or out
    #of core (round-7 lem:pin, incorporated here).  TIGHT (paper ex:incore1/
    #ex:incore2, brute-certified): two IN-core witnesses with distinct
    #anchors lie, and one escape plus one in-core witness lie -- the round-8
    #naive-pair lie rate (verify_witness_dismiss pair_lied) is exactly this
    #in-core entanglement.  Escape membership is one O(1) query against the
    #same idealized decremental SCC oracle (lacki2013) the seed test already
    #consults; queries are counted in cvpinq.  ROUND 13 completes the
    #dispatch into a LADDER with the EXACT certificate (thm:twopaths):
    #whatever the pins cannot certify O(1) is decided by the two-path test --
    #benign IFF two internally disjoint d->y paths survive -- so the
    #contracted solve below runs ONLY on certifiably-malign deletions, where
    #idom(y) provably moves (asserted after the solve: the necessity
    #direction of the theorem, machine-checked on every refusal).  The
    #reducible Theta(m^2) family, which fires NEITHER pin (no reserved edge,
    #no escape witnesses -- one giant core), is fully dismissed by the
    #certificate at Theta(sqrt m) measured test volume per deletion:
    #conj:mn is now exactly the problem of AMORTIZING this certificate.
    _CV_STATS["cvseednontriv"] += 1
    if z in _CV["table"][y]:
      _CV_STATS["cvpinr"] += 1 #lem:pin: reserved witness kept, frozen
      return
    esc, filed = set(), _CV["filed"]
    for p in pred[y]:
      a2 = filed.get((p, y))
      if a2 is None: continue #dropped/deleted: O(1)
      _CV_STATS["cvpinq"] += 1
      if p in reach: continue #in-core witness: uncertifiable (ex:incore1/2)
      esc.add(a2)
      if len(esc) >= 2: break
    if len(esc) >= 2:
      _CV_STATS["cvpine"] += 1 #escape pin: frozen, nothing changes
      return
    #ROUND 15 rung (thm:break): the maintained low-high order decides in
    #O(1) on a hit, repairs locally on a reported break, and its refusal is
    #EXACT -- machine-checked against the pair-cache flow on every refusal
    lhr = 1 if _LH["off"] else _lh_query(dom_tree, x, z, y)
    if lhr == 2:
      _CV_STATS["cvpinh"] += 1 #low-high certificate: benign, frozen
      return
    if _cv_cert_query(succ, x, z, y) >= 2:
      assert lhr != 0, \
        "family unsolvable but flow found two paths -- lem:family exactness broken"
      _CV_STATS["cvpin2"] += 1 #thm:twopaths sufficiency: benign, frozen
      return
    xkeys = ("xdels", "xnontriv", "xmaxscc", "xhnodes", "xmaxhnodes",
             "xfallbacks", "xslice", "xscan", "xrelinks")
    snap = {k: _G_STATS[k] for k in xkeys}
    before = dict(dom_tree.pred)
    _selfdomGX_do_dec(succ, pred, dom_tree, jsucc, None, y)
    assert _G_STATS["xfallbacks"] == snap["xfallbacks"], "fallback inside certvar seed"
    _CV_STATS["cvphis"] += ((_G_STATS["xslice"] - snap["xslice"])
                            + (_G_STATS["xscan"] - snap["xscan"])
                            + (_G_STATS["xhnodes"] - snap["xhnodes"]))
    for k in xkeys: _G_STATS[k] = snap[k]
    #the solve's relinks change d(w) of every mover: rebuild the movers'
    #tables against their final positions (charged to Phi_s), then fire
    #event (2) for each carried subtree
    movers = [w for w in before
              if w in dom_tree.pred and dom_tree.pred[w] != before[w]]
    assert dom_tree.pred[y] != before[y], \
      "two-path refusal without idom(y) movement -- thm:twopaths necessity broken"
    for w in movers:
      _CV_STATS["cvrelinks"] += 1
      _lh_touch(w); _lh_dirty(before[w]); _lh_dirty(dom_tree.pred[w])
      _CV["table"][w] = _cv_refile_w(dom_tree, pred, w, dom_tree.pred[w])
    work = set()
    for w in movers:
      _cv_trigger(succ, pred, dom_tree, jsucc, w, work)
    r = _cv_cascade(succ, pred, dom_tree, jsucc, work)
    _CV_STATS["cvpostx"] += r
    #thm:exact makes the tree exact here, so event (5) can find nothing
    #(lem:era admits no collapse on an exact tree); it runs only if the
    #post-solve cascade moved anything -- measured, never observed
    if r == 0: return
  #event (5), dormancy slice over the SC cores at the affected level
  _cv_slice(succ, pred, dom_tree, jsucc, L, reach)
def _selfdomCV_init(root):
  st = _nodfs_init(root)
  _CV["filed"], _CV["table"], _CV["pair"] = {}, {}, {}
  _CV["on_relink"] = None
  _lh_clear()
  return st
def _selfdomCV_add(state, a, b):
  _nodfs_add(state, a, b)
  succ, pred, dom_tree, jsucc = state
  _cv_rebuild_all(succ, pred, dom_tree) #insertions reset the potentials
def _selfdomCV_rem(root, state, a, b):
  succ, pred, dom_tree, jsucc = state
  succ[a].remove(b); pred[b].remove(a)
  _selfdom_dec(succ, pred, dom_tree, jsucc, a, b, _selfdomCV_do_dec)
  if not b in dom_tree.pred:
    #wrapper detach (event 4, lem:unreach): the post-wrapper tree is exact;
    #tables reset from it, charged to the <= n lifetime detach events
    _CV_STATS["cvdetach"] += 1
    _cv_rebuild_all(succ, pred, dom_tree)
  for n in (a, b):
    if n != root and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0:
      del succ[n]; del pred[n]
      _lh_touch(n); _lh_dirty(n) #the vertex leaves its family; its own goes
      if n in dom_tree.pred: dom_tree.remove_node(n); jsucc.pop(n, None)
      _CV["table"].pop(n, None) #defensive: no table may outlive its vertex
      _CV["pair"].pop(n, None)  #cached pairs are guarded by verification,
                                #but no entry may outlive its vertex either

# ---- DFS-tree-only driver (no dominators): isolates the DFS upkeep tax ----
def _dfsonly_init(root):
  d = dfs.init_dfs(); dfs.add_node_dfs(*d, root)
  return {root: set()}, {root: set()}, d
def _dfsonly_add(state, a, b):
  succ, pred, d = state
  for n in (a, b):
    if not n in succ:
      succ[n] = set(); pred[n] = set()
      dfs.add_node_dfs(d[0], d[1], d[2], n)
  succ[a].add(b); pred[b].add(a)
  dfs.do_inc_add_edge_dfs(succ, d[0], d[1], d[2], a, b)
def _dfsonly_rem(root, state, a, b):
  succ, pred, d = state
  succ[a].remove(b); pred[b].remove(a)
  dfs.do_dec_remove_edge_dfs(succ, pred, d[0], d[1], d[2], a, b)
  for n in (a, b):
    if n != root and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0:
      del succ[n]; del pred[n]
      dfs.remove_node_dfs(d[0], d[1], d[2], n)

def gen_build_teardown(root, maxnodes, buildsteps, seed):
  #build with pure insertions (gen_ops add_prob=1.0 keeps every step an add),
  #then tear down EVERY edge in a randomized reachability-preserving order --
  #the decremental setting the SGL fixed point was published for.
  ops = B.gen_ops(root, maxnodes, buildsteps, seed, add_prob=1.0)
  succ, pred = {root: set()}, {root: set()}
  for _, a, b in ops:
    for n in (a, b):
      if not n in succ: succ[n] = set(); pred[n] = set()
    succ[a].add(b); pred[b].add(a)
  rng = random.Random(seed + 31337)
  while True:
    edges = [(a, b) for a in succ for b in succ[a]]
    if len(edges) == 0: break
    rng.shuffle(edges)
    picked = None
    for a, b in edges:
      succ[a].remove(b); pred[b].remove(a)
      seen = B._reachable_from(succ, root)
      if all(x in seen or (len(succ[x]) == 0 and len(pred[x]) == 0) for x in succ): picked = (a, b); break
      succ[a].add(b); pred[b].add(a)
    if picked is None: break
    a, b = picked
    for n in (a, b):
      if n != root and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0:
        del succ[n]; del pred[n]
    ops.append(("rem", a, b))
  return ops

def gen_ops_general(root, maxnodes, steps, seed, add_prob=0.6):
  #B.gen_ops WITHOUT the reducibility oracle: same reachable model, but random
  #digraphs are overwhelmingly irreducible -- the general-case workload the
  #reducible-only certification of selfdom/selfdoml cannot exercise.
  rng = random.Random(seed)
  succ, pred = {root: set()}, {root: set()}
  next_node = 2
  ops = []
  for _ in range(steps):
    edges = [(a, b) for a in succ for b in succ[a]]
    if len(edges) == 0 or rng.random() < add_prob:
      seen, ab = B._reachable_from(succ, root), None
      for _try in range(30):
        a = rng.choice(sorted(seen))
        b = next_node if (next_node <= maxnodes and rng.random() < 0.3) else rng.choice(sorted(succ))
        if not b in succ or not b in succ[a]: ab = (a, b); break
      if ab is None: continue
      a, b = ab
      for n in (a, b):
        if not n in succ: succ[n] = set(); pred[n] = set()
      is_new = b == next_node
      succ[a].add(b); pred[b].add(a)
      if is_new: next_node += 1
      ops.append(("add", a, b))
    else:
      rng.shuffle(edges)
      picked = None
      for a, b in edges:
        succ[a].remove(b); pred[b].remove(a)
        seen = B._reachable_from(succ, root)
        if all(x in seen or (len(succ[x]) == 0 and len(pred[x]) == 0) for x in succ): picked = (a, b); break
        succ[a].add(b); pred[b].add(a)
      if picked is None: continue
      a, b = picked
      for n in (a, b):
        if n != root and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0:
          del succ[n]; del pred[n]
      ops.append(("rem", a, b))
  return ops

def gen_ops_unreach(root, maxnodes, steps, seed, add_prob=0.55):
  #UNREACHABILITY-HEAVY workload (referee round 4): every other generator
  #REJECTS removals that disconnect vertices, so the detach/reattach wrapper
  #only ever sees isolated singletons on their traces.  Here removals are
  #unrestricted: whole regions go dormant (their internal edges stay in
  #succ/pred), later insertions from attached vertices into dormant ones
  #reattach whole regions at once, and insertions between dormant vertices
  #grow regions that arrive later -- multi-vertex detaches, multiple boundary
  #join-edge targets, nested detach sequences, detach->reattach cycles.
  rng = random.Random(seed)
  succ, pred = {root: set()}, {root: set()}
  next_node = 2
  ops = []
  for _ in range(steps):
    edges = [(a, b) for a in succ for b in succ[a]]
    if len(edges) == 0 or rng.random() < add_prob:
      ab = None
      for _try in range(30):
        a = rng.choice(sorted(succ))
        b = next_node if (next_node <= maxnodes and rng.random() < 0.3) else rng.choice(sorted(succ))
        if not b in succ or not b in succ[a]: ab = (a, b); break
      if ab is None: continue
      a, b = ab
      for n in (a, b):
        if not n in succ: succ[n] = set(); pred[n] = set()
      if b == next_node: next_node += 1
      succ[a].add(b); pred[b].add(a)
      ops.append(("add", a, b))
    else:
      a, b = edges[rng.randrange(len(edges))]
      succ[a].remove(b); pred[b].remove(a)
      for n in (a, b):
        if n != root and n in succ and len(succ[n]) == 0 and len(pred[n]) == 0:
          del succ[n]; del pred[n]
      ops.append(("rem", a, b))
  return ops

def gen_ops_mostly_reducible(root, maxnodes, steps, seed, add_prob=0.6, irr_prob=0.05):
  #CFG-like workload: a REDUCIBLE SKELETON churned exactly like B.gen_ops plus
  #occasional (irr_prob) unconstrained "goto" edges that may make the graph
  #irreducible -- the regime real irreducible procedures live in (mostly
  #reducible with small irreducible pockets), unlike gen_ops_general's
  #uniformly random digraphs, which are maximally irreducible.  The skeleton
  #never sees the goto edges, so the reducibility oracle keeps constraining
  #the bulk of the churn no matter how many gotos accumulate.
  rng = random.Random(seed)
  succ, pred = {root: set()}, {root: set()}   #full graph (what the ops replay)
  rsucc, rpred = {root: set()}, {root: set()} #reducible skeleton (oracle only)
  next_node = 2
  ops = []
  for _ in range(steps):
    edges = [(a, b) for a in succ for b in succ[a]]
    if len(edges) == 0 or rng.random() < add_prob:
      seen, ab = B._reachable_from(succ, root), None
      wild = rng.random() < irr_prob
      for _try in range(30):
        a = rng.choice(sorted(seen))
        b = next_node if (next_node <= maxnodes and rng.random() < 0.3) else rng.choice(sorted(succ))
        if b in succ and b in succ[a]: continue
        if wild or B._reducible_with(rsucc, rpred, root, a, b): ab = (a, b); break
      if ab is None: continue
      a, b = ab
      for n in (a, b):
        if not n in succ: succ[n] = set(); pred[n] = set()
        if not n in rsucc: rsucc[n] = set(); rpred[n] = set()
      is_new = b == next_node
      succ[a].add(b); pred[b].add(a)
      if not wild: rsucc[a].add(b); rpred[b].add(a) #gotos stay OUT of the skeleton
      if is_new: next_node += 1
      ops.append(("add", a, b))
    else:
      rng.shuffle(edges)
      picked = None
      for a, b in edges:
        succ[a].remove(b); pred[b].remove(a)
        seen = B._reachable_from(succ, root)
        if all(x in seen or (len(succ[x]) == 0 and len(pred[x]) == 0) for x in succ): picked = (a, b); break
        succ[a].add(b); pred[b].add(a)
      if picked is None: continue
      a, b = picked
      if a in rsucc and b in rsucc[a]: rsucc[a].remove(b); rpred[b].remove(a)
      for n in (a, b):
        if n != root and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0:
          del succ[n]; del pred[n]
          if n in rsucc: del rsucc[n]; del rpred[n]
      ops.append(("rem", a, b))
  return ops

def gen_build_teardown_general(root, maxnodes, buildsteps, seed):
  #gen_build_teardown with the general (irreducible-capable) build phase
  ops = gen_ops_general(root, maxnodes, buildsteps, seed, add_prob=1.0)
  succ, pred = {root: set()}, {root: set()}
  for _, a, b in ops:
    for n in (a, b):
      if not n in succ: succ[n] = set(); pred[n] = set()
    succ[a].add(b); pred[b].add(a)
  rng = random.Random(seed + 31337)
  while True:
    edges = [(a, b) for a in succ for b in succ[a]]
    if len(edges) == 0: break
    rng.shuffle(edges)
    picked = None
    for a, b in edges:
      succ[a].remove(b); pred[b].remove(a)
      seen = B._reachable_from(succ, root)
      if all(x in seen or (len(succ[x]) == 0 and len(pred[x]) == 0) for x in succ): picked = (a, b); break
      succ[a].add(b); pred[b].add(a)
    if picked is None: break
    a, b = picked
    for n in (a, b):
      if n != root and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0:
        del succ[n]; del pred[n]
    ops.append(("rem", a, b))
  return ops

DRIVERS = ("lnf", "selfdom", "selfdoml", "selfdomg", "sgl", "sglorig", "treesgl", "tarjan", "dbs", "dsnca", "dfsonly")
#general-graph-capable subset.  treesgl WAS excluded here while its sanity
#invariant at dominators.py:242 was under audit (it fired on dense general
#workloads when a monitor-re-triggered, already-changed node recomputed to an
#UNCHANGED parent).  The audit (2,347,758-op per-op-oracle hunt, zero genuine
#violations) proved the invariant over-strict; it is now the exact assertion
#domTemp == pred[w] in that branch, and treesgl is re-included -- recertified
#by verify_treesgl (--verify-treesgl), which replays the original failing
#config among others.
#both verify-and-adopt modes ship as EXPLICIT drivers (referee round 3):
#"selfdomg" == "selfdomg-v" is the unconditionally correct verified default;
#"selfdomg-u" disables verification (conditional on truncation invariance).
#"selfdomgx" is the EXACT-resolution driver (one static solve per non-trivial
#component; unconditional with NO verification -- see _selfdomGX_do_dec)
GDRIVERS = ("selfdomg-v", "selfdomg-u", "selfdomgx", "sgl", "sglorig", "treesgl", "tarjan", "dbs", "dsnca")
_METHOD = {"sgl": dominators.METHOD_SGL, "sglorig": dominators.METHOD_SGL_ORIGINAL,
           "treesgl": dominators.METHOD_TREE_SGL, "tarjan": dominators.METHOD_TARJAN}
#literature baselines (lnf_dom_baselines): fully dynamic DBS/DSNCA, and the
#decremental-only ESA'19 derived-edge algorithm (reducible/DAG teardowns only)
_BASELINES = {"dbs": BL.DBS, "dsnca": BL.DSNCA, "esadecr": BL.ESA19}

def _baseline_check(root, drv):
  #per-op oracle for the baselines: dominator-tree equality against a fresh
  #offline Lengauer-Tarjan run on the reachable induced subgraph (the
  #baselines maintain no join-edge index, so check_dom does not apply)
  seen = B._reachable_from(drv.succ, root)
  induced = {v: {u for u in drv.succ[v] if u in seen} for v in seen}
  T = dominators.tarjan_doms(root, induced)
  idom = drv.idom()
  for v in seen:
    want = None if v == root else T.pred[v]
    if idom.get(v, "missing") != want:
      raise ValueError("baseline diverged", v, idom.get(v, "missing"), want)
  for v in idom:
    if v != root and v not in seen:
      raise ValueError("baseline retains unreachable vertex", v)

def replay(name, root, ops, check_every=0):
  if name in _BASELINES:
    drv = _BASELINES[name](root)
    t_add = t_rem = 0.0
    for i, (op, a, b) in enumerate(ops):
      t0 = time.perf_counter()
      if op == "add": drv.add(a, b)
      else: drv.rem(a, b)
      t1 = time.perf_counter()
      if op == "add": t_add += t1 - t0
      else: t_rem += t1 - t0
      if check_every and (i + 1) % check_every == 0: _baseline_check(root, drv)
    _baseline_check(root, drv) #end-of-run oracle
    return t_add, t_rem
  if name == "lnf": st = B._domonly_init(root)
  elif name == "dfsonly": st = _dfsonly_init(root)
  elif name == "selfdomcv": st = _selfdomCV_init(root) #resets the class tables
  else: st = _nodfs_init(root) #selfdom shares the DFS-free state/insertion path
  t_add = t_rem = 0.0
  for i, (op, a, b) in enumerate(ops):
    t0 = time.perf_counter()
    if name == "lnf":
      if op == "add": B._domonly_add(st, a, b)
      else: B._domonly_rem(root, st, a, b)
    elif name == "dfsonly":
      if op == "add": _dfsonly_add(st, a, b)
      else: _dfsonly_rem(root, st, a, b)
    elif name == "selfdom":
      if op == "add": _nodfs_add(st, a, b)
      else: _selfdom_rem(root, st, a, b)
    elif name == "selfdoml":
      if op == "add": _nodfs_add(st, a, b)
      else: _selfdom_rem(root, st, a, b, _selfdomL_do_dec)
    elif name in ("selfdomg", "selfdomg-v"):
      if op == "add": _nodfs_add(st, a, b)
      else: _selfdom_rem(root, st, a, b, _selfdomG_do_dec)
    elif name == "selfdomg-u":
      if op == "add": _nodfs_add(st, a, b)
      else: _selfdom_rem(root, st, a, b, _selfdomG_do_dec_unverified)
    elif name == "selfdomgx":
      if op == "add": _nodfs_add(st, a, b)
      else: _selfdom_rem(root, st, a, b, _selfdomGX_do_dec)
    elif name == "selfdomgw":
      if op == "add": _nodfs_add(st, a, b)
      else: _selfdom_rem(root, st, a, b, _selfdomGW_do_dec)
    elif name == "selfdomcv":
      if op == "add": _selfdomCV_add(st, a, b)
      else: _selfdomCV_rem(root, st, a, b)
    else:
      if op == "add": _nodfs_add(st, a, b)
      else: _nodfs_rem(root, st, a, b, _METHOD[name])
    t1 = time.perf_counter()
    if op == "add": t_add += t1 - t0
    else: t_rem += t1 - t0
    if check_every and name != "dfsonly" and (i + 1) % check_every == 0:
      dominators.check_dom(root, st[0], st[2], st[3])
  if name != "dfsonly": dominators.check_dom(root, st[0], st[2], st[3]) #end-of-run oracle
  return t_add, t_rem

def run_config(root, ops, label, seeds_note="", drivers=DRIVERS):
  ndel = sum(1 for op, _, _ in ops if op == "rem")
  print(f"-- {label}: ops={len(ops)} dels={ndel} {seeds_note}")
  times = {}
  for name in drivers:
    times[name] = replay(name, root, ops)
  base = times["sgl"][1]
  print(f"{'method':>8} {'add(s)':>9} {'rem(s)':>9} {'total(s)':>9} {'us/del':>9} {'rem/sgl':>8}")
  for name in drivers:
    ta, tr = times[name]
    print(f"{name:>8} {ta:>9.4f} {tr:>9.4f} {ta+tr:>9.4f} {1e6*tr/max(1,ndel):>9.2f} {tr/base:>8.3f}")
  if "lnf" in drivers and "dfsonly" in drivers:
    marg = times["lnf"][1] - times["dfsonly"][1]
    print(f"{'lnf-dfs':>8} {'':>9} {marg:>9.4f} {'':>9} {1e6*marg/max(1,ndel):>9.2f} {marg/base:>8.3f}  (METHOD_LNF marginal dom-repair cost, DFS upkeep subtracted)")
  return times

def verify_mode():
  #small config, per-op full oracle on every driver -- certifies the driver
  #wiring in this file (the methods themselves were already battery-validated).
  for seed in (7001, 7002):
    ops = B.gen_ops(1, 20, 600, seed=seed, add_prob=0.6)
    for name in DRIVERS + ("selfdomg-v", "selfdomg-u", "selfdomgx", "selfdomgw", "selfdomcv"):
      if name == "dfsonly": continue
      replay(name, 1, ops, check_every=1)
    ops = gen_build_teardown(1, 20, 120, seed)
    for name in DRIVERS + ("selfdomg-v", "selfdomg-u", "selfdomgx", "selfdomgw", "selfdomcv"):
      if name == "dfsonly": continue
      replay(name, 1, ops, check_every=1)
  print("verify_mode: all drivers (incl. selfdomg-v/-u/gx/gw/cv) x (mixed + teardown) x 2 seeds, per-op oracle: OK")

def verify_selfdom(seeds=20, drivers=("selfdom", "selfdoml")):
  #selfdom/selfdoml are NEW algorithm variants (dominance-classified back edges
  #+ dominance-derived topological order, no DFS), so they get their own heavy
  #per-op-oracle battery beyond the shared wiring check.
  total = 0
  for seed in range(9000, 9000 + seeds):
    for n, steps in ((15, 800), (30, 800)):
      for opsgen in (lambda: B.gen_ops(1, n, steps, seed=seed, add_prob=0.6),
                     lambda: gen_build_teardown(1, n, 3 * n, seed)):
        ops = opsgen()
        for name in drivers:
          replay(name, 1, ops, check_every=1); total += len(ops)
  print(f"verify_selfdom: {seeds} seeds x {drivers} x (mixed n=15/30 + teardown n=15/30), {total} ops per-op oracle: OK")
  print(f"selfdoml live re-test skips (0 = the pre-pass classification never went stale on reducible): {_L_STATS['retest_skips']}")

def verify_selfdomg(seeds=20):
  #selfdomg battery: (1) reducible workloads (must degenerate to selfdoml:
  #every SCC a singleton) and (2) GENERAL workloads (irreducible-heavy), both
  #with the per-op full oracle; prints _G_STATS so the run proves the SCC
  #machinery actually fired (nontriv > 0) rather than vacuously passing.
  total = 0
  for seed in range(9500, 9500 + seeds):
    for n, steps in ((15, 800), (30, 800)):
      for opsgen in (lambda: B.gen_ops(1, n, steps, seed=seed, add_prob=0.6),
                     lambda: gen_build_teardown(1, n, 3 * n, seed),
                     lambda: gen_ops_general(1, n, steps, seed=seed, add_prob=0.6),
                     lambda: gen_build_teardown_general(1, n, 3 * n, seed),
                     lambda: gen_ops_mostly_reducible(1, n, steps, seed=seed, add_prob=0.6)):
        ops = opsgen()
        replay("selfdomg", 1, ops, check_every=1); total += len(ops)
  print(f"verify_selfdomg: {seeds} seeds x (reducible+general+cfglike) x (mixed n=15/30 + teardown n=15/30), {total} ops per-op oracle: OK")
  print(f"selfdomg stats: {_G_STATS}")

def verify_selfdomgx(seeds=20):
  #selfdomgx battery: the EXACT-resolution driver over the identical workload
  #matrix as verify_selfdomg (same seeds, same five generators, same per-op
  #full oracle), so its certification is directly comparable.  Asserts the
  #non-trivial-component machinery actually fired (xnontriv > 0) and that the
  #defensive fallback never did (xfallbacks == 0): the exact solve is proved
  #total, so any defensive exit would falsify the theorem's premises.
  total = 0
  before_fb = _G_STATS["xfallbacks"]
  for seed in range(9500, 9500 + seeds):
    for n, steps in ((15, 800), (30, 800)):
      for opsgen in (lambda: B.gen_ops(1, n, steps, seed=seed, add_prob=0.6),
                     lambda: gen_build_teardown(1, n, 3 * n, seed),
                     lambda: gen_ops_general(1, n, steps, seed=seed, add_prob=0.6),
                     lambda: gen_build_teardown_general(1, n, 3 * n, seed),
                     lambda: gen_ops_mostly_reducible(1, n, steps, seed=seed, add_prob=0.6)):
        ops = opsgen()
        replay("selfdomgx", 1, ops, check_every=1); total += len(ops)
  print(f"verify_selfdomgx: {seeds} seeds x (reducible+general+cfglike) x (mixed n=15/30 + teardown n=15/30), {total} ops per-op oracle: OK")
  xs = {k: _G_STATS[k] for k in ("xdels", "xnontriv", "xmaxscc", "xhnodes", "xmaxhnodes", "xfallbacks")}
  print(f"selfdomgx stats: {xs}")
  assert _G_STATS["xnontriv"] > 0, "exact solve never exercised -- battery vacuous"
  assert _G_STATS["xfallbacks"] == before_fb, "defensive fallback fired -- exact-resolution premise violated"

def verify_large_dependency_scc():
  """Adversarial irreducible family with one prescribed large dependency SCC.

  The old tree is 1->2 with k sibling children.  Every ordered pair of
  distinct siblings is an input arc.  Deleting 2->3 leaves two-path support
  for every sibling, but {3,...,k+2} is one complete dependency SCC.  This
  isolates the exact global solve from random-generator SCC-size luck.
  """
  rows = []
  for k in (32, 64, 128):
    root, d = 1, 2
    sib = list(range(3, k + 3))
    succ = {v: set() for v in [root, d] + sib}
    succ[root].add(d)
    succ[d].update(sib)
    for u in sib: succ[u].update(v for v in sib if v != u)
    pred = {v: set() for v in succ}
    for u in succ:
      for v in succ[u]: pred[v].add(u)
    dom_tree = dominators.tarjan_doms(root, succ)
    jsucc = {u: {v for v in succ[u] if dom_tree.pred[v] != u} for u in succ}
    state = succ, pred, dom_tree, jsucc
    snap = {q: _G_STATS[q] for q in
            ("xnontriv", "xmaxscc", "xhnodes", "xfallbacks")}
    _selfdom_rem(root, state, d, sib[0], _selfdomGX_do_dec)
    dominators.check_dom(root, succ, dom_tree, jsucc)
    delta_nontriv = _G_STATS["xnontriv"] - snap["xnontriv"]
    delta_hnodes = _G_STATS["xhnodes"] - snap["xhnodes"]
    assert delta_nontriv == 1, ("expected one dependency SCC", k, delta_nontriv)
    assert _G_STATS["xmaxscc"] >= k, ("dependency SCC too small", k, _G_STATS["xmaxscc"])
    assert _G_STATS["xfallbacks"] == snap["xfallbacks"], "exact solve fell back"
    assert all(dom_tree.pred[v] == d for v in sib), "benign dense family moved"
    rows.append((k, sum(len(x) for x in succ.values()), delta_hnodes))
  print("large dependency-SCC probe (k siblings, live arcs after strike, auxiliary nodes):")
  for row in rows: print("  %d %d %d" % row)

def verify_selfdomgw(seeds=20):
  #selfdomgw battery: the exact driver WITH the certified O(1) whole-deletion
  #fast path (lem:pin: DROP = deleted tail dominated by the target, PIN = the
  #target keeps its tree parent as a predecessor), over the identical workload
  #matrix as verify_selfdomg / verify_selfdomgx (same seeds, same five
  #generators, same per-op full oracle).  The oracle after EVERY operation is
  #what certifies the dismissals: a single unsound skip leaves a stale tree
  #the very next check would catch.  Asserts both fast-path branches actually
  #fired and that the defensive fallback did not.
  total = 0
  before_fb = _G_STATS["xfallbacks"]
  for k in ("gwdrop", "gwpin", "gwfull"): _G_STATS[k] = 0
  for seed in range(9500, 9500 + seeds):
    for n, steps in ((15, 800), (30, 800)):
      for opsgen in (lambda: B.gen_ops(1, n, steps, seed=seed, add_prob=0.6),
                     lambda: gen_build_teardown(1, n, 3 * n, seed),
                     lambda: gen_ops_general(1, n, steps, seed=seed, add_prob=0.6),
                     lambda: gen_build_teardown_general(1, n, 3 * n, seed),
                     lambda: gen_ops_mostly_reducible(1, n, steps, seed=seed, add_prob=0.6)):
        ops = opsgen()
        replay("selfdomgw", 1, ops, check_every=1); total += len(ops)
  gw = {k: _G_STATS[k] for k in ("gwdrop", "gwpin", "gwfull")}
  dis = gw["gwdrop"] + gw["gwpin"]
  frac = 100.0 * dis / max(1, dis + gw["gwfull"])
  print(f"verify_selfdomgw: {seeds} seeds x (reducible+general+cfglike) x (mixed n=15/30 + teardown n=15/30), {total} ops per-op oracle: OK")
  print(f"selfdomgw stats: {gw} -- O(1)-dismissed {dis} of {dis + gw['gwfull']} wrapper-level deletions ({frac:.1f}%)")
  assert gw["gwdrop"] > 0 and gw["gwpin"] > 0, "fast path never exercised -- battery vacuous"
  assert _G_STATS["xfallbacks"] == before_fb, "defensive fallback fired -- exact-resolution premise violated"

def verify_certvar(seeds=10):
  #Certification battery for the MOVEMENT-TRIGGERED VARIANT (selfdomcv, paper
  #appendix thm:certvar), which round 11 promotes from a specification to an
  #implemented driver.  Four layers of checking, none of which can pass
  #vacuously:
  #  (1) PER-OP ORACLE: dominators.check_dom after every operation (tree +
  #      join-edge index against the offline oracle).
  #  (2) CLASS-TABLE RECONSTRUCTION (empirical lem:trigcomplete): after every
  #      operation the maintained (filed, table) state -- updated only by the
  #      five specification events -- must EQUAL the from-scratch
  #      reconstruction from the current tree.  A single missed trigger,
  #      missed drop, or stale anchor diverges here immediately.
  #  (3) EXAMSOUND PROBE (lem:examsound(i)): every era-descent and slice
  #      relink target is checked to be a true dominator of the relinked
  #      vertex in G' (fresh offline computation at the moment of the relink,
  #      i.e. MID-cascade, not just at quiescence); the strict-descent guard
  #      (ii) is an always-on assert inside the driver.
  #  (4) FAMILIES AND UNITS: the dynamic ex:nonunique entangled seed must be
  #      routed to the exact solve by the G'-SCC dispatch; DAG teardowns must
  #      run at Phi_s == 0 (cor:certred, corrected scope); the Theta(m^2)
  #      family runs at O(1)/deletion, all seeds frozen (family defeat #3);
  #      and the REDUCIBLE Theta(m^2) family certifies the round-11
  #      correction -- every deletion a non-trivial seed, Phi_s equal to the
  #      philb closed form EXACTLY, zero movement -- so the reducible claim
  #      the earlier corollary made is machine-refuted, not just argued.
  #      ROUND 12 adds the escape-pin units: the two tightness
  #      counterexamples of thm:escapepin (ex:incore1/ex:incore2) must be
  #      REFUSED by the pin and resolved by the exact solve, both sound pin
  #      branches must fire inside non-trivial cores at Phi_s == 0, and the
  #      reducible family must fire NEITHER branch (it lives entirely in the
  #      in-core residue).  ROUND 13 adds the EXACT certificate
  #      (thm:twopaths) as the dispatch's last rung: ex:incore1/ex:incore2
  #      must ALSO be refused by the two-path test (their separator is
  #      real), a pin-blind benign non-trivial seed (E5) must be certified
  #      by the certificate alone at Phi_s == 0, the necessity direction is
  #      an always-on driver assert (every certificate refusal must move
  #      idom(y)), and the reducible Theta(m^2) family must now be FULLY
  #      dismissed -- residual Phi_s exactly 0, measured certificate volume
  #      Theta(q) = Theta(sqrt m) per deletion (family defeat #4).  ROUND 14
  #      adds the PAIR CACHE (thm:cache): the ex:incore refusals must be COLD
  #      misses, the churn unit must walk the full taxonomy (cold, verified
  #      HIT, final-edge miss, then a malign refusal), the interior unit must
  #      discover a lazily-broken pair (cvcint) planted by an earlier
  #      deletion elsewhere, the reducible family's certificate cost must
  #      collapse to hit-dominated (every sink: 1 cold + 2 final-edge misses,
  #      all other queries verified hits), and the CHURN family (family #5)
  #      must strike a stored penultimate on EVERY deletion -- the measured
  #      per-deletion miss volume must GROW with q, certifying that the
  #      cache alone leaves a Theta(m^2) hot-miss workload and the residue
  #      of conj:mn is exactly hot-miss amortization.  ROUND 15 adds the
  #      MAINTAINED LOW-HIGH ORDER (lem:family + thm:break) as the rung
  #      ahead of the cache: the ex:incore refusals must now be EXACT
  #      family failures (cvlhfail, cross-checked against the flow by the
  #      always-on driver assert), E5 must be dismissed by a cold family
  #      build alone, the round-14 cache units and families are REPLAYED
  #      with _LH["off"] so their taxonomy baselines stay pinned, and the
  #      same churn family that grew per-deletion against the cache must
  #      run FLAT with the order maintained: breaks == log2(q)+1 (each
  #      break halves the struck side -- the median re-placement), every
  #      repair on the fast path, per-deletion volume non-increasing in q.
  #      Eager break reporting kills the lazy interior class: the interior
  #      unit's stale pair is now either reported at its causing deletion
  #      or the family is dirtied by the malign event that broke it.
  #      ROUND 16 adds the INTERFERENCE BOMB (family #6, thm:bomblb) and
  #      the CASCADING MEDIAN REPAIR (thm:wave): the bomb's forced-between
  #      dependents veto every single-head repair, so the round-15 rule
  #      (replayed with _LH["nocasc"]) must pay one full re-solve per
  #      deletion -- breaks == s-2 at ONE head, asserted, refuting the
  #      per-head log bound for that rule -- while the default cascading
  #      rule must carry the dependent block along in one direction-
  #      monotone wave (longest wave == j+1, asserted) and restore exact
  #      halving: breaks == log2(s)+1, zero re-solves, zero cap
  #      fallbacks, per-deletion volume growth < 1.4x per doubling where
  #      the round-15 rule doubles.  ROUND 17 replaces the wave PLACEMENT
  #      by the ESCALATED DISCRETE MEDIAN (thm:carousel + thm:esc): the
  #      mover lands at the rank-median of the occupied stretch inside
  #      its supporter gap, biased in the wave direction, and every
  #      re-jump of the same head within a wave escalates its supporter
  #      index (top-placement within ceil(log2 k) jumps) -- the CAROUSEL
  #      family (#7, four mutually supporting movers, exact rank-state
  #      period 6 offline) cycles forever under the unescalated discrete
  #      rule and must be completed by the shipped rule in EXACTLY 15
  #      moves with 11 escalated placements and zero fallbacks (the
  #      round-16 value-midpoint replay, _LH["noesc"], is asserted to
  #      the same 15-move wave; escalated waves are the ones with a
  #      TERMINATION THEOREM -- statics-passed monotonicity plus the
  #      shared-ceiling/solvability contradiction -- so the cap survives
  #      only as the float-substrate guard).  All round-15/16 exact
  #      counts (churn, bomb, ex:incore, E5) must hold verbatim under
  #      the new placement.  ROUND 18 replaces the CONSTRUCTOR by the
  #      HALF-EAGER choose-last greedy (thm:mirror + thm:throttle +
  #      thm:turnstile + thm:halfeager): eligibility threshold
  #      max(1, ceil((k-1)/2)) placed supporters instead of 1, so fat
  #      heads are placed mid-supporters and cannot seed their own
  #      readier towers.  The MIRROR family (#8) must cap-truncate ONE
  #      deletion after its cold build under BOTH constructors
  #      (identical counts -- every head has k <= 3, where the
  #      thresholds coincide; the carousel block doubles as the same
  #      identity check) and its second strike must be EXACTLY refused
  #      (the unwind consumed the tower's spare entry -- thm:throttle).
  #      The pin-blinded TURNSTILE family (#9) must show the
  #      constructors apart: under the eager replay (_LH["nohalf"])
  #      every burn deletion is a break and every break a cap-truncation
  #      (33 == one per deletion, the Theta(s * m_h) forced-fallback
  #      family), under the shipped half-eager constructor exactly
  #      ceil(log2 32) = 5 remain (the HALVING LAW: every re-solve
  #      re-balances the root, so re-thinning costs half the surviving
  #      entries).  The churn and bomb blocks run BOTH ways: the
  #      round-15/16/17 pins verbatim under _LH["nohalf"], and one
  #      halving cheaper (breaks == floor(log2 q), floor(log2 s))
  #      under the shipped constructor's balanced start.  ROUND 19 adds
  #      the IGNITION LEDGER units (lem:languish + thm:updraft +
  #      thm:ignite): the UPDRAFT family (#10) -- the low-side mirror
  #      image, a 32-head mutual tower the constructor itself primes at
  #      lo = 1 via the languish gadget -- must complete its strike's
  #      ascending wave in EXACTLY t = 32 linear moves (one per head,
  #      zero escalations, zero truncations, both constructors): the
  #      missing low-side guarantee is not exploitable by the mirror
  #      mechanism, because up-movers escape and self-heal where
  #      down-movers are confined by the anchored floor.  The ASCENDING
  #      CHURN family (#11) -- the first ascending cap-truncation ever
  #      exhibited, an evolved dense mutual wiring -- must truncate
  #      EXACTLY ONCE after exactly twelve priming deletions and never
  #      re-arm through its remaining sixteen: ascending ignitions are
  #      priming-bounded and one-shot, the low-side entry of the
  #      ignition ledger whose high-side entries obey the generalized
  #      halving law (thm:ignite; the fallback term of conj:mn is
  #      O(mn log n) given the ledger, O(mn) outright modulo the
  #      fat-root log-sum).  ROUND 20 arms the CROSSING LEDGER
  #      (thm:ledgerx) inside the cascade itself: EVERY escalated wave
  #      -- completed or truncated -- is verified move-exactly against
  #      the identity X_c = s0_c - f_c + sum_j u_j(k_c), the landing
  #      law (the j-th landing restores the emptied side to exactly
  #      u_j), crossing purity and attribution, and the churn-mass
  #      certificate M <= D + sum X_c/ubar(k_c) (counter cvlhledg;
  #      only the round-16 noesc replay is exempt, since its placement
  #      predates the landing law).  The HYDRA family (#12, thm:gate)
  #      must REALIZE the fat-root log-sum under the eager replay --
  #      exactly q*log2(s) = 16 cap-truncations, the multiplexing that
  #      would break conj:mn's O(mn) fallback budget -- and be
  #      THROTTLED to exactly 3 by the shipped half-eager constructor
  #      (the re-balanced gate charges each truncation ~live/2
  #      deletion-triggered root ignitions, independent of q): the
  #      fat gate is the last piece retiring the log-sum, with the
  #      chain-amplifier ceiling O(r^3) (supercap chains have
  #      Omega(n_h^{1/3}) heads) closing F_desc = O(m_h n_h) outright
  #      on chain-form descending amplifiers.
  #Reducible mixed/teardown workloads are measured separately: their loops
  #make Phi_s provably NONZERO (the corrected corollary's whole point).
  for k in _CV_STATS: _CV_STATS[k] = 0
  total = tabchecks = 0
  def run_ops(ops, check_every=1, root=1):
    nonlocal total, tabchecks
    st = _selfdomCV_init(root)
    succ, pred, dom_tree, jsucc = st
    def on_relink(w, po, nd):
      seen = B._reachable_from(succ, root)
      induced = {v: {u for u in succ[v] if u in seen} for v in seen}
      T = dominators.tarjan_doms(root, induced)
      a, ok = w, False
      while not a is None:
        if a == nd: ok = True; break
        a = T.pred.get(a)
      assert ok, ("examsound: relink target is not a true dominator", w, po, nd)
      _CV_STATS["cvexam"] += 1
    _CV["on_relink"] = on_relink
    for i, (op, a, b) in enumerate(ops):
      if op == "add": _selfdomCV_add(st, a, b)
      else: _selfdomCV_rem(root, st, a, b)
      total += 1
      if (i + 1) % check_every == 0:
        dominators.check_dom(root, succ, dom_tree, jsucc)
        rf, rt = _cv_build_tables(succ, pred, dom_tree)
        assert rf == _CV["filed"] and rt == _CV["table"], \
          ("class tables diverged from reconstruction", op, a, b)
        tabchecks += 1
    _CV["on_relink"] = None
    return st
  #reducible workloads first, with the Phi_s deltas recorded: loops make
  #non-trivial seeds (hence Phi_s > 0) unavoidable on reducible inputs
  r0 = {k: _CV_STATS[k] for k in ("cvdels", "cvseednontriv", "cvphis", "cvpinr", "cvpine", "cvpin2",
                                  "cvchit", "cvccold", "cvcfin", "cvcint",
                                  "cvpinh", "cvlhok", "cvlhcold", "cvlhrep",
                                  "cvlhfast", "cvlhfail", "cvlhbrk", "cvlhgiveup")}
  for seed in range(9500, 9500 + seeds):
    for n, steps in ((15, 800), (30, 800)):
      run_ops(B.gen_ops(1, n, steps, seed=seed, add_prob=0.6))
      run_ops(gen_build_teardown(1, n, 3 * n, seed))
  red = {k: _CV_STATS[k] - r0[k] for k in r0}
  #general + cfglike workloads (the irreducible-heavy regime)
  for seed in range(9500, 9500 + seeds):
    for n, steps in ((15, 800), (30, 800)):
      run_ops(gen_ops_general(1, n, steps, seed=seed, add_prob=0.6))
      run_ops(gen_build_teardown_general(1, n, 3 * n, seed))
      run_ops(gen_ops_mostly_reducible(1, n, steps, seed=seed, add_prob=0.6))
  #unreachability wrapper coverage (event 4 + table reset on detach)
  for seed in range(11000, 11000 + max(3, seeds // 2)):
    for n, steps in ((15, 800), (30, 800)):
      run_ops(gen_ops_unreach(1, n, steps, seed=seed))
  print(f"verify_certvar: {seeds} seeds x (reducible+general+cfglike) x (mixed n=15/30 + teardown)"
        f" + {max(3, seeds // 2)} unreach seeds, {total} ops per-op oracle,"
        f" {tabchecks} class-table reconstructions: OK")
  #entangled-seed unit (dynamic ex:nonunique): the >=2-class test on the old
  #tree lies here (paper rem:seedpair); the G'-SCC dispatch must route the
  #deletion to the exact solve, and both target and witness must move
  s0 = _CV_STATS["cvseednontriv"]
  st = run_ops([("add", 1, 2), ("add", 2, 3), ("add", 2, 4), ("add", 3, 4),
                ("add", 4, 3), ("add", 1, 4), ("rem", 1, 4)])
  assert st[2].pred[3] == 2 and st[2].pred[4] == 2, "ex:nonunique resolved wrongly"
  assert _CV_STATS["cvseednontriv"] == s0 + 1, "entangled seed not routed to the exact solve"
  #DORMANT-PAIR unit (the round-11 minimized instance, found by a randomized
  #3,600-replay slice-disabled hunt and greedily edge-minimized): deleting
  #(1,8) moves idom(4) and idom(7) jointly from 1 to 5, but neither vertex is
  #ever carried -- each provides the other's second class (4's table keeps
  #{5,7}, 7's keeps {5,4}), so both tables keep >= 2 classes, no collapse
  #fires, and the cascade quiesces STALE.  The seed 8 is a singleton (nothing
  #returns to 8), so the exact solve does not run either: this is
  #lem:sccconfine's dormant cluster realized inside the SC core {4,6,7} at
  #the affected level -- the dormancy slice is load-bearing, not defensive.
  E = ((1, 5), (1, 8), (4, 7), (5, 7), (5, 8), (6, 4), (7, 6), (8, 4))
  ops = [("add", a, b) for a, b in E] + [("rem", 1, 8)]
  sc0 = _CV_STATS["cvslicecomps"]
  st = run_ops(ops)
  assert st[2].pred[4] == 5 and st[2].pred[7] == 5, "dormant pair resolved wrongly"
  assert _CV_STATS["cvslicecomps"] > sc0 and _CV_STATS["cvslicemoved"] >= 2, \
    "slice did not perform the dormant-pair repair"
  _CV["no_slice"] = True #and with the slice disabled the same replay goes stale
  st = _selfdomCV_init(1)
  for op, a, b in ops:
    if op == "add": _selfdomCV_add(st, a, b)
    else: _selfdomCV_rem(1, st, a, b)
  _CV["no_slice"] = False
  assert st[2].pred[4] == 1 and st[2].pred[7] == 1, "slice-off replay unexpectedly repaired"
  print("  dormant-pair unit (8 edges): idom(4),idom(7) move 1->5 jointly with no carry;"
        " cascade-only quiesces stale, the slice repairs it -- load-bearing, machine-witnessed")
  #ESCAPE-PIN units (round 12, thm:escapepin + its tight boundary).
  #ex:incore1: TWO IN-core witnesses with distinct anchors LIE.  Deleting
  #(4,7) leaves y=7 the kept preds 5,6 with distinct anchors 5,6 -- the naive
  #pair test would freeze -- but both are inside the core (7 reaches them),
  #each is entered only through ch=3 or through y itself, and idom(7),
  #idom(5), idom(6) all move 2->3 JOINTLY.  The pin must correctly refuse
  #(zero escape witnesses) and route to the exact solve.
  u0 = {k: _CV_STATS[k] for k in ("cvseednontriv", "cvpinr", "cvpine", "cvpin2", "cvccold",
                                  "cvpinh", "cvlhcold", "cvlhfail")}
  E1 = ((1, 2), (2, 3), (2, 4), (3, 5), (3, 6), (7, 5), (7, 6), (5, 7), (6, 7), (4, 7))
  st = run_ops([("add", a, b) for a, b in E1] + [("rem", 4, 7)])
  assert st[2].pred[7] == 3 and st[2].pred[5] == 3 and st[2].pred[6] == 3, \
    "ex:incore1 resolved wrongly"
  assert _CV_STATS["cvseednontriv"] == u0["cvseednontriv"] + 1 \
    and _CV_STATS["cvpinr"] == u0["cvpinr"] and _CV_STATS["cvpine"] == u0["cvpine"] \
    and _CV_STATS["cvpin2"] == u0["cvpin2"] and _CV_STATS["cvpinh"] == u0["cvpinh"] \
    and _CV_STATS["cvlhcold"] == u0["cvlhcold"] + 1 \
    and _CV_STATS["cvlhfail"] == u0["cvlhfail"] + 1 \
    and _CV_STATS["cvccold"] == u0["cvccold"] + 1, \
    "ex:incore1: a dismissal rung fired on an entangled in-core pair -- UNSOUND"
  #ex:incore2: ONE escape witness plus one in-core witness with distinct
  #anchors LIE.  Deleting (7,8) leaves y=8 the escape witness 4 (anchor 3)
  #and the in-core witness 6 (anchor 6, 8->6); both surviving entries are
  #dominated by 3, so idom(8) moves 2->3.  Two DISTINCT ESCAPE witnesses is
  #the weakest sound anchor-count condition.
  u0 = {k: _CV_STATS[k] for k in ("cvseednontriv", "cvpinr", "cvpine", "cvpin2", "cvccold",
                                  "cvpinh", "cvlhcold", "cvlhfail")}
  E2 = ((1, 2), (2, 3), (2, 7), (3, 4), (3, 5), (5, 6), (4, 8), (6, 8), (8, 6), (7, 8))
  st = run_ops([("add", a, b) for a, b in E2] + [("rem", 7, 8)])
  assert st[2].pred[8] == 3, "ex:incore2 resolved wrongly"
  assert _CV_STATS["cvseednontriv"] == u0["cvseednontriv"] + 1 \
    and _CV_STATS["cvpinr"] == u0["cvpinr"] and _CV_STATS["cvpine"] == u0["cvpine"] \
    and _CV_STATS["cvpin2"] == u0["cvpin2"] and _CV_STATS["cvpinh"] == u0["cvpinh"] \
    and _CV_STATS["cvlhcold"] == u0["cvlhcold"] + 1 \
    and _CV_STATS["cvlhfail"] == u0["cvlhfail"] + 1 \
    and _CV_STATS["cvccold"] == u0["cvccold"] + 1, \
    "ex:incore2: a dismissal rung fired on a 1-escape pair -- UNSOUND"
  #positive units: both pin branches must fire INSIDE a non-trivial core and
  #freeze in O(1) with zero Phi_s.  Two-escape branch: deleting (7,4) leaves
  #y=4 (on the surviving cycle 4->5->4) the escape witnesses 2,3 with
  #distinct anchors.  Reserved branch: deleting (8,3) leaves y=3 (on the
  #surviving cycle 3->4->7->3) its kept parent edge (2,3) -- lem:pin in-core.
  u0 = {k: _CV_STATS[k] for k in ("cvseednontriv", "cvpinr", "cvpine", "cvpin2",
                                  "cvphis", "cvrelinks", "cvchit", "cvccold",
                                  "cvcfin", "cvcint", "cvpinh", "cvlhok",
                                  "cvlhcold", "cvlhrep", "cvlhfail", "cvlhbrk")}
  E3 = ((1, 2), (1, 3), (1, 7), (2, 4), (3, 4), (7, 4), (4, 5), (5, 4))
  st = run_ops([("add", a, b) for a, b in E3] + [("rem", 7, 4)])
  assert st[2].pred[4] == 1 and st[2].pred[5] == 4, "escape-pin unit resolved wrongly"
  E4 = ((1, 2), (2, 3), (2, 7), (2, 8), (3, 4), (4, 7), (4, 8), (7, 3), (8, 3))
  st = run_ops([("add", a, b) for a, b in E4] + [("rem", 8, 3)])
  assert st[2].pred[3] == 2 and st[2].pred[4] == 3, "reserved-pin unit resolved wrongly"
  #E5 (round 13): a benign NON-TRIVIAL seed that BOTH pins refuse (no
  #reserved edge, only ONE escape witness 4 -- the other kept pred 3 is
  #in-core via the surviving cycle 5->3->5) but the exact certificate
  #dismisses: the two internally disjoint paths 2->3->5 and 2->4->5 survive
  #deleting (6,5), so thm:twopaths freezes the tree where every anchor-count
  #test is provably blind.
  E5 = ((1, 2), (2, 3), (2, 4), (2, 6), (3, 5), (4, 5), (6, 5), (5, 3))
  st = run_ops([("add", a, b) for a, b in E5] + [("rem", 6, 5)])
  assert st[2].pred[5] == 2 and st[2].pred[3] == 2, "two-path unit resolved wrongly"
  ud = {k: _CV_STATS[k] - u0[k] for k in u0}
  assert ud["cvseednontriv"] == 3 and ud["cvpine"] == 1 and ud["cvpinr"] == 1 \
    and ud["cvpin2"] == 0 and ud["cvpinh"] == 1 and ud["cvlhcold"] == 1 \
    and ud["cvlhok"] == 0 and ud["cvlhrep"] == 0 and ud["cvlhfail"] == 0 \
    and ud["cvlhbrk"] == 0 and ud["cvphis"] == 0 and ud["cvrelinks"] == 0 \
    and ud["cvccold"] == 0 and ud["cvchit"] == 0 and ud["cvcfin"] == 0 \
    and ud["cvcint"] == 0, \
    ("dismissal units not frozen without residue", ud)
  print("  escape-pin units: ex:incore1 (two in-core witnesses lie) and ex:incore2"
        " (one escape + one in-core lie) refused by every dismissal rung -- now"
        " EXACT family failures (cvlhfail) cross-checked against the flow -- and"
        " routed to the exact solve; reserved, two-escape, AND low-high (E5,"
        " pin-blind, one cold family build) positive units all freeze inside"
        " non-trivial cores at Phi_s == 0")
  #ROUND 14 cache units (thm:cache).  CHURN walks the full taxonomy on one
  #head: root 1, feeders 3,4,5,6 into y=9 with return edges (every pred
  #in-core, pin-blind).  Deleting (3,9) is the era's first query (COLD; the
  #flow stores the decomposed pair 1->4->9 / 1->5->9); deleting (6,9) leaves
  #the stored pair untouched, so the O(n) verification walk alone certifies
  #benign (HIT -- no flow runs at all); deleting (4,9) strikes a stored
  #penultimate (FINAL-EDGE miss), the surviving path seeds the repair, the
  #single augmentation finds no second route (feeders 3 and 6 are gone), and
  #the refusal is malign: idom(9) moves to the last feeder 5 -- the
  #necessity assert exercised on a cache-refused seed.
  _LH["off"] = True #round-14 baseline: the cache taxonomy stays pinned
  u0 = {k: _CV_STATS[k] for k in ("cvseednontriv", "cvchit", "cvccold", "cvcfin",
                                  "cvcint", "cvpin2")}
  fs = (3, 4, 5, 6)
  EC = tuple((1, f) for f in fs) + tuple((f, 9) for f in fs) + tuple((9, f) for f in fs)
  st = run_ops([("add", a, b) for a, b in EC]
               + [("rem", 3, 9), ("rem", 6, 9), ("rem", 4, 9)])
  assert st[2].pred[9] == 5, "churn unit resolved wrongly"
  ud = {k: _CV_STATS[k] - u0[k] for k in u0}
  assert ud["cvseednontriv"] == 3 and ud["cvchit"] == 1 and ud["cvccold"] == 1 \
    and ud["cvcfin"] == 1 and ud["cvcint"] == 0 and ud["cvpin2"] == 2, \
    ("churn unit taxonomy wrong", ud)
  #INTERIOR unit: the pair stored for y=5 (1->3->5 / 1->4->5, cold on
  #deleting (2,5)) is broken by a LATER deletion elsewhere -- (1,3) is
  #malign at head 3 (idom(3) moves to 5, the cold refusal) and kills the
  #stored path's first arc.  The next query at 5, deleting (6,5), strikes
  #NO stored penultimate (6 is neither 3 nor 4): lazy verification
  #discovers the stale pair (cvcint), the survivor 1->4->5 seeds the
  #repair, no second route remains, malign: idom(5) moves to 4.
  u0 = {k: _CV_STATS[k] for k in ("cvchit", "cvccold", "cvcfin", "cvcint", "cvpin2")}
  EI = ((1, 2), (2, 5), (1, 3), (3, 5), (1, 4), (4, 5), (1, 6), (6, 5),
        (5, 2), (5, 3), (5, 4), (5, 6))
  st = run_ops([("add", a, b) for a, b in EI]
               + [("rem", 5, 4), ("rem", 2, 5), ("rem", 1, 3), ("rem", 6, 5)])
  assert st[2].pred[5] == 4 and st[2].pred[3] == 5, "interior unit resolved wrongly"
  ud = {k: _CV_STATS[k] - u0[k] for k in u0}
  assert ud["cvcint"] == 1 and ud["cvccold"] == 2 and ud["cvcfin"] == 0 \
    and ud["cvchit"] == 0 and ud["cvpin2"] == 1, \
    ("interior unit taxonomy wrong", ud)
  _LH["off"] = False
  print("  cache units (thm:cache, replayed with _LH['off']): churn walks cold ->"
        " verified HIT -> final-edge miss -> malign necessity on one head; the"
        " interior unit plants a stale pair via a malign deletion elsewhere and"
        " lazy verification catches it (cvcint) -- the round-14 taxonomy stays"
        " unit-pinned behind the low-high rung")
  #ROUND 15 units (thm:break): the SAME two graphs with the low-high order
  #maintained.  Churn: deleting (3,9) cold-builds the family (benign, no
  #flow); (6,9) shrinks a bucket -- O(1) verified hit; (4,9) empties the
  #low side: the break is REPORTED at this deletion, the repair finds one
  #live supporter (two distinct sibling anchors are necessary), and the
  #refusal is exact -- the pair cache behind confirms flow < 2 and the
  #solve moves idom(9) to 5.  Interior graph: the (1,3) parent-edge
  #deletion is reported EAGERLY as a break at head 3 (parflag drops) and
  #refused O(1); the malign solve dirties the family, so the next query at
  #5 is a cold build that fails exactly -- the lazy interior class is GONE.
  u0 = {k: _CV_STATS[k] for k in ("cvseednontriv", "cvpinh", "cvpin2", "cvccold",
                                  "cvlhok", "cvlhcold", "cvlhrep", "cvlhfail",
                                  "cvlhbrk", "cvlhgiveup")}
  st = run_ops([("add", a, b) for a, b in EC]
               + [("rem", 3, 9), ("rem", 6, 9), ("rem", 4, 9)])
  assert st[2].pred[9] == 5, "lh churn unit resolved wrongly"
  ud = {k: _CV_STATS[k] - u0[k] for k in u0}
  assert ud["cvseednontriv"] == 3 and ud["cvpinh"] == 2 and ud["cvpin2"] == 0 \
    and ud["cvlhcold"] == 1 and ud["cvlhok"] == 1 and ud["cvlhbrk"] == 1 \
    and ud["cvlhfail"] == 1 and ud["cvlhrep"] == 0 and ud["cvccold"] == 1 \
    and ud["cvlhgiveup"] == 0, \
    ("lh churn unit taxonomy wrong", ud)
  u0 = {k: _CV_STATS[k] for k in u0}
  st = run_ops([("add", a, b) for a, b in EI]
               + [("rem", 5, 4), ("rem", 2, 5), ("rem", 1, 3), ("rem", 6, 5)])
  assert st[2].pred[5] == 4 and st[2].pred[3] == 5, "lh interior unit resolved wrongly"
  ud = {k: _CV_STATS[k] - u0[k] for k in u0}
  assert ud["cvpinh"] == 1 and ud["cvpin2"] == 0 and ud["cvlhcold"] == 2 \
    and ud["cvlhfail"] == 2 and ud["cvlhbrk"] == 1 and ud["cvlhrep"] == 0 \
    and ud["cvlhok"] == 0 and ud["cvccold"] == 2 and ud["cvlhgiveup"] == 0, \
    ("lh interior unit taxonomy wrong", ud)
  print("  low-high units (thm:break): churn walks cold build -> O(1) hit ->"
        " reported break -> exact refusal on one head; the round-14 interior"
        " unit now reports the parent-edge break EAGERLY at its causing"
        " deletion and cold-fails after the malign dirtying -- no lazy class")
  #DAG teardowns: Phi_s must be exactly zero (cor:certred, corrected scope)
  d0 = {k: _CV_STATS[k] for k in ("cvseednontriv", "cvphis")}
  ddel = 0
  for seed in range(41, 45):
    ops = gen_dag_teardown(1, 30, 40, seed)
    ddel += sum(1 for op, _, _ in ops if op == "rem")
    run_ops(ops)
  assert _CV_STATS["cvseednontriv"] == d0["cvseednontriv"] and _CV_STATS["cvphis"] == d0["cvphis"], \
    "Phi_s nonzero on a DAG -- corrected cor:certred refuted"
  print(f"  DAG teardowns (4 seeds, {ddel} deletions): Phi_s == 0 exactly (cor:certred, DAG scope)")
  print(f"  reducible mixed/teardown measured: {red['cvseednontriv']} of {red['cvdels']} deletions"
        f" were non-trivial seeds, Phi_s volume {red['cvphis']} -- NONZERO on reducible loops"
        f" (the round-11 scope correction), but now MALIGN-ONLY: escape pin dismissed"
        f" {red['cvpinr']} + {red['cvpine']} O(1), low-high order {red['cvpinh']} more"
        f" ({red['cvlhok']} O(1) hits / {red['cvlhcold']} cold builds /"
        f" {red['cvlhrep']} repairs of {red['cvlhbrk']} reported breaks,"
        f" {red['cvlhfast']} on the fast path), pair cache behind it {red['cvpin2']}"
        f" ({red['cvlhgiveup']} solver giveups fell through);"
        f" {red['cvlhfail']} exact family refusals")
  assert red["cvseednontriv"] > 0 and red["cvphis"] > 0, \
    "reducible workloads produced no loop seeds -- measurement vacuous"
  assert red["cvpinr"] > 0 and red["cvpine"] > 0 and red["cvpinh"] > 0, \
    "a dispatch rung never fired on reducible workloads -- coverage vacuous"
  assert red["cvlhok"] > 0 and red["cvlhcold"] > 0 and red["cvlhrep"] > 0 \
    and red["cvlhbrk"] > 0 and red["cvlhfail"] > 0, \
    "a low-high outcome never fired on reducible workloads -- coverage vacuous"
  #Theta(m^2) family (a DAG): every deletion a frozen singleton seed, O(1)
  f0 = {k: _CV_STATS[k] for k in ("cvdels", "cvfrozen", "cvrelinks", "cvphis", "cverasteps")}
  for q in (8, 12):
    run_ops(gen_phi_adversary(q))
  fd = {k: _CV_STATS[k] - f0[k] for k in f0}
  assert fd["cvfrozen"] == fd["cvdels"] and fd["cvrelinks"] == 0 \
    and fd["cvphis"] == 0 and fd["cverasteps"] == 0, ("family not O(1)-frozen", fd)
  print(f"  Theta(m^2) family q=8,12: all {fd['cvdels']} deletions frozen singleton seeds,"
        f" zero movement, Phi_s == 0 (family defeat #3, measured)")
  #REDUCIBLE Theta(m^2) family (FAMILY DEFEAT #4, round 13): every deletion
  #is a non-trivial seed that fires NEITHER pin (round 12), and through
  #round 12 it paid the philb closed form exactly -- Phi_s = Theta(m^2), the
  #residual lower bound.  The two-path certificate now dismisses EVERY
  #deletion (the two kept feeders supply two internally disjoint one-interior
  #paths root->d_k->s_i), so the residual Phi_s collapses to exactly 0 and
  #the closed form survives only as the AVOIDED volume.  ROUND 14: the cache
  #makes the certificate HIT-DOMINATED here -- per sink exactly 1 cold miss
  #and 2 final-edge misses (the schedule eventually reaches the two stored
  #feeders), every other query a verified O(1) walk -- so the remaining flow
  #volume (cvtwovol, now miss-only) drops by 4-5x from the round-13 fresh
  #recompute and its growth stays well under a q-doubling factor of 3.
  _LH["off"] = True #round-14 baseline first: the cache split stays pinned
  prev_perdel = None
  for q in (8, 16, 32):
    c0 = {k: _CV_STATS[k] for k in ("cvdels", "cvseednontriv", "cvrelinks", "cvphis",
                                    "cvpinr", "cvpine", "cvpin2", "cvtwovol",
                                    "cvchit", "cvccold", "cvcfin", "cvcint", "cvcver")}
    run_ops(gen_phi_adversary_red(q), check_every=1 if q <= 8 else 25)
    cd = {k: _CV_STATS[k] - c0[k] for k in c0}
    assert cd["cvpinr"] == 0 and cd["cvpine"] == 0, \
      ("escape pin fired on the reducible family -- pin-blindness claim broken", q, cd)
    ndel = q * (q - 2)
    n = 1 + 2 * q
    m = q + (q - 1) + q * q + 1
    exp_slice = exp_scan = 0
    for i in range(1, q + 1):
      for j in range(1, q - 1):
        exp_slice += q - i + 1
        exp_scan += (q - j) + (1 if i >= 2 else 0) + (q - i) * (q + 1)
    assert cd["cvdels"] == ndel and cd["cvseednontriv"] == ndel, (q, cd)
    assert cd["cvpin2"] == ndel, ("two-path certificate missed a family deletion", q, cd)
    assert cd["cvrelinks"] == 0, ("tree movement on the reducible family", q, cd)
    assert cd["cvphis"] == 0, ("residual Phi_s nonzero on the dismissed family", q, cd)
    assert cd["cvccold"] == q and cd["cvcfin"] == 2 * q and cd["cvcint"] == 0 \
      and cd["cvchit"] == ndel - 3 * q, \
      ("family cache split not hit-dominated", q, cd)
    perdel = (cd["cvtwovol"] + cd["cvcver"]) / float(ndel)
    print(f"  reducible family q={q} (cache): n={n} m={m} dels={ndel} residual Phi_s=0"
          f" (avoided closed-form volume {exp_slice + exp_scan}); cache: {cd['cvchit']}"
          f" hits / {cd['cvccold']} cold + {cd['cvcfin']} final-edge misses; certificate"
          f" cost {cd['cvtwovol']} miss + {cd['cvcver']} verify = {perdel:.0f}/del")
    if not prev_perdel is None:
      assert perdel < 3.0 * prev_perdel, \
        ("certificate volume superlinear in q on the family", perdel, prev_perdel)
    prev_perdel = perdel
  print("  reducible family: the round-11/12 Theta(m^2) residual lower bound stays"
        " DISMISSED ENTIRELY (family defeat #4), now hit-dominated: only 3 misses per"
        " sink pay flow volume, every other deletion is certified by the O(n) walk")
  #ROUND 15: the SAME family with the low-high order maintained: every
  #deletion dismissed by the order (one cold build per replay, ~one
  #reported break per sink column, every repair local) and the per-deletion
  #certificate volume now DECREASES in q -- the O(n)-walk hit cost of the
  #cache is replaced by O(1) bucket checks
  _LH["off"] = False
  prev_perdel = None
  for q in (8, 16, 32):
    c0 = {k: _CV_STATS[k] for k in ("cvdels", "cvseednontriv", "cvrelinks", "cvphis",
                                    "cvpinr", "cvpine", "cvpin2", "cvpinh",
                                    "cvlhok", "cvlhcold", "cvlhrep", "cvlhfast",
                                    "cvlhfail", "cvlhbrk", "cvlhgiveup", "cvlhvol",
                                    "cvtwovol", "cvcver")}
    run_ops(gen_phi_adversary_red(q), check_every=1 if q <= 8 else 25)
    cd = {k: _CV_STATS[k] - c0[k] for k in c0}
    ndel = q * (q - 2)
    assert cd["cvdels"] == ndel and cd["cvseednontriv"] == ndel, (q, cd)
    assert cd["cvpinh"] == ndel and cd["cvpin2"] == 0, \
      ("low-high order missed a family deletion", q, cd)
    assert cd["cvlhfail"] == 0 and cd["cvlhgiveup"] == 0 and cd["cvrelinks"] == 0 \
      and cd["cvphis"] == 0, ("family not dismissed cleanly by the order", q, cd)
    assert cd["cvlhcold"] == 1 and cd["cvlhrep"] == cd["cvlhbrk"], (q, cd)
    perdel = (cd["cvlhvol"] + cd["cvtwovol"] + cd["cvcver"]) / float(ndel)
    print(f"  reducible family q={q} (low-high): {cd['cvlhok']} O(1) hits /"
          f" 1 cold build / {cd['cvlhbrk']} reported breaks all repaired"
          f" ({cd['cvlhfast']} fast); maintenance cost {cd['cvlhvol']}"
          f" = {perdel:.1f}/del")
    if not prev_perdel is None:
      assert perdel < prev_perdel, \
        ("low-high per-deletion volume grew with q on the family", perdel, prev_perdel)
    prev_perdel = perdel
  print("  reducible family: with the order maintained the per-deletion certificate"
        " cost DECREASES in q -- the hit side is O(1), breaks are local repairs")
  #CHURN family (FAMILY #5, round 14): the adversary FOR the cache.  One
  #pin-blind head y behind q feeders (edges 1->f_j, f_j->y, y->f_j: every
  #pred in-core, no reserved edge), schedule deletes feeders in the exact
  #order the cache stores them -- every deletion after the first strikes a
  #stored penultimate, so every query is a HOT final-edge miss whose repair
  #re-runs the flow over the Theta(m) feeder fan: per-deletion certificate
  #volume GROWS linearly with q (asserted > 1.4x per doubling; the benign
  #verdicts themselves stay exact and Phi_s stays 0 until the final malign
  #deletion).  The cache alone therefore leaves a Theta(m^2) workload: hot-
  #miss amortization -- equivalently maintaining the certificate under
  #adversarial strikes, the low-high-order route of rem:divrepair -- is
  #exactly what still separates conj:mn from a theorem.
  _LH["off"] = True #round-14 baseline: the cache's Theta(m^2) loss, pinned
  prev_perdel = None
  for q in (8, 16, 32):
    c0 = {k: _CV_STATS[k] for k in ("cvdels", "cvseednontriv", "cvrelinks", "cvphis",
                                    "cvpinr", "cvpine", "cvpin2", "cvtwovol",
                                    "cvchit", "cvccold", "cvcfin", "cvcint", "cvcver")}
    run_ops(gen_churn(q), check_every=1 if q <= 8 else 25)
    cd = {k: _CV_STATS[k] - c0[k] for k in c0}
    ndel = q - 1
    assert cd["cvdels"] == ndel and cd["cvseednontriv"] == ndel, (q, cd)
    assert cd["cvpinr"] == 0 and cd["cvpine"] == 0, ("churn family not pin-blind", q, cd)
    assert cd["cvccold"] == 1 and cd["cvcfin"] == ndel - 1 and cd["cvchit"] == 0 \
      and cd["cvcint"] == 0, ("churn family failed to strike the cache", q, cd)
    assert cd["cvpin2"] == ndel - 1, ("churn benign count wrong", q, cd)
    perdel = (cd["cvtwovol"] + cd["cvcver"]) / float(ndel)
    print(f"  churn family q={q} (cache): {ndel} deletions, ALL certificate queries,"
          f" 0 hits -- 1 cold + {cd['cvcfin']} hot final-edge misses; certificate cost"
          f" {cd['cvtwovol'] + cd['cvcver']} = {perdel:.1f}/del (grows with q)")
    if not prev_perdel is None:
      assert perdel > 1.4 * prev_perdel, \
        ("churn per-deletion volume failed to grow -- family #5 not adversarial", perdel, prev_perdel)
    prev_perdel = perdel
  print("  churn family (cache): family #5 -- every deletion strikes a stored"
        " penultimate, the cache cannot amortize (Theta(m) hot misses x Theta(m)"
        " repair = Theta(m^2)) -- the round-14 residue, still pinned")
  #ROUND 15 HEADLINE (thm:break(v)): the SAME family, the SAME schedule,
  #with the low-high order maintained.  The head is its family's only
  #non-anchored child, so every repair is the median re-placement and every
  #break HALVES the struck side: breaks == floor(log2(q)) + 1 exactly, all
  #repairs on the fast path, total maintenance volume O(q) -- per-deletion
  #cost FLAT (non-increasing in q) where the cache paid Theta(q).  Family
  ##5 is DEFEATED; what remains of conj:mn is bounding break density under
  #multi-head interference (the family-#6 hunt in the offline harness).
  _LH["off"] = False
  #BOTH constructors (round 18): the round-15 pins verbatim under the
  #eager replay (_LH["nohalf"]), then the shipped HALF-EAGER constructor,
  #whose balanced start places the hub mid-feeders and saves exactly one
  #halving: breaks == floor(log2 q), one fewer, still all fast-path.
  prev_perdel = {True: None, False: None}
  for q in (8, 16, 32):
    for nohalf in (True, False):
      _LH["nohalf"] = nohalf
      c0 = {k: _CV_STATS[k] for k in ("cvdels", "cvseednontriv", "cvrelinks", "cvphis",
                                      "cvpinr", "cvpine", "cvpin2", "cvpinh",
                                      "cvlhok", "cvlhcold", "cvlhrep", "cvlhfast",
                                      "cvlhfail", "cvlhbrk", "cvlhgiveup", "cvlhvol",
                                      "cvtwovol", "cvcver")}
      run_ops(gen_churn(q), check_every=1 if q <= 8 else 25)
      cd = {k: _CV_STATS[k] - c0[k] for k in c0}
      ndel = q - 1
      lgq = q.bit_length() - 1 #floor(log2 q); q is a power of two here
      exp_brk = lgq + 1 if nohalf else lgq
      assert cd["cvdels"] == ndel and cd["cvseednontriv"] == ndel, (q, cd)
      assert cd["cvpinh"] == ndel - 1 and cd["cvpin2"] == 0, \
        ("low-high order missed a churn deletion", q, cd)
      assert cd["cvlhbrk"] == exp_brk, \
        ("churn breaks off -- the halving argument broke", q, nohalf, cd)
      assert cd["cvlhrep"] == cd["cvlhbrk"] - 1 and cd["cvlhfast"] == cd["cvlhrep"], \
        ("a churn repair left the fast path", q, nohalf, cd)
      assert cd["cvlhcold"] == 1 and cd["cvlhfail"] == 1 and cd["cvlhgiveup"] == 0 \
        and cd["cvlhok"] == ndel - 1 - cd["cvlhrep"] - 1, (q, nohalf, cd)
      perdel = (cd["cvlhvol"] + cd["cvtwovol"] + cd["cvcver"]) / float(ndel)
      if not nohalf:
        print(f"  churn family q={q} (low-high): {cd['cvlhok']} O(1) hits / 1 cold /"
              f" {lgq + 1} breaks == log2(q)+1 eager / {cd['cvlhbrk']} == log2(q)"
              f" half-eager, all repairs fast; total cost"
              f" {cd['cvlhvol'] + cd['cvtwovol'] + cd['cvcver']} = {perdel:.2f}/del (FLAT)")
      if not prev_perdel[nohalf] is None:
        assert perdel <= prev_perdel[nohalf], \
          ("churn per-deletion volume grew under the maintained order",
           nohalf, perdel, prev_perdel)
      prev_perdel[nohalf] = perdel
  print("  churn family (low-high): FAMILY #5 DEFEATED -- breaks halve geometrically,"
        " repair volume O(q) total, per-deletion cost flat where the cache grew"
        " linearly; the decremental low-high order is the hot-miss primitive, built")
  #ROUND 16 -- FAMILY #6, the INTERFERENCE BOMB (thm:bomblb / thm:wave).
  #Pump y behind s anchored feeders p_i (return edges y->p_i make the
  #family pin-blind, as in churn); one shared anchored child qa; j
  #dependents d_t whose ONLY sibling anchors are {y, qa}, hence pinned
  #STRICTLY BETWEEN y and qa in every valid order.  Schedule: strike
  #(p_i, y) in ascending feeder order (always the current thin side).
  #Under the ROUND-15 RULE (_LH["nocasc"] replay): no single-head move can
  #ever repair y -- y would have to cross the whole dependent block to
  #reach its supporters, invalidating it -- the greedy choose-last
  #re-solve provably re-emits y with exactly ONE high supporter, and the
  #median re-placement is vetoed by the dependents: EVERY deletion after
  #the cold build is a break repaired by a FULL RE-SOLVE.  Asserted
  #exactly: breaks == s-2 == deletions-1 at ONE head (the per-head log
  #bound of rem:interfere REFUTED for that rule), all s-3 repairs full,
  #zero fast, per-deletion volume DOUBLING with s (> 1.4x, Theta(m_h^2)
  #total).  Under the CASCADING MEDIAN (round 16, the default rule): y
  #moves to its true median unconditionally and the dependent block
  #FOLLOWS in the same direction-monotone wave (j+1 moves exactly, the
  #maximum wave).  Halving is restored OUTRIGHT -- asserted exactly:
  #breaks == log2(s)+1, every break's repair one wave, ZERO full
  #re-solves beyond them, zero cap fallbacks, per-deletion volume growth
  #< 1.4x per doubling.  FAMILY #6 DEFEATED by the round-16 rule.
  prev_perdel = None
  for s, jd in ((8, 4), (16, 8), (32, 16)):
    _LH["nocasc"] = True #round-15 rule replay: the lower-bound side
    _LH["nohalf"] = True #historical bundle: eager constructor (round 15)
    c0 = {k: _CV_STATS[k] for k in ("cvdels", "cvseednontriv", "cvpinr", "cvpine",
                                    "cvpinh", "cvpin2", "cvlhok", "cvlhcold",
                                    "cvlhrep", "cvlhfast", "cvlhfail", "cvlhbrk",
                                    "cvlhgiveup", "cvlhvol", "cvlhwave", "cvlhwmv",
                                    "cvlhcap", "cvtwovol", "cvcver")}
    run_ops(gen_bomb(s, jd), check_every=1 if s <= 8 else 25)
    cd = {k: _CV_STATS[k] - c0[k] for k in c0}
    ndel = s - 1
    assert cd["cvdels"] == ndel and cd["cvseednontriv"] == ndel, (s, cd)
    assert cd["cvpinr"] == 0 and cd["cvpine"] == 0, ("bomb not pin-blind", s, cd)
    assert cd["cvpinh"] == ndel - 1 and cd["cvpin2"] == 0, (s, cd)
    assert cd["cvlhbrk"] == s - 2 and cd["cvlhok"] == 0, \
      ("bomb under the round-15 rule must break on every deletion", s, cd)
    assert cd["cvlhrep"] == s - 3 and cd["cvlhfast"] == 0 and cd["cvlhwave"] == 0, \
      ("bomb round-15 repairs must all be full re-solves", s, cd)
    assert cd["cvlhcold"] == 1 and cd["cvlhfail"] == 1 and cd["cvlhgiveup"] == 0, (s, cd)
    nperdel = (cd["cvlhvol"] + cd["cvtwovol"] + cd["cvcver"]) / float(ndel)
    _LH["nocasc"] = False #the round-16 rule: cascading median repair
    #cascade side BOTH ways: the round-16/17 pins verbatim under the
    #eager constructor replay, then the shipped HALF-EAGER constructor
    #(round 18): the pump is placed mid-feeders, so the balanced start
    #saves exactly one halving -- breaks == floor(log2 s), one fewer,
    #and the single-move fast repair disappears (the first break
    #already carries the dependent block).
    lgs = s.bit_length() - 1 #floor(log2 s); s is a power of two here
    perdels = {}
    for nohalf in (True, False):
      _LH["nohalf"] = nohalf
      m0 = _CV_STATS["cvlhmaxw"]; _CV_STATS["cvlhmaxw"] = 0
      c0 = {k: _CV_STATS[k] for k in c0}
      run_ops(gen_bomb(s, jd), check_every=1 if s <= 8 else 25)
      cd = {k: _CV_STATS[k] - c0[k] for k in c0}
      exp_brk = lgs + 1 if nohalf else lgs
      assert cd["cvlhbrk"] == exp_brk, \
        ("bomb breaks off under the cascade -- halving broken", s, nohalf, cd)
      assert cd["cvlhrep"] == cd["cvlhbrk"] - 1 and cd["cvlhwave"] == cd["cvlhrep"], \
        ("a bomb break left the wave path", s, nohalf, cd)
      assert cd["cvlhfast"] == (1 if nohalf else 0), (s, nohalf, cd)
      assert _CV_STATS["cvlhmaxw"] == jd + 1, \
        ("bomb maximum wave != j+1 -- the dependent block did not follow", s,
         _CV_STATS["cvlhmaxw"])
      assert cd["cvlhcap"] == 0 and cd["cvlhgiveup"] == 0, (s, nohalf, cd)
      assert cd["cvlhcold"] == 1 and cd["cvlhfail"] == 1 \
        and cd["cvlhok"] == ndel - 1 - cd["cvlhrep"] - 1, (s, nohalf, cd)
      _CV_STATS["cvlhmaxw"] = max(m0, _CV_STATS["cvlhmaxw"])
      perdels[nohalf] = (cd["cvlhvol"] + cd["cvtwovol"] + cd["cvcver"]) / float(ndel)
      if not nohalf:
        print(f"  bomb family s={s} j={jd}: round-15 rule {s - 2} breaks =="
              f" every deletion, {s - 3} full re-solves, {nperdel:.1f}/del GROWING;"
              f" cascade {lgs + 1} breaks == log2(s)+1 eager /"
              f" {cd['cvlhbrk']} == log2(s) half-eager, waves of"
              f" {cd['cvlhwmv']} moves (max {jd + 1} == j+1),"
              f" {perdels[True]:.1f}/{perdels[False]:.1f}/del")
    if not prev_perdel is None:
      assert nperdel > 1.4 * prev_perdel[0], \
        ("bomb round-15 volume failed to double -- family #6 not adversarial",
         nperdel, prev_perdel)
      assert perdels[True] < 1.4 * prev_perdel[1], \
        ("bomb cascade volume grew too fast -- wave repair not logarithmic",
         perdels[True], prev_perdel)
      assert perdels[False] < 1.4 * prev_perdel[2], \
        ("bomb half-eager volume grew too fast", perdels[False], prev_perdel)
    prev_perdel = (nperdel, perdels[True], perdels[False])
  print("  bomb family (round 16): FAMILY #6 -- forced-between dependents veto"
        " every single-head repair; the round-15 rule pays one full re-solve"
        " PER DELETION (Theta(m_h^2), per-head break density Theta(m_h/log)),"
        " the cascading median carries the dependent block along in one"
        " direction-monotone wave and restores exact halving: DEFEATED")
  #ROUND 17 -- FAMILY #7, the CAROUSEL (thm:carousel / thm:esc).  The
  #minimal seven-child instance whose four mutually supporting movers
  #cycle FOREVER under the unescalated discrete median (exact rank-state
  #period 6, machine-checked offline in exact arithmetic on this exact
  #instance and starting order -- the same one the driver builds): the
  #wave placement needs BOTH halves of the round-17 rule, direction bias
  #(the opposite bias loops with period 2 on a mutual pair) and
  #ESCALATION (the carousel cycles under bias alone).  Replayed through
  #the driver under the round-16 value-midpoint rule (noesc) and the
  #shipped escalated rule; the counts are deterministic and asserted
  #exactly: one break, one completed wave of 15 moves either way (the
  #carousel separates the discrete rules; value-midpoint happens to
  #complete here, its own stressor being the converging leapfrog), with
  #the escalated run using exactly 11 escalated placements and ZERO cap
  #or float fallbacks.  ROUND 18 NOTE: this block now runs under the
  #shipped HALF-EAGER constructor with the SAME exact asserts -- every
  #carousel head has k <= 3, where the two eligibility thresholds
  #coincide, so the cold order is bit-identical (thm:halfeager's small-k
  #identity, machine-checked here in vivo; the probe also replayed all
  #four flag combinations with identical counts).
  for noesc, esc_expected in ((True, 0), (False, 11)):
    _LH["noesc"] = noesc
    c0 = {k: _CV_STATS[k] for k in ("cvdels", "cvlhcold", "cvlhrep",
                                    "cvlhbrk", "cvlhwave", "cvlhwmv",
                                    "cvlhcap", "cvlhesc", "cvlhfail",
                                    "cvlhgiveup")}
    m0 = _CV_STATS["cvlhmaxw"]; _CV_STATS["cvlhmaxw"] = 0
    run_ops(gen_carousel(), check_every=1)
    cd = {k: _CV_STATS[k] - c0[k] for k in c0}
    assert cd["cvdels"] == 3 and cd["cvlhcold"] == 1, (noesc, cd)
    assert cd["cvlhbrk"] == 1 and cd["cvlhrep"] == 1, (noesc, cd)
    assert cd["cvlhwave"] == 1 and cd["cvlhwmv"] == 15 \
      and _CV_STATS["cvlhmaxw"] == 15, \
      ("carousel wave count off", noesc, cd, _CV_STATS["cvlhmaxw"])
    assert cd["cvlhesc"] == esc_expected, \
      ("carousel escalation count off", noesc, cd)
    assert cd["cvlhcap"] == 0 and cd["cvlhfail"] == 0 \
      and cd["cvlhgiveup"] == 0, (noesc, cd)
    _CV_STATS["cvlhmaxw"] = max(m0, _CV_STATS["cvlhmaxw"])
  _LH["noesc"] = False
  print("  carousel family (round 17): FAMILY #7 -- four mutually supporting"
        " movers in a static-free cell cycle FOREVER under the unescalated"
        " discrete median (exact rank-state period 6, offline); the shipped"
        " ESCALATED rule completes the wave in 15 moves (11 escalated),"
        " zero fallbacks -- termination is thm:esc's, not the cap's")
  #ROUND 18 -- FAMILY #8, the MIRROR TOWER (thm:mirror / thm:throttle).
  #The chain family of prop:quadwave handed to the constructor itself:
  #the choose-last greedy seeds from A and emits the DESCENDING READIER
  #TOWER (every head single-high over the shared anchored floor T) --
  #the exact mirror of the proposition's adversarial order.  The strike
  #(A, c_1) removes the tower root's only high: a benign break whose
  #superlinear down-wave (217 moves at r=32, machine-pinned offline)
  #exceeds the 4k+16 = 156 cap ONE deletion after the cold build --
  #truncation at dsls = 1, refuting any Omega(k)-spacing invariant for
  #greedy-built orders.  The final deletion (B, c_r) probes the ENTRY
  #THROTTLE: the re-solved orientation is seeded from B and every
  #breaking deletion in it cuts its own second entry path, so the break
  #is EXACTLY MALIGN -- the wave is attempted and capped, the fallback
  #re-solve stalls, and the flow refusal fires (thm:throttle: one benign
  #unwind per spare entry; the tower spent its one).  Every head has
  #k <= 3, so both constructors emit the same order: asserted BOTH ways
  #with identical counts (the half-eager pass records one stall -- its
  #retry IS the eager pass on the post-strike instance).
  for nohalf in (True, False):
    _LH["nohalf"] = nohalf
    c0 = {k: _CV_STATS[k] for k in ("cvdels", "cvseednontriv", "cvlhcold",
                                    "cvlhrep", "cvlhbrk", "cvlhfail",
                                    "cvlhcap", "cvlhgov", "cvlhesc",
                                    "cvlhwave", "cvlhgiveup", "cvlhstall",
                                    "cvlhok")}
    run_ops(gen_mirror(32), check_every=1)
    cd = {k: _CV_STATS[k] - c0[k] for k in c0}
    assert cd["cvdels"] == 4 and cd["cvlhcold"] == 1, (nohalf, cd)
    assert cd["cvlhbrk"] == 2 and cd["cvlhcap"] == 2, \
      ("mirror strike must cap-truncate at dsls=1 and the throttle probe"
       " must cap out", nohalf, cd)
    assert cd["cvlhrep"] == 1 and cd["cvlhfail"] == 1, \
      ("mirror fallback re-solve / exact throttle refusal off", nohalf, cd)
    assert cd["cvlhwave"] == 0 and cd["cvlhesc"] == 83 \
      and cd["cvlhgov"] == 2 and cd["cvlhgiveup"] == 0, (nohalf, cd)
    assert cd["cvlhstall"] == (0 if nohalf else 1), (nohalf, cd)
  _LH["nohalf"] = False
  print("  mirror family (round 18): FAMILY #8 -- the constructor's own cold"
        " order is the descending readier tower, prop:quadwave's mirror: one"
        " benign strike at the root truncates at the cap ONE deletion after"
        " the cold build (both constructors, identical counts -- k <= 3);"
        " the second strike is exactly refused: the unwind consumed the"
        " tower's spare entry (thm:throttle)")
  #ROUND 18 -- FAMILY #9, the TURNSTILE (thm:turnstile / thm:halfeager).
  #The mirror tower's root backed by s = 32 anchored entries, pin-blinded
  #by return edges (without them the two-escape pin absorbs the whole
  #burn O(1) per deletion and the repair rung is never consulted --
  #measured, and worth the sentence: the dismissal ladder itself
  #mitigates naive entry burns).  Burning the root's entry arcs in
  #ascending order shows the two constructors apart: the EAGER replay
  #re-emits the root single-high on the next surviving entry after EVERY
  #truncation's re-solve, so all 32 burn deletions (plus one sacrificial
  #break) are breaks and every one is cap-truncated -- 33 truncations at
  #one deletion each, Theta(s * m_h) forced fallback volume, the family
  #behind the offline packing that exceeds m_h * n_h (F/(m_h n_h) =
  #1.03 measured at p=2, r=256, s=560).  The shipped HALF-EAGER
  #constructor places the root mid-entries and re-balances on every
  #re-solve: the burn must re-thin half the surviving entries before
  #each break -- the HALVING LAW -- and exactly ceil(log2 32) = 5
  #truncations remain, at geometrically growing spacing (17/8/4/2/1
  #deletions offline), with 6.9x less fallback volume in vivo.
  #ROUND 25: the halving law is INDEPENDENT of the substrate and of the
  #wave budget -- 33 eager truncations against exactly ceil(log2 32) = 5
  #half-eager ones, unchanged from round 18 -- but the governor cuts
  #each truncated wave far earlier, so the escalation counts fall by an
  #order of magnitude (11386 -> 1820 eager, 1725 -> 309 half-eager) and
  #the forced fallback volume with them.
  for nohalf, exp in ((True, dict(brk=33, cap=33, rep=33, ok=0, esc=1820)),
                      (False, dict(brk=5, cap=5, rep=5, ok=28, esc=309))):
    _LH["nohalf"] = nohalf
    c0 = {k: _CV_STATS[k] for k in ("cvdels", "cvseednontriv", "cvpinr",
                                    "cvpine", "cvlhcold", "cvlhrep",
                                    "cvlhbrk", "cvlhfail", "cvlhcap",
                                    "cvlhesc", "cvlhwave", "cvlhgiveup",
                                    "cvlhok", "cvlhfast")}
    run_ops(gen_turnstile(64, 32), check_every=25)
    cd = {k: _CV_STATS[k] - c0[k] for k in c0}
    assert cd["cvdels"] == 34 and cd["cvlhcold"] == 1, (nohalf, cd)
    assert cd["cvpinr"] == 0 and cd["cvpine"] == 0, \
      ("turnstile not pin-blind -- the escape pin absorbed the burn",
       nohalf, cd)
    assert cd["cvlhbrk"] == exp["brk"] and cd["cvlhcap"] == exp["cap"] \
      and cd["cvlhrep"] == exp["rep"], \
      ("turnstile truncation counts off -- eager must truncate per deletion,"
       " half-eager per halving", nohalf, cd, exp)
    assert cd["cvlhok"] == exp["ok"] and cd["cvlhesc"] == exp["esc"], \
      (nohalf, cd, exp)
    assert cd["cvlhwave"] == 0 and cd["cvlhfail"] == 0 \
      and cd["cvlhgiveup"] == 0 and cd["cvlhfast"] == 0, (nohalf, cd)
  _LH["nohalf"] = False
  print("  turnstile family (round 18): FAMILY #9 -- the fallback's own greedy"
        " re-solve re-arms the eager constructor's single-high root: 33 burn"
        " breaks = 33 cap-truncations at one deletion each (Theta(s*m_h)"
        " forced volume, outside the target O(mn) budget for that constructor);"
        " on this isolated family the HALF-EAGER constructor"
        " re-balances on every re-solve and the halving law leaves exactly"
        " ceil(log2 s) = 5 truncations at geometric spacing (6.9x less"
        " volume).  Round 48 shows that this was only a local fix: a stalled"
        " component forces the eager retry and restores the leak.")
  #ROUND 19 -- FAMILY #10, the UPDRAFT (thm:updraft / lem:languish).
  #The LOW-side mirror image of the mirror tower: the half-eager
  #threshold guarantees hi >= floor(k/2) at placement but only lo >= 1,
  #and the languish gadget makes the constructor emit a mutual tower
  #H_1..H_t with EVERY head primed at lo = 1 straight from the cold
  #build.  The strike (W, H_1) is benign and launches the ascending
  #wave -- which has EXACTLY t moves and completes far below the cap
  #(asserted: 1 wave, 32 moves, 0 escalations, 0 truncations): each
  #mover's median landing carries it into the pad block above and heals
  #its low side to >= floor((L+1)/2), of which only its <= 2 tower
  #mates can ever re-cross -- no head is ever re-hurt.  The mirror's
  #superlinearity is a DOWN-direction artifact (movers confined between
  #tower and anchored floor); up-movers escape upward and self-heal:
  #the missing low-side guarantee is NOT exploitable by the mirror
  #mechanism, and the primed tower is harmless.  Both constructors emit
  #the same order (asserted identical counts; the pin-blinding return
  #edge routes both builds through the same seeding).
  for nohalf in (True, False):
    _LH["nohalf"] = nohalf
    c0 = {k: _CV_STATS[k] for k in ("cvdels", "cvseednontriv", "cvpine",
                                    "cvpinh", "cvlhcold", "cvlhrep",
                                    "cvlhbrk", "cvlhfail", "cvlhcap",
                                    "cvlhesc", "cvlhwave", "cvlhwmv",
                                    "cvlhgiveup", "cvlhok", "cvlhfast")}
    run_ops(gen_updraft(32, 8), check_every=1)
    cd = {k: _CV_STATS[k] - c0[k] for k in c0}
    assert cd["cvdels"] == 3 and cd["cvlhcold"] == 1 \
      and cd["cvpine"] == 1 and cd["cvpinh"] == 2, (nohalf, cd)
    assert cd["cvlhbrk"] == 1 and cd["cvlhwave"] == 1 \
      and cd["cvlhwmv"] == 32 and cd["cvlhrep"] == 1, \
      ("updraft strike must complete ONE ascending wave of exactly t = 32"
       " moves (one per primed tower head)", nohalf, cd)
    assert cd["cvlhcap"] == 0 and cd["cvlhesc"] == 0 \
      and cd["cvlhfail"] == 0 and cd["cvlhgiveup"] == 0 \
      and cd["cvlhok"] == 0 and cd["cvlhfast"] == 0, \
      ("updraft wave must be linear -- no escalation, no truncation",
       nohalf, cd)
  _LH["nohalf"] = False
  print("  updraft family (round 19): FAMILY #10 -- the languish gadget primes"
        " a 32-head mutual tower at lo = 1 straight from the constructor (the"
        " low side has NO half-eager guarantee), yet the strike's ascending"
        " wave is exactly linear: 32 moves, 0 escalations, completed far below"
        " the cap -- up-movers escape into the supporter expanse and self-heal"
        " (thm:updraft); the mirror's superlinearity is a down-direction"
        " artifact, and the primed tower is harmless")
  #ROUND 19 -- FAMILY #11, the ASCENDING CHURN (thm:ignite T3).  The
  #first family to force an ASCENDING cap-truncation, found by
  #adversarial evolution over dense mutual wirings (fitness = longest
  #ascending wave / cap).  Dense leapfrog churn: movers re-pass each
  #other, so re-hurt costs (floor(live/2) crossings after every heal)
  #can be met when supporter-degree ~ dependent-degree.  The fixed
  #28-deletion schedule primes the churn for TWELVE deletions (the
  #fresh dense order's low sides are mutually thick -- the priming is
  #Theta(n_h) arc deletions), truncates ONCE (ascending, dsls = 12),
  #and the remaining sixteen deletions run the family to exhaustion
  #with NO second truncation: the ascending ignition is
  #priming-bounded and one-shot -- the low-side entry of the ignition
  #ledger, asserted exactly under both constructors.  ROUND 24: the
  #block runs under the _LH["nostatic"] replay (the round-23 rung
  #ladder verbatim): the ascending ignition was reached through the
  #giveup window (13 giveups below), and the static rung HEALS it --
  #under the shipped round-24 pipeline the same 28-deletion schedule
  #runs 8 completed waves and never truncates (the built order
  #absorbs the churn), which is the upgrade thm:mend promises; the
  #replay preserves the round-19 lower-bound event exactly as
  #_LH["nohalf"] preserves the eager constructor's.
  _LH["nostatic"] = True
  for nohalf in (True, False):
    _LH["nohalf"] = nohalf
    c0 = {k: _CV_STATS[k] for k in ("cvdels", "cvseednontriv", "cvpinr",
                                    "cvpin2", "cvpinh", "cvlhok",
                                    "cvlhcold", "cvlhrep", "cvlhfast",
                                    "cvlhbrk", "cvlhfail", "cvlhcap",
                                    "cvlhesc", "cvlhwave", "cvlhwmv",
                                    "cvlhgiveup", "cvlhstall")}
    run_ops(gen_ascchurn(), check_every=1)
    cd = {k: _CV_STATS[k] - c0[k] for k in c0}
    assert cd["cvdels"] == 28 and cd["cvseednontriv"] == 27 \
      and cd["cvlhcold"] == 1, (nohalf, cd)
    assert cd["cvlhcap"] == 1, \
      ("ascending churn must cap-truncate EXACTLY once -- the priming is"
       " spent and the ignition is one-shot", nohalf, cd)
    assert cd["cvlhbrk"] == 9 and cd["cvlhrep"] == 7 \
      and cd["cvlhwave"] == 7 and cd["cvlhwmv"] == 77 \
      and cd["cvlhfast"] == 1 and cd["cvlhesc"] == 100, (nohalf, cd)
    assert cd["cvpinr"] == 4 and cd["cvpin2"] == 13 \
      and cd["cvpinh"] == 10 and cd["cvlhok"] == 2 \
      and cd["cvlhfail"] == 0 and cd["cvlhgiveup"] == 13, (nohalf, cd)
    assert cd["cvlhstall"] == (0 if nohalf else 14), (nohalf, cd)
  _LH["nohalf"] = False
  _LH["nostatic"] = False
  assert _CV_STATS["cvlhmaxw"] >= 44, \
    "ascending churn's longest completed wave (44) missing"
  print("  ascending-churn family (round 19): FAMILY #11 -- the first"
        " ASCENDING cap-truncation ever exhibited (evolved dense mutual"
        " wiring, 14 heads): twelve priming deletions, ONE truncation, then"
        " exhaustion with no re-arm -- ascending ignitions are"
        " priming-bounded and one-shot (thm:ignite), the low-side entry of"
        " the ignition ledger (both constructors, identical counts; the"
        " round-23 rung replayed via nostatic -- under the round-24 static"
        " rung the same schedule never truncates, thm:mend's upgrade)")
  #ROUND 20 -- FAMILY #12, the HYDRA (thm:gate / thm:ledgerx).  Four fat
  #roots on a shared entry bank, multiplexed onto ONE shared thin chain
  #amplifier through the fat GATE (the chain top, k = 6).  This is the
  #family that would REALIZE thm:ignite's fat-root log-sum if anything
  #could -- and under the EAGER replay it DOES: the gate is re-emitted
  #near-single-high on every re-solve, and the 60-deletion burn yields
  #EXACTLY q * log2(s) = 16 cap-truncations, the realized log-sum that
  #would put conj:mn's O(mn) fallback budget permanently out of reach.
  #The shipped HALF-EAGER constructor re-balances the gate every epoch
  #(hi >= floor(live/2), thm:halfeager), so each truncation through it
  #consumes ~live/2 deletion-triggered root ignitions (the roots'
  #supporters are anchored statics -- every root move is an ignition of
  #its own halving-billed supply): the SAME burn yields exactly THREE
  #truncations -- one after nearly the whole 56-arc entry bank (dsls =
  #50), two from the gate's own T1 arc supply (dsls = 9, 1) -- and the
  #multiplexing hope q log2(s) is dead, INDEPENDENT of q (offline: 3
  #flat for q = 2..16 while the hope grows 10..80).  With the chain
  #ceiling (a supercap chain needs Omega(n_h^{1/3}) heads, by the
  #crossing-ledger LP) the fat log-sum is RETIRED: only O(n_h^{2/3})
  #fat roots can ever own a supercap amplifier, and F_cap = O(m_h n_h)
  #OUTRIGHT on chain-form descending amplifiers.  Every wave of the
  #block (including the 297-move truncating waves) passes the in-vivo
  #crossing-ledger verification (cvlhledg == the block's cascade count,
  #both constructors).
  #ROUND 25: the gate throttle, like the halving law, is a property of
  #the constructor and survives the governor unchanged -- 16 eager
  #truncations against 3 half-eager ones -- while the escalation counts
  #fall with the shorter truncated waves (3970 -> 744, 746 -> 156).
  for nohalf, exp in ((True, dict(brk=28, cap=16, rep=28, ok=33,
                                  esc=744, wave=12, fast=12, ledg=28)),
                      (False, dict(brk=14, cap=3, rep=14, ok=47,
                                   esc=156, wave=11, fast=11, ledg=14))):
    _LH["nohalf"] = nohalf
    c0 = {k: _CV_STATS[k] for k in ("cvdels", "cvseednontriv", "cvpinr",
                                    "cvpine", "cvpinh", "cvlhcold",
                                    "cvlhrep", "cvlhbrk", "cvlhfail",
                                    "cvlhcap", "cvlhesc", "cvlhwave",
                                    "cvlhwmv", "cvlhgiveup", "cvlhok",
                                    "cvlhfast", "cvlhstall", "cvlhledg")}
    run_ops(gen_hydra(), check_every=25)
    cd = {k: _CV_STATS[k] - c0[k] for k in c0}
    assert cd["cvdels"] == 62 and cd["cvlhcold"] == 1 \
      and cd["cvpinh"] == 62, (nohalf, cd)
    assert cd["cvpinr"] == 0 and cd["cvpine"] == 0, \
      ("hydra not pin-blind -- the escape pin absorbed the burn",
       nohalf, cd)
    assert cd["cvlhcap"] == exp["cap"], \
      ("hydra gate-throttle counts off -- eager must realize the fat"
       " log-sum q*log2(s) = 16, half-eager must throttle it to 3",
       nohalf, cd, exp)
    assert cd["cvlhbrk"] == exp["brk"] and cd["cvlhrep"] == exp["rep"] \
      and cd["cvlhok"] == exp["ok"] and cd["cvlhesc"] == exp["esc"], \
      (nohalf, cd, exp)
    assert cd["cvlhwave"] == exp["wave"] and cd["cvlhwmv"] == exp["wave"] \
      and cd["cvlhfast"] == exp["fast"], (nohalf, cd, exp)
    assert cd["cvlhledg"] == exp["ledg"], \
      ("hydra crossing-ledger coverage off -- every cascade of the block"
       " must be ledger-verified", nohalf, cd, exp)
    assert cd["cvlhfail"] == 0 and cd["cvlhgiveup"] == 0 \
      and cd["cvlhstall"] == 0, (nohalf, cd)
  _LH["nohalf"] = False
  print("  hydra family (round 20): FAMILY #12 -- four fat roots multiplexed"
        " onto one shared thin amplifier through a fat gate: the EAGER replay"
        " REALIZES the fat-root log-sum (16 = q log2 s truncations), the"
        " shipped half-eager constructor THROTTLES it to 3 (one per ~live/2"
        " root ignitions + the gate's own supply, independent of q) --"
        " thm:gate retires the log-sum, and every wave passed the in-vivo"
        " crossing-ledger verification (thm:ledgerx)")
  #ROUND 21 -- FAMILY #13, the ASCENDING STAIRCASE (thm:aslope /
  #thm:relight).  The pure thin chain in ASCENDING staircase
  #orientation: T carries the smallest label, so the anchored pop order
  #streams the chain below it and BOTH constructor thresholds emit the
  #cold order B < A < c_1 < ... < c_r < T with every head single-low on
  #its readier below -- the exact low-side mirror of thm:mirror's
  #descending readier tower, which rem:gate(ii) wrongly believed could
  #not amplify (thm:updraft's escape is the PAD geometry: interleaved
  #statics heal every landing; the pad-free staircase has none).  The
  #strike rem(A, c_1) is the first ASCENDING 1-DELETION fallback ever
  #exhibited: in exact arithmetic the leapfrog wave is EXACTLY
  #M(r) = r(r+1)/2 = 300 > cap (a cap-truncation at specification
  #level); in vivo every escalated landing subdivides the same float
  #sliver below T, so the float guard aborts the cascade at move 64
  #(c_1's 8th jump, 49 escalated placements, NO completed wave, NO cap
  #event) -- the same dsls = 1 O(m_h) fallback either way, refuting
  #the round-19 "measured Theta(n_h) ascending priming" as a law.  The
  #LATCH (thm:relight): the trigger consumed the root's only low arc,
  #so the re-solve stalls at c_1 (remcnt = 0 at its old eligibility
  #moment), falls to the complete search, and the resulting order is
  #NOT the staircase: all 23 tail deletions are O(1)-valid -- the
  #family admits no further 1-deletion break at all (offline, the
  #exhaustive per-epoch adversary confirms lifetime A = 1 through full
  #arc exhaustion).  Both constructors identical except the half-eager
  #build's single stall -- the POISONED post-strike re-solve itself
  #(round 22 pins the site: the eager retry fails silently to the same
  #complete search, so only the half-eager pass counts it).
  for nohalf in (True, False):
    _LH["nohalf"] = nohalf
    c0 = {k: _CV_STATS[k] for k in ("cvdels", "cvseednontriv", "cvpinr",
                                    "cvpine", "cvpinh", "cvlhok",
                                    "cvlhcold", "cvlhrep", "cvlhfast",
                                    "cvlhbrk", "cvlhfail", "cvlhcap",
                                    "cvlhgov", "cvlhesc", "cvlhwave",
                                    "cvlhwmv", "cvlhgiveup", "cvlhstall")}
    run_ops(gen_aturn(), check_every=1)
    cd = {k: _CV_STATS[k] - c0[k] for k in c0}
    assert cd["cvdels"] == 26 and cd["cvseednontriv"] == 25 \
      and cd["cvpinh"] == 25 and cd["cvpinr"] == 0 \
      and cd["cvpine"] == 0 and cd["cvlhcold"] == 1, (nohalf, cd)
    assert cd["cvlhbrk"] == 1 and cd["cvlhrep"] == 1 \
      and cd["cvlhesc"] == 42 and cd["cvlhcap"] == 1 \
      and cd["cvlhgov"] == 1 \
      and cd["cvlhwave"] == 0 and cd["cvlhwmv"] == 0 \
      and cd["cvlhfast"] == 0, \
      ("ascending staircase must fall back at dsls = 1 -- ROUND 25: on"
       " the exact substrate this is a REAL budget truncation (the"
       " governor), not the float guard: the spec-level ascending"
       " cap-truncation of round 21 is finally realized in vivo",
       nohalf, cd)
    assert cd["cvlhok"] == 23, \
      ("the relight latch failed -- the re-solved family must admit no"
       " further 1-deletion break (all tail deletions O(1)-valid)",
       nohalf, cd)
    assert cd["cvlhfail"] == 0 and cd["cvlhgiveup"] == 0, (nohalf, cd)
    assert cd["cvlhstall"] == (0 if nohalf else 1), (nohalf, cd)
  _LH["nohalf"] = False
  print("  ascending-staircase family (round 21): FAMILY #13 -- the pure thin"
        " chain in ascending staircase orientation (label-reachable cold,"
        " both constructors): the strike is the first ASCENDING 1-deletion"
        " fallback ever (spec-level wave EXACTLY r(r+1)/2 = 300 > cap; from"
        " round 25 the exact substrate realizes it IN VIVO as a real"
        " budget truncation, where the float guard used to abort it),"
        " refuting the"
        " round-19 eta-as-priming-law -- and the relight latch holds: the"
        " re-solve self-poisons the staircase, no second 1-deletion break"
        " exists, lifetime A = 1 (thm:aslope + thm:relight)")
  #ROUND 22 -- FAMILY #14, the PHOENIX (thm:quench).  A FAT ascending
  #root b0 under a mutually-chained staircase: cold order z01 < V < b0
  #< c_1 < ... < c_K < U < T with b0 single-low on the anchored
  #terminal and the entry c_1 single-low on b0 (the half-eager stream
  #buries b0 one dup deep under the fillers, so it pops right after
  #the entry).  At FULL supply the strike wave is LINEAR (M = 2k - 3
  #exactly, churn-subcritical -- a fat root has no u_j = 1 engine), so
  #the script first plays the REDUCTION BURN (12 quiet deletions of
  #b0's top high arcs, k_live = 4), then the STRIKE rem(z01, b0): the
  #k_live = 3 engine drives the quadratic leapfrog -- the first FAT
  #ascending root service ever -- which the float guard aborts after
  #58 escalated placements (spec level: cap-truncation), one O(m_h)
  #fallback.  The re-solve POISONS b0 (remcnt = 0 at its old
  #surfacing): the half-eager pass stalls ONCE (the strike op itself),
  #the eager retry fails silently, and the complete search emits the
  #chain REVERSED with the pad anchors grounded at the BOTTOM -- every
  #interior holds an anchored low (thm:span(ii) FLIP IMMUNITY), b0
  #re-emerges with TWO lows, and neither the follow-up strike
  #rem(c_1, b0) nor the full tail breaks anything: R(b0) = 1, exactly
  #the quench recurrence's poison branch.  EAGER CONTROL: under the
  #eager threshold the cold build never needs the pad anchors early,
  #they land BELOW the entry, and the family is inert (the one wave is
  #a single-move tail repair) -- the constructor-threshold inversion
  #of round 18, asserted per-constructor like the hydra.
  for nohalf in (True, False):
    _LH["nohalf"] = nohalf
    c0 = {k: _CV_STATS[k] for k in ("cvdels", "cvseednontriv", "cvpinr",
                                    "cvpine", "cvpinh", "cvlhok",
                                    "cvlhcold", "cvlhrep", "cvlhfast",
                                    "cvlhbrk", "cvlhfail", "cvlhcap",
                                    "cvlhgov", "cvlhesc", "cvlhwave",
                                    "cvlhwmv", "cvlhgiveup", "cvlhstall")}
    run_ops(gen_phoenix(), check_every=1)
    cd = {k: _CV_STATS[k] - c0[k] for k in c0}
    assert cd["cvdels"] == 30 and cd["cvseednontriv"] == 29 \
      and cd["cvpinh"] == 29 and cd["cvpinr"] == 0 \
      and cd["cvpine"] == 0 and cd["cvlhcold"] == 1, (nohalf, cd)
    assert cd["cvlhok"] == 27 and cd["cvlhbrk"] == 1 \
      and cd["cvlhrep"] == 1 \
      and cd["cvlhfail"] == 0 and cd["cvlhgiveup"] == 0, (nohalf, cd)
    if nohalf:
      assert cd["cvlhwave"] == 1 and cd["cvlhwmv"] == 1 \
        and cd["cvlhfast"] == 1 and cd["cvlhesc"] == 0 \
        and cd["cvlhcap"] == 0 and cd["cvlhstall"] == 0, \
        ("eager control must be inert (pads land below the entry;"
         " one single-move tail repair)", nohalf, cd)
    else:
      assert cd["cvlhwave"] == 0 and cd["cvlhwmv"] == 0 \
        and cd["cvlhfast"] == 0 and cd["cvlhesc"] == 35 \
        and cd["cvlhcap"] == 1 and cd["cvlhgov"] == 1 \
        and cd["cvlhstall"] == 1, \
        ("the phoenix must serve exactly once under half-eager: ROUND"
         " 25 -- on the exact substrate the reduced-engine strike is"
         " truncated by the GOVERNOR after 35 escalations (round 22's"
         " float abort was the substrate, not the algorithm) and the"
         " poisoned re-solve stalls once into the flip-immune"
         " complete-search order", nohalf, cd)
  _LH["nohalf"] = False
  print("  phoenix family (round 22): FAMILY #14 -- the first FAT ascending"
        " root service ever: full-supply waves are LINEAR (2k - 3,"
        " subcritical -- no u_j = 1 engine), the reduction burn + strike"
        " ignites the k_live = 3 engine for ONE metered fallback (round"
        " 25: the governor, not the float guard), and"
        " the quench holds -- the poisoned re-solve stalls once into the"
        " flip-immune complete-search order (every interior pad-grounded,"
        " thm:span(ii)) and nothing breaks again: R = 1 vs the proven"
        " bound 2 log2 k + 2 (thm:quench); eager control inert, asserted"
        " per-constructor")
  #ROUND 23 -- FAMILY #16, the LEAN MIRROR (thm:fatmirror(v), the
  #route latch), REALIZED IN VIVO BY ROUND 24.  The pad-sparse cyclic
  #fat band: offline the bt-built core cap-truncates THREE times (dsls
  #5/1/1) and then refuses 263 strikes straight to arc exhaustion
  #(A = 3 flat, the latch -- thm:latch).  Round 23 could only confine
  #it in vivo (the deadlocked core exhausted the bounded search and
  #fell to the certificate path).  The round-24 stream instead BUILDS
  #the family (the mutual core stalls BOTH greedy thresholds; this
  #particular input squeaks under the bounded search's budget, with
  #the static rung standing behind it -- family #17 exercises the rung
  #itself) and then enacts the STRIP on the maintained order: the
  #pad-head y_2's out-arc fan is deleted arc by arc, and the fan's
  #last arc ignites the first IN-VIVO FAT CAP-TRUNCATION ever -- a
  #truncating descending fat wave of 131 escalated placements,
  #crossing-ledgered, freeze/rank-verified, wave-bill-verified
  #(capped term).  The truncated wave's re-solve is then FLOW-KNIFED
  #in vivo: the strip consumed the family's structure, the flat
  #problem is exactly refused (cvlhfail, cross-checked by the pair
  #cache's 393-arc flow), and the movement is paid malign -- the
  #route latch and the knife, both live.  Both constructors identical
  #except the half-eager pass's 2 deadlock stalls.
  for nohalf in (True, False):
    _LH["nohalf"] = nohalf
    c0 = {k: _CV_STATS[k] for k in ("cvdels", "cvseednontriv", "cvpinr",
                                    "cvpine", "cvpin2", "cvpinh",
                                    "cvlhok", "cvlhcold", "cvlhrep",
                                    "cvlhstat", "cvlhfast", "cvlhbrk",
                                    "cvlhfail", "cvlhcap", "cvlhgov",
                                    "cvlhesc",
                                    "cvlhwave", "cvlhwmv", "cvlhgiveup",
                                    "cvlhstall", "cvlhledg", "cvtwovol",
                                    "cvccold")}
    run_ops(gen_leanmirror(), check_every=1)
    cd = {k: _CV_STATS[k] - c0[k] for k in c0}
    assert cd["cvdels"] == 18 and cd["cvseednontriv"] == 18       and cd["cvpine"] == 1 and cd["cvpin2"] == 0       and cd["cvpinh"] == 16 and cd["cvpinr"] == 0, (nohalf, cd)
    assert cd["cvlhcold"] == 1 and cd["cvlhgiveup"] == 0,       ("the fat core must build -- the round-23 giveup class is empty"
       " (thm:mend)", nohalf, cd)
    assert cd["cvlhcap"] == 1 and cd["cvlhesc"] == 13 \
      and cd["cvlhgov"] == 1 \
      and cd["cvlhwave"] == 0 and cd["cvlhwmv"] == 0 \
      and cd["cvlhledg"] == 1, \
      ("the strip fan must ignite the IN-VIVO fat truncation: one"
       " truncating ledgered descending fat wave -- ROUND 25: the"
       " GOVERNOR cuts it after 13 escalated placements, because a fat"
       " band's every move crosses ~d dependents and the volume budget"
       " sees that where a move budget could not", nohalf, cd)
    assert cd["cvlhfail"] == 1 and cd["cvtwovol"] == 393       and cd["cvccold"] == 1,       ("the truncated wave's re-solve must be FLOW-KNIFED in vivo:"
       " exact family refusal, pair-cache cross-check", nohalf, cd)
    assert cd["cvlhbrk"] == 1 and cd["cvlhrep"] == 0       and cd["cvlhok"] == 15 and cd["cvlhfast"] == 0, (nohalf, cd)
    assert cd["cvlhstall"] == (0 if nohalf else 2),       ("the mutual fat core must deadlock the half-eager greedy on"
       " every build attempt (2 stalls) and never the eager pass",
       nohalf, cd)
  _LH["nohalf"] = False
  print("  lean-mirror family (rounds 23+24): FAMILY #16 -- the pad-sparse"
        " fat band: offline (exact arithmetic) THREE cap-truncations at"
        " dsls 5/1/1, then 263 straight flow refusals to arc exhaustion"
        " (A = 3 flat: the ROUTE LATCH, thm:latch); in vivo the round-24"
        " strip stream deletes the pad-head's out-arc fan and ignites the"
        " first IN-VIVO fat truncation ever (round 25: the governor cuts"
        " it at 13 escalated placements -- a fat band's every move crosses"
        " ~d dependents, which a move budget cannot see; ledgered +"
        " freeze/rank verified), whose"
        " re-solve the flow knife exactly refuses (393-arc pair-cache"
        " cross-check) -- the latch and the knife live, both constructors)")
  #ROUND 24 -- FAMILY #17, the MISS BOMB (thm:mend, the static rung).
  #The cyclic mutual band 24x8 with two pads under the 148-deletion
  #pair-strike stream.  Under the round-23 pipeline this family NEVER
  #builds (deadlocked greedy + exhausted bounded search = 132 giveups)
  #and the stream drives the pair-cache/flow path to 19,121 miss-only
  #flow arcs = 3.45x the m_h n_h budget -- thm:philb's wall through
  #the giveup class.  Under the static rung the same stream is ONE
  #cold build (the GT low-high construction orders the deadlocked
  #core), 107 O(1) hits + 132 low-high certificates + 14 escape pins,
  #24 eagerly reported breaks repaired by 24 completed waves (163
  #moves, every one crossing-ledger + freeze/rank + wave-bill
  #verified), ZERO giveups, ZERO cap/float events, ZERO pair-cache
  #activity, ZERO miss-only flow.  Both constructors identical except
  #the half-eager pass's single deadlock stall.
  for nohalf in (True, False):
    _LH["nohalf"] = nohalf
    c0 = {k: _CV_STATS[k] for k in ("cvdels", "cvseednontriv", "cvpinr",
                                    "cvpine", "cvpin2", "cvpinh",
                                    "cvlhok", "cvlhcold", "cvlhrep",
                                    "cvlhstat", "cvlhfast", "cvlhbrk",
                                    "cvlhfail", "cvlhcap", "cvlhesc",
                                    "cvlhwave", "cvlhwmv", "cvlhgiveup",
                                    "cvlhstall", "cvlhledg", "cvtwovol",
                                    "cvccold", "cvcfin", "cvcint",
                                    "cvchit")}
    run_ops(gen_missbomb(), check_every=4)
    cd = {k: _CV_STATS[k] - c0[k] for k in c0}
    assert cd["cvdels"] == 148 and cd["cvseednontriv"] == 146 \
      and cd["cvpine"] == 14 and cd["cvpinh"] == 132 \
      and cd["cvpin2"] == 0 and cd["cvpinr"] == 0, (nohalf, cd)
    assert cd["cvlhcold"] == 1 and cd["cvlhstat"] == 1, \
      ("the miss bomb's deadlocked core must build ONCE via the static"
       " rung (thm:mend)", nohalf, cd)
    assert cd["cvlhok"] == 107 and cd["cvlhrep"] == 24 \
      and cd["cvlhbrk"] == 24 and cd["cvlhwave"] == 24 \
      and cd["cvlhwmv"] == 163 and cd["cvlhfast"] == 12 \
      and cd["cvlhesc"] == 62 and cd["cvlhledg"] == 24, (nohalf, cd)
    assert cd["cvlhgiveup"] == 0 and cd["cvlhcap"] == 0 \
      and cd["cvlhfail"] == 0, \
      ("the giveup class must be EMPTY under the static rung", nohalf, cd)
    assert cd["cvtwovol"] == 0 and cd["cvccold"] == 0 \
      and cd["cvcfin"] == 0 and cd["cvcint"] == 0 \
      and cd["cvchit"] == 0, \
      ("the miss bomb must never reach the pair cache: 19,121 residual"
       " flow arcs (3.45x budget) under the round-23 pipeline, ZERO"
       " under the static rung (thm:mend)", nohalf, cd)
    assert cd["cvlhstall"] == (0 if nohalf else 1), (nohalf, cd)
  _LH["nohalf"] = False
  print("  miss-bomb family (round 24): FAMILY #17 -- the deadlocked mutual"
        " band under the 148-deletion pair-strike stream: the round-23"
        " giveup path pays 19,121 miss-only flow arcs (3.45x the m_h n_h"
        " budget, Theta(m_h^2) scaling -- thm:philb's wall through the"
        " cache), the round-24 STATIC RUNG (Georgiadis--Tarjan low-high"
        " construction) builds the core once and answers everything at"
        " O(1): zero giveups, zero pair-cache activity, zero miss flow"
        " (thm:mend -- the dismissal side closes at O(mn))")
  #ROUND 25 -- FAMILY #18, the PACKING (the referee's adversary; the
  #refutation of the round-24 wave-bill law and the certificate of the
  #governor).  q ascending staircases of chain length L in ONE family,
  #one strike per block.  At L = 10 the four waves complete and bill
  #EXACTLY q L(L-1)/2 = 180 moves (and q (L-1)^2 = 324 crossings); at
  #L = 16 the first block's wave alone would bill 120 moves and 225
  #crossings against a family budget of 32 n_h + 512, and the GOVERNOR
  #truncates it -- the same one-deletion fallback the thin adversaries
  #pay, now enforced by the wave's own cost model.  The closed form is
  #then arithmetic: at q = L = 789 the packing bills 245,273,274 moves
  #against a round-24 allowance of 245,073,941, and the gap widens as
  #n_h^{3/2} / (n_h log n_h) -- asserted below so the refutation is
  #machine-checked, not narrated.  Both constructors emit the same
  #blocks (k <= 3 throughout), so both are asserted identically.
  for nohalf in (True, False):
    _LH["nohalf"] = nohalf
    c0 = {k: _CV_STATS[k] for k in ("cvdels", "cvlhcold", "cvlhrep",
                                    "cvlhbrk", "cvlhcap", "cvlhgov",
                                    "cvlhwave", "cvlhwmv", "cvlhok",
                                    "cvlhfail", "cvlhgiveup", "cvlhledg")}
    run_ops(gen_packed_aturn(4, 10), check_every=1)
    cd = {k: _CV_STATS[k] - c0[k] for k in c0}
    assert cd["cvdels"] == 6 and cd["cvlhcold"] == 1 \
      and cd["cvlhbrk"] == 4 and cd["cvlhrep"] == 4, (nohalf, cd)
    assert cd["cvlhwave"] == 4 and cd["cvlhwmv"] == 4 * (10 * 9 // 2) \
      and cd["cvlhcap"] == 0 and cd["cvlhledg"] == 4, \
      ("the packed staircases must run q INDEPENDENT completed waves"
       " billing exactly q L(L-1)/2 moves", nohalf, cd)
    c0 = {k: _CV_STATS[k] for k in c0}
    run_ops(gen_packed_aturn(4, 16), check_every=1)
    cd = {k: _CV_STATS[k] - c0[k] for k in c0}
    assert cd["cvlhcap"] == 1 and cd["cvlhgov"] == 1 \
      and cd["cvlhwave"] == 0 and cd["cvlhok"] == 4, \
      ("at L = 16 the packed wave exceeds its volume budget and the"
       " GOVERNOR must truncate it -- one fallback, and the surviving"
       " blocks' strikes are O(1)-valid against the re-solve",
       nohalf, cd)
    assert cd["cvlhfail"] == 0 and cd["cvlhgiveup"] == 0, (nohalf, cd)
  _LH["nohalf"] = False
  Q = LL = 789                       #the closed form, at referee scale
  nh = Q * (LL + 3)
  Mq = Q * LL * (LL - 1) // 2
  allow24 = (3 + 2 * nh.bit_length() + 6) \
      * (3 * (Q + 2) + (4 * nh + 16) * 2)
  assert Mq == 245273274 and allow24 == 245073941 and Mq > allow24, \
    ("the round-24 wave-bill law must be REFUTED by the pinned closed"
     " form", Mq, allow24)
  print("  packed-staircase family (round 25): FAMILY #18 -- the referee's"
        " adversary: q vertex-disjoint ascending staircases in ONE family"
        " bill EXACTLY q L(L-1)/2 moves and q (L-1)^2 crossings from q + 2"
        " deletions with Delta_k = 3 (measured 180 moves at q=4, L=10),"
        " so the lifetime bill grows as n_h^{3/2} against the round-24"
        " allowance's n_h log n_h -- the WAVE-BILL LAW IS REFUTED (789"
        " blocks of 789: 245,273,274 > 245,073,941, asserted on the"
        " closed form).  Under the GOVERNOR the same packing is metered:"
        " at L = 16 the wave is truncated at its volume budget, so the"
        " bill is O(n_h) per deletion for every q and L (thm:govern) --"
        " the law is replaced by a property of the loop")
  #ROUND 26 -- FAMILY #19, the ASCENDING TURNSTILE (the attack on the
  #count).  See gen_aturnstile: the low-side re-arm reservoir is the
  #emptying side itself, so it is consumed rather than re-used.  Both
  #constructors, both sizes: EXACTLY ONE truncation, on the last burn.
  for nohalf in (True, False):
    _LH["nohalf"] = nohalf
    for (s, r) in ((8, 16), (32, 32)):
      c0 = {k: _CV_STATS[k] for k in ("cvdels", "cvlhcold", "cvlhcap",
                                      "cvlhgov", "cvlhok", "cvlhbrk",
                                      "cvlhwave", "cvlhgiveup")}
      run_ops(gen_aturnstile(s, r), check_every=4)
      cd = {k: _CV_STATS[k] - c0[k] for k in c0}
      assert cd["cvdels"] == s + 2 and cd["cvlhcold"] == 1, (nohalf, cd)
      assert cd["cvlhcap"] == 1 and cd["cvlhgov"] == 1 \
        and cd["cvlhbrk"] == 1, \
        ("the low-side reservoir must be CONSUMED, not re-used: s"
         " entries buy exactly ONE truncation, on the last burn --"
         " the ascending turnstile does not re-arm", nohalf, s, r, cd)
      assert cd["cvlhok"] == s and cd["cvlhgiveup"] == 0, \
        ("every burn before the last must be an O(1) hit (s - 1 burns"
         " plus the surviving sacrificial)", nohalf, cd)
  _LH["nohalf"] = False
  print("  ascending-turnstile family (round 26): FAMILY #19 -- the attack"
        " on the truncation COUNT, refuted: the round-18 turnstile's"
        " re-arm cannot be run on the low side, because the constructor"
        " must place every entry that could serve as a future single-low"
        " BELOW the head, so the reservoir IS the emptying side; s"
        " entries buy lo = s and exactly ONE truncation (s - 1 O(1)"
        " hits), at both sizes and both constructors -- the mechanism"
        " behind the round-21/22 relight latch, now pinned")
  print(f"  dismissal ladder overall: {_CV_STATS['cvpinr']} reserved + {_CV_STATS['cvpine']}"
        f" two-escape O(1) + {_CV_STATS['cvpinh']} low-high + {_CV_STATS['cvpin2']}"
        f" two-path certificates among"
        f" {_CV_STATS['cvseednontriv']} non-trivial seeds ({_CV_STATS['cvpinq']} pin queries);"
        f" residual Phi_s {_CV_STATS['cvphis']} is MALIGN-ONLY (idom(y) moved on every"
        f" solve, asserted)")
  print(f"  low-high order overall (thm:break): {_CV_STATS['cvlhok']} O(1) hits /"
        f" {_CV_STATS['cvlhcold']} cold builds / {_CV_STATS['cvlhrep']} repairs"
        f" ({_CV_STATS['cvlhfast']} single-move) of {_CV_STATS['cvlhbrk']} eagerly"
        f" reported breaks / {_CV_STATS['cvlhfail']} EXACT family refusals (each"
        f" cross-checked flow < 2) / {_CV_STATS['cvlhstat']} STATIC-RUNG"
        f" builds (thm:mend, round 24: the GT low-high construction on"
        f" families the greedy deadlocks on and the bounded search misses)"
        f" / {_CV_STATS['cvlhgiveup']} solver giveups"
        f" (sound fall-through; ZERO under the static rung unless the flat"
        f" problem is genuinely unsolvable); maintenance volume {_CV_STATS['cvlhvol']};"
        f" half-eager constructor stalls retried eager {_CV_STATS['cvlhstall']}"
        f" (thm:halfeager, round 18)")
  print(f"  cascading median repair overall (thm:wave + thm:esc, rounds 16-17):"
        f" {_CV_STATS['cvlhwave']} completed waves, {_CV_STATS['cvlhwmv']} wave"
        f" moves ({_CV_STATS['cvlhesc']} escalated placements), longest wave"
        f" {_CV_STATS['cvlhmaxw']},"
        f" {_CV_STATS['cvlhcap']} wave fallbacks to the full re-solve"
        f" ({_CV_STATS['cvlhgov']} by the round-25 VOLUME GOVERNOR,"
        f" {_CV_STATS['cvlhstruc']} structural, the rest by the move cap;"
        f" sound; includes the round-18 mirror/turnstile families'"
        f" truncations, the round-19 ascending-churn family's single"
        f" ascending truncation per replay, the round-20 hydra's 16 eager"
        f" vs 3 half-eager gate-throttled truncations, the round-21"
        f" ascending staircase's and round-22 phoenix's dsls = 1 services"
        f" -- REAL budget truncations from round 25 on, where the float"
        f" substrate used to abort them silently and bill nothing -- and"
        f" the round-25 packing's metered wave, all asserted exactly);"
        f" crossing ledger (thm:ledgerx, round 20): {_CV_STATS['cvlhledg']}"
        f" waves verified move-exactly (identity + landing law + attribution"
        f" + churn-mass certificate, truncating waves included)")
  #ROUND 27 -- THE BREAK LEDGER.  Every wave, hence every truncation,
  #is triggered by exactly ONE deletion-break, so the count A_h that
  #carries conj:mn is bounded by the number of deletion-breaks.  Those
  #split three ways, and only the first is charged:
  #  HALVING-CHARGED: the emptied side stood at >= ceil((k-1)/2) at the
  #    head's last repair, so the break consumed that many of the HEAD'S
  #    OWN arcs; arcs die once, so a head admits <= log2(k_c) + O(1)
  #    such breaks in its whole lifetime, and they total
  #    O(n_h log(2 + m_h/n_h)) per family -- provable, no hypothesis.
  #  CROSSING-ASSISTED: the head received a crossing since its last
  #    repair.  Crossings move a supporter from one side to the other
  #    and consume NO arc, so the halving charge does not apply.
  #  FRAGILE: pure, but the emptied side stood below half at the last
  #    repair -- a post-rebuild LOW side (the constructor guarantees
  #    hi >= ceil((k-1)/2) but only lo >= 1) or the far side of an
  #    escalated landing (u_j is large on the side it refills, so the
  #    other side can be left at 1).
  #The two uncharged classes are EXACTLY what stands between the
  #measured truncation count and A_h = O(n_h log n_h), hence between
  #this pipeline and an unconditional O(mn log n) at linear space.
  assert _CV_STATS["cvlhpurebrk"] + _CV_STATS["cvlhxassist"] \
    + _CV_STATS["cvlhfragbrk"] + _CV_STATS["cvlhancbrk"] \
    == _CV_STATS["cvlhbrk"], \
    ("the break ledger must partition every eagerly reported break",
     _CV_STATS["cvlhpurebrk"], _CV_STATS["cvlhxassist"],
     _CV_STATS["cvlhfragbrk"], _CV_STATS["cvlhancbrk"],
     _CV_STATS["cvlhbrk"])
  print(f"  break ledger (round 28): {_CV_STATS['cvlhbrk']} deletion-breaks"
        f" = {_CV_STATS['cvlhpurebrk']} HALVING-CHARGED (emptied side stood"
        f" >= ceil((k0-1)/2) at the head's last repair, k0 its degree THEN,"
        f" so the break drove that degree to floor((k0+1)/2): a constant-"
        f"factor contraction, hence O(log k) per head per lifetime and"
        f" O(n_h log(2+m_h/n_h)) per family -- provable)"
        f" + {_CV_STATS['cvlhancbrk']} ANCHOR-LOSS (the deleted arc was the"
        f" head's PARENT edge; deletions never restore it, so this befalls"
        f" a head AT MOST ONCE ever -- <= n_h per family, provable with no"
        f" hypothesis at all)"
        f" + {_CV_STATS['cvlhxassist']} CROSSING-ASSISTED (a crossing"
        f" thinned the side, consuming no arc)"
        f" + {_CV_STATS['cvlhfragbrk']} FRAGILE (the residue: the head's own"
        f" arc, but the emptied side stood below half at its last repair);"
        f" every wave and every truncation is triggered by exactly one of"
        f" these, so the last two classes are precisely what separates the"
        f" measured truncation count from A_h = O(n_h log n_h)")
  assert _CV_STATS["cvlhtr1"] + _CV_STATS["cvlhtr2"] + _CV_STATS["cvlhtrn"] \
    == _CV_STATS["cvlhcap"], \
    ("every truncation must be binned by its trigger's break index",
     _CV_STATS["cvlhtr1"], _CV_STATS["cvlhtr2"], _CV_STATS["cvlhtrn"],
     _CV_STATS["cvlhcap"])
  print(f"  truncation index (round 28): {_CV_STATS['cvlhcap']} truncations"
        f" = {_CV_STATS['cvlhtr1']} on the trigger head's FIRST lifetime"
        f" break + {_CV_STATS['cvlhtr2']} on its second"
        f" + {_CV_STATS['cvlhtrn']} on a later one (deepest index"
        f" {_CV_STATS['cvlhtrmx']}); a head's breaks are capped at"
        f" log2(k) by the halving law, so confining TRUNCATIONS to O(1)"
        f" of them per head would give A_h = O(n_h) with no log --"
        f" the historical sufficient count condition")
  assert _CV_STATS["cvlhtrh"] + _CV_STATS["cvlhtrx"] + _CV_STATS["cvlhtrf"] \
    + _CV_STATS["cvlhtra"] == _CV_STATS["cvlhcap"], \
    ("every truncation must be binned by its trigger's break class",
     _CV_STATS["cvlhtrh"], _CV_STATS["cvlhtrx"], _CV_STATS["cvlhtrf"],
     _CV_STATS["cvlhtra"], _CV_STATS["cvlhcap"])
  print(f"  truncation by trigger class (round 28):"
        f" {_CV_STATS['cvlhtrh']} seeded by a HALVING-CHARGED break,"
        f" {_CV_STATS['cvlhtra']} by an ANCHOR-LOSS one,"
        f" {_CV_STATS['cvlhtrx']} by a CROSSING-ASSISTED one,"
        f" {_CV_STATS['cvlhtrf']} by a FRAGILE one -- the first two"
        f" classes are bounded per head (O(log k) and 1 respectively),"
        f" so a deep truncation index is reachable ONLY through the"
        f" other two")
  print(f"  self-funding test (round 28): {_CV_STATS['cvlhcap']} truncations"
        f" bill {_CV_STATS['cvlhdebt']} (one O(m_h) re-solve each) against"
        f" {_CV_STATS['cvlhcred']} of arc credit (the trigger head's own"
        f" arcs spent since its last repair, times n_h -- a GLOBAL charge:"
        f" arcs die once, so the credit drawn over a family's whole"
        f" lifetime cannot exceed m_h n_h);"
        f" {_CV_STATS['cvlhthin']} were seeded by a THIN head (<= 3 live"
        f" arcs at its last repair, so at most 3 further breaks EVER --"
        f" <= 3 n_h per family with NO hypothesis, the halving law not"
        f" merely unneeded but inapplicable), leaving"
        f" {_CV_STATS['cvlhpoor']} FAT triggers that do not pay for"
        f" themselves (a retired intermediate accounting route)")
  assert _CV_STATS["cvlhfg0"] + _CV_STATS["cvlhfg1"] + _CV_STATS["cvlhfg2"] \
    == _CV_STATS["cvlhfragbrk"], \
    ("every fragile break must be attributed to the state that made it",
     _CV_STATS["cvlhfg0"], _CV_STATS["cvlhfg1"], _CV_STATS["cvlhfg2"],
     _CV_STATS["cvlhfragbrk"])
  print(f"  fragility, attributed (round 28): {_CV_STATS['cvlhfragbrk']}"
        f" fragile breaks = {_CV_STATS['cvlhfg0']} from the COLD"
        f" CONSTRUCTOR's order + {_CV_STATS['cvlhfg1']} from a plain"
        f" median landing + {_CV_STATS['cvlhfg2']} from an ESCALATED"
        f" landing (u_j -> k-1 refills the emptied side and so strands"
        f" the FAR side at 1); {_CV_STATS['cvlhfganc']} of the"
        f" constructor's share are heads it placed ANCHORED that outlived"
        f" the anchor and later broke on an arc of their own -- the break"
        f" AT the anchor's death is the provable ANCHOR-LOSS class above,"
        f" not part of this residue.  Two designed repairs were built and"
        f" BOTH measured inert, and are retained as flags for the record:"
        f" _LH['bal'], a balanced two-sided constructor threshold (the"
        f" half-eager greedy stalls on 22 of 25 fat instances, so the"
        f" order in force usually comes from the eager retry, the bounded"
        f" search or the static rung, none of which the threshold"
        f" governs); and _LH['recen'], re-centring a head when it loses"
        f" its anchor (it fires, but almost every anchor-loss head breaks"
        f" AT that instant, leaving nothing to re-centre)")
  print(f"  is fragility self-sustaining? (round 28): the deepest fragile"
        f" count borne by any single head is {_CV_STATS['cvlhfgmax']},"
        f" and {_CV_STATS['cvlhfgrep']} of the"
        f" {_CV_STATS['cvlhfragbrk']} fragile breaks are a REPEAT on a head"
        f" already broken fragilely.  A median landing restores both sides"
        f" to ~k/2, so a fragile break cannot chain: it must be RE-ARMED by"
        f" an unbalanced repair (cold rebuild, static rung, or escalated"
        f" landing) before it can strike again -- the same shape as"
        f" thm:noarm.  If that count is bounded per head the class is"
        f" bounded by the number of unbalanced REPAIRS rather than by the"
        f" number of arcs, which is what the O(mn log n) target needs")
  assert _CV_STATS["cvlharmuse"] == _CV_STATS["cvlhfragbrk"], \
    ("every fragile break must consume an arming (thm:medianbal)",
     _CV_STATS["cvlharmuse"], _CV_STATS["cvlhfragbrk"])
  print(f"  the ARMING CENSUS (round 29): {_CV_STATS['cvlhbld']} installs"
        f" armed {_CV_STATS['cvlharm']} heads in all against"
        f" {_CV_STATS['cvlharmden']} head-slots, {_CV_STATS['cvlharmb']} of"
        f" them arming at least one; the WORST single install armed"
        f" {_CV_STATS['cvlharmmx']} heads, and the worst RATIO to its own"
        f" n_h was {_CV_STATS['cvlharmrx'] / 1000.0:.3f}."
        f"  Escalated landings armed {_CV_STATS['cvlharmesc']} more."
        f"  thm:medianbal is asserted at every landing (a j = 1 median"
        f" lands at lo = floor((k-1)/2)+1, so 2*min >= k-1 always) and the"
        f" arming BICONDITIONAL is asserted at every fragile break, so the"
        f" {_CV_STATS['cvlhfragbrk']} fragile breaks are exactly"
        f" {_CV_STATS['cvlharmuse']} consumed armings out of"
        f" {_CV_STATS['cvlharm'] + _CV_STATS['cvlharmesc']} issued."
        f"  O(1) ARMINGS PER REBUILD IS THEREFORE THE WHOLE OF THE FRAGILE"
        f" CLASS -- and the worst-ratio figure is what decides it, not the"
        f" average")
  print(f"  historical sufficient proxy A_h / n_h (round 29): the worst family"
        f" seen anywhere in the battery carried {_CV_STATS['cvlhaha']}"
        f" lifetime truncations against n_h = {_CV_STATS['cvlhahn']}"
        f" (m_h = {_CV_STATS['cvlhahfam']} at the worst one), a ratio of"
        f" {_CV_STATS['cvlhahmx'] / 1000.0:.3f}.  This is stronger than"
        f" necessary; the exact account is the density-weighted bill below.")
  print(f"  exact weighted fallback account: total sum_t m_h(t) ="
        f" {_CV_STATS['cvlhfsum']}; worst observed family"
        f" R_h = sum_t m_h(t)/(N_h M_h) ="
        f" {_CV_STATS['cvlhfrx'] / 1000000.0:.6f}"
        f" (sum={_CV_STATS['cvlhfrb']}, N_h={_CV_STATS['cvlhfrn']},"
        f" M_h={_CV_STATS['cvlhfrm']}, A_h={_CV_STATS['cvlhfra']})."
        f"  This battery is not the asymptotic test;"
        f" --verify-fallback-counterexample refutes a uniform bound.")
  assert _CV_STATS["cvlhwthin"] == 0, \
    ("thm:thinfam: a truncation the wave did not pay for",
     _CV_STATS["cvlhwthin"])
  #ROUND 30 -- THE PREMISE OF THE SHARP FORM.  Every wave is seeded by
  #one deletion-break and a deletion seeds at most one wave, so the total
  #wave count over the whole run cannot exceed the deletion count: this
  #is what turns thm:govern's per-deletion budget into sum_h D_h <= m and
  #hence the max_h m_h form of thm:thinfam.  Tree changes DIRTY a family
  #(dropping its order) rather than waving it, which is why the bound is
  #not merely amortized.
  assert _CV_STATS["cvlhwave"] + _CV_STATS["cvlhcap"] <= _CV_STATS["cvdels"], \
    ("more waves than deletions -- the sharp form of thm:thinfam fails",
     _CV_STATS["cvlhwave"], _CV_STATS["cvlhcap"], _CV_STATS["cvdels"])
  print(f"  thm:thinfam -- THE WAVE PAYS (round 30): truncation bill"
        f" {_CV_STATS['cvlhtbill']} (sum of m_h over the"
        f" {_CV_STATS['cvlhcap']} truncations) against wave volume"
        f" {_CV_STATS['cvlhwvol']} actually spent, a ratio of"
        f" {_CV_STATS['cvlhtbill'] / max(1, _CV_STATS['cvlhwvol']):.4f}."
        f"  A truncation is reached only after its wave has spent its"
        f" whole budget, so it is preceded by > 32 n_h + 512 units at the"
        f" governor and > 4 n_h + 16 moves (>= 3 units each) at the move"
        f" cap; {_CV_STATS['cvlhwthin']} truncations were NOT so preceded,"
        f" asserted zero.  Since the truncation costs O(m_h) = O(kbar n_h)"
        f" the bill is at most kbar/12 times the WAVE bill, and thm:govern"
        f" bounds that by O(mn) when family average degree is uniformly"
        f" bounded.  This conditional result survives round 48; the"
        f" counterexample has unbounded family average degree.  The worst"
        f" kbar this pipeline ever saw was"
        f" {_CV_STATS['cvlhkbmx'] / 1000.0:.2f} (m_h ="
        f" {_CV_STATS['cvlhkbm']} over n_h = {_CV_STATS['cvlhkbn']}), and"
        f" the worst m_h ever built was {_CV_STATS['cvlhmhmx']} -- the"
        f" SHARP form asks only max_h m_h = O(n), which every sparse"
        f" flowgraph satisfies outright since m_h <= m always."
        f"  {_CV_STATS['cvlhwave'] + _CV_STATS['cvlhcap']} waves over"
        f" {_CV_STATS['cvdels']} deletions, the premise that unfolds"
        f" thm:govern's per-deletion budget, asserted")
  #ROUND 31 -- THE BRANCHING LAW AND THE DENSE REGIME.  thm:thinfam carries
  #max kbar as its constant, so after round 30 the WHOLE residue was the
  #dense regime: a flat dominator tree over a dense graph, where one family
  #holds n_h = n-1 heads and m_h = Theta(n^2) arcs.  Round 31 built exactly
  #that and hammered it with an ADAPTIVE adversary that reads pos[] and st[]
  #between operations and always deletes on the cheapest side of the head
  #nearest a break.  It reached kbar = 63.8 -- four times anything the
  #programme had ever seen -- and 4,908 deletion-breaks, and produced NOT ONE
  #truncation: the completed waves finished at 2.36 units of volume per head
  #against the governor's 32, i.e. at 7% of the budget.  The mechanism is
  #thm:branch: a move hurts a head only if the mover was the LAST supporter
  #on the side it vacates, so a wave branches solely through CRITICAL heads
  #(a side of size exactly one), and a median landing leaves both sides at
  #floor((k-1)/2), which for k >= 5 is at least two.  Density therefore
  #SHORTENS waves, and the critical census -- not n_h -- is what a wave can
  #spend.  These counters report that census and the branching it fed.
  print("  retired proof-route diagnostics: criticality, crossing, reversal,"
        " travel, mutuality, and backward-arc counters were collected, but"
        " no asymptotic conclusion is inferred from them.  The former"
        " 10 n_h A_h <= m_h + C_h reduction is false; see"
        " --verify-fallback-density and RESEARCH_LOG_dom.md round 47.")
  print(f"  certificate cache overall (round-14 rung + _LH['off'] replays):"
        f" {_CV_STATS['cvchit']} verified hits /"
        f" {_CV_STATS['cvccold']} cold + {_CV_STATS['cvcfin']} final-edge +"
        f" {_CV_STATS['cvcint']} interior misses; verification volume {_CV_STATS['cvcver']},"
        f" miss flow volume {_CV_STATS['cvtwovol']}")
  print(f"selfdomcv stats: {_CV_STATS}")
  assert _CV_STATS["cvfrozen"] > 0 and _CV_STATS["cvseednontriv"] > 0 \
    and _CV_STATS["cveradesc"] > 0 and _CV_STATS["cvrelinks"] > 0 \
    and _CV_STATS["cvexam"] > 0 and _CV_STATS["cvdetach"] > 0 \
    and _CV_STATS["cvslicemoved"] > 0 \
    and _CV_STATS["cvpinr"] > 0 and _CV_STATS["cvpine"] > 0 \
    and _CV_STATS["cvpin2"] > 0 and _CV_STATS["cvchit"] > 0 \
    and _CV_STATS["cvccold"] > 0 and _CV_STATS["cvcfin"] > 0 \
    and _CV_STATS["cvcint"] > 0 and _CV_STATS["cvcver"] > 0 \
    and _CV_STATS["cvpinh"] > 0 and _CV_STATS["cvlhok"] > 0 \
    and _CV_STATS["cvlhcold"] > 0 and _CV_STATS["cvlhrep"] > 0 \
    and _CV_STATS["cvlhfast"] > 0 and _CV_STATS["cvlhfail"] > 0 \
    and _CV_STATS["cvlhbrk"] > 0 and _CV_STATS["cvlhwave"] > 0 \
    and _CV_STATS["cvlhwmv"] > 0 and _CV_STATS["cvlhmaxw"] > 1 \
    and _CV_STATS["cvlhesc"] > 0 and _CV_STATS["cvlhcap"] > 0 \
    and _CV_STATS["cvlhstall"] > 0 and _CV_STATS["cvlhledg"] > 0 \
    and _CV_STATS["cvlhstat"] > 0, \
    "battery vacuous"
  assert _CV_STATS["cvlhledg"] >= _CV_STATS["cvlhwave"] - 100, \
    "crossing-ledger coverage collapsed (only noesc replays are exempt)"
  assert _CV_STATS["cvfallbacks"] == 0, "contracted-solve fallback fired -- thm:exact premise violated"
  assert not _LH["off"], "battery left the low-high rung disabled"
  assert not _LH["nocasc"], "battery left the round-15 repair-rule replay on"
  assert not _LH["noesc"], "battery left the round-16 placement replay on"
  assert not _LH["nohalf"], "battery left the eager-constructor replay on"
  assert not _LH["nostatic"], "battery left the round-23 rung replay on"

def gen_phi_adversary(q):
  #Theta(m^2) lower-bound family for the shipped affected-set enumeration
  #(paper thm:philb): root 1; feeders d_1..d_q (edges 1->d_j); sibling chain
  #s_1..s_q (edges s_i->s_{i+1}); ALL feeder edges d_j->s_i.  Every vertex has
  #idom = root throughout.  Deleting (d_j, s_i) is never dismissible (there is
  #no edge 1->s_i, so the pin test fails; feeders are never dominated by their
  #targets, so the drop test fails), the IDF slice from s_i is the whole tail
  #chain s_i..s_q, and NOTHING ever moves because every s_i keeps >= 2 feeders
  #(the schedule deletes only d_1..d_{q-2} per column).  Total enumeration +
  #scan volume is Theta(q^4) = Theta(m^2) over Theta(m) deletions with ZERO
  #tree changes.
  ds = list(range(2, 2 + q))
  ss = list(range(2 + q, 2 + 2 * q))
  ops = []
  for d in ds: ops.append(("add", 1, d))
  for s in ss:
    for d in ds: ops.append(("add", d, s))
  for i in range(q - 1): ops.append(("add", ss[i], ss[i + 1]))
  #feeders are deleted in DESCENDING index order: the closed-form counters of
  #verify_phi_lb are order-independent, but verify_divcert's family-defeat
  #measurement wants the deletion order decoupled from the (ascending) order
  #in which the certificate flow happens to pick its two witnesses
  for s in ss:
    for d in reversed(ds[:-2]): ops.append(("rem", d, s))
  return ops

def gen_phi_adversary_red(q):
  #REDUCIBLE Theta(m^2) family for the certified variant's Phi_s (the round-11
  #corollary correction): gen_phi_adversary plus the single back edge
  #s_q -> root.  Every cycle passes through the root (whose subtree is the
  #whole graph), so the flowgraph is reducible -- yet {root, all feeders'
  #targets, the chain} collapse into one non-trivial SCC, so EVERY feeder
  #deletion is a non-trivial seed of the movement-triggered variant and pays
  #the contracted solve.  The dependency graph of each solve is the acyclic
  #chain tail (reducibility DOES give dependency-acyclicity), so the solve
  #volume equals the shipped driver's closed-form slice+scan volume exactly:
  #Phi_s = Theta(m^2) on a REDUCIBLE family, which is why the unconditional
  #Phi_s = 0 specialization of cor:certred holds on DAGs only.
  ops = gen_phi_adversary(q)
  nadds = sum(1 for op, _, _ in ops if op == "add")
  ops.insert(nadds, ("add", 1 + 2 * q, 1)) #s_q -> root, after all other adds
  return ops

def gen_churn(q):
  #CHURN family (family #5, round 14): the adversary for the PAIR CACHE.  One
  #head y = q+2 behind q feeders f_j = 2..q+1: edges (1,f_j), (f_j,y), (y,f_j).
  #The return edges put every predecessor of y inside its SC core (pin-blind:
  #no reserved edge, no escape witness), so every deletion reaches the
  #certificate rung.  The schedule deletes (f_j, y) in ascending feeder order
  #-- exactly the order the flow's BFS stores pairs -- so every deletion
  #after the first strikes a stored penultimate: a HOT final-edge miss whose
  #single-augmentation repair still explores the Theta(m) feeder fan.  Per-
  #deletion certificate volume is Theta(q) = Theta(m) over Theta(m)
  #deletions: Theta(m^2) total against the cache, while an order-maintenance
  #certificate (a maintained low-high order, gt2016cert) would shrink a
  #support bucket in O(1) per deletion.  The final deletion leaves one
  #feeder: malign, idom(y) moves to it (the necessity assert fires).
  y = q + 2
  fs = list(range(2, 2 + q))
  ops = [("add", 1, f) for f in fs] + [("add", f, y) for f in fs] + \
        [("add", y, f) for f in fs]
  ops += [("rem", f, y) for f in fs[:-1]]
  return ops

def gen_bomb(s, j):
  #INTERFERENCE BOMB (family #6, round 16 -- thm:bomblb): pump y = s+3
  #behind s anchored feeders p_i = 2..s+1 (edges (1,p_i), (p_i,y), and
  #return edges (y,p_i) for pin-blindness, as in churn); one shared
  #anchored child qa = s+2 (edge (1,qa)); j dependents d_t = s+4..s+3+j
  #with edges (y,d_t) and (qa,d_t) ONLY -- their sibling anchors are
  #exactly {y, qa}, so every valid low-high order pins each d_t strictly
  #between y and qa.  idom(v) = 1 for every vertex throughout (y via >= 2
  #disjoint feeder entries, d_t via the disjoint pair through y and qa).
  #The schedule strikes (p_i, y) in ascending feeder order; the last
  #deletion leaves one feeder and is malign (the <2-anchor refusal).
  ps = list(range(2, 2 + s)); qa = s + 2; y = s + 3
  ds = list(range(s + 4, s + 4 + j))
  ops = [("add", 1, p) for p in ps] + [("add", 1, qa)]
  ops += [("add", p, y) for p in ps]
  ops += [("add", y, p) for p in ps]
  ops += [("add", y, d) for d in ds] + [("add", qa, d) for d in ds]
  ops += [("rem", p, y) for p in ps[:-1]]
  return ops

def gen_carousel():
  #CAROUSEL (family #7, round 17 -- thm:carousel / thm:esc): seven
  #children of the root; anchored c0=2, c2=4, c7=8; movers with sibling
  #anchors c1=3 {c3,c7}, c3=5 {c1,c6}, c4=6 {c0,c2,c3}, c6=7 {c1,c4}.
  #Every vertex has idom 1 throughout.  Two sacrificial arcs (c7->c4,
  #c0->c1) are added and deleted first purely to trigger the cold build;
  #the third deletion (c0->c4) then breaks c4 with both live supporters
  #below it.  Under the UNESCALATED discrete median the resulting
  #down-wave cycles FOREVER -- the four movers repeat an exact rank-state
  #with period 6 (machine-checked offline in exact arithmetic; the
  #instance is solvable, so a valid order exists throughout).  The
  #shipped ESCALATED rule completes the same wave in 15 moves, 11 of
  #them escalated placements; the round-16 value-midpoint replay also
  #completes here (the carousel separates the DISCRETE rules -- the
  #value-midpoint rule's own stressor remains the converging leapfrog,
  #whose in-vivo trace is the cap/float fallback count).
  ops = [("add", 1, 2), ("add", 1, 4), ("add", 1, 8)]
  ops += [("add", 5, 3), ("add", 8, 3)]                 #sibs of c1=3
  ops += [("add", 3, 5), ("add", 7, 5)]                 #sibs of c3=5
  ops += [("add", 2, 6), ("add", 4, 6), ("add", 5, 6)]  #sibs of c4=6
  ops += [("add", 3, 7), ("add", 6, 7)]                 #sibs of c6=7
  ops += [("add", 8, 6), ("add", 2, 3)]                 #sacrificial
  ops += [("rem", 8, 6), ("rem", 2, 3), ("rem", 2, 6)]
  return ops

def gen_mirror(r):
  #MIRROR TOWER (family #8, round 18 -- thm:mirror / thm:throttle): the
  #chain family of prop:quadwave, handed to the constructor itself.
  #Anchored A=2, B=3, T=4; chain heads c_i = 4+i with sibling anchors
  #{c_{i-1}, c_{i+1}, T}, c_1 additionally A, c_r additionally B.  With A
  #the lowest-labelled anchored child, the choose-last greedy seeds from
  #A and emits the DESCENDING READIER TOWER A > c_1 > ... > c_r > B > T:
  #every head single-high (its readier), two lows, the shared anchored
  #floor T at the bottom -- the exact mirror of prop:quadwave's
  #adversarial order.  Two sacrificial arcs at c_2 (from B and from A)
  #are added and deleted first purely to trigger the cold build
  #(whichever rem reaches the low-high rung builds the same order:
  #c_2's eligibility is unchanged by the surviving sacrificial).  The
  #trigger deletion (A, c_1) removes the tower root's only high: a
  #benign break (flow 2 via B and T) whose down-wave is superlinear in r
  #and exceeds the 4k+16 cap for r >= 32 -- a cap-truncation ONE
  #deletion after the cold build, under BOTH constructor thresholds
  #(every head has k <= 3, so the orders are bit-identical: the block
  #asserts equal counts both ways).  The final deletion (B, c_r) probes
  #the ENTRY THROTTLE: the re-solved orientation is seeded from B and
  #self-cutting, so the break is exactly malign -- the wave is attempted
  #and capped, the fallback re-solve stalls, and the flow refusal fires.
  A, B, T = 2, 3, 4
  cs = [4 + i for i in range(1, r + 1)]
  ops = [("add", 1, A), ("add", 1, B), ("add", 1, T)]
  ops += [("add", T, c) for c in cs]
  ops += [("add", A, cs[0])]
  for i in range(r - 1):
    ops += [("add", cs[i], cs[i + 1]), ("add", cs[i + 1], cs[i])]
  ops += [("add", B, cs[-1])]
  ops += [("add", B, cs[1]), ("add", A, cs[1])]          #sacrificial
  ops += [("rem", B, cs[1]), ("rem", A, cs[1])]
  ops += [("rem", A, cs[0])]                             #the mirror strike
  ops += [("rem", B, cs[-1])]                            #the throttle probe
  return ops

def gen_turnstile(r, s):
  #TURNSTILE (family #9, round 18 -- thm:turnstile / thm:halfeager): the
  #mirror tower whose root is backed by s anchored entries A_j = 2..s+1
  #(the lowest labels, so they pop first and the surviving lowest entry
  #always seeds -- and re-seeds -- the tower).  Chain c_i = s+1+i,
  #terminals B = s+r+2, T = s+r+3.  The schedule burns the root's entry
  #arcs (A_j, c_1) in ascending order.  Under the EAGER constructor
  #(_LH["nohalf"]) every re-solve re-emits the root single-high on the
  #next surviving entry, so EVERY burn deletion is a break whose mirror
  #wave exceeds the cap: s cap-truncations at one deletion each, each
  #paying the O(m_h) fallback re-solve -- Theta(s * m_h) forced fallback
  #volume, the family that puts conj:mn's budget out of the eager
  #constructor's reach.  Under the shipped HALF-EAGER constructor the
  #root is placed mid-entries with both sides ~k/2: re-thinning costs
  #half the surviving entries before each break and every re-solve
  #re-balances -- the HALVING LAW: truncation spacing is geometric and
  #breaks drop from s to ~log2(s) (asserted exactly both ways).  Return
  #edges (c_1, A_j) make the family PIN-BLIND, as in churn and the bomb:
  #without them the two-escape pin absorbs the whole burn O(1) per
  #deletion (>= 2 out-of-core entries in distinct classes survive every
  #strike), the repair rung is never consulted, and the turnstile never
  #fires -- the dismissal ladder itself is a measured mitigation, and
  #the adversary must pay the return edges to get past it.
  ents = list(range(2, 2 + s))
  cs = [s + 1 + i for i in range(1, r + 1)]
  B, T = s + r + 2, s + r + 3
  ops = [("add", 1, a) for a in ents]
  ops += [("add", 1, B), ("add", 1, T)]
  ops += [("add", T, c) for c in cs]
  ops += [("add", a, cs[0]) for a in ents]
  ops += [("add", cs[0], a) for a in ents]               #pin-blinding
  for i in range(r - 1):
    ops += [("add", cs[i], cs[i + 1]), ("add", cs[i + 1], cs[i])]
  ops += [("add", B, cs[-1])]
  ops += [("add", B, cs[1]), ("add", ents[0], cs[1])]    #sacrificial
  ops += [("rem", B, cs[1]), ("rem", ents[0], cs[1])]
  ops += [("rem", a, cs[0]) for a in ents]               #the burn
  return ops

def gen_updraft(t, L):
  #UPDRAFT (family #10, round 19 -- thm:updraft / lem:languish): the
  #LOW-side mirror image of the mirror tower.  The half-eager threshold
  #guarantees hi >= floor(k/2) at placement but only lo >= 1: a fat head
  #can LANGUISH in the LIFO ready stack (each pad placement pushes the
  #next pad head fresher than the fat head's own re-push), popping only
  #when the pads are spent -- with a SINGLE low supporter.  Stacked, a
  #mutual tower H_1..H_t (H_i and H_{i+1} support each other) over a
  #shared pad chain c_1..c_L comes out of the constructor with EVERY
  #tower head primed at lo = 1 (lo(H_i) = {H_{i-1}}, lo(H_1) = {W}).
  #Deleting (W, H_1) is benign (flow via the pads) and launches the
  #ascending wave -- which has EXACTLY t moves and completes far below
  #the cap: each mover's median landing carries it into the pad block
  #above and restores lo >= floor((L+1)/2), of which only its <= 2
  #tower mates can ever re-cross (the pads are k <= 3 chain heads that
  #never move in this wave), so for L >= 6 no head is ever re-hurt.
  #The mirror's superlinearity is a DOWN-direction artifact (movers
  #confined between tower and anchored floor); up-movers escape into
  #the supporter expanse and self-heal -- the missing low-side
  #constructor guarantee is not exploitable by the mirror mechanism.
  #Labels put the tower heads BELOW the pads so the bench's sorted
  #children order reproduces the languish push order; the sacrificial
  #pair at pad c_2 triggers the cold build without distorting it (c_2's
  #eligibility is unchanged: A is placed first, so c_2 still becomes
  #ready at c_1's placement under both thresholds).  The RETURN EDGE
  #(H_1, c_1) makes the family PIN-BLIND, as in the turnstile: it
  #merges the pad chain into the tower's SCC, so the pads are no longer
  #out-of-core escape witnesses and the strike reaches the repair rung
  #(without it the two-escape pin absorbs the strike O(1) and the wave
  #never runs -- the dismissal ladder mitigates here too).  Its side
  #effect: c_1 gains a fourth supporter, so the half-eager pass stalls
  #at c_1 and retries EAGER (one cvlhstall per build) -- both
  #constructors emit the same primed order, asserted identical.
  A, B, T = 2, 3, 4
  hs = [4 + i for i in range(1, t + 1)]
  cs = [4 + t + i for i in range(1, L + 1)]
  W = 4 + t + L + 1
  ops = [("add", 1, A), ("add", 1, B), ("add", 1, T), ("add", 1, W)]
  ops += [("add", T, c) for c in cs]
  ops += [("add", A, cs[0])]
  for i in range(L - 1):
    ops += [("add", cs[i], cs[i + 1]), ("add", cs[i + 1], cs[i])]
  ops += [("add", B, cs[-1])]
  for h in hs:
    ops += [("add", c, h) for c in cs]
  for i in range(t - 1):
    ops += [("add", hs[i], hs[i + 1]), ("add", hs[i + 1], hs[i])]
  ops += [("add", W, hs[0])]
  ops += [("add", hs[0], cs[0])]                         #pin-blinding
  ops += [("add", B, cs[1]), ("add", A, cs[1])]          #sacrificial
  ops += [("rem", B, cs[1]), ("rem", A, cs[1])]
  ops += [("rem", W, hs[0])]                             #the strike
  return ops

def gen_ascchurn():
  #ASCENDING CHURN (family #11, round 19 -- thm:ignite T3): the first
  #family ever to force an ASCENDING cap-truncation, found by
  #adversarial evolution (40 generations, fitness = longest ascending
  #wave / cap) over dense mutual sibling wirings.  14 heads, 5 anchored,
  #m_h = 53: leapfrog churn -- in a dense mutual family movers re-pass
  #each other (pair passes alternate directions), so re-hurt costs
  #(floor(live/2) crossings after every landing, lem:heal) can be met
  #when supporter-degree ~ dependent-degree.  The fixed 28-deletion
  #schedule (the up-maximizing adversary's deterministic play) primes
  #the churn for TWELVE deletions -- the fresh dense order's low sides
  #are mutually thick, so the priming really is Theta(n_h) arc
  #deletions -- then truncates ONCE (dsls = 12, ascending), and the
  #remaining sixteen deletions run the family to exhaustion with NO
  #second truncation: the ascending ignition is priming-bounded and
  #one-shot, exactly the low-side entry of the ignition ledger.  Both
  #constructor thresholds emit the same cold order (asserted equal
  #counts both ways).
  lbl = {f"c{i}": 2 + i for i in range(13)}
  lbl["n0"] = 15
  anchored = ("c2", "c10", "c11", "c12", "n0")
  sibs = {"c0": ("c7", "c8"), "c1": ("c4", "c6", "c7", "c8", "n0"),
          "c2": ("c0", "c3", "c8", "c11"), "c3": ("c1", "c9", "c11", "n0"),
          "c4": ("c0", "c3", "c8", "c9"), "c5": ("c0", "c1", "c4", "c6"),
          "c6": ("c1", "c2", "c9", "c11"), "c7": ("c1", "c2", "c5", "c8"),
          "c8": ("c1", "c3", "c4", "c7", "c12"),
          "c9": ("c1", "c10", "c12"),
          "c10": ("c1", "c8", "c9", "c11", "c12"),
          "n0": ("c3", "c7", "c10", "c11")}
  ops = [("add", 1, lbl[c]) for c in anchored]
  for c in sorted(sibs, key=lambda x: lbl[x]):
    ops += [("add", lbl[a], lbl[c]) for a in sibs[c]]
  sched = [("c12", "c8"), ("PAR", "c2"), ("c11", "c6"), ("PAR", "n0"),
           ("c11", "c2"), ("n0", "c1"), ("c3", "c8"), ("c3", "c2"),
           ("c4", "c8"), ("c4", "c5"), ("c11", "n0"), ("c11", "c3"),
           ("c0", "c4"), ("c0", "c5"), ("c1", "c10"), ("c1", "c3"),
           ("c1", "c6"), ("c1", "c7"), ("c1", "c9"), ("c11", "c10"),
           ("c12", "c10"), ("c2", "c7"), ("c3", "n0"), ("c6", "c1"),
           ("c7", "c1"), ("c8", "c10"), ("c8", "c4"), ("c9", "c10")]
  for (a, c) in sched:
    ops += [("rem", 1 if a == "PAR" else lbl[a], lbl[c])]
  return ops

def gen_hydra(q=4, r=48, s=16):
  #HYDRA (family #12, round 20 -- thm:gate / thm:ledgerx): q fat roots,
  #each supported by the same s anchored entries, multiplexed onto ONE
  #shared thin chain amplifier through the GATE = the chain top (sibs =
  #{next, ZT} + the q roots, k = q + 2, FAT for q >= 2).  This is the
  #family that would REALIZE the ignition ledger's fat-root log-sum if
  #anything could: the hope is q * log2(s) truncations (every root
  #replaying the turnstile through the shared amplifier), which would
  #put conj:mn's O(mn) fallback bound permanently out of reach.  The
  #fat gate THROTTLES it: every epoch's re-solve re-balances the gate
  #(hi >= floor(live/2), thm:halfeager), so a wave passes the gate only
  #after ~live/2 of its high-side roots have crossed below -- each
  #crossing a deletion-triggered root ignition of its own (the roots'
  #supporters are anchored statics that never move) -- and the full
  #entry burn of ALL FOUR roots buys exactly ONE truncation (dsls = 50
  #of the 60-deletion schedule: nearly the whole bank), with two more
  #from the gate's own T1 arc supply.  Truncations through a fat gate
  #cost ~live(gate)/2 root ignitions each, INDEPENDENT of q -- the
  #multiplexing hope is dead, and with the chain-amplifier ceiling
  #(supercap chains have Omega(n^{1/3}) heads, so O(n^{2/3}) coexist)
  #the fat-root log-sum is retired: F_cap = O(m_h n_h) outright on
  #chain-form descending amplifiers.  Labels mirror the offline model's
  #constructor order EXACTLY: entries 2..s+1 pop first, ZB then ZT,
  #roots, then the chain (the anchored ascending pop order and the
  #LIFO ready order are label-driven).  Return edges (gate, A_j) close
  #the cycle entries -> roots -> gate -> entries, making the family
  #PIN-BLIND as in the turnstile (without them the two-escape pin
  #absorbs the burn O(1) per deletion and the repair rung never fires).
  #The burn schedule leaves 2 entries per root and 2 gate arcs (the
  #validity floor), exactly the offline drive's deterministic play.
  ents = list(range(2, 2 + s))
  ZB, ZT = 2 + s, 3 + s
  roots = [4 + s + t for t in range(q)]
  cs = [4 + s + q + i for i in range(r)]
  ops = [("add", 1, a) for a in ents]
  ops += [("add", 1, ZB), ("add", 1, ZT)]
  ops += [("add", ZT, c) for c in cs]
  ops += [("add", a, R) for R in roots for a in ents]     #entry banks
  ops += [("add", R, cs[0]) for R in roots]               #the gate
  ops += [("add", cs[0], a) for a in ents]                #pin-blinding
  for i in range(r - 1):
    ops += [("add", cs[i], cs[i + 1]), ("add", cs[i + 1], cs[i])]
  ops += [("add", ZB, cs[-1])]
  ops += [("add", ZB, cs[1]), ("add", ents[0], cs[1])]    #sacrificial
  ops += [("rem", ZB, cs[1]), ("rem", ents[0], cs[1])]
  for R in roots:                                         #the entry burn
    ops += [("rem", a, R) for a in ents[:s - 2]]
  ops += [("rem", R, cs[0]) for R in roots]               #the gate burn
  return ops

def gen_aturn(r=24):
  #ASCENDING STAIRCASE (family #13, round 21 -- thm:aslope /
  #thm:relight): the pure thin chain c_1..c_r, sibs(c_i) =
  #{c_(i-1), c_(i+1), T}, with T given the SMALLEST label: the
  #choose-last constructor pops T first among the anchored and streams
  #the whole chain immediately below it, so BOTH thresholds emit the
  #ASCENDING staircase cold -- B < A < c_1 < ... < c_r < T, every head
  #single-low on its readier below, lo(c_1) = {A}.  (Neutral labels
  #orient the same wiring DOWNWARD -- the round-18 mirror; the
  #orientation is decided by the anchored pop order alone.)  The strike
  #rem(A, c_1) launches the ascending leapfrog: in exact arithmetic
  #head c_i moves exactly r+1-i times, M(r) = r(r+1)/2 = 300 > cap --
  #a specification-level cap-truncation from a SINGLE deletion.  In
  #vivo every escalated landing (u_j(2) = 1 at the k = 2 root, 2 at
  #the k = 3 interiors) subdivides the same float sliver below T, so
  #the float guard aborts at move 64 -- the same dsls = 1 fallback,
  #billed to the substrate guard instead of the cap.  The return edge
  #(c_1, A) pin-blinds the strike as in the turnstile/updraft; the
  #sacrificial pair at c_2 (from B and A) triggers the cold build
  #without distorting the stream (c_2 still pops at c_3's placement
  #under both thresholds).  The tail burns the chain's staircase low
  #arcs bottom-up: all 23 deletions are O(1)-valid against the
  #re-solved (stall-poisoned, non-staircase) order -- the relight
  #latch, asserted exactly.
  T = 2
  cs = [2 + i for i in range(1, r + 1)]
  A, B = r + 3, r + 4
  ops = [("add", 1, T), ("add", 1, A), ("add", 1, B)]
  ops += [("add", T, c) for c in cs]
  ops += [("add", A, cs[0])]
  for i in range(r - 1):
    ops += [("add", cs[i], cs[i + 1]), ("add", cs[i + 1], cs[i])]
  ops += [("add", B, cs[-1])]
  ops += [("add", cs[0], A)]                          #pin-blinding
  ops += [("add", B, cs[1]), ("add", A, cs[1])]       #sacrificial
  ops += [("rem", B, cs[1]), ("rem", A, cs[1])]
  ops += [("rem", A, cs[0])]                          #THE STRIKE
  for i in range(r - 1):                              #the latch tail
    ops += [("rem", cs[i], cs[i + 1])]
  return ops

def gen_phoenix(k=16):
  #THE PHOENIX (family #14, round 22 -- thm:quench): a FAT ascending
  #root b0 (k - 1 mutually-chained filler supporters + one anchored
  #terminal) under the staircase.  Labels: T = 2 pops first, U = 3 at
  #the first drain (the top filler's threshold 2 forces it -- V = 4
  #backs the top filler and lands below with the terminal z = 5),
  #interiors carry the SINGLE pad U (two pads would heal every landing,
  #the updraft escape); b0 = 6 sorts before the fillers, so every
  #filler placement re-appends it one dup deep -- it pops right after
  #the entry with lo = {z}, and the entry c_1 is single-low on b0.
  #Full-supply strikes are LINEAR (M = 2k - 3 exactly: a fat root's
  #landing restores floor((k+1)/2) lows and prices every re-hurt at
  #that many crossings -- there is no u_j = 1 engine), so the script
  #plays the REDUCTION BURN (top high arcs down to k_live = 4) before
  #the strike: the k_live = 3 engine then drives the quadratic
  #leapfrog, float-aborted in vivo after 58 escalations -- one O(m_h)
  #fallback, the first fat ascending root service ever.  The re-solve
  #poisons b0 (remcnt = 0 at its old surfacing; one half-eager stall =
  #the strike op), and the complete search grounds the pads at the
  #bottom: flip immunity (thm:span(ii)) -- the dud rem(c_1, b0) and
  #the whole tail are quiet.  R(b0) = 1 = the quench.
  K = k - 1
  T, U, V, Z = 2, 3, 4, 5
  b0 = 6
  cs = [6 + i for i in range(1, K + 1)]
  ops = [("add", 1, T), ("add", 1, U), ("add", 1, V), ("add", 1, Z)]
  ops += [("add", T, cs[-1]), ("add", V, cs[-1])]
  ops += [("add", U, c) for c in cs]
  for i in range(K - 1):
    ops += [("add", cs[i], cs[i + 1]), ("add", cs[i + 1], cs[i])]
  ops += [("add", b0, cs[0])]                         #entry single-low on b0
  ops += [("add", c, b0) for c in cs]                 #the fat supply
  ops += [("add", Z, b0)]                             #the terminal
  ops += [("add", b0, Z)]                             #pin-blinding return edge
  ops += [("add", V, cs[1]), ("add", Z, cs[1])]       #sacrificial
  ops += [("rem", V, cs[1]), ("rem", Z, cs[1])]
  for c in reversed(cs[3:]):                          #REDUCTION BURN
    ops += [("rem", c, b0)]
  ops += [("rem", Z, b0)]                             #THE STRIKE
  ops += [("rem", cs[0], b0)]                         #the dud (flip immunity)
  for i in range(K - 1):                              #the quiet tail
    ops += [("rem", cs[i], cs[i + 1])]
  return ops

def gen_leanmirror(t=32, d=16):
  #THE LEAN MIRROR (family #16, round 23 -- thm:fatmirror(v), the
  #ROUTE LATCH).  The cyclic band y_1..y_t (y_i supported by its d
  #cyclic predecessors) with pads on TWO heads only.  The half-eager
  #greedy DEADLOCKS on the mutual fat core (no member can pop first:
  #eligibility needs ~d/2 placed mates), so every build is
  #bt-emitted; offline, in exact arithmetic, the bt order leaves the
  #core strikeable at small dsls -- the strip charge's rank-deficit
  #floor engineered down by pad sparsity -- and the exhaustive
  #adversary extracts THREE fat-carried cap-truncations (dsls =
  #5/1/1, roots y_2/y_1/y_1), then 263 CONSECUTIVE flow refusals to
  #arc exhaustion: A = 3 flat, the route latch (every further strike
  #would drop family flow below 2 and dissolves into the paid malign
  #accounting -- the round-22 flow knife; promoted to thm:latch in
  #round 24).  In vivo, ROUND 24's static rung BUILDS the deadlocked
  #core (round 23 could only confine it behind the bounded-search
  #budget), and the first strike runs the first IN-VIVO fat
  #cap-truncation ever exhibited: a 161-move descending fat wave (130
  #escalated placements) against cap = 160, crossing-ledgered,
  #freeze/rank-verified, wave-bill-verified, and priced by the
  #fallback ledger exactly as thm:strip promised.  Zero giveups, zero
  #pair-cache activity; both constructors identical except the
  #half-eager pass's 2 deadlock stalls.
  F1, F2, T1, T2 = 2, 3, 4, 5
  ys = [5 + i for i in range(1, t + 1)]
  ops = [("add", 1, F1), ("add", 1, F2), ("add", 1, T1), ("add", 1, T2)]
  n = len(ys)
  for i, c in enumerate(ys):
    for j in range(1, d + 1):
      a = ys[(i - j) % n]
      if a != c: ops.append(("add", a, c))
  for i in range(2):
    ops += [("add", F1, ys[i]), ("add", T1, ys[i])]
  ops += [("add", F2, ys[0]), ("add", T2, ys[0])]
  #the round-24 in-vivo adversary (tuned against the static-rung
  #order): two warm-up deletions build and settle the family, then the
  #pad-head y_2's ENTIRE out-arc fan is stripped -- the strip charge
  #enacted on the maintained order -- and the fan's last arc ignites
  #the truncating descending fat wave (131 escalated placements > cap:
  #the first IN-VIVO fat cap-truncation).  The round-23 offline script
  #(four quiet burns + three strikes against the bt order, A = 3 to
  #arc exhaustion) remains the route-latch certificate offline.
  ops += [("rem", ys[9], ys[10]), ("rem", ys[17], ys[0])]
  ops += [("rem", ys[1], ys[i]) for i in range(2, t // 2 + 2)]
  return ops

def gen_missbomb(t=24, d=8):
  #THE MISS BOMB (family #17, round 24 -- thm:mend).  The cyclic
  #mutual band t x d with pads on two heads, then a 148-deletion
  #strike stream: focus-hammer one pad-free head's in-arcs down to
  #two, then round-robin one in-arc per head, always keeping two.
  #The half-eager greedy deadlocks on the mutual core
  #(thm:fatmirror(i)) and the bounded complete search exhausts its
  #budget, so under the ROUND-23 pipeline the family NEVER builds and
  #every deletion falls to the pair-cache/flow path: 77 of the 148
  #deletions re-run the two-path flow at mean 248 residual arcs --
  #miss-only certificate volume 19,121 = 3.45 x the m_h n_h budget on
  #this one small instance, growing as Theta(D_h m_h) = Theta(m_h^2):
  #thm:philb's enumeration wall, resurrected THROUGH the certificate
  #cache by the giveup class (the interior miss class is alive
  #exactly because the unbuilt family has no eager break reporting).
  #Under the ROUND-24 static rung (_lh_solve_static) the same stream
  #is: ONE cold build (the Georgiadis--Tarjan construction orders the
  #deadlocked core in poly time), then O(1) low-high hits and
  #certificates -- ZERO giveups, ZERO pair-cache activity, ZERO
  #miss-only flow.  The battery asserts both eras' boundary: the
  #bomb's collapse is the machine half of thm:mend.
  F1, F2, T1, T2 = 2, 3, 4, 5
  ys = [5 + i for i in range(1, t + 1)]
  ops = [("add", 1, F1), ("add", 1, F2), ("add", 1, T1), ("add", 1, T2)]
  n = len(ys)
  ins = {c: [] for c in ys}
  for i, c in enumerate(ys):
    for j in range(1, d + 1):
      a = ys[(i - j) % n]
      if a != c:
        ops.append(("add", a, c))
        ins[c].append(a)
  for i in range(2):
    ops += [("add", F1, ys[i]), ("add", T1, ys[i])]
    ins[ys[i]] += [F1, T1]
  ops += [("add", F2, ys[0]), ("add", T2, ys[0])]
  ins[ys[0]] += [F2, T2]
  #phase A: focus-hammer the pad-free head ys[6] down to two in-arcs
  tgt = ys[6]
  while len(ins[tgt]) > 2:
    ops.append(("rem", ins[tgt].pop(0), tgt))
  #phase B: round-robin one in-arc per head per sweep, keeping two
  for _ in range(d):
    prog = False
    for c in ys:
      if len(ins[c]) > 2:
        ops.append(("rem", ins[c].pop(0), c))
        prog = True
    if not prog: break
  return ops

def gen_packed_aturn(q=4, L=10):
  #THE PACKING (family #18, round 25 -- the REFEREE'S ADVERSARY, and
  #the refutation of the round-24 wave-bill law).  Pack q
  #vertex-disjoint ascending staircases (gen_aturn's wiring, block
  #labels consecutive with T_i smallest inside its block) into ONE
  #low-high family and strike each block once.  Both constructors emit
  #the blocks contiguously -- B_i < A_i < c_i1 < ... < c_iL < T_i --
  #so the blocks occupy disjoint order intervals, every supporter
  #relation is block-local, and the q waves are INDEPENDENT.  Two
  #sacrificial deletions build the family; the q strikes then bill
  #  M = q L(L-1)/2   and   X = q (L-1)^2
  #EXACTLY (verified q = 2..6, L = 4..12; note the top chain head is
  #anchored by B and never moves, so the round-21 spec figure
  #L(L+1)/2 was itself off by L).  Since n_h = q(L+3) and the family
  #takes only q + 2 deletions with Delta_k = 3, the bill grows as
  #n_h^{3/2} while the round-24 allowance grows as n_h log n_h: the
  #law is refuted, and not marginally -- asymptotically, in the
  #variables it was written in.  It is NOT a counterexample to
  #O(m_h n_h): the packing has m_h = Theta(n_h) and spends
  #Theta(n_h^{3/2}) << m_h n_h.  Under the round-25 governor each
  #block's wave is metered, so the family's bill is O(n_h) per
  #deletion whatever L and q are: the battery asserts the exact bill
  #below the budget at L = 10 and the truncation at L = 16, where the
  #uncapped wave would exceed it.
  ops, blocks = [], []
  for i in range(q):
    b = 2 + i * (L + 3)
    T, A, B = b, b + L + 1, b + L + 2
    cs = [b + 1 + j for j in range(L)]
    blocks.append((T, cs, A, B))
    ops += [("add", 1, T), ("add", 1, A), ("add", 1, B)]
    ops += [("add", T, c) for c in cs]
    ops += [("add", A, cs[0])]
    for j in range(L - 1):
      ops += [("add", cs[j], cs[j + 1]), ("add", cs[j + 1], cs[j])]
    ops += [("add", B, cs[-1])]
    ops += [("add", cs[0], A)]                        #pin-blinding
  T0, cs0, A0, B0 = blocks[0]
  ops += [("add", B0, cs0[1]), ("add", A0, cs0[1])]   #sacrificial
  ops += [("rem", B0, cs0[1]), ("rem", A0, cs0[1])]
  for (T, cs, A, B) in blocks:
    ops += [("rem", A, cs[0])]                        #THE STRIKES
  return ops

def gen_padded_aturn(L=64):
  """One ascending staircase plus an inert dense pad in the same family.

  The pad consists of L root-anchored siblings with both directed arcs for
  every unordered pair.  It contributes no dependency into the staircase
  cascade, so the staircase still truncates once, while the family volume at
  that truncation is L^2 + 2L.  This is the padding counterexample to the
  discarded claim that truncating families have bounded average degree.
  """
  base = gen_packed_aturn(q=1, L=L)
  #The final three operations are the two sacrificial removals that cold-build
  #the complete family and the staircase strike.  Install the pad before them.
  setup, tail = base[:-3], base[-3:]
  first = max(max(a, b) for _, a, b in base) + 1
  pads = list(range(first, first + L))
  padops = [("add", 1, p) for p in pads]
  padops += [("add", p, q) for p in pads for q in pads if p != q]
  return setup + padops + tail

def gen_shared_turnstile_stall(p=4, r=64, s=256):
  """The round-48 counterexample to the weighted fallback conjecture.

  ``p`` mirror turnstiles share the same ``s`` anchored entry vertices but
  have private length-``r`` amplifiers.  A disconnected five-head flat
  component is the smallest known instance on which the half-eager greedy
  constructor stalls while its eager retry succeeds.  Because
  :func:`_lh_greedy` restarts the *whole family* eagerly after that stall,
  every turnstile root is re-emitted single-high after every truncation.
  All ``p*s`` entry deletions therefore truncate, although the entry
  vertices are shared.

  With ``s = p*r``, the exact family quantities are

      N = 2*p*r + 2*p + 5,
      M = p*(2*s + 3*r - 1) + 12,
      A = p*s + 1,
      F = A*(M - 1) - (p*s)*A/2.

  Hence ``R = F/(N*M) = Theta(p)`` whenever the private mirror waves
  truncate.  Their rank trace has quadratic measured work, so taking
  ``r = C*p`` for a sufficiently large fixed constant ``C`` gives an
  infinite counterexample family.  The regression below uses the compact
  finite prefix ``r = 8*p + 32``.  The family has
  ``n = Theta(p**2)`` vertices and ``m = Theta(p**3)`` arcs, while the
  forced fallback bill is ``Theta(p**6) = Theta(p*m*n)``.  Return arcs from
  each turnstile root to the shared entries make every burn pin-blind; the
  full driver and dominator oracle therefore exercise the maintained
  certificate rather than an abstract order model.
  """
  entries = list(range(2, 2 + s))
  nxt = 2 + s
  setup = [("add", 1, a) for a in entries]
  blocks = []
  for _ in range(p):
    B, T = nxt, nxt + 1
    cs = list(range(nxt + 2, nxt + 2 + r))
    nxt += r + 2
    blocks.append((B, T, cs))
    setup += [("add", 1, B), ("add", 1, T)]
    setup += [("add", T, c) for c in cs]
    setup += [("add", a, cs[0]) for a in entries]
    setup += [("add", cs[0], a) for a in entries]       #pin-blinding
    for i in range(r - 1):
      setup += [("add", cs[i], cs[i + 1]),
                ("add", cs[i + 1], cs[i])]
    setup += [("add", B, cs[-1])]
  B0, _, cs0 = blocks[0]
  setup += [("add", B0, cs0[1]),
            ("add", entries[0], cs0[1])]                #cold-build pair
  deletions = [("rem", B0, cs0[1]),
               ("rem", entries[0], cs0[1])]
  for _, _, cs in blocks:
    deletions += [("rem", a, cs[0]) for a in entries]   #shared-bank burn

  #Smallest random-search witness found for "half-eager stalls, eager
  #succeeds".  It is a separate constraint component but belongs to the same
  #root family, so the historical all-family retry discards the balanced
  #turnstile prefix on every rebuild.
  g = {i: nxt + i - 2 for i in range(2, 7)}
  anchored = (2, 6)
  sibs = {2: (3,), 3: (5, 6), 4: (3, 5, 6),
          5: (2, 3, 4, 6), 6: (5,)}
  stall = [("add", 1, g[c]) for c in anchored]
  stall += [("add", g[a], g[c])
            for c in sorted(sibs) for a in sibs[c]]
  return setup + stall + deletions

def gen_aturnstile(s=32, r=32):
  #THE ASCENDING TURNSTILE (family #19, round 26 -- the attack on the
  #truncation COUNT, and its refutation).  After round 25 the whole of
  #conj:mn is the count A_h of wave truncations per family, for which
  #A_h = O(n_h) suffices.  The round-18 turnstile sustained ONE
  #truncation PER DELETION by re-arming a single-HIGH root after every
  #fallback re-solve, and the half-eager constructor killed it by
  #guaranteeing hi >= k//2 (thm:halfeager).  The LOW side carries no
  #such guarantee -- lem:languish proves it unprotectable -- and
  #amplifies quadratically (thm:aslope), so the same attack ought to
  #run upward: give the staircase's bottom head s anchored LOW entries
  #and burn them one at a time, expecting one truncation per burn.
  #IT DOES NOT WORK, and the reason is a law rather than an accident:
  #the constructor places EVERY entry that could serve as a future
  #single-low BELOW the head, because that is the only side they can
  #occupy.  The reservoir is therefore the emptying side itself -- s
  #entries buy lo(c_1) = s, so the first s - 1 burns are benign O(1)
  #hits and only the last one breaks.  A re-arm reservoir on the low
  #side is CONSUMED, not RE-USED: A = 1 at every size, against s
  #deletions.  Asserted here so the mechanism is pinned, since it is
  #what the round-21/22 relight latch was measuring all along.
  T = 2
  cs = [2 + i for i in range(1, r + 1)]
  ents = [2 + r + i for i in range(1, s + 1)]
  Bt = 3 + r + s
  ops = [("add", 1, T), ("add", 1, Bt)] + [("add", 1, e) for e in ents]
  ops += [("add", T, c) for c in cs]
  ops += [("add", e, cs[0]) for e in ents]
  for i in range(r - 1):
    ops += [("add", cs[i], cs[i + 1]), ("add", cs[i + 1], cs[i])]
  ops += [("add", Bt, cs[-1])]
  ops += [("add", cs[0], e) for e in ents]            #pin-blinding
  ops += [("add", Bt, cs[1]), ("add", ents[0], cs[1])]  #sacrificial
  ops += [("rem", Bt, cs[1]), ("rem", ents[0], cs[1])]
  ops += [("rem", e, cs[0]) for e in ents]            #THE BURN
  return ops

def verify_fallback_density(Ls=(64, 96, 128)):
  """Audit the two controls that motivated the retired weighted obligation.

  First replay the unpadded staircase that falsifies the former criticality
  inequality.  Then replay the inert dense-pad family from the review and
  assert its exact n_h, current m_h and single truncation.  Every run receives
  an end-of-run dominator oracle check through replay().  These controls do
  not prove a uniform density-weighted bound; ``verify_fallback_counterexample``
  refutes that bound.
  """
  keys = ("cvlhcap", "cvlhdebt", "cvlhufarc", "cvlhufcrs", "cvlhwvol")
  b0 = {k: _CV_STATS[k] for k in keys}
  replay("selfdomcv", 1, gen_packed_aturn(q=1, L=128))
  d0 = {k: _CV_STATS[k] - b0[k] for k in keys}
  n0 = _LH["nmax"].get(1, 0)
  assert (d0["cvlhcap"], n0, d0["cvlhdebt"],
          d0["cvlhufcrs"], d0["cvlhufarc"]) == (1, 131, 384, 154, 2), \
    ("unpadded staircase counters changed", d0, n0)
  assert d0["cvlhwvol"] == 4731 and d0["cvlhwvol"] > 32 * n0 + 512, \
    ("the volume governor, not criticality, must truncate", d0, n0)
  assert 10 * n0 > d0["cvlhdebt"] + d0["cvlhufcrs"], \
    ("the retired criticality inequality unexpectedly held", d0, n0)
  print("fallback-density negative control: L=128, "
        f"A=1 n_h={n0} m_h={d0['cvlhdebt']} "
        f"Ucr={d0['cvlhufcrs']} Uarc={d0['cvlhufarc']} "
        f"volume={d0['cvlhwvol']} > {32*n0+512}; "
        f"10*n_h={10*n0} > m_h+Ucr={d0['cvlhdebt']+d0['cvlhufcrs']} "
        "(former criticality inequality refuted)")

  rows = []
  for L in Ls:
    before = {k: _CV_STATS[k] for k in ("cvlhcap", "cvlhdebt")}
    replay("selfdomcv", 1, gen_padded_aturn(L))
    caps = _CV_STATS["cvlhcap"] - before["cvlhcap"]
    bill = _CV_STATS["cvlhdebt"] - before["cvlhdebt"]
    nmax = _LH["nmax"].get(1, 0)
    mmax = _LH["mh"].get(1, 0)
    fsum = _LH["fbill"].get(1, 0)
    expected_n = 2 * L + 3
    expected_bill = L * L + 2 * L
    assert caps == 1 and nmax == expected_n and bill == expected_bill, \
      ("dense-pad family changed", L, caps, nmax, bill)
    assert fsum == bill and mmax >= bill, (L, fsum, bill, mmax)
    ratio = fsum / (nmax * mmax)
    rows.append((L, nmax, bill, bill / nmax, caps, mmax, ratio))
  print("fallback-density dense-pad control "
        "(end-oracle checked; bounded truncation density is false):")
  print("       L     n_h       m_h      kbar    A_h       M_h        R_h")
  for L, nmax, bill, kbar, caps, mmax, ratio in rows:
    print(f"{L:8d}{nmax:8d}{bill:10d}{kbar:10.3f}"
          f"{caps:7d}{mmax:10d}{ratio:11.6f}")
  print("R_h = sum_t m_h(t)/(N_h M_h) is the exact normalized fallback "
        "bill; these padding instances remain harmless even though their "
        "truncation density grows without bound.  This is a retired-route "
        "audit, not evidence for a uniform bound.")

def verify_fallback_counterexample(ps=(1, 2, 3, 4)):
  """End-oracle-check the unbounded weighted-fallback construction.

  This is a counterexample to the round-47 conjecture for the shipped
  all-family eager retry.  Every row is asserted against its closed form;
  in particular the normalized bill crosses one and grows with ``p``.
  """
  rows = []
  last_ratio = -1.0
  for p in ps:
    r = 8 * p + 32
    s = p * r
    keys = ("cvlhcap", "cvlhgov", "cvlhstall")
    before = {k: _CV_STATS[k] for k in keys}
    replay("selfdomcv", 1, gen_shared_turnstile_stall(p, r, s),
           check_every=64)
    delta = {k: _CV_STATS[k] - before[k] for k in keys}
    nmax = _LH["nmax"].get(1, 0)
    mmax = _LH["mh"].get(1, 0)
    fsum = _LH["fbill"].get(1, 0)
    q = p * s
    exp_n = 2 * p * r + 2 * p + 5
    exp_m = p * (2 * s + 3 * r - 1) + 12
    exp_a = q + 1
    exp_f = exp_a * (exp_m - 1) - q * exp_a // 2
    assert nmax == exp_n and mmax == exp_m, \
      ("shared-turnstile size formula changed", p, nmax, mmax,
       exp_n, exp_m)
    assert delta == {"cvlhcap": exp_a, "cvlhgov": exp_a,
                     "cvlhstall": exp_a + 1}, \
      ("shared-turnstile retry/truncation count changed", p, delta, exp_a)
    assert fsum == exp_f, \
      ("shared-turnstile weighted bill changed", p, fsum, exp_f)
    ratio = fsum / (nmax * mmax)
    assert ratio > last_ratio, \
      ("counterexample ratio stopped increasing", p, ratio, last_ratio)
    last_ratio = ratio
    rows.append((p, r, s, exp_a, nmax, mmax, fsum, ratio))
  assert rows[-1][-1] > 1.5, \
    ("default counterexample no longer clears the normalized budget",
     rows[-1])
  print("weighted-fallback counterexample "
        "(per-operation/end oracle checked; exact formulas asserted):")
  print("       p       r       s       A_h       N_h       M_h"
        "           F_h        R_h")
  for p, r, s, caps, nmax, mmax, fsum, ratio in rows:
    print(f"{p:8d}{r:8d}{s:8d}{caps:10d}{nmax:10d}{mmax:10d}"
          f"{fsum:14d}{ratio:11.6f}")
  print("The displayed prefix uses r=8p+32 and s=pr.  The closed forms, "
        "together with the quadratic mirror-wave trace and r=Cp for "
        "sufficiently large fixed C, give R_h=Theta(p); the round-47 "
        "weighted fallback obligation and the shipped repair's O(mn) "
        "claim are false.")

def verify_sparse_confirm(seeds=10):
  """Oracle battery for the default-off round-51 sparse-core candidate."""
  old = {
      k: _LH[k]
      for k in ("confirm", "sparseconf", "uncap", "stable", "localcomp")
  }
  _LH["confirm"] = True
  _LH["sparseconf"] = True
  _LH["uncap"] = False
  _LH["stable"] = False
  _LH["localcomp"] = False
  rows = []
  total = 0
  dr = {}
  try:
    #The round-48 counterexample must no longer reinstall its cold order.
    for p in (1, 2, 3, 4):
      r = 8 * p + 32
      s = p * r
      keys = ("cvlhconf", "cvlhconfok", "cvlhconffail",
              "cvlhsconf", "cvlhsconfok", "cvlhsconffail",
              "cvlhsconfsum", "cvlhsconfwork", "cvlhscore", "cvlhbld",
              "cvlhconfpost", "cvlhconfpostmx",
              "cvlhsext", "cvlhsextwork")
      before = {k: _CV_STATS[k] for k in keys}
      replay("selfdomcv", 1, gen_shared_turnstile_stall(p, r, s),
             check_every=64)
      d = {k: _CV_STATS[k] - before[k] for k in keys}
      assert d["cvlhconf"] == d["cvlhconfok"] \
          == d["cvlhsconf"] == d["cvlhsconfok"] > 0, (p, d)
      assert d["cvlhconffail"] == d["cvlhsconffail"] == 0, (p, d)
      assert d["cvlhbld"] == 1, \
        ("benign confirmations reinstalled the cold order", p, d)
      assert d["cvlhsext"] == d["cvlhconf"] \
          and d["cvlhconfpost"] == d["cvlhconfpostmx"] == 0, \
        ("sparse reset left an ungoverned suffix", p, d)
      rows.append((p, d["cvlhconf"], d["cvlhscore"],
                   d["cvlhsconfsum"], d["cvlhsconfwork"],
                   d["cvlhsextwork"]))

    #The inert complete pad must remain outside the peeled core.
    for k in ("cvlhsconfmx", "cvlhsconfwmx"):
      _CV_STATS[k] = 0
    before = {k: _CV_STATS[k] for k in
              ("cvlhconfok", "cvlhconffail", "cvlhsconfok",
               "cvlhsconffail", "cvlhsext")}
    replay("selfdomcv", 1, gen_padded_aturn(96), check_every=64)
    dpad = {k: _CV_STATS[k] - before[k] for k in before}
    nh = max(_LH["nmax"].values(), default=0)
    mh = max(_LH["mh"].values(), default=0)
    assert (nh, mh) == (195, 9410), (nh, mh)
    assert dpad == {"cvlhconfok": 1, "cvlhconffail": 0,
                    "cvlhsconfok": 1, "cvlhsconffail": 0,
                    "cvlhsext": 1}, dpad
    assert _CV_STATS["cvlhsconfmx"] == 286 \
        and _CV_STATS["cvlhsconfwmx"] == 955, \
      ("dense pad entered the sparse confirmation core",
       _CV_STATS["cvlhsconfmx"], _CV_STATS["cvlhsconfwmx"])

    #Exercise both benign and malign boundaries, then broad random coverage.
    #Sparse/full failure equality means the sparse extension missed no
    #benign case in the battery.
    before = {k: _CV_STATS[k] for k in
              ("cvlhconfok", "cvlhconffail",
               "cvlhsconfok", "cvlhsconffail")}
    replay("selfdomcv", 1, gen_mirror(64), check_every=1)
    dm = {k: _CV_STATS[k] - before[k] for k in before}
    assert dm == {"cvlhconfok": 1, "cvlhconffail": 1,
                  "cvlhsconfok": 1, "cvlhsconffail": 1}, dm

    before = {k: _CV_STATS[k] for k in
              ("cvlhconf", "cvlhconfok", "cvlhconffail",
               "cvlhsconf", "cvlhsconfok", "cvlhsconffail")}
    for seed in range(9500, 9500 + seeds):
      for n, steps in ((15, 800), (30, 800)):
        cases = (
            B.gen_ops(1, n, steps, seed=seed, add_prob=0.6),
            gen_build_teardown(1, n, 3 * n, seed),
            gen_ops_general(1, n, steps, seed=seed, add_prob=0.6),
            gen_build_teardown_general(1, n, 3 * n, seed),
            gen_ops_mostly_reducible(
                1, n, steps, seed=seed, add_prob=0.6),
            gen_ops_unreach(1, n, steps, seed=seed),
        )
        for ops in cases:
          replay("selfdomcv", 1, ops, check_every=1)
          total += len(ops)
    dr = {k: _CV_STATS[k] - before[k] for k in before}
    assert total == 60166, total
    assert dr["cvlhconf"] == dr["cvlhsconf"] \
        and dr["cvlhconfok"] == dr["cvlhsconfok"] \
        and dr["cvlhconffail"] == dr["cvlhsconffail"], dr
    assert dr["cvlhconf"] > 0, ("random confirmation path not exercised", dr)
  finally:
    for k, v in old.items():
      _LH[k] = v
  print("sparse-confirm candidate: round-48 counter defeated with one cold "
        "build; rows (p, confirmations, core heads, sparse edges, "
        "sparse-input work, incident-only reset work):")
  for row in rows:
    print(" ", row)
  print("dense-pad L=96: n_h=195, m_h=9410, sparse edges=286, "
        "peel+input work=955; mirror benign/malign boundary exact")
  print(f"random per-operation oracle: {total} operations; {dr}; OK")
  print("The sparse-extension test and complement-preserving local reset "
        "are exact.  This command makes no O(mn) claim: the formerly "
        "proposed global lifetime sum of incident(X_t) is refuted by "
        "--verify-incident-core-obstruction.")

def verify_causal_token_obstruction(ps=(1, 2, 3, 4)):
  """Refute constant causal-arc reuse for the direct sparse constructor.

  On the shared-turnstile family, confirming immediately at the first break
  produces A=ps+1 successful complement-preserving reinstalls and total core
  volume Ar-1.  With r=8p+32 and s=pr this is Theta(p^4), while the graph has
  Theta(p^3) arcs.  Since all but one root per event require a live causal arc,
  no assignment can give causal arcs globally constant multiplicity.
  """
  old = {
      k: _LH[k]
      for k in ("confirm", "sparseconf", "directconf", "tokcheck",
                "uncap", "stable", "localcomp")
  }
  _LH["confirm"] = True
  _LH["sparseconf"] = True
  _LH["directconf"] = True
  _LH["tokcheck"] = False
  _LH["uncap"] = False
  _LH["stable"] = False
  _LH["localcomp"] = False
  rows = []
  try:
    for p in ps:
      r = 8 * p + 32
      s = p * r
      keys = ("cvlhsconf", "cvlhsconfok", "cvlhsconffail",
              "cvlhscore", "cvlhsconfwork", "cvlhsextwork")
      before = {k: _CV_STATS[k] for k in keys}
      replay("selfdomcv", 1, gen_shared_turnstile_stall(p, r, s),
             check_every=64)
      d = {k: _CV_STATS[k] - before[k] for k in keys}
      A = p * s + 1
      n = 2 * p * r + 2 * p + 5
      m = p * (2 * s + 3 * r - 1) + 12
      assert d["cvlhsconf"] == d["cvlhsconfok"] == A \
          and d["cvlhsconffail"] == 0, (p, A, d)
      assert d["cvlhscore"] == A * r - 1, \
          ("direct core identity changed", p, d["cvlhscore"], A * r - 1)
      rows.append((p, n, m, A, d["cvlhscore"],
                   d["cvlhscore"] / m,
                   d["cvlhsconfwork"] / (m * n)))
  finally:
    for k, v in old.items(): _LH[k] = v
  print("causal-token obstruction (direct complement-preserving extension):")
  print("       p       n       m       A      sum|X|   sum|X|/m   work/(mn)")
  for p, n, m, A, core, ratio, wratio in rows:
    print(f"{p:8d}{n:8d}{m:8d}{A:8d}{core:13d}{ratio:12.4f}"
          f"{wratio:12.4f}")
  print("A=ps+1 and sum|X|=Ar-1 exactly; with r=8p+32, s=pr, "
        "sum|X|/m=Theta(p).  Therefore constant causal-arc multiplicity and "
        "the stronger sum|X|=O(m) lemma are false for this constructor.  "
        "The measured incident work remains Theta(mn) on this family; the "
        "separate reusable-selector verifier refutes the incident-core "
        "inequality itself.")

def verify_incident_core_obstruction(Ns=(4, 6, 8, 12, 16)):
  """Refute the lifetime incident-core inequality for direct extension.

  A fixed bank of N+2 anchored entries feeds N turnstile roots.  Whichever
  root loses its next bank arc activates one common N-vertex selector chain.
  A second anchored bank of N vertices has an arc into every common vertex,
  always on the noncausal side.  Thus these are not irrelevant outgoing
  updates: the exact sparse solver really does retain all N^2 of them.
  The fixed-complement constructor rotates the roots through all
  N(N+2-2)=N^2 benign strikes.  Hence m=Theta(N^2), n=Theta(N), but the exact
  incident bill is Theta(N^4), not O(mn)=O(N^3).

  This is an abstract flat-family trace, but every support arc is an ordinary
  derived sibling arc and every anchored head has its family-root edge.  The
  emitted order is checked after every deletion, and every reinstall is the
  repository's exact fixed-complement static constructor.
  """
  rows = []
  for N in Ns:
    S = N + 2
    entries = list(range(S))
    roots = list(range(S, S + N))
    core = list(range(S + N, S + 2 * N))
    bank = list(range(S + 2 * N, S + 3 * N))
    R = S + 3 * N
    children = entries + roots + core + bank + [R]
    anchored = set(entries + bank + [R])
    order = tuple([entries[0], roots[0], core[0]]
                  + roots[1:] + entries[1:] + core[1:] + bank + [R])
    edges = {(e, y) for e in entries for y in roots}
    edges |= {(y, core[0]) for y in roots}
    edges.add((R, core[0]))
    for i in range(1, N):
      edges.add((core[i - 1], core[i]))
      edges.add((R, core[i]))
    edges |= {(b, c) for b in bank for c in core}
    m0 = len(edges)
    n0 = len(children) + 1                  #the family root
    assert m0 == 2 * N * N + 5 * N - 1
    assert n0 == 4 * N + 4

    def split(cur_order):
      pos = {v: i for i, v in enumerate(cur_order)}
      lo = {v: set() for v in children}
      hi = {v: set() for v in children}
      for u, v in edges:
        (lo if pos[u] < pos[v] else hi)[v].add(u)
      return pos, lo, hi

    def check(cur_order):
      _, lo, hi = split(cur_order)
      assert all(c in anchored or (lo[c] and hi[c]) for c in children), \
        ("selector order is not low-high", N, cur_order)

    check(order)
    bill = volume = events = 0
    for stage, e in enumerate(entries[:-2]):
      for y in roots:
        edges.remove((e, y))
        _, lo, hi = split(order)
        active = {
            c for c in children
            if c not in anchored and (not lo[c] or not hi[c])
        }
        changed = True
        while changed:
          changed = False
          for c in children:
            if c in active or c in anchored:
              continue
            if lo[c] <= active or hi[c] <= active:
              active.add(c); changed = True
        expected = set(core + [y])
        assert active == expected, \
          ("selector core changed", N, stage, y, active, expected)
        fixed = [c for c in order if c not in active]
        sibs = {}
        for c in children:
          if c in active:
            sibs[c] = {u for u, v in edges if v == c}
          elif c in anchored:
            sibs[c] = set()
          else:
            low = next(u for u in lo[c] if u not in active)
            high = next(u for u in hi[c] if u not in active)
            sibs[c] = {low, high}
        new_order = _lh_solve_static(
            children, anchored, sibs, fixed=fixed)
        assert new_order is not None, \
          ("selector extension unexpectedly refused", N, stage, y)
        assert [c for c in new_order if c not in active] == fixed
        order = tuple(new_order)
        check(order)
        bill += sum(1 for u, v in edges
                    if u in active or v in active)
        volume += len(active)
        events += 1

    expected_events = N * N
    expected_volume = N * N * (N + 1)
    expected_bill = N * N * (2 * N * N + 7 * N + 1) // 2
    assert (events, volume, bill) == (
        expected_events, expected_volume, expected_bill), \
      ("selector closed form changed", N, events, volume, bill,
       expected_events, expected_volume, expected_bill)
    rows.append((N, n0, m0, events, volume, bill, bill / (m0 * n0)))

  print("incident-core obstruction (exact fixed-complement reinstalls):")
  print("       N       n       m     events      sum|X|"
        "        incident   incident/(mn)")
  for N, n, m, events, volume, bill, ratio in rows:
    print(f"{N:8d}{n:8d}{m:8d}{events:11d}{volume:13d}"
          f"{bill:16d}{ratio:16.6f}")
  print("n=4N+4, m=2N^2+5N-1, events=N^2, "
        "sum|X|=N^2(N+1), and "
        "sum|delta(X)|=N^2(2N^2+7N+1)/2.  Hence the last proposed "
        "incident-core inequality is false by a factor Theta(N).  "
        "A valid O(mn) repair must avoid reprocessing unchanged support "
        "arcs; no charging proof can close the current constructor.")

def verify_persistent_token_candidate(Ns=(4, 6, 8, 12, 16)):
  """Audit persistent two-support tokens and their exact repair boundary.

  A family certificate needs only two selected sibling arcs per unanchored
  head, one on each side of the maintained order.  Deleting any unselected
  arc cannot invalidate this sparse subgraph.  If a selected arc dies, the
  repair starts at its head and follows only reverse dependencies of the
  surviving selected tokens; complement tokens are retained verbatim.

  The reusable-selector family then has a robust tokenization: every
  amplifier head uses one permanent noncausal-bank token and the permanent
  terminal token.  An entry deletion moves only its turnstile target to the
  next entry gap and advances that target's two entry tokens.  This reduces
  the refuted Theta(N^4) incident rematerialization to O(mn) token/order
  work, without touching the dense amplifier bank after initialization.

  The five-head unit below pins the first exchange obligation.  Adding
  all current in-arcs of only the deleted token's head is not exact: one
  supporter's token must also be replaced.  Adaptive expansion to that
  supporter is exact on the unit.

  It is essential first to reuse the struck head's unchanged side
  reservoirs.  Even after that correction, however, the complete-family
  trace below makes the naive "expose every dominated supporter's full
  in-list" rule pay Theta(k^4), while m*n=Theta(k^3).  Thus the verifier
  certifies the token representation and defeats the reusable-selector
  obstruction, but also rejects full-list adaptive expansion as the final
  repair.  A successful continuation must reuse already exposed supporter
  input, not merely retain the two currently selected arcs.
  """
  #Exact smallest target-only exchange failure found by exhaustive search.
  children = tuple(range(5))
  anchored = {0, 1}
  full = {(u, v) for u in children for v in children if u != v}
  order = (0, 2, 3, 4, 1)
  tokens = {(0, 2), (4, 2), (0, 3), (4, 3), (3, 4), (1, 4)}
  deleted = (1, 4)
  post = full - {deleted}

  def solve(edges, fixed=None):
    sibs = {v: {u for u, w in edges if w == v} for v in children}
    return _lh_solve_static(children, anchored, sibs, fixed=fixed)

  def token_valid(cur_order, cur_tokens):
    pos = {v: i for i, v in enumerate(cur_order)}
    for v in children:
      if v in anchored:
        continue
      tails = [u for u, w in cur_tokens if w == v]
      assert len(tails) == 2, ("token multiplicity changed", v, tails)
      assert any(pos[u] < pos[v] for u in tails) \
          and any(pos[u] > pos[v] for u in tails), \
        ("tokens do not straddle", v, cur_order, tails)

  token_valid(order, tokens)
  assert solve(post) is not None, \
    "five-head exchange unit unexpectedly became malign"
  target_only = (tokens - {deleted}) | {
      (u, v) for u, v in post if v == deleted[1]
  }
  assert solve(target_only) is None, \
    "target-only token repair unexpectedly became exact"
  expanded = target_only | {(u, v) for u, v in post if v == 2}
  expanded_order = solve(expanded)
  assert expanded_order is not None, \
    "one-supporter adaptive expansion no longer repairs the unit"

  def family_solve(vs, roots, arcs):
    sibs = {v: {u for u, w in arcs if w == v} for v in vs}
    return _lh_solve_static(vs, roots, sibs)

  def select_tokens(vs, roots, arcs, cur_order, old=()):
    pos = {v: i for i, v in enumerate(cur_order)}
    old = set(old)
    out = set()
    for v in vs:
      if v in roots:
        continue
      low = [(u, v) for u, w in arcs if w == v and pos[u] < pos[v]]
      high = [(u, v) for u, w in arcs if w == v and pos[u] > pos[v]]
      assert low and high, ("flat order has no token pair", v, cur_order)
      low.sort(key=lambda e: (e not in old, e[0]))
      high.sort(key=lambda e: (e not in old, e[0]))
      out.add(low[0]); out.add(high[0])
    return out

  def adaptive(vs, roots, live, old_order, old_tokens, dead):
    """Exact reference repair; complexity is deliberately instrumented.

    Start with surviving tokens and all in-arcs of the struck head.  If the
    graph H is not flat, expose all in-arcs of every head B having a
    non-root dominator in H.  One expansion is enough whenever the full
    graph is flat.  Otherwise let d dominate x in the expanded graph and
    take a full d-avoiding root-x path.  The head of its last omitted arc
    is not in B; but the retained suffix and any H path avoiding d would
    contradict domination of x, so that head is dominated by d in H and
    is in B after all.  Conversely every exposed graph is a subgraph of
    the full graph.
    """
    y = dead[1]
    pos = {v: i for i, v in enumerate(old_order)}
    low = [(u, v) for u, v in live if v == y and pos[u] < pos[y]]
    high = [(u, v) for u, v in live if v == y and pos[u] > pos[y]]
    if low and high:
      #The full side reservoirs are maintained under the current order.
      #A selected-token death that leaves both reservoirs nonempty is a
      #constant-time token swap and needs no sparse solve or expansion.
      kept = {e for e in old_tokens if e != dead and e[1] != y}
      low.sort(); high.sort()
      return tuple(old_order), kept | {low[0], high[0]}, 0, 0, set()
    exposed = {y}
    sparse = (set(old_tokens) - {dead}) \
        | {(u, v) for u, v in live if v == y}
    volume = sum(1 for _, v in live if v == y)
    rounds = 0
    while True:
      rounds += 1
      new_order = family_solve(vs, roots, sparse)
      if new_order is not None:
        return tuple(new_order), select_tokens(
            vs, roots, sparse, new_order, old_tokens), \
            volume, rounds, set(exposed)
      #Identify every head having a non-root dominator in the current tiny
      #reference graph.  Direct failure reachability avoids relying on the
      #production LT oracle for a deliberately non-flat sparse intermediate.
      root = -1
      succ = {root: set(roots)}
      for v in vs:
        succ[v] = set()
      for u, v in sparse:
        succ[u].add(v)
      bad = set()
      for d in vs:
        seen = {root}
        stack = [root]
        while stack:
          u = stack.pop()
          for v in succ[u]:
            if v == d or v in seen:
              continue
            seen.add(v); stack.append(v)
        bad |= set(vs) - seen - {d}
      bad -= exposed
      if not bad:
        return None, None, volume, rounds, set(exposed)
      exposed |= bad
      for v in bad:
        incoming = {(u, w) for u, w in live if w == v}
        volume += len(incoming)
        sparse |= incoming

  #Run the adaptive rule on the exact exchange unit as well as checking its
  #three static boundary states above.  It must discover the supporter
  #expansion and agree with the full graph.
  ad_order, ad_tokens, ad_volume, ad_rounds, ad_exposed = adaptive(
      children, anchored, post, order, tokens, deleted)
  assert ad_order is not None and ad_tokens is not None
  assert ad_rounds == 2 and ad_volume == 11, \
    ("adaptive exchange trace changed", ad_volume, ad_rounds)
  assert ad_exposed == {2, 3, 4}, \
    ("adaptive exchange exposed-head set changed", ad_exposed)

  rng = random.Random(60177)
  random_ops = random_hits = random_expansions = random_volume = 0
  for k in range(5, 8):
    vs = tuple(range(k))
    roots = {0, 1}
    for trial in range(10):
      live = {
          (u, v) for u in vs for v in vs
          if u != v and rng.random() < 0.62
      }
      initial = family_solve(vs, roots, live)
      if initial is None:
        continue
      cur_order = tuple(initial)
      cur_tokens = select_tokens(vs, roots, live, cur_order)
      stream = list(live)
      rng.shuffle(stream)
      for dead in stream:
        live.remove(dead)
        random_ops += 1
        oracle = family_solve(vs, roots, live)
        if dead not in cur_tokens:
          assert oracle is not None, \
            ("unselected deletion invalidated a flat token subgraph",
             k, trial, dead)
          continue
        random_hits += 1
        new_order, new_tokens, volume, rounds, _ = adaptive(
            vs, roots, live, cur_order, cur_tokens, dead)
        random_volume += volume
        if rounds > 1:
          random_expansions += 1
        assert (new_order is None) == (oracle is None), \
          ("adaptive token repair disagrees with full flatness",
           k, trial, dead, volume, rounds)
        if oracle is not None:
          assert rounds <= 2, \
            ("benign adaptive repair needed a second expansion",
             k, trial, dead, volume, rounds)
        if new_order is None:
          break
        cur_order, cur_tokens = new_order, new_tokens

  complete_rows = []
  for k in range(6, 17):
    vs = tuple(range(k))
    roots = {0, 1}
    live = {(u, v) for u in vs for v in vs if u != v}
    m_init = len(live)
    cur_order = tuple([0] + list(range(2, k)) + [1])
    cur_tokens = select_tokens(vs, roots, live, cur_order)
    events = volume = cached_volume = max_rounds = 0
    block_cache = set()
    def strike(dead, expected_cost, expected_exposed):
      nonlocal live, cur_order, cur_tokens
      nonlocal events, volume, cached_volume, max_rounds
      assert dead in cur_tokens, \
        ("explicit complete-family strike is not selected", k, dead)
      trial_live = live - {dead}
      assert family_solve(vs, roots, trial_live) is not None, \
        ("explicit complete-family strike became malign", k, dead)
      result = adaptive(
          vs, roots, trial_live, cur_order, cur_tokens, dead)
      new_order, new_tokens, cost, rounds, exposed = result
      assert new_order is not None and new_tokens is not None
      assert (cost, exposed) == (expected_cost, set(expected_exposed)), \
        ("explicit complete-family phase identity changed",
         k, dead, cost, exposed, expected_cost, set(expected_exposed))
      live, cur_order, cur_tokens = trial_live, new_order, new_tokens
      events += 1
      volume += cost
      max_rounds = max(max_rounds, rounds)
      trigger = dead[1]
      for v in exposed:
        if (trigger, v) in block_cache:
          continue
        block_cache.add((trigger, v))
        cached_volume += sum(1 for _, w in live if w == v)

    #An explicit, parameterized selected-token schedule.  The first two
    #phases pivot on anchored heads 1 and 2; the triangular phase then
    #pivots on k-1 down to 5.  A direct induction through the emitted
    #orders gives the asserted exposure of each strike.
    strike((1, k - 1), k - 2, {k - 1})
    for j in range(3, k - 1):
      strike((1, j), k - 2, {j})

    all_supporters = set(range(3, k))
    strike((2, k - 2), (k - 3) * (k - 2) - 1, all_supporters)
    for j in range(3, k - 3):
      strike((2, j), k - 3, {j})
    strike((2, k - 3),
           (k - 3) * (k - 2) - (k - 4), all_supporters)

    for a in range(k - 1, 4, -1):
      exposed = set(range(3, a))
      for j in range(3, a - 1):
        strike((a, j), (a - 3) * (a - 2) - j + 2, exposed)

    #The remaining selected arcs can all be consumed from unchanged
    #same-side reservoirs, so this half of the trace has zero exposure.
    for y in range(k - 1, 3, -1):
      strike((0, y), 0, set())
      for a in range(3, y - 1):
        strike((a, y), 0, set())
    strike((0, 2), 0, set())
    for a in range(3, k - 1):
      strike((a, 2), 0, set())

    assert events == (k - 2) * (k - 3), \
      ("complete-family selected-hit count changed", k, events)
    exposure_closed = (
        (k - 3) * (3 * k**3 - 35 * k**2 + 180 * k - 316) // 12)
    assert volume == exposure_closed, \
      ("complete-family exposure identity changed",
       k, volume, exposure_closed)
    cached_closed = (
        (2 * k**3 - 23 * k**2 + 103 * k - 168) // 2)
    pair_closed = k**2 - 8 * k + 19
    assert (cached_volume, len(block_cache)) == (
        cached_closed, pair_closed), \
      ("complete-family pair-persistent identity changed",
       k, cached_volume, len(block_cache),
       cached_closed, pair_closed)
    assert cached_volume <= m_init * k, \
      ("pair-persistent block account exceeded m*k",
       k, cached_volume, m_init * k)
    work = m_init + k * events + volume
    complete_rows.append((
        k, m_init, events, volume, cached_volume, len(block_cache),
        max_rounds, work,
        work / (m_init * (k + 1))))

  rows = []
  for N in Ns:
    S = N + 2
    entries = list(range(S))
    roots = list(range(S, S + N))
    core = list(range(S + N, S + 2 * N))
    bank = list(range(S + 2 * N, S + 3 * N))
    R = S + 3 * N
    all_children = entries + roots + core + bank + [R]
    all_anchored = set(entries + bank + [R])
    edges = {(e, y) for e in entries for y in roots}
    edges |= {(y, core[0]) for y in roots}
    edges.add((R, core[0]))
    for i in range(1, N):
      edges.add((core[i - 1], core[i]))
      edges.add((R, core[i]))
    edges |= {(b, c) for b in bank for c in core}
    m0 = len(edges)
    n0 = len(all_children) + 1
    assert (n0, m0) == (4 * N + 4, 2 * N * N + 5 * N - 1)

    gap = {y: 0 for y in roots}
    selected = {
        (entries[0], y) for y in roots
    } | {
        (entries[1], y) for y in roots
    } | {
        (bank[0], c) for c in core
    } | {
        (R, c) for c in core
    }

    def current_order():
      out = []
      for j, e in enumerate(entries):
        out.append(e)
        out.extend(y for y in roots if gap[y] == j)
      out.extend(bank)
      out.extend(core)
      out.append(R)
      return tuple(out)

    def check_selector_tokens():
      cur = current_order()
      pos = {v: i for i, v in enumerate(cur)}
      assert len(cur) == len(all_children) and len(set(cur)) == len(cur)
      assert selected <= edges
      for v in all_children:
        if v in all_anchored:
          continue
        tails = [u for u, w in selected if w == v]
        assert len(tails) == 2, (N, v, tails)
        assert any(pos[u] < pos[v] for u in tails) \
            and any(pos[u] > pos[v] for u in tails), \
          ("selector token order broke", N, v, cur, tails)

    check_selector_tokens()
    events = 0
    for stage, e in enumerate(entries[:-2]):
      for y in roots:
        dead = (e, y)
        assert dead in selected
        edges.remove(dead)
        selected.remove(dead)
        #No amplifier token names a turnstile head.  The reverse-token
        #closure is therefore exactly {y}; the common dense core is reused.
        assert not any(u == y and v in core for u, v in selected)
        gap[y] = stage + 1
        selected.add((entries[stage + 2], y))
        check_selector_tokens()
        events += 1
    assert events == N * N
    work = m0 + events * n0
    rows.append((N, n0, m0, events, work, work / (m0 * n0)))

  print("persistent two-support token boundary:")
  print("  five-head exact exchange: target-only input refuses; "
        "expanding supporter 2 succeeds")
  print(f"  adaptive reference: {ad_rounds} exposure rounds, "
        f"{ad_volume} in-arc probes; exact full-family agreement")
  print(f"  random adaptive oracle: {random_ops} deletions, {random_hits} "
        f"selected-token hits, {random_expansions} multi-round expansions, "
        f"{random_volume} exposed in-arcs; zero flatness disagreements")
  print("  reservoir-aware complete-family token strikes "
        "(k, m, events, raw exposure, pair-cached exposure, cached pairs, "
        "max rounds, raw work, raw work/(m*n)):")
  for row in complete_rows:
    print("   ", row)
  print("       N       n       m     events     token work      work/(mn)")
  for N, n, m, events, work, ratio in rows:
    print(f"{N:8d}{n:8d}{m:8d}{events:11d}{work:15d}{ratio:15.6f}")
  print("The reusable selector is reduced from Theta(N^4) repeated incident "
        "materialization to m+N^2*n=O(mn): its dense amplifier input is "
        "read once and represented thereafter by 2N stable tokens.  "
        "The global repair still is not closed: even after constant-time "
        "same-side replacement, naive supporter full-list expansion has "
        "exposure "
        "(k-3)(3k^3-35k^2+180k-316)/12=Theta(k^4), versus "
        "m*n=Theta(k^3).  The next constructor must persist and reuse "
        "supporter input, rather than expose the same live list again.")

def verify_bounded_use_token_candidate(ks=(5, 6, 7)):
  """Try to refute a one-use exchange discipline on complete flat families.

  A live selected token may be retained, and a never-before-selected live arc
  may enter the next two-token certificate.  A selected token that is dropped
  while still live is burned: it can never be selected again.  Thus a
  successful lifetime would use every input arc at most once and would give
  the bounded-use ledger sought after Round 61.

  The exact search enumerates all orders.  For a fixed order the two token
  choices of distinct heads are independent, so the cheapest low/high pair
  is selected head by head.  The adversary repeatedly deletes the current
  selected arc whose deletion leaves the full graph flat but forces the
  largest number of fresh tokens at the next exact repair.  This is a
  falsification probe, not a proof even if a finite row survives.
  """
  import itertools

  def solve(vs, roots, live):
    sibs = {v: {u for u, w in live if w == v} for v in vs}
    return _lh_solve_static(vs, roots, sibs)

  def find_one_use(vs, roots, live, current, used):
    allowed = (set(current) & set(live)) | (set(live) - set(used))
    best = None
    for order in itertools.permutations(vs):
      pos = {v: i for i, v in enumerate(order)}
      chosen = set()
      fresh = dropped = 0
      ok = True
      for v in vs:
        if v in roots:
          continue
        low = [(u, v) for u, w in allowed
               if w == v and pos[u] < pos[v]]
        high = [(u, v) for u, w in allowed
                if w == v and pos[u] > pos[v]]
        if not low or not high:
          ok = False
          break
        low.sort(key=lambda e: (e not in current, e))
        high.sort(key=lambda e: (e not in current, e))
        chosen.add(low[0])
        chosen.add(high[0])
      if not ok:
        continue
      fresh = len(chosen - used)
      dropped = len((set(current) & set(live)) - chosen)
      key = (fresh, dropped, order, tuple(sorted(chosen)))
      if best is None or key < best[0]:
        best = (key, tuple(order), chosen)
    if best is None:
      return None
    return best[1], best[2], best[0][0], best[0][1]

  #The exact five-head target-only obstruction forces a live-token exchange.
  #After that exchange an adversary may delete every unselected fresh arc,
  #leaving the burned token as the sole replacement for a new selected token.
  #Search that two-step boundary exhaustively before running the denser
  #complete-family stress rows.
  fvs = tuple(range(5))
  froots = {0, 1}
  ffull = {(u, v) for u in fvs for v in fvs if u != v}
  forder = (0, 2, 3, 4, 1)
  ftokens = {(0, 2), (4, 2), (0, 3), (4, 3), (3, 4), (1, 4)}
  fdead = (1, 4)
  frepair = find_one_use(
      fvs, froots, ffull - {fdead}, ftokens - {fdead}, ftokens)
  assert frepair is not None
  _, ftokens2, _, fdropped_count = frepair
  fdropped = (ftokens - {fdead}) - set(ftokens2)
  assert fdropped_count == len(fdropped) and fdropped, \
    ("five-head exchange no longer burns a live token", frepair, fdropped)
  fused = set(ftokens) | set(ftokens2)
  two_step = None
  for second_dead in sorted(ftokens2):
    #All unused arcs can be deleted harmlessly while ftokens2 survives.
    #Keep only the current certificate and the already-burned live tokens.
    thin_live = set(ftokens2) | set(fdropped)
    post = thin_live - {second_dead}
    if solve(fvs, froots, post) is None:
      continue
    retry = find_one_use(
        fvs, froots, post, set(ftokens2) - {second_dead}, fused)
    if retry is None:
      two_step = (second_dead, tuple(sorted(fdropped)),
                  tuple(sorted(ftokens2)), tuple(frepair[0]))
      break
  assert two_step is not None, \
    "five-head two-strike one-use obstruction disappeared"

  rows = []
  for k in ks:
    vs = tuple(range(k))
    roots = {0, 1}
    live = {(u, v) for u in vs for v in vs if u != v}
    initial_order = tuple([0] + list(range(2, k)) + [1])
    initial_tokens = set()
    pos = {v: i for i, v in enumerate(initial_order)}
    for v in vs:
      if v in roots:
        continue
      low = sorted((u, v) for u, w in live
                   if w == v and pos[u] < pos[v])
      high = sorted((u, v) for u, w in live
                    if w == v and pos[u] > pos[v])
      initial_tokens.add(low[0])
      initial_tokens.add(high[0])
    order = initial_order
    tokens = initial_tokens
    used = set(tokens)
    repairs = burned = 0
    failed = None
    while True:
      choices = []
      for dead in sorted(tokens):
        trial_live = live - {dead}
        if solve(vs, roots, trial_live) is None:
          continue
        candidate = find_one_use(
            vs, roots, trial_live, tokens - {dead}, used)
        if candidate is None:
          choices.append((10**9, dead, None))
        else:
          _, _, fresh, dropped = candidate
          choices.append((fresh + dropped, dead, candidate))
      if not choices:
        break
      _, dead, candidate = max(choices, key=lambda z: (z[0], z[1]))
      live.remove(dead)
      if candidate is None:
        failed = dead
        break
      order, new_tokens, fresh, dropped = candidate
      burned += dropped
      tokens = set(new_tokens)
      used |= tokens
      repairs += 1
      assert tokens <= live
      assert len(tokens) == 2 * (k - len(roots))
      p = {v: i for i, v in enumerate(order)}
      for v in vs:
        if v in roots:
          continue
        tails = [u for u, w in tokens if w == v]
        assert any(p[u] < p[v] for u in tails)
        assert any(p[u] > p[v] for u in tails)
    rows.append((k, k * (k - 1), repairs, len(used), burned, failed,
                 len(live)))

  print("bounded-use token falsification probe "
        "(complete families, exact all-order repair):")
  print("  five-head forced exchange:", two_step)
  print("       k       m   repairs      used    burned"
        "      failed    live")
  for row in rows:
    k, m, repairs, used, burned, failed, live = row
    print(f"{k:8d}{m:8d}{repairs:10d}{used:10d}{burned:10d}"
          f"{str(failed):>12}{live:8d}")
  if two_step is not None or any(row[5] is not None for row in rows):
    print("The one-use exchange discipline is false on the displayed exact "
          "trace: the full family remains flat but every certificate needs "
          "a previously burned live arc.")
  else:
    print("No complete-family counterexample was found in this finite probe. "
          "This is evidence only; a general exchange lemma is still needed.")

def verify_single_relocation_candidate(seeds=4000, ks=(5, 6, 7, 8)):
  """Attack the claim that only the struck head ever needs to move.

  If every benign deletion admitted a low-high order obtained by relocating
  only its head in the old order, repair would take at most n adjacent swaps.
  Side buckets can be updated in O(1) per adjacent swap because only the two
  swapped endpoints change relative order.  The resulting O(n)-per-deletion
  implementation would close O(mn) time in linear space.

  This verifier searches random exact flat families and checks every benign
  deletion that invalidates the emitted old order.  A reported witness is a
  mathematical counterexample: the full post-deletion graph is flat, but all
  n positions of the struck head fail while the other heads stay fixed.
  """
  rng = random.Random(62001)

  def solve(vs, roots, arcs):
    sibs = {v: {u for u, w in arcs if w == v} for v in vs}
    return _lh_solve_static(vs, roots, sibs)

  def valid(order, roots, arcs):
    pos = {v: i for i, v in enumerate(order)}
    for v in order:
      if v in roots:
        continue
      tails = [u for u, w in arcs if w == v]
      if not any(pos[u] < pos[v] for u in tails):
        return False
      if not any(pos[u] > pos[v] for u in tails):
        return False
    return True

  checked = invalidated = 0
  witness = None
  for k in ks:
    vs = tuple(range(k))
    roots = {0, 1}
    for trial in range(seeds):
      prob = rng.uniform(0.28, 0.82)
      arcs = {(u, v) for u in vs for v in vs
              if u != v and rng.random() < prob}
      old = solve(vs, roots, arcs)
      if old is None:
        continue
      old = tuple(old)
      for dead in sorted(arcs):
        post = arcs - {dead}
        oracle = solve(vs, roots, post)
        if oracle is None:
          continue
        checked += 1
        if valid(old, roots, post):
          continue
        invalidated += 1
        y = dead[1]
        fixed = [v for v in old if v != y]
        repairs = []
        for gap in range(len(fixed) + 1):
          candidate = tuple(fixed[:gap] + [y] + fixed[gap:])
          if valid(candidate, roots, post):
            repairs.append(candidate)
        if not repairs:
          witness = (k, trial, tuple(sorted(roots)), old, dead,
                     tuple(sorted(post)), tuple(oracle))
          break
      if witness is not None:
        break
    if witness is not None:
      break

  print("single-head relocation falsification probe:")
  print(f"  {checked} benign deletions checked; "
        f"{invalidated} invalidated their old order")
  if witness is None:
    print("  no counterexample found (finite evidence only)")
  else:
    k, trial, roots, old, dead, post, oracle = witness
    print(f"  COUNTEREXAMPLE k={k} trial={trial} roots={roots}")
    print(f"  old order={old}; delete={dead}; one valid new order={oracle}")
    print(f"  post arcs={post}")
    print("  every relocation of the struck head with the complement fixed "
          "is invalid")
  assert witness is not None, \
    "single-head relocation counterexample disappeared"

def verify_repair_distance_candidate(seeds=300, ks=(5, 6, 7)):
  """Measure the exact nearest valid order after one benign deletion.

  Adjacent swaps are the right implementation unit: swapping adjacent heads
  changes the side of only arcs between that pair, so all full-graph support
  buckets update in O(1).  A universal O(n) nearest-order lemma would
  therefore give O(n) exact certificate repair per deletion without scanning
  supporter in-lists.  This probe enumerates every order at the small sizes
  and reports the maximum exact Kendall distance.
  """
  import itertools
  rng = random.Random(62002)

  def solve(vs, roots, arcs):
    sibs = {v: {u for u, w in arcs if w == v} for v in vs}
    return _lh_solve_static(vs, roots, sibs)

  def valid(order, roots, arcs):
    pos = {v: i for i, v in enumerate(order)}
    for v in order:
      if v in roots:
        continue
      lo = hi = False
      for u, w in arcs:
        if w != v:
          continue
        lo |= pos[u] < pos[v]
        hi |= pos[u] > pos[v]
      if not lo or not hi:
        return False
    return True

  def kendall(a, b):
    bp = {v: i for i, v in enumerate(b)}
    seq = [bp[v] for v in a]
    return sum(seq[i] > seq[j] for i in range(len(seq))
               for j in range(i + 1, len(seq)))

  checked = invalidated = 0
  maximum = (-1, None)
  superlinear = None
  for k in ks:
    vs = tuple(range(k))
    roots = {0, 1}
    perms = list(itertools.permutations(vs))
    for trial in range(seeds):
      prob = rng.uniform(0.28, 0.82)
      arcs = {(u, v) for u in vs for v in vs
              if u != v and rng.random() < prob}
      old = solve(vs, roots, arcs)
      if old is None:
        continue
      old = tuple(old)
      for dead in sorted(arcs):
        post = arcs - {dead}
        if solve(vs, roots, post) is None:
          continue
        checked += 1
        if valid(old, roots, post):
          continue
        invalidated += 1
        nearest = None
        nearest_order = None
        for candidate in perms:
          d = kendall(old, candidate)
          if nearest is not None and d >= nearest:
            continue
          if valid(candidate, roots, post):
            nearest = d
            nearest_order = candidate
        assert nearest is not None
        record = (k, trial, old, dead, nearest_order,
                  tuple(sorted(post)))
        if nearest > maximum[0]:
          maximum = (nearest, record)
        if nearest > k:
          superlinear = (nearest, record)
          break
      if superlinear is not None:
        break
    if superlinear is not None:
      break

  print("nearest-order repair-distance probe:")
  print(f"  {checked} benign deletions; {invalidated} invalid old orders")
  print(f"  maximum exact Kendall distance={maximum[0]}")
  print(f"  witness={maximum[1]}")
  if superlinear is None:
    print("  no distance > n found (finite evidence only)")
  else:
    print("  found distance > n; the proposed n-swap lemma is false")
  assert superlinear is not None, \
    "nearest-order distance > n witness disappeared"

def verify_monotone_history_candidate(ks=range(6, 17)):
  """Separate persistent-input space from dynamic-certificate time.

  Three exact probes close off attractive shortcuts to the Round-62
  obligation.

  * Lexicographically least low-high orders need not move monotonically:
    one nested five-head deletion trace flips the same pair twice.
  * Keeping two or three supporters on each side is not an exact
    single-deletion certificate, even when every current in-arc of the
    struck head is added before the solve.
  * Keeping every ever-exposed live arc *does* use only O(m) space and makes
    the number of newly learned arcs linear.  It is not by itself a dynamic
    certificate: the complete-family trace still makes a from-scratch solve
    scan Theta(k^4) retained input versus m*n=Theta(k^3).

  The last probe is constructive evidence for monotone input retention, but
  its explicit scan identity prevents it from being mistaken for the desired
  O(mn) algorithm.
  """
  import itertools

  def valid(order, roots, arcs):
    pos = {v: i for i, v in enumerate(order)}
    for v in order:
      if v in roots:
        continue
      tails = [u for u, w in arcs if w == v]
      if not any(pos[u] < pos[v] for u in tails):
        return False
      if not any(pos[u] > pos[v] for u in tails):
        return False
    return True

  def family_solve(vs, roots, arcs):
    sibs = {v: {u for u, w in arcs if w == v} for v in vs}
    return _lh_solve_static(vs, roots, sibs)

  #The feasible-order sets are nested, but choosing their lexicographic
  #minimum does not encode a monotone history.
  cvs = tuple(range(5))
  croots = {0, 1}
  c0 = {
      (0, 1), (0, 2), (0, 3), (0, 4),
      (1, 0), (1, 2), (1, 3), (1, 4),
      (2, 1), (2, 3), (2, 4),
      (3, 0), (3, 4),
      (4, 0), (4, 1), (4, 2), (4, 3),
  }
  c1 = c0 - {(1, 4)}
  c2 = c1 - {(0, 2)}
  perms = tuple(itertools.permutations(cvs))
  lex = tuple(min(q for q in perms if valid(q, croots, arcs))
              for arcs in (c0, c1, c2))
  assert lex == (
      (0, 2, 3, 4, 1),
      (0, 2, 4, 3, 1),
      (0, 3, 4, 2, 1),
  ), ("canonical-order witness changed", lex)
  pair_bits = tuple(q.index(3) < q.index(4) for q in lex)
  assert pair_bits == (True, False, True)

  #Constant side redundancy does not repair the sparse-certificate boundary.
  redundant_witnesses = (
      (2, (0, 4, 3, 2, 1), (0, 4), {
          (0, 1), (0, 2), (0, 4),
          (1, 0), (1, 2), (1, 3), (1, 4),
          (2, 1), (2, 3), (2, 4),
          (3, 0), (3, 1), (3, 2), (3, 4),
          (4, 2), (4, 3),
      }),
      (3, (0, 3, 5, 4, 2, 1), (0, 3), {
          (0, 1), (0, 2), (0, 3),
          (1, 0), (1, 2), (1, 5),
          (2, 0), (2, 1), (2, 3), (2, 4),
          (3, 1), (3, 2), (3, 5),
          (4, 0), (4, 1), (4, 2), (4, 3), (4, 5),
          (5, 0), (5, 2), (5, 4),
      }),
  )
  redundancy_rows = []
  for redundancy, old_order, dead, arcs in redundant_witnesses:
    vs = tuple(range(len(old_order)))
    roots = {0, 1}
    assert valid(old_order, roots, arcs)
    pos = {v: i for i, v in enumerate(old_order)}
    tokens = set()
    for v in vs:
      if v in roots:
        continue
      tails = [u for u, w in arcs if w == v]
      low = sorted(
          (u for u in tails if pos[u] < pos[v]),
          key=pos.get, reverse=True)
      high = sorted(
          (u for u in tails if pos[u] > pos[v]), key=pos.get)
      tokens |= {(u, v) for u in low[:redundancy]}
      tokens |= {(u, v) for u in high[:redundancy]}
    assert dead in tokens
    post = arcs - {dead}
    sparse = (tokens - {dead}) | {
        edge for edge in post if edge[1] == dead[1]
    }
    assert family_solve(vs, roots, post) is not None
    assert family_solve(vs, roots, sparse) is None, \
      ("constant-redundancy witness became exact", redundancy)
    redundancy_rows.append((
        redundancy, len(vs), len(arcs), len(tokens), len(sparse)))

  def select_tokens(vs, roots, arcs, order, old=()):
    pos = {v: i for i, v in enumerate(order)}
    old = set(old)
    out = set()
    for v in vs:
      if v in roots:
        continue
      low = [(u, v) for u, w in arcs
             if w == v and pos[u] < pos[v]]
      high = [(u, v) for u, w in arcs
              if w == v and pos[u] > pos[v]]
      if not low or not high:
        return None
      low.sort(key=lambda e: (e not in old, e))
      high.sort(key=lambda e: (e not in old, e))
      out |= {low[0], high[0]}
    return out

  def repair_history(vs, roots, live, old_order, old_tokens,
                     old_history, dead):
    """Exact monotone-history reference with separately metered scans."""
    history = (set(old_history) - {dead}) & live
    new_arcs = set()
    y = dead[1]
    pos = {v: i for i, v in enumerate(old_order)}
    low = [(u, v) for u, v in live
           if v == y and pos[u] < pos[y]]
    high = [(u, v) for u, v in live
            if v == y and pos[u] > pos[y]]
    if low and high:
      kept = {e for e in old_tokens if e != dead and e[1] != y}
      pair = {min(low), min(high)}
      new_arcs |= pair - history
      history |= pair
      return (tuple(old_order), kept | pair, history,
              len(new_arcs), 0, 0)

    incoming = {(u, v) for u, v in live if v == y}
    new_arcs |= incoming - history
    history |= incoming
    scan_volume = rounds = 0
    while True:
      rounds += 1
      scan_volume += len(history)
      new_order = family_solve(vs, roots, history)
      if new_order is not None:
        new_tokens = select_tokens(
            vs, roots, history, tuple(new_order), old_tokens)
        assert new_tokens is not None
        return (tuple(new_order), new_tokens, history,
                len(new_arcs), scan_volume, rounds)

      root = -1
      succ = {root: set(roots)}
      for v in vs:
        succ[v] = set()
      for u, v in history:
        succ[u].add(v)
      bad = set()
      for d in vs:
        seen = {root}
        stack = [root]
        while stack:
          u = stack.pop()
          for v in succ[u]:
            if v == d or v in seen:
              continue
            seen.add(v)
            stack.append(v)
        bad |= set(vs) - seen - {d}
      add = {(u, v) for u, v in live if v in bad}
      delta = add - history
      if not delta:
        return None
      new_arcs |= delta
      history |= delta

  history_rows = []
  for k in ks:
    vs = tuple(range(k))
    roots = {0, 1}
    live = {(u, v) for u in vs for v in vs if u != v}
    m_init = len(live)
    order = tuple([0] + list(range(2, k)) + [1])
    tokens = select_tokens(vs, roots, live, order)
    assert tokens is not None
    history = set(tokens)
    events = learned = scans = 0

    def strike(dead):
      nonlocal live, order, tokens, history
      nonlocal events, learned, scans
      assert dead in tokens, \
        ("history schedule arc is not selected", k, dead)
      trial = live - {dead}
      assert family_solve(vs, roots, trial) is not None, \
        ("history schedule became malign", k, dead)
      result = repair_history(
          vs, roots, trial, order, tokens, history, dead)
      assert result is not None
      order, tokens, history, new_count, scan_count, _ = result
      live = trial
      learned += new_count
      scans += scan_count
      events += 1

    #Use the same selected-token schedule as the Round-61 complete family.
    strike((1, k - 1))
    for j in range(3, k - 1):
      strike((1, j))
    strike((2, k - 2))
    for j in range(3, k - 3):
      strike((2, j))
    strike((2, k - 3))
    for a in range(k - 1, 4, -1):
      for j in range(3, a - 1):
        strike((a, j))
    for y in range(k - 1, 3, -1):
      strike((0, y))
      for a in range(3, y - 1):
        strike((a, y))
    strike((0, 2))
    for a in range(3, k - 1):
      strike((a, 2))

    events_closed = (k - 2) * (k - 3)
    scans_closed = (
        (k - 2) * (3 * k**3 - 24 * k**2 + 69 * k - 80) // 8)
    assert (events, learned, scans) == (
        events_closed, events_closed, scans_closed), \
      ("monotone-history identity changed",
       k, events, learned, scans, events_closed, scans_closed)
    assert len(history) == 2 * (k - 2)
    history_rows.append((
        k, m_init, events, learned, scans,
        scans / (m_init * (k + 1))))

  print("monotone-history / constant-redundancy audit:")
  print("  lexicographic canonical orders:", lex,
        " pair(3,4)=", pair_bits)
  print("  exact side-redundancy failures "
        "(tokens/side, heads, arcs, tokens, sparse arcs):")
  for row in redundancy_rows:
    print("   ", row)
  print("  retained-input complete trace "
        "(k, m, events, newly learned, static scan volume, scan/(m*n)):")
  for row in history_rows:
    print("   ", row)
  print("Retaining learned arcs uses O(m) space and the trace learns only "
        "(k-2)(k-3) new arcs.  A from-scratch solve still scans "
        "(k-2)(3k^3-24k^2+69k-80)/8=Theta(k^4), versus "
        "m*n=Theta(k^3).  Persistence is necessary but is not a "
        "deletion-dynamic sparse dominator certificate.")

def verify_oriented_token_candidate():
  """Exact refutation of one-use *oriented* support states.

  Round 62 burns a physical arc when it leaves the selected certificate.
  That is stronger than necessary.  A selected incoming arc (u,v) really
  records one of two precedence states: u<v when it is a low token, and v<u
  when it is a high token.  The Round-62 trace retires (4,3) as a high token
  and later needs it as a low token, so it does not refute one admission per
  oriented state.

  This verifier solves the finite adversarial deletion game exactly on every
  five-head flat family with two anchored heads.  The algorithm chooses its
  initial certificate.  The adversary then deletes any live physical arc for
  which the post-deletion family is still flat, and the algorithm may choose
  any new certificate, subject to the rule that a retired oriented state may
  never re-enter.  A state that remains selected is free; deleting a physical
  arc removes both orientations.

  All 1,150 feasible five-head initial graphs are winning.  Seven heads are
  different.  The second game below gives three forced betweenness triples
  and only eight deletable arcs.  It even allows unlimited reuse of every
  non-forced token and remembers only whether each forced triple has already
  reversed.  Exact backward induction rejects all eight initial orientations:
  the adversary can force some triple to reverse twice, which reuses both
  forced arcs' initial oriented states.  Since this relaxed game is losing,
  the requested cap-one token game is losing as well.
  """
  import itertools
  from functools import lru_cache

  k = 5
  vertices = tuple(range(k))
  anchored = {0, 1}
  heads = tuple(v for v in vertices if v not in anchored)
  #Arcs entering anchored heads never impose a flat-family low-high
  #constraint, so the exact game omits them.
  edges = tuple((u, v) for v in heads for u in vertices if u != v)
  edge_id = {edge: i for i, edge in enumerate(edges)}
  permutations = tuple(itertools.permutations(vertices))

  @lru_cache(None)
  def certificates(live):
    """All minimum two-token certificates, encoded as oriented-state bits."""
    out = set()
    for order in permutations:
      pos = {v: i for i, v in enumerate(order)}
      choices = []
      for v in heads:
        low = tuple(
            2 * edge_id[(u, v)]
            for u in vertices
            if u != v and live & (1 << edge_id[(u, v)])
            and pos[u] < pos[v])
        high = tuple(
            2 * edge_id[(u, v)] + 1
            for u in vertices
            if u != v and live & (1 << edge_id[(u, v)])
            and pos[u] > pos[v])
        if not low or not high:
          break
        choices.append((low, high))
      else:
        partial = (0,)
        for low, high in choices:
          partial = tuple(
              mask | (1 << a) | (1 << b)
              for mask in partial for a in low for b in high)
        out.update(partial)
    return tuple(sorted(out))

  def allowed(cert, current, used):
    fresh = cert & ~current
    while fresh:
      bit = fresh & -fresh
      if used[bit.bit_length() - 1]:
        return False
      fresh -= bit
    return True

  def advance(cert, current, used):
    out = list(used)
    fresh = cert & ~current
    while fresh:
      bit = fresh & -fresh
      out[bit.bit_length() - 1] = 1
      fresh -= bit
    return tuple(out)

  calls = 0

  @lru_cache(None)
  def win(live, current, used):
    """True iff the algorithm wins against every benign next deletion."""
    nonlocal calls
    calls += 1
    for eid in range(len(edges)):
      bit = 1 << eid
      if not live & bit:
        continue
      post = live ^ bit
      replies = certificates(post)
      if not replies:                 #malign deletion: outside this game
        continue
      for cert in replies:
        if allowed(cert, current, used) and \
            win(post, cert, advance(cert, current, used)):
          break
      else:
        return False
    return True

  @lru_cache(None)
  def lex_win(live, current, used):
    """The first allowed encoded certificate; deliberately non-anticipating."""
    for eid in range(len(edges)):
      bit = 1 << eid
      if not live & bit:
        continue
      post = live ^ bit
      replies = certificates(post)
      if not replies:
        continue
      cert = next(
          (candidate for candidate in replies
           if allowed(candidate, current, used)), None)
      if cert is None or not lex_win(
          post, cert, advance(cert, current, used)):
        return False
    return True

  def initial_used(cert):
    return tuple(
        1 if cert & (1 << state) else 0
        for state in range(2 * len(edges)))

  def initial_winner(live):
    for cert in certificates(live):
      if win(live, cert, initial_used(cert)):
        return cert
    return None

  feasible = winning = lex_winning = 0
  first_lex_failure = None
  for live in range(1 << len(edges)):
    certs = certificates(live)
    if not certs:
      continue
    feasible += 1
    if initial_winner(live) is not None:
      winning += 1
    cert = certs[0]
    if lex_win(live, cert, initial_used(cert)):
      lex_winning += 1
    elif first_lex_failure is None:
      first_lex_failure = live

  assert feasible == winning == 1150, \
    ("oriented-token game census changed", feasible, winning)
  assert lex_winning == 1028 and first_lex_failure == 989, \
    ("lex policy boundary changed", lex_winning, first_lex_failure)

  old_order = (0, 2, 3, 4, 1)
  new_order = (0, 2, 4, 3, 1)
  assert old_order.index(4) > old_order.index(3)
  assert new_order.index(4) < new_order.index(3)

  print("one-use oriented-token exact online game:")
  print(f"  feasible five-head initial graphs={feasible}")
  print(f"  graphs with an adversarially winning cap-1 strategy={winning}")
  print("  exact game states evaluated=", calls)
  print(f"  first-certificate policy wins={lex_winning}; "
        f"first failure mask={first_lex_failure}")
  print("  Round-62 recycled physical arc 4->3 changes H to L, so its "
        "two uses are distinct oriented states")

  #Round 65: a seven-head counterexample.  Heads 0 and 1 are anchored.
  #Heads 3, 4, and 6 have exactly two supporters, forcing the betweenness
  #relations 3 between {2,5}, 4 between {3,6}, and 6 between {0,1}.
  #The remaining eight arcs enter heads 2 and 5:
  #
  #  In(2)={0,1,5,6},       In(5)={0,1,2,4}.
  #
  #Let the three Boolean signs record 2<5, 3<6, and 0<1.  Reversing one
  #sign swaps low/high on both forced arcs of that betweenness triple.
  #Under cap one, a sign may reverse at most once.  The game below gives the
  #algorithm strictly MORE power than the token game: at every step it may
  #choose any feasible sign vector and may reuse all eight non-forced arcs
  #without limit.  A loss here is therefore a fortiori a cap-one loss.
  v7 = tuple(range(7))
  optional = (
      (0, 2), (1, 2), (5, 2), (6, 2),
      (0, 5), (1, 5), (2, 5), (4, 5),
  )
  forced = {
      3: (2, 5),
      4: (3, 6),
      6: (0, 1),
  }
  perms7 = tuple(itertools.permutations(v7))

  @lru_cache(None)
  def feasible_signs(live):
    incoming = {
        2: tuple(u for i, (u, _) in enumerate(optional)
                 if i < 4 and live & (1 << i)),
        5: tuple(u for i, (u, _) in enumerate(optional)
                 if i >= 4 and live & (1 << i)),
    }
    out = set()
    for order in perms7:
      pos = {v: i for i, v in enumerate(order)}
      if any(not (min(pos[a], pos[b]) < pos[v] <
                      max(pos[a], pos[b]))
             for v, (a, b) in forced.items()):
        continue
      if any(not (any(pos[u] < pos[v] for u in incoming[v])
                  and any(pos[u] > pos[v] for u in incoming[v]))
             for v in (2, 5)):
        continue
      out.add((
          pos[2] < pos[5],
          pos[3] < pos[6],
          pos[0] < pos[1],
      ))
    return tuple(sorted(out))

  adversary = {}

  @lru_cache(None)
  def sign_win(live, current, flipped):
    """Relaxed cap-one game; False gives an adversarial deletion strategy."""
    for eid in range(len(optional)):
      bit = 1 << eid
      if not live & bit:
        continue
      post = live ^ bit
      replies = feasible_signs(post)
      if not replies:                 #the deletion would be malign
        continue
      for reply in replies:
        changes = sum(
            1 << i for i in range(3) if reply[i] != current[i])
        if changes & flipped:         #a forced sign would reverse twice
          continue
        if sign_win(post, reply, flipped | changes):
          break
      else:
        adversary[(live, current, flipped)] = eid
        return False
    return True

  all_live = (1 << len(optional)) - 1
  all_signs = tuple(itertools.product((False, True), repeat=3))
  assert feasible_signs(all_live) == all_signs
  sign_rows = tuple(
      (sign, sign_win(all_live, sign, 0),
       adversary.get((all_live, sign, 0)))
      for sign in all_signs)
  assert not any(wins for _, wins, _ in sign_rows), \
    ("seven-head cap-one witness acquired a winning orientation", sign_rows)
  assert tuple(first for _, _, first in sign_rows) == (
      0, 1, 5, 4, 4, 5, 1, 0), \
    ("seven-head first-deletion strategy changed", sign_rows)

  #The eight optional arcs are individually necessary for this relaxed
  #counterexample: after removing any one, every feasible initial sign has a
  #winning cap-one continuation.  Deleting one of the six forced arcs makes
  #its degree-two target non-flat outright.
  reduced_rows = []
  for eid, edge in enumerate(optional):
    reduced = all_live ^ (1 << eid)
    signs = feasible_signs(reduced)
    wins = tuple(sign_win(reduced, sign, 0) for sign in signs)
    assert signs and all(wins), \
      ("seven-head optional arc is not minimal", edge, signs, wins)
    reduced_rows.append((edge, len(signs)))

  print("seven-head cap-one counterexample (relaxed sign game):")
  print("  forced triples: 3 between {2,5}; 4 between {3,6}; "
        "6 between {0,1}")
  print("  optional arcs:", optional)
  print("  (initial signs, wins, adversary's first deleted arc):")
  for sign, wins, eid in sign_rows:
    print("   ", sign, wins, optional[eid])
  print("  exact relaxed game states=", sign_win.cache_info().currsize)
  print("  removing any optional arc restores a cap-one win:",
        reduced_rows)
  print("Cap-one oriented-state exchange is FALSE.  No winning repair with "
        "the requested contract exists.")

def verify_es_level_exchange_candidate():
  """Test the ES-level replacement of the false constant-cap conjecture.

  The static single-source two-multipath construction suggests the monotone
  label

      ell(v) = min {|P| + |Q| : P,Q are internally disjoint root-v paths}.

  Under deletions ell never decreases and, while finite, is at most 2n-2.
  The candidate discipline burns an oriented precedence state only while the
  complete ell-vector is unchanged.  A strict label increase starts a new
  ES epoch and permits old states to be used again.

  This command is deliberately a falsification probe, not a theorem.  It
  checks that the seven-head cap-one obstruction becomes winning under
  level resets.  It also pins the opposite boundary: a five-head benign
  deletion can require a multi-head exchange while every ell label stays
  unchanged, so labels alone are not a repair algorithm.  That exchange
  must consume fresh input once inside the fixed level, exactly as an
  Even--Shiloach cursor would.
  """
  import itertools
  from functools import lru_cache

  def pair_labels(vs, anchors, arcs):
    """Exact small-instance two-internally-disjoint-path length oracle."""
    root = max(vs) + 1
    succ = {v: [] for v in tuple(vs) + (root,)}
    succ[root] = list(anchors)
    for u, v in arcs:
      succ[u].append(v)

    @lru_cache(None)
    def paths(target):
      out = []
      stack = [(root, (root,))]
      while stack:
        u, path = stack.pop()
        if u == target:
          out.append(path)
          continue
        for v in succ[u]:
          if v not in path:
            stack.append((v, path + (v,)))
      return tuple(out)

    values = []
    for target in vs:
      candidates = paths(target)
      best = None
      for i, left in enumerate(candidates):
        internal = set(left[1:-1])
        for right in candidates[i + 1:]:
          if internal.isdisjoint(right[1:-1]):
            value = len(left) + len(right) - 2
            best = value if best is None else min(best, value)
      values.append(best)
    return tuple(values)

  #Round-65 seven-head family.  The optional-edge sign game is the same
  #relaxation used by verify_oriented_token_candidate.
  vs7 = tuple(range(7))
  anchors7 = (0, 1)
  optional = (
      (0, 2), (1, 2), (5, 2), (6, 2),
      (0, 5), (1, 5), (2, 5), (4, 5),
  )
  forced_edges = (
      (2, 3), (5, 3),
      (3, 4), (6, 4),
      (0, 6), (1, 6),
  )
  forced_triples = (
      (3, 2, 5),
      (4, 3, 6),
      (6, 0, 1),
  )
  permutations = tuple(itertools.permutations(vs7))

  @lru_cache(None)
  def feasible_signs(live):
    arcs = set(forced_edges)
    arcs.update(optional[i] for i in range(8) if live & (1 << i))
    incoming = {
        v: tuple(u for u, w in arcs if w == v)
        for v in vs7
    }
    out = set()
    for order in permutations:
      pos = {v: i for i, v in enumerate(order)}
      if all(
          v in anchors7 or (
              any(pos[u] < pos[v] for u in incoming[v])
              and any(pos[u] > pos[v] for u in incoming[v]))
          for v in vs7):
        out.add(tuple(
            pos[a] < pos[b] for _, a, b in forced_triples))
    return tuple(sorted(out))

  @lru_cache(None)
  def labels(live):
    arcs = set(forced_edges)
    arcs.update(optional[i] for i in range(8) if live & (1 << i))
    return pair_labels(vs7, anchors7, arcs)

  @lru_cache(None)
  def cap_one_win(live, current, flipped):
    for eid in range(8):
      bit = 1 << eid
      if not live & bit:
        continue
      post = live ^ bit
      replies = feasible_signs(post)
      if not replies:
        continue
      for reply in replies:
        changes = sum(
            1 << i for i in range(3) if reply[i] != current[i])
        if changes & flipped:
          continue
        if cap_one_win(post, reply, flipped | changes):
          break
      else:
        return False
    return True

  @lru_cache(None)
  def level_win(live, current, used):
    """One admission per forced oriented state in a fixed ell epoch."""
    for eid in range(8):
      bit = 1 << eid
      if not live & bit:
        continue
      post = live ^ bit
      replies = feasible_signs(post)
      if not replies:
        continue
      base_used = 0 if labels(post) != labels(live) else used
      for reply in replies:
        admissions = sum(
            1 << (2 * i + int(reply[i]))
            for i in range(3)
            if reply[i] != current[i])
        if admissions & base_used:
          continue
        if level_win(post, reply, base_used | admissions):
          break
      else:
        return False
    return True

  def make_local_level_game(reset_vertices):
    """Return the cap-one game with independently reset forced triples.

    ``reset_vertices[i]`` is the set of ES labels allowed to reopen the two
    orientations of forced triple ``i``.  Unlike ``level_win``, this rule
    cannot obtain an ``O(mn)`` account by resetting every state whenever any
    one of the n labels rises; it tests the locality that such an account
    actually needs.
    """
    @lru_cache(None)
    def win(live, current, used):
      for eid in range(8):
        bit = 1 << eid
        if not live & bit:
          continue
        post = live ^ bit
        replies = feasible_signs(post)
        if not replies:
          continue
        old_labels = labels(live)
        new_labels = labels(post)
        base_used = used
        for i, vertices in enumerate(reset_vertices):
          if any(old_labels[v] != new_labels[v] for v in vertices):
            base_used &= ~(3 << (2 * i))
        for reply in replies:
          admissions = sum(
              1 << (2 * i + int(reply[i]))
              for i in range(3)
              if reply[i] != current[i])
          if admissions & base_used:
            continue
          if win(post, reply, base_used | admissions):
            break
        else:
          return False
      return True
    return win

  full = 255
  signs = feasible_signs(full)
  assert len(signs) == 8
  cap_rows = tuple(cap_one_win(full, sign, 0) for sign in signs)
  level_rows = tuple(level_win(full, sign, 0) for sign in signs)
  target_level_win = make_local_level_game(
      tuple((target,) for target, _, _ in forced_triples))
  triple_level_win = make_local_level_game(
      tuple(tuple(triple) for triple in forced_triples))
  target_level_rows = tuple(
      target_level_win(full, sign, 0) for sign in signs)
  triple_level_rows = tuple(
      triple_level_win(full, sign, 0) for sign in signs)
  assert not any(cap_rows), \
    ("cap-one control unexpectedly won", cap_rows)
  assert all(level_rows), \
    ("ES-level reset did not absorb the seven-head witness", level_rows)
  assert level_win.cache_info().currsize == 551, \
    ("ES-level seven-head state census changed", level_win.cache_info())

  def target_level_certificate_game(k, live_edges):
    """Exact full-token game with resets local to the token's head label."""
    vertices = tuple(range(k))
    anchors = {0, 1}
    heads = tuple(v for v in vertices if v not in anchors)
    edges = tuple(sorted(live_edges))
    edge_id = {edge: i for i, edge in enumerate(edges)}
    permutations = tuple(itertools.permutations(vertices))
    full_live = (1 << len(edges)) - 1
    head_state_mask = {
        v: sum(3 << (2 * eid) for eid, (_, w) in enumerate(edges) if w == v)
        for v in heads
    }

    @lru_cache(None)
    def certs(live):
      out = set()
      for order in permutations:
        pos = {v: i for i, v in enumerate(order)}
        choices = []
        for v in heads:
          low = tuple(
              2 * eid for eid, (u, w) in enumerate(edges)
              if w == v and live & (1 << eid) and pos[u] < pos[v])
          high = tuple(
              2 * eid + 1 for eid, (u, w) in enumerate(edges)
              if w == v and live & (1 << eid) and pos[u] > pos[v])
          if not low or not high:
            break
          choices.append((low, high))
        else:
          partial = (0,)
          for low, high in choices:
            partial = tuple(
                mask | (1 << a) | (1 << b)
                for mask in partial for a in low for b in high)
          out.update(partial)
      return tuple(sorted(out))

    @lru_cache(None)
    def game_labels(live):
      arcs = tuple(
          edge for eid, edge in enumerate(edges) if live & (1 << eid))
      return pair_labels(vertices, tuple(sorted(anchors)), arcs)

    @lru_cache(None)
    def win(live, current, used):
      for eid in range(len(edges)):
        bit = 1 << eid
        if not live & bit:
          continue
        post = live ^ bit
        replies = certs(post)
        if not replies:
          continue
        base_used = used
        old_labels = game_labels(live)
        new_labels = game_labels(post)
        for v in heads:
          if old_labels[v] != new_labels[v]:
            base_used &= ~head_state_mask[v]
        for cert in replies:
          fresh = cert & ~current
          if fresh & base_used:
            continue
          if win(post, cert, base_used | fresh):
            break
        else:
          return False
      return True

    initial = certs(full_live)
    winner = next(
        (cert for cert in initial if win(full_live, cert, cert)), None)
    return bool(initial), winner is not None, win.cache_info().currsize

  #Full-token, target-local counterexample hunt.  The special seven-head
  #game above deliberately grants unlimited reuse of optional states.  These
  #samples instead track every selected arc orientation, so a loss would
  #directly refute the candidate theorem rather than only one implementation.
  import random
  rng = random.Random(670067)
  special_exists, special_wins, special_states = \
      target_level_certificate_game(
          7, tuple(forced_edges) + tuple(optional))
  assert special_exists and special_wins, (
      "full-token target-local rule loses on the Round-65 graph",
      special_states)
  sampled_rows = [("round65", special_exists, special_wins, special_states)]
  for k, attempts in ((5, 30), (6, 24)):
    vertices = tuple(range(k))
    possible = tuple(
        (u, v) for v in vertices[2:] for u in vertices if u != v)
    feasible = winning = states = 0
    for _ in range(attempts):
      size = rng.randint(2 * (k - 2), min(len(possible), 3 * (k - 2)))
      live_edges = tuple(rng.sample(possible, size))
      exists, wins, visited = target_level_certificate_game(k, live_edges)
      if not exists:
        continue
      feasible += 1
      winning += int(wins)
      states += visited
      assert wins, (
          "target-local ES oriented-state candidate is FALSE",
          k, tuple(sorted(live_edges)), visited)
    sampled_rows.append((k, feasible, winning, states))

  #Fixed-level boundary.  The old graph has order 0<3<2<4<1 and the
  #selected high token 4->2.  Deleting it preserves every shortest-pair
  #label.  The full post-deletion family is flat, but the surviving token
  #graph plus the complete target-2 in-list is not; admitting 1->3 repairs
  #the supporter.  Thus an ell increase is not necessary for a global
  #exchange, and a fixed-level cursor still has real work to perform.
  vs5 = tuple(range(5))
  anchors5 = {0, 1}
  before = {
      (0, 4), (1, 4),
      (0, 3), (1, 3), (2, 3),
      (0, 2), (3, 2), (4, 2),
  }
  dead = (4, 2)
  post = before - {dead}
  sparse = {
      (0, 4), (1, 4),
      (0, 3), (2, 3),
      (0, 2), (3, 2),
  }
  repaired = sparse | {(1, 3)}
  order = (0, 3, 2, 4, 1)
  pos = {v: i for i, v in enumerate(order)}
  assert all(
      v in anchors5 or (
          any(pos[u] < pos[v] for u, w in before if w == v)
          and any(pos[u] > pos[v] for u, w in before if w == v))
      for v in vs5)

  def solve5(arcs):
    sibling = {v: {u for u, w in arcs if w == v} for v in vs5}
    return _lh_solve_static(vs5, anchors5, sibling)

  before_labels = pair_labels(vs5, tuple(sorted(anchors5)), before)
  after_labels = pair_labels(vs5, tuple(sorted(anchors5)), post)
  assert before_labels == after_labels == (None, None, 5, 4, 4), \
    ("fixed-level witness labels changed", before_labels, after_labels)
  assert solve5(post) is not None
  assert solve5(sparse) is None
  assert solve5(repaired) is not None

  print("ES-level oriented-state exchange probe:")
  print("  seven-head relaxed game: cap-one wins=0/8; "
         "cap-one-per-label-vector wins=8/8")
  print("  target-label-local wins=%d/8; forced-triple-label-local wins=%d/8"
        % (sum(target_level_rows), sum(triple_level_rows)))
  print("  exact full-token target-local cases "
        "(case/heads, feasible, winning, states):", sampled_rows)
  print("  exact level-reset states=", level_win.cache_info().currsize)
  print("  fixed-level five-head boundary: deleting 4->2 keeps labels",
        before_labels)
  print("  target+old-token graph is non-flat; one fresh supporter state "
        "1->3 repairs it")
  print("The monotone two-path label defeats the known cap-one obstruction. "
        "The nested-flame lemma supplies an equal-level repair inside one "
        "tight-cut chain; the remaining cursor law is persistence across "
        "later same-label cut expansions with O(m+n) state.")

def verify_two_fault_certificate_epoch():
  """Exact small check of the one-hit two-fault certificate epoch lemma.

  A subgraph H is required to preserve root reachability after every pair
  consisting of at most one input-edge failure and at most one vertex
  failure.  After deleting one edge e of H, H-e therefore has exactly the
  dominators of G-e.  Any later deletions outside H leave H-e intact, so the
  subgraph sandwich proves that they cannot change those dominators.

  The instance is deliberately small enough to minimize H by enumeration.
  This checks the lemma's quantifiers, not the missing asymptotic
  certificate-bank construction.
  """
  from itertools import combinations

  root = 1
  vertices = tuple(range(5))
  # Edges into the root are irrelevant to root reachability.  The remaining
  # complete simple flow graph has sixteen arcs and a nontrivial sparse
  # two-fault certificate.
  edges = tuple(
      (u, v) for u in vertices for v in vertices
      if u != v and v != root
  )
  full = frozenset(edges)

  def reachable(es, failed_vertex=None, failed_edge=None):
    if failed_vertex == root:
      return frozenset()
    seen = {root}
    stack = [root]
    while stack:
      u = stack.pop()
      for a, v in es:
        if a != u or (a, v) == failed_edge:
          continue
        if a == failed_vertex or v == failed_vertex or v in seen:
          continue
        seen.add(v)
        stack.append(v)
    return frozenset(seen)

  # Quantify over every non-root vertex.  ``root`` is deliberately 1 in
  # this fixture, so slicing ``vertices[1:]`` would omit vertex 0 and include
  # the root, weakening the certificate that the epoch assertion needs.
  vertex_failures = (None,) + tuple(v for v in vertices if v != root)
  edge_failures = (None,) + edges
  full_failure_signature = tuple(
      reachable(full, failed_vertex=d, failed_edge=e)
      for e in edge_failures for d in vertex_failures
  )

  certificate = None
  for size in range(len(vertices) - 1, len(edges) + 1):
    for chosen in combinations(edges, size):
      trial = frozenset(chosen)
      signature = tuple(
          reachable(trial, failed_vertex=d, failed_edge=e)
          for e in edge_failures for d in vertex_failures
      )
      if signature == full_failure_signature:
        certificate = trial
        break
    if certificate is not None:
      break
  assert certificate is not None
  assert len(certificate) < len(full), \
    "the epoch probe needs a deletion outside its certificate"

  def dominator_signature(es):
    live = reachable(es)
    return tuple(
        (v, tuple(
            d for d in vertices
            if d != root and v != d and
            v not in reachable(es, failed_vertex=d)
        ))
        for v in sorted(live)
    )

  outside = tuple(sorted(full - certificate))
  checked = 0
  for first_hit in sorted(certificate):
    surviving_certificate = certificate - {first_hit}
    expected = dominator_signature(surviving_certificate)
    for count in range(len(outside) + 1):
      for later in combinations(outside, count):
        current = full - {first_hit} - frozenset(later)
        assert dominator_signature(current) == expected, \
          ("outside-certificate deletion changed dominators after one hit",
           first_hit, later, certificate)
        checked += 1

  # A bank H_1,...,H_p remains valid until every member has suffered two
  # hits.  If an input edge occurs in at most L members, reaching that point
  # consumes at least ceil(2p/L) deletions.  Assert the underlying incidence
  # count on several exact patterns.
  for memberships in (
      ({0}, {1}, {2}, {3}, {0}, {1}, {2}, {3}),
      ({0, 1}, {1, 2}, {2, 3}, {3, 0}),
      ({0, 1, 2, 3}, {0, 1, 2, 3}),
  ):
    p = 4
    load = max(len(hs) for hs in memberships)
    hits = sum(len(hs) for hs in memberships)
    assert hits >= 2 * p
    assert len(memberships) * load >= hits >= 2 * p

  print("two-fault certificate epoch probe:")
  print(f"  complete five-vertex flow graph: m={len(full)}, "
        f"minimum certificate={len(certificate)}, outside={len(outside)}")
  print(f"  one certificate hit + every outside-deletion subset: "
        f"{checked} dominator signatures exact")
  print("  bank threshold: p certificates and maximum membership L require "
        "at least ceil(2p/L) input deletions before every certificate has "
        "two hits")

def verify_sink_extension_fault_layer():
  """Check the fault-layer sink-extension lemma and its exact boundary.

  Let H preserve old-root reachability after one edge failure and one
  non-root vertex failure.  Add a batch W with no arc from W back to an old
  vertex.  Then H plus every batch arc preserves the same mixed-fault
  reachability signature on the extension: a path to an old target never
  enters W, while a path to a new target can replace its old prefix by the
  corresponding path in H.

  The randomized census minimizes H greedily, tests the extension under
  every mixed fault, minimizes the extended certificate again, and checks
  transitivity against the full extension.  A fixed four-vertex fixture also
  records why an ordinary dominator-equivalent certificate is not a strong
  composable summary for arbitrary (non-sink) unions.  A further
  four/five-vertex stress separates structural first hits and refutes the
  hope that a dominator-changing hit automatically restores the next mixed
  fault layer.
  """
  import random

  def reachable(vertices, edges, root, failed_vertex=None, failed_edge=None):
    if failed_vertex == root:
      return frozenset()
    outgoing = {v: [] for v in vertices}
    for e in edges:
      if e == failed_edge:
        continue
      u, v = e
      if u == failed_vertex or v == failed_vertex:
        continue
      outgoing[u].append(v)
    seen = {root}
    stack = [root]
    while stack:
      u = stack.pop()
      for v in outgoing[u]:
        if v not in seen:
          seen.add(v)
          stack.append(v)
    return frozenset(seen)

  def preserves(vertices, full, candidate, root):
    edge_faults = (None,) + tuple(sorted(full))
    vertex_faults = (None,) + tuple(v for v in vertices if v != root)
    for e in edge_faults:
      for d in vertex_faults:
        if reachable(vertices, full, root, d, e) != \
           reachable(vertices, candidate, root, d, e):
          return False
    return True

  def greedy_certificate(vertices, edges, root):
    current = set(edges)
    for e in sorted(edges):
      trial = current - {e}
      if preserves(vertices, edges, trial, root):
        current = trial
    return frozenset(current)

  rng = random.Random(0x51A6E)
  root = 0
  old_vertices = tuple(range(4))
  old_universe = tuple(
      (u, v) for u in old_vertices for v in old_vertices
      if u != v and v != root
  )
  checked_extensions = 0
  checked_faults = 0
  old_edges_total = 0
  old_certificate_total = 0
  extended_certificate_total = 0
  lost_layer_witness = None
  structural_hit_checks = 0
  structural_lost_layers = 0
  first_structural_lost_layer = None

  for _ in range(240):
    while True:
      old_edges = frozenset(
          e for e in old_universe if rng.random() < 0.58
      )
      if reachable(old_vertices, old_edges, root) == frozenset(old_vertices):
        break
    old_certificate = greedy_certificate(
        old_vertices, old_edges, root
    )
    assert preserves(
        old_vertices, old_edges, old_certificate, root
    )

    def old_dominator_signature(edges):
      live = reachable(old_vertices, edges, root)
      return tuple(
          (v, tuple(
              d for d in old_vertices
              if d != root and d != v and
              v not in reachable(
                  old_vertices, edges, root, failed_vertex=d)
          ))
          for v in sorted(live)
      )

    old_dom = old_dominator_signature(old_edges)
    for first_hit in sorted(old_certificate):
      structural = old_dom != old_dominator_signature(
          old_edges - {first_hit})
      if structural:
        structural_hit_checks += 1
      hit_lost_layer = None
      for next_edge in sorted(old_edges - {first_hit}):
        for failed_vertex in old_vertices[1:]:
          full_after = old_edges - {first_hit, next_edge}
          sparse_after = old_certificate - {first_hit, next_edge}
          full_reach = reachable(
              old_vertices, full_after, root,
              failed_vertex=failed_vertex
          )
          sparse_reach = reachable(
              old_vertices, sparse_after, root,
              failed_vertex=failed_vertex
          )
          if full_reach != sparse_reach:
            hit_lost_layer = (
                old_edges, old_certificate, first_hit, next_edge,
                failed_vertex, full_reach, sparse_reach
            )
            break
        if hit_lost_layer is not None:
          break
      if hit_lost_layer is not None and lost_layer_witness is None:
        lost_layer_witness = hit_lost_layer
      if structural and hit_lost_layer is not None:
        structural_lost_layers += 1
        if first_structural_lost_layer is None:
          first_structural_lost_layer = hit_lost_layer

    new_vertices = (4, 5)
    vertices = old_vertices + new_vertices
    batch_universe = tuple(
        (u, v) for u in vertices for v in new_vertices if u != v
    )
    batch = frozenset(
        e for e in batch_universe if rng.random() < 0.45
    )
    full_extension = old_edges | batch
    lifted = old_certificate | batch
    assert all(v in new_vertices for _, v in batch)
    assert preserves(vertices, full_extension, lifted, root), \
      ("sink extension lost a mixed-fault reachability state",
       old_edges, old_certificate, batch)

    # The property is transitive: any mixed-fault certificate of the lifted
    # graph is also one for the full extension.
    extended_certificate = greedy_certificate(vertices, lifted, root)
    assert preserves(vertices, full_extension, extended_certificate, root), \
      ("resparsification did not compose transitively",
       old_edges, old_certificate, batch, extended_certificate)

    checked_extensions += 1
    checked_faults += (len(full_extension) + 1) * len(vertices)
    old_edges_total += len(old_edges)
    old_certificate_total += len(old_certificate)
    extended_certificate_total += len(extended_certificate)

  # The first structural/nonstructural separation is unexpectedly sharp on
  # four vertices.  Stress it one vertex higher without building an
  # extension: a structural first hit is one that changes the dominator
  # signature of the full graph, and a lost layer is witnessed by one later
  # edge failure together with one query-vertex failure.
  for _ in range(400):
    stress_vertices = tuple(range(5))
    stress_universe = tuple(
        (u, v) for u in stress_vertices for v in stress_vertices
        if u != v and v != root
    )
    while True:
      stress_edges = frozenset(
          e for e in stress_universe if rng.random() < 0.48
      )
      if reachable(stress_vertices, stress_edges, root) == \
          frozenset(stress_vertices):
        break
    stress_certificate = greedy_certificate(
        stress_vertices, stress_edges, root)

    def stress_dominator_signature(edges):
      live = reachable(stress_vertices, edges, root)
      return tuple(
          (v, tuple(
              d for d in stress_vertices
              if d != root and d != v and
              v not in reachable(
                  stress_vertices, edges, root, failed_vertex=d)
          ))
          for v in sorted(live)
      )

    stress_dom = stress_dominator_signature(stress_edges)
    for first_hit in sorted(stress_certificate):
      if stress_dom == stress_dominator_signature(
          stress_edges - {first_hit}):
        continue
      structural_hit_checks += 1
      hit_lost_layer = None
      for next_edge in sorted(stress_edges - {first_hit}):
        for failed_vertex in stress_vertices[1:]:
          full_after = stress_edges - {first_hit, next_edge}
          sparse_after = stress_certificate - {first_hit, next_edge}
          full_reach = reachable(
              stress_vertices, full_after, root,
              failed_vertex=failed_vertex)
          sparse_reach = reachable(
              stress_vertices, sparse_after, root,
              failed_vertex=failed_vertex)
          if full_reach != sparse_reach:
            hit_lost_layer = (
                stress_edges, stress_certificate, first_hit, next_edge,
                failed_vertex, full_reach, sparse_reach)
            break
        if hit_lost_layer is not None:
          break
      if hit_lost_layer is not None:
        structural_lost_layers += 1
        if first_structural_lost_layer is None:
          first_structural_lost_layer = hit_lost_layer

  if lost_layer_witness is None:
    layer_vertices = tuple(range(5))
    layer_edges = frozenset(
        (u, v) for u in layer_vertices for v in layer_vertices
        if u != v and v != root
    )
    layer_certificate = greedy_certificate(
        layer_vertices, layer_edges, root
    )
    for first_hit in sorted(layer_certificate):
      for next_edge in sorted(layer_edges - {first_hit}):
        for failed_vertex in layer_vertices[1:]:
          full_after = layer_edges - {first_hit, next_edge}
          sparse_after = layer_certificate - {first_hit, next_edge}
          full_reach = reachable(
              layer_vertices, full_after, root,
              failed_vertex=failed_vertex
          )
          sparse_reach = reachable(
              layer_vertices, sparse_after, root,
              failed_vertex=failed_vertex
          )
          if full_reach != sparse_reach:
            lost_layer_witness = (
                layer_edges, layer_certificate, first_hit, next_edge,
                failed_vertex, full_reach, sparse_reach
            )
            break
        if lost_layer_witness is not None:
          break
      if lost_layer_witness is not None:
        break

  # Ordinary dominator-equivalent summaries are not composable under an
  # arbitrary union.  Each block below is already a flow graph.  The arc
  # 2->3 is harmless inside block 1 because every route to 2 passes through
  # 1, but block 2 supplies a new route to 2; the omitted arc then destroys
  # the union certificate.
  vertices = (0, 1, 2, 3)
  block1 = frozenset({(0, 1), (1, 2), (1, 3), (2, 3)})
  cert1 = frozenset({(0, 1), (1, 2), (1, 3)})
  block2 = frozenset({(0, 1), (0, 2), (1, 3)})
  cert2 = block2

  def dominator_signature(edges):
    live = reachable(vertices, edges, root)
    return tuple(
        (v, tuple(
            d for d in vertices
            if d != root and d != v and
            v not in reachable(vertices, edges, root, failed_vertex=d)
        ))
        for v in sorted(live)
    )

  assert dominator_signature(block1) == dominator_signature(cert1)
  assert dominator_signature(block2) == dominator_signature(cert2)
  assert dominator_signature(block1 | block2) != \
      dominator_signature(cert1 | cert2)
  assert 1 not in dict(dominator_signature(block1 | block2))[3]
  assert 1 in dict(dominator_signature(cert1 | cert2))[3]
  assert lost_layer_witness is not None, \
    "the probe should expose that one certificate hit consumes a fault layer"
  assert structural_lost_layers, (
      "the larger stress should retain a structural hit whose mixed fault "
      "layer is not automatically replenished")

  layer_edges, layer_certificate, layer_first_hit, _, _, _, _ = \
      lost_layer_witness
  layer_vertices = tuple(sorted({
      vertex for edge in layer_edges for vertex in edge
  }))

  def local_dominator_signature(edges):
    live = reachable(layer_vertices, edges, root)
    return tuple(
        (v, tuple(
            d for d in layer_vertices
            if d != root and d != v and
            v not in reachable(
                layer_vertices, edges, root, failed_vertex=d)
        ))
        for v in sorted(live)
    )

  lost_layer_structural_hit = (
      local_dominator_signature(layer_edges)
      != local_dominator_signature(layer_edges - {layer_first_hit})
  )

  print("sink-extension fault-layer probe:")
  print(f"  {checked_extensions} random sink extensions; "
        f"{checked_faults} mixed edge/vertex-fault signatures exact")
  print(f"  old arcs/certificate arcs={old_edges_total}/"
        f"{old_certificate_total}; resparsified extension arcs="
        f"{extended_certificate_total}")
  print("  arbitrary-union boundary: both block certificates are exact, "
        "but their union falsely makes vertex 1 dominate vertex 3")
  print("  replenishment boundary: after one certificate hit, a later input "
        "edge plus query-vertex fault separates the full and sparse graphs")
  print("  first lost-layer witness hit changes dominators=",
        lost_layer_structural_hit,
        "hit=", layer_first_hit)
  print(f"  structural certificate hits losing the next mixed layer="
        f"{structural_lost_layers}/{structural_hit_checks}")
  if first_structural_lost_layer is not None:
    print("    first structural lost-layer witness=",
          first_structural_lost_layer)

def verify_capped_flame_exchange():
  """Audit the source-bottleneck reduction to Joó's flame greedoid.

  The old formulation intersected the flame greedoid with artificial
  in-degree-two caps.  That intersection is unnecessary.  Split every
  non-root vertex and put a new source behind exactly two parallel arcs to
  the old root.  The source cut makes every local edge-connectivity at most
  two, while two edge-disjoint paths to ``v_in`` are exactly two internally
  vertex-disjoint old-root-to-v paths.  Hence every maximal *ordinary*
  flame is already an O(n)-arc cap-two certificate and Joó's unmodified
  greedoid theorem supplies augmentation.

  The first check exhausts all 2^9 subgraphs of the complete four-vertex
  flow graph and compares the split-graph min-cut with an explicit
  internally-disjoint-path oracle.  On the complete transformed instance it
  also verifies the two-branching decomposition and the nested-tight-cut
  augmentation used by the target-local repair lemma.  It then solves the
  equal-rank online burn-once basis game on every transformed four-vertex
  subgraph and pins the maximum-overlap candidate against an abstract
  greedoid counterexample.  The final check retains the earlier complete
  five-vertex census as an independent finite regression.
  """
  from itertools import combinations as choose_indices, product

  # Exact source-bottleneck/split equivalence on all four-vertex subgraphs.
  old_root = 0
  old_vertices = tuple(range(4))
  old_edges = tuple(
      (u, v) for v in old_vertices[1:] for u in old_vertices if u != v
  )

  def has_two_old_paths(live, target):
    succ = {v: [] for v in old_vertices}
    for u, v in live:
      succ[u].append(v)
    paths = []
    stack = [(old_root, (old_root,), ())]
    while stack:
      u, vertices_on_path, edges_on_path = stack.pop()
      if u == target:
        paths.append((vertices_on_path, edges_on_path))
        continue
      for v in succ[u]:
        if v not in vertices_on_path:
          stack.append((
              v, vertices_on_path + (v,), edges_on_path + ((u, v),)))
    return any(
        set(left_vertices[1:-1]).isdisjoint(right_vertices[1:-1])
        and left_edges != right_edges
        for i, (left_vertices, left_edges) in enumerate(paths)
        for right_vertices, right_edges in paths[i + 1:])

  def split_graph(live):
    new_root = ("root", -1)
    nodes = [new_root, ("old-root", old_root)]
    for v in old_vertices[1:]:
      nodes.extend((("in", v), ("out", v)))
    arcs = [
        (new_root, ("old-root", old_root)),
        (new_root, ("old-root", old_root)),  # parallel source arcs
    ]
    arcs.extend((("in", v), ("out", v)) for v in old_vertices[1:])
    for u, v in live:
      tail = ("old-root", old_root) if u == old_root else ("out", u)
      arcs.append((tail, ("in", v)))
    return tuple(nodes), tuple(arcs), new_root

  def local_connectivity(nodes, arcs, source, target):
    others = tuple(v for v in nodes if v != source)
    target_bit = 1 << others.index(target)
    best = len(arcs)
    for mask in range(1, 1 << len(others)):
      if not mask & target_bit:
        continue
      members = {
          v for i, v in enumerate(others) if mask & (1 << i)
      }
      cut = sum(1 for u, v in arcs if u not in members and v in members)
      best = min(best, cut)
    return best

  split_cases = 0
  for mask in range(1 << len(old_edges)):
    live = tuple(
        edge for i, edge in enumerate(old_edges) if mask & (1 << i))
    nodes, split_arcs, new_root = split_graph(live)
    assert all(
        local_connectivity(nodes, split_arcs, new_root, v) <= 2
        for v in nodes if v != new_root
    ), ("two-arc source cut failed", live)
    for target in old_vertices[1:]:
      split_two = local_connectivity(
          nodes, split_arcs, new_root, ("in", target)) >= 2
      old_two = has_two_old_paths(live, target)
      assert split_two == old_two, (
          "source-bottleneck vertex-split equivalence failed",
          live, target, split_two, old_two)
      split_cases += 1

  # Do the *bases* of the transformed flame greedoid happen to satisfy
  # matroid basis exchange at connectivity two?  If so, one certificate hit
  # would have a one-edge repair.  This is stronger than greedoid
  # augmentation and is not supplied by Joó's theorem, so test it exactly
  # rather than silently assuming it.
  split_nodes, full_split_arcs, split_root = split_graph(old_edges)
  split_others = tuple(v for v in split_nodes if v != split_root)
  split_cut_masks = {}
  for subset in range(1, 1 << len(split_others)):
    members = {
        v for i, v in enumerate(split_others) if subset & (1 << i)
    }
    cut = 0
    for i, (u, v) in enumerate(full_split_arcs):
      if u not in members and v in members:
        cut |= 1 << i
    split_cut_masks[subset] = cut

  full_connectivity = {
      v: min(
          cut.bit_count()
          for subset, cut in split_cut_masks.items()
          if subset & (1 << split_others.index(v)))
      for v in split_others
  }
  split_rank = sum(full_connectivity.values())
  split_bases = []
  for mask in range(1 << len(full_split_arcs)):
    if mask.bit_count() != split_rank:
      continue
    indegree = {v: 0 for v in split_others}
    for i, (_, v) in enumerate(full_split_arcs):
      if mask & (1 << i):
        indegree[v] += 1
    if indegree != full_connectivity:
      continue
    if all(
        min(
            (mask & cut).bit_count()
            for subset, cut in split_cut_masks.items()
            if subset & (1 << split_others.index(v))
        ) == indegree[v]
        for v in split_others
    ):
      split_bases.append(mask)

  basis_exchange_failure = None
  for left in split_bases:
    for right in split_bases:
      left_only = left & ~right
      right_only = right & ~left
      while left_only and basis_exchange_failure is None:
        dead = left_only & -left_only
        if not any(
            ((left ^ dead) | fresh) in split_bases
            for fresh in (
                1 << i for i in range(len(full_split_arcs))
                if right_only & (1 << i)
            )
        ):
          basis_exchange_failure = (left, right, dead)
        left_only ^= dead
      if basis_exchange_failure is not None:
        break
    if basis_exchange_failure is not None:
      break
  assert split_rank == 11 and len(split_bases) == 20, (
      "source-bottleneck complete-instance census changed",
      split_rank, len(split_bases))

  # Candidate seed oracle: retain one sparse flame and add every live arc
  # entering the deletion head.  If this always preserved the post-deletion
  # cap-two value at that head, seed testing would reduce to one in-list
  # scan.  Test the statement on every basis/input-arc pair of the complete
  # transformed instance before using it.
  local_completion_checks = 0
  local_completion_failure = None
  input_arc_start = 2 + len(old_vertices) - 1
  for basis in split_bases:
    for dead in range(input_arc_start, len(full_split_arcs)):
      _, head = full_split_arcs[dead]
      incoming = sum(
          1 << i
          for i, (_, v) in enumerate(full_split_arcs)
          if v == head
      )
      full_after = ((1 << len(full_split_arcs)) - 1) & ~(1 << dead)
      sparse_after = (basis | incoming) & ~(1 << dead)
      expected = min(
          (full_after & cut).bit_count()
          for subset, cut in split_cut_masks.items()
          if subset & (1 << split_others.index(head))
      )
      observed = min(
          (sparse_after & cut).bit_count()
          for subset, cut in split_cut_masks.items()
          if subset & (1 << split_others.index(head))
      )
      local_completion_checks += 1
      if observed != expected and local_completion_failure is None:
        local_completion_failure = (
            basis, dead, full_split_arcs[dead], expected, observed,
            sparse_after)
  assert local_completion_failure is not None, (
      "one-flame local-completion boundary unexpectedly disappeared")

  def completion_bank_works(bank_mask):
    for dead in range(input_arc_start, len(full_split_arcs)):
      _, head = full_split_arcs[dead]
      incoming = sum(
          1 << i
          for i, (_, v) in enumerate(full_split_arcs)
          if v == head
      )
      full_after = ((1 << len(full_split_arcs)) - 1) & ~(1 << dead)
      sparse_after = (bank_mask | incoming) & ~(1 << dead)
      expected = min(
          (full_after & cut).bit_count()
          for subset, cut in split_cut_masks.items()
          if subset & (1 << split_others.index(head))
      )
      observed = min(
          (sparse_after & cut).bit_count()
          for subset, cut in split_cut_masks.items()
          if subset & (1 << split_others.index(head))
      )
      if observed != expected:
        return False
    return True

  local_completion_bank = None
  for count in range(1, 5):
    for indices in choose_indices(range(len(split_bases)), count):
      bank_mask = 0
      for index in indices:
        bank_mask |= split_bases[index]
      if completion_bank_works(bank_mask):
        local_completion_bank = (count, indices, bank_mask)
        break
    if local_completion_bank is not None:
      break
  assert local_completion_bank is not None

  assert basis_exchange_failure is not None, (
      "source-bottleneck flame bases unexpectedly became matroid bases")
  failed_left, _, failed_dead = basis_exchange_failure
  best_surviving_overlap = max(
      ((failed_left ^ failed_dead) & basis).bit_count()
      for basis in split_bases if not basis & failed_dead
  )
  minimum_new_arcs = split_rank - best_surviving_overlap
  assert minimum_new_arcs == 2, (
      "basis-exchange boundary changed", minimum_new_arcs)

  def split_is_flame(mask):
    indegree = {v: 0 for v in split_others}
    for i, (_, v) in enumerate(full_split_arcs):
      if mask & (1 << i):
        indegree[v] += 1
    return all(
        min(
            (mask & cut).bit_count()
            for subset, cut in split_cut_masks.items()
            if subset & (1 << split_others.index(v))
        ) == indegree[v]
        for v in split_others
    )

  def is_branching(mask, expected_heads):
    heads = set()
    parent = {v: v for v in split_nodes}

    def find(v):
      while parent[v] != v:
        parent[v] = parent[parent[v]]
        v = parent[v]
      return v

    for i, (u, v) in enumerate(full_split_arcs):
      if not mask & (1 << i):
        continue
      if v in heads:
        return False
      heads.add(v)
      left, right = find(u), find(v)
      if left == right:
        return False
      parent[left] = right
    return heads == expected_heads

  first_heads = {
      v for v in split_others if full_connectivity[v] >= 1
  }
  second_heads = {
      v for v in split_others if full_connectivity[v] >= 2
  }
  decompositions = []
  nested_cut_checks = 0
  for basis in split_bases:
    decomposition = None
    submask = basis
    while True:
      other = basis ^ submask
      if (
          submask.bit_count() == len(first_heads)
          and is_branching(submask, first_heads)
          and split_is_flame(submask)
          and is_branching(other, second_heads)
      ):
        decomposition = (submask, other)
        break
      if submask == 0:
        break
      submask = (submask - 1) & basis
    assert decomposition is not None, (
        "two-branching flame decomposition failed", basis)
    first, second = decomposition
    decompositions.append(decomposition)

    # Every feasible second-layer prefix has a nested target-local
    # augmentation.  If u is still one-connected, its largest 1-tight set
    # strictly shrinks unless the admitted arc itself fills u.  The head of
    # every such arc was previously missing its second incoming arc.
    layer_subset = second
    while True:
      current = first | layer_subset
      if split_is_flame(current):
        indegree = {v: 0 for v in split_others}
        for i, (_, v) in enumerate(full_split_arcs):
          if current & (1 << i):
            indegree[v] += 1
        for target in second_heads:
          if indegree[target] != 1:
            continue
          target_index = split_others.index(target)
          tight = [
              subset for subset, cut in split_cut_masks.items()
              if subset & (1 << target_index)
              and (current & cut).bit_count() == 1
          ]
          assert tight
          largest = 0
          for subset in tight:
            largest |= subset
          assert (current & split_cut_masks[largest]).bit_count() == 1
          entering = (
              split_cut_masks[largest] & ~current
              & ((1 << len(full_split_arcs)) - 1)
          )
          assert entering, (
              "deficient largest cut has no live entering arc",
              basis, current, target)
          while entering:
            fresh = entering & -entering
            head = full_split_arcs[fresh.bit_length() - 1][1]
            assert indegree[head] == 1, (
                "augmentation does not fill a deficient second-layer head",
                basis, current, target, full_split_arcs[fresh.bit_length() - 1])
            augmented = current | fresh
            assert split_is_flame(augmented), (
                "largest-tight-cut augmentation is not a flame",
                basis, current, target, full_split_arcs[fresh.bit_length() - 1])
            if head != target:
              augmented_tight = [
                  subset for subset, cut in split_cut_masks.items()
                  if subset & (1 << target_index)
                  and (augmented & cut).bit_count() == 1
              ]
              assert augmented_tight
              new_largest = 0
              for subset in augmented_tight:
                new_largest |= subset
              assert new_largest != largest and not (new_largest & ~largest), (
                  "largest deficient cut did not strictly shrink",
                  basis, current, target, largest, new_largest)
            nested_cut_checks += 1
            entering ^= fresh
      if layer_subset == 0:
        break
      layer_subset = (layer_subset - 1) & second

  assert len(decompositions) == len(split_bases)
  assert nested_cut_checks, "nested-cut regression performed no checks"

  # Can a continued cursor simply burn every admitted physical arc until a
  # rank drop?  Solve that online deletion game exactly on the transformed
  # complete instance.  The adversary may make any deletion that preserves
  # the full local-connectivity vector.  On a certificate hit the repair may
  # choose any surviving basis, but an arc that left the active basis may not
  # be admitted again.  This is stronger than "do not rescan": a parked arc
  # could in principle be indexed and reused without scanning.  The game
  # therefore distinguishes a genuine cap-one theorem from the persistent
  # boundary-index theorem needed by the algorithm.
  from functools import lru_cache
  split_full_mask = (1 << len(full_split_arcs)) - 1

  @lru_cache(None)
  def surviving_split_bases(live_mask):
    return tuple(
        basis for basis in split_bases if not basis & ~live_mask)

  @lru_cache(None)
  def wins_burn_once(live_mask, basis, used):
    for i in range(len(full_split_arcs)):
      dead = 1 << i
      if not live_mask & dead:
        continue
      after = live_mask ^ dead
      choices = surviving_split_bases(after)
      if not choices:
        continue  # a rank-vector drop ends this equal-rank epoch
      if not basis & dead:
        if not wins_burn_once(after, basis, used):
          return False
        continue
      survivor = basis ^ dead
      if not any(
          not ((replacement & ~survivor) & used)
          and wins_burn_once(after, replacement, used | replacement)
          for replacement in choices
      ):
        return False
    return True

  @lru_cache(None)
  def lex_burn_once(live_mask, basis, used):
    for i in range(len(full_split_arcs)):
      dead = 1 << i
      if not live_mask & dead:
        continue
      after = live_mask ^ dead
      choices = surviving_split_bases(after)
      if not choices:
        continue
      if not basis & dead:
        if not lex_burn_once(after, basis, used):
          return False
        continue
      survivor = basis ^ dead
      legal = tuple(
          replacement for replacement in choices
          if not ((replacement & ~survivor) & used)
      )
      if not legal or not lex_burn_once(
          after, min(legal), used | min(legal)
      ):
        return False
    return True

  @lru_cache(None)
  def overlap_burn_once(live_mask, basis, used):
    for i in range(len(full_split_arcs)):
      dead = 1 << i
      if not live_mask & dead:
        continue
      after = live_mask ^ dead
      choices = surviving_split_bases(after)
      if not choices:
        continue
      if not basis & dead:
        if not overlap_burn_once(after, basis, used):
          return False
        continue
      survivor = basis ^ dead
      legal = tuple(
          replacement for replacement in choices
          if not ((replacement & ~survivor) & used)
      )
      if not legal:
        return False
      replacement = min(
          legal, key=lambda candidate: (
              -(candidate & survivor).bit_count(), candidate))
      if not overlap_burn_once(after, replacement, used | replacement):
        return False
    return True

  burn_once_winning_bases = tuple(
      basis for basis in split_bases
      if wins_burn_once(split_full_mask, basis, basis)
  )
  burn_once_initial_wins = len(burn_once_winning_bases)
  assert burn_once_initial_wins == 8, (
      "complete-instance burn-once boundary changed",
      burn_once_initial_wins)
  complete_lex_burn_once = lex_burn_once(
      split_full_mask, min(split_bases), min(split_bases))
  complete_overlap_burn_once = overlap_burn_once(
      split_full_mask, min(split_bases), min(split_bases))
  split_greedy_basis = 0
  while split_greedy_basis.bit_count() < split_rank:
    fresh = next(
        1 << i for i in range(len(full_split_arcs))
        if split_full_mask & (1 << i)
        and not split_greedy_basis & (1 << i)
        and split_is_flame(split_greedy_basis | (1 << i))
    )
    split_greedy_basis |= fresh
  complete_greedy_overlap_burn_once = overlap_burn_once(
      split_full_mask, split_greedy_basis, split_greedy_basis)

  # Exhaust every transformed four-vertex subgraph as well.  A zero here
  # would refute even the freedom to choose the initial basis.  This is still
  # only the no-reuse relaxation, not the indexed-reuse cursor theorem.
  all_split_flames = tuple(
      mask for mask in range(1 << len(full_split_arcs))
      if split_is_flame(mask)
  )
  split_flame_set = set(all_split_flames)
  split_local_union_failure = None
  for left in all_split_flames:
    for right in all_split_flames:
      union = left | right
      if union in split_flame_set:
        continue
      if any(not union & ~upper for upper in all_split_flames):
        split_local_union_failure = (left, right, union)
        break
    if split_local_union_failure is not None:
      break
  fixed_split_mask = (1 << 5) - 1  # two source + three split arcs
  burn_once_instances = 0
  burn_once_losing_instance = None
  lex_burn_once_losing_instance = None
  overlap_burn_once_losing_instance = None
  greedy_overlap_losing_instance = None
  local_completion_losing_instance = None
  local_completion_witnesses = 0
  burn_once_instance_states = 0
  for old_mask in range(1 << len(old_edges)):
    live_mask = fixed_split_mask | (old_mask << 5)
    rank = sum(
        min(
            (live_mask & cut).bit_count()
            for subset, cut in split_cut_masks.items()
            if subset & (1 << split_others.index(v))
        )
        for v in split_others
    )
    bases = tuple(
        flame for flame in all_split_flames
        if flame.bit_count() == rank and not flame & ~live_mask
    )
    assert bases

    def local_basis_completes(basis):
      for dead in range(input_arc_start, len(full_split_arcs)):
        dead_bit = 1 << dead
        if not live_mask & dead_bit:
          continue
        _, head = full_split_arcs[dead]
        incoming = sum(
            1 << i
            for i, (_, v) in enumerate(full_split_arcs)
            if v == head and live_mask & (1 << i)
        )
        full_after = live_mask & ~dead_bit
        sparse_after = (basis | incoming) & ~dead_bit
        expected = min(
            (full_after & cut).bit_count()
            for subset, cut in split_cut_masks.items()
            if subset & (1 << split_others.index(head))
        )
        observed = min(
            (sparse_after & cut).bit_count()
            for subset, cut in split_cut_masks.items()
            if subset & (1 << split_others.index(head))
        )
        if observed != expected:
          return False
      return True

    completing_bases = tuple(
        basis for basis in bases if local_basis_completes(basis))
    local_completion_witnesses += len(completing_bases)
    if (
        not completing_bases
        and local_completion_losing_instance is None
    ):
      local_completion_losing_instance = (old_mask, rank, len(bases))

    @lru_cache(None)
    def local_surviving_bases(live):
      return tuple(basis for basis in bases if not basis & ~live)

    @lru_cache(None)
    def local_wins(live, basis, used):
      for i in range(len(full_split_arcs)):
        dead = 1 << i
        if not live & dead:
          continue
        after = live ^ dead
        choices = local_surviving_bases(after)
        if not choices:
          continue
        if not basis & dead:
          if not local_wins(after, basis, used):
            return False
          continue
        survivor = basis ^ dead
        if not any(
            not ((replacement & ~survivor) & used)
            and local_wins(after, replacement, used | replacement)
            for replacement in choices
        ):
          return False
      return True

    @lru_cache(None)
    def local_lex_wins(live, basis, used):
      for i in range(len(full_split_arcs)):
        dead = 1 << i
        if not live & dead:
          continue
        after = live ^ dead
        choices = local_surviving_bases(after)
        if not choices:
          continue
        if not basis & dead:
          if not local_lex_wins(after, basis, used):
            return False
          continue
        survivor = basis ^ dead
        legal = tuple(
            replacement for replacement in choices
            if not ((replacement & ~survivor) & used)
        )
        if not legal:
          return False
        replacement = min(legal)
        if not local_lex_wins(after, replacement, used | replacement):
          return False
      return True

    @lru_cache(None)
    def local_overlap_wins(live, basis, used):
      for i in range(len(full_split_arcs)):
        dead = 1 << i
        if not live & dead:
          continue
        after = live ^ dead
        choices = local_surviving_bases(after)
        if not choices:
          continue
        if not basis & dead:
          if not local_overlap_wins(after, basis, used):
            return False
          continue
        survivor = basis ^ dead
        legal = tuple(
            replacement for replacement in choices
            if not ((replacement & ~survivor) & used)
        )
        if not legal:
          return False
        replacement = min(
            legal, key=lambda candidate: (
                -(candidate & survivor).bit_count(), candidate))
        if not local_overlap_wins(
            after, replacement, used | replacement
        ):
          return False
      return True

    winning = sum(local_wins(live_mask, basis, basis) for basis in bases)
    lex_winning = local_lex_wins(live_mask, min(bases), min(bases))
    overlap_winning = local_overlap_wins(
        live_mask, min(bases), min(bases))
    greedy_basis = 0
    while greedy_basis.bit_count() < rank:
      fresh = next(
          1 << i for i in range(len(full_split_arcs))
          if live_mask & (1 << i)
          and not greedy_basis & (1 << i)
          and split_is_flame(greedy_basis | (1 << i))
      )
      greedy_basis |= fresh
    greedy_overlap_winning = local_overlap_wins(
        live_mask, greedy_basis, greedy_basis)
    burn_once_instances += 1
    burn_once_instance_states += local_wins.cache_info().currsize
    if winning == 0 and burn_once_losing_instance is None:
      burn_once_losing_instance = (old_mask, rank, len(bases))
    if not lex_winning and lex_burn_once_losing_instance is None:
      lex_burn_once_losing_instance = (old_mask, rank, len(bases))
    if (
        not overlap_winning
        and overlap_burn_once_losing_instance is None
    ):
      overlap_burn_once_losing_instance = (old_mask, rank, len(bases))
    if (
        not greedy_overlap_winning
        and greedy_overlap_losing_instance is None
    ):
      greedy_overlap_losing_instance = (old_mask, rank, len(bases))
  assert burn_once_instances == 512
  assert burn_once_losing_instance is None, (
      "burn-once flame-basis candidate refuted",
      burn_once_losing_instance)
  assert split_local_union_failure is not None, (
      "complete flame greedoid unexpectedly became an interval greedoid")
  assert complete_lex_burn_once and complete_overlap_burn_once
  assert complete_greedy_overlap_burn_once
  assert lex_burn_once_losing_instance == (118, 8, 3), (
      "lexicographic burn-once boundary changed",
      lex_burn_once_losing_instance)
  assert overlap_burn_once_losing_instance is None, (
      "maximum-overlap flame policy refuted",
      overlap_burn_once_losing_instance)
  assert greedy_overlap_losing_instance is None, (
      "greedy-word maximum-overlap flame policy refuted",
      greedy_overlap_losing_instance)
  assert local_completion_losing_instance is None, (
      "deletion-ready flame candidate refuted",
      local_completion_losing_instance)

  # Move one vertex beyond the exhaustive census.  In the complete
  # five-vertex input the two source arcs and four private split arcs are
  # mandatory, while a basis chooses two of the four original arcs entering
  # each split-in vertex.  This leaves only 6^4 candidates, so check every
  # flame basis and every possible next input deletion.
  five_source = 9
  five_nodes = tuple(range(10))
  five_others = tuple(range(9))

  def five_in(v):
    return 2 * v - 1

  def five_out(v):
    return 2 * v

  five_arcs = [
      (five_source, 0), (five_source, 0),
      *((five_in(v), five_out(v)) for v in range(1, 5)),
  ]
  five_old_edges = []
  for v in range(1, 5):
    for u in range(5):
      if u != v:
        five_old_edges.append((u, v))
        five_arcs.append((0 if u == 0 else five_out(u), five_in(v)))
  five_arcs = tuple(five_arcs)
  five_old_edges = tuple(five_old_edges)
  five_cut_masks = {}
  for subset in range(1, 1 << len(five_others)):
    cut = 0
    for i, (u, v) in enumerate(five_arcs):
      if (
          subset & (1 << v)
          and (u == five_source or not subset & (1 << u))
      ):
        cut |= 1 << i
    five_cut_masks[subset] = cut
  five_full_connectivity = {
      v: min(
          cut.bit_count()
          for subset, cut in five_cut_masks.items()
          if subset & (1 << v)
      )
      for v in five_others
  }
  five_mandatory = (1 << 6) - 1
  five_incoming = tuple(
      tuple(i for i, (_, head) in enumerate(five_arcs)
            if i >= 6 and head == five_in(v))
      for v in range(1, 5)
  )
  five_bases = []
  five_ready_bases = []
  five_full_mask = (1 << len(five_arcs)) - 1
  for choices in product(*(
      tuple(choose_indices(indices, 2)) for indices in five_incoming
  )):
    basis = five_mandatory
    for pair in choices:
      for index in pair:
        basis |= 1 << index
    if not all(
        min(
            (basis & cut).bit_count()
            for subset, cut in five_cut_masks.items()
            if subset & (1 << v)
        ) == five_full_connectivity[v]
        for v in five_others
    ):
      continue
    five_bases.append(basis)
    ready = True
    for dead in range(6, len(five_arcs)):
      _, head = five_arcs[dead]
      incoming = sum(
          1 << i for i, (_, v) in enumerate(five_arcs) if v == head
      )
      full_after = five_full_mask & ~(1 << dead)
      sparse_after = (basis | incoming) & ~(1 << dead)
      expected = min(
          (full_after & cut).bit_count()
          for subset, cut in five_cut_masks.items()
          if subset & (1 << head)
      )
      observed = min(
          (sparse_after & cut).bit_count()
          for subset, cut in five_cut_masks.items()
          if subset & (1 << head)
      )
      if observed != expected:
        ready = False
        break
    if ready:
      five_ready_bases.append(basis)
  assert five_bases and five_ready_bases, (
      "complete five-vertex deletion-ready flame candidate refuted",
      len(five_bases), len(five_ready_bases))

  # Exhaust the non-complete five-vertex inputs as well.  Candidate bases can
  # be generated headwise from the exact full connectivity vector; stop as
  # soon as one deletion-ready flame is found.  This is finite evidence for
  # a two-flame lemma, not a substitute for its proof.
  five_cuts_by_target = {
      v: tuple(
          cut for subset, cut in five_cut_masks.items()
          if subset & (1 << v)
      )
      for v in five_others
  }
  five_sample_masks = set(range(1 << 16))
  five_sample_failure = None
  five_sample_two_bank_failure = None
  five_sample_no_single = 0
  five_sample_first_two_bank = None
  five_sample_candidates = 0
  for old_mask in sorted(five_sample_masks):
    live = five_mandatory | (old_mask << 6)
    connectivity = {
        v: min(
            (live & cut).bit_count()
            for cut in five_cuts_by_target[v]
        )
        for v in five_others
    }
    fixed = 3  # both parallel source arcs
    for v in range(1, 5):
      if connectivity[five_out(v)]:
        fixed |= 1 << (1 + v)
    head_choices = []
    for v, indices in zip(range(1, 5), five_incoming):
      live_indices = tuple(i for i in indices if live & (1 << i))
      head_choices.append(tuple(choose_indices(
          live_indices, connectivity[five_in(v)])))
    ready_basis = None
    flame_bases = []
    for choices in product(*head_choices):
      basis = fixed
      for selected in choices:
        for index in selected:
          basis |= 1 << index
      five_sample_candidates += 1
      if not all(
          min((basis & cut).bit_count()
              for cut in five_cuts_by_target[v]) == connectivity[v]
          for v in five_others
      ):
        continue
      flame_bases.append(basis)
      ready = True
      for dead in range(6, len(five_arcs)):
        dead_bit = 1 << dead
        if not live & dead_bit:
          continue
        _, head = five_arcs[dead]
        incoming = sum(
            1 << i
            for i, (_, w) in enumerate(five_arcs)
            if w == head and live & (1 << i)
        )
        full_after = live & ~dead_bit
        sparse_after = (basis | incoming) & ~dead_bit
        expected = min(
            (full_after & cut).bit_count()
            for cut in five_cuts_by_target[head]
        )
        observed = min(
            (sparse_after & cut).bit_count()
            for cut in five_cuts_by_target[head]
        )
        if observed != expected:
          ready = False
          break
      if ready:
        ready_basis = basis
        break
    if ready_basis is None:
      five_sample_no_single += 1
      if five_sample_failure is None:
        five_sample_failure = (old_mask, connectivity, len(flame_bases))

      def sampled_bank_ready(bank):
        for dead in range(6, len(five_arcs)):
          dead_bit = 1 << dead
          if not live & dead_bit:
            continue
          _, head = five_arcs[dead]
          incoming = sum(
              1 << i
              for i, (_, w) in enumerate(five_arcs)
              if w == head and live & (1 << i)
          )
          full_after = live & ~dead_bit
          sparse_after = (bank | incoming) & ~dead_bit
          expected = min(
              (full_after & cut).bit_count()
              for cut in five_cuts_by_target[head]
          )
          observed = min(
              (sparse_after & cut).bit_count()
              for cut in five_cuts_by_target[head]
          )
          if observed != expected:
            return False
        return True

      two_bank = next((
          (left, right)
          for left, right in choose_indices(flame_bases, 2)
          if sampled_bank_ready(left | right)
      ), None)
      if two_bank is None:
        five_sample_two_bank_failure = (
            old_mask, connectivity, len(flame_bases))
        break
      if five_sample_first_two_bank is None:
        five_sample_first_two_bank = (
            old_mask, two_bank, (two_bank[0] | two_bank[1]).bit_count())
  assert five_sample_failure is not None, (
      "five-vertex single-flame boundary unexpectedly disappeared")
  assert five_sample_failure[0] == 5836 and five_sample_failure[2] == 4, (
      "five-vertex first single-flame counterexample changed",
      five_sample_failure)
  assert five_sample_no_single == 104, (
      "five-vertex single-flame census changed",
      five_sample_no_single)
  assert five_sample_two_bank_failure is None, (
      "two-flame local-completion candidate refuted",
      five_sample_two_bank_failure)

  # The encouraging maximum-overlap rule is not a theorem of abstract
  # greedoids.  This five-element greedoid is an exact smallest-search
  # witness: its greedy feasible-word basis loses under maximum-overlap
  # repair, although six other initial bases have a winning burn-once
  # strategy.  Any proof must therefore use flame/tight-cut structure.
  abstract_feasible = {
      0, 2, 4, 6, 7, 12, 13, 14,
      16, 18, 20, 21, 22, 24, 25, 26,
  }
  abstract_bases = tuple(
      mask for mask in abstract_feasible if mask.bit_count() == 3)
  assert all(
      mask == 0 or any(
          mask & (1 << i)
          and (mask ^ (1 << i)) in abstract_feasible
          for i in range(5)
      )
      for mask in abstract_feasible
  )
  assert all(
      any(
          larger & ~smaller & (1 << i)
          and (smaller | (1 << i)) in abstract_feasible
          for i in range(5)
      )
      for larger in abstract_feasible
      for smaller in abstract_feasible
      if larger.bit_count() > smaller.bit_count()
  )

  @lru_cache(None)
  def abstract_live_bases(live):
    return tuple(
        basis for basis in abstract_bases if not basis & ~live)

  @lru_cache(None)
  def abstract_burn_win(live, basis, used):
    for i in range(5):
      dead = 1 << i
      if not live & dead:
        continue
      after = live ^ dead
      choices = abstract_live_bases(after)
      if not choices:
        continue
      if not basis & dead:
        if not abstract_burn_win(after, basis, used):
          return False
        continue
      survivor = basis ^ dead
      if not any(
          not ((replacement & ~survivor) & used)
          and abstract_burn_win(after, replacement, used | replacement)
          for replacement in choices
      ):
        return False
    return True

  @lru_cache(None)
  def abstract_overlap_win(live, basis, used):
    for i in range(5):
      dead = 1 << i
      if not live & dead:
        continue
      after = live ^ dead
      choices = abstract_live_bases(after)
      if not choices:
        continue
      if not basis & dead:
        if not abstract_overlap_win(after, basis, used):
          return False
        continue
      survivor = basis ^ dead
      legal = tuple(
          replacement for replacement in choices
          if not ((replacement & ~survivor) & used)
      )
      if not legal:
        return False
      replacement = min(
          legal, key=lambda candidate: (
              -(candidate & survivor).bit_count(), candidate))
      if not abstract_overlap_win(
          after, replacement, used | replacement
      ):
        return False
    return True

  abstract_greedy = 0
  while abstract_greedy.bit_count() < 3:
    abstract_greedy |= next(
        1 << i for i in range(5)
        if not abstract_greedy & (1 << i)
        and (abstract_greedy | (1 << i)) in abstract_feasible
    )
  abstract_winning_bases = tuple(
      basis for basis in abstract_bases
      if abstract_burn_win(31, basis, basis)
  )
  assert abstract_greedy == 7
  assert not abstract_overlap_win(31, abstract_greedy, abstract_greedy)
  assert len(abstract_winning_bases) == 6

  root = 0
  vertices = tuple(range(5))
  edges = tuple(
      (u, v) for u in vertices for v in vertices
      if u != v and v != root
  )
  edge_count = len(edges)

  # For a selected subgraph F, lambda_F(root,v) is the minimum number of
  # selected arcs entering a vertex set U with v in U and root outside U.
  # There are only 2^(n-1) such U, so bit masks make the full census cheap.
  cut_masks = {}
  for subset in range(1, 1 << (len(vertices) - 1)):
    members = {
        v for v in vertices[1:] if subset & (1 << (v - 1))
    }
    cut = 0
    for i, (u, v) in enumerate(edges):
      if u not in members and v in members:
        cut |= 1 << i
    cut_masks[subset] = cut

  feasible = [False] * (1 << edge_count)
  by_size = [[] for _ in range(2 * (len(vertices) - 1) + 1)]
  for mask in range(1 << edge_count):
    indegree = [0] * len(vertices)
    capped = True
    for i, (_, v) in enumerate(edges):
      if mask & (1 << i):
        indegree[v] += 1
        if indegree[v] > 2:
          capped = False
          break
    if not capped:
      continue
    is_flame = True
    for v in vertices[1:]:
      connectivity = min(
          (mask & cut).bit_count()
          for subset, cut in cut_masks.items()
          if subset & (1 << (v - 1))
      )
      if connectivity != indegree[v]:
        is_flame = False
        break
    if is_flame:
      feasible[mask] = True
      by_size[mask.bit_count()].append(mask)

  comparisons = 0
  for smaller in (
      mask for masks in by_size for mask in masks
  ):
    augmentable = 0
    for i in range(edge_count):
      bit = 1 << i
      if not (smaller & bit) and feasible[smaller | bit]:
        augmentable |= bit
    for size in range(smaller.bit_count() + 1, len(by_size)):
      for larger in by_size[size]:
        comparisons += 1
        assert (larger & ~smaller & augmentable), (
            "cap-two flame augmentation failed",
            tuple(edges[i] for i in range(edge_count)
                  if smaller & (1 << i)),
            tuple(edges[i] for i in range(edge_count)
                  if larger & (1 << i)),
        )

  print("source-bottleneck flame-greedoid probe:")
  print(f"  all {split_cases} target/subgraph pairs in the complete "
        "four-vertex flow graph satisfy the vertex-split equivalence")
  print("  every transformed local connectivity is at most two by the "
        "two-parallel-arc source cut")
  print(f"  transformed complete instance: rank={split_rank}, "
        f"flame bases={len(split_bases)}, "
        "matroid basis exchange=" +
        ("holds" if basis_exchange_failure is None else "fails"))
  print(f"  one-flame + deletion-head in-list local completion fails after "
        f"{local_completion_checks} exact basis/deletion checks; first "
        f"failure={local_completion_failure[:5]}")
  print(f"  smallest local-completion bank on this fixture uses "
        f"{local_completion_bank[0]} flame bases "
        f"(indices={local_completion_bank[1]}, "
        f"union arcs={local_completion_bank[2].bit_count()})")
  print(f"  all {len(decompositions)} bases decompose into two branchings; "
        f"{nested_cut_checks} largest-tight-cut admissions fill a fresh "
        "second-layer head and strictly shrink an unfinished target cut")
  print(f"  equal-rank online burn-once basis game: "
        f"winning initial bases={burn_once_initial_wins}/{len(split_bases)}, "
        f"states={wins_burn_once.cache_info().currsize}")
  print("  winning-basis indices:",
        tuple(split_bases.index(basis) for basis in burn_once_winning_bases))
  print("  interval/local-union property on the complete flame greedoid=",
        split_local_union_failure is None)
  print(f"  lexicographically first legal burn-once policy wins complete="
        f"{complete_lex_burn_once}")
  print(f"  maximum-survivor-overlap policy wins complete="
        f"{complete_overlap_burn_once}")
  print(f"  greedy feasible-word basis + maximum-overlap repair wins "
        f"complete={complete_greedy_overlap_burn_once}")
  print(f"  all {burn_once_instances} transformed four-vertex subgraphs "
        f"have a winning burn-once initial basis="
        f"{burn_once_losing_instance is None} "
        f"({burn_once_instance_states} exact states)")
  print(f"  all transformed four-vertex subgraphs have a deletion-ready "
        f"single flame={local_completion_losing_instance is None} "
        f"({local_completion_witnesses} basis witnesses)")
  print("  lexicographically first legal policy wins all subgraphs=",
        lex_burn_once_losing_instance is None,
        "first loss=", lex_burn_once_losing_instance)
  print("  maximum-survivor-overlap policy wins all subgraphs=",
        overlap_burn_once_losing_instance is None,
        "first loss=", overlap_burn_once_losing_instance)
  print("  greedy-word + maximum-overlap wins all subgraphs=",
        greedy_overlap_losing_instance is None,
        "first loss=", greedy_overlap_losing_instance)
  print(f"  complete five-vertex transformed graph: "
        f"deletion-ready flames={len(five_ready_bases)}/"
        f"{len(five_bases)}")
  print(f"  exhaustive five-vertex census: "
        f"{len(five_sample_masks)} graphs, "
        f"{five_sample_candidates} candidate flames, "
        f"first existential failure={five_sample_failure}")
  print(f"  graphs needing two flames={five_sample_no_single}; "
        f"first two-flame witness={five_sample_first_two_bank}; "
        f"first two-flame failure={five_sample_two_bank_failure}")
  print("  first single-flame counterexample input arcs=", tuple(
      five_old_edges[i] for i in range(16)
      if five_sample_failure[0] & (1 << i)))
  print("  abstract-greedoid boundary: greedy maximum-overlap loses, "
        f"but {len(abstract_winning_bases)}/{len(abstract_bases)} other "
        "initial bases win; a proof must use flame structure")
  if basis_exchange_failure is not None:
    left, right, dead = basis_exchange_failure
    print("  first basis-exchange failure (left, right, struck arc):")
    print("   ", tuple(
        full_split_arcs[i] for i in range(len(full_split_arcs))
        if left & (1 << i)))
    print("   ", tuple(
        full_split_arcs[i] for i in range(len(full_split_arcs))
        if right & (1 << i)))
    print("   ", full_split_arcs[dead.bit_length() - 1])
    print(f"  every live replacement basis needs at least "
          f"{minimum_new_arcs} new arcs")
  print(f"  complete five-vertex flow graph: m={edge_count}, "
        f"feasible capped flames={sum(feasible)}")
  print(f"  all {comparisons} ordered unequal-size feasible pairs augment")
  print("  the general augmentation bridge now uses Joó's ordinary flame "
        "greedoid on the transformed graph; no capped-greedoid inference "
        "is needed")

def verify_shortest_flame_cursor_candidate():
  """Separate arbitrary flames from shortest two-multipath preservers.

  Round 75's maximum-overlap/no-return conjecture is false one vertex beyond
  its original census.  This command pins the five-vertex counterexample,
  including the exact shortest-pair labels along the losing deletion word.
  It then checks the narrower object that the ES accounting actually needs:
  a minimum-size preserver of *shortest* pairs of internally vertex-disjoint
  paths.  On the complete five-vertex graph its 81 bases are a headwise
  product and a continued, target-label-reset maximum-overlap policy wins.

  A separate sparse six-vertex graph shows why the shortest qualification is
  substantive.  Its arbitrary flame game loses from the greedy basis even
  when a head's states are reset whenever that head's shortest-pair label
  rises; only 48 of 140 initial flames win.  Its unique shortest preserver
  wins the same exact online game.  The direct product checks below also
  verify the tight-cover invariant: every optimum last pair contains an
  ordinary-shortest arc, so all non-shortest nonloops occupy one parallel
  class in the local rank-two initial matroid.  The finite checks in this
  command isolate the structural premise; the depth-refined deadline wave
  is checked independently by --verify-shared-residual-reparenting.
  """
  import os
  from functools import lru_cache
  from itertools import combinations, product

  def make_instance(vertex_count, old_edges):
    edge_count = len(old_edges)
    full_mask = (1 << edge_count) - 1
    incoming = tuple(
        tuple(i for i, (_, w) in enumerate(old_edges) if w == v)
        for v in range(1, vertex_count)
    )
    head_masks = tuple(
        sum(1 << i for i in indices) for indices in incoming
    )
    node_count = 1 + 2 * (vertex_count - 1)

    def in_node(v):
      return 1 + 2 * (v - 1)

    def out_node(v):
      return 2 + 2 * (v - 1)

    @lru_cache(None)
    def pair_label(live, target):
      # Two units of min-cost flow in the standard vertex split.  Original
      # arcs have unit cost and private split arcs have unit capacity, zero
      # cost.  Bellman--Ford is enough for these six-vertex exact instances
      # and correctly handles negative reverse residual arcs.
      adjacency = [[] for _ in range(node_count)]
      residual = []

      def add_arc(u, v, capacity, cost):
        index = len(residual)
        residual.extend((
            [v, capacity, cost, index + 1],
            [u, 0, -cost, index],
        ))
        adjacency[u].append(index)
        adjacency[v].append(index + 1)

      for v in range(1, vertex_count):
        add_arc(in_node(v), out_node(v), 1, 0)
      for i, (u, v) in enumerate(old_edges):
        if live & (1 << i):
          add_arc(0 if u == 0 else out_node(u), in_node(v), 1, 1)

      source, sink = 0, in_node(target)
      total = 0
      for _ in range(2):
        distance = [10 ** 9] * node_count
        parent_edge = [-1] * node_count
        distance[source] = 0
        for _ in range(node_count - 1):
          changed = False
          for u in range(node_count):
            if distance[u] == 10 ** 9:
              continue
            for edge_index in adjacency[u]:
              v, capacity, cost, _ = residual[edge_index]
              if capacity and distance[v] > distance[u] + cost:
                distance[v] = distance[u] + cost
                parent_edge[v] = edge_index
                changed = True
          if not changed:
            break
        if parent_edge[sink] < 0:
          return None
        total += distance[sink]
        v = sink
        while v != source:
          edge_index = parent_edge[v]
          reverse = residual[edge_index][3]
          residual[edge_index][1] -= 1
          residual[reverse][1] += 1
          v = residual[reverse][0]
      return total

    @lru_cache(None)
    def labels(live):
      return tuple(
          pair_label(live, v) for v in range(1, vertex_count)
      )

    bases = []
    choices = tuple(
        tuple(sum(1 << i for i in pair)
              for pair in combinations(indices, 2))
        for indices in incoming
    )
    for selected in product(*choices):
      mask = 0
      for part in selected:
        mask |= part
      if all(value is not None for value in labels(mask)):
        bases.append(mask)
    bases = tuple(sorted(bases))
    basis_labels = {basis: labels(basis) for basis in bases}

    @lru_cache(None)
    def live_bases(live):
      return tuple(basis for basis in bases if not basis & ~live)

    @lru_cache(None)
    def shortest_bases(live):
      live_labels = labels(live)
      return tuple(
          basis for basis in bases
          if not basis & ~live and basis_labels[basis] == live_labels
      )

    return {
        "edges": old_edges,
        "vertex_count": vertex_count,
        "edge_count": edge_count,
        "full_mask": full_mask,
        "head_masks": head_masks,
        "incoming": incoming,
        "pair_label": pair_label,
        "labels": labels,
        "bases": bases,
        "live_bases": live_bases,
        "shortest_bases": shortest_bases,
    }

  def local_shortest_product(instance):
    """All headwise products of directly optimum last-arc pairs."""
    full = instance["full_mask"]
    full_labels = instance["labels"](full)
    projections = []
    for head, indices in enumerate(instance["incoming"], start=1):
      head_mask = instance["head_masks"][head - 1]
      choices = []
      for pair in combinations(indices, 2):
        pair_mask = sum(1 << i for i in pair)
        constrained = (full & ~head_mask) | pair_mask
        if instance["pair_label"](constrained, head) == \
            full_labels[head - 1]:
          choices.append(pair_mask)
      projections.append(tuple(choices))
    answer = []
    for selected in product(*projections):
      mask = 0
      for part in selected:
        mask |= part
      answer.append(mask)
    return tuple(sorted(answer)), tuple(map(len, projections))

  def reset_used(instance, live, after, basis, used):
    before_labels = instance["labels"](live)
    after_labels = instance["labels"](after)
    for head, head_mask in enumerate(instance["head_masks"]):
      if after_labels[head] != before_labels[head]:
        used = (used & ~head_mask) | (basis & after & head_mask)
    return used

  def solve_cap_one(instance, basis_family, initial, deterministic=False):
    edge_count = instance["edge_count"]
    full_mask = instance["full_mask"]
    states = 0

    @lru_cache(None)
    def wins(live, basis, used):
      nonlocal states
      states += 1
      for i in range(edge_count):
        dead = 1 << i
        if not live & dead:
          continue
        after = live ^ dead
        choices = basis_family(after)
        if not choices:
          continue
        reset = reset_used(instance, live, after, basis, used)
        if not basis & dead:
          if not wins(after, basis, reset):
            return False
          continue
        survivor = basis ^ dead
        legal = tuple(
            candidate for candidate in choices
            if not ((candidate & ~survivor) & reset)
        )
        if not legal:
          return False
        if deterministic:
          replacement = min(
              legal,
              key=lambda candidate: (
                  -(candidate & survivor).bit_count(), candidate),
          )
          if not wins(after, replacement, reset | replacement):
            return False
        elif not any(
            wins(after, replacement, reset | replacement)
            for replacement in legal
        ):
          return False
      return True

    result = wins(full_mask, initial, initial)
    return result, states

  complete_edges = tuple(
      (u, v) for v in range(1, 5) for u in range(5) if u != v
  )
  complete = make_instance(5, complete_edges)
  assert len(complete["bases"]) == 783
  greedy = min(complete["bases"])
  assert greedy == 13107

  # The Round-75 unrestricted maximum-overlap policy loses after four
  # rank-preserving deletions.  The final repair must reuse 4->2, which was
  # admitted after the second deletion and retired after the third.
  deletion_word = (0, 4, 2, 5)
  live, basis, used = complete["full_mask"], greedy, greedy
  label_trace = [complete["labels"](live)]
  legal_counts = []
  for i in deletion_word:
    dead = 1 << i
    after = live ^ dead
    choices = complete["live_bases"](after)
    assert choices
    if basis & dead:
      survivor = basis ^ dead
      legal = tuple(
          candidate for candidate in choices
          if not ((candidate & ~survivor) & used)
      )
      legal_counts.append(len(legal))
      if legal:
        basis = min(
            legal,
            key=lambda candidate: (
                -(candidate & survivor).bit_count(), candidate),
        )
        used |= basis
    live = after
    label_trace.append(complete["labels"](live))
  assert legal_counts == [270, 63, 18, 0]
  assert label_trace == [
      (3, 3, 3, 3),
      (4, 3, 3, 3),
      (4, 4, 3, 3),
      (5, 4, 3, 3),
      (5, 4, 3, 3),
  ]
  terminal_bases = complete["live_bases"](live)
  terminal_survivor = basis & live
  assert terminal_bases
  assert all(
      (candidate & ~terminal_survivor) & used
      for candidate in terminal_bases
  )
  reused = min(
      terminal_bases,
      key=lambda candidate: (
          -(candidate & terminal_survivor).bit_count(), candidate),
  )
  assert (
      (reused & ~terminal_survivor) & used
      == 1 << complete_edges.index((4, 2))
  )

  initial_shortest = complete["shortest_bases"](complete["full_mask"])
  assert len(initial_shortest) == 81 and greedy in initial_shortest
  complete_local_product, complete_local_sizes = \
      local_shortest_product(complete)
  assert complete_local_product == initial_shortest
  assert complete_local_sizes == (3, 3, 3, 3)
  projection_sizes = []
  for head_mask in complete["head_masks"]:
    projection_sizes.append(len({
        basis & head_mask for basis in initial_shortest
    }))
  assert projection_sizes == [3, 3, 3, 3]
  projection_product = 1
  for size in projection_sizes:
    projection_product *= size
  assert len(initial_shortest) == projection_product
  shortest_policy_wins, shortest_states = solve_cap_one(
      complete, complete["shortest_bases"], greedy, deterministic=True
  )
  assert shortest_policy_wins

  sparse_edges = (
      (0, 1), (2, 1), (5, 1),
      (0, 2), (4, 2), (5, 2),
      (2, 3), (4, 3), (5, 3),
      (0, 4), (2, 4), (5, 4),
      (1, 5), (3, 5), (4, 5),
  )
  sparse = make_instance(6, sparse_edges)
  assert len(sparse["bases"]) == 140
  sparse_greedy = min(sparse["bases"])
  assert sparse_greedy == 14043
  greedy_wins, greedy_states = solve_cap_one(
      sparse, sparse["live_bases"], sparse_greedy
  )
  assert not greedy_wins

  arbitrary_winners = []
  arbitrary_state_sum = 0
  for initial in sparse["bases"]:
    wins, states = solve_cap_one(
        sparse, sparse["live_bases"], initial
    )
    arbitrary_state_sum += states
    if wins:
      arbitrary_winners.append(initial)
  assert len(arbitrary_winners) == 48

  sparse_shortest = sparse["shortest_bases"](sparse["full_mask"])
  assert sparse_shortest == (22235,)
  sparse_local_product, sparse_local_sizes = \
      local_shortest_product(sparse)
  assert sparse_local_product == sparse_shortest
  assert sparse_local_sizes == (1, 1, 1, 1, 1)
  sparse_policy_wins, sparse_shortest_states = solve_cap_one(
      sparse, sparse["shortest_bases"], sparse_shortest[0],
      deterministic=True,
  )
  assert sparse_policy_wins

  product_stress = int(
      os.environ.get("LNF_SHORTEST_PRODUCT_STRESS", "0"))
  product_stress_n = int(
      os.environ.get("LNF_SHORTEST_PRODUCT_N", "7"))
  product_stress_indegree = int(
      os.environ.get("LNF_SHORTEST_PRODUCT_INDEGREE", "3"))
  product_stress_seed = int(
      os.environ.get("LNF_SHORTEST_PRODUCT_SEED", "81002"))
  product_stress_checks = 0
  if product_stress:
    product_rng = random.Random(product_stress_seed)
    for _ in range(product_stress):
      stress_edges = []
      for v in range(1, product_stress_n):
        tails = product_rng.sample(
            [u for u in range(product_stress_n) if u != v],
            product_stress_indegree)
        stress_edges.extend((u, v) for u in tails)
      stress_edges = tuple(stress_edges)
      stress = make_instance(product_stress_n, stress_edges)
      shortest = stress["shortest_bases"](stress["full_mask"])
      if not shortest:
        continue
      projections = tuple({
          basis & head_mask for basis in shortest
      } for head_mask in stress["head_masks"])
      product_size = 1
      for choices in projections:
        product_size *= len(choices)
      assert len(shortest) == product_size, (
          "shortest-preserver head product failed",
          stress_edges, stress["labels"](stress["full_mask"]),
          len(shortest), tuple(len(choices) for choices in projections),
          tuple(shortest))

      # The global projection identity above does not by itself show that
      # every locally optimum last-arc pair occurs in a preserver.  Compute
      # those local initial-matroid bases directly by forbidding only the
      # other arcs entering the queried head, then test their full product.
      full_labels = stress["labels"](stress["full_mask"])
      out = [[] for _ in range(product_stress_n)]
      for u, v in stress_edges:
        out[u].append(v)
      distance = [10 ** 9] * product_stress_n
      distance[0] = 0
      queue = [0]
      for u in queue:
        for v in out[u]:
          if distance[v] == 10 ** 9:
            distance[v] = distance[u] + 1
            queue.append(v)
      local_projections = []
      for head, indices in enumerate(stress["incoming"], start=1):
        choices = []
        head_mask = stress["head_masks"][head - 1]
        for pair in combinations(indices, 2):
          pair_mask = sum(1 << i for i in pair)
          constrained = (
              stress["full_mask"] & ~head_mask) | pair_mask
          if stress["pair_label"](constrained, head) == \
              full_labels[head - 1]:
            assert any(
                distance[stress_edges[i][0]] + 1 == distance[head]
                for i in pair
            ), (
                "locally shortest last-arc pair contains no ordinary "
                "shortest-path last arc",
                stress_edges, full_labels, head,
                tuple(stress_edges[i] for i in pair), tuple(distance))
            choices.append(pair_mask)
        assert choices
        local_projections.append(tuple(choices))
      local_product_size = 1
      for choices in local_projections:
        local_product_size *= len(choices)
      if local_product_size <= 100000:
        local_selections = product(*local_projections)
      else:
        local_selections = (
            tuple(product_rng.choice(choices)
                  for choices in local_projections)
            for _ in range(100000)
        )
      for selected in local_selections:
        mask = 0
        for part in selected:
          mask |= part
        assert stress["labels"](mask) == full_labels, (
            "locally shortest last-arc bases do not compose",
            stress_edges, full_labels,
            tuple(tuple(stress_edges[i]
                        for i in range(len(stress_edges))
                        if part & (1 << i))
                  for part in selected),
            stress["labels"](mask),
            tuple(len(choices) for choices in local_projections))
      product_stress_checks += 1

  print("shortest two-multipath cursor probe:")
  print("  complete five-vertex graph: 783 flame bases; greedy "
        "maximum-overlap no-return fails on deletions",
        tuple(complete_edges[i] for i in deletion_word))
  print("  shortest-pair label trace:", tuple(label_trace))
  print("  forced parked-arc reuse:", (4, 2))
  print("  shortest-preserver bases=81=3^4 (headwise product); "
        f"target-label maximum-overlap wins ({shortest_states} states)")
  print("  sparse six-vertex boundary: arbitrary target-label cap-one "
        f"winners={len(arbitrary_winners)}/140; greedy loses "
        f"({greedy_states} states, {arbitrary_state_sum} classification "
        "states)")
  print("  its unique shortest preserver wins the exact online policy "
        f"({sparse_shortest_states} states)")
  if product_stress:
    print(f"  random n={product_stress_n}, "
          f"indegree={product_stress_indegree} head-product instances="
          f"{product_stress_checks}")
  print("  finite checks certify the tight-cover/head-product invariant; "
        "the depth-refined deadline wave is checked by the shared-residual "
        "probe")

def verify_shared_residual_reparenting():
  """Exact small-graph audit of residual and equality-closure candidates.

  This is a falsification battery, not a proof.  It independently
  enumerates optimal edge-disjoint path pairs, every shortest-path tree,
  the Suurballe--Tarjan simultaneous labeling process, and sparse
  preservers obtained by choosing one tight non-tree last arc per head.
  It checks the Cartesian identity, hard-codes counterexamples to the
  strict last-arc converse, strict equality DAG, and full cyclic equality
  closure, then continues stress-testing all three boundaries.  It also
  compares the Suurballe--Tarjan processing-pivot value with the exact
  constrained value of every non-tree last arc.  The value is exact for
  strict causal states whose pivot precedes their head.  A permanent
  seven-vertex fixture shows that usability is not enough when an arc is
  processed only at its own head; unusable gammoid loops form the other
  boundary.  A permanent cumulative-deletion fixture also shows that the
  rank-two constrained valuation's quartet topology can rotate while the
  optimum value of its head stays fixed; optional word stress audits
  refinements, contractions, and rotations independently.
  """
  import os
  from itertools import combinations as choose_indices, product

  INF = 10 ** 9

  def bfs_dist(n, edges, live):
    out = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
      if live & (1 << i): out[u].append(v)
    dist = [INF] * n
    dist[0] = 0
    queue = [0]
    for u in queue:
      for v in out[u]:
        if dist[v] == INF:
          dist[v] = dist[u] + 1
          queue.append(v)
    return tuple(dist)

  def all_spts(n, edges, live):
    dist = bfs_dist(n, edges, live)
    if any(value == INF for value in dist): return ()
    choices = []
    for v in range(1, n):
      choices.append(tuple(
          i for i, (u, w) in enumerate(edges)
          if w == v and live & (1 << i)
          and dist[u] + 1 == dist[v]
      ))
    return tuple((dist, parents) for parents in product(*choices))

  def tree_component(parent_vertex, unlabeled, start):
    if not start in unlabeled: return frozenset()
    adj = {v: [] for v in unlabeled}
    for v in range(1, len(parent_vertex)):
      p = parent_vertex[v]
      if v in unlabeled and p in unlabeled:
        adj[v].append(p)
        adj[p].append(v)
    seen, queue = {start}, [start]
    for u in queue:
      for v in adj[u]:
        if not v in seen:
          seen.add(v)
          queue.append(v)
    return frozenset(seen)

  def st_run(n, edges, live, dist, parent_edges):
    parent_vertex = [-1] * n
    tree_edges = set(parent_edges)
    for i in parent_edges:
      u, v = edges[i]
      parent_vertex[v] = u
    label = [INF] * n
    label[0] = 0
    unlabeled = set(range(n))
    unprocessed = {
        i for i in range(len(edges))
        if live & (1 << i) and not i in tree_edges
    }
    processed, order = {}, []
    while True:
      candidates = [v for v in unlabeled if label[v] < INF]
      if not candidates: break
      q = min(candidates, key=lambda v: (label[v], v))
      order.append(q)
      before = tree_component(parent_vertex, unlabeled, q)
      unlabeled.remove(q)
      after_component = {}
      for x in before:
        if x == q:
          after_component[x] = None
        elif not x in after_component:
          component = tree_component(parent_vertex, unlabeled, x)
          marker = min(component)
          for y in component: after_component[y] = marker
      for i in tuple(unprocessed):
        x, y = edges[i]
        if x not in before or y not in before: continue
        if x != q and after_component[x] == after_component[y]:
          continue
        value = label[q] + 1 + dist[x] - dist[y]
        processed[i] = (q, value)
        unprocessed.remove(i)
        if y in unlabeled and value < label[y]:
          label[y] = value
    tight = frozenset(
        i for i, (_, value) in processed.items()
        if value == label[edges[i][1]]
    )
    return tuple(label), tight, processed, tuple(order)

  def deadline_st_run(
      n, edges, live, dist, parent_edges, lower=None):
    """Reference implementation of the depth-refined deadline wave.

    This deliberately uses explicit tree paths.  The theorem-level
    implementation replaces each path scan by the online separator-tree
    oracle; the exact checker keeps the slow version so that the scheduling
    argument is tested independently of that data structure.
    """
    parent_vertex = [-1] * n
    tree_edges = set(parent_edges)
    tree_adj = [[] for _ in range(n)]
    for i in parent_edges:
      u, v = edges[i]
      parent_vertex[v] = u
      tree_adj[u].append(v)
      tree_adj[v].append(u)
    trial = [0] * n if lower is None else list(lower)
    trial[0] = 0
    label = [INF] * n
    settled_at = [INF] * n
    order = []
    first = min(trial)
    # Every finite two-path residual label is at most 2n in these unit-cost
    # tests.  The extra margin turns a missing pair into an assertion rather
    # than an infinite loop in the reference scheduler.
    for level in range(first, 3 * n + 1):
      current = sorted(
          (
              v for v in range(n)
              if settled_at[v] == INF and trial[v] == level
          ),
          key=lambda v: (dist[v], v),
      )
      for v in current:
        if v == 0:
          if level != 0: continue
          label[v] = 0
          settled_at[v] = len(order)
          order.append(v)
          continue
        passed = False
        for i, (a, b) in enumerate(edges):
          if b != v or i in tree_edges or not (live & (1 << i)):
            continue
          path = tree_path(tree_adj, a, b)
          earlier = [x for x in path if settled_at[x] < INF]
          if not earlier: continue
          q = min(earlier, key=settled_at.__getitem__)
          reduced = 1 + dist[a] - dist[b]
          if label[q] + reduced == level:
            passed = True
            break
        if passed:
          label[v] = level
          settled_at[v] = len(order)
          order.append(v)
        else:
          trial[v] += 1
    return tuple(label), tuple(order)

  def all_simple_paths(n, edges, live, target):
    out = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
      if live & (1 << i): out[u].append((i, v))
    paths = []
    def visit(u, vertices, arcs):
      if u == target:
        paths.append(tuple(arcs))
        return
      for i, v in out[u]:
        if not v in vertices:
          visit(v, vertices + (v,), arcs + (i,))
    visit(0, (0,), ())
    return paths

  def optimum(n, edges, live):
    labels = [None] * n
    last = [frozenset() for _ in range(n)]
    for v in range(1, n):
      paths = all_simple_paths(n, edges, live, v)
      best, pairs = INF, []
      for a in range(len(paths)):
        aset = set(paths[a])
        for b in range(a + 1, len(paths)):
          if aset.isdisjoint(paths[b]):
            cost = len(paths[a]) + len(paths[b])
            if cost < best:
              best, pairs = cost, [(paths[a], paths[b])]
            elif cost == best:
              pairs.append((paths[a], paths[b]))
      if best < INF:
        labels[v] = best
        last[v] = frozenset(
            path[-1] for pair in pairs for path in pair
        )
    return tuple(labels), tuple(last)

  def optimum_last_pairs(n, edges, live):
    """Exact optimum last-arc pairs, kept separate from their projection."""
    answer = [frozenset() for _ in range(n)]
    for v in range(1, n):
      paths = all_simple_paths(n, edges, live, v)
      best = INF
      pairs = set()
      for a in range(len(paths)):
        aset = set(paths[a])
        for b in range(a + 1, len(paths)):
          if aset.isdisjoint(paths[b]):
            cost = len(paths[a]) + len(paths[b])
            pair = frozenset((paths[a][-1], paths[b][-1]))
            if cost < best:
              best, pairs = cost, {pair}
            elif cost == best:
              pairs.add(pair)
      answer[v] = frozenset(pairs)
    return tuple(answer)

  def forced_last_values(n, edges, live):
    """Exact constrained pair value of every surviving last arc."""
    answer = [{} for _ in range(n)]
    for v in range(1, n):
      paths = all_simple_paths(n, edges, live, v)
      for a in range(len(paths)):
        aset = set(paths[a])
        for b in range(a + 1, len(paths)):
          if not aset.isdisjoint(paths[b]):
            continue
          value = len(paths[a]) + len(paths[b])
          for index in (paths[a][-1], paths[b][-1]):
            answer[v][index] = min(
                value, answer[v].get(index, INF))
    return tuple(answer)

  def constrained_last_pair_values(n, edges, live):
    """Exact rank-two valuation on surviving incoming-arc pairs."""
    answer = [{} for _ in range(n)]
    for v in range(1, n):
      paths = all_simple_paths(n, edges, live, v)
      for a in range(len(paths)):
        aset = set(paths[a])
        for b in range(a + 1, len(paths)):
          if not aset.isdisjoint(paths[b]):
            continue
          left, right = paths[a][-1], paths[b][-1]
          if left == right:
            continue
          pair = tuple(sorted((left, right)))
          value = len(paths[a]) + len(paths[b])
          answer[v][pair] = min(
              value, answer[v].get(pair, INF))
    return tuple(answer)

  def quartet_signature(values, quartet):
    """Return the tropical four-point equality pattern of one quartet.

    A finite rank-two valuated-matroid quartet has its minimum attained at
    least twice.  Under the tree-metric correspondence a unique maximum
    names the resolved split; three equal sums name an unresolved star.
    Recording the entire maximum set also turns a malformed valuation into
    an explicit assertion rather than silently assigning it a topology.
    """
    a, b, c, d = quartet
    pairs = (
        (tuple(sorted((a, b))), tuple(sorted((c, d)))),
        (tuple(sorted((a, c))), tuple(sorted((b, d)))),
        (tuple(sorted((a, d))), tuple(sorted((b, c)))),
    )
    if any(pair not in values for product_pair in pairs
           for pair in product_pair):
      return None
    sums = tuple(
        values[left] + values[right] for left, right in pairs)
    minimum = min(sums)
    assert sum(value == minimum for value in sums) >= 2, (
        "constrained last-pair values violate tropical Plucker",
        quartet, sums, values)
    maximum = max(sums)
    return tuple(
        index for index, value in enumerate(sums)
        if value == maximum), sums

  def coloop_cover_bases(bases):
    """At most three rank-two bases whose intersection is all coloops."""
    bases = tuple(tuple(sorted(base)) for base in bases)
    assert bases
    all_coloops = set(bases[0])
    for base in bases[1:]:
      all_coloops.intersection_update(base)
    for count in range(1, 4):
      for indices in choose_indices(range(len(bases)), count):
        common = set(bases[indices[0]])
        for index in indices[1:]:
          common.intersection_update(bases[index])
        if common == all_coloops:
          return tuple(bases[index] for index in indices)
    raise AssertionError((
        "three bases did not expose the coloop intersection", bases,
        tuple(sorted(all_coloops))))

  def minimum_exact_preserver_banks(n, edges, full, labels, by_head,
                                    limit=4):
    """Exact small-instance cover by globally coordinated preservers.

    A bank covers (dead, v) when deleting ``dead`` from that bank still
    preserves v's old optimum-pair label.  Only pairs whose label is in fact
    unchanged in the full graph belong to the universe.
    """
    after_labels = tuple(
        optimum(n, edges, full ^ (1 << dead))[0]
        for dead in range(len(edges))
    )
    universe = tuple(
        (dead, v)
        for dead in range(len(edges))
        for v in range(1, n)
        if after_labels[dead][v] == labels[v]
    )
    position = {item: index for index, item in enumerate(universe)}
    full_cover = (1 << len(universe)) - 1
    covers = set()
    for choices in product(*by_head):
      bank = 0
      for basis in choices:
        for i in basis:
          bank |= 1 << i
      cover = 0
      for dead, v in universe:
        candidate = optimum(
            n, edges, bank & ~(1 << dead))[0]
        if candidate[v] == labels[v]:
          cover |= 1 << position[(dead, v)]
      covers.add(cover)
    covers = tuple(sorted(covers, key=int.bit_count, reverse=True))
    if full_cover in covers:
      return 1, len(covers), len(universe)
    covering = [[] for _ in universe]
    for index, cover in enumerate(covers):
      for bit in range(len(universe)):
        if cover & (1 << bit):
          covering[bit].append(index)

    seen = set()
    def search(used, covered):
      if covered == full_cover:
        return used
      if used == limit:
        return None
      state = (used, covered)
      if state in seen:
        return None
      seen.add(state)
      missing = full_cover ^ (covered & full_cover)
      bit = min(
          (i for i in range(len(universe)) if missing & (1 << i)),
          key=lambda i: len(covering[i]),
      )
      for index in covering[bit]:
        answer = search(used + 1, covered | covers[index])
        if answer is not None:
          return answer
      return None

    answer = search(0, 0)
    return answer, len(covers), len(universe)

  def random_graph(n, indegree, rng):
    edges = []
    for v in range(1, n):
      tails = rng.sample([u for u in range(n) if u != v], indegree)
      edges.extend((u, v) for u in tails)
    return tuple(edges)

  def cartesian_parent(tree_adj, rank):
    """Reference construction; the theorem uses known-union linear DSU."""
    n = len(tree_adj)
    dsu = list(range(n))
    component_root = list(range(n))
    parent = [None] * n
    active = [False] * n
    def find(v):
      while dsu[v] != v:
        dsu[v] = dsu[dsu[v]]
        v = dsu[v]
      return v
    for v in sorted(range(n), key=rank.__getitem__, reverse=True):
      active[v] = True
      dsu[v] = v
      component_root[v] = v
      for w in tree_adj[v]:
        if not active[w]: continue
        rw = find(w)
        root = component_root[rw]
        parent[root] = v
        dsu[rw] = v
        component_root[v] = v
    return tuple(parent)

  def tree_path(tree_adj, x, y):
    parent = {x: None}
    queue = [x]
    for u in queue:
      if u == y: break
      for v in tree_adj[u]:
        if not v in parent:
          parent[v] = u
          queue.append(v)
    path, at = [], y
    while not at is None:
      path.append(at)
      at = parent[at]
    return tuple(reversed(path))

  def cartesian_lca(parent, x, y):
    ancestors = set()
    while not x is None:
      ancestors.add(x)
      x = parent[x]
    while not y in ancestors: y = parent[y]
    return y

  # Lift the seven-vertex last-arc boundary into the standard vertex-split
  # image (the source is unsplit, every other vertex has a private in->out
  # arc).  This checks that the boundary is not an artifact of testing an
  # arbitrary edge-capacitated graph outside the dominator reduction.
  boundary_edges = (
      (3, 1), (4, 1), (0, 1), (1, 2), (5, 2), (3, 2),
      (4, 3), (2, 3), (5, 3), (3, 4), (2, 4), (6, 4),
      (4, 5), (3, 5), (1, 5), (1, 6), (5, 6), (0, 6))
  def split_in(v): return 1 + 2 * (v - 1)
  def split_out(v): return split_in(v) + 1
  split_edges = tuple(
      (split_in(v), split_out(v)) for v in range(1, 7))
  split_edges += tuple(
      (0 if u == 0 else split_out(u), split_in(v))
      for u, v in boundary_edges)
  split_full = (1 << len(split_edges)) - 1
  split_parent_original = (2, 3, 7, 11, 14, 17)
  split_parents = tuple(range(6)) + tuple(
      6 + i for i in split_parent_original)
  split_dist = bfs_dist(13, split_edges, split_full)
  split_labels, split_last = optimum(13, split_edges, split_full)
  split_run = st_run(
      13, split_edges, split_full, split_dist, split_parents)
  split_tree_adj = [[] for _ in range(13)]
  for i in split_parents:
    x, y = split_edges[i]
    split_tree_adj[x].append(y)
    split_tree_adj[y].append(x)
  for i, (a, b) in enumerate(split_edges):
    if i in split_parents: continue
    if 1 + split_dist[a] - split_dist[b] != 0: continue
    assert all(
        x == b or split_dist[x] < split_dist[b]
        for x in tree_path(split_tree_adj, a, b)
    ), (
        "vertex splitting broke the zero-cost depth order",
        split_edges, split_parents, i, split_dist,
        tree_path(split_tree_adj, a, b))
  split_boundary_arc = 6 + 8
  split_target = split_in(3)
  assert split_boundary_arc in split_last[split_target], (
      "vertex-split boundary arc stopped being an optimum last arc",
      split_edges, split_labels, split_last[split_target])
  assert split_run[2][split_boundary_arc][0] == split_target, (
      "vertex-split boundary no longer processes the optimum last arc "
      "at its own head", split_run, split_boundary_arc, split_target)

  # Usability alone does not make the processing-pivot expression an exact
  # constrained value.  In this seven-vertex graph arc 4->6 is usable, but
  # it is processed only when its own head is extracted.  The expression is
  # five while the independently enumerated constrained optimum is six.
  # This permanently restricts the exact identity to strict causal states
  # whose pivot precedes their head.
  forced_boundary_edges = (
      (0, 1), (2, 1), (5, 1), (1, 2), (3, 2), (5, 2),
      (6, 3), (2, 3), (4, 3), (5, 4), (3, 4), (6, 4),
      (4, 5), (6, 5), (2, 5), (0, 6), (1, 6), (4, 6))
  forced_boundary_full = (1 << len(forced_boundary_edges)) - 1
  forced_boundary_parents = (0, 3, 6, 11, 13, 15)
  forced_boundary_dist = bfs_dist(
      7, forced_boundary_edges, forced_boundary_full)
  forced_boundary_run = st_run(
      7, forced_boundary_edges, forced_boundary_full,
      forced_boundary_dist, forced_boundary_parents)
  forced_boundary_values = forced_last_values(
      7, forced_boundary_edges, forced_boundary_full)
  forced_boundary_arc = 17
  forced_boundary_head = 6
  forced_boundary_pivot, forced_boundary_residual = \
      forced_boundary_run[2][forced_boundary_arc]
  forced_boundary_deadline = (
      forced_boundary_residual
      + 2 * forced_boundary_dist[forced_boundary_head])
  assert forced_boundary_pivot == forced_boundary_head
  assert forced_boundary_deadline == 5
  assert forced_boundary_values[forced_boundary_head][
      forced_boundary_arc] == 6

  # Rank two does not give a persistent tree-metric topology.  In this
  # cumulative-deletion fixture the four incoming arcs of head 1 all
  # survive, and head 1 keeps optimum value three.  Nevertheless deleting
  # arc 5->3 rotates the quartet directly from split 01|23 to split 02|13.
  # Thus a linear-space reporter cannot freeze the full valuated-matroid
  # tree and update only its internal edge lengths.
  quartet_rotation_edges = (
      (5, 1), (3, 1), (0, 1), (2, 1),
      (4, 2), (5, 2), (0, 2), (1, 2),
      (1, 3), (5, 3), (2, 3), (4, 3),
      (3, 4), (5, 4), (2, 4), (1, 4),
      (1, 5), (0, 5), (4, 5), (2, 5))
  quartet_rotation_full = (
      (1 << len(quartet_rotation_edges)) - 1)
  quartet_rotation_prefix = (10, 12, 19, 7, 16, 8, 13)
  quartet_rotation_before = quartet_rotation_full
  for index in quartet_rotation_prefix:
    quartet_rotation_before &= ~(1 << index)
  quartet_rotation_dead = 9
  quartet_rotation_after = (
      quartet_rotation_before & ~(1 << quartet_rotation_dead))
  quartet_rotation_before_labels, _ = optimum(
      6, quartet_rotation_edges, quartet_rotation_before)
  quartet_rotation_after_labels, _ = optimum(
      6, quartet_rotation_edges, quartet_rotation_after)
  quartet_rotation_before_values = constrained_last_pair_values(
      6, quartet_rotation_edges, quartet_rotation_before)
  quartet_rotation_after_values = constrained_last_pair_values(
      6, quartet_rotation_edges, quartet_rotation_after)
  quartet_rotation_quartet = (0, 1, 2, 3)
  quartet_rotation_before_signature = quartet_signature(
      quartet_rotation_before_values[1], quartet_rotation_quartet)
  quartet_rotation_after_signature = quartet_signature(
      quartet_rotation_after_values[1], quartet_rotation_quartet)
  assert quartet_rotation_before_labels[1] == \
      quartet_rotation_after_labels[1] == 3
  assert quartet_rotation_before_signature == ((0,), (9, 8, 8))
  assert quartet_rotation_after_signature == ((1,), (9, 10, 9))

  # A second seven-vertex boundary leaves every optimum-pair label fixed
  # while the strict key-oriented equality DAG misses vertex 2.  The live
  # zero-reduced-cost equality 4 -> 2 is indispensable, but tie(4)>tie(2).
  # Keeping the equal-label cycle (no artificial strict orientation) restores
  # source reachability.  This permanently refutes the Round-78 DAG lemma.
  closure_edges = (
      (2, 1), (0, 1), (3, 1), (3, 2), (6, 2), (4, 2),
      (6, 3), (2, 3), (5, 3), (6, 4), (5, 4), (1, 4),
      (0, 5), (2, 5), (3, 5), (1, 6), (3, 6), (2, 6))
  closure_full = (1 << len(closure_edges)) - 1
  closure_dead = 3
  closure_after = closure_full ^ (1 << closure_dead)
  closure_parents = (1, 4, 8, 11, 12, 15)
  closure_before_labels, _ = optimum(
      7, closure_edges, closure_full)
  closure_after_labels, _ = optimum(
      7, closure_edges, closure_after)
  closure_dist = bfs_dist(7, closure_edges, closure_after)
  closure_lower = tuple(
      0 if v == 0
      else closure_before_labels[v] - 2 * closure_dist[v]
      for v in range(7))
  closure_tree = set(closure_parents)
  closure_adj = [[] for _ in range(7)]
  for i in closure_parents:
    x, y = closure_edges[i]
    closure_adj[x].append(y)
    closure_adj[y].append(x)
  closure_strict = [[] for _ in range(7)]
  closure_full_eq = [[] for _ in range(7)]
  for i, (x, y) in enumerate(closure_edges):
    if not (closure_after & (1 << i)) or i in closure_tree: continue
    reduced = 1 + closure_dist[x] - closure_dist[y]
    for z in tree_path(closure_adj, x, y):
      if closure_lower[z] + reduced != closure_lower[y]: continue
      closure_full_eq[z].append(y)
      if (closure_lower[z], z) < (closure_lower[y], y):
        closure_strict[z].append(y)
  def graph_reached(out):
    reached, queue = {0}, [0]
    for x in queue:
      for y in out[x]:
        if y not in reached:
          reached.add(y)
          queue.append(y)
    return reached
  assert closure_before_labels == closure_after_labels == (
      None, 4, 6, 5, 4, 5, 5)
  assert closure_lower == (0, 2, 0, 1, 0, 3, 1)
  assert graph_reached(closure_strict) == {0, 1, 3, 4, 5, 6}
  assert graph_reached(closure_full_eq) == set(range(7))

  # A third seven-vertex boundary refutes even the full cyclic equality
  # graph.  Only vertex 6 rises, but unchanged vertex 3 has no equality
  # dependency reachable from the source under the reparented tree.
  cyclic_edges = (
      (6, 1), (3, 1), (5, 1), (1, 2), (6, 2), (3, 2),
      (6, 3), (2, 3), (0, 3), (3, 4), (1, 4), (0, 4),
      (4, 5), (3, 5), (1, 5), (5, 6), (3, 6), (1, 6))
  cyclic_full = (1 << len(cyclic_edges)) - 1
  cyclic_dead = 16
  cyclic_after = cyclic_full ^ (1 << cyclic_dead)
  cyclic_parents = (1, 5, 8, 11, 12, 17)
  cyclic_before_labels, _ = optimum(7, cyclic_edges, cyclic_full)
  cyclic_after_labels, _ = optimum(7, cyclic_edges, cyclic_after)
  cyclic_dist = bfs_dist(7, cyclic_edges, cyclic_after)
  cyclic_lower = tuple(
      0 if v == 0
      else cyclic_before_labels[v] - 2 * cyclic_dist[v]
      for v in range(7))
  cyclic_tree = set(cyclic_parents)
  cyclic_adj = [[] for _ in range(7)]
  for i in cyclic_parents:
    x, y = cyclic_edges[i]
    cyclic_adj[x].append(y)
    cyclic_adj[y].append(x)
  cyclic_out = [[] for _ in range(7)]
  for i, (x, y) in enumerate(cyclic_edges):
    if not (cyclic_after & (1 << i)) or i in cyclic_tree: continue
    reduced = 1 + cyclic_dist[x] - cyclic_dist[y]
    for z in tree_path(cyclic_adj, x, y):
      if cyclic_lower[z] + reduced == cyclic_lower[y]:
        cyclic_out[z].append(y)
  assert cyclic_before_labels == (None, 5, 6, 5, 3, 4, 5)
  assert cyclic_after_labels == (None, 5, 6, 5, 3, 4, 6)
  assert cyclic_lower == (0, 1, 2, 3, 1, 0, -1)
  assert graph_reached(cyclic_out) == {0, 1, 2, 4, 5}

  def closure_for_parents(
      n, edges, live, before_labels, after_labels, dist, parents):
    lower = tuple(
        0 if v == 0 else before_labels[v] - 2 * dist[v]
        for v in range(n)
    )
    tree_edges = set(parents)
    tree_adj = [[] for _ in range(n)]
    for i in parents:
      x, y = edges[i]
      tree_adj[x].append(y)
      tree_adj[y].append(x)
    equality_out = [[] for _ in range(n)]
    for i, (x, y) in enumerate(edges):
      if not (live & (1 << i)) or i in tree_edges: continue
      reduced = 1 + dist[x] - dist[y]
      for z in tree_path(tree_adj, x, y):
        if lower[z] + reduced == lower[y]:
          equality_out[z].append(y)
    reached = graph_reached(equality_out)
    unchanged = {
        v for v in range(n)
        if v == 0 or after_labels[v] == before_labels[v]
    }
    return (
        reached, unchanged, parents, before_labels, after_labels, lower
    )

  def residual_parent_closure(n, edges, live, before_labels):
    after_labels, _ = optimum(n, edges, live)
    if any(value is None for value in after_labels[1:]):
      return None
    dist = bfs_dist(n, edges, live)
    lower = tuple(
        0 if v == 0 else before_labels[v] - 2 * dist[v]
        for v in range(n)
    )
    parents = tuple(
        min(
            (
                i for i, (u, w) in enumerate(edges)
                if w == v and live & (1 << i)
                and dist[u] + 1 == dist[v]
            ),
            key=lambda i: (lower[edges[i][0]], edges[i][0], i),
        )
        for v in range(1, n)
    )
    return closure_for_parents(
        n, edges, live, before_labels, after_labels, dist, parents)

  compatible_only = int(os.environ.get("LNF_COMPATIBLE_ONLY", "0"))
  compatible_only_n = int(
      os.environ.get("LNF_COMPATIBLE_ONLY_N", "8"))
  compatible_only_checks = 0
  compatible_only_selected_failures = 0
  compatible_only_existential_failures = 0
  compatible_only_first_selected_failure = None
  if compatible_only:
    compatible_rng = random.Random(81001 + compatible_only_n)
    for _ in range(compatible_only):
      edges = random_graph(compatible_only_n, 3, compatible_rng)
      full = (1 << len(edges)) - 1
      labels, _ = optimum(compatible_only_n, edges, full)
      if any(value is None for value in labels[1:]): continue
      for dead in range(len(edges)):
        result = residual_parent_closure(
            compatible_only_n, edges, full ^ (1 << dead), labels)
        if result is None: continue
        reached, unchanged, parents, before, after, lower = result
        if reached != unchanged:
          compatible_only_selected_failures += 1
          if compatible_only_first_selected_failure is None:
            compatible_only_first_selected_failure = (
                edges, dead, parents, before, after, lower,
                reached, unchanged)
          live = full ^ (1 << dead)
          good_tree = False
          for dist, alternative_parents in all_spts(
              compatible_only_n, edges, live):
            alternative = closure_for_parents(
                compatible_only_n, edges, live, labels, after,
                dist, alternative_parents)
            if alternative[0] == alternative[1]:
              good_tree = True
              break
          if not good_tree:
            compatible_only_existential_failures += 1
            raise AssertionError((
                "no compatible shortest-path tree exists",
                edges, dead, before, after, lower,
                reached, unchanged))
        compatible_only_checks += compatible_only_n

  rng = random.Random(77001)
  cartesian_checks = 0
  for n in range(2, 10):
    for _ in range(80):
      tree_adj = [[] for _ in range(n)]
      for v in range(1, n):
        p = rng.randrange(v)
        tree_adj[p].append(v)
        tree_adj[v].append(p)
      permutation = list(range(n))
      rng.shuffle(permutation)
      rank = [0] * n
      for i, v in enumerate(permutation): rank[v] = i
      parent = cartesian_parent(tree_adj, rank)
      for x in range(n):
        for y in range(n):
          expected = min(tree_path(tree_adj, x, y),
                         key=rank.__getitem__)
          assert cartesian_lca(parent, x, y) == expected, (
              "Cartesian path-min identity failed", tree_adj, rank, x, y)
          cartesian_checks += 1

  graph_runs = pair_checks = product_checks = reparent_checks = 0
  causal_pair_checks = tight_pair_checks = 0
  shortest_nonloop_checks = slack_star_checks = 0
  bucket_key_checks = depth_causal_checks = 0
  deadline_checks = 0
  no_rise_checks = affected_closure_checks = 0
  noncanonical_equality_supports = 0
  first_noncanonical_support = None
  mixed_equality_plateaus = 0
  nonroot_mixed_equality_plateaus = 0
  first_mixed_plateau = None
  adversarial_canonical_failures = 0
  fixed_canonical_failures = 0
  reached_pathmin_obstructions = 0
  first_canonical_failure = None
  cyclic_closure_failures = 0
  first_cyclic_closure_failure = None
  cyclic_transition_outcomes = {}
  residual_parent_tree_checks = 0
  residual_parent_tree_failures = 0
  first_residual_parent_tree_failure = None
  coloop_cover_checks = 0
  bank_preserver_checks = 0
  bank_deletion_checks = 0
  bank_causal_bit_checks = 0
  bank_exact_report_failures = 0
  bank_union_fault_failures = 0
  bank_union_envelope_checks = 0
  bank_union_envelope_false_heads = 0
  changed_separator_winner_checks = 0
  changed_separator_winner_failures = 0
  first_changed_separator_winner_failure = None
  raised_winner_checks = 0
  raised_winner_old_separator_failures = 0
  raised_winner_final_separator_failures = 0
  raised_winner_pre_separator_failures = 0
  first_raised_winner_separator_failure = None
  initial_separator_winner_checks = 0
  initial_separator_winner_failures = 0
  first_initial_separator_winner_failure = None
  forced_pivot_checks = 0
  forced_pivot_failures = 0
  first_forced_pivot_failure = None
  finite_forced_pivot_failures = 0
  first_finite_forced_pivot_failure = None
  causal_finite_forced_pivot_failures = 0
  first_causal_finite_forced_pivot_failure = None
  boundary_finite_forced_pivot_failures = 0
  first_boundary_finite_forced_pivot_failure = None
  max_changed_forced_pivots = 0
  max_changed_forced_pivot_pairs = 0
  first_multi_changed_forced_pivots = None
  max_changed_forced_pivot_witness = None
  max_new_winning_pivots = 0
  max_new_winning_pivot_witness = None
  changed_forced_head_events = 0
  changed_forced_pivot_sum = 0
  changed_forced_pivot_pair_sum = 0
  fixed_label_quartet_checks = 0
  quartet_contractions = 0
  quartet_refinements = 0
  quartet_rotations = 0
  first_quartet_refinement = None
  first_quartet_rotation = None
  word_quartet_checks = 0
  word_quartet_contractions = 0
  word_quartet_refinements = 0
  word_quartet_rotations = 0
  first_word_quartet_contraction = None
  first_word_quartet_rotation = None
  first_bank_exact_report_failure = None
  first_bank_union_fault_failure = None
  coordinated_bank_probe = None
  samples = []
  canonical_stress = int(os.environ.get("LNF_CANONICAL_STRESS", "0"))
  canonical_stress7 = int(os.environ.get("LNF_CANONICAL_STRESS7", "0"))
  canonical_stress4 = int(os.environ.get("LNF_CANONICAL_STRESS4", "0"))
  canonical_stress5 = int(os.environ.get("LNF_CANONICAL_STRESS5", "0"))
  canonical_stress74 = int(os.environ.get("LNF_CANONICAL_STRESS74", "0"))
  quartet_word_stress = int(
      os.environ.get("LNF_QUARTET_WORD_STRESS", "0"))
  for n, indegree, count in (
      (5, 3, 90), (6, 3, 35 + canonical_stress),
      (7, 3, canonical_stress7), (6, 4, canonical_stress4),
      (6, 5, canonical_stress5), (7, 4, canonical_stress74)):
    for _ in range(count):
      edges = random_graph(n, indegree, rng)
      full = (1 << len(edges)) - 1
      labels, last = optimum(n, edges, full)
      if any(value is None for value in labels[1:]): continue
      trees = all_spts(n, edges, full)
      if not trees: continue
      exact_last_pairs = optimum_last_pairs(n, edges, full)
      before_forced = forced_last_values(n, edges, full)
      before_pair_values = constrained_last_pair_values(
          n, edges, full)
      before_dist, before_parents = trees[0]
      before_run = st_run(
          n, edges, full, before_dist, before_parents)
      before_rank = {
          vertex: rank for rank, vertex in enumerate(before_run[3])
      }
      for vertex in range(n):
        before_rank.setdefault(vertex, len(before_rank) + vertex)
      before_tree_adj = [[] for _ in range(n)]
      for parent_edge in before_parents:
        x, y = edges[parent_edge]
        before_tree_adj[x].append(y)
        before_tree_adj[y].append(x)
      samples.append((n, edges, full, labels, last, trees))

      # A one-deletion refinement can still be useful only if later
      # deletions never contract or rotate the resolved quartet.  Exercise
      # cumulative deletion words separately: the ordinary one-fault loop
      # below always compares against the full graph and cannot see return.
      if quartet_word_stress and indegree >= 4:
        for _word in range(quartet_word_stress):
          word = list(range(len(edges)))
          rng.shuffle(word)
          word_live = full
          word_labels = labels
          word_values = before_pair_values
          for word_dead in word:
            next_live = word_live & ~(1 << word_dead)
            next_labels, _ = optimum(n, edges, next_live)
            next_values = constrained_last_pair_values(
                n, edges, next_live)
            for quartet_head in range(1, n):
              if (word_labels[quartet_head] is None
                  or next_labels[quartet_head]
                      != word_labels[quartet_head]):
                continue
              incoming = tuple(
                  index for index, (_tail, head) in enumerate(edges)
                  if head == quartet_head
                  and next_live & (1 << index))
              for quartet in choose_indices(incoming, 4):
                old_signature = quartet_signature(
                    word_values[quartet_head], quartet)
                new_signature = quartet_signature(
                    next_values[quartet_head], quartet)
                if old_signature is None or new_signature is None:
                  continue
                word_quartet_checks += 1
                old_maxima, old_sums = old_signature
                new_maxima, new_sums = new_signature
                old_resolved = len(old_maxima) == 1
                new_resolved = len(new_maxima) == 1
                if old_resolved and not new_resolved:
                  word_quartet_contractions += 1
                  if first_word_quartet_contraction is None:
                    first_word_quartet_contraction = (
                        edges, tuple(word), word_dead,
                        quartet_head, quartet, old_sums, new_sums,
                        word_labels, next_labels)
                elif not old_resolved and new_resolved:
                  word_quartet_refinements += 1
                elif (old_resolved and new_resolved
                      and old_maxima != new_maxima):
                  word_quartet_rotations += 1
                  if first_word_quartet_rotation is None:
                    first_word_quartet_rotation = (
                        edges, tuple(word), word_dead,
                        quartet_head, quartet, old_sums, new_sums,
                        word_labels, next_labels)
            word_live = next_live
            word_labels = next_labels
            word_values = next_values

      # A rank-two matroid needs at most three bases to expose exactly its
      # coloop intersection.  Compose the selected local bases headwise
      # into three linear-size shortest-preserver banks.  A deletion omitted
      # by one bank provably changes no optimum-pair label anywhere.
      bank_masks = [0, 0, 0]
      for v in range(1, n):
        cover = coloop_cover_bases(exact_last_pairs[v])
        coloop_cover_checks += 1
        for bank in range(3):
          basis = cover[min(bank, len(cover) - 1)]
          for i in basis:
            bank_masks[bank] |= 1 << i
      for bank_mask in bank_masks:
        bank_labels, _ = optimum(n, edges, bank_mask)
        assert bank_labels == labels, (
            "headwise coloop-cover bank is not a preserver",
            edges, bank_mask, labels, bank_labels)
        bank_preserver_checks += 1
      bank_union = bank_masks[0] | bank_masks[1] | bank_masks[2]
      for dead in range(len(edges)):
        after = full ^ (1 << dead)
        after_labels, after_last = optimum(n, edges, after)
        after_forced = forced_last_values(n, edges, after)
        after_pair_values = constrained_last_pair_values(
            n, edges, after)
        for quartet_head in range(1, n):
          if after_labels[quartet_head] != labels[quartet_head]:
            continue
          incoming = tuple(
              index for index, (_tail, head) in enumerate(edges)
              if head == quartet_head and index != dead)
          for quartet in choose_indices(incoming, 4):
            before_signature = quartet_signature(
                before_pair_values[quartet_head], quartet)
            after_signature = quartet_signature(
                after_pair_values[quartet_head], quartet)
            if before_signature is None or after_signature is None:
              continue
            fixed_label_quartet_checks += 1
            before_maxima, before_sums = before_signature
            after_maxima, after_sums = after_signature
            before_resolved = len(before_maxima) == 1
            after_resolved = len(after_maxima) == 1
            if before_resolved and not after_resolved:
              quartet_contractions += 1
            elif not before_resolved and after_resolved:
              quartet_refinements += 1
              if first_quartet_refinement is None:
                first_quartet_refinement = (
                    edges, dead, quartet_head, quartet,
                    before_sums, after_sums, labels, after_labels)
            elif (before_resolved and after_resolved
                  and before_maxima != after_maxima):
              quartet_rotations += 1
              if first_quartet_rotation is None:
                first_quartet_rotation = (
                    edges, dead, quartet_head, quartet,
                    before_sums, after_sums, labels, after_labels)
        after_trees_for_pivots = all_spts(n, edges, after)
        if after_trees_for_pivots:
          after_dist_for_pivots, after_parents_for_pivots = \
              after_trees_for_pivots[0]
          after_run_for_pivots = st_run(
              n, edges, after, after_dist_for_pivots,
              after_parents_for_pivots)
          for pivot_head in range(1, n):
            changed_indices = tuple(
                index for index, (_tail, head) in enumerate(edges)
                if head == pivot_head
                and index != dead
                and before_forced[pivot_head].get(index, INF)
                    != after_forced[pivot_head].get(index, INF)
            )
            if not changed_indices:
              continue
            before_pivots = frozenset(
                before_run[2][index][0]
                for index in changed_indices
                if index in before_run[2]
            )
            after_pivots = frozenset(
                after_run_for_pivots[2][index][0]
                for index in changed_indices
                if index in after_run_for_pivots[2]
            )
            pivot_pairs = frozenset(
                (
                    before_run[2][index][0]
                    if index in before_run[2] else None,
                    after_run_for_pivots[2][index][0]
                    if index in after_run_for_pivots[2] else None,
                )
                for index in changed_indices
            )
            changed_forced_head_events += 1
            changed_forced_pivot_sum += len(before_pivots | after_pivots)
            changed_forced_pivot_pair_sum += len(pivot_pairs)
            new_winning_indices = tuple(
                index for index in changed_indices
                if after_forced[pivot_head].get(index, INF)
                    == after_labels[pivot_head]
                and before_forced[pivot_head].get(index, INF)
                    != labels[pivot_head]
                and index in after_run_for_pivots[2]
            )
            new_winning_pivots = frozenset(
                after_run_for_pivots[2][index][0]
                for index in new_winning_indices
            )
            if len(new_winning_pivots) > max_new_winning_pivots:
              max_new_winning_pivots = len(new_winning_pivots)
              max_new_winning_pivot_witness = (
                  edges, dead, pivot_head, new_winning_indices,
                  tuple(sorted(new_winning_pivots)),
                  tuple(before_parents),
                  tuple(after_parents_for_pivots),
                  labels, after_labels,
              )
            if len(before_pivots | after_pivots) > \
                max_changed_forced_pivots:
              max_changed_forced_pivots = len(
                  before_pivots | after_pivots)
              max_changed_forced_pivot_witness = (
                  edges, dead, pivot_head, changed_indices,
                  tuple(sorted(before_pivots)),
                  tuple(sorted(after_pivots)),
                  tuple(before_parents),
                  tuple(after_parents_for_pivots),
                  labels, after_labels,
                  tuple(
                      before_forced[pivot_head].get(index, INF)
                      for index in changed_indices),
                  tuple(
                      after_forced[pivot_head].get(index, INF)
                      for index in changed_indices),
              )
            max_changed_forced_pivot_pairs = max(
                max_changed_forced_pivot_pairs, len(pivot_pairs))
            if (len(pivot_pairs) > 1
                and first_multi_changed_forced_pivots is None):
              first_multi_changed_forced_pivots = (
                  edges, dead, pivot_head, changed_indices,
                  tuple(sorted(before_pivots)),
                  tuple(sorted(after_pivots)),
                  tuple(sorted(
                      pivot_pairs,
                      key=lambda pair: tuple(
                          -1 if value is None else value
                          for value in pair))),
                  tuple(before_parents),
                  tuple(after_parents_for_pivots),
                  labels, after_labels,
                  tuple(
                      before_forced[pivot_head].get(index, INF)
                      for index in changed_indices),
                  tuple(
                      after_forced[pivot_head].get(index, INF)
                      for index in changed_indices),
              )
        bank_after = []
        for bank_mask in bank_masks:
          live_bank = bank_mask & ~(1 << dead)
          bank_after.append(optimum(n, edges, live_bank)[0])
          if not (bank_mask & (1 << dead)):
            assert after_labels == labels, (
                "a deletion omitted by a shortest-preserver bank "
                "changed a label", edges, dead, bank_mask, labels,
                after_labels)
        in_every_bank = all(
            bank_mask & (1 << dead) for bank_mask in bank_masks)
        any_label_changed = after_labels != labels
        assert in_every_bank == any_label_changed, (
            "three-bank coloop bit did not exactly detect a global "
            "optimum-label rise", edges, dead, tuple(bank_masks),
            labels, after_labels)
        bank_causal_bit_checks += 1
        actual = frozenset(
            v for v in range(1, n)
            if after_labels[v] != labels[v]
        )
        if actual:
          after_trees = all_spts(n, edges, after)
          assert after_trees
          after_dist, after_parents = after_trees[0]
          after_run = st_run(
              n, edges, after, after_dist, after_parents)
          after_rank = {
              vertex: rank for rank, vertex in enumerate(after_run[3])
          }
          for vertex in range(n):
            after_rank.setdefault(vertex, len(after_rank) + vertex)
          after_tree_adj = [[] for _ in range(n)]
          for parent_edge in after_parents:
            x, y = edges[parent_edge]
            after_tree_adj[x].append(y)
            after_tree_adj[y].append(x)
          for v in actual:
            newly_winning = after_last[v] - last[v]
            if not newly_winning:
              continue
            separators = {
                min(
                    tree_path(after_tree_adj, edges[index][0], v),
                    key=after_rank.__getitem__,
                )
                for index in newly_winning
                if index not in after_parents
            }
            changed_separator_winner_checks += 1
            if not (separators & actual):
              changed_separator_winner_failures += 1
              if first_changed_separator_winner_failure is None:
                first_changed_separator_winner_failure = (
                    edges, dead, v, tuple(after_parents), labels,
                    after_labels, tuple(sorted(newly_winning)),
                    tuple(sorted(separators)), actual)
            old_key = tuple(
                (
                    INF if labels[x] is None
                    else labels[x] - 2 * after_dist[x],
                    after_dist[x], x,
                )
                for x in range(n)
            )
            for index in newly_winning:
              path = tree_path(
                  after_tree_adj, edges[index][0], v)
              old_separator = min(path, key=old_key.__getitem__)
              initial_separator_winner_checks += 1
              if old_separator not in actual:
                initial_separator_winner_failures += 1
                if first_initial_separator_winner_failure is None:
                  first_initial_separator_winner_failure = (
                      edges, dead, v, index, old_separator, actual,
                      tuple(after_parents), labels, after_labels,
                      before_forced[v].get(index),
                      after_forced[v].get(index))
              if (index not in before_forced[v]
                  or before_forced[v][index] >= after_forced[v][index]):
                continue
              final_separator = min(
                  path, key=after_rank.__getitem__)
              pre_path = tree_path(
                  before_tree_adj, edges[index][0], v)
              pre_separator = min(
                  pre_path, key=before_rank.__getitem__)
              raised_winner_checks += 1
              if old_separator not in actual:
                raised_winner_old_separator_failures += 1
              if final_separator not in actual:
                raised_winner_final_separator_failures += 1
              if pre_separator not in actual:
                raised_winner_pre_separator_failures += 1
              if (old_separator not in actual
                  and final_separator not in actual
                  and pre_separator not in actual
                  and first_raised_winner_separator_failure is None):
                first_raised_winner_separator_failure = (
                    edges, dead, v, index, before_forced[v][index],
                    after_forced[v][index], old_separator,
                    final_separator, pre_separator, actual,
                    tuple(after_parents),
                    labels, after_labels)
        reported = frozenset(
            v for v in range(1, n)
            if all(candidate[v] != labels[v]
                   for candidate in bank_after)
        )
        if reported != actual:
          bank_exact_report_failures += 1
          if first_bank_exact_report_failure is None:
            first_bank_exact_report_failure = (
                edges, dead, tuple(bank_masks), labels, after_labels,
                tuple(bank_after), actual, reported)
        union_after = optimum(
            n, edges, bank_union & ~(1 << dead))[0]
        union_reported = frozenset(
            v for v in range(1, n)
            if union_after[v] != labels[v]
        )
        assert actual <= union_reported, (
            "the sparse three-bank union missed a genuinely rising head",
            edges, dead, tuple(bank_masks), labels, after_labels,
            union_after, actual, union_reported)
        bank_union_envelope_checks += len(actual)
        bank_union_envelope_false_heads += len(union_reported - actual)
        if union_after != after_labels:
          bank_union_fault_failures += 1
          if first_bank_union_fault_failure is None:
            first_bank_union_fault_failure = (
                edges, dead, tuple(bank_masks), labels, after_labels,
                union_after)
        bank_deletion_checks += 1
      if (coordinated_bank_probe is None
          and first_bank_exact_report_failure is not None
          and first_bank_exact_report_failure[0] == edges):
        coordinated_bank_probe = minimum_exact_preserver_banks(
            n, edges, full, labels,
            tuple(exact_last_pairs[v] for v in range(1, n)))

      for dist, parents in trees[:24]:
        residual, tight, processed, order = st_run(
            n, edges, full, dist, parents)
        deadline_residual, deadline_order = deadline_st_run(
            n, edges, full, dist, parents)
        assert deadline_residual == residual, (
            "depth-refined deadline wave disagrees with "
            "Suurballe--Tarjan", edges, parents, residual,
            deadline_residual, order, deadline_order)
        deadline_checks += n
        recovered = tuple(
            None if residual[v] == INF
            else residual[v] + 2 * dist[v]
            for v in range(n)
        )
        assert recovered[1:] == labels[1:], (
            "Suurballe--Tarjan label mismatch", edges, parents,
            recovered, labels)
        for _q, value in processed.values():
          assert 0 <= value <= 3 * n, (
              "unit-cost residual key escaped its linear bucket range",
              n, edges, parents, value)
          bucket_key_checks += 1
        order_index = {v: i for i, v in enumerate(order)}
        tree_edges = set(parents)
        tree_parent = {
            edges[i][1]: i for i in parents
        }
        for i in parents:
          assert i in last[edges[i][1]], (
              "shortest-tree last arc is not optimum", edges, parents, i)
          pair_checks += 1
          shortest_nonloop_checks += 1
        for v in range(1, n):
          tight_incoming = frozenset(
              i for i, (u, w) in enumerate(edges)
              if w == v and full & (1 << i)
              and dist[u] + 1 == dist[v]
          )
          nonloops = frozenset(
              i for pair in exact_last_pairs[v] for i in pair
          )
          slack_nonloops = tuple(sorted(nonloops - tight_incoming))
          for pair in exact_last_pairs[v]:
            assert any(
                dist[edges[i][0]] + 1 == dist[v]
                for i in pair
            ), (
                "optimum last-arc pair has no ordinary shortest "
                "last arc", edges, v, tuple(pair), dist)
            tight_pair_checks += 1
            has_causal_arc = tree_parent[v] in pair or any(
                i not in tree_edges
                and order_index[processed[i][0]] < order_index[v]
                for i in pair
            )
            assert has_causal_arc, (
                "optimum last-arc pair has only boundary states",
                edges, parents, v, tuple(pair), processed, order)
            causal_pair_checks += 1
          for left_index, left in enumerate(slack_nonloops):
            for right in slack_nonloops[left_index + 1:]:
              assert frozenset((left, right)) not in exact_last_pairs[v], (
                  "two non-shortest nonloops form an optimum last pair",
                  edges, parents, v, left, right, dist,
                  exact_last_pairs[v])
              slack_star_checks += 1
        for i, (u, v) in enumerate(edges):
          if i in tree_edges: continue
          assert i in processed
          reduced = 1 + dist[u] - dist[v]
          q = processed[i][0]
          forced_pivot_checks += 1
          pivot_deadline = processed[i][1] + 2 * dist[v]
          exact_forced = before_forced[v].get(i, INF)
          if pivot_deadline != exact_forced:
            forced_pivot_failures += 1
            if first_forced_pivot_failure is None:
              first_forced_pivot_failure = (
                  edges, parents, i, (u, v), q, pivot_deadline,
                  exact_forced, dist, residual, processed[i])
            if exact_forced < INF:
              finite_forced_pivot_failures += 1
              if first_finite_forced_pivot_failure is None:
                first_finite_forced_pivot_failure = (
                    edges, parents, i, (u, v), q, pivot_deadline,
                    exact_forced, dist, residual, processed[i])
              if order_index[q] < order_index[v]:
                causal_finite_forced_pivot_failures += 1
                if first_causal_finite_forced_pivot_failure is None:
                  first_causal_finite_forced_pivot_failure = (
                      edges, parents, i, (u, v), q, pivot_deadline,
                      exact_forced, dist, residual, processed[i],
                      order)
              else:
                boundary_finite_forced_pivot_failures += 1
                if first_boundary_finite_forced_pivot_failure is None:
                  first_boundary_finite_forced_pivot_failure = (
                      edges, parents, i, (u, v), q, pivot_deadline,
                      exact_forced, dist, residual, processed[i],
                      order)
          if reduced == 0 and order_index[q] < order_index[v]:
            assert dist[q] < dist[v], (
                "zero-reduced strict separator did not precede its "
                "head in ordinary depth", edges, parents, i, q,
                dist, order)
            depth_causal_checks += 1
          is_tight = i in tight and (
              order_index[q] <= order_index[v])
          assert is_tight == (i in last[v]), (
              "tight/non-tree optimum-last equivalence failed",
              edges, parents, i, processed[i], residual, last[v])
          pair_checks += 1
        graph_runs += 1

        by_head = []
        for v in range(1, n):
          choices = tuple(
              i for i in tight
              if edges[i][1] == v
              and order_index[processed[i][0]] < order_index[v]
          )
          assert choices
          by_head.append(choices)
        combinations = 1
        for choices in by_head: combinations *= len(choices)
        if combinations <= 600:
          for choices in product(*by_head):
            sparse = 0
            for i in parents + choices: sparse |= 1 << i
            sparse_labels, _ = optimum(n, edges, sparse)
            assert sparse_labels == labels, (
                "headwise tight choices are not a preserver",
                edges, parents, choices, labels, sparse_labels)
            product_checks += 1

  # A later deletion is allowed to change both the shortest-path tree and
  # the tree-relative separator, but not to revive a previously slack arc
  # while the optimum-pair label of its head is unchanged.
  for n, edges, full, labels, _last, trees in \
      samples[:55 + canonical_stress + canonical_stress7]:
    before_runs = []
    for dist, parents in trees[:12]:
      before_runs.append((
          set(parents), st_run(n, edges, full, dist, parents)))
    for dead in range(len(edges)):
      after = full ^ (1 << dead)
      after_labels, _ = optimum(n, edges, after)
      after_trees = all_spts(n, edges, after)
      if not after_trees: continue
      for after_tree_index, (after_dist, after_parents) in enumerate(
          after_trees[:12]):
        after_tree = set(after_parents)
        after_run = st_run(n, edges, after, after_dist, after_parents)
        after_tight = after_run[1]
        for before_tree, before_run in before_runs:
          before_residual, _before_tight, before_processed, _ = before_run
          for i, (_q, value) in before_processed.items():
            if i == dead: continue
            head = edges[i][1]
            if labels[head] != after_labels[head]: continue
            if value > before_residual[head]:
              assert i not in after_tree and i not in after_tight, (
                  "slack state revived after fixed-label reparenting",
                  edges, dead, i, before_run, after_run)
              reparent_checks += 1

        # Let L be the optimum-pair vector before the deletion and express
        # it with the new ordinary distances.  Keep every equality
        # predecessor under this lower residual vector, including cycles.
        # The candidate says its reachable vertices are exactly the heads
        # whose optimum-pair label did not rise.  This finite check is
        # deliberately performed before using the final labels.
        lower = tuple(
            0 if v == 0 else labels[v] - 2 * after_dist[v]
            for v in range(n)
        )
        if after_tree_index == 0:
          deadline_residual, deadline_order = deadline_st_run(
              n, edges, after, after_dist, after_parents, lower)
          assert deadline_residual == after_run[0], (
              "lower-bound deadline repair disagrees with "
              "Suurballe--Tarjan", edges, dead, after_parents, lower,
              after_run[0], deadline_residual, deadline_order)
          deadline_checks += n
        residual_parents = frozenset(
            min(
                (
                    i for i, (u, w) in enumerate(edges)
                    if w == v and after & (1 << i)
                    and after_dist[u] + 1 == after_dist[v]
                ),
                key=lambda i: (
                    lower[edges[i][0]], edges[i][0], i
                ),
            )
            for v in range(1, n)
        )
        tree_adj = [[] for _ in range(n)]
        for i in after_parents:
          x, y = edges[i]
          tree_adj[x].append(y)
          tree_adj[y].append(x)
        equality_out = [[] for _ in range(n)]
        canonical_out = [[] for _ in range(n)]
        for i, (x, y) in enumerate(edges):
          if not (after & (1 << i)) or i in after_tree: continue
          path = tree_path(tree_adj, x, y)
          reduced = 1 + after_dist[x] - after_dist[y]
          for z in path:
            if lower[z] + reduced == lower[y]:
              equality_out[z].append(y)
          q = min(path, key=lambda v: (lower[v], v))
          value = lower[q] + reduced
          if value == lower[y]:
            canonical_out[q].append(y)
        reached = {0}
        queue = [0]
        for x in queue:
          for y in equality_out[x]:
            if y not in reached:
              reached.add(y)
              queue.append(y)
        canonical_reached = {0}
        canonical_queue = [0]
        for x in canonical_queue:
          for y in canonical_out[x]:
            if y not in canonical_reached:
              canonical_reached.add(y)
              canonical_queue.append(y)
        unchanged = {
            v for v in range(n)
            if v == 0 or after_labels[v] == labels[v]
        }
        if reached != unchanged:
          cyclic_closure_failures += 1
          if first_cyclic_closure_failure is None:
            first_cyclic_closure_failure = (
                edges, dead, after_parents, labels, after_labels, lower,
                reached, unchanged)
        transition_key = (edges, dead)
        cyclic_transition_outcomes.setdefault(
            transition_key, []).append(reached == unchanged)
        if frozenset(after_parents) == residual_parents:
          residual_parent_tree_checks += 1
          if reached != unchanged:
            residual_parent_tree_failures += 1
            if first_residual_parent_tree_failure is None:
              first_residual_parent_tree_failure = (
                  edges, dead, after_parents, labels, after_labels, lower,
                  reached, unchanged)
        if canonical_reached != unchanged:
          fixed_canonical_failures += 1
          if first_canonical_failure is None:
            first_canonical_failure = (
                edges, dead, after_parents, labels, after_labels, lower,
                canonical_reached, unchanged)
        no_rise_checks += n

        # A canonical-minimum shortcut must work for the fixed tie order,
        # not merely for a favorable ordering of an equality plateau.  Put
        # every rising vertex before every unchanged non-source vertex at
        # the same lower label and rerun the one-tail graph.  This is an
        # admissible fixed order for this labeled counterexample.
        def adversarial_key(v):
          group = -1 if v == 0 else (0 if v not in unchanged else 1)
          return lower[v], group, v
        adversarial_out = [[] for _ in range(n)]
        for i, (x, y) in enumerate(edges):
          if not (after & (1 << i)) or i in after_tree: continue
          path = tree_path(tree_adj, x, y)
          q = min(path, key=adversarial_key)
          value = lower[q] + 1 + after_dist[x] - after_dist[y]
          if adversarial_key(q) < adversarial_key(y) and value == lower[y]:
            adversarial_out[q].append(y)
        adversarial_reached = {0}
        adversarial_queue = [0]
        for x in adversarial_queue:
          for y in adversarial_out[x]:
            if y not in adversarial_reached:
              adversarial_reached.add(y)
              adversarial_queue.append(y)
        if adversarial_reached != unchanged:
          adversarial_canonical_failures += 1
          if first_canonical_failure is None:
            first_canonical_failure = (
                edges, dead, after_parents, labels, after_labels, lower,
                adversarial_reached, unchanged)

        # The single Cartesian minimum happens to classify every head in
        # this battery, but it need not represent every causal support.
        # Count arcs for which a reached equality tail exists while the
        # minimum-key tail itself is not reached.  Such an arc is a direct
        # obstruction to replacing the adaptive reached-subset path minimum
        # by the static all-vertices Cartesian query.
        for i, (x, y) in enumerate(edges):
          if not (after & (1 << i)) or i in after_tree: continue
          path = tree_path(tree_adj, x, y)
          reduced = 1 + after_dist[x] - after_dist[y]
          equality_tails = [
              z for z in path
              if lower[z] + reduced == lower[y]
          ]
          reached_tails = [
              z for z in path
              if z in reached
          ]
          if (any(z in reached for z in equality_tails)
              and reached_tails
              and min(lower[z] for z in reached_tails)
                  < lower[y] - reduced):
            reached_pathmin_obstructions += 1
          q = min(path, key=lambda v: (lower[v], v))
          if any(z in reached for z in equality_tails) and q not in reached:
            noncanonical_equality_supports += 1
            if first_noncanonical_support is None:
              first_noncanonical_support = (
                  edges, dead, after_parents, labels, after_labels, lower,
                  i, path, tuple(equality_tails), q,
                  tuple(sorted(reached)))
          if (any(z in reached for z in equality_tails)
              and any(z not in reached for z in equality_tails)):
            mixed_equality_plateaus += 1
            if any(z in reached and z != 0 for z in equality_tails):
              nonroot_mixed_equality_plateaus += 1
            if first_mixed_plateau is None:
              first_mixed_plateau = (
                  edges, dead, after_parents, labels, after_labels, lower,
                  i, path, tuple(equality_tails), tuple(sorted(reached)))

        # Given the final labels, keep one final-tight last arc at every
        # no-rise head and expose the complete in-list only at rising heads.
        # This circular finite check isolates the surviving affected-input
        # volume lemma; it does not discover the rising-head set.
        after_residual, after_tight, after_processed, after_order = after_run
        after_order_index = {v: i for i, v in enumerate(after_order)}
        affected = {
            v for v in range(1, n)
            if after_labels[v] != labels[v]
        }
        sparse = 0
        for i in after_parents: sparse |= 1 << i
        for i, (_x, y) in enumerate(edges):
          if not (after & (1 << i)): continue
          if y in affected:
            sparse |= 1 << i
        for y in range(1, n):
          if y in affected: continue
          choices = [
              i for i in after_tight
              if edges[i][1] == y
              and after_order_index[after_processed[i][0]]
                  < after_order_index[y]
          ]
          assert choices, (
              "no final-tight last arc at a no-rise head",
              edges, dead, after_parents, y, after_run)
          sparse |= 1 << choices[0]
        sparse_labels, _ = optimum(n, edges, sparse)
        assert sparse_labels == after_labels, (
            "affected-head closure lost a final optimum pair",
            edges, dead, after_parents, affected, after_labels,
            sparse_labels)
        affected_closure_checks += n

  assert graph_runs and pair_checks and product_checks and reparent_checks
  assert causal_finite_forced_pivot_failures == 0, (
      "a strict causal finite constrained last-arc value disagreed "
      "with its Suurballe--Tarjan pivot value",
      first_causal_finite_forced_pivot_failure)
  print("shared-residual reparenting oracle probe:")
  print(f"  {cartesian_checks} Cartesian-tree path-min identities")
  print(f"  {graph_runs} shortest-path-tree runs; "
        f"{pair_checks} exact last-arc classifications")
  print(f"  unrestricted forced-deadline pivot comparisons: "
        f"{forced_pivot_checks - forced_pivot_failures}/"
        f"{forced_pivot_checks}")
  if first_forced_pivot_failure is not None:
    print("    first forced-pivot failure:",
          first_forced_pivot_failure)
  print("    finite forced-deadline failures=",
        finite_forced_pivot_failures)
  if first_finite_forced_pivot_failure is not None:
    print("    first finite forced-pivot failure:",
          first_finite_forced_pivot_failure)
  print("    strict-causal finite failures=",
        causal_finite_forced_pivot_failures,
        "head-boundary finite failures=",
        boundary_finite_forced_pivot_failures)
  if first_boundary_finite_forced_pivot_failure is not None:
    print("    first head-boundary finite failure:",
          first_boundary_finite_forced_pivot_failure)
  print("    permanent usable head-boundary fixture: pivot value=",
        forced_boundary_deadline, "exact constrained value=",
        forced_boundary_values[forced_boundary_head][
            forced_boundary_arc])
  print("    permanent fixed-label quartet rotation:",
        quartet_rotation_before_signature[1], "->",
        quartet_rotation_after_signature[1],
        "at head label", quartet_rotation_before_labels[1])
  print("  changed forced-value head events:",
        changed_forced_head_events,
        "pivot-name sum=", changed_forced_pivot_sum,
        "pivot-pair sum=", changed_forced_pivot_pair_sum)
  print("  fixed-label finite rank-two quartets:",
        fixed_label_quartet_checks,
        "contractions=", quartet_contractions,
        "refinements=", quartet_refinements,
        "rotations=", quartet_rotations)
  if first_quartet_refinement is not None:
    print("    first quartet refinement:", first_quartet_refinement)
  if first_quartet_rotation is not None:
    print("    first quartet rotation:", first_quartet_rotation)
  if quartet_word_stress:
    print("  cumulative fixed-label quartets:",
          word_quartet_checks,
          "contractions=", word_quartet_contractions,
          "refinements=", word_quartet_refinements,
          "rotations=", word_quartet_rotations)
    if first_word_quartet_contraction is not None:
      print("    first cumulative quartet contraction:",
            first_word_quartet_contraction)
    if first_word_quartet_rotation is not None:
      print("    first cumulative quartet rotation:",
            first_word_quartet_rotation)
  print("    maximum distinct before/after pivots at one head=",
        max_changed_forced_pivots,
        "maximum pivot transitions=", max_changed_forced_pivot_pairs)
  if max_changed_forced_pivot_witness is not None:
    print("    maximum-pivot witness:",
          max_changed_forced_pivot_witness)
  print("    maximum distinct newly winning pivots at one head=",
        max_new_winning_pivots)
  if max_new_winning_pivot_witness is not None:
    print("    maximum-new-winner witness:",
          max_new_winning_pivot_witness)
  if first_multi_changed_forced_pivots is not None:
    print("    first multi-pivot forced-value event:",
          first_multi_changed_forced_pivots)
  print(f"  {causal_pair_checks} optimum last-arc pairs each contain "
        "a strict causal state")
  print(f"  {tight_pair_checks} optimum last-arc pairs each contain "
        "an ordinary shortest-path last arc")
  print(f"  {shortest_nonloop_checks} shortest-tree parent arcs were "
        "nonloops of the optimum-pair matroid")
  print(f"  {slack_star_checks} pairs of non-shortest nonloops stayed "
        "in the single slack parallel class")
  print(f"  {bucket_key_checks} nonnegative residual keys stayed in "
        "the 3n bucket range")
  print(f"  {deadline_checks} depth-refined deadline labels matched the "
        "Suurballe--Tarjan wave")
  print(f"  {depth_causal_checks} zero-reduced strict supports increased "
        "ordinary depth")
  print(f"  {product_checks} independent tight-choice preservers")
  print(f"  {coloop_cover_checks} local rank-two matroids exposed their "
        "coloops with at most three bases")
  print(f"  {bank_preserver_checks} composed coloop-cover banks preserved "
        "all optimum-pair labels")
  print(f"  {bank_deletion_checks} coloop-bank single-deletion probes")
  print(f"    {bank_causal_bit_checks} exact global rise/no-rise bits")
  print(f"    exact three-bank reporter failures="
        f"{bank_exact_report_failures}")
  if first_bank_exact_report_failure is not None:
    print(f"    first exact-reporter failure: "
          f"{first_bank_exact_report_failure}")
  print(f"    three-bank-union one-fault-preserver failures="
        f"{bank_union_fault_failures}")
  print(f"    sparse-union envelope: {bank_union_envelope_checks} true "
        "rising heads covered; "
        f"{bank_union_envelope_false_heads} false candidate heads")
  print(f"    changed-separator winning companions: "
        f"{changed_separator_winner_checks - changed_separator_winner_failures}"
        f"/{changed_separator_winner_checks}")
  if first_changed_separator_winner_failure is not None:
    print("    first changed-separator failure:",
          first_changed_separator_winner_failure)
  print(f"    raised winning companions: {raised_winner_checks}; "
        f"old-separator misses={raised_winner_old_separator_failures}, "
        f"final-separator misses={raised_winner_final_separator_failures}, "
        f"pre-separator misses={raised_winner_pre_separator_failures}")
  if first_raised_winner_separator_failure is not None:
    print("    first raised-winner separator failure:",
          first_raised_winner_separator_failure)
  print(f"    all newly winning initial separators: "
        f"{initial_separator_winner_checks - initial_separator_winner_failures}"
        f"/{initial_separator_winner_checks}")
  if first_initial_separator_winner_failure is not None:
    print("    first initial-separator winner failure:",
          first_initial_separator_winner_failure)
  if first_bank_union_fault_failure is not None:
    print(f"    first union-preserver failure: "
          f"{first_bank_union_fault_failure}")
  print(f"    coordinated global-bank cover probe="
        f"{coordinated_bank_probe}")
  assert coordinated_bank_probe == (4, 24, 68), (
      "coordinated-bank obstruction fixture changed",
      coordinated_bank_probe)
  print(f"  {reparent_checks} fixed-label slack states stayed rejected "
        "across deletion/reparenting")
  print("  1 vertex-split optimum-last arc processed at its own head "
        "(strict converse refuted)")
  print("  1 unchanged-label deletion missed by the strict equality DAG")
  print("  1 unchanged-label deletion missed even by the full cyclic "
        "equality graph")
  print(f"  {no_rise_checks} additional cyclic equality-graph "
        "classifications")
  print(f"  {cyclic_closure_failures} additional deletion/tree states "
        "refuted cyclic closure")
  if (canonical_stress or canonical_stress7) \
      and first_cyclic_closure_failure is not None:
    print(f"    first cyclic-closure failure: "
          f"{first_cyclic_closure_failure}")
  existential_cyclic_failures = sum(
      not any(outcomes)
      for outcomes in cyclic_transition_outcomes.values()
  )
  print(f"  {existential_cyclic_failures} deletion transitions had no "
        "good shortest-path tree")
  print(f"  residual-parent rule: {residual_parent_tree_failures} failures "
        f"in {residual_parent_tree_checks} selected-tree checks")
  if first_residual_parent_tree_failure is not None:
    print(f"    first residual-parent failure: "
          f"{first_residual_parent_tree_failure}")
  if compatible_only:
    print(f"  compatible-only n={compatible_only_n}: "
          f"{compatible_only_checks} target classifications")
    print(f"    selected-parent failures="
          f"{compatible_only_selected_failures}; "
          f"no-good-tree transitions="
          f"{compatible_only_existential_failures}")
    if compatible_only_first_selected_failure is not None:
      print(f"    first selected-parent failure: "
            f"{compatible_only_first_selected_failure}")
  print(f"  {reached_pathmin_obstructions} causal queries had a reached "
        "lower-label tail before a reached equality tail")
  print(f"  {fixed_canonical_failures} deletion/tree states refuted the "
        "fixed one-canonical-minimum graph")
  print(f"  {noncanonical_equality_supports} causal equality arcs required "
        "a reached nonminimum tail")
  if canonical_stress or canonical_stress7:
    print(f"    first noncanonical support: "
          f"{first_noncanonical_support}")
  print(f"  {mixed_equality_plateaus} equality paths mixed reached and "
        "unreached minimum-label tails")
  print(f"  {nonroot_mixed_equality_plateaus} such paths had a reached "
        "non-source equality tail")
  if canonical_stress or canonical_stress7:
    print(f"    first mixed plateau: {first_mixed_plateau}")
  print(f"  {adversarial_canonical_failures} deletion/tree states refuted "
        "the one-canonical-minimum shortcut")
  if (canonical_stress or canonical_stress7) \
      and first_canonical_failure is not None:
    print(f"    first canonical failure: {first_canonical_failure}")
  print(f"  {affected_closure_checks} affected-head closure targets")
  print("  the old strict/full-cyclic closure chains are refuted; the "
        "replacement deadline wave uses tight-pivot pairs and only "
        "retrospective first-separator queries")

def verify_three_bank_union_support(seed=99001, samples=160):
  """Stress the unproved support-equality shortcut at higher in-degree.

  The exhaustive path enumerator in ``verify_shared_residual_reparenting``
  deliberately stays on very small graphs.  There, three rank-two bases can
  cover every in-arc of a head, so observing no false head in the union of
  the three banks is weak evidence.  This probe instead uses a two-unit
  min-cost-flow oracle and gives every nonroot vertex seven incoming arcs.
  It checks whether the coloop-cover-bank union H ever has

      paircost(H-e, v) > paircost(D, v)
          = paircost(D-e, v).

  Such a state is a false candidate head and refutes replacing the dormant
  inverse reporter by an exact-support claim for H.
  """
  from itertools import combinations

  INF = 10 ** 9

  def pair_cost(n, edges, live, target, forced=None):
    allowed = live
    if forced is not None:
      keep = set(forced)
      for index, (_, head) in enumerate(edges):
        if head == target and index not in keep:
          allowed &= ~(1 << index)

    # Two successive shortest augmentations in the unit-capacity residual
    # network.  Bellman--Ford is intentional: the first augmentation creates
    # cost -1 reverse arcs.
    residual = [[] for _ in range(n)]
    def add_arc(u, v, cost):
      forward = [v, 1, cost, len(residual[v])]
      reverse = [u, 0, -cost, len(residual[u])]
      residual[u].append(forward)
      residual[v].append(reverse)
    for index, (u, v) in enumerate(edges):
      if allowed & (1 << index):
        add_arc(u, v, 1)

    total = 0
    for _ in range(2):
      dist = [INF] * n
      parent = [None] * n
      dist[0] = 0
      for _ in range(n - 1):
        changed = False
        for u in range(n):
          if dist[u] == INF:
            continue
          for slot, arc in enumerate(residual[u]):
            v, capacity, cost, _ = arc
            if capacity and dist[u] + cost < dist[v]:
              dist[v] = dist[u] + cost
              parent[v] = (u, slot)
              changed = True
        if not changed:
          break
      if dist[target] == INF:
        return INF
      total += dist[target]
      v = target
      while v != 0:
        u, slot = parent[v]
        arc = residual[u][slot]
        reverse_slot = arc[3]
        arc[1] = 0
        residual[v][reverse_slot][1] = 1
        v = u
    return total

  def coloop_cover(bases):
    coloops = set(bases[0])
    for basis in bases[1:]:
      coloops.intersection_update(basis)
    for count in range(1, 4):
      for chosen in combinations(bases, count):
        common = set(chosen[0])
        for basis in chosen[1:]:
          common.intersection_update(basis)
        if common == coloops:
          return chosen
    raise AssertionError(("rank-two coloop cover needs over three bases",
                          bases, coloops))

  # A deterministic source-bottleneck fixture explains why support equality
  # cannot be inferred from the local coloop-cover property.  The two
  # parallel 0->1 arcs impose the cap two.  The path 1-7-10 is the common
  # short companion.  The first three equal-cost alternatives to it use
  # 1->2, whereas 1-8-9-10 avoids that arc.  The lexicographically first two
  # local bases expose the sole coloop 7->10 but omit 9->10.  Deleting 1->2
  # therefore leaves the full optimum unchanged and raises the sparse-union
  # optimum.
  fixture_n = 11
  fixture_edges = (
      (0, 1), (0, 1),
      (1, 2), (1, 3), (3, 2),
      (2, 4), (2, 5), (2, 6),
      (4, 10), (5, 10), (6, 10),
      (1, 7), (7, 10),
      (1, 8), (8, 9), (9, 10),
  )
  fixture_full = (1 << len(fixture_edges)) - 1
  fixture_target = 10
  fixture_label = pair_cost(
      fixture_n, fixture_edges, fixture_full, fixture_target)
  fixture_incoming = tuple(
      index for index, (_, head) in enumerate(fixture_edges)
      if head == fixture_target
  )
  fixture_bases = tuple(
      pair for pair in combinations(fixture_incoming, 2)
      if pair_cost(
          fixture_n, fixture_edges, fixture_full, fixture_target,
          forced=pair) == fixture_label
  )
  fixture_union = 0
  for index, (_, head) in enumerate(fixture_edges):
    if head != fixture_target:
      fixture_union |= 1 << index
  for basis in coloop_cover(fixture_bases):
    for index in basis:
      fixture_union |= 1 << index
  fixture_dead = 2
  fixture_full_after = pair_cost(
      fixture_n, fixture_edges,
      fixture_full ^ (1 << fixture_dead), fixture_target)
  fixture_sparse_after = pair_cost(
      fixture_n, fixture_edges,
      fixture_union & ~(1 << fixture_dead), fixture_target)
  assert fixture_full_after == fixture_label
  assert fixture_sparse_after > fixture_label

  rng = random.Random(seed)
  checked = 0
  omitted_inarcs = 0
  false_support = None
  for sample in range(samples):
    n = 9 + sample % 2
    indegree = 7
    edges = []
    for v in range(1, n):
      tails = rng.sample([u for u in range(n) if u != v], indegree)
      edges.extend((u, v) for u in tails)
    full = (1 << len(edges)) - 1

    labels = [None] + [
        pair_cost(n, edges, full, v) for v in range(1, n)
    ]
    if any(value == INF for value in labels[1:]):
      continue

    bank_union = 0
    for v in range(1, n):
      incoming = [
          index for index, (_, head) in enumerate(edges) if head == v
      ]
      bases = tuple(
          pair for pair in combinations(incoming, 2)
          if pair_cost(n, edges, full, v, forced=pair) == labels[v]
      )
      assert bases, ("finite rank-two label has no optimum last pair",
                     n, edges, v, labels[v])
      for basis in coloop_cover(bases):
        for index in basis:
          bank_union |= 1 << index

    union_labels = [None] + [
        pair_cost(n, edges, bank_union, v) for v in range(1, n)
    ]
    assert union_labels == labels, (
        "headwise bank union is not an old-label preserver",
        n, edges, bank_union, labels, union_labels)
    omitted_inarcs += len(edges) - bank_union.bit_count()

    for dead in range(len(edges)):
      after = full ^ (1 << dead)
      sparse_after = bank_union & ~(1 << dead)
      for v in range(1, n):
        full_value = pair_cost(n, edges, after, v)
        sparse_value = pair_cost(n, edges, sparse_after, v)
        checked += 1
        if full_value == labels[v] and sparse_value > labels[v]:
          false_support = (
              n, tuple(edges), dead, v, labels[v], full_value,
              sparse_value, bank_union)
          break
      if false_support is not None:
        break
    if false_support is not None:
      break

  print("three-bank union support at high in-degree:")
  print("  explicit local-cover false candidate: "
        f"delete={fixture_edges[fixture_dead]}, target={fixture_target}, "
        f"full={fixture_full_after}, sparse={fixture_sparse_after}")
  print(f"  {checked} deletion/target checks; "
        f"{omitted_inarcs} input arcs genuinely omitted by the unions")
  if false_support is None:
    print("  no false support candidate found (finite evidence only)")
  else:
    print(f"  first false support candidate: {false_support}")

def verify_migration_label_staircase(ks=(4, 8, 16, 32)):
  """Exact obstruction to restarting deadline labels after family migration.

  There are two chains h_0,...,h_k and z_0,...,z_k and one target v.
  At stage i, deleting h_i->v raises the current h_i-to-v shortest-pair
  label from 3 to k-i+4.  Deleting z_i->z_{i+1} then makes h_{i+1} the
  immediate dominator of v and resets the local label to 3.  Thus the
  positive local-label variation is quadratic although the graph is sparse.

  The current fixed-family deadline proof scans v's live in-list once per
  unit label increase.  Reapplying that proof after every migration therefore
  incurs the cubic closed form below, versus m*n = Theta(k^2).  This command
  refutes that composition only; it is not a lower bound for a persistent
  source-migration cursor that jumps directly to the next admitted state.
  """
  def build(k):
    hs = tuple(range(1, k + 2))
    zs = tuple(range(k + 2, 2 * k + 3))
    target = 2 * k + 3
    edges = set()
    for i in range(k):
      edges.add((hs[i], hs[i + 1]))
      edges.add((zs[i], zs[i + 1]))
    for i in range(k + 1):
      edges.add((hs[i], zs[i]))
      edges.add((hs[i], target))
    edges.add((zs[k], target))
    return hs, zs, target, edges

  def paths(succ, source, target):
    answer = []
    stack = [(source, (source,))]
    while stack:
      u, path = stack.pop()
      if u == target:
        answer.append(path)
        continue
      for w in succ.get(u, ()):
        if w not in path:
          stack.append((w, path + (w,)))
    return answer

  def shortest_pair(succ, source, target):
    candidates = paths(succ, source, target)
    best = None
    for i, left in enumerate(candidates):
      inside = set(left[1:-1])
      for right in candidates[i + 1:]:
        if inside.isdisjoint(right[1:-1]):
          value = len(left) + len(right) - 2
          best = value if best is None else min(best, value)
    return best

  rows = []
  for k in ks:
    hs, zs, target, live = build(k)
    n0, m0 = 2 * k + 3, 4 * k + 3
    assert len(live) == m0
    positive_variation = 0
    restarted_deadline_bill = 0
    for i in range(k):
      succ = {u: set() for u in range(1, n0 + 1)}
      for a, b in live: succ[a].add(b)
      tree = dominators.tarjan_doms(hs[0], succ)
      assert tree.pred[target] == hs[i], (
          "migration staircase source changed early", k, i,
          tree.pred[target], hs[i])
      assert shortest_pair(succ, hs[i], target) == 3, (
          "migration staircase direct label changed", k, i)

      live.remove((hs[i], target))
      succ[hs[i]].remove(target)
      raised = shortest_pair(succ, hs[i], target)
      expected = k - i + 4
      assert raised == expected, (
          "migration staircase raised label changed", k, i,
          raised, expected)
      delta = raised - 3
      indegree = sum(1 for a, b in live if b == target)
      assert indegree == k - i + 1
      positive_variation += delta
      restarted_deadline_bill += indegree * delta

      live.remove((zs[i], zs[i + 1]))
      succ[zs[i]].remove(zs[i + 1])
      tree = dominators.tarjan_doms(hs[0], succ)
      assert tree.pred[target] == hs[i + 1], (
          "migration staircase did not migrate", k, i,
          tree.pred[target], hs[i + 1])
      assert shortest_pair(succ, hs[i + 1], target) == 3, (
          "migration staircase did not reset its local label", k, i)

    expected_variation = k * (k + 3) // 2
    expected_bill = k * (2 * k * k + 9 * k + 13) // 6
    assert positive_variation == expected_variation
    assert restarted_deadline_bill == expected_bill
    rows.append((
        k, n0, m0, positive_variation, restarted_deadline_bill,
        m0 * n0, restarted_deadline_bill / (m0 * n0)))

  print("migration-label staircase (exact dominator/pair oracle):")
  print("  k   n   m   positive-label-variation   restarted-bill   mn   bill/mn")
  for row in rows:
    print(" ", row)
  print("  closed forms: variation=k(k+3)/2; "
        "restarted bill=k(2k^2+9k+13)/6")
  print("  therefore fixed-family deg^-(v)*Delta-ell charging cannot be "
        "restarted after source migration; a persistent cursor must charge "
        "only newly admitted source/arc states")

def verify_blocker_group_amplification(scales=(2, 3, 4, 6, 8, 12)):
  """Exact family separating token notifications from blocker groups.

  There are k successive dominator sources h_i, L+1 entries from every h_i
  into a shared detour, P main-branch last arcs into each of Q targets, and
  one detour last arc per target.  At source h_i, deleting its detour entries
  from nearest to farthest raises the forced deadline of every one of the
  P*Q main last arcs at each of L finite transitions.  The P arcs at one
  target have the same causal successor and therefore form one opaque
  blocker group.  With all four parameters equal, individual notifications
  are Theta(n^4), while target groups and m*n are Theta(n^3).
  """
  def build(k, length, branches, targets):
    at = 1
    hs = tuple(range(at, at + k + 1)); at += k + 1
    zs = tuple(range(at, at + length + 1)); at += length + 1
    xs = tuple(range(at, at + branches)); at += branches
    vs = tuple(range(at, at + targets)); at += targets
    edges = set()
    edges.update(zip(hs, hs[1:]))
    edges.update(
        (h, z) for h in hs for z in zs
    )
    edges.update(zip(zs, zs[1:]))
    edges.update((zs[-1], v) for v in vs)
    edges.update((hs[-1], x) for x in xs)
    edges.update((x, v) for x in xs for v in vs)
    return at - 1, hs, zs, xs, vs, edges

  def make_succ(n, live):
    succ = {v: set() for v in range(1, n + 1)}
    for u, v in live:
      succ[u].add(v)
    return succ

  def avoiding_distance(succ, source, target, forbidden):
    if source in forbidden or target in forbidden:
      return None
    dist = {source: 0}
    queue = [source]
    for u in queue:
      for v in succ[u]:
        if v in forbidden or v in dist:
          continue
        dist[v] = dist[u] + 1
        queue.append(v)
    return dist.get(target)

  def root_distances(succ, source):
    dist = {source: 0}
    queue = [source]
    for u in queue:
      for v in succ[u]:
        if v not in dist:
          dist[v] = dist[u] + 1
          queue.append(v)
    return dist

  rows = []
  for scale in scales:
    k = length = branches = targets = scale
    n, hs, zs, xs, vs, live = build(
        k, length, branches, targets)
    m = len(live)
    expected_m = (
        k + (k + 1) * (length + 1) + length
        + targets + branches + branches * targets
    )
    assert m == expected_m
    token_notifications = 0
    blocker_groups = 0
    source_record_changes = 0
    unchanged_record_notifications = 0
    for i in range(k):
      for j in range(length, 0, -1):
        succ = make_succ(n, live)
        tree = dominators.tarjan_doms(hs[0], succ)
        assert all(tree.pred[v] == hs[i] for v in vs), (
            "blocker amplifier source changed early",
            scale, i, j, tuple(tree.pred[v] for v in vs))

        # The forced path ending with x->v is the unique main-chain path.
        # Removing its internal vertices leaves exactly the current detour.
        forbidden = set(hs[i + 1:]) | {xs[0]}
        before_detour = avoiding_distance(
            succ, hs[i], vs[0], forbidden)
        assert before_detour == length - j + 2, (
            "blocker amplifier detour length changed",
            scale, i, j, before_detour)
        main_length = k - i + 2
        before_forced = main_length + before_detour
        before_global_dist = root_distances(succ, hs[0])
        before_record = (
            hs[i], hs[i + 1],
            1 + before_global_dist[xs[0]] - before_global_dist[vs[0]],
            before_global_dist[xs[0]], before_global_dist[vs[0]])

        live.remove((hs[i], zs[j]))
        succ[hs[i]].remove(zs[j])
        after_detour = avoiding_distance(
            succ, hs[i], vs[0], forbidden)
        assert after_detour == before_detour + 1
        assert main_length + after_detour == before_forced + 1
        if j < length:
          after_tree = dominators.tarjan_doms(hs[0], succ)
          after_global_dist = root_distances(succ, hs[0])
          after_record = (
              after_tree.pred[vs[0]], hs[i + 1],
              1 + after_global_dist[xs[0]] - after_global_dist[vs[0]],
              after_global_dist[xs[0]], after_global_dist[vs[0]])
          assert after_record == before_record, (
              "blocker amplifier member record changed inside one causal "
              "group", scale, i, j, before_record, after_record)
          unchanged_record_notifications += branches * targets
        token_notifications += branches * targets
        blocker_groups += targets

      # Removing the final entry destroys rank two at h_i and makes h_{i+1}
      # the next immediate dominator of every target.
      live.remove((hs[i], zs[0]))
      succ = make_succ(n, live)
      tree = dominators.tarjan_doms(hs[0], succ)
      assert all(tree.pred[v] == hs[i + 1] for v in vs), (
          "blocker amplifier did not advance its source",
          scale, i, tuple(tree.pred[v] for v in vs))
      source_record_changes += targets * (branches + 1)

    expected_tokens = k * length * branches * targets
    expected_groups = k * length * targets
    expected_records = k * targets * (branches + 1)
    expected_unchanged = k * (length - 1) * branches * targets
    assert token_notifications == expected_tokens
    assert blocker_groups == expected_groups
    assert source_record_changes == expected_records
    assert unchanged_record_notifications == expected_unchanged
    rows.append((
        scale, n, m, token_notifications, blocker_groups,
        source_record_changes, unchanged_record_notifications, m * n,
        token_notifications / (m * n),
        blocker_groups / (m * n)))

  print("causal blocker-group amplification (exact dominator/distance audit):")
  print("  t   n    m    token-events   groups   source-records"
        "   unchanged-record-events   mn"
        "   token/mn   group/mn")
  for row in rows:
    print(" ", row)
  print("  balanced closed forms: token-events=t^4; groups=t^3; "
        "source-records=t^2(t+1); unchanged=t^3(t-1)")
  print("  therefore a linear-space O(mn) reporter must transition one "
        "opaque causal group per struck head; enumerating changed dormant "
        "records is asymptotically impossible")

def verify_lazy_fiber_heap_amplification(
    scales=(2, 3, 4, 6, 8, 12, 24, 48, 96)):
  """Exact harmonic obstruction to a lazy heap of record-fiber deadlines.

  This is the distinct-fiber version of the shared-detour amplifier.  Replace
  the equal-length private main branches by one chain x_1,...,x_P and retain
  every last arc x_p->v_q.  At a fixed source and target these are P distinct
  complete record fibers because d(x_p) is different.  Deleting one detour
  entry raises every constrained value by one while the records stay fixed.

  A heap that stores the last exact value as a lower bound must revalidate
  fiber p once every p increments.  Over L increments this is

      sum_{p=1}^P floor(L/p).

  With K=Q=P=L=t, the graph has Theta(t) vertices and Theta(t^2)
  arcs, but KQ times this divisor sum is Theta(t^3 log t), i.e.
  Theta(m n log n).  One causal group with a lazy common shift handles the
  same event in O(1); record-fiber compression without causal grouping does
  not.
  """
  def build(k, length, fibers, targets):
    at = 1
    hs = tuple(range(at, at + k + 1)); at += k + 1
    zs = tuple(range(at, at + length + 1)); at += length + 1
    xs = tuple(range(at, at + fibers)); at += fibers
    vs = tuple(range(at, at + targets)); at += targets
    edges = set()
    edges.update(zip(hs, hs[1:]))
    edges.update((h, z) for h in hs for z in zs)
    edges.update(zip(zs, zs[1:]))
    edges.update((zs[-1], v) for v in vs)
    if xs:
      edges.add((hs[-1], xs[0]))
      edges.update(zip(xs, xs[1:]))
      edges.update((x, v) for x in xs for v in vs)
    return at - 1, hs, zs, xs, vs, edges

  def make_succ(n, live):
    succ = {v: set() for v in range(1, n + 1)}
    for u, v in live:
      succ[u].add(v)
    return succ

  def distances(succ, root):
    dist = {root: 0}
    queue = [root]
    for u in queue:
      for v in succ[u]:
        if v not in dist:
          dist[v] = dist[u] + 1
          queue.append(v)
    return dist

  rows = []
  for scale in scales:
    k = length = fibers = targets = scale
    n, hs, zs, xs, vs, live = build(
        k, length, fibers, targets)
    m = len(live)
    expected_m = (
        k + (k + 1) * (length + 1) + length
        + targets + fibers + fibers * targets
    )
    assert m == expected_m

    # The first detour deletion in a source block changes d(v) and therefore
    # explicitly rekeys all P records.  The remaining L-1 unit increases are
    # the dormant unchanged-record interval.
    unchanged_increments = max(0, length - 1)
    divisor_sum = sum(
        unchanged_increments // rank
        for rank in range(1, fibers + 1)
    )
    lazy_validations = k * targets * divisor_sum
    explicit_rekeys = k * targets * fibers

    # Directly simulate the lower-bound heap schedule for one target/source.
    # Fiber p has offset p.  A stale entry is recomputed until the heap's
    # minimum was refreshed at the current common shift.
    import heapq
    heap = [(offset, offset, 0) for offset in range(fibers)]
    heapq.heapify(heap)
    simulated = 0
    for shift in range(1, unchanged_increments + 1):
      while True:
        key, fiber, stamp = heapq.heappop(heap)
        if stamp == shift:
          heapq.heappush(heap, (key, fiber, stamp))
          break
        simulated += 1
        heapq.heappush(
            heap, (shift + fiber, fiber, shift))
    assert simulated == divisor_sum, (
        scale, simulated, divisor_sum)

    # Exact dominator/distance audit at modest sizes.  It verifies that the
    # interval counted above really keeps every complete record fixed while
    # all P constrained values receive the same +1 shift.
    if scale <= 12:
      audit_live = set(live)
      for i in range(k):
        succ = make_succ(n, audit_live)
        tree = dominators.tarjan_doms(hs[0], succ)
        assert all(tree.pred[v] == hs[i] for v in vs)

        audit_live.remove((hs[i], zs[-1]))
        succ = make_succ(n, audit_live)
        before_dist = distances(succ, hs[0])
        before_records = tuple(
            (
                tree.pred[vs[0]], hs[i + 1],
                1 + before_dist[x] - before_dist[vs[0]],
                before_dist[x], before_dist[vs[0]],
            )
            for x in xs
        )
        assert len(set(before_records)) == fibers

        for j in range(length - 1, 0, -1):
          before_detour = length - j + 2
          before_forced = tuple(
              (k - i) + (p + 1) + 1 + before_detour
              for p in range(fibers)
          )
          audit_live.remove((hs[i], zs[j]))
          succ = make_succ(n, audit_live)
          after_dist = distances(succ, hs[0])
          after_tree = dominators.tarjan_doms(hs[0], succ)
          after_records = tuple(
              (
                  after_tree.pred[vs[0]], hs[i + 1],
                  1 + after_dist[x] - after_dist[vs[0]],
                  after_dist[x], after_dist[vs[0]],
              )
              for x in xs
          )
          after_forced = tuple(value + 1 for value in before_forced)
          assert after_records == before_records, (
              "lazy-fiber amplifier record changed inside its fixed-source "
              "interval", scale, i, j, before_records, after_records)
          assert all(
              after_forced[p] == before_forced[p] + 1
              for p in range(fibers))

        audit_live.remove((hs[i], zs[0]))
        succ = make_succ(n, audit_live)
        tree = dominators.tarjan_doms(hs[0], succ)
        assert all(tree.pred[v] == hs[i + 1] for v in vs)

    rows.append((
        scale, n, m, explicit_rekeys, lazy_validations,
        m * n, lazy_validations / (m * n)))

  print("lazy record-fiber deadline heap (harmonic obstruction):")
  print("  t   n    m    explicit-rekeys   lazy-validations   mn"
        "   lazy/mn")
  for row in rows:
    print(" ", row)
  print("  per target/source unchanged-record validations = "
        "sum_{p=1}^t floor((t-1)/p) = Theta(t log t)")
  print("  balanced total = Theta(t^3 log t) = Theta(m n log n)")
  print("  therefore old exact-deadline order plus lazy fiber validation "
        "recovers the logarithmic frontier, not O(mn); the common causal "
        "blocker must be updated as one semantic group")

def verify_lazy_endpoint_bundle_heap_amplification(
    scales=(2, 3, 4, 6, 8, 12, 24, 48, 96)):
  """Strengthen the harmonic obstruction to distinct endpoint bundles.

  The Round-100 amplifier uses different weights on one quotient endpoint
  pair, so the affine endpoint-bundle lemma coalesces all of its heap items.
  This construction makes the P anchors x_p different immediate children of
  every current family source.  A long second rail gives each x_p a path
  avoiding the next source, while the ordinary main rail reaches x_p at a
  different distance.  Consequently x_p->v_q are P distinct endpoint
  bundles, not merely different record fibers on parallel quotient copies.

  The shared z-detour is still the unique cheapest companion during the
  unchanged-record interval.  Its L-1 unit increases translate the forced
  values of all P bundles.  A lazy scalar heap therefore repeats the same
  divisor-sum schedule even after endpoint-fiber affine coalescing.
  """
  def build(k, length, bundles, targets):
    # The bypass rail is deliberately longer than every main or detour rail.
    bypass_length = k + length + 2
    at = 1
    hs = tuple(range(at, at + k + 1)); at += k + 1
    zs = tuple(range(at, at + length + 1)); at += length + 1
    rs = tuple(range(at, at + bypass_length + 1))
    at += bypass_length + 1
    ys = tuple(range(at, at + bundles)); at += bundles
    xs = tuple(range(at, at + bundles)); at += bundles
    vs = tuple(range(at, at + targets)); at += targets

    edges = set()
    edges.update(zip(hs, hs[1:]))
    edges.update(zip(zs, zs[1:]))
    edges.update(zip(rs, rs[1:]))
    if ys:
      edges.add((rs[-1], ys[0]))
      edges.update(zip(ys, ys[1:]))
    edges.update((h, z) for h in hs for z in zs)
    edges.update((h, rs[0]) for h in hs)
    if xs:
      edges.add((hs[-1], xs[0]))
      edges.update(zip(xs, xs[1:]))
      edges.update((ys[p], xs[p]) for p in range(bundles))
      edges.update((x, v) for x in xs for v in vs)
    edges.update((zs[-1], v) for v in vs)
    return (
        at - 1, bypass_length, hs, zs, rs, ys, xs, vs, edges)

  def make_succ(n, live):
    succ = {v: set() for v in range(1, n + 1)}
    for u, v in live:
      succ[u].add(v)
    return succ

  def distances(succ, root):
    dist = {root: 0}
    queue = [root]
    for u in queue:
      for v in succ[u]:
        if v not in dist:
          dist[v] = dist[u] + 1
          queue.append(v)
    return dist

  def forced_pair_cost(n, live, source, target, forced):
    """Exact two-unit node-split min-cost flow containing ``forced``."""
    bonus = 8 * n + 1
    residual = [[] for _ in range(2 * n)]

    def vin(v):
      return 2 * (v - 1)

    def vout(v):
      return vin(v) + 1

    def add_arc(u, v, capacity, cost):
      forward = [v, capacity, cost, len(residual[v])]
      reverse = [u, 0, -cost, len(residual[u])]
      residual[u].append(forward)
      residual[v].append(reverse)
      return len(residual[u]) - 1

    for v in range(1, n + 1):
      add_arc(
          vin(v), vout(v),
          2 if v in (source, target) else 1, 0)
    forced_ref = None
    for u, v in live:
      slot = add_arc(
          vout(u), vin(v), 1,
          1 - bonus if (u, v) == forced else 1)
      if (u, v) == forced:
        forced_ref = (vout(u), slot)
    assert forced_ref is not None

    total = 0
    start, finish = vout(source), vin(target)
    inf = 10 ** 9
    for _ in range(2):
      dist = [inf] * len(residual)
      parent = [None] * len(residual)
      dist[start] = 0
      for _ in range(len(residual) - 1):
        changed = False
        for u, arcs in enumerate(residual):
          if dist[u] == inf:
            continue
          for slot, arc in enumerate(arcs):
            v, capacity, cost, _ = arc
            if capacity and dist[u] + cost < dist[v]:
              dist[v] = dist[u] + cost
              parent[v] = (u, slot)
              changed = True
        if not changed:
          break
      if dist[finish] == inf:
        return None
      total += dist[finish]
      v = finish
      while v != start:
        u, slot = parent[v]
        arc = residual[u][slot]
        reverse_slot = arc[3]
        arc[1] -= 1
        residual[v][reverse_slot][1] += 1
        v = u

    forced_u, forced_slot = forced_ref
    if residual[forced_u][forced_slot][1]:
      return None
    return total + bonus

  rows = []
  for scale in scales:
    k = length = bundles = targets = scale
    (
        n, bypass_length, hs, zs, rs, ys, xs, vs, live
    ) = build(k, length, bundles, targets)
    m = len(live)
    expected_n = (
        (k + 1) + (length + 1) + (bypass_length + 1)
        + 2 * bundles + targets
    )
    expected_m = (
        k + length + bypass_length + bundles
        + (k + 1) * (length + 1) + (k + 1)
        + bundles + bundles + targets + bundles * targets
    )
    assert n == expected_n
    assert m == expected_m

    unchanged_increments = max(0, length - 1)
    divisor_sum = sum(
        unchanged_increments // rank
        for rank in range(1, bundles + 1)
    )
    lazy_validations = k * targets * divisor_sum
    endpoint_bundle_events = (
        k * targets * bundles * unchanged_increments)

    import heapq
    heap = [(offset, offset, 0) for offset in range(bundles)]
    heapq.heapify(heap)
    simulated = 0
    for shift in range(1, unchanged_increments + 1):
      while True:
        key, bundle, stamp = heapq.heappop(heap)
        if stamp == shift:
          heapq.heappush(heap, (key, bundle, stamp))
          break
        simulated += 1
        heapq.heappush(
            heap, (shift + bundle, bundle, shift))
    assert simulated == divisor_sum, (
        scale, simulated, divisor_sum)

    if scale <= 12:
      audit_live = set(live)
      for i in range(k):
        succ = make_succ(n, audit_live)
        tree = dominators.tarjan_doms(hs[0], succ)
        assert all(tree.pred[x] == hs[i] for x in xs), (
            "endpoint anchors are not current family children",
            scale, i, tuple(tree.pred[x] for x in xs))
        assert all(tree.pred[v] == hs[i] for v in vs), (
            "endpoint-bundle amplifier source changed early",
            scale, i, tuple(tree.pred[v] for v in vs))

        # The first detour deletion changes d(v).  The next source's direct
        # entry to z_L then freezes every endpoint record for the remaining
        # L-1 finite detour increases.
        audit_live.remove((hs[i], zs[-1]))
        succ = make_succ(n, audit_live)
        tree = dominators.tarjan_doms(hs[0], succ)
        before_dist = distances(succ, hs[0])
        before_records = tuple(
            (
                tree.pred[vs[0]], x,
                1 + before_dist[x] - before_dist[vs[0]],
                before_dist[x], before_dist[vs[0]],
            )
            for x in xs
        )
        assert len(set(before_records)) == bundles
        assert len({record[1] for record in before_records}) == bundles

        for j in range(length - 1, 0, -1):
          before_detour = length - j + 2
          before_forced = tuple(
              (k - i) + (p + 1) + 1 + before_detour
              for p in range(bundles)
          )
          # The cheapest bypass alternative is longer even at the last
          # finite detour value.  Hence the displayed main+detour pair is
          # the exact constrained optimum for every x_p->v.
          assert all(
              value
              < (k - i) + bypass_length + 2 * (p + 1) + 5
              for p, value in enumerate(before_forced)
          )
          if scale <= 6:
            exact_before = tuple(
                forced_pair_cost(
                    n, audit_live, hs[i], vs[0], (x, vs[0]))
                for x in xs
            )
            assert exact_before == before_forced, (
                "endpoint-bundle constrained value is not main+detour",
                scale, i, j, exact_before, before_forced)

          audit_live.remove((hs[i], zs[j]))
          succ = make_succ(n, audit_live)
          after_tree = dominators.tarjan_doms(hs[0], succ)
          after_dist = distances(succ, hs[0])
          after_records = tuple(
              (
                  after_tree.pred[vs[0]], x,
                  1 + after_dist[x] - after_dist[vs[0]],
                  after_dist[x], after_dist[vs[0]],
              )
              for x in xs
          )
          assert after_records == before_records, (
              "distinct endpoint-bundle record changed inside the fixed "
              "interval", scale, i, j, before_records, after_records)
          assert all(
              after_tree.pred[x] == hs[i] for x in xs)
          assert all(
              after_tree.pred[v] == hs[i] for v in vs)
          if scale <= 6:
            exact_after = tuple(
                forced_pair_cost(
                    n, audit_live, hs[i], vs[0], (x, vs[0]))
                for x in xs
            )
            assert exact_after == tuple(
                value + 1 for value in before_forced), (
                    "endpoint-bundle constrained value did not translate "
                    "by one", scale, i, j, exact_after, before_forced)

        # With the direct detour gone, the main and long bypass rails still
        # keep rank two at h_i.  Deleting h_i's bypass entry then makes every
        # remaining route pass h_{i+1}, completing the source migration.
        audit_live.remove((hs[i], zs[0]))
        succ = make_succ(n, audit_live)
        tree = dominators.tarjan_doms(hs[0], succ)
        assert all(tree.pred[v] == hs[i] for v in vs)
        audit_live.remove((hs[i], rs[0]))
        succ = make_succ(n, audit_live)
        tree = dominators.tarjan_doms(hs[0], succ)
        assert all(tree.pred[x] == hs[i + 1] for x in xs)
        assert all(tree.pred[v] == hs[i + 1] for v in vs)

    rows.append((
        scale, n, m, endpoint_bundle_events, lazy_validations,
        m * n, lazy_validations / (m * n)))

  print("lazy endpoint-bundle deadline heap (harmonic obstruction):")
  print("  t   n    m    bundle-value-events   lazy-validations   mn"
        "   lazy/mn")
  for row in rows:
    print(" ", row)
  print("  every x_p->v_q has a distinct quotient endpoint pair")
  print("  per target/source lazy validations = "
        "sum_{p=1}^t floor((t-1)/p) = Theta(t log t)")
  print("  balanced total = Theta(t^3 log t) = Theta(m n log n)")
  print("  therefore affine coalescing of parallel endpoint fibers is "
        "necessary but insufficient: distinct endpoint bundles sharing one "
        "causal detour must still be translated as one semantic group")

def verify_flame_winning_group_return(seed=102001, samples=360):
  """Check two sharp boundaries on the migration composition.

  First, an affected old sibling enters its new family as part of a sink
  batch relative to the heads that were already children of the new source.
  If an old arc from the migrating sibling region entered such an old head,
  the new source's old domination of that head would already force it to
  dominate the arc tail, contradicting the old sibling partition.

  Second, this restriction does *not* make winning Cartesian names
  monotone.  The fixed eight-vertex family below has two unchanged optimum
  last arcs.  Under a stable live-first shortest-tree cursor, their causal
  names coalesce, split, and coalesce:

      (h,h) -> (r,h) -> (h,h).

  All ordinary distances and both endpoint records stay fixed, and the
  optimum pair label of their common head stays six.  Thus even a
  flame-specific reporter cannot charge returning groups only to record
  admissions, label rises, or loss of winning status.
  """
  from itertools import combinations

  INF = 10 ** 9

  def distances(n, edges, live):
    out = [[] for _ in range(n)]
    for index, (u, v) in enumerate(edges):
      if live & (1 << index):
        out[u].append(v)
    answer = [INF] * n
    answer[0] = 0
    queue = [0]
    for u in queue:
      for v in out[u]:
        if answer[v] == INF:
          answer[v] = answer[u] + 1
          queue.append(v)
    return tuple(answer)

  def simple_paths(n, edges, live, target):
    out = [[] for _ in range(n)]
    for index, (u, v) in enumerate(edges):
      if live & (1 << index):
        out[u].append((index, v))
    answer = []
    stack = [(0, (0,), ())]
    while stack:
      u, vertices, arcs = stack.pop()
      if u == target:
        answer.append((vertices, arcs))
        continue
      for index, v in out[u]:
        if v not in vertices:
          stack.append((v, vertices + (v,), arcs + (index,)))
    return tuple(answer)

  def optimum(n, edges, live):
    labels = [None] * n
    last = [set() for _ in range(n)]
    forced = [dict() for _ in range(n)]
    for target in range(1, n):
      paths = simple_paths(n, edges, live, target)
      best = INF
      for left, right in combinations(paths, 2):
        if not set(left[0][1:-1]).isdisjoint(right[0][1:-1]):
          continue
        value = len(left[1]) + len(right[1])
        for index in (left[1][-1], right[1][-1]):
          forced[target][index] = min(
              value, forced[target].get(index, INF))
        if value < best:
          best = value
          last[target] = {left[1][-1], right[1][-1]}
        elif value == best:
          last[target].update((left[1][-1], right[1][-1]))
      if best < INF:
        labels[target] = best
    return tuple(labels), tuple(map(frozenset, last)), tuple(forced)

  def tree_path(parent, source, target):
    ancestors = {}
    x = source
    while x is not None:
      ancestors[x] = len(ancestors)
      x = parent[x]
    suffix = []
    x = target
    while x not in ancestors:
      suffix.append(x)
      x = parent[x]
    lca = x
    prefix = []
    x = source
    while x != lca:
      prefix.append(x)
      x = parent[x]
    prefix.append(lca)
    return tuple(prefix + list(reversed(suffix)))

  # h=0; r,x,z are the three depth-one branches.  Parallel root arcs make
  # their rank-two residual labels zero.  The two deletions merely force
  # y's tree parent from x to r and then a's tree parent from r to x.
  edges = (
      (0, 1), (0, 1),  # h -> r, twice
      (0, 2), (0, 2),  # h -> x, twice
      (0, 3), (0, 3),  # h -> z, twice
      (1, 4), (2, 4),  # r/x -> a
      (2, 5), (1, 5),  # x/r -> y
      (3, 6),          # z -> c
      (4, 7), (5, 7), (6, 7),  # a/y/c -> b
  )
  full = (1 << len(edges)) - 1
  snapshots = (
      full,
      full ^ (1 << 8),
      full ^ (1 << 8) ^ (1 << 6),
  )
  parents = (
      (None, 0, 0, 0, 1, 2, 3, 5),
      (None, 0, 0, 0, 1, 1, 3, 5),
      (None, 0, 0, 0, 2, 1, 3, 5),
  )
  token_indices = (11, 13)  # a -> b and c -> b
  expected_names = ((0, 0), (1, 0), (0, 0))
  records = []
  observed_names = []
  for live, parent in zip(snapshots, parents):
    distance = distances(8, edges, live)
    labels, last, forced = optimum(8, edges, live)
    assert distance == (0, 1, 1, 1, 2, 2, 2, 3)
    assert labels[7] == 6
    assert all(index in last[7] for index in token_indices)
    assert all(forced[7][index] == 6 for index in token_indices)
    gamma = tuple(
        0 if vertex == 0
        else INF if labels[vertex] is None
        else labels[vertex] - 2 * distance[vertex]
        for vertex in range(8)
    )
    names = []
    current_records = []
    for index in token_indices:
      tail, head = edges[index]
      path = tree_path(parent, tail, head)
      q = min(path, key=lambda v: (gamma[v], distance[v], v))
      names.append(q)
      current_records.append((
          tail, head, 1 + distance[tail] - distance[head],
          distance[tail], distance[head]))
      assert gamma[q] + 1 + distance[tail] - distance[head] \
          == gamma[head]
    observed_names.append(tuple(names))
    records.append(tuple(current_records))
  assert tuple(observed_names) == expected_names, observed_names
  assert records[0] == records[1] == records[2]

  # Random reachable deletion transitions audit the head-sink lemma.
  rng = random.Random(seed)
  sink_batches = sink_heads = sink_arc_checks = 0

  def is_old_descendant(tree, ancestor, vertex):
    x = vertex
    while x is not None and tree.level[x] >= tree.level[ancestor]:
      if x == ancestor:
        return True
      x = tree.pred[x]
    return False

  def reachable(succ, root):
    seen = {root}
    queue = [root]
    for u in queue:
      for v in succ[u]:
        if v not in seen:
          seen.add(v)
          queue.append(v)
    return seen

  for _ in range(samples):
    n = rng.randint(5, 9)
    vertices = tuple(range(1, n + 1))
    succ = {u: set() for u in vertices}
    for v in vertices[1:]:
      succ[rng.choice(vertices[:v - 1])].add(v)
    for u in vertices:
      for v in vertices:
        if u != v and rng.random() < 0.28:
          succ[u].add(v)
    old_tree = dominators.tarjan_doms(1, succ)
    live_edges = tuple(
        (u, v) for u in vertices for v in sorted(succ[u]))
    for deleted in live_edges:
      after = {u: set(vs) for u, vs in succ.items()}
      after[deleted[0]].remove(deleted[1])
      if len(reachable(after, 1)) != n:
        continue
      new_tree = dominators.tarjan_doms(1, after)
      by_new_source = {}
      for w in vertices[1:]:
        if old_tree.pred[w] != new_tree.pred[w]:
          by_new_source.setdefault(new_tree.pred[w], []).append(w)
      for source, admitted in by_new_source.items():
        old_heads = tuple(old_tree.succ[source])
        if not old_heads:
          continue
        sink_batches += 1
        sink_heads += len(admitted)
        for w in admitted:
          assert not is_old_descendant(old_tree, source, w)
          for c in old_heads:
            for u in vertices:
              if c not in succ[u]:
                continue
              sink_arc_checks += 1
              assert not is_old_descendant(old_tree, w, u), (
                  "a migrating old-sibling region enters a pre-existing "
                  "head of its new family", deleted, source, w, u, c,
                  tuple(old_tree.pred), tuple(new_tree.pred))

  assert sink_batches and sink_arc_checks
  print("flame winning-group return and sink admissions:")
  print("  exact fixed-family optimum label trace at b: (6, 6, 6)")
  print("  unchanged optimum endpoint records:", records[0])
  print("  causal names (a->b,c->b):", tuple(observed_names))
  print("  winning bundles coalesce, split, and return without a record "
        "change, label rise, or loss of optimum status")
  print(f"  random sibling-migration audit: {sink_batches} sink batches, "
        f"{sink_heads} admitted heads, {sink_arc_checks} old-head in-arc "
        "checks")
  print("  new-family batches have no arcs into pre-existing heads; this "
        "does not solve old-family contraction/reparenting")

def verify_causal_cartesian_repartition(seed=94001, samples=420):
  """Audit the exact structural boundary of Cartesian witness groups.

  For a free tree ``T`` and a total vertex rank, its Cartesian/search tree
  ``C`` satisfies

      q_T(a,b) = lca_C(a,b).

  For fixed ``b`` and an ancestor ``q`` of ``b``, all *vertices* with
  witness ``q`` form ``subtree_C(q)`` minus the child subtree toward ``b``.
  The set is connected in ``T``.  This is the symbolic representation that
  lets one keep an arbitrary subset of incoming arcs opaque.

  The second half identifies the exact local update.  Swapping two
  consecutive ranks when the later vertex is a Cartesian child performs
  one search-tree rotation ``q <- r``.  Only an old q-group can change, and
  a member ``(a,b)`` changes from q to r exactly when ``r`` lies on the
  *free-tree* path ``T[a,b]``.  Thus even one rotation asks for a colored
  path-stabbing split of the opaque member set.  The Cartesian child
  subtree of r is not the required side on a branching free tree.

  Finally two deterministic families give indispensable boundaries.  Even
  under coordinatewise nondecreasing ranks, q-equality can split and later
  return, and an arbitrary incoming-neighbour set can omit the middle
  Cartesian cell.  More strongly, a caterpillar makes one connected
  witness cell occupy linearly many intervals in a fixed free-tree DFS
  order.  Thus connectedness of the cell does not supply the constant-
  interval persistent range representation needed by the inverse reporter.
  """
  def tree_path(adj, start, finish):
    parent = {start: None}
    queue = [start]
    for u in queue:
      if u == finish:
        break
      for v in adj[u]:
        if v not in parent:
          parent[v] = u
          queue.append(v)
    assert finish in parent
    answer = []
    at = finish
    while at is not None:
      answer.append(at)
      at = parent[at]
    return tuple(reversed(answer))

  def cartesian_parent(adj, rank):
    n = len(adj)
    parent = [None] * n

    def build(vertices, above):
      if not vertices:
        return
      root = min(vertices, key=rank.__getitem__)
      parent[root] = above
      remaining = set(vertices)
      remaining.remove(root)
      while remaining:
        first = next(iter(remaining))
        component = {first}
        queue = [first]
        remaining.remove(first)
        for u in queue:
          for v in adj[u]:
            if v != root and v in remaining:
              remaining.remove(v)
              component.add(v)
              queue.append(v)
        build(component, root)

    build(set(range(n)), None)
    return tuple(parent)

  def children(parent):
    answer = [[] for _ in parent]
    for v, p in enumerate(parent):
      if p is not None:
        answer[p].append(v)
    return answer

  def descendants(parent):
    child = children(parent)
    answer = []
    for root in range(len(parent)):
      seen = {root}
      queue = [root]
      for u in queue:
        for v in child[u]:
          seen.add(v)
          queue.append(v)
      answer.append(frozenset(seen))
    return tuple(answer)

  def lca(parent, x, y):
    ancestors = set()
    while x is not None:
      ancestors.add(x)
      x = parent[x]
    while y not in ancestors:
      y = parent[y]
    return y

  def connected(adj, vertices):
    if not vertices:
      return True
    first = next(iter(vertices))
    seen = {first}
    queue = [first]
    for u in queue:
      for v in adj[u]:
        if v in vertices and v not in seen:
          seen.add(v)
          queue.append(v)
    return seen == set(vertices)

  rng = random.Random(seed)
  cell_checks = rotation_checks = group_checks = 0
  child_side_failures = 0
  for n in range(2, 11):
    for _ in range(samples // 9):
      adj = [[] for _ in range(n)]
      for v in range(1, n):
        p = rng.randrange(v)
        adj[p].append(v)
        adj[v].append(p)
      order = list(range(n))
      rng.shuffle(order)
      rank = [0] * n
      for value, v in enumerate(order):
        rank[v] = value
      parent = cartesian_parent(adj, rank)
      child = children(parent)
      below = descendants(parent)

      for b in range(n):
        for q in range(n):
          actual = frozenset(
              a for a in range(n) if lca(parent, a, b) == q)
          if q not in below[q] or b not in below[q]:
            expected = frozenset()
          elif q == b:
            expected = below[q]
          else:
            toward = b
            while parent[toward] != q:
              toward = parent[toward]
            expected = below[q] - below[toward]
          assert actual == expected, (
              "Cartesian witness cell formula failed",
              adj, rank, parent, b, q, actual, expected)
          assert connected(adj, actual), (
              "Cartesian witness cell is not free-tree connected",
              adj, rank, parent, b, q, actual)
          cell_checks += 1

      # Consecutive priority swaps are exactly the elementary rotations for
      # which the two occupied-side lists are sufficient.
      candidates = [
          (q, r) for r, q in enumerate(parent)
          if q is not None and rank[r] == rank[q] + 1
      ]
      for q, r in candidates:
        new_rank = list(rank)
        new_rank[q], new_rank[r] = new_rank[r], new_rank[q]
        new_parent = cartesian_parent(adj, new_rank)
        for b in range(n):
          # Include arbitrary missing in-neighbours, not merely all tails.
          tails = frozenset(
              a for a in range(n)
              if a != b and rng.randrange(3) != 0)
          old_groups = {}
          for a in tails:
            old_groups.setdefault(lca(parent, a, b), set()).add(a)
          for witness, members in old_groups.items():
            new_labels = {
                a: lca(new_parent, a, b) for a in members
            }
            changed = {
                a for a in members if new_labels[a] != witness
            }
            if witness != q:
              assert not changed, (
                  "one Cartesian rotation changed a remote witness group",
                  adj, rank, q, r, b, witness, members, new_labels)
              continue

            stabbed_side = {
                a for a in members if r in tree_path(adj, a, b)
            }
            predicted_changed = stabbed_side
            assert changed == predicted_changed, (
                "one-rotation path-stabbing formula missed a member",
                adj, rank, q, r, b, members, new_labels,
                stabbed_side)
            assert all(new_labels[a] == r for a in changed), (
                "rotated path-stabbed member did not move to the child",
                adj, rank, q, r, b, members, new_labels)
            assert all(
                new_labels[a] == q for a in set(members) - changed
            ), (
                "rotation changed an unstabbed member",
                adj, rank, q, r, b, members, new_labels)
            old_r_side = below[r]
            child_side_prediction = (
                set(members) if b in old_r_side
                else set(members & old_r_side)
            )
            if child_side_prediction != changed:
              child_side_failures += 1
            group_checks += 1
        rotation_checks += 1

  # Path b-v1-v2-v3.  The two recorded tails are v1 and v3; v2 is
  # deliberately not an incoming neighbour of b.
  path_adj = [[1], [0, 2], [1, 3], [2]]
  monotone_keys = (
      (20, 1, 5, 6),
      (20, 10, 8, 6),
      (20, 10, 12, 15),
  )
  assert all(
      monotone_keys[t][v] <= monotone_keys[t + 1][v]
      for t in range(2) for v in range(4)
  )
  traces = []
  all_cell_traces = []
  for key in monotone_keys:
    parent = cartesian_parent(path_adj, key)
    traces.append(tuple(lca(parent, a, 0) for a in (1, 3)))
    all_cell_traces.append(tuple(lca(parent, a, 0) for a in (1, 2, 3)))
  assert tuple(traces) == ((1, 1), (1, 3), (1, 1)), traces
  assert all_cell_traces[1] == (1, 2, 3)
  assert set(traces[1]) == {1, 3}
  assert 2 not in traces[1]

  # A fixed free-tree DFS order does not make a connected witness cell
  # constant-interval.  Let b-s_1-...-s_k be the spine and attach a low-rank
  # leaf z_i at every s_i.  The b-cell contains the whole spine, while every
  # z_i is its own lower path minimum.  Visiting z_i before s_{i+1} makes
  # the b-cell alternate with the excluded leaves in preorder.
  interval_scale = 24
  interval_n = 1 + 2 * interval_scale
  interval_adj = [[] for _ in range(interval_n)]
  interval_spine = tuple(range(1, interval_scale + 1))
  interval_leaves = tuple(
      range(interval_scale + 1, 2 * interval_scale + 1))
  interval_adj[0].append(interval_spine[0])
  interval_adj[interval_spine[0]].append(0)
  for index, spine in enumerate(interval_spine):
    leaf = interval_leaves[index]
    interval_adj[spine].append(leaf)
    interval_adj[leaf].append(spine)
    if index + 1 < interval_scale:
      successor = interval_spine[index + 1]
      interval_adj[spine].append(successor)
      interval_adj[successor].append(spine)

  interval_rank = [0] * interval_n
  for value, leaf in enumerate(interval_leaves):
    interval_rank[leaf] = value
  interval_rank[0] = interval_scale
  for value, spine in enumerate(interval_spine, interval_scale + 1):
    interval_rank[spine] = value
  interval_parent = cartesian_parent(interval_adj, interval_rank)
  interval_cell = frozenset(
      a for a in range(interval_n)
      if lca(interval_parent, a, 0) == 0)
  assert interval_cell == frozenset((0,) + interval_spine)
  assert connected(interval_adj, interval_cell)

  interval_preorder = [0]
  for spine, leaf in zip(interval_spine, interval_leaves):
    interval_preorder.extend((spine, leaf))
  positions = [
      index for index, vertex in enumerate(interval_preorder)
      if vertex in interval_cell
  ]
  interval_count = 1 + sum(
      positions[index] != positions[index - 1] + 1
      for index in range(1, len(positions)))
  assert interval_count == interval_scale
  assert child_side_failures, (
      "random audit did not expose the Cartesian-child/free-tree-cut "
      "distinction")

  print("causal Cartesian witness-group repartition:")
  print(f"  {cell_checks} exact cell formulas and connectedness checks")
  print(f"  {rotation_checks} consecutive-rank Cartesian rotations; "
        f"{group_checks} arbitrary sparse q-groups")
  print("  every local rotation changes exactly the old-q members whose "
        "free-tree endpoint path is stabbed by the promoted vertex")
  print(f"  {child_side_failures} cases refute replacing that free-tree "
        "cut by the promoted Cartesian child subtree")
  print("  monotone path trace for tails {v1,v3}: "
        "(v1,v1) -> (v1,v3) -> (v1,v1)")
  print("  the middle snapshot has vertex cells v1,v2,v3 but the incoming "
        "set occupies only v1,v3: output groups can have an empty gap")
  print(f"  caterpillar connected b-cell occupies {interval_count} fixed "
        f"DFS intervals on {interval_n} vertices")
  print("  therefore arbitrary q names are not a refinement hierarchy; "
        "cell connectedness also does not give a constant-interval inverse "
        "index")

def verify_causal_fragment_migration(seed=95001, samples=1200):
  """Audit the member-storage half of opaque causal-group migration.

  Fix, for each immutable base class, the occurrence order induced by the
  free-tree Euler coordinates.  Never merge fragments.  Intersecting one
  current fragment with an Euler interval cuts its occurrence-rank interval
  into at most three nonempty intervals.  An interval split-find structure
  can therefore recover the current fragment owning a reported occurrence in
  O(1) amortized RAM time.  The document-listing ``prev`` coordinates change
  only at the two cut boundaries, and changing the causal witness stored in a
  fragment header changes no member or ``prev`` coordinate.

  This is deliberately the storage half for *arbitrary* opaque colors.  A
  global color reporter still cannot filter by the mutable witness in a
  fragment header: the final fixture makes the number of wrong-witness colors
  arbitrarily larger than the true output.  The flame-specific
  --verify-causal-record-fibers command checks why complete quotient-record
  fibers do not require this interface.
  """
  import bisect

  rng = random.Random(seed)
  next_fragment = 1
  fragments = {}
  owner = {}
  witness = {}
  base_positions = {}
  for base in range(18):
    positions = sorted(rng.sample(range(600), rng.randint(8, 28)))
    base_positions[base] = positions
    fragment = next_fragment
    next_fragment += 1
    fragments[fragment] = (base, 0, len(positions))
    witness[fragment] = rng.randrange(12)
    for rank in range(len(positions)):
      owner[(base, rank)] = fragment

  def previous_coordinates():
    answer = {}
    for fragment, (base, lo, hi) in fragments.items():
      previous = -1
      for rank in range(lo, hi):
        answer[(base, rank)] = previous
        previous = rank
        assert owner[(base, rank)] == fragment
    return answer

  split_checks = link_changes = migrations = returns = 0
  for _ in range(samples):
    candidates = [
        fragment for fragment, (_, lo, hi) in fragments.items()
        if hi - lo >= 2
    ]
    if not candidates:
      break
    fragment = rng.choice(candidates)
    base, lo, hi = fragments[fragment]
    positions = base_positions[base]
    left = rng.randrange(600)
    right = rng.randrange(left, 600)
    cut_lo = max(lo, bisect.bisect_left(positions, left, lo, hi))
    cut_hi = min(hi, bisect.bisect_right(positions, right, lo, hi))
    boundaries = sorted({lo, cut_lo, cut_hi, hi})
    pieces = [
        (a, b) for a, b in zip(boundaries, boundaries[1:]) if a < b
    ]
    if len(pieces) == 1:
      continue

    before = previous_coordinates()
    old_witness = witness.pop(fragment)
    del fragments[fragment]
    piece_fragments = []
    # Retain the old descriptor for one interval and allocate at most two
    # new descriptors.  Which interval retains it is immaterial to the
    # previous-coordinate bound.
    keep = rng.randrange(len(pieces))
    for index, (piece_lo, piece_hi) in enumerate(pieces):
      if index == keep:
        child = fragment
      else:
        child = next_fragment
        next_fragment += 1
      fragments[child] = (base, piece_lo, piece_hi)
      witness[child] = old_witness
      piece_fragments.append(child)
      for rank in range(piece_lo, piece_hi):
        owner[(base, rank)] = child

    after = previous_coordinates()
    changed = {
        occurrence for occurrence in before
        if before[occurrence] != after[occurrence]
    }
    assert len(changed) <= 2, (
        "an interval split changed more than its two predecessor links",
        fragment, pieces, changed)
    assert len(piece_fragments) <= 3
    assert sum(
        fragments[child][2] - fragments[child][1]
        for child in piece_fragments
    ) == hi - lo
    link_changes += len(changed)
    split_checks += 1

    # A header-only causal migration, including a later return, must leave
    # every member owner and document-listing predecessor coordinate fixed.
    child = rng.choice(piece_fragments)
    owners_before = dict(owner)
    prev_before = previous_coordinates()
    q = witness[child]
    r = (q + rng.randrange(1, 12)) % 12
    witness[child] = r
    assert owner == owners_before
    assert previous_coordinates() == prev_before
    migrations += 1
    witness[child] = q
    assert owner == owners_before
    assert previous_coordinates() == prev_before
    returns += 1

  # Category filtering is separate from fragment migration.  All singleton
  # fragments occur in the same spatial query, but only one has witness q.
  false_fixture = 96
  query_groups = list(range(false_fixture))
  query_witness = {group: group for group in query_groups}
  wanted_q = 0
  true_output = [
      group for group in query_groups if query_witness[group] == wanted_q
  ]
  assert len(true_output) == 1
  assert len(query_groups) == false_fixture

  # Even on a path, coordinatewise-monotone causal keys are not a stack of
  # split boundaries.  A deep boundary is exposed first, two shallower
  # boundaries are then exposed above it, the deep one disappears while the
  # newer two remain, and it later returns after only one of those disappears.
  nonstack_keys = (
      (0, 3, 2, 6, 1),
      (2, 3, 2, 6, 1),
      (3, 3, 2, 6, 1),
      (4, 3, 2, 6, 1),
      (4, 3, 2, 6, 5),
      (7, 6, 6, 6, 5),
  )
  assert all(
      nonstack_keys[t][v] <= nonstack_keys[t + 1][v]
      for t in range(len(nonstack_keys) - 1)
      for v in range(len(nonstack_keys[0]))
  )

  def strict_prefix_records(keys):
    best = (keys[0], 0)
    records = []
    for position in range(1, len(keys)):
      candidate = (keys[position], position)
      if candidate < best:
        records.append(position)
        best = candidate
    return tuple(records)

  nonstack_trace = tuple(
      strict_prefix_records(keys) for keys in nonstack_keys
  )
  assert nonstack_trace == (
      (), (4,), (2, 4), (1, 2, 4), (1, 2), (1, 4)
  ), nonstack_trace

  print("causal fragment storage and migration:")
  print(f"  {split_checks} nontrivial occurrence-interval splits; "
        f"{link_changes} predecessor-link changes total")
  print("  every cut produced at most three nonempty fragments and changed "
        "at most two prev coordinates")
  print(f"  {migrations} header-only q->r migrations and {returns} q returns "
        "changed no member owner or prev coordinate")
  print("  interval split-find therefore closes opaque member ownership in "
        "O(1) amortized RAM time per fragment")
  print(f"  separate witness-filter fixture: {false_fixture} spatial colors, "
        "1 true q-color")
  print("  monotone path boundary trace "
        "() -> (4) -> (2,4) -> (1,2,4) -> (1,2) -> (1,4)")
  print("  a deep old boundary disappears beneath newer boundaries and "
        "later returns: a stack/rollback union-split implementation is invalid")
  print("  bulk storage migration is closed; arbitrary mutable colors still "
        "need category filtering, while quotient-record fibers avoid it")

def verify_causal_record_fibers(seed=95002, samples=1600):
  """Audit the flame-specific replacement for mutable causal fragments.

  A complete current quotient-record fiber is keyed by

      (target c, family source h, anchor a, reduced cost rho,
       d(tail), d(c)).

  Every member of one fiber projects to the *same* weighted quotient arc
  a->c.  Consequently its Cartesian separator, tight-pivot value, and exact
  forced pair value are member independent.  A Cartesian update can move the
  fiber's one header, but cannot split its members.  Members split only when
  their quotient records change, which is the separately charged migration
  event.

  The random part checks this identity through arbitrary Cartesian snapshots
  and record migrations.  A small exact weighted-quotient enumerator also
  verifies that duplicate copies of one fiber have identical constrained
  two-path optima.  Finally, an ephemeral batch reset recomputes one current
  witness per exposed fiber and shows that exact-witness buckets have no
  stale/wrong-category reports.
  """
  from itertools import combinations

  rng = random.Random(seed)

  def tree_path(adj, source, target):
    parent = {source: None}
    stack = [source]
    while stack:
      u = stack.pop()
      if u == target:
        break
      for v in adj[u]:
        if v not in parent:
          parent[v] = u
          stack.append(v)
    answer = []
    u = target
    while u is not None:
      answer.append(u)
      u = parent[u]
    return tuple(reversed(answer))

  def witness(adj, rank, a, c):
    return min(tree_path(adj, a, c), key=lambda v: (rank[v], v))

  snapshot_checks = member_checks = migration_checks = 0
  batch_checks = exact_forced_checks = 0
  for _ in range(samples):
    n = rng.randint(3, 18)
    adj = [[] for _ in range(n)]
    for v in range(1, n):
      p = rng.randrange(v)
      adj[p].append(v)
      adj[v].append(p)

    order = list(range(n))
    rng.shuffle(order)
    rank = [0] * n
    for value, v in enumerate(order):
      rank[v] = value
    gamma = [rng.randrange(4 * n + 1) for _ in range(n)]

    c = rng.randrange(1, n)
    a = rng.choice([v for v in range(n) if v != c])
    h = rng.randrange(n)
    du = rng.randrange(n + 1)
    dc = rng.randrange(n + 1)
    rho = 1 + du - dc
    fiber = (c, h, a, rho, du, dc)
    multiplicity = rng.randint(2, 24)
    members = tuple((fiber, serial) for serial in range(multiplicity))

    q = witness(adj, rank, a, c)
    pivot_value = gamma[q] + rho
    for member_fiber, _ in members:
      mc, mh, ma, mrho, mdu, mdc = member_fiber
      assert (mc, mh, ma, mrho, mdu, mdc) == fiber
      mq = witness(adj, rank, ma, mc)
      assert mq == q
      assert gamma[mq] + mrho == pivot_value
      member_checks += 1
    snapshot_checks += 1

    # A member migration changes the record key first; grouping by the new
    # complete key then again gives one endpoint pair and one witness.
    moving = rng.randrange(multiplicity)
    new_a = rng.choice([v for v in range(n) if v != c])
    new_du = du + rng.randrange(2)
    new_rho = 1 + new_du - dc
    migrated = (c, h, new_a, new_rho, new_du, dc)
    current = [
        migrated if serial == moving else old_fiber
        for old_fiber, serial in members
    ]
    by_fiber = {}
    for current_fiber in current:
      by_fiber.setdefault(current_fiber, 0)
      by_fiber[current_fiber] += 1
    for current_fiber in by_fiber:
      mc, _, ma, mrho, _, _ = current_fiber
      mq = witness(adj, rank, ma, mc)
      assert all(
          witness(adj, rank, other[2], other[0]) == mq
          and other[3] == mrho
          for other in by_fiber if other == current_fiber
      )
      migration_checks += 1

    # The batch index is deliberately ephemeral.  Recompute the current q
    # from the current Cartesian snapshot for O(n) exposed fibers and bucket
    # by that exact q.  Stale names from the previous snapshot are not read.
    exposed = []
    for serial in range(rng.randint(1, n)):
      ec = rng.randrange(1, n)
      ea = rng.choice([v for v in range(n) if v != ec])
      erho = rng.randrange(-n, n + 1)
      exposed.append((serial, ec, ea, erho))
    buckets = {}
    for state in exposed:
      serial, ec, ea, erho = state
      eq = witness(adj, rank, ea, ec)
      buckets.setdefault(eq, []).append(state)
    for eq, states in buckets.items():
      assert all(witness(adj, rank, ea, ec) == eq
                 for _, ec, ea, _ in states)
      batch_checks += len(states)

  # Exact constrained-pair symmetry on small weighted quotient multigraphs.
  # Each duplicate pair is a record fiber: same endpoints and same weight.
  def simple_paths(n, arcs, target):
    out = [[] for _ in range(n)]
    for index, (u, v, weight, _) in enumerate(arcs):
      out[u].append((index, v, weight))
    answer = []
    stack = [(0, (0,), (), 0)]
    while stack:
      u, vertices, used, cost = stack.pop()
      if u == target:
        answer.append((vertices, used, cost))
        continue
      for index, v, weight in out[u]:
        if v not in vertices:
          stack.append((
              v, vertices + (v,), used + (index,), cost + weight))
    return answer

  for _ in range(220):
    n = rng.randint(3, 7)
    target = n - 1
    arcs = []
    # An acyclic backbone guarantees finite paths and keeps enumeration small.
    for v in range(1, n):
      u = rng.randrange(v)
      arcs.append((u, v, rng.randint(1, 4), None))
    for u in range(n):
      for v in range(u + 1, n):
        if rng.random() < 0.22:
          arcs.append((u, v, rng.randint(1, 4), None))
    base = rng.randrange(len(arcs))
    u, v, weight, _ = arcs[base]
    fiber_id = ("fiber", u, v, weight)
    arcs[base] = (u, v, weight, fiber_id)
    duplicate = len(arcs)
    arcs.append((u, v, weight, fiber_id))

    paths = simple_paths(n, arcs, target)
    forced = {base: None, duplicate: None}
    for left, right in combinations(paths, 2):
      if not set(left[0][1:-1]).isdisjoint(right[0][1:-1]):
        continue
      value = left[2] + right[2]
      used = set(left[1]) | set(right[1])
      for index in forced:
        if index in used:
          old = forced[index]
          forced[index] = value if old is None else min(old, value)
    assert forced[base] == forced[duplicate], (
        "parallel record-fiber copies acquired different forced values",
        arcs, target, forced)
    exact_forced_checks += 1

  def constrained_values(n, arcs, target, indices):
    paths = simple_paths(n, arcs, target)
    forced = {index: None for index in indices}
    for left, right in combinations(paths, 2):
      if not set(left[0][1:-1]).isdisjoint(right[0][1:-1]):
        continue
      value = left[2] + right[2]
      used = set(left[1]) | set(right[1])
      for index in forced:
        if index in used:
          old = forced[index]
          forced[index] = value if old is None else min(old, value)
    return forced

  # Distinct-weight parallel copies at a nonsource anchor have one affine
  # constrained base.  The companion cannot use the other copy because it
  # would share the internal anchor.
  affine_arcs = (
      (0, 1, 1, None),
      (1, 3, 2, ("bundle", 1, 3)),
      (1, 3, 5, ("bundle", 1, 3)),
      (0, 2, 2, None),
      (2, 3, 2, None),
  )
  affine_forced = constrained_values(4, affine_arcs, 3, (1, 2))
  assert (
      affine_forced[1] - affine_arcs[1][2]
      == affine_forced[2] - affine_arcs[2][2]
      == 5
  ), affine_forced

  # At the source, another direct copy is a legal companion.  Two minimum
  # offsets are sufficient to answer the "minimum other copy" exception.
  source_arcs = (
      (0, 3, 2, ("source-bundle", 0, 3)),
      (0, 3, 5, ("source-bundle", 0, 3)),
      (0, 3, 7, ("source-bundle", 0, 3)),
      (0, 2, 2, None),
      (2, 3, 2, None),
  )
  source_forced = constrained_values(4, source_arcs, 3, (0, 1, 2))
  assert source_forced == {0: 6, 1: 7, 2: 9}, source_forced
  affine_bundle_checks = 5

  # The published split-return example has equal scalar deadlines at its
  # endpoints but two different complete record fibers.  Such fibers are
  # never coalesced by this representation.
  return_fibers = (
      (7, 1, 2, 0, 1, 2),
      (7, 1, 4, 1, 2, 2),
  )
  assert return_fibers[0] != return_fibers[1]

  # In the shared-detour amplifier, P copies at one target share one anchor,
  # distance tuple, and reduced cost: P*Q member states are exactly Q fibers.
  scale = 12
  amplifier_members = scale * scale
  amplifier_fibers = {
      (target, 0, 1, 0, scale, scale)
      for target in range(scale)
  }
  assert len(amplifier_fibers) == scale

  print("causal quotient-record fibers:")
  print(f"  {snapshot_checks} random Cartesian snapshots; "
        f"{member_checks} duplicate-member witness/value identities")
  print(f"  {migration_checks} post-record-migration fibers remained "
        "single-endpoint, single-witness objects")
  print(f"  {exact_forced_checks} exact weighted-quotient duplicate pairs "
        "had identical constrained two-path values")
  print(f"  {affine_bundle_checks} distinct-weight endpoint-bundle states "
        "satisfied the affine/source-two-min formulas")
  print(f"  {batch_checks} freshly bucketed exposed states produced zero "
        "wrong-witness reports")
  print("  split-return deadline fixture remains two distinct record fibers")
  print(f"  t={scale} shared-detour amplifier: {amplifier_members} members "
        f"collapse to {len(amplifier_fibers)} targetwise fibers")
  print("  record fibers are causally atomic; only charged record changes "
        "can split their membership")

def verify_historical_family_refinement(seed=102001, graph_seeds=320,
                                        deletion_cap=14):
  """Audit the immutable-atom alternative to family contraction.

  Split every gained old dominator subtree into canonical side subtrees of
  the *initial* dominator tree.  For fixed h and newly dominated u, the atom
  root is the initial-tree child from nca(h,u) toward u.  Hence every atom is
  a globally named initial dominator subtree, atoms admitted to one source
  are disjoint, and a source gains a whole atom at once.  An input arc
  entering an atom root is stored once, at admission, with its tail anchored
  at the unique old atom that contains it.  Later child mergers do *not*
  contract the historical quotient.

  The theorem-facing claims checked here are:

  * every newly admitted batch is disjoint from all old h-atoms;
  * no live arc has its tail in a new atom and its head at an old atom root,
    so the extension is a genuine sink batch relative to the complete
    historical quotient, not just its current heads; and
  * for every current child c of h, the historical quotient has the same
    capped internally vertex-disjoint h-to-c connectivity as the live graph.

  This removes the old-family inverse path-minimum operation at the incidence
  level and makes atom names static.  It deliberately does not assert linear
  storage: one input arc can acquire one historical incidence for every
  source subsequently adopted by its head.
  """
  import random
  rng = random.Random(seed)

  def reachable(n, edge_ids, edges):
    out = [[] for _ in range(n)]
    for index in edge_ids:
      u, v = edges[index]
      out[u].append(v)
    seen = {0}
    stack = [0]
    while stack:
      u = stack.pop()
      for v in out[u]:
        if v not in seen:
          seen.add(v)
          stack.append(v)
    return seen

  def dom_snapshot(n, edge_ids, edges):
    # dominators.tarjan_doms reserves integer zero as its internal sentinel,
    # so relabel this verifier's convenient 0-rooted graph by +1.
    succ = {v + 1: set() for v in range(n)}
    for index in edge_ids:
      u, v = edges[index]
      succ[u + 1].add(v + 1)
    tree = dominators.tarjan_doms(1, succ)
    parent = {v: tree.pred[v + 1] - 1 for v in range(1, n)}
    children = {v: [] for v in range(n)}
    for v, p in parent.items():
      children[p].append(v)
    subtrees = {}
    for root in range(n):
      members = set()
      stack = [root]
      while stack:
        u = stack.pop()
        members.add(u)
        stack.extend(children[u])
      subtrees[root] = frozenset(members)
    return parent, children, subtrees

  def capped_two_paths(vertices, edge_list, source, target):
    """Integral vertex-split max flow, stopped after two augmentations."""
    vertices = tuple(vertices)
    vin = {v: 2 * i for i, v in enumerate(vertices)}
    vout = {v: 2 * i + 1 for i, v in enumerate(vertices)}
    size = 2 * len(vertices)
    residual = [dict() for _ in range(size)]

    def add_arc(u, v, cap):
      residual[u][v] = residual[u].get(v, 0) + cap
      residual[v].setdefault(u, 0)

    for v in vertices:
      add_arc(vin[v], vout[v], 2 if v in (source, target) else 1)
    for u, v in edge_list:
      add_arc(vout[u], vin[v], 1)

    start, finish = vout[source], vin[target]
    flow = 0
    while flow < 2:
      pred = {start: None}
      queue = [start]
      qi = 0
      while qi < len(queue) and finish not in pred:
        u = queue[qi]
        qi += 1
        for v, cap in residual[u].items():
          if cap and v not in pred:
            pred[v] = u
            queue.append(v)
      if finish not in pred:
        break
      v = finish
      while pred[v] is not None:
        u = pred[v]
        residual[u][v] -= 1
        residual[v][u] = residual[v].get(u, 0) + 1
        v = u
      flow += 1
    return flow

  graph_checks = deletion_checks = admission_checks = 0
  sink_arc_checks = quotient_checks = historical_records = 0
  non_parent_source_snapshots = source_query_checks = anchor_query_checks = 0
  max_atoms = max_record_copies = 0

  for graph_seed in range(graph_seeds):
    n = rng.randint(4, 9)
    edges = []
    present = set()

    # A root chain makes the initial graph reachable; random forward and
    # backward arcs produce both reducible and irreducible snapshots.
    for v in range(1, n):
      edge = (v - 1, v)
      present.add(edge)
      edges.append(edge)
    for u in range(n):
      for v in range(1, n):
        if u == v or (u, v) in present:
          continue
        if rng.random() < 0.34:
          present.add((u, v))
          edges.append((u, v))

    live = set(range(len(edges)))
    if reachable(n, live, edges) != set(range(n)):
      continue
    parent, children, subtrees = dom_snapshot(n, live, edges)
    initial_parent = dict(parent)
    initial_subtrees = dict(subtrees)
    parent_history = {c: [parent[c]] for c in range(1, n)}

    def static_atom(h, u):
      """Initial-tree region of u seen from a later dominator h."""
      if u == h:
        return h
      ancestors_h = {h}
      v = h
      while v != 0:
        v = initial_parent[v]
        ancestors_h.add(v)
      z = u
      while z not in ancestors_h:
        z = initial_parent[z]
      assert z != u, (
          "a later source cannot dominate one of its old strict ancestors",
          h, u, initial_parent)
      a = u
      while initial_parent[a] != z:
        a = initial_parent[a]
      return a

    # atoms[h][root] is the immutable vertex block; records[h][root] stores
    # (input-edge id, immutable tail atom or h).
    atoms = {h: {} for h in range(n)}
    records = {h: {} for h in range(n)}
    admitted_pairs = set()

    def admit(h, roots):
      nonlocal admission_checks, sink_arc_checks, historical_records
      roots = tuple(c for c in roots if c not in atoms[h])
      new_blocks = {c: initial_subtrees[c] for c in roots}
      old_roots = set(atoms[h])

      for c, block in new_blocks.items():
        assert h not in block
        assert all(block.isdisjoint(old) for old in atoms[h].values()), (
            "historical h-atoms overlapped", h, c, block, atoms[h])
        assert all(
            c == other_c or block.isdisjoint(other)
            for other_c, other in new_blocks.items()
        ), ("one admission batch had overlapping atoms", h, new_blocks)

      for c, block in new_blocks.items():
        atoms[h][c] = block
        records[h][c] = []
        admitted_pairs.add((h, c))
        admission_checks += 1

      owner = {}
      for root, block in atoms[h].items():
        for v in block:
          assert v not in owner, ("historical atom owner collision", h, v)
          owner[v] = root

      # The strong sink statement concerns every old atom root, including a
      # root that is no longer a current child of h.
      new_vertices = set().union(*new_blocks.values()) if new_blocks else set()
      for index in live:
        u, v = edges[index]
        if u in new_vertices and v in old_roots:
          raise AssertionError(
              ("new historical atom entered an old atom root",
               graph_seed, h, roots, index, edges[index]))
        sink_arc_checks += int(u in new_vertices and v in old_roots)

      # All roots in the batch are installed before anchoring, so arcs among
      # the new atoms are legal sink-batch incidences.
      for c in roots:
        for index in live:
          u, v = edges[index]
          if v != c:
            continue
          if u == h:
            anchor = h
          else:
            assert u in owner, (
                "live predecessor of an admitted root had no h-atom",
                graph_seed, h, c, index, edges[index], owner)
            anchor = owner[u]
          records[h][c].append((index, anchor))
          historical_records += 1

    for h in range(n):
      admit(h, children[h])

    def audit_current(parent_now, children_now):
      nonlocal quotient_checks, max_atoms, max_record_copies
      nonlocal non_parent_source_snapshots, source_query_checks
      nonlocal anchor_query_checks
      all_live_edges = [edges[index] for index in live]
      total_atoms = sum(len(by_root) for by_root in atoms.values())
      total_records = sum(
          sum(index in live for index, _ in root_records)
          for by_root in records.values()
          for root_records in by_root.values()
      )
      max_atoms = max(max_atoms, total_atoms)
      max_record_copies = max(max_record_copies, total_records)

      # Immutable gain atoms need no historical name table.  Their root is
      # exactly the initial-tree child toward u from nca_D0(h,u), and their
      # vertex set is that root's complete initial dominator subtree.
      for h in range(n):
        owner = {}
        for root, block in atoms[h].items():
          assert block == initial_subtrees[root]
          assert block <= subtrees[root] or root == h
          assert block <= subtrees[h], (
              "static initial-tree region was only partly gained",
              graph_seed, h, root, block, subtrees[h],
              initial_parent, parent_now, edges,
              tuple(sorted(set(range(len(edges))) - live)))
          for u in block:
            assert u not in owner
            owner[u] = root
            assert static_atom(h, u) == root, (
                "historical atom was not the static initial-tree region",
                graph_seed, h, root, u, block, initial_parent)
            anchor_query_checks += 1
        assert set(owner) == set(subtrees[h]) - {h}, (
                "static atoms did not partition the current dominated set",
                graph_seed, h, owner, subtrees[h], parent_now)

      # Atom-root source names need no history table either.  Root a occurs
      # in source h exactly when h is a current strict dominator of a and the
      # static initial-tree side root of a from h is a itself.
      for c in range(1, n):
        current_path = set()
        h = parent_now[c]
        while True:
          current_path.add(h)
          if h == 0:
            break
          h = parent_now[h]
        actual_sources = {h for h in range(n) if c in atoms[h]}
        expected_sources = {
            h for h in current_path if static_atom(h, c) == c
        }
        assert actual_sources == expected_sources, (
            "static historical source query failed",
            graph_seed, c, actual_sources, expected_sources,
            current_path, initial_parent, parent_now)
        source_query_checks += len(current_path)
        non_parent_source_snapshots += (
            actual_sources != set(parent_history[c]))

      for h in range(n):
        q_vertices = {h, *atoms[h]}
        q_edges = []
        for c, root_records in records[h].items():
          for index, anchor in root_records:
            if index in live:
              q_edges.append((anchor, c))
        for c in children_now[h]:
          assert (h, c) in admitted_pairs
          actual = capped_two_paths(range(n), all_live_edges, h, c)
          projected = capped_two_paths(q_vertices, q_edges, h, c)
          assert actual == projected, (
              "historical family quotient lost faithfulness",
              graph_seed, h, c, actual, projected, edges,
              tuple(sorted(set(range(len(edges))) - live)),
              atoms[h], q_edges)
          quotient_checks += 1

    audit_current(parent, children)
    graph_checks += 1

    for _ in range(deletion_cap):
      candidates = list(live)
      rng.shuffle(candidates)
      chosen = None
      for index in candidates:
        trial = live - {index}
        if reachable(n, trial, edges) == set(range(n)):
          chosen = index
          break
      if chosen is None:
        break

      old_parent, old_subtrees = parent, subtrees
      live.remove(chosen)
      parent, children, subtrees = dom_snapshot(n, live, edges)
      for c in range(1, n):
        if parent[c] != old_parent[c]:
          parent_history[c].append(parent[c])

      # A destination source can newly dominate several old sibling regions
      # that become nested below one newly attached child.  Canonically split
      # the gain into initial-tree side subtrees.  If h dominates one member
      # u, persistence makes a=static_atom(h,u) another current dominator of
      # u; a is not an old ancestor of h, so h dominates a and consequently
      # the complete persistent initial subtree D_0(a).
      for h in range(n):
        gain = set(subtrees[h]) - set(old_subtrees[h])
        roots = sorted({static_atom(h, v) for v in gain})
        if roots:
          admit(h, roots)

      audit_current(parent, children)
      deletion_checks += 1

  # Exact simultaneous-space boundary.  A chain plus root shortcuts starts
  # with a star dominator tree.  Deleting shortcuts 0->j in increasing j
  # leaves the chain edge (j-1)->j live while making every h<j a new
  # dominator of j.  The immutable refinement therefore retains that one
  # live input edge in j distinct historical source quotients.  Only n-1
  # current quotient records exist, but the historical representation has
  # n(n-1)/2 simultaneous live incidences.
  chain_n = 96
  chain_edges = [(j - 1, j) for j in range(1, chain_n)]
  chain_edges += [(0, j) for j in range(2, chain_n)]
  chain_live = set(range(len(chain_edges)))
  chain_parent, _, chain_subtrees = dom_snapshot(
      chain_n, chain_live, chain_edges)
  history_pairs = {(0, j) for j in range(1, chain_n)}
  for j in range(2, chain_n):
    old_parent = chain_parent
    old_subtrees = chain_subtrees
    shortcut = chain_n - 1 + (j - 2)
    chain_live.remove(shortcut)
    chain_parent, _, chain_subtrees = dom_snapshot(
        chain_n, chain_live, chain_edges)
    for h in range(chain_n):
      gain = set(chain_subtrees[h]) - set(old_subtrees[h])
      roots = [
          v for v in gain
          if v != 0 and old_parent.get(v) not in gain
      ]
      history_pairs.update((h, root) for root in roots)
  expected_pairs = {
      (h, j) for j in range(1, chain_n) for h in range(j)
  }
  assert history_pairs == expected_pairs
  assert chain_parent == {j: j - 1 for j in range(1, chain_n)}
  chain_history_records = sum(
      1 for h, j in history_pairs if (j - 1, j) in chain_edges)
  assert chain_history_records == chain_n * (chain_n - 1) // 2
  chain_current_records = chain_n - 1

  # Distinct-anchor amplifier.  Initially every target is a root child and
  # one long chain is another initial branch.  Each target also has one live
  # last arc from the end of the chain.  Deleting all direct root-to-target
  # arcs makes every chain source dominate every target.  At balanced sizes,
  # a sparse graph therefore has Theta(n^2) distinct
  # (input arc, source, canonical anchor) historical copies.
  anchor_targets = 48
  anchor_chain = 48
  anchor_n = 1 + anchor_targets + anchor_chain
  anchor_target_vertices = list(range(1, 1 + anchor_targets))
  anchor_chain_vertices = list(range(
      1 + anchor_targets, anchor_n))
  anchor_edges = [(0, a) for a in anchor_target_vertices]
  anchor_edges.append((0, anchor_chain_vertices[0]))
  anchor_edges += list(zip(
      anchor_chain_vertices, anchor_chain_vertices[1:]))
  anchor_tail = anchor_chain_vertices[-1]
  anchor_edges += [(anchor_tail, a) for a in anchor_target_vertices]
  anchor_before = set(range(len(anchor_edges)))
  anchor_p0, _, _ = dom_snapshot(anchor_n, anchor_before, anchor_edges)
  anchor_after = anchor_before - set(range(anchor_targets))
  anchor_pt, _, _ = dom_snapshot(anchor_n, anchor_after, anchor_edges)

  def fixture_static_atom(h, u):
    if h == u:
      return h
    ancestors_h = {h}
    v = h
    while v != 0:
      v = anchor_p0[v]
      ancestors_h.add(v)
    z = u
    while z not in ancestors_h:
      z = anchor_p0[z]
    a = u
    while anchor_p0[a] != z:
      a = anchor_p0[a]
    return a

  distinct_anchor_triples = set()
  anchor_source_copies = 0
  anchor_choices_per_target = set()
  for a in anchor_target_vertices:
    sources = []
    v = anchor_pt[a]
    while True:
      if fixture_static_atom(v, a) == a:
        sources.append(v)
      if v == 0:
        break
      v = anchor_pt[v]
    choices = {
        h if h == anchor_tail else fixture_static_atom(h, anchor_tail)
        for h in sources
    }
    anchor_source_copies += len(sources)
    anchor_choices_per_target.add(len(choices))
    distinct_anchor_triples.update(
        (a, h, h if h == anchor_tail
         else fixture_static_atom(h, anchor_tail))
        for h in sources)
  assert anchor_choices_per_target == {anchor_chain}
  assert anchor_source_copies == anchor_targets * (anchor_chain + 1)
  assert len(distinct_anchor_triples) == anchor_source_copies

  assert graph_checks and deletion_checks and quotient_checks
  print("historical immutable-family refinement:")
  print(f"  {graph_checks} random reachable graphs; "
        f"{deletion_checks} reachability-preserving deletions")
  print(f"  {admission_checks} immutable child-region admissions; "
        f"{quotient_checks} current-child connectivity comparisons")
  print("  every admitted block was disjoint from all prior source atoms")
  print("  zero new-atom arcs entered an old atom root "
        f"({sink_arc_checks} forbidden incidences observed)")
  print(f"  maximum simultaneous historical atoms={max_atoms}; "
        f"live record incidences={max_record_copies}")
  print(f"  {historical_records} total record admissions")
  print(f"  {source_query_checks} static source-membership and "
        f"{anchor_query_checks} static anchor checks")
  print(f"  {non_parent_source_snapshots} target snapshots had historical "
        "root sources different from immediate-parent history")
  print(f"  shortcut-chain n={chain_n}: {chain_history_records} simultaneous "
        f"historical live records versus {chain_current_records} current")
  print(f"  anchor amplifier n={anchor_n}, m={len(anchor_edges)}: "
        f"{anchor_source_copies} live source copies with "
        f"{anchor_targets * anchor_chain} target-anchor pairs")
  print("  the refinement removes contraction/reanchoring, but exact "
        "Theta(mn) historical incidence is not a linear-space theorem")

def verify_global_residual_migration(exhaustive_n=4, random_seeds=240,
                                     deletion_seeds=80,
                                     variation_seeds=480,
                                     variation_n_base=6):
  """Audit a source-independent residual key for migrating family quotients.

  Let h=idom(c), and let a be h itself or the child of h whose dominator
  subtree contains the tail u of a live input arc e=(u,c).  Give the quotient
  copy a->c the dynamic weight

      w_D(e) = d_s(u) - d_s(a) + 1.

  The verifier checks the two identities needed by the global-residual route:

      dist_{K_h}(h,c) = d_s(c) - d_s(h),
      w_D(e)+dist_{K_h}(h,a)-dist_{K_h}(h,c)
          = 1+d_s(u)-d_s(c).

  The right side is independent of h and a.  On small graphs we additionally
  enumerate every simple path pair and check that the minimum weighted pair
  in K_h equals the minimum unit-length internally vertex-disjoint pair in
  the original graph.  Random deletion sequences then check the lifetime
  event account: source changes, anchor changes, and endpoint-distance
  changes give only O(n) record changes per original arc.  Finally, dormant
  and shared-detour fixtures show that neither record notifications, one
  monotone scalar deadline, nor bounded aggregate scalar variation is the
  missing persistent reporter.  Whole deletion sequences also track pairs
  of unchanged incoming records and expose equal-deadline classes that
  split and later merge, ruling out equality buckets as a refinement tree.
  """
  def distances(succ, root):
    dist = {root: 0}
    queue = [root]
    for u in queue:
      for v in succ[u]:
        if v not in dist:
          dist[v] = dist[u] + 1
          queue.append(v)
    return dist

  def anchor(tree, h, u):
    x = u
    while x != h and x is not None:
      x = tree.pred[x]
    assert x == h, (
        "a predecessor escaped its head's immediate-dominator region",
        h, u)
    if u == h:
      return h
    a = u
    while tree.pred[a] != h:
      a = tree.pred[a]
    return a

  def quotient_state(succ, root):
    dist = distances(succ, root)
    if len(dist) != len(succ):
      return None
    tree = dominators.tarjan_doms(root, succ)
    families = {}
    records = {}
    for c in succ:
      if c == root:
        continue
      h = tree.pred[c]
      fam = families.setdefault(
          h, {"nodes": {h} | set(tree.succ[h]), "arcs": []})
      for u in sorted(v for v in succ if c in succ[v]):
        a = anchor(tree, h, u)
        weight = dist[u] - dist[a] + 1
        rho = 1 + dist[u] - dist[c]
        assert weight >= 0 and rho >= 0
        rec = (a, c, weight, (u, c))
        fam["arcs"].append(rec)
        records[(u, c)] = (h, a, rho, dist[u], dist[c])

    shortest = {}
    for h, fam in families.items():
      adj = {u: [] for u in fam["nodes"]}
      for a, c, weight, original in fam["arcs"]:
        adj[a].append((c, weight, original))
      hd = {h: 0}
      heap = [(0, h)]
      while heap:
        du, u = _heapq.heappop(heap)
        if hd[u] != du:
          continue
        for v, weight, original in adj[u]:
          nd = du + weight
          if nd < hd.get(v, 10 ** 9):
            hd[v] = nd
            _heapq.heappush(heap, (nd, v))
      shortest[h] = hd
      for c in tree.succ[h]:
        assert hd[c] == dist[c] - dist[h], (
            "weighted quotient lost the global-distance suffix",
            root, h, c, hd[c], dist[c] - dist[h], succ)
      for a, c, weight, original in fam["arcs"]:
        reduced = weight + hd[a] - hd[c]
        expected = 1 + dist[original[0]] - dist[c]
        assert reduced == expected, (
            "quotient reduced cost depends on its source or anchor",
            original, h, a, c, reduced, expected)
    return tree, dist, families, records, shortest

  def original_paths(succ, source, target):
    answer = []
    stack = [(source, (source,))]
    while stack:
      u, path = stack.pop()
      if u == target:
        answer.append((path, len(path) - 1))
        continue
      for v in succ[u]:
        if v not in path:
          stack.append((v, path + (v,)))
    return answer

  def quotient_paths(fam, source, target):
    adj = {u: [] for u in fam["nodes"]}
    for index, (a, c, weight, original) in enumerate(fam["arcs"]):
      adj[a].append((c, weight, index))
    answer = []
    stack = [(source, (source,), (), 0)]
    while stack:
      u, path, used, cost = stack.pop()
      if u == target:
        answer.append((path, used, cost))
        continue
      for v, weight, index in adj[u]:
        if v not in path:
          stack.append((
              v, path + (v,), used + (index,), cost + weight))
    return answer

  def pair_cost(paths, quotient=False):
    best = None
    for i, left in enumerate(paths):
      lpath = left[0]
      lcost = left[2] if quotient else left[1]
      for right in paths[i + 1:]:
        rpath = right[0]
        rcost = right[2] if quotient else right[1]
        if set(lpath[1:-1]).isdisjoint(rpath[1:-1]):
          value = lcost + rcost
          best = value if best is None else min(best, value)
    return best

  def optimum_last_arcs(state):
    tree, dist, families, records, shortest = state
    answer = {}
    for h, fam in families.items():
      for c in tree.succ[h]:
        paths = quotient_paths(fam, h, c)
        pairs = []
        for i, left in enumerate(paths):
          for right in paths[i + 1:]:
            if set(left[0][1:-1]).isdisjoint(right[0][1:-1]):
              pairs.append((
                  left[2] + right[2],
                  fam["arcs"][left[1][-1]][3],
                  fam["arcs"][right[1][-1]][3]))
        if not pairs:
          answer[c] = (None, set(), {})
          continue
        optimum = min(item[0] for item in pairs)
        last = set()
        forced = {}
        for value, left, right in pairs:
          forced[left] = min(value, forced.get(left, 10 ** 9))
          forced[right] = min(value, forced.get(right, 10 ** 9))
          if value == optimum:
            last.add(left)
            last.add(right)
        answer[c] = (optimum, last, forced)
    return answer

  def global_forced_deadlines(state, optimum):
    tree, dist, families, records, shortest = state
    answer = {}
    for c, (value, last, forced) in optimum.items():
      h = tree.pred[c]
      for e, deadline in forced.items():
        answer[e] = deadline + 2 * dist[h]
    return answer

  checked_graphs = 0
  checked_families = 0
  checked_arcs = 0
  checked_pairs = 0
  root = 1

  def check_graph(succ, enumerate_pairs):
    nonlocal checked_graphs, checked_families, checked_arcs, checked_pairs
    state = quotient_state(succ, root)
    if state is None:
      return
    tree, dist, families, records, shortest = state
    checked_graphs += 1
    checked_families += len(families)
    checked_arcs += len(records)
    if not enumerate_pairs:
      return
    for h, fam in families.items():
      for c in tree.succ[h]:
        original = pair_cost(original_paths(succ, h, c))
        quotient = pair_cost(
            quotient_paths(fam, h, c), quotient=True)
        assert original == quotient, (
            "weighted quotient changed the optimum disjoint-path-pair cost",
            h, c, original, quotient, succ, fam)
        checked_pairs += 1

  n = exhaustive_n
  vertices = tuple(range(1, n + 1))
  all_arcs = [(u, v) for u in vertices for v in vertices if u != v]
  for mask in range(1 << len(all_arcs)):
    succ = {u: set() for u in vertices}
    for i, (u, v) in enumerate(all_arcs):
      if mask & (1 << i):
        succ[u].add(v)
    check_graph(succ, enumerate_pairs=True)

  for seed in range(random_seeds):
    rng = random.Random(0x6A09E667 + seed)
    n = 5 + seed % 2
    vertices = tuple(range(1, n + 1))
    succ = {u: set() for u in vertices}
    for u in vertices:
      for v in vertices:
        if u != v and rng.random() < 0.34:
          succ[u].add(v)
    check_graph(succ, enumerate_pairs=True)

  dormant_activations = 0
  dormant_without_own_record_event = 0
  dormant_stable_deadline = 0
  dormant_raised_deadline = 0
  first_dormant_witness = None
  first_raised_deadline_witness = None
  global_deadline_checks = 0
  global_deadline_decreases = 0
  global_deadline_admissions = 0
  global_deadline_drop_exceeds_source_depth_gain = 0
  max_global_deadline_drop = 0
  first_global_deadline_failure = None
  transition_checks = 0
  n = exhaustive_n
  vertices = tuple(range(1, n + 1))
  all_arcs = [(u, v) for u in vertices for v in vertices if u != v]
  for mask in range(1 << len(all_arcs)):
    succ = {u: set() for u in vertices}
    for i, (u, v) in enumerate(all_arcs):
      if mask & (1 << i):
        succ[u].add(v)
    before = quotient_state(succ, root)
    if before is None:
      continue
    before_optimum = optimum_last_arcs(before)
    before_global = global_forced_deadlines(before, before_optimum)
    for deleted in [(u, v) for u in vertices for v in succ[u]]:
      after_succ = {u: set(vs) for u, vs in succ.items()}
      after_succ[deleted[0]].remove(deleted[1])
      after = quotient_state(after_succ, root)
      if after is None:
        continue
      transition_checks += 1
      after_optimum = optimum_last_arcs(after)
      after_global = global_forced_deadlines(after, after_optimum)
      for e, new_deadline in after_global.items():
        if e == deleted:
          continue
        if e not in before_global:
          global_deadline_admissions += 1
          if first_global_deadline_failure is None:
            first_global_deadline_failure = (
                "admission", tuple(sorted(
                    edge for u in succ for edge in
                    ((u, v) for v in succ[u]))),
                deleted, e, new_deadline,
                before[3].get(e), after[3].get(e))
          continue
        global_deadline_checks += 1
        if new_deadline < before_global[e]:
          global_deadline_decreases += 1
          drop = before_global[e] - new_deadline
          old_h = before[3][e][0]
          new_h = after[3][e][0]
          depth_gain = after[0].level[new_h] - before[0].level[old_h]
          max_global_deadline_drop = max(max_global_deadline_drop, drop)
          if drop > depth_gain:
            global_deadline_drop_exceeds_source_depth_gain += 1
          if first_global_deadline_failure is None:
            first_global_deadline_failure = (
                "decrease", tuple(sorted(
                    edge for u in succ for edge in
                    ((u, v) for v in succ[u]))),
                deleted, e, before_global[e], new_deadline,
                before[3].get(e), after[3].get(e))
      for c, (new_value, new_last, new_forced) in after_optimum.items():
        if new_value is None or c not in before_optimum:
          continue
        old_value, old_last, old_forced = before_optimum[c]
        for e in new_last - old_last:
          if e == deleted:
            continue
          dormant_activations += 1
          unchanged = before[3].get(e) == after[3].get(e)
          if not unchanged:
            continue
          dormant_without_own_record_event += 1
          if old_forced[e] == new_value:
            dormant_stable_deadline += 1
          else:
            assert old_forced[e] < new_forced[e] == new_value, (
                "new optimum last arc had a nonmonotone forced deadline",
                deleted, c, e, old_forced[e], new_forced[e], new_value)
            dormant_raised_deadline += 1
            if first_raised_deadline_witness is None:
              first_raised_deadline_witness = (
                  tuple(sorted(
                      edge for u in succ for edge in
                      ((u, v) for v in succ[u]))),
                  deleted, c, e, old_value, new_value,
                  old_forced[e], new_forced[e], before[3][e])
          if first_dormant_witness is None:
            first_dormant_witness = (
                tuple(sorted(
                    edge for u in succ for edge in
                    ((u, v) for v in succ[u]))),
                deleted, c, e, old_value, new_value,
                before[3][e])

  for seed in range(random_seeds):
    rng = random.Random(0x3C6EF372 + seed)
    n = 5 + seed % 2
    vertices = tuple(range(1, n + 1))
    succ = {u: set() for u in vertices}
    for v in vertices[1:]:
      succ[rng.choice(vertices[:v - 1])].add(v)
    for u in vertices:
      for v in vertices:
        if u != v and v not in succ[u] and rng.random() < 0.32:
          succ[u].add(v)
    before = quotient_state(succ, root)
    before_optimum = optimum_last_arcs(before)
    before_global = global_forced_deadlines(before, before_optimum)
    for deleted in [(u, v) for u in vertices for v in succ[u]]:
      after_succ = {u: set(vs) for u, vs in succ.items()}
      after_succ[deleted[0]].remove(deleted[1])
      after = quotient_state(after_succ, root)
      if after is None:
        continue
      transition_checks += 1
      after_optimum = optimum_last_arcs(after)
      after_global = global_forced_deadlines(after, after_optimum)
      for e, new_deadline in after_global.items():
        if e == deleted:
          continue
        if e not in before_global:
          global_deadline_admissions += 1
          if first_global_deadline_failure is None:
            first_global_deadline_failure = (
                "admission", tuple(sorted(
                    edge for u in succ for edge in
                    ((u, v) for v in succ[u]))),
                deleted, e, new_deadline,
                before[3].get(e), after[3].get(e))
          continue
        global_deadline_checks += 1
        if new_deadline < before_global[e]:
          global_deadline_decreases += 1
          drop = before_global[e] - new_deadline
          old_h = before[3][e][0]
          new_h = after[3][e][0]
          depth_gain = after[0].level[new_h] - before[0].level[old_h]
          max_global_deadline_drop = max(max_global_deadline_drop, drop)
          if drop > depth_gain:
            global_deadline_drop_exceeds_source_depth_gain += 1
          if first_global_deadline_failure is None:
            first_global_deadline_failure = (
                "decrease", tuple(sorted(
                    edge for u in succ for edge in
                    ((u, v) for v in succ[u]))),
                deleted, e, before_global[e], new_deadline,
                before[3].get(e), after[3].get(e))
      for c, (new_value, new_last, new_forced) in after_optimum.items():
        if new_value is None or c not in before_optimum:
          continue
        old_value, old_last, old_forced = before_optimum[c]
        for e in new_last - old_last:
          if e == deleted:
            continue
          dormant_activations += 1
          if before[3].get(e) != after[3].get(e):
            continue
          dormant_without_own_record_event += 1
          if old_forced[e] == new_value:
            dormant_stable_deadline += 1
          else:
            assert old_forced[e] < new_forced[e] == new_value, (
                "new optimum last arc had a nonmonotone forced deadline",
                deleted, c, e, old_forced[e], new_forced[e], new_value)
            dormant_raised_deadline += 1
            if first_raised_deadline_witness is None:
              first_raised_deadline_witness = (
                  tuple(sorted(
                      edge for u in succ for edge in
                      ((u, v) for v in succ[u]))),
                  deleted, c, e, old_value, new_value,
                  old_forced[e], new_forced[e], before[3][e])

  deletion_states = 0
  deletion_record_changes = 0
  max_changes_per_arc = 0
  for seed in range(deletion_seeds):
    rng = random.Random(0xBB67AE85 + seed)
    n = 7 + seed % 3
    vertices = tuple(range(1, n + 1))
    succ = {u: set() for u in vertices}
    # A permanent root star keeps every vertex reachable while arbitrary
    # non-star arcs are deleted.  The star arcs themselves are deleted last.
    for v in vertices[1:]:
      succ[root].add(v)
    for u in vertices:
      for v in vertices[1:]:
        if u != v and v not in succ[u] and rng.random() < 0.42:
          succ[u].add(v)
    initial_arcs = {(u, v) for u in succ for v in succ[u]}
    order = list(initial_arcs)
    rng.shuffle(order)
    changes = {e: 0 for e in initial_arcs}
    previous = None
    old_tree = None
    for deleted in [None] + order:
      if deleted is not None:
        succ[deleted[0]].remove(deleted[1])
      state = quotient_state(succ, root)
      if state is None:
        # Once the root star is damaged, unreachable vertices never return.
        current = {}
        tree = None
      else:
        tree, dist, families, current, shortest = state
        if old_tree is not None:
          for v in current:
            if v[1] in old_tree.pred and v[1] in tree.pred:
              assert tree.level[v[1]] >= old_tree.level[v[1]], (
                  "dominator depth decreased under deletion", seed, v)
      if previous is not None:
        for e in initial_arcs:
          before = previous.get(e)
          after = current.get(e)
          if before != after:
            changes[e] += 1
            deletion_record_changes += 1
      previous = current
      old_tree = tree
      deletion_states += 1
    seed_max = max(changes.values(), default=0)
    max_changes_per_arc = max(max_changes_per_arc, seed_max)
    assert seed_max <= 6 * n + 2, (
        "one input arc accumulated superlinear migration records",
        seed, n, seed_max, changes)

  # A scalar deadline need not be monotone across a source migration.  Test
  # the weaker possibility actually needed by a persistent bucket schedule:
  # bounded positive lifetime variation, with every downward reset exposed by
  # an own-record change.  The latter is a theorem (an unchanged weighted
  # quotient only loses paths); the former is deliberately reported rather
  # than asserted while it is being stress-tested.
  variation_states = 0
  variation_comparisons = 0
  variation_drops = 0
  variation_drops_without_record_change = 0
  variation_rises_after_drop = 0
  variation_finite_admissions = 0
  max_positive_variation = 0
  max_positive_variation_arc = None
  max_positive_over_n = 0.0
  optimum_level_comparisons = 0
  optimum_level_drops = 0
  first_optimum_level_drop = None
  optimum_status_activations = 0
  optimum_status_deactivations = 0
  optimum_status_activations_without_record_change = 0
  optimum_status_deactivations_without_record_change = 0
  max_optimum_status_toggles = 0
  max_optimum_status_toggles_arc = None
  deadline_group_splits = 0
  deadline_group_merges = 0
  deadline_group_returns = 0
  first_deadline_group_return = None
  for seed in range(variation_seeds):
    rng = random.Random(0xA54FF53A + seed)
    n = variation_n_base + seed % 2
    vertices = tuple(range(1, n + 1))
    succ = {u: set() for u in vertices}
    # Keep one random arborescence to preserve reachability, and delete the
    # remaining random arcs.  Unlike a root star, this permits many idom moves.
    permanent = set()
    for v in vertices[1:]:
      e = (rng.choice(vertices[:v - 1]), v)
      permanent.add(e)
      succ[e[0]].add(e[1])
    for u in vertices:
      for v in vertices:
        if u != v and (u, v) not in permanent and rng.random() < 0.38:
          succ[u].add(v)
    initial_edges = tuple(
        sorted((u, v) for u in vertices for v in succ[u]))
    order = [(u, v) for u in vertices for v in succ[u]
             if (u, v) not in permanent]
    rng.shuffle(order)
    deletion_prefix = []
    previous_state = quotient_state(succ, root)
    previous_optimum = optimum_last_arcs(previous_state)
    previous_deadline = global_forced_deadlines(
        previous_state, previous_optimum)
    previous_levels = {
        c: value + 2 * previous_state[1][previous_state[0].pred[c]]
        for c, (value, last, forced) in previous_optimum.items()
        if value is not None}
    previous_last = {
        e for value, last, forced in previous_optimum.values()
        for e in last}
    status_toggles = {e: 0 for e in previous_state[3]}
    positive = {e: 0 for e in previous_state[3]}
    has_dropped = {e: False for e in previous_state[3]}
    relation_state = {}
    previous_by_target = {}
    for e in previous_deadline:
      previous_by_target.setdefault(e[1], []).append(e)
    for incoming in previous_by_target.values():
      for i, left in enumerate(incoming):
        for right in incoming[i + 1:]:
          pair = tuple(sorted((left, right)))
          relation_state[pair] = (
              previous_deadline[left] == previous_deadline[right], False,
              ((None, previous_deadline[left],
                previous_deadline[right]),))
    variation_states += 1
    for deleted in order:
      succ[deleted[0]].remove(deleted[1])
      state = quotient_state(succ, root)
      optimum = optimum_last_arcs(state)
      deadline = global_forced_deadlines(state, optimum)
      levels = {
          c: value + 2 * state[1][state[0].pred[c]]
          for c, (value, last, forced) in optimum.items()
          if value is not None}
      last = {
          e for value, last_set, forced in optimum.values()
          for e in last_set}
      variation_states += 1
      for c, value in levels.items():
        if c not in previous_levels:
          continue
        optimum_level_comparisons += 1
        if value < previous_levels[c]:
          optimum_level_drops += 1
          if first_optimum_level_drop is None:
            first_optimum_level_drop = (
                seed, initial_edges, tuple(deletion_prefix + [deleted]),
                c, previous_levels[c], value,
                previous_state[0].pred[c], state[0].pred[c])
      for e in set(previous_last) | set(last):
        if e == deleted or (e in previous_last) == (e in last):
          continue
        status_toggles[e] = status_toggles.get(e, 0) + 1
        if e in last:
          optimum_status_activations += 1
          if previous_state[3].get(e) == state[3].get(e):
            optimum_status_activations_without_record_change += 1
        else:
          optimum_status_deactivations += 1
          if previous_state[3].get(e) == state[3].get(e):
            optimum_status_deactivations_without_record_change += 1
      for e, value in deadline.items():
        if e == deleted:
          continue
        if e not in previous_deadline:
          variation_finite_admissions += 1
          continue
        old_value = previous_deadline[e]
        variation_comparisons += 1
        if value < old_value:
          variation_drops += 1
          has_dropped[e] = True
          if previous_state[3].get(e) == state[3].get(e):
            variation_drops_without_record_change += 1
        elif value > old_value:
          positive[e] = positive.get(e, 0) + value - old_value
          if has_dropped.get(e, False):
            variation_rises_after_drop += 1
          if positive[e] > max_positive_variation:
            max_positive_variation = positive[e]
            max_positive_variation_arc = (
                seed, e, positive[e], old_value, value,
                previous_state[3].get(e), state[3].get(e))
            max_positive_over_n = positive[e] / n
      next_relation_state = {}
      current_by_target = {}
      for e in deadline:
        current_by_target.setdefault(e[1], []).append(e)
      for incoming in current_by_target.values():
        for i, left in enumerate(incoming):
          for right in incoming[i + 1:]:
            pair = tuple(sorted((left, right)))
            equal = deadline[left] == deadline[right]
            unchanged = (
                left in previous_deadline
                and right in previous_deadline
                and previous_state[3].get(left) == state[3].get(left)
                and previous_state[3].get(right) == state[3].get(right))
            if unchanged and pair in relation_state:
              old_equal, saw_split, history = relation_state[pair]
              if old_equal and not equal:
                deadline_group_splits += 1
                saw_split = True
              elif not old_equal and equal:
                deadline_group_merges += 1
                if saw_split:
                  deadline_group_returns += 1
                  if first_deadline_group_return is None:
                    first_deadline_group_return = (
                        seed, initial_edges,
                        tuple(deletion_prefix + [deleted]), pair,
                        history + ((deleted, deadline[left],
                                    deadline[right]),),
                        previous_state[3].get(left),
                        previous_state[3].get(right))
              next_relation_state[pair] = (
                  equal, saw_split,
                  history + ((deleted, deadline[left], deadline[right]),))
            else:
              next_relation_state[pair] = (
                  equal, False,
                  ((deleted, deadline[left], deadline[right]),))
      relation_state = next_relation_state
      deletion_prefix.append(deleted)
      previous_state = state
      previous_optimum = optimum
      previous_deadline = deadline
      previous_levels = levels
      previous_last = last
    seed_max_status = max(status_toggles.values(), default=0)
    if seed_max_status > max_optimum_status_toggles:
      max_optimum_status_toggles = seed_max_status
      max_optimum_status_toggles_arc = (
          seed, n,
          max(status_toggles, key=status_toggles.get),
          seed_max_status, initial_edges, tuple(order))

  assert variation_drops_without_record_change == 0, (
      "a forced deadline decreased in an unchanged quotient record",
      variation_drops_without_record_change)

  # Equality of scalar forced deadlines is not a persistent group name.
  # These two records stay fixed while their relation is equal, split, equal.
  return_edges = (
      (1, 2), (1, 3), (2, 3), (2, 4), (2, 7),
      (3, 2), (3, 4), (3, 5), (3, 6), (4, 5),
      (4, 7), (5, 4), (5, 6), (6, 7), (7, 3))
  return_succ = {v: set() for v in range(1, 8)}
  for u, v in return_edges:
    return_succ[u].add(v)
  return_pair = ((2, 7), (4, 7))
  return_deletions = ((3, 2), (3, 4), (3, 6))
  return_trace = []
  return_records = []
  for deleted in (None,) + return_deletions:
    if deleted is not None:
      return_succ[deleted[0]].remove(deleted[1])
    state = quotient_state(return_succ, root)
    assert state[0].pred[7] == 1
    deadline = global_forced_deadlines(state, optimum_last_arcs(state))
    return_trace.append(tuple(deadline[e] for e in return_pair))
    return_records.append(tuple(state[3][e] for e in return_pair))
  assert tuple(return_trace) == ((5, 5), (5, 5), (5, 6), (6, 6))
  assert all(records == (
      (1, 2, 0, 1, 2), (1, 4, 1, 2, 2))
      for records in return_records)

  detour_length = 8
  detour_vertices = tuple(range(6, 6 + detour_length - 1))
  detour_succ = {u: set() for u in range(1, 6 + detour_length - 1)}
  detour_edges = {
      (1, 2), (2, 3), (3, 5), (2, 4), (4, 5),
      (1, detour_vertices[0])}
  for left, right in zip(detour_vertices, detour_vertices[1:]):
    detour_edges.add((left, right))
  detour_edges.add((detour_vertices[-1], 5))
  for u, v in detour_edges:
    detour_succ[u].add(v)
  detour_before = quotient_state(detour_succ, 1)
  detour_before_optimum = optimum_last_arcs(detour_before)
  detour_before_global = global_forced_deadlines(
      detour_before, detour_before_optimum)
  detour_after_succ = {
      u: {v for v in detour_succ[u] if v <= 5}
      for u in range(1, 6)}
  detour_after = quotient_state(detour_after_succ, 1)
  detour_after_optimum = optimum_last_arcs(detour_after)
  detour_after_global = global_forced_deadlines(
      detour_after, detour_after_optimum)
  detour_last_arc = (3, 5)
  assert detour_before[0].pred[5] == 1
  assert detour_after[0].pred[5] == 2
  detour_deadline_drop = (
      detour_before_global[detour_last_arc]
      - detour_after_global[detour_last_arc])
  detour_source_depth_gain = (
      detour_after[0].level[2] - detour_before[0].level[1])
  assert detour_deadline_drop == detour_length - 3
  assert detour_source_depth_gain == 1

  # Reusing one detour chain at successive dominator sources defeats the
  # weaker bounded-variation hope as well.  Source h_i has its own entry into
  # either the start or the end of the shared detour, and deleting that entry
  # makes h_{i+1} the next immediate dominator.  The global forced deadline
  # therefore alternates by Theta(L) for Theta(k) source moves.  P parallel
  # last-arc branches share the same phenomenon, making the sum of positive
  # scalar-deadline increments Theta(PkL) on a Theta(P+k+L)-vertex sparse
  # graph.
  alternating_k = 8
  alternating_l = 8
  alternating_p = 8
  alternating_h = tuple(range(1, alternating_k + 2))
  alternating_x = tuple(range(
      alternating_k + 2,
      alternating_k + 2 + alternating_p))
  alternating_v = alternating_k + 2 + alternating_p
  alternating_z = tuple(range(
      alternating_v + 1,
      alternating_v + 1 + alternating_l + 1))
  alternating_vertices = (
      alternating_h + alternating_x + (alternating_v,) + alternating_z)
  alternating_succ = {u: set() for u in alternating_vertices}
  for left, right in zip(alternating_h, alternating_h[1:]):
    alternating_succ[left].add(right)
  for x in alternating_x:
    alternating_succ[alternating_h[-1]].add(x)
    alternating_succ[x].add(alternating_v)
  for left, right in zip(alternating_z, alternating_z[1:]):
    alternating_succ[left].add(right)
  alternating_succ[alternating_z[-1]].add(alternating_v)
  alternating_entries = []
  # The final h_k entry keeps the whole detour reachable, but its state is not
  # measured: at h_k the P branches are already mutually disjoint, whereas
  # every earlier source sees them behind the shared chain.
  for i, h in enumerate(alternating_h):
    z = alternating_z[0 if i % 2 == 0 else -1]
    alternating_succ[h].add(z)
    alternating_entries.append((h, z))
  alternating_last_arcs = tuple(
      (x, alternating_v) for x in alternating_x)
  alternating_values = {e: [] for e in alternating_last_arcs}
  measured_alternating_entries = alternating_entries[:-1]
  for i, entry in enumerate(measured_alternating_entries):
    state = quotient_state(alternating_succ, root)
    assert state[0].pred[alternating_v] == alternating_h[i], (
        "alternating detour did not advance its dominator source", i,
        state[0].pred[alternating_v])
    deadline = global_forced_deadlines(state, optimum_last_arcs(state))
    p_i = 0 if i % 2 == 0 else alternating_l
    expected = alternating_k + alternating_l + i - p_i + 4
    for e in alternating_last_arcs:
      value = deadline[e]
      assert value == expected, (
          "alternating detour deadline formula failed",
          i, e, value, expected)
      alternating_values[e].append(value)
    if i + 1 < len(measured_alternating_entries):
      alternating_succ[entry[0]].remove(entry[1])
  alternating_per_arc_positive = sum(
      max(0, right - left)
      for left, right in zip(
          alternating_values[alternating_last_arcs[0]],
          alternating_values[alternating_last_arcs[0]][1:]))
  expected_alternating_positive = (
      ((alternating_k - 1) // 2) * (alternating_l + 1))
  assert alternating_per_arc_positive == expected_alternating_positive
  alternating_total_positive = sum(
      sum(max(0, right - left)
          for left, right in zip(values, values[1:]))
      for values in alternating_values.values())
  assert alternating_total_positive == (
      alternating_p * expected_alternating_positive)

  print("global residual migration probe:")
  print(f"  {checked_graphs} reachable exhaustive/random graphs")
  print(f"  {checked_families} current dominator families")
  print(f"  {checked_arcs} source-independent reduced-cost arc checks")
  print(f"  {checked_pairs} exact weighted quotient/original path-pair checks")
  print(f"  {transition_checks} exact one-edge deletion transitions")
  print(f"  {dormant_activations} newly optimum surviving last-arc states")
  print(f"  {dormant_without_own_record_event} became optimum without their "
        "own source/anchor/rho/distance record changing")
  print(f"    stable old forced deadline: {dormant_stable_deadline}; "
        f"raised forced deadline: {dormant_raised_deadline}")
  if first_dormant_witness is not None:
    print(f"    first dormant witness: {first_dormant_witness}")
  if first_raised_deadline_witness is not None:
    print(f"    first raised-deadline witness: "
          f"{first_raised_deadline_witness}")
  print(f"  {global_deadline_checks} surviving global forced-deadline "
        "comparisons")
  print(f"    decreases: {global_deadline_decreases}; "
        f"new finite admissions: {global_deadline_admissions}")
  print(f"    maximum decrease: {max_global_deadline_drop}; "
        f"decreases larger than source-depth gain: "
        f"{global_deadline_drop_exceeds_source_depth_gain}")
  if first_global_deadline_failure is not None:
    print(f"    first global-deadline failure: "
          f"{first_global_deadline_failure}")
  print(f"  {deletion_states} random deletion states")
  print(f"  {deletion_record_changes} source/anchor/rho/distance record changes")
  print(f"  maximum observed record changes for one input arc: "
        f"{max_changes_per_arc}")
  print(f"  {variation_states} whole-sequence deadline-variation states")
  print(f"    comparisons: {variation_comparisons}; drops: {variation_drops}; "
        f"finite admissions: {variation_finite_admissions}")
  print(f"    drops without an own-record change: "
        f"{variation_drops_without_record_change}; "
        f"rises after an earlier drop: {variation_rises_after_drop}")
  print(f"    maximum positive variation for one arc: "
        f"{max_positive_variation} ({max_positive_over_n:.3f} n)")
  if max_positive_variation_arc is not None:
    print(f"    maximum-variation witness: {max_positive_variation_arc}")
  print(f"    global optimum-level comparisons: "
        f"{optimum_level_comparisons}; drops: {optimum_level_drops}")
  if first_optimum_level_drop is not None:
    print(f"    first optimum-level drop: {first_optimum_level_drop}")
  print(f"    optimum-status activations: {optimum_status_activations}; "
        f"deactivations: {optimum_status_deactivations}")
  print(f"      without own-record change: "
        f"{optimum_status_activations_without_record_change} activations, "
        f"{optimum_status_deactivations_without_record_change} "
        "deactivations")
  print(f"    maximum optimum-status toggles for one arc: "
        f"{max_optimum_status_toggles}")
  if max_optimum_status_toggles_arc is not None:
    print(f"      maximum-toggle witness: "
          f"{max_optimum_status_toggles_arc}")
  print(f"    equal-deadline group splits: {deadline_group_splits}; "
        f"merges: {deadline_group_merges}; returns after a split: "
        f"{deadline_group_returns}")
  if first_deadline_group_return is not None:
    print(f"    first equal-deadline return: {first_deadline_group_return}")
  print(f"    fixed unchanged-record equality trace: "
        f"{tuple(return_trace)}")
  print(f"  long-detour migration: forced global deadline drops by "
        f"{detour_deadline_drop} while source depth rises by "
        f"{detour_source_depth_gain}")
  print(f"  alternating shared detour: each of {alternating_p} arcs has "
        f"{alternating_per_arc_positive} positive deadline variation")
  print(f"    aggregate variation: {alternating_total_positive}; "
        f"{alternating_k - 1} measured source moves")
  print("    general aggregate: "
        "P floor((k-1)/2)(L+1)=Theta(PkL) on "
        "n=P+k+L+3 vertices and m=Theta(n)")
  print("  identity: rho(u,c)=1+d_s(u)-d_s(c), independent of the "
        "current idom(c) family and child-region anchor")

def verify_optimum_status_migration_amplification(
    scales=(2, 3, 4, 6, 8, 12, 24)):
  """Refute a per-arc O(n) optimum-status account, but retain mn groups.

  At source h_i a main path is the unique shortest rail.  Two longer rails
  A and B have L direct entries from h_i.  Deleting those entries in the
  order A_L,B_L,A_{L-1},B_{L-1},... alternates whether the fixed last arc of
  A belongs to an optimum pair.  A long bypass keeps h_i as the immediate
  dominator until its final deletion, which exposes the fresh entries of
  h_{i+1} and resets the alternation.  The same two rails feed Q targets.

  With K=L=Q=t, one fixed last arc toggles 2t^2 times.  The graph has
  Theta(t) vertices and Theta(t^2) arcs, while the targetwise causal-group
  transitions are 2t^3=Theta(mn).  Thus O(n) states per original arc is
  false; the still-plausible tight unit is one group per deletion and head.
  """
  def build(k, length, targets):
    at = 1
    hs = tuple(range(at, at + k + 1)); at += k + 1
    rail_last = k + length + 1
    aa = tuple(range(at, at + rail_last + 1))
    at += rail_last + 1
    bb = tuple(range(at, at + rail_last + 1))
    at += rail_last + 1
    bypass_last = 3 * (k + length) + 5
    rr = tuple(range(at, at + bypass_last + 1))
    at += bypass_last + 1
    x = at; at += 1
    vs = tuple(range(at, at + targets)); at += targets

    edges = set()
    edges.update(zip(hs, hs[1:]))
    edges.update(zip(aa, aa[1:]))
    edges.update(zip(bb, bb[1:]))
    edges.update(zip(rr, rr[1:]))
    for i, h in enumerate(hs):
      for p in range(i + 1, i + length + 1):
        edges.add((h, aa[p]))
        edges.add((h, bb[p]))
      edges.add((h, rr[0]))
    edges.add((hs[-1], x))
    for v in vs:
      edges.add((x, v))
      edges.add((aa[-1], v))
      edges.add((bb[-1], v))
      edges.add((rr[-1], v))
    return at - 1, hs, aa, bb, rr, x, vs, edges

  def make_succ(n, live):
    succ = {v: set() for v in range(1, n + 1)}
    for u, v in live:
      succ[u].add(v)
    return succ

  def pair_cost(n, live, source, target, forced=None):
    """Exact two-unit node-split min-cost flow, optionally using one arc."""
    bonus = 8 * n + 1
    residual = [[] for _ in range(2 * n)]

    def vin(v):
      return 2 * (v - 1)

    def vout(v):
      return vin(v) + 1

    def add_arc(u, v, capacity, cost):
      forward = [v, capacity, cost, len(residual[v])]
      reverse = [u, 0, -cost, len(residual[u])]
      residual[u].append(forward)
      residual[v].append(reverse)
      return len(residual[u]) - 1

    for v in range(1, n + 1):
      add_arc(
          vin(v), vout(v),
          2 if v in (source, target) else 1, 0)
    forced_ref = None
    for u, v in live:
      slot = add_arc(
          vout(u), vin(v), 1,
          1 - bonus if forced == (u, v) else 1)
      if forced == (u, v):
        forced_ref = (vout(u), slot)
    if forced is not None:
      assert forced_ref is not None

    total = 0
    start, finish = vout(source), vin(target)
    inf = 10 ** 9
    for _ in range(2):
      dist = [inf] * len(residual)
      parent = [None] * len(residual)
      dist[start] = 0
      for _ in range(len(residual) - 1):
        changed = False
        for u, arcs in enumerate(residual):
          if dist[u] == inf:
            continue
          for slot, arc in enumerate(arcs):
            v, capacity, cost, _ = arc
            if capacity and dist[u] + cost < dist[v]:
              dist[v] = dist[u] + cost
              parent[v] = (u, slot)
              changed = True
        if not changed:
          break
      if dist[finish] == inf:
        return None
      total += dist[finish]
      v = finish
      while v != start:
        u, slot = parent[v]
        arc = residual[u][slot]
        reverse_slot = arc[3]
        arc[1] -= 1
        residual[v][reverse_slot][1] += 1
        v = u

    if forced is not None:
      forced_u, forced_slot = forced_ref
      if residual[forced_u][forced_slot][1]:
        return None
      total += bonus
    return total

  rows = []
  for scale in scales:
    k = length = targets = scale
    n, hs, aa, bb, rr, x, vs, live = build(
        k, length, targets)
    m = len(live)
    per_arc_toggles = 0
    group_transitions = 0
    audit = scale <= 4
    if audit:
      previous_status = None

    for i in range(k):
      succ = make_succ(n, live)
      tree = dominators.tarjan_doms(hs[0], succ)
      assert all(tree.pred[v] == hs[i] for v in vs), (
          "status amplifier source changed before its block",
          scale, i, tuple(tree.pred[v] for v in vs))

      if audit:
        optimum = pair_cost(n, live, hs[i], vs[0])
        forced = pair_cost(
            n, live, hs[i], vs[0], (aa[-1], vs[0]))
        status = forced == optimum
        assert status
        if previous_status is not None:
          assert previous_status
        previous_status = status

      for p in range(i + length, i, -1):
        live.remove((hs[i], aa[p]))
        if audit:
          optimum = pair_cost(n, live, hs[i], vs[0])
          forced = pair_cost(
              n, live, hs[i], vs[0], (aa[-1], vs[0]))
          status = forced == optimum
          assert previous_status and not status, (
              "A-entry deletion did not remove the A last arc from the "
              "optimum", scale, i, p, optimum, forced)
          previous_status = status
        per_arc_toggles += 1
        group_transitions += targets

        live.remove((hs[i], bb[p]))
        expected_return = p > i + 1
        if audit:
          optimum = pair_cost(n, live, hs[i], vs[0])
          forced = pair_cost(
              n, live, hs[i], vs[0], (aa[-1], vs[0]))
          status = forced == optimum
          assert status == expected_return, (
              "B-entry deletion had the wrong optimum-status return",
              scale, i, p, optimum, forced, status)
          previous_status = status
        if expected_return:
          per_arc_toggles += 1
          group_transitions += targets

      # The long bypass is deliberately nonoptimal, but it keeps a route
      # avoiding h_{i+1}.  Its deletion advances the source and exposes the
      # next block's tied A/B entries, producing the final return.
      succ = make_succ(n, live)
      tree = dominators.tarjan_doms(hs[0], succ)
      assert all(tree.pred[v] == hs[i] for v in vs)
      live.remove((hs[i], rr[0]))
      succ = make_succ(n, live)
      tree = dominators.tarjan_doms(hs[0], succ)
      assert all(tree.pred[v] == hs[i + 1] for v in vs), (
          "status amplifier failed to migrate its source",
          scale, i, tuple(tree.pred[v] for v in vs))
      if audit:
        optimum = pair_cost(n, live, hs[i + 1], vs[0])
        forced = pair_cost(
            n, live, hs[i + 1], vs[0], (aa[-1], vs[0]))
        status = forced == optimum
        assert not previous_status and status, (
            "source migration did not reset optimum status",
            scale, i, optimum, forced)
        previous_status = status
      per_arc_toggles += 1
      group_transitions += targets

    expected_per_arc = 2 * k * length
    expected_groups = targets * expected_per_arc
    assert per_arc_toggles == expected_per_arc
    assert group_transitions == expected_groups
    rows.append((
        scale, n, m, per_arc_toggles, group_transitions, m * n,
        per_arc_toggles / n, group_transitions / (m * n)))

  print("optimum-status source-migration amplifier:")
  print("  t   n    m    toggles/arc   target-groups   mn"
        "   toggles/n   groups/mn")
  for row in rows:
    print(" ", row)
  print("  closed forms: one fixed last arc toggles 2KL times; "
        "Q targetwise causal groups toggle 2KLQ times")
  print("  balanced consequence: per-arc O(n) multiplicity is false, "
        "whereas the semantic group count is Theta(mn)")

def verify_noncoloop_product_locality(exhaustive_n=4,
                                      random_seeds=800):
  """Check the head-local effect of deleting a noncoloop last arc.

  For every rank-two head, enumerate the minimum-cost last-pair bases.
  If a deleted arc e entering b is omitted by some optimum basis at b,
  the shortest-product theorem predicts a stronger fact than label
  stability: every optimum basis at every other head survives, and at b
  the only lost bases are the pairs containing e.

  The proof is the product sandwich.  Combine an arbitrary optimum basis
  at the queried head with an optimum basis at b that omits e.  The
  resulting headwise shortest product omits e altogether and hence remains
  a preserver after the deletion.
  """
  from itertools import combinations

  INF = 10 ** 9
  root = 0

  def pair_cost(n, edges, live, target, forced=None):
    allowed = live
    if forced is not None:
      keep = set(forced)
      for index, (_, head) in enumerate(edges):
        if head == target and index not in keep:
          allowed &= ~(1 << index)

    residual = [[] for _ in range(n)]

    def add_arc(u, v, cost):
      forward = [v, 1, cost, len(residual[v])]
      reverse = [u, 0, -cost, len(residual[u])]
      residual[u].append(forward)
      residual[v].append(reverse)

    for index, (u, v) in enumerate(edges):
      if allowed & (1 << index):
        add_arc(u, v, 1)

    total = 0
    for _ in range(2):
      dist = [INF] * n
      parent = [None] * n
      dist[root] = 0
      for _ in range(n - 1):
        changed = False
        for u in range(n):
          if dist[u] == INF:
            continue
          for slot, arc in enumerate(residual[u]):
            v, capacity, cost, _reverse = arc
            if capacity and dist[u] + cost < dist[v]:
              dist[v] = dist[u] + cost
              parent[v] = (u, slot)
              changed = True
        if not changed:
          break
      if dist[target] == INF:
        return INF
      total += dist[target]
      v = target
      while v != root:
        u, slot = parent[v]
        arc = residual[u][slot]
        reverse_slot = arc[3]
        arc[1] = 0
        residual[v][reverse_slot][1] = 1
        v = u
    return total

  def basis_family(n, edges, live, target):
    optimum = pair_cost(n, edges, live, target)
    if optimum == INF:
      return optimum, frozenset()
    incoming = [
        index for index, (_, head) in enumerate(edges)
        if head == target and live & (1 << index)
    ]
    bases = frozenset(
        frozenset(pair)
        for pair in combinations(incoming, 2)
        if pair_cost(n, edges, live, target, forced=pair) == optimum
    )
    return optimum, bases

  graph_checks = transition_checks = head_checks = basis_checks = 0

  def check_graph(n, edges):
    nonlocal graph_checks, transition_checks, head_checks, basis_checks
    full = (1 << len(edges)) - 1
    before = {
        target: basis_family(n, edges, full, target)
        for target in range(1, n)
    }
    if any(not bases for _value, bases in before.values()):
      return
    graph_checks += 1
    for dead, (_tail, deleted_head) in enumerate(edges):
      deleted_basis_family = before[deleted_head][1]
      if not any(dead not in basis for basis in deleted_basis_family):
        continue
      transition_checks += 1
      after_mask = full ^ (1 << dead)
      for target in range(1, n):
        after_value, after_bases = basis_family(
            n, edges, after_mask, target)
        before_value, before_bases = before[target]
        expected = (
            frozenset(basis for basis in before_bases if dead not in basis)
            if target == deleted_head else before_bases
        )
        head_checks += 1
        basis_checks += len(expected)
        assert after_value == before_value and after_bases == expected, (
            "noncoloop deletion changed a remote optimum basis family",
            n, tuple(edges), dead, deleted_head, target,
            before_value, after_value,
            tuple(sorted(map(tuple, before_bases))),
            tuple(sorted(map(tuple, after_bases))),
            tuple(sorted(map(tuple, expected))))

  n = exhaustive_n
  all_edges = tuple(
      (u, v) for u in range(n) for v in range(1, n) if u != v)
  for mask in range(1 << len(all_edges)):
    edges = tuple(
        edge for index, edge in enumerate(all_edges)
        if mask & (1 << index)
    )
    check_graph(n, edges)

  for seed in range(random_seeds):
    rng = random.Random(0xA12F910D + seed)
    n = 5 + seed % 2
    edges = []
    for v in range(1, n):
      tails = [u for u in range(n) if u != v]
      rng.shuffle(tails)
      indegree = min(len(tails), 2 + rng.randrange(max(1, len(tails) - 1)))
      edges.extend((u, v) for u in tails[:indegree])
    check_graph(n, tuple(edges))

  assert graph_checks and transition_checks and head_checks and basis_checks
  print("noncoloop shortest-product locality:")
  print(f"  {graph_checks} finite rank-two graphs; "
        f"{transition_checks} noncoloop deletions")
  print(f"  {head_checks} head-family comparisons; "
        f"{basis_checks} surviving optimum bases")
  print("  only bases containing the deleted arc disappeared, and only "
        "at its own head")


def verify_old_family_contraction_projection(exhaustive_n=4,
                                             random_seeds=600):
  """Check contraction invariance of all prescribed last-pair values.

  Let D be the pre-deletion dominator tree and D' the post-deletion tree.
  Build the weighted family quotients of the post-deletion graph once with
  the old child partition D and once with the new partition D'.  If an old
  child c of h remains a child of h in D', compare the minimum linkage cost
  for every prescribed pair of original input last arcs.  Projection and
  lifting predict equality, including infeasibility.  Thus contraction
  preserves the complete rank-two valuated last-pair object, rather than
  merely the currently selected optimum product.
  """
  from itertools import combinations

  INF = 10 ** 9
  root = 1

  def distances(succ):
    answer = {root: 0}
    queue = [root]
    for u in queue:
      for v in succ[u]:
        if v not in answer:
          answer[v] = answer[u] + 1
          queue.append(v)
    return answer

  def anchor(tree, h, u):
    if u == h:
      return h
    a = u
    while tree.pred[a] != h:
      a = tree.pred[a]
    return a

  def families_for_partition(succ, tree):
    dist = distances(succ)
    answer = {}
    for h in tree.pred:
      children = set(tree.succ[h])
      if not children:
        continue
      fam = answer[h] = {
          "nodes": {h} | children,
          "arcs": [],
      }
      for c in children:
        for u in succ:
          if c not in succ[u]:
            continue
          a = anchor(tree, h, u)
          weight = dist[u] - dist[a] + 1
          assert weight >= 0
          fam["arcs"].append((a, c, weight, (u, c)))
    return answer

  def quotient_paths(fam, source, target):
    adj = {u: [] for u in fam["nodes"]}
    for a, c, weight, original in fam["arcs"]:
      adj[a].append((c, weight, original))
    answer = []
    stack = [(source, (source,), 0, None)]
    while stack:
      u, path, cost, last = stack.pop()
      if u == target:
        answer.append((path, cost, last))
        continue
      for v, weight, original in adj[u]:
        if v in path:
          continue
        stack.append((v, path + (v,), cost + weight, original))
    return answer

  def optimum_last_pairs(fam, source, target):
    values = constrained_last_pair_values(fam, source, target)
    if not values:
      return None, set()
    optimum = min(values.values())
    return optimum, {basis for basis, value in values.items()
                     if value == optimum}

  def constrained_last_pair_values(fam, source, target):
    """Minimum quotient cost for every prescribed pair of input last arcs."""
    paths = quotient_paths(fam, source, target)
    values = {}
    for left, right in combinations(paths, 2):
      if not set(left[0][1:-1]).isdisjoint(right[0][1:-1]):
        continue
      value = left[1] + right[1]
      basis = frozenset((left[2], right[2]))
      if len(basis) != 2:
        continue
      values[basis] = min(values.get(basis, INF), value)
    return values

  graph_checks = transition_checks = retained_heads = basis_checks = 0
  strict_expansions = added_bases = 0
  first_expansion = None
  constrained_pair_checks = 0

  def check_graph(succ):
    nonlocal graph_checks, transition_checks, retained_heads, basis_checks
    nonlocal strict_expansions, added_bases, first_expansion
    nonlocal constrained_pair_checks
    if len(distances(succ)) != len(succ):
      return
    old_tree = dominators.tarjan_doms(root, succ)
    graph_checks += 1
    for dead in tuple((u, v) for u in succ for v in succ[u]):
      after = {u: set(vs) for u, vs in succ.items()}
      after[dead[0]].remove(dead[1])
      if len(distances(after)) != len(after):
        continue
      new_tree = dominators.tarjan_doms(root, after)
      if all(old_tree.pred[v] == new_tree.pred[v]
             for v in old_tree.pred if v != root):
        continue
      transition_checks += 1
      old_families = families_for_partition(after, old_tree)
      new_families = families_for_partition(after, new_tree)
      for h, old_fam in old_families.items():
        new_fam = new_families.get(h)
        if new_fam is None:
          continue
        for c in old_tree.succ[h]:
          if new_tree.pred.get(c) != h:
            continue
          old_value, old_bases = optimum_last_pairs(old_fam, h, c)
          new_value, new_bases = optimum_last_pairs(new_fam, h, c)
          if old_value is None:
            continue
          old_pair_values = constrained_last_pair_values(old_fam, h, c)
          new_pair_values = constrained_last_pair_values(new_fam, h, c)
          assert old_pair_values == new_pair_values, (
              "a constrained original-last-arc pair valuation changed "
              "across old-family contraction",
              tuple(sorted((u, v) for u in succ for v in succ[u])),
              dead, h, c,
              tuple(sorted((tuple(sorted(basis)), value)
                           for basis, value in old_pair_values.items())),
              tuple(sorted((tuple(sorted(basis)), value)
                           for basis, value in new_pair_values.items())),
              tuple(old_tree.pred.get(v) for v in sorted(old_tree.pred)),
              tuple(new_tree.pred.get(v) for v in sorted(new_tree.pred)))
          constrained_pair_checks += len(old_pair_values)
          retained_heads += 1
          basis_checks += len(old_bases)
          assert old_value == new_value and old_bases <= new_bases, (
              "an optimum old-family last-pair basis did not project "
              "across contraction",
              tuple(sorted((u, v) for u in succ for v in succ[u])),
              dead, h, c, old_value, new_value,
              tuple(sorted(map(tuple, old_bases))),
              tuple(sorted(map(tuple, new_bases))),
              tuple(old_tree.pred.get(v) for v in sorted(old_tree.pred)),
              tuple(new_tree.pred.get(v) for v in sorted(new_tree.pred)))
          if old_bases < new_bases:
            strict_expansions += 1
            added_bases += len(new_bases - old_bases)
            if first_expansion is None:
              first_expansion = (
                  tuple(sorted((u, v) for u in succ for v in succ[u])),
                  dead, h, c,
                  tuple(sorted(map(tuple, old_bases))),
                  tuple(sorted(map(tuple, new_bases))),
                  tuple(old_tree.pred.get(v)
                        for v in sorted(old_tree.pred)),
                  tuple(new_tree.pred.get(v)
                        for v in sorted(new_tree.pred)))

  n = exhaustive_n
  vertices = tuple(range(1, n + 1))
  all_arcs = tuple(
      (u, v) for u in vertices for v in vertices if u != v)
  for mask in range(1 << len(all_arcs)):
    succ = {u: set() for u in vertices}
    for index, (u, v) in enumerate(all_arcs):
      if mask & (1 << index):
        succ[u].add(v)
    check_graph(succ)

  for seed in range(random_seeds):
    rng = random.Random(0x8EBC6AF1 + seed)
    n = 5 + seed % 2
    vertices = tuple(range(1, n + 1))
    succ = {u: set() for u in vertices}
    for offset, v in enumerate(vertices[1:], start=1):
      succ[vertices[rng.randrange(offset)]].add(v)
    for u in vertices:
      for v in vertices:
        if u != v and v not in succ[u] and rng.random() < 0.38:
          succ[u].add(v)
    check_graph(succ)

  assert transition_checks and retained_heads and basis_checks
  print("old-family contraction projection:")
  print(f"  {graph_checks} reachable graphs; {transition_checks} "
        "dominator-changing deletion transitions")
  print(f"  {retained_heads} retained heads; {basis_checks} optimum "
        "old-partition last-pair bases")
  print(f"  {constrained_pair_checks} prescribed original-last-pair "
        "valuations were exactly invariant")
  print(f"  {strict_expansions} retained-head basis-family expansions; "
        f"{added_bases} newly optimum bases")
  if first_expansion is not None:
    print("  first strict expansion:", first_expansion)
  print("  every selected optimum basis remained optimum after contraction")
  print("  stronger boundary: every enumerated dormant constrained pair "
        "kept the same exact value")

def verify_local_fallback(ps=(1, 2, 3, 4)):
  """Oracle-check the component-local constructor without changing default.

  The candidate decomposes only the flat low-high constraint graph.  Support
  relations never cross its weak components, so independently valid orders
  concatenate to a valid family order.  A half-eager stall may therefore
  retry its own component eagerly without discarding balanced placements in
  unrelated components.
  """
  rows = []
  old = _LH["localcomp"]
  _LH["localcomp"] = True
  try:
    for p in ps:
      r = 8 * p + 32
      s = p * r
      keys = ("cvlhcap", "cvlhgov", "cvlhstall", "cvlhparts")
      _CV_STATS["cvlhpartmx"] = 0
      before = {k: _CV_STATS[k] for k in keys}
      replay("selfdomcv", 1, gen_shared_turnstile_stall(p, r, s),
             check_every=64)
      delta = {k: _CV_STATS[k] - before[k] for k in keys}
      nmax = _LH["nmax"].get(1, 0)
      mmax = _LH["mh"].get(1, 0)
      fsum = _LH["fbill"].get(1, 0)
      q = p * s
      exp_n = 2 * p * r + 2 * p + 5
      exp_m = p * (2 * s + 3 * r - 1) + 12
      global_a = q + 1
      global_f = global_a * (exp_m - 1) - q * global_a // 2
      assert nmax == exp_n and mmax == exp_m, \
        ("component-local family size changed", p, nmax, mmax,
         exp_n, exp_m)
      assert _CV_STATS["cvlhpartmx"] == 2 and delta["cvlhparts"] > 0, \
        ("counterexample did not split into two constraint components",
         p, delta)
      assert delta["cvlhcap"] == delta["cvlhgov"], \
        ("component-local fallback escaped the volume governor", p, delta)
      assert delta["cvlhcap"] < global_a and fsum < global_f, \
        ("component-local retry did not defeat global eager re-arming",
         p, delta, fsum, global_a, global_f)
      ratio = fsum / (nmax * mmax)
      rows.append((p, r, s, delta["cvlhcap"], nmax, mmax, fsum,
                   ratio, delta["cvlhstall"], delta["cvlhparts"]))
  finally:
    _LH["localcomp"] = old
  print("component-local fallback candidate "
        "(default remains global; periodic/end oracle checked):")
  print("       p       r       s       A_h       N_h       M_h"
        "           F_h        R_h    stalls     parts")
  for row in rows:
    p, r, s, caps, nmax, mmax, fsum, ratio, stalls, parts = row
    print(f"{p:8d}{r:8d}{s:8d}{caps:10d}{nmax:10d}{mmax:10d}"
          f"{fsum:14d}{ratio:11.6f}{stalls:10d}{parts:10d}")
  print("The local candidate preserves each independent component's order; "
        "the round-48 stalled component no longer re-arms the turnstiles.")

def verify_phi_lb(qs=(8, 16, 32)):
  #Machine-certification of thm:philb: the Theta(m^2) family run under the
  #SHIPPED driver (selfdomgw = exact solve + pin/drop fast path).  Asserts,
  #per size: (i) the pin/drop dismissal NEVER fires (the family sits entirely
  #outside the dismissal boundary), (ii) the tree NEVER changes (xrelinks
  #delta 0; the per-op oracle at the small sizes certifies exactness
  #independently), and (iii) the measured slice and scan volumes equal the
  #closed-form prediction EXACTLY -- the counters are deterministic, so the
  #Theta(m^2) growth is an identity, not a fit.  Phi/mn is printed and
  #asserted to grow by > 1.5x per size doubling (theory: it grows as
  #Theta(q) = Theta(sqrt m)).
  prev_ratio = None
  for q in qs:
    ops = gen_phi_adversary(q)
    keys = ("xdels", "xslice", "xscan", "xrelinks", "gwdrop", "gwpin", "gwfull")
    base = {k: _G_STATS[k] for k in keys}
    replay("selfdomgw", 1, ops, check_every=1 if q <= 12 else 25)
    d = {k: _G_STATS[k] - base[k] for k in keys}
    ndel = q * (q - 2)
    n = 1 + 2 * q
    m = q + (q - 1) + q * q
    #closed-form counters: deleting (d_j, s_i) (j-th deletion of column i,
    #after the edge is removed from pred) enumerates the tail chain
    #s_i..s_q and scans pred[s_i] = (q - j) feeders + chain pred (i >= 2),
    #plus (q - i) still-full later columns of q + 1 preds each
    exp_slice = exp_scan = 0
    for i in range(1, q + 1):
      for j in range(1, q - 1):
        exp_slice += q - i + 1
        exp_scan += (q - j) + (1 if i >= 2 else 0) + (q - i) * (q + 1)
    assert d["xdels"] == ndel and d["gwfull"] == ndel, (q, d)
    assert d["gwdrop"] == 0 and d["gwpin"] == 0, ("dismissal fired on the family", q, d)
    assert d["xrelinks"] == 0, ("tree movement on the adversary family", q, d)
    assert d["xslice"] == exp_slice, (q, d["xslice"], exp_slice)
    assert d["xscan"] == exp_scan, (q, d["xscan"], exp_scan)
    phi = d["xslice"] + d["xscan"]
    ratio = phi / float(m * n)
    print(f"  q={q}: n={n} m={m} dels={ndel} Phi={phi} mn={m * n} Phi/mn={ratio:.2f}"
          f" (exact match with closed form)")
    if not prev_ratio is None:
      assert ratio > 1.5 * prev_ratio, ("Phi/mn not growing", ratio, prev_ratio)
    prev_ratio = ratio
  print("verify_phi_lb: Phi = Theta(m^2) = omega(mn) on the family, zero tree changes,"
        " pin/drop never fire: the shipped enumeration cannot meet O(mn)")

def _two_cert_paths(succ, seen, root, v, domset):
  #Per-vertex divergent certificate (paper lem:divcert, the classical
  #divergent-spanning-tree certification in per-vertex form): two root->v
  #paths whose COMMON vertices are exactly Dom(v).  Constructed as a max-flow
  #of 2 in the node-split graph where dominators of v carry node capacity 2
  #and every other vertex capacity 1 (edges capacity 2: sharing an edge whose
  #endpoints are both dominators is harmless -- the intersection is measured
  #on vertices).  The flow value IS 2: a single non-dominator whose removal
  #cut root from v would dominate v.  Each decomposed path is a root->v path
  #(so it contains ALL of Dom(v)); a shared non-dominator would exceed its
  #capacity -- intersection exactly Dom(v).  Returns (path1, path2) as vertex
  #sequences, or None if no 2-flow exists (which would falsify the lemma).
  cap, adj, flow = {}, {}, {}
  def arc(a, b, c):
    cap[(a, b)] = cap.get((a, b), 0) + c
    adj.setdefault(a, []).append(b); adj.setdefault(b, []).append(a)
  for u in seen:
    arc((u, 0), (u, 1), 2 if u in domset else 1)
    for w in succ[u]:
      if w in seen: arc((u, 1), (w, 0), 2)
  s, t = (root, 0), (v, 1)
  for _ in range(2):
    par, dq = {s: None}, [s]
    while dq and not t in par:
      a = dq.pop(0)
      for b in adj.get(a, ()):
        if b in par: continue
        if cap.get((a, b), 0) - flow.get((a, b), 0) > 0 or flow.get((b, a), 0) > 0:
          par[b] = a; dq.append(b)
    if not t in par: return None
    b = t
    while not par[b] is None:
      a = par[b]
      if cap.get((a, b), 0) - flow.get((a, b), 0) > 0: flow[(a, b)] = flow.get((a, b), 0) + 1
      else: flow[(b, a)] -= 1
      b = a
  paths = []
  for _ in range(2):
    seq, idx, at = [], {}, s
    while True:
      u, side = at
      if side == 0:
        #arriving at a vertex: record it, splicing out any flow cycle walked
        #into (its flow is already consumed; removing the loop from the
        #sequence leaves a simple path)
        if u in idx: del seq[idx[u]:]; idx = {w: i for i, w in enumerate(seq)}
        idx[u] = len(seq); seq.append(u)
      if at == t: break
      nxt = None
      for b in adj.get(at, ()):
        if flow.get((at, b), 0) > 0: nxt = b; break
      assert not nxt is None, ("flow decomposition stuck", at, seq)
      flow[(at, nxt)] -= 1
      at = nxt
    paths.append(seq)
  return paths[0], paths[1]

def verify_divcert(seeds=4, sizes=(12, 16)):
  #Machine-check of lem:anchor (seed anchoring), the gain monotonicity behind
  #thm:potential, and lem:divcert (divergent-certificate dismissal), against
  #the offline oracle after EVERY deletion of reducible + general teardown
  #workloads, plus the Theta(m^2) family (whose deletions the certificate,
  #unlike pin/drop, dismisses almost entirely -- the "family defeat" of the
  #residue discussion):
  #  (A) ANCHOR: if any still-reachable vertex's dominator chain changed, the
  #      deletion target's own chain changed (Z != {} => y in Z).
  #  (G) GAIN: every still-reachable vertex whose chain changed has strictly
  #      MORE dominators than before (Dom only grows decrementally; a changed
  #      vertex gains >= 1) -- the potential that pre-pays all repair.
  #  (D) DISMISS: a vertex both of whose certificate paths avoid the deleted
  #      edge keeps its dominator set; if EVERY vertex's certificate avoids
  #      it, the whole tree is unchanged (the O(1) dismissal of lem:divcert).
  #  (X) EXACTNESS: the two constructed paths intersect in exactly Dom(v)
  #      (the certificate is what the lemma requires, not an approximation).
  def chain_set(T, v):
    c, x = set(), v
    while not x is None and x in T.pred:
      c.add(x); x = T.pred[x]
    return c
  stats = {"dels": 0, "vdismiss": 0, "vcrit_still": 0, "vcrit_moved": 0,
           "anchor": 0, "gain": 0, "wholedismiss": 0, "famdels": 0, "famdismiss": 0}
  def run_trace(ops, fam=False):
    succ, pred = {1: set()}, {1: set()}
    dels = []
    for op, a, b in ops:
      if op == "add":
        for u in (a, b):
          if not u in succ: succ[u] = set(); pred[u] = set()
        succ[a].add(b); pred[b].add(a)
      else: dels.append((a, b))
    def oracle():
      seen = B._reachable_from(succ, 1)
      return dominators.tarjan_doms(1, {u: {w for w in succ[u] if w in seen} for u in seen}), seen
    T, seen = oracle()
    for a, b in dels:
      certs = {}
      for v in seen:
        if v == 1: continue
        ds = chain_set(T, v)
        pr = _two_cert_paths(succ, seen, 1, v, ds)
        assert not pr is None, ("no 2-flow certificate", v)
        p1, p2 = pr
        assert set(p1) & set(p2) == ds, ("certificate intersection != Dom", v)
        certs[v] = (p1, p2, ds)
      succ[a].remove(b); pred[b].remove(a)
      for u in (a, b):
        if u != 1 and len(succ[u]) == 0 and len(pred[u]) == 0:
          del succ[u]; del pred[u]
      T2, seen2 = oracle()
      stats["dels"] += 1
      if fam: stats["famdels"] += 1
      Z = {w for w in seen & seen2 if w != 1 and chain_set(T, w) != chain_set(T2, w)}
      if Z:  #(A) seed anchoring: the target's own set must have changed
        assert (not b in seen2) or b in Z, ("ANCHOR violated", a, b, sorted(Z))
        stats["anchor"] += 1
      for w in Z:  #(G) strict gain
        assert chain_set(T2, w) > chain_set(T, w), ("GAIN violated", w)
        stats["gain"] += 1
      alldodge = True
      for v, (p1, p2, ds) in certs.items():
        used1 = any(p1[i] == a and p1[i + 1] == b for i in range(len(p1) - 1))
        used2 = any(p2[i] == a and p2[i + 1] == b for i in range(len(p2) - 1))
        if not used1 and not used2:
          #(D) both certificate paths survive: dominator set must be frozen
          assert v in seen2 and chain_set(T2, v) == ds, ("DISMISS violated", v, a, b)
          stats["vdismiss"] += 1
        else:
          alldodge = False
          if v in seen2 and chain_set(T2, v) == ds: stats["vcrit_still"] += 1
          else: stats["vcrit_moved"] += 1
      if alldodge:
        stats["wholedismiss"] += 1
        if fam: stats["famdismiss"] += 1
        assert seen2 == seen and all(T2.pred[v] == T.pred[v] for v in T.pred), \
          ("whole-deletion DISMISS violated", a, b)
      T, seen = T2, seen2
  for seed in range(13000, 13000 + seeds):
    for n in sizes:
      run_trace(gen_build_teardown(1, n, 3 * n, seed))
      run_trace(gen_build_teardown_general(1, n, 3 * n, seed))
  run_trace(gen_phi_adversary(8), fam=True)
  print(f"verify_divcert: {stats['dels']} oracle deletions "
        f"({seeds} seeds x n={sizes} x (red+general teardown) + Theta(m^2) family q=8)")
  print(f"  per-vertex: dismissed {stats['vdismiss']}, critical-unchanged {stats['vcrit_still']},"
        f" critical-changed {stats['vcrit_moved']}; whole-deletion dismissals {stats['wholedismiss']}")
  print(f"  anchor checks {stats['anchor']}, strict-gain checks {stats['gain']};"
        f" family: {stats['famdismiss']}/{stats['famdels']} whole-deletion dismissed")
  assert stats["vdismiss"] > 0 and stats["vcrit_moved"] > 0 and stats["anchor"] > 0 \
    and stats["gain"] > 0 and stats["wholedismiss"] > 0, ("battery vacuous", stats)
  assert stats["famdismiss"] > 0.5 * stats["famdels"], \
    ("certificate does not defeat the family", stats)
  print("verify_divcert: anchor + gain + divergent-certificate dismissal: OK")

def gen_dag_teardown(root, n, extra, seed):
  #rooted random DAG whose vertex ids root..n form a topological order (every
  #edge goes low id -> high id): one spanning predecessor per vertex plus
  #`extra` random forward edges, then delete EVERY edge in uniformly random
  #order with NO reachability preservation -- unreachability cascades are part
  #of the workload (in a DAG they are exact: the newly unreachable set is the
  #dominator-tree subtree of the first vertex that loses its last reachable
  #predecessor, and the maintainer must discover it by pure succ cascade).
  rng = random.Random(seed)
  edges = set()
  for v in range(root + 1, n + 1):
    edges.add((rng.randint(root, v - 1), v))
  for _ in range(extra):
    a = rng.randint(root, n - 1)
    edges.add((a, rng.randint(a + 1, n)))
  ops = [("add", a, b) for (a, b) in sorted(edges)]
  dels = sorted(edges)
  rng.shuffle(dels)
  ops.extend(("rem", a, b) for (a, b) in dels)
  return ops

class _DagNCA:
  #Reference implementation (idealized costs) of the DAG-half maintainer of
  #paper thm:dagls.  On a DAG, idom(v) = NCA_D(reachable predecessors of v)
  #(lem:dagnca), so the dominator tree is maintained decrementally by a
  #SINGLE-PASS topological worklist that recomputes the predecessor NCA of
  #(a) the deleted edge's head and (b) the successors of every vertex whose
  #dominator set changed; descendant closure (lem:carry) makes the
  #notification set exactly the changed vertices, each of which pre-pays
  #deg^- + deg^+ + 1 by the potential of thm:potential.  Vertex ids are
  #assumed to BE a topological order (the generators guarantee it; deletions
  #never invalidate it).  Plain parent/depth/children dicts stand in for the
  #paper's link-cut + order-maintenance structures: the counters this class
  #reports are the idealized unit-cost quantities the theorem's charging
  #argument bounds, before the O(log n) data-structure factor.
  def __init__(self, root, succ, pred):
    self.root = root
    self.succ = {v: set(s) for v, s in succ.items()}
    self.pred = {v: set(p) for v, p in pred.items()}
    self.parent, self.depth = {}, {root: 0}
    self.children = {root: set()}
    self.seen = {root}
    self.on_splice = None  #optional probe(v, S, before) around each rigid splice
    self.stats = {"dels": 0, "pops": 0, "scan": 0, "quiet": 0, "moved": 0,
                  "movedcharge": 0, "splice": 0, "nudge": 0, "unreach": 0,
                  "climb": 0}
    for v in sorted(self.succ):
      if v == root or not v in self.pred: continue
      pr = [u for u in self.pred[v] if u in self.seen]
      if len(pr) == 0: continue
      self.seen.add(v)
      p = self._nca_all(pr)
      self.parent[v] = p
      self.depth[v] = self.depth[p] + 1
      self.children[p].add(v)
      self.children[v] = set()
  def _nca(self, u, w):
    du, dw = self.depth[u], self.depth[w]
    while du > dw: u = self.parent[u]; du -= 1; self.stats["climb"] += 1
    while dw > du: w = self.parent[w]; dw -= 1; self.stats["climb"] += 1
    while u != w:
      u = self.parent[u]; w = self.parent[w]; self.stats["climb"] += 2
    return u
  def _nca_all(self, vs):
    c = vs[0]
    for v in vs[1:]: c = self._nca(c, v)
    return c
  def delete(self, x, y):
    self.stats["dels"] += 1
    self.succ[x].discard(y)
    self.pred[y].discard(x)
    if y == self.root or not x in self.seen or not y in self.seen: return
    heap, inheap = [y], {y}
    while len(heap) != 0:
      v = _heapq.heappop(heap)
      inheap.discard(v)
      if not v in self.seen: continue
      self.stats["pops"] += 1
      self.stats["scan"] += len(self.pred[v])
      pr = [u for u in self.pred[v] if u in self.seen]
      if len(pr) == 0:
        #v lost its last reachable predecessor: v is unreachable, and every
        #vertex it dominated follows by the same cascade (in a DAG all their
        #paths entered through v); the min-id heap pops the cascade in
        #topological order, so a dying vertex is never mistaken for a movable
        #one -- all its dying predecessors detach first
        self.seen.discard(v)
        p = self.parent.pop(v, None)
        if not p is None and p in self.children: self.children[p].discard(v)
        self.depth.pop(v, None)
        self.children.pop(v, None)
        self.stats["unreach"] += 1
        for s in self.succ[v]:
          if s in self.seen and not s in inheap:
            _heapq.heappush(heap, s); inheap.add(s)
        continue
      p = self._nca_all(pr)
      if p == self.parent[v]:
        self.stats["quiet"] += 1
        continue
      #v gains dominators: reparent v; the D-subtree below v keeps its
      #internal shape (rigid splice, confinement of lem:carry), but every
      #subtree vertex's dominator set changed (descendant closure), so each
      #pays its own depth fix and successor notifications out of thm:potential
      if not self.on_splice is None:
        S, st2 = set(), [v]
        while len(st2) != 0:
          w = st2.pop(); S.add(w); st2.extend(self.children[w])
        self.on_splice(v, S, True)
      self.children[self.parent[v]].discard(v)
      self.children[p].add(v)
      self.parent[v] = p
      self.stats["moved"] += 1
      stack = [v]
      while len(stack) != 0:
        w = stack.pop()
        self.depth[w] = self.depth[self.parent[w]] + 1
        self.stats["splice"] += 1
        self.stats["movedcharge"] += len(self.pred[w]) + len(self.succ[w]) + 1
        for s in self.succ[w]:
          if s in self.seen and not s in inheap:
            _heapq.heappush(heap, s); inheap.add(s)
            self.stats["nudge"] += 1
        stack.extend(self.children[w])
      if not self.on_splice is None:
        self.on_splice(v, S, False)

def verify_dagnca(seeds=6, sizes=(40, 60), qs=(8, 16, 32)):
  #Machine-certification of the DAG-half results (paper sec:daghalf), against
  #the offline oracle:
  #  (N) NCA IDENTITY + MIN/MAX REDUCTION (DAG traces): for every reachable
  #      v != root, idom(v) equals the dominator-tree NCA of ALL reachable
  #      predecessors AND the NCA of just the preorder-extreme (min, max)
  #      pair -- the two identities thm:dagls's detection rests on
  #      (lem:dagnca + lem:minmax).
  #  (M) MONOTONE GAIN (also on general-digraph traces): dominator chains
  #      only grow under deletion.
  #  (S) CONFINEMENT (general too): a vertex whose idom changed has its new
  #      idom dominated by its old idom -- relocation stays inside
  #      subtree(old idom), which is what makes the splice rigid.
  #  (D) DESCENDANT CLOSURE (general too): every still-reachable
  #      dominator-tree descendant of a changed vertex changed as well, and
  #      descendants of a newly unreachable vertex are unreachable -- so the
  #      per-vertex notification charge of thm:dagls is payable by
  #      thm:potential (each notified-from vertex genuinely changed).
  #  (E) EXACTNESS: the _DagNCA maintainer (single-pass topological worklist
  #      over the lem:dagnca fixed point) matches the oracle after every
  #      checked deletion, including unreachability cascades down to the
  #      bare root at trace end.
  #  (F) FAMILY DEFEAT #2: on the Theta(m^2) adversary family of thm:philb
  #      (which is a DAG), the maintainer's total scan volume matches a
  #      Theta(q^3) = Theta(mn) closed form EXACTLY, with zero movement (and
  #      zero relocation CHARGE, so thm:dagtime's refined accounting runs it
  #      log-free) and exactly one quiescent pop per deletion -- the family
  #      that breaks the shipped enumeration runs inside the conjectured
  #      budget.
  #  (G) RUN CONTIGUITY (lem:runcontig, the fact behind thm:dagtime): at
  #      every rigid splice of a subtree S, and for every consumer u of a
  #      carried vertex, P(u) cap S is CONTIGUOUS in the preorder-sorted
  #      order of u's reachable predecessors -- before AND after the splice.
  #      This is what lets the refined maintainer excise and reinsert the
  #      run element-wise with a single position search per (consumer,
  #      splice) incidence, confining the log to relocation traffic.
  def chain_set(T, v):
    c, x = set(), v
    while not x is None and x in T.pred:
      c.add(x); x = T.pred[x]
    return c
  def oracle(succ):
    seen = B._reachable_from(succ, 1)
    return dominators.tarjan_doms(1, {u: {w for w in succ[u] if w in seen} for u in seen}), seen
  def tree_maps(T, seen):
    #parent map, deterministic DFS preorder positions, and depths of T
    par = {v: T.pred[v] for v in T.pred if not T.pred[v] is None}
    ch = {v: [] for v in seen}
    for v, p in par.items(): ch[p].append(v)
    order, dep = {}, {1: 0}
    stack, cnt = [1], 0
    while len(stack) != 0:
      u = stack.pop()
      order[u] = cnt; cnt += 1
      for w in sorted(ch[u], reverse=True):
        dep[w] = dep[u] + 1
        stack.append(w)
    def nca(u, w):
      while dep[u] > dep[w]: u = par[u]
      while dep[w] > dep[u]: w = par[w]
      while u != w: u = par[u]; w = par[w]
      return u
    return par, order, nca
  stats = {"dels": 0, "checks": 0, "ncaids": 0, "changed": 0, "confined": 0,
           "closure": 0, "deadclosed": 0, "contig": 0}
  def mk_contig_probe(M):
    #(G) probe: preorder of the maintainer's CURRENT tree (deterministic
    #child order), then per consumer of the moving subtree assert the run
    #P(u) cap S is one contiguous block among u's reachable preds
    def probe(v, S, before):
      order, stack, cnt = {}, [M.root], 0
      while len(stack) != 0:
        u = stack.pop()
        order[u] = cnt; cnt += 1
        stack.extend(sorted(M.children[u], reverse=True))
      cons = set()
      for w in S: cons |= M.succ[w]
      for u in cons:
        if not u in order: continue
        L = sorted((p for p in M.pred[u] if p in order), key=order.get)
        idx = [i for i, p in enumerate(L) if p in S]
        assert idx == list(range(idx[0], idx[-1] + 1)), \
          ("RUN CONTIGUITY violated", u, before)
        stats["contig"] += 1
    return probe
  def run_trace(ops, dag, check_every=1, full_teardown=True):
    succ, pred = {1: set()}, {1: set()}
    dels = []
    for op, a, b in ops:
      if op == "add":
        for u in (a, b):
          if not u in succ: succ[u] = set(); pred[u] = set()
        succ[a].add(b); pred[b].add(a)
      else: dels.append((a, b))
    M = _DagNCA(1, succ, pred) if dag else None
    if dag: M.on_splice = mk_contig_probe(M)
    T, seen = oracle(succ)
    if dag:
      assert M.seen == seen and M.parent == {v: T.pred[v] for v in T.pred if not T.pred[v] is None}, "init mismatch"
      base = dict(M.stats)
    k = 0
    for a, b in dels:
      succ[a].remove(b); pred[b].remove(a)
      if dag: M.delete(a, b)
      stats["dels"] += 1
      k += 1
      #checks compose across skipped steps (monotone/confinement/closure are
      #transitive), so sparse checkpoints stay sound at the big family sizes
      if k % check_every != 0 and k != len(dels): continue
      T2, seen2 = oracle(succ)
      stats["checks"] += 1
      if dag:  #(E) maintainer exactness
        assert M.seen == seen2, ("maintainer seen mismatch", a, b)
        assert M.parent == {v: T2.pred[v] for v in T2.pred if not T2.pred[v] is None},           ("maintainer parent mismatch", a, b)
      if dag:  #(N) idom = NCA(all preds) = NCA(preorder-min, preorder-max)
        par2, order2, nca2 = tree_maps(T2, seen2)
        for v in seen2:
          if v == 1: continue
          pr = [u for u in pred[v] if u in seen2]
          assert len(pr) != 0, ("reachable non-root without reachable pred", v)
          full = pr[0]
          for u in pr[1:]: full = nca2(full, u)
          assert full == par2[v], ("NCA identity violated", v, full, par2[v])
          mn = min(pr, key=order2.get)
          mx = max(pr, key=order2.get)
          assert nca2(mn, mx) == par2[v], ("min/max reduction violated", v)
          stats["ncaids"] += 1
      live = seen & seen2
      dead = seen - seen2
      Z = set()
      for v in live:  #(M) monotone gain
        if v == 1: continue
        cs, cs2 = chain_set(T, v), chain_set(T2, v)
        assert cs2 >= cs, ("MONOTONE violated", v)
        if cs2 != cs: Z.add(v)
      stats["changed"] += len(Z)
      for v in Z:  #(S) confinement: old idom dominates new idom
        if T.pred[v] != T2.pred[v]:
          assert T.pred[v] in chain_set(T2, T2.pred[v]), ("CONFINEMENT violated", v)
          stats["confined"] += 1
      for w in live:  #(D) descendant closure via chains
        if w == 1: continue
        anc = chain_set(T, w) - {w}
        if len(anc & Z) != 0:
          assert w in Z, ("DESCENDANT CLOSURE violated", w)
          stats["closure"] += 1
        if len(anc & dead) != 0:
          assert False, ("UNREACH CLOSURE violated", w)
      if len(dead) != 0: stats["deadclosed"] += 1
      T, seen = T2, seen2
    if dag:
      if full_teardown:
        assert M.seen == {1}, "teardown did not end at the bare root"
      return {key: M.stats[key] - base[key] for key in M.stats}
  mstats = None
  for seed in range(14000, 14000 + seeds):
    for n in sizes:
      d = run_trace(gen_dag_teardown(1, n, 2 * n, seed), dag=True)
      mstats = d if mstats is None else {key: mstats[key] + d[key] for key in d}
      run_trace(gen_build_teardown_general(1, n, 3 * n, seed), dag=False)
  print(f"verify_dagnca: {stats['dels']} deletions, {stats['checks']} oracle checkpoints "
        f"({seeds} seeds x n={sizes} x (DAG teardown + general teardown))")
  print(f"  NCA identities {stats['ncaids']}, changed {stats['changed']}, confined {stats['confined']},"
        f" closure {stats['closure']}, unreach checkpoints {stats['deadclosed']}")
  print(f"  maintainer (random DAG traces): {mstats}")
  print(f"  run-contiguity checks at splices (lem:runcontig / thm:dagtime): {stats['contig']}")
  assert mstats["moved"] > 0 and mstats["quiet"] > 0 and mstats["unreach"] > 0 \
    and mstats["nudge"] > 0, ("maintainer paths unexercised", mstats)
  assert stats["contig"] > 0, "run-contiguity probe never fired"
  for q in qs:  #(F) the Theta(m^2) family is a DAG: exact Theta(mn) closed form
    d = run_trace(gen_phi_adversary(q), dag=True, check_every=1 if q <= 12 else 25,
                  full_teardown=False)
    ndel = q * (q - 2)
    n_, m_ = 1 + 2 * q, q + (q - 1) + q * q
    exp_scan = q * (q * (q - 1) // 2 - 1) + (q - 1) * (q - 2)
    assert d["dels"] == ndel and d["pops"] == ndel and d["quiet"] == ndel, (q, d)
    assert d["moved"] == 0 and d["splice"] == 0 and d["nudge"] == 0 and d["unreach"] == 0, (q, d)
    assert d["movedcharge"] == 0, ("family has relocation charge", q, d)
    assert d["scan"] == exp_scan, (q, d["scan"], exp_scan)
    assert d["scan"] < m_ * n_, ("family scan exceeded mn", q, d)
    print(f"  family q={q}: n={n_} m={m_} dels={ndel} scan={d['scan']} mn={m_ * n_}"
          f" scan/mn={d['scan'] / float(m_ * n_):.2f} (exact match with closed form,"
          f" zero movement)")
  assert stats["ncaids"] > 0 and stats["changed"] > 0 and stats["confined"] > 0 \
    and stats["closure"] > 0 and stats["deadclosed"] > 0, ("battery vacuous", stats)
  print("verify_dagnca: NCA identity + min/max reduction + monotone/confinement/closure"
        " + maintainer==oracle + Theta(mn) family closed form: OK")

def verify_witness_freeze(seeds=10, sizes=(15, 30, 60)):
  #Machine-check of the paper's witness-certificate lemmas on DECREMENTAL
  #(teardown) workloads, against the offline oracle after every deletion:
  #  (F) FREEZE: if both stored witnesses of w are still kept predecessors and
  #      neither witness's ancestor chain changed, then idom(w) is unchanged.
  #  (C) COALESCENCE: while idom(w) is unchanged, the partition of w's kept
  #      preds by child-of-idom ancestor only coarsens (classes never split).
  #  (S) SEPARATION: while some pred sits strictly below idom(w) in >=1 class
  #      and no pred equals idom(w), there are >=2 classes (else idom would
  #      already be deeper).
  #kept pred of w = reachable predecessor not dominated by w.
  def snapshot(T, v):
    chain, x = [], v
    while x in T.pred and not T.pred[x] is None:
      chain.append(x); x = T.pred[x]
    return tuple(chain)
  def classify(T, w, kept):
    d = T.pred[w]
    cls = {}
    for p in kept:
      if p == d: c = ("SELF",)
      else:
        a = p
        while T.pred[a] != d: a = T.pred[a]
        c = a
      cls.setdefault(c, []).append(p)
    return cls
  checks = {"freeze": 0, "coalesce": 0, "separate": 0}
  total_dels = 0
  for seed in range(11000, 11000 + seeds):
    for n in sizes:
      for gen in (lambda: gen_build_teardown(1, n, 3 * n, seed),
                  lambda: gen_build_teardown_general(1, n, 3 * n, seed)):
        ops = gen()
        succ, pred = {1: set()}, {1: set()}
        dels = []
        for op, a, b in ops:
          if op == "add":
            for v in (a, b):
              if not v in succ: succ[v] = set(); pred[v] = set()
            succ[a].add(b); pred[b].add(a)
          else: dels.append((a, b))
        def oracle():
          seen = B._reachable_from(succ, 1)
          return dominators.tarjan_doms(1, {v: {u for u in succ[v] if u in seen} for v in seen})
        T = oracle()
        def kept_of(T, w):
          return [p for p in pred[w] if p in T.pred and not T.isAncestor(p, w)]
        state = {}  #w -> (idom, witnesses (u,v), chain snapshots, class partition)
        def establish(T, w):
          kept = kept_of(T, w)
          cls = classify(T, w, kept)
          d = T.pred[w]
          if len(cls) == 0: state.pop(w, None); return
          if any(p == d for p in kept): u = v = d
          elif len(cls) >= 2:
            (c1, c2) = sorted(cls, key=lambda c: str(c))[:2]
            u, v = min(cls[c1]), min(cls[c2])
          else: #(S): single class, nobody at d -- idom must already be deeper
            raise ValueError("SEPARATION violated", w, d, cls)
          state[w] = (d, (u, v), (snapshot(T, u), snapshot(T, v)),
                      {frozenset(ps) for ps in cls.values()})
        for w in list(T.pred):
          if w != 1 and not T.pred[w] is None: checks["separate"] += 1; establish(T, w)
        for a, b in dels:
          succ[a].remove(b); pred[b].remove(a)
          for v in (a, b):
            if v != 1 and len(succ[v]) == 0 and len(pred[v]) == 0:
              del succ[v]; del pred[v]
          T2 = oracle(); total_dels += 1
          for w in list(state):
            if not w in T2.pred or T2.pred[w] is None or not w in pred: state.pop(w, None); continue
            d, (u, v), (su, sv), oldcls = state[w]
            kept2 = set(kept_of(T2, w))
            alive = (u in kept2 and v in kept2
                     and snapshot(T2, u) == su and snapshot(T2, v) == sv)
            if alive:
              checks["freeze"] += 1
              if T2.pred[w] != d: raise ValueError("FREEZE violated", w, d, T2.pred[w], u, v)
            if T2.pred[w] == d:
              checks["coalesce"] += 1
              newcls = classify(T2, w, list(kept2))
              newsets = [frozenset(ps) for ps in newcls.values()]
              for old in oldcls: #survivors of an old class must not be split
                surv = old & kept2
                if len(surv) > 1 and not any(surv <= ns for ns in newsets):
                  raise ValueError("COALESCENCE violated", w, d, old, newsets)
          for w in list(T2.pred):
            if w != 1 and not T2.pred[w] is None and w in pred:
              checks["separate"] += 1; establish(T2, w)
          T = T2
  print(f"verify_witness_freeze: {seeds} seeds x n={sizes} x (red+general teardown), "
        f"{total_dels} oracle deletions, checks={checks}: OK")

def verify_witness_dismiss(seeds=10, sizes=(15, 30)):
  #Machine-check of the WHOLE-DELETION DISMISSAL boundary (the O(1) fast path
  #of the certified exact algorithm): on deleting edge (x,y) from a quiescent
  #graph with dominator tree T, let d = idom(y) and kept' = kept predecessors
  #of y on T minus x.  The SOUND O(1) dismissals -- entire dominator tree
  #(reachable set + every parent pointer) provably unchanged -- are:
  #  (a) ROOT: y is the root or unreachable (any entry-to-v path re-entering
  #      the root has a proper suffix from the root that avoids the edge);
  #  (b) NOTKEPT: x was not a kept pred of y (already deleted / unreachable /
  #      dominated by y / self-loop -- the drop-mark test: the NCA over kept
  #      preds, lem:nca, does not mention x);
  #  (c) PIN: some p in kept' EQUALS d.  This needs NO chain hypothesis:
  #      idom'(y) = NCA' over kept' chains, and since d's own chain is among
  #      them the NCA' lies at-or-above d, while deletion monotonicity puts
  #      idom'(y) at-or-below d -- pinched, idom'(y) = d exactly, hence no
  #      seed, hence (trigger completeness) the whole tree is unchanged.
  #The >=2-classes PAIR test (lem:cert's witness pair evaluated on the OLD
  #tree) is provably UNSOUND at the seed: its freeze hypothesis ("witness
  #chains unchanged") is exactly what a seed dismissal cannot verify a
  #priori.  The dynamic ex:nonunique instance is the counterexample -- the
  #kept preds of the deleted edge's target sit in two classes, yet the true
  #greatest fixed point moves target and witness JOINTLY (asserted below).
  #The probe therefore dismisses on (a)/(b)/(c) only and asserts full tree
  #equality for each; the pair test is recorded OBSERVATIONALLY: pair_ok
  #counts refused deletions where >=2 classes held and the tree indeed did
  #not change, pair_lied counts those where it DID change -- the measured
  #frequency of entangled seeds, the exact residue of Conjecture conj:mn.
  def treq(Ta, Tb):
    return set(Ta.pred) == set(Tb.pred) and all(Ta.pred[v] == Tb.pred[v] for v in Ta.pred)
  stats = {"root": 0, "notkept": 0, "pin": 0, "full": 0, "full_changed": 0,
           "pair_ok": 0, "pair_lied": 0}
  def classify2(T, predmap, x, y):
    #(dismissal branch or None, pair-test verdict) on the PRE-deletion tree T
    #with the POST-removal pred map (x already removed from predmap[y]).
    if y == 1 or not y in T.pred or T.pred[y] is None: return "root", False
    if not (x in T.pred and not T.isAncestor(x, y)): return "notkept", False
    d = T.pred[y]
    kept = [p for p in predmap.get(y, ()) if p in T.pred and not T.isAncestor(p, y)]
    if any(p == d for p in kept): return "pin", True
    cls = set()
    for p in kept:
      a = p
      while T.pred[a] != d: a = T.pred[a]
      cls.add(a)
      if len(cls) >= 2: return None, True
    return None, False
  #the entangled-seed counterexample (dynamic ex:nonunique): r=1 -> x=2,
  #2 -> a=3, 2 -> b=4, 3 <-> 4, 1 -> 4; delete (1,4).  kept' = {2,3} sits in
  #two classes under d=1 (pair test passes), yet idom(4) truly moves 1 -> 2
  #and witness 3's chain moves jointly with it.
  succ = {1: {2, 4}, 2: {3, 4}, 3: {4}, 4: {3}}
  predmap = {1: set(), 2: {1}, 3: {2, 4}, 4: {1, 2, 3}}
  T = dominators.tarjan_doms(1, succ)
  predmap[4].discard(1)
  branch, pairwould = classify2(T, predmap, 1, 4)
  assert branch is None, "ex:nonunique must NOT be O(1)-dismissed"
  assert pairwould, "ex:nonunique must demonstrate the pair-test lie"
  T2 = dominators.tarjan_doms(1, {1: {2}, 2: {3, 4}, 3: {4}, 4: {3}})
  assert T2.pred[4] == 2 and not treq(T, T2)
  total_dels = 0
  for seed in range(12000, 12000 + seeds):
    for n in sizes:
      for opsgen in (lambda: gen_ops_general(1, n, 800, seed=seed, add_prob=0.6),
                     lambda: gen_build_teardown_general(1, n, 3 * n, seed),
                     lambda: gen_build_teardown(1, n, 3 * n, seed),
                     lambda: gen_ops_mostly_reducible(1, n, 800, seed=seed, add_prob=0.6)):
        ops = opsgen()
        succ, pred = {1: set()}, {1: set()}
        def oracle():
          seen = B._reachable_from(succ, 1)
          return dominators.tarjan_doms(1, {v: {u for u in succ[v] if u in seen} for v in seen})
        T = oracle()
        for op, a, b in ops:
          if op == "add":
            for v in (a, b):
              if not v in succ: succ[v] = set(); pred[v] = set()
            succ[a].add(b); pred[b].add(a)
            T = oracle()
          else:
            succ[a].remove(b); pred[b].remove(a)
            for v in (a, b):
              if v != 1 and len(succ[v]) == 0 and len(pred[v]) == 0:
                del succ[v]; del pred[v]
            total_dels += 1
            branch, pairwould = classify2(T, pred, a, b)
            T2 = oracle()
            if branch is not None:
              stats[branch] += 1
              if not treq(T, T2):
                raise ValueError("DISMISS violated", branch, a, b, seed, n)
            else:
              stats["full"] += 1
              changed = not treq(T, T2)
              if changed: stats["full_changed"] += 1
              if pairwould: stats["pair_lied" if changed else "pair_ok"] += 1
            T = T2
  assert stats["pin"] > 0 and stats["notkept"] > 0 and stats["pair_ok"] > 0
  dismissed = stats["root"] + stats["notkept"] + stats["pin"]
  print(f"verify_witness_dismiss: {seeds} seeds x n={sizes} x (general-mixed + "
        f"general/red teardown + cfglike-mixed), {total_dels} oracle deletions, "
        f"O(1)-dismissed {dismissed} ({100.0 * dismissed / total_dels:.1f}%), stats={stats}: OK")

def verify_treesgl(seeds=20):
  #recertification battery for METHOD_TREE_SGL after the dominators.py:242
  #assertion was made exact (the old raise fired on a benign monitor
  #re-trigger with an unchanged recomputed parent).  Two tiers: (1) per-op
  #full oracle on general + cfglike workloads at n=15/30 (the regime the old
  #assertion never met in the small batteries), (2) the ORIGINAL failing bench
  #config -- gen_ops_general n=320 seed=320000 -- replayed with a per-op
  #oracle, which the old raise killed mid-run.
  total = 0
  for seed in range(9500, 9500 + seeds):
    for n, steps in ((15, 800), (30, 800)):
      for opsgen in (lambda: gen_ops_general(1, n, steps, seed=seed, add_prob=0.6),
                     lambda: gen_build_teardown_general(1, n, 3 * n, seed),
                     lambda: gen_ops_mostly_reducible(1, n, steps, seed=seed, add_prob=0.6)):
        ops = opsgen()
        replay("treesgl", 1, ops, check_every=1); total += len(ops)
  print(f"verify_treesgl tier 1: {seeds} seeds x (general+cfglike) x (mixed n=15/30 + teardown n=15/30), {total} ops per-op oracle: OK")
  ops = gen_ops_general(1, 320, 4000, seed=320000, add_prob=0.6)
  replay("treesgl", 1, ops, check_every=1)
  print(f"verify_treesgl tier 2: original failing config (general-mixed n=320 seed=320000), {len(ops)} ops per-op oracle: OK")

def verify_fallback(seeds=5):
  #Referee round 2: forced-path certification of the ATOMIC global fallback.
  #"Never fired" is not evidence that fallback code works, so exercise it.
  #(1) the referee's 3-vertex reversal, which HUNG the previous
  #relink-in-arbitrary-order fallback (2 attached under its own descendant 3
  #=> parent cycle => redepth spin): stale tree 1->2->3, target graph
  #1->3->2.
  succ, pred, dom_tree, jsucc = _nodfs_init(1)
  for aa, bb in ((1, 2), (2, 3)):
    _nodfs_add((succ, pred, dom_tree, jsucc), aa, bb)
  assert dom_tree.pred[3] == 2 and dom_tree.pred[2] == 1
  succ[1].discard(2); pred[2].discard(1); succ[2].discard(3); pred[3].discard(2)
  succ[1].add(3); pred[3].add(1); succ[3].add(2); pred[2].add(3)
  _selfdomG_fallback(succ, dom_tree, jsucc)
  assert dom_tree.pred[2] == 3 and dom_tree.pred[3] == 1, (dom_tree.pred,)
  dominators.check_dom(1, succ, dom_tree, jsucc)
  print("verify_fallback: 3-vertex reversal (stale 1->2->3 vs graph 1->3->2) adopted atomically, oracle OK")
  #(2) forced-path battery: EVERY non-trivial component immediately takes the
  #fallback (the same routine both guard branches call), per-op full oracle.
  global _FORCE_FALLBACK
  _FORCE_FALLBACK = True
  before = _G_STATS["fallbacks"]
  try:
    total = 0
    for seed in range(9500, 9500 + seeds):
      for n, steps in ((15, 800), (30, 800)):
        for opsgen in (lambda: gen_ops_general(1, n, steps, seed=seed, add_prob=0.6),
                       lambda: gen_build_teardown_general(1, n, 3 * n, seed)):
          ops = opsgen()
          replay("selfdomg", 1, ops, check_every=1); total += len(ops)
  finally:
    _FORCE_FALLBACK = False
  print(f"verify_fallback: forced-fallback battery {seeds} seeds x general (mixed+teardown n=15/30), "
        f"{total} ops per-op oracle, {_G_STATS['fallbacks'] - before} forced fallbacks: OK")

def verify_unreach(seeds=20):
  #Targeted certification of the unreachability wrapper (referee round 4;
  #round 5: the wrapper now static-recomputes on any nonempty boundary, in
  #both modes -- the census below is unchanged and still asserts the events
  #occurred): multi-vertex detaches, multiple boundary join-edge targets,
  #nested detach sequences, detach->reattach cycles -- events the
  #reachability-preserving benchmark generators structurally cannot produce.  selfdomg-u, selfdomgx, selfdomgw and sgl
  #are replayed with the per-op full oracle; selfdomg-v is replayed inline with
  #the same per-op oracle PLUS an event census taken from the driver's own
  #state, and the battery asserts the events actually occurred, so it cannot
  #pass vacuously.
  W = {"detaches": 0, "multivertex": 0, "maxregion": 0,
       "targets": 0, "boundary": 0, "multitarget": 0, "maxtargets": 0,
       "reattaches": 0, "maxreattach": 0, "nestedpairs": 0}
  total = 0
  wr0 = _G_STATS["wrecomputes"]
  for seed in range(11000, 11000 + seeds):
    for n, steps in ((15, 800), (30, 800)):
      ops = gen_ops_unreach(1, n, steps, seed=seed)
      for name in ("selfdomg-u", "selfdomgx", "selfdomgw", "sgl"):
        replay(name, 1, ops, check_every=1); total += len(ops)
      st = _nodfs_init(1); succ, pred, dom_tree, jsucc = st
      prev_detach = False
      for op, a, b in ops:
        if op == "add":
          dormant = b in succ and not b in dom_tree.pred and a in dom_tree.pred
          before = len(dom_tree.pred)
          _nodfs_add(st, a, b)
          if dormant and len(dom_tree.pred) > before:
            W["reattaches"] += 1
            if len(dom_tree.pred) - before > W["maxreattach"]:
              W["maxreattach"] = len(dom_tree.pred) - before
        else:
          detach = (a in dom_tree.pred and dom_tree.pred.get(b) == a
                    and all(not z in dom_tree.pred or dom_tree.isAncestor(z, b)
                            for z in pred[b] if z != a))
          if detach:
            region = set(dom_tree.subTree(b))
            tg = {t for u in region for t in jsucc[u]} - region
            W["detaches"] += 1
            if prev_detach: W["nestedpairs"] += 1
            if len(region) > 1: W["multivertex"] += 1
            if len(region) > W["maxregion"]: W["maxregion"] = len(region)
            W["targets"] += len(tg)
            if len(tg) >= 1: W["boundary"] += 1
            if len(tg) >= 2: W["multitarget"] += 1
            if len(tg) > W["maxtargets"]: W["maxtargets"] = len(tg)
          prev_detach = detach
          _selfdom_rem(1, st, a, b, _selfdomG_do_dec)
        dominators.check_dom(1, succ, dom_tree, jsucc)
        total += 1
  print(f"verify_unreach: {seeds} seeds x n=15/30 x (selfdomg-v instrumented + "
        f"selfdomg-u + selfdomgx + selfdomgw + sgl), {total} ops per-op oracle: OK")
  print(f"unreach wrapper events (selfdomg-v replays): {W}")
  print(f"wrapper static recomputations (nonempty-boundary detaches, all selfdomg-family modes): "
        f"{_G_STATS['wrecomputes'] - wr0}")
  assert W["multivertex"] > 0 and W["multitarget"] > 0 and W["reattaches"] > 0, \
    "verify_unreach exercised no wrapper events -- generator needs retuning"
  #the recompute fires exactly on nonempty-boundary detaches, in EVERY
  #selfdomg-family mode: the instrumented selfdomg-v replay and the
  #selfdomg-u / selfdomgx / selfdomgw replays see identical traces and
  #identical (oracle-exact) trees, so each contributes W["boundary"]
  assert _G_STATS["wrecomputes"] - wr0 == 4 * W["boundary"], \
    (_G_STATS["wrecomputes"] - wr0, W["boundary"])

def bench(sizes=(40, 80, 160, 320), steps_per_size=4000, seeds=2):
  for n in sizes:
    for s in range(seeds):
      run_config(1, B.gen_ops(1, n, steps_per_size, seed=1000 * n + s, add_prob=0.6), f"mixed n={n} seed{s}")
    for s in range(seeds):
      #teardown is the decremental regime: the ESA'19 derived-edge algorithm
      #(reducible/DAG-only, deletions-only) joins here and only here
      run_config(1, gen_build_teardown(1, n, 3 * n, 1000 * n + s), f"teardown n={n} seed{s}",
                 drivers=DRIVERS + ("esadecr",))

def verify_baselines(seeds=10):
  #per-op-oracle battery for the literature baselines (lnf_dom_baselines):
  #DBS/DSNCA on reducible AND general workloads (they are general-graph
  #algorithms), ESA'19 Decr on reducible teardowns only (its class).
  total = 0
  for seed in range(9700, 9700 + seeds):
    for n, steps in ((15, 800), (30, 800)):
      for opsgen in (lambda: B.gen_ops(1, n, steps, seed=seed, add_prob=0.6),
                     lambda: gen_build_teardown(1, n, 3 * n, seed),
                     lambda: gen_ops_general(1, n, steps, seed=seed, add_prob=0.6),
                     lambda: gen_build_teardown_general(1, n, 3 * n, seed)):
        ops = opsgen()
        for name in ("dbs", "dsnca"):
          replay(name, 1, ops, check_every=1); total += len(ops)
  print(f"verify_baselines: {seeds} seeds x (dbs,dsnca) x (reducible+general) x "
        f"(mixed n=15/30 + teardown), {total} ops per-op oracle: OK")
  total = 0
  for seed in range(9700, 9700 + seeds):
    for n in (15, 30):
      ops = gen_build_teardown(1, n, 3 * n, seed)
      replay("esadecr", 1, ops, check_every=1); total += len(ops)
  #bench-scale spot checks: a full teardown ends at the empty graph, so the
  #end-of-run oracle alone is vacuous there -- certify esadecr per-op at the
  #scales whose timings the paper quotes
  for n, seed in ((80, 80000), (160, 160000)):
    ops = gen_build_teardown(1, n, 3 * n, seed)
    replay("esadecr", 1, ops, check_every=1); total += len(ops)
  print(f"verify_baselines: {seeds} seeds x esadecr x reducible teardown n=15/30 "
        f"+ per-op spot checks n=80/160, {total} ops per-op oracle: OK")

#driver -> verify-and-adopt mode, recorded in every raw-results row so the
#paper's verified/unverified columns are attributable from the CSV alone
def _driver_mode(name):
  if name in ("selfdomg", "selfdomg-v"): return "verified"
  if name == "selfdomg-u": return "unverified"
  if name == "selfdomgx": return "exact"
  if name == "selfdomgw": return "exact"
  return "-"

def bench_csv(path, sizes=(40, 160, 640), steps_per_size=4000, seeds=3):
  #machine-readable benchmark sweep: >=3 seeds per configuration so the
  #table generator (dom/dom_results_tables.py) can report median and
  #min-max dispersion, and can regenerate the paper's Tables 2 and 3
  #(tab:red640 / tab:general) directly from this raw data.  Every timed run
  #ends with the offline oracle (replay's end-of-run check), same as the
  #printed benchmarks.  General families run BOTH selfdomg modes as explicit
  #drivers (selfdomg-v / selfdomg-u); on the reducible families verification
  #provably never triggers (all components singleton), so the single
  #"selfdomg" driver is recorded there with mode "verified".
  import csv
  rows = []
  def emit(family, n, s, ops, drivers):
    ndel = sum(1 for op, _, _ in ops if op == "rem")
    times = {name: replay(name, 1, ops) for name in drivers}
    base = times["sgl"][1]
    for name in drivers:
      ta, tr = times[name]
      rows.append({"family": family, "n": n, "seed": s, "driver": name,
                   "mode": _driver_mode(name),
                   "ops": len(ops), "dels": ndel, "add_s": f"{ta:.6f}",
                   "rem_s": f"{tr:.6f}", "total_s": f"{ta+tr:.6f}",
                   "us_per_del": f"{1e6*tr/max(1,ndel):.2f}",
                   "rem_over_sgl": f"{tr/base:.4f}"})
    print(f"bench_csv: {family} n={n} seed{s} done ({len(ops)} ops)", flush=True)
  red = tuple(d for d in DRIVERS if d != "dfsonly")
  for n in sizes:
    for s in range(seeds):
      emit("red-mixed", n, s, B.gen_ops(1, n, steps_per_size, seed=1000 * n + s, add_prob=0.6), red)
      emit("red-teardown", n, s, gen_build_teardown(1, n, 3 * n, 1000 * n + s), red + ("esadecr",))
      emit("general-mixed", n, s, gen_ops_general(1, n, steps_per_size, seed=1000 * n + s, add_prob=0.6), GDRIVERS)
      emit("general-teardown", n, s, gen_build_teardown_general(1, n, 3 * n, 1000 * n + s), GDRIVERS)
      emit("cfglike-mixed", n, s, gen_ops_mostly_reducible(1, n, steps_per_size, seed=1000 * n + s, add_prob=0.6), GDRIVERS)
  with open(path, "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(rows[0]))
    w.writeheader(); w.writerows(rows)
  print(f"bench_csv: wrote {len(rows)} rows to {path}")
  print(f"selfdomg stats: {_G_STATS}")

def stats_general(sizes=(40, 160, 640), steps_per_size=4000, seeds=3):
  #per-scale iteration statistics of the VERIFIED general driver over the
  #same workload matrix as bench_csv's general families (same seeds/traces):
  #replays selfdomg-v alone and prints the _G_STATS delta per size, so the
  #paper's per-scale statistics (full-path deletions, non-monotone moves,
  #overshoot, verifications) are attributable to one shipped command and are
  #not conflated across scales or modes.
  maxkeys = ("maxscc", "maxsweep", "maxsettle", "maxovershoot")
  for n in sizes:
    for k in maxkeys: _G_STATS[k] = 0 #per-size maxima
    before = dict(_G_STATS)
    for s in range(seeds):
      replay("selfdomg-v", 1, gen_ops_general(1, n, steps_per_size, seed=1000 * n + s, add_prob=0.6))
      replay("selfdomg-v", 1, gen_build_teardown_general(1, n, 3 * n, 1000 * n + s))
      replay("selfdomg-v", 1, gen_ops_mostly_reducible(1, n, steps_per_size, seed=1000 * n + s, add_prob=0.6))
    delta = {k: _G_STATS[k] - before[k] for k in _G_STATS}
    for k in maxkeys: delta[k] = _G_STATS[k]
    print(f"stats_general n={n} ({seeds} seeds, verified mode): {delta}", flush=True)

def verify_record_fiber_deadline_charge(seed=99001, samples=1800):
  """Falsify or support a lazy exact-deadline charge at fiber granularity.

  A tempting replacement for the inverse Cartesian reporter keeps every
  dormant record fiber in a target-local heap at its last exact constrained
  pair value.  Values are lower bounds after a deletion, so a stale minimum
  can be recomputed lazily.  The hoped-for global charge would say that only
  O(n) *distinct fibers* can acquire a larger constrained value per input
  deletion (or, more strongly, that their aggregate positive variation is
  O(mn)).

  This checker searches directly for the local obstruction.  It enumerates
  all internally vertex-disjoint simple path pairs in small unit digraphs,
  computes the exact constrained value of every surviving last arc before
  and after one deletion, and counts distinct endpoint fibers whose value
  rises simultaneously at one head.  Parallel copies are deliberately
  absent, so every last arc is already a separate complete endpoint fiber.
  """
  from itertools import combinations
  import random

  INF = 10 ** 9

  def paths_to(n, edges, live, target):
    out = [[] for _ in range(n)]
    for index, (u, v) in enumerate(edges):
      if live & (1 << index):
        out[u].append((index, v))
    paths = []
    stack = [(0, (0,), (), frozenset())]
    while stack:
      u, vertices, arc_word, used = stack.pop()
      if u == target:
        paths.append((
            len(arc_word), arc_word[-1],
            frozenset(vertices[1:-1]), used))
        continue
      for index, v in out[u]:
        if v in vertices:
          continue
        stack.append((
            v, vertices + (v,), arc_word + (index,), used | {index}))
    return paths

  def forced_values(n, edges, live):
    answer = [{} for _ in range(n)]
    for target in range(1, n):
      paths = paths_to(n, edges, live, target)
      for left, right in combinations(paths, 2):
        if left[2] & right[2] or left[3] & right[3]:
          continue
        value = left[0] + right[0]
        for last in (left[1], right[1]):
          old = answer[target].get(last, INF)
          if value < old:
            answer[target][last] = value
    return answer

  def distances(n, edges, live):
    out = [[] for _ in range(n)]
    for index, (u, v) in enumerate(edges):
      if live & (1 << index):
        out[u].append(v)
    answer = [INF] * n
    answer[0] = 0
    queue = [0]
    for u in queue:
      for v in out[u]:
        if answer[v] == INF:
          answer[v] = answer[u] + 1
          queue.append(v)
    return tuple(answer)

  rng = random.Random(seed)
  checked = rising_events = 0
  max_rising = 0
  first_multi = None
  max_unchanged_rising = 0
  first_unchanged_multi = None
  for _ in range(samples):
    n = rng.randint(5, 8)
    edges = []
    for u in range(n):
      for v in range(1, n):
        if u != v and rng.random() < 0.34:
          edges.append((u, v))
    if len(edges) > 18:
      rng.shuffle(edges)
      edges = edges[:18]
    full = (1 << len(edges)) - 1
    before = forced_values(n, edges, full)
    before_dist = distances(n, edges, full)
    for dead in range(len(edges)):
      after_live = full ^ (1 << dead)
      after = forced_values(n, edges, after_live)
      after_dist = distances(n, edges, after_live)
      for target in range(1, n):
        rising = tuple(sorted(
            index for index, old in before[target].items()
            if index != dead
            and index in after[target]
            and after[target][index] > old
        ))
        checked += 1
        if not rising:
          continue
        rising_events += 1
        max_rising = max(max_rising, len(rising))
        if len(rising) > 1 and first_multi is None:
          first_multi = (
              n, tuple(edges), dead, target, rising,
              tuple((index, before[target][index],
                     after[target][index]) for index in rising))
        unchanged_rising = tuple(
            index for index in rising
            if before_dist[edges[index][0]] ==
               after_dist[edges[index][0]]
            and before_dist[target] == after_dist[target]
        )
        max_unchanged_rising = max(
            max_unchanged_rising, len(unchanged_rising))
        if len(unchanged_rising) > 1 and first_unchanged_multi is None:
          first_unchanged_multi = (
              n, tuple(edges), dead, target, unchanged_rising,
              tuple((index, before[target][index],
                     after[target][index]) for index in unchanged_rising))

  print("record-fiber forced-deadline charge:")
  print(f"  {checked} deletion/head checks; {rising_events} had a "
        "surviving constrained value rise")
  print(f"  maximum simultaneously rising distinct endpoint fibers at one "
        f"head: {max_rising}")
  if first_multi is None:
    print("  no multi-fiber event found (finite evidence only)")
  else:
    print("  first multi-fiber event:", first_multi)
    print("  therefore record-fiber compression alone does not make "
          "deadline changes cap one")
  print("  maximum simultaneous rising fibers with unchanged endpoint "
        f"distance records: {max_unchanged_rising}")
  if first_unchanged_multi is None:
    print("  no unchanged-record multi-fiber event found "
          "(finite evidence only)")
  else:
    print("  first unchanged-record multi-fiber event:",
          first_unchanged_multi)
    print("  therefore even explicit record admissions do not reduce every "
          "dormant deadline strike to one fiber")

def bench_general(sizes=(40, 80, 160, 320), steps_per_size=4000, seeds=2):
  #general (irreducible-heavy) workloads: only the general-capable drivers
  for n in sizes:
    for s in range(seeds):
      run_config(1, gen_ops_general(1, n, steps_per_size, seed=1000 * n + s, add_prob=0.6), f"general-mixed n={n} seed{s}", drivers=GDRIVERS)
    for s in range(seeds):
      run_config(1, gen_build_teardown_general(1, n, 3 * n, 1000 * n + s), f"general-teardown n={n} seed{s}", drivers=GDRIVERS)
    for s in range(seeds):
      run_config(1, gen_ops_mostly_reducible(1, n, steps_per_size, seed=1000 * n + s, add_prob=0.6), f"cfglike-mixed n={n} seed{s}", drivers=GDRIVERS)
  print(f"selfdomg stats: {_G_STATS}")

if __name__ == "__main__":
  import sys
  if "--verify-selfdom" in sys.argv: verify_selfdom()
  elif "--verify-selfdomg" in sys.argv: verify_selfdomg()
  elif "--verify-selfdomgx" in sys.argv: verify_selfdomgx()
  elif "--verify-large-dependency-scc" in sys.argv: verify_large_dependency_scc()
  elif "--verify-selfdomgw" in sys.argv: verify_selfdomgw()
  elif "--verify-certvar" in sys.argv: verify_certvar()
  elif "--verify-freeze" in sys.argv: verify_witness_freeze()
  elif "--verify-dismiss" in sys.argv: verify_witness_dismiss()
  elif "--verify-phi-lb" in sys.argv: verify_phi_lb()
  elif "--verify-fallback-density" in sys.argv: verify_fallback_density()
  elif "--verify-fallback-counterexample" in sys.argv:
    verify_fallback_counterexample()
  elif "--verify-sparse-confirm" in sys.argv:
    verify_sparse_confirm()
  elif "--verify-causal-token-obstruction" in sys.argv:
    verify_causal_token_obstruction()
  elif "--verify-incident-core-obstruction" in sys.argv:
    verify_incident_core_obstruction()
  elif "--verify-persistent-token-candidate" in sys.argv:
    verify_persistent_token_candidate()
  elif "--verify-bounded-use-token-candidate" in sys.argv:
    verify_bounded_use_token_candidate()
  elif "--verify-single-relocation-candidate" in sys.argv:
    verify_single_relocation_candidate()
  elif "--verify-repair-distance-candidate" in sys.argv:
    verify_repair_distance_candidate()
  elif "--verify-monotone-history-candidate" in sys.argv:
    verify_monotone_history_candidate()
  elif "--verify-oriented-token-candidate" in sys.argv:
    verify_oriented_token_candidate()
  elif "--verify-oriented-token-counterexample" in sys.argv:
    verify_oriented_token_candidate()
  elif "--verify-es-level-exchange-candidate" in sys.argv:
    verify_es_level_exchange_candidate()
  elif "--verify-two-fault-certificate-epoch" in sys.argv:
    verify_two_fault_certificate_epoch()
  elif "--verify-sink-extension-fault-layer" in sys.argv:
    verify_sink_extension_fault_layer()
  elif "--verify-capped-flame-exchange" in sys.argv:
    verify_capped_flame_exchange()
  elif "--verify-shortest-flame-cursor-candidate" in sys.argv:
    verify_shortest_flame_cursor_candidate()
  elif "--verify-shared-residual-reparenting" in sys.argv:
    verify_shared_residual_reparenting()
  elif "--verify-three-bank-union-support" in sys.argv:
    verify_three_bank_union_support()
  elif "--verify-migration-label-staircase" in sys.argv:
    verify_migration_label_staircase()
  elif "--verify-blocker-group-amplification" in sys.argv:
    verify_blocker_group_amplification()
  elif "--verify-lazy-fiber-heap-amplification" in sys.argv:
    verify_lazy_fiber_heap_amplification()
  elif "--verify-lazy-endpoint-bundle-heap-amplification" in sys.argv:
    verify_lazy_endpoint_bundle_heap_amplification()
  elif "--verify-flame-winning-group-return" in sys.argv:
    verify_flame_winning_group_return()
  elif "--verify-causal-cartesian-repartition" in sys.argv:
    verify_causal_cartesian_repartition()
  elif "--verify-causal-fragment-migration" in sys.argv:
    verify_causal_fragment_migration()
  elif "--verify-causal-record-fibers" in sys.argv:
    verify_causal_record_fibers()
  elif "--verify-historical-family-refinement" in sys.argv:
    verify_historical_family_refinement()
  elif "--verify-global-residual-migration" in sys.argv:
    verify_global_residual_migration()
  elif "--verify-optimum-status-migration-amplification" in sys.argv:
    verify_optimum_status_migration_amplification()
  elif "--verify-noncoloop-product-locality" in sys.argv:
    verify_noncoloop_product_locality()
  elif "--verify-old-family-contraction-projection" in sys.argv:
    verify_old_family_contraction_projection()
  elif "--verify-record-fiber-deadline-charge" in sys.argv:
    verify_record_fiber_deadline_charge()
  elif "--verify-local-fallback" in sys.argv:
    verify_local_fallback()
  elif "--verify-divcert" in sys.argv: verify_divcert()
  elif "--verify-dagnca" in sys.argv: verify_dagnca()
  elif "--verify-treesgl" in sys.argv: verify_treesgl()
  elif "--verify-fallback" in sys.argv: verify_fallback()
  elif "--verify-unreach" in sys.argv: verify_unreach()
  elif "--verify-baselines" in sys.argv: verify_baselines()
  elif "--bench-csv" in sys.argv:
    import os
    out = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))),
                       "dom", "data", "dom_bench_results.csv")
    os.makedirs(os.path.dirname(out), exist_ok=True)
    bench_csv(out)
  elif "--stats-general" in sys.argv: stats_general()
  elif "--bench640" in sys.argv: bench(sizes=(640,))
  elif "--bench-general" in sys.argv: bench_general()
  elif "--bench-general640" in sys.argv: bench_general(sizes=(640,))
  else:
    verify_mode()
    bench()
