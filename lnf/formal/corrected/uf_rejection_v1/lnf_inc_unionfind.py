"""Union-Find-driven LNF: the classical near-linear static algorithm, plus a
provably-sound insertion-only fast path, plus a budgeted hybrid that forces a
full rebuild before the accumulated fast-path patching can ever cost asymptotically
more than periodic full recomputation.

Context (see also lnf_dom.py, whose module docstring records the sibling
construction): a prior review of this codebase's options for an asymptotically
faster fully dynamic LNF concluded three things, which this file exists to make
concrete and testable rather than leave as a claim:
  1. Tarjan's classical O((n+m) alpha(n)) STATIC loop-finding algorithm is already
     implemented in this repository (lnf_offline.do_tarjan_loops) using
     graph.DisjointSet -- this file reuses that exact algorithm as the rebuild
     primitive (forked only to also return the live DisjointSet, see
     _full_uf_sweep, since do_tarjan_loops discards it after computing).
  2. A FULLY dynamic (insert AND delete) union-find-based algorithm below
     O(n+m) recompute per operation remains a CONJECTURE, not something this file
     claims to deliver. The reason is structural, not a missing trick: Tarjan's
     algorithm processes headers in reverse-DFS-postorder, and by the time header w
     is reached, every vertex that will end up in w's body has ALREADY been merged
     into its own (correct, final) representative -- that processing-order
     guarantee is exactly what makes a single global `lp.find` safe to use as
     "the current innermost header" with no extra bookkeeping. An incremental
     algorithm has no such guarantee: it must repeatedly ask "what does xs resolve
     to, relative to a boundary head that is NOT necessarily the outermost thing xs
     has ever been merged into" -- a HEAD-RELATIVE query plain union-find cannot
     answer, because path compression collapses straight to the global root and
     throws the intermediate structure away. (This is exactly the failure mode
     lnf_dom.py's own find_loop_head bugs took several rounds of oracle-driven
     debugging to get right using an EXPLICIT parent-chain, precisely because that
     representation keeps what union-find discards.) Plain union-find therefore
     supports growing a body (more unions) but never supports the general
     "re-derive relative to an arbitrary head" query dynamic repair needs, and it
     fundamentally cannot un-merge on deletion at all.
  3. What union-find DOES support soundly, without any of the above, is pure
     GROWTH: extending an ALREADY-CORRECT, UNTOUCHED loop body by unioning more
     vertices into it, using the SAME processing discipline the static algorithm
     itself relies on (only ever touching vertices that are either already
     correctly classified or being classified for the first time, in an order
     where nothing gets union'd before its own dependencies are). This file
     implements exactly that as the fast path, with an explicit DRY RUN that
     verifies the discipline holds before committing a single union -- so a case
     the fast path cannot safely handle falls back to a full rebuild rather than
     ever mutating the union-find structure unsoundly. Deletions always rebuild.
  4. The BUDGETED HYBRID (UFHybridLNF) is the "provable sure-win" this analysis
     converged on: because it forces a rebuild once accumulated fast-path work
     since the last rebuild exceeds rebuild_factor times the graph's size, its
     total cost over any operation sequence is never worse than a constant factor
     above rebuilding after every rebuild_factor-th operation -- i.e. it is
     asymptotically NO WORSE than a naive fixed-period rebuild schedule, and
     strictly better whenever the fast path actually applies (the common case:
     ordinary loop-extending insertions with no re-hang). See UFHybridLNF's
     docstring for the precise accounting.

Scope: REDUCIBLE graphs only, matching lnf_red.py and lnf_dom.py's own scoping
choice, for the same reason: this file's correctness rests entirely on the
proven Tarjan/DisjointSet algorithm and its own escape-detection test
(dfs.do_isAncestor failing during a reachUnder walk = a second entry = reject),
not on any new irreducibility theory.

Two real bugs surfaced by verify_uf_hybrid's oracle cross-check are worth
recording, since they are exactly the class of mistake point 2 above warns
against -- both slipped past hand review and were only caught empirically:
(a) an early version accepted a plain forward/cross edge with NO check at all
whenever its target had no established header, but never checked whether the
target ALREADY belonged to one that the edge's source falls outside of --
lnf_red.py's own dispatch has this exact guard and this file had simply dropped
it; (b) the guard's "does the edge's target already have a header" test used
`lp.find(y)` (global union-find representative) instead of `loopParent[y]`
(y's own immediate header) -- for a vertex nested several loops deep these
differ, and using the global one silently validated an edge against the wrong
(outer) loop's boundary while actually violating an INNER loop's. Both are
now cross-checked on every accepted AND every rejected edge (verify_uf_hybrid
replays every rejection through lnf_offline.do_tarjan_is_reducible, mirroring
lnf_verify.py's own REJECTION_CROSSCHECK discipline, precisely because a
harness that only checks acceptances cannot see a false rejection either).

Timing (lnf_bench_compare.py): confirms point 2 empirically -- no breakthrough.
Across n in [20, 640] and both a mixed (~40% delete) and an insert-heavy (5%
delete) reachable-model workload, UFHybridLNF was consistently 2-5.5x SLOWER
than lnf_red.py's pure DFS-substrate LNF maintenance, with `rebuilds` accounting
for 45-80% of all operations even in the insert-heavy case (delete_edge always
rebuilds by design; the fast path also declines -- correctly -- on every
tree-edge/re-hang insertion, which is common at these sizes). rebuild_factor
tuning shifts the rebuild-vs-fast-path mix (confirmed live, not dead code: see
verify_uf_hybrid's own counters) but does not change this conclusion -- the
fast path's applicability, not the budget threshold, is the bottleneck.

Semi-dynamic (insert-only) isolation (lnf_bench_insertonly.py): the mixed-workload
number above conflates two different costs -- growing the VERTEX SET (every new
vertex is discovered via >=1 DFS tree edge, and insert_edge unconditionally
rebuilds on any tree-edge/re-hang, so vertex growth alone forces one rebuild per
vertex regardless of delete_prob, reproducing Theta(n^2) total cost, the SAME
order as naively recomputing from scratch after every insertion) versus adding
edges among an ALREADY-FIXED vertex set (the actual regime the fast path targets).
Isolating the latter -- build a skeleton untimed, then time only extra edge
insertions among existing vertices, n in [20, 640] -- still does NOT recover a
breakthrough: the fast path applies to only ~25-31% of extra edges (FOREIGN
rejections dominate: a cross/back edge landing in an already-established loop
whose relationship to the current head plain union-find's global `find` cannot
resolve, per the module's own point 2 -- this is not a vertex-growth artifact,
it is exactly the head-relative-query limitation), UFHybridLNF stayed 4.1-5.8x
slower than lnf_red.py per extra edge, and -- the decisive part -- that ratio
WORSENED as n grew (4.07x at n=20 to 5.84x at n=640) rather than converging,
which is the opposite of what an asymptotic separation in UFHybridLNF's favor
would look like. It does beat the trivial "recompute everything from scratch on
every edge" baseline by roughly 2x at n=640, confirming the budget accounting
claim in point 4 (no worse than periodic full rebuild) -- but lnf_red.py's own
incremental algorithm beats that same trivial baseline by ~11x at the same size,
so "better than the naive baseline" and "asymptotically competitive with the
existing incremental algorithm" are not the same claim, and only the first holds.
"""
import os as _os, sys as _sys
_HERE = _os.path.dirname(_os.path.abspath(__file__))
for _p in (_HERE, _os.path.dirname(_HERE)):
  if _p not in _sys.path: _sys.path.insert(0, _p)
del _os, _sys, _HERE, _p
import graph
import dfs
from lnf_common import NONHEADER, REDUCIBLE, IRREDUCIBLE, SELF

def _full_uf_sweep(pred, dfs_tree, dfs_int, dfs_revint):
  #Fork of lnf_offline.do_tarjan_loops that also returns the live DisjointSet, so
  #a caller can keep extending it incrementally instead of discarding it -- the
  #sweep itself is verbatim (same reverse-postorder pass, same escape test), not
  #reproven here; it is this file's REBUILD primitive, reused as ground truth.
  loopParent, looptype = {x: 0 for x in pred}, {x: NONHEADER for x in pred}
  loopParent[0] = 0; looptype[0] = NONHEADER
  lp = graph.DisjointSet(pred.keys())
  for widx in reversed(dfs_revint):
    w = dfs_revint[widx]
    if w == 0 or dfs_int[w][1] == widx: continue
    loopBody = set()
    worklist = {lp.find(y) for y in pred[w] if dfs.do_isBackEdge(dfs_tree, dfs_int, y, w)}
    if w in worklist: worklist.remove(w); looptype[w] = SELF
    if len(worklist) != 0: looptype[w] = REDUCIBLE
    while len(worklist) != 0:
      x = worklist.pop()
      loopBody.add(x)
      for z in pred[x]:
        if z == x or dfs.do_isBackEdge(dfs_tree, dfs_int, z, x): continue
        zprime = lp.find(z)
        if not dfs.do_isAncestor(dfs_int, w, zprime): raise ValueError("Irreducible")
        if not zprime in loopBody and zprime != w and not zprime in worklist:
          worklist.add(zprime)
    for z in loopBody:
      loopParent[z] = w
      lp.union(w, z, True)
  return lp, loopParent, looptype

def _snapshot_dfs(dfs_tree, dfs_int, dfs_revint):
  return ({x: list(y) for x, y in dfs_tree.succ.items()}, dict(dfs_tree.pred),
          list(dfs_tree.root_succ), dict(dfs_tree.level) if dfs_tree.use_depth else None,
          {x: list(y) for x, y in dfs_int.items()}, dict(dfs_revint))
def _restore_dfs(snap, dfs_tree, dfs_int, dfs_revint):
  tsucc, tpred, root_succ, level, ints, revints = snap
  dfs_tree.succ.clear(); dfs_tree.succ.update({x: list(y) for x, y in tsucc.items()})
  dfs_tree.pred.clear(); dfs_tree.pred.update(tpred)
  dfs_tree.root_succ[:] = root_succ
  if level is not None: dfs_tree.level.clear(); dfs_tree.level.update(level)
  dfs_int.clear(); dfs_int.update({x: list(y) for x, y in ints.items()})
  dfs_revint.clear(); dfs_revint.update(revints)

def _snapshot_uf_insertion(h):
  # Capture before auto-registration. Keep original objects and mutable row
  # references as well as values: a failed rebuild replaces the live DFS refs,
  # and a dry run can path-compress the OLD union-find through find().
  tree, ints, rev = h.dfs_tree, h.dfs_int, h.dfs_revint
  return (tree, ints, rev, _snapshot_dfs(tree, ints, rev),
          dict(tree.succ), dict(ints), h.lp, dict(h.lp.djs_forest),
          [(item, item.parent, item.rank) for item in h.lp.djs_forest.values()],
          h.loopParent, dict(h.loopParent), h.looptype, dict(h.looptype),
          h.loopcounts, list(h.loopcounts), h.work, h.last_size)

def _restore_uf_insertion(h, saved):
  (tree, ints, rev, snap, child_rows, interval_rows, lp, forest, links,
   parents, parent_values, types, type_values, counts, count_values,
   work, last_size) = saved
  tsucc, tpred, roots, level, int_values, rev_values = snap
  # Restore saved references before values; reuse original mutable rows.
  h.dfs_tree, h.dfs_int, h.dfs_revint = tree, ints, rev
  for n, row in child_rows.items(): row[:] = tsucc[n]
  tree.succ.clear(); tree.succ.update(child_rows)
  tree.pred.clear(); tree.pred.update(tpred)
  tree.root_succ[:] = roots
  if level is not None: tree.level.clear(); tree.level.update(level)
  for n, row in interval_rows.items(): row[:] = int_values[n]
  ints.clear(); ints.update(interval_rows)
  rev.clear(); rev.update(rev_values)
  h.lp = lp
  lp.djs_forest.clear(); lp.djs_forest.update(forest)
  for item, parent, rank in links: item.parent, item.rank = parent, rank
  h.loopParent, h.looptype, h.loopcounts = parents, types, counts
  parents.clear(); parents.update(parent_values)
  types.clear(); types.update(type_values)
  counts[:] = count_values
  h.work, h.last_size = work, last_size

class UFHybridLNF:
  """Fully dynamic reducible LNF: union-find fast path for the common insertion
  case, full O(n+m) Tarjan/DisjointSet rebuild for everything else (re-hangs,
  ambiguous merges, and every deletion).

  Budget accounting (the "never slower than rebuild" guarantee): `work` counts
  actual operations performed since the last rebuild (each fast-path insertion
  adds a small constant-ish amount -- the size of its dry-run body -- to `work`;
  each fallback rebuild resets `work` to 0 after paying its own O(n+m) cost).
  `_maybe_rebuild` forces a rebuild once `work` exceeds `rebuild_factor *
  last_size` (the graph's size at the previous rebuild). Consequence: between any
  two consecutive forced rebuilds, this hybrid does at most
  `rebuild_factor * last_size` units of fast-path work plus one rebuild
  (O(last_size)) -- i.e. O((rebuild_factor + 1) * last_size) total, which is
  asymptotically no worse than a fixed schedule that simply rebuilds from scratch
  every `rebuild_factor` operations (the naive "sure-win" baseline), and strictly
  cheaper whenever fast-path insertions actually apply, which they do for the
  common case of ordinary loop-extending edges. This is a real, checkable
  accounting identity (see verify_uf_hybrid's counters), not an asymptotic claim
  about the union-find fast path's OWN complexity -- that piece is O(alpha(n))
  amortized per successful fast-path call, standard union-find analysis, but this
  file makes no claim about how OFTEN the fast path applies on an adversarial
  sequence; rebuild_factor is exactly the safety valve for when it doesn't.
  """
  def __init__(self, root, rebuild_factor=8):
    self.root = root
    self.rebuild_factor = rebuild_factor
    self.succ = {root: set()}
    self.pred = {root: set()}
    self.rebuilds = self.fast_path_ops = self.fallback_ops = self.rejected_ops = 0
    self._rebuild()

  def _rebuild(self):
    self.dfs_tree, self.dfs_int, self.dfs_revint = dfs.do_dfs([self.root], self.succ)
    self.lp, self.loopParent, self.looptype = _full_uf_sweep(self.pred, self.dfs_tree, self.dfs_int, self.dfs_revint)
    from collections import Counter
    c = Counter(self.looptype.values())
    self.loopcounts = [c.get(SELF, 0), c.get(REDUCIBLE, 0), c.get(IRREDUCIBLE, 0)]
    self.work = 0
    self.last_size = max(1, len(self.succ) + sum(len(s) for s in self.succ.values()))
    self.rebuilds += 1

  def _maybe_rebuild(self):
    if self.work > self.rebuild_factor * self.last_size: self._rebuild()

  def add_node(self, n):
    self.succ[n] = set(); self.pred[n] = set()
    dfs.add_node_dfs(self.dfs_tree, self.dfs_int, self.dfs_revint, n)
    self.loopParent[n] = 0; self.looptype[n] = NONHEADER
    self.lp.makeSet(n)
    self.work += 1

  def remove_node(self, n):
    #matches this codebase's reachable-model convention: only ever called on a
    #vertex already confirmed graph-isolated (no incident edges either way)
    dfs.remove_node_dfs(self.dfs_tree, self.dfs_int, self.dfs_revint, n)
    del self.succ[n]; del self.pred[n]
    del self.loopParent[n]; del self.looptype[n]
    self.lp.delSet(n)
    self.work += 1

  def _dry_run_extend(self, head, seeds):
    #Read-only: verifies seeds and everything transitively reachable under them
    #can be safely absorbed into head's body WITHOUT touching a vertex already
    #committed to a DIFFERENT established header, and without escaping head's DFS
    #subtree (the standard reachUnder walk _full_uf_sweep itself performs, just
    #run here on a fresh candidate set before any union is committed). Returns
    #("OK", body) | ("ESCAPE", None) | ("FOREIGN", None). Never calls lp.union.
    body, worklist = set(), set(seeds)
    while len(worklist) != 0:
      v = worklist.pop()
      rv = self.lp.find(v)
      if rv == head or rv in body: continue
      #rv is a PROTECTED established header (REDUCIBLE specifically -- a bare
      #SELF has no multi-vertex body to protect, same distinction insert_edge's
      #own dispatch makes): union-find's global find gives no way to tell whether
      #rv's existing body nests safely under head or not (the head-relative query
      #plain union-find cannot answer -- see module docstring); defer to a full
      #rebuild. This must fire even when rv == v (rv not yet merged with
      #anything else, but ALREADY itself a header): an earlier version of this
      #check required rv != v, which missed exactly that case and let a
      #committed union silently drag rv's whole existing body along with it
      #(verify_uf_hybrid caught the resulting false acceptance).
      if self.looptype.get(rv, NONHEADER) == REDUCIBLE:
        return "FOREIGN", None
      if not dfs.do_isAncestor(self.dfs_int, head, rv): return "ESCAPE", None
      body.add(rv)
      for w in self.pred[rv]:
        if w == rv or dfs.do_isBackEdge(self.dfs_tree, self.dfs_int, w, rv): continue
        worklist.add(w)
    return "OK", body

  def insert_edge(self, x, y, irreducible_is_error=True):
    """x, y are auto-registered via add_node if new (unlike lnf_red.py/lnf_dom.py,
    where node lifecycle is entirely the caller's job -- this file owns it so a
    rejection can cleanly undo exactly what this call added). Returns True/False
    on acceptance/rejection (or raises if irreducible_is_error); a rejection
    leaves succ/pred/the DFS tree/loop state -- INCLUDING any vertex this same
    call newly registered -- bit-for-bit back to its pre-call value.
    """
    saved = _snapshot_uf_insertion(self)
    # Deduplicate x == y before registration; record original memberships.
    newly_added = list(dict.fromkeys(n for n in (x, y) if n not in self.succ))
    had_succ = x in self.succ and y in self.succ[x]
    had_pred = y in self.pred and x in self.pred[y]
    for n in newly_added: self.add_node(n)
    self.succ[x].add(y); self.pred[y].add(x)
    dfs.do_inc_add_edge_dfs(self.succ, self.dfs_tree, self.dfs_int, self.dfs_revint, x, y)
    def reject():
      if not had_succ: self.succ[x].discard(y)
      if not had_pred: self.pred[y].discard(x)
      # Registration introduced only these graph keys, now edge-isolated.
      # Do not run remove_node on a snapshot captured before registration.
      for n in reversed(newly_added):
        del self.succ[n]; del self.pred[n]
      _restore_uf_insertion(self, saved)
      self.rejected_ops += 1
      if not irreducible_is_error: return False
      raise ValueError("Irreducible")
    def fallback():
      #always correct (Tarjan's own algorithm is the authority): a raised
      #ValueError here means genuinely irreducible; anything else means accepted,
      #and the state now already reflects it (the rebuild recomputed from
      #scratch over succ/pred, which already include the new edge)
      self.fallback_ops += 1
      cost = self.last_size
      try:
        self._rebuild()
      except ValueError:
        return reject()
      self.work += cost
      self._maybe_rebuild()
      return True
    if x == y:
      if self.looptype[x] == NONHEADER: self.looptype[x] = SELF; self.loopcounts[0] += 1
      self.work += 1
      self._maybe_rebuild()
      return True
    if self.dfs_tree.pred[y] == x: #tree-edge / re-hang: outside the fast path's
      #discipline (see module docstring point 2) -- rebuild
      return fallback()
    if dfs.do_isBackEdge(self.dfs_tree, self.dfs_int, x, y):
      head = y
    else:
      #forward or cross edge (do_isForwardEdge / do_isCrossEdge): mirrors
      #lnf_red.py's do_inc_reducible_tarjan_lnf's own combined forward/cross
      #dispatch, which tests loopheaders[y] -- y's OWN IMMEDIATE recorded header
      #-- not a globally-resolved representative. hy MUST be self.loopParent[y]
      #here, not self.lp.find(y): an earlier version of this file used lp.find,
      #which for a vertex nested several loops deep resolves all the way to the
      #OUTERMOST header, collapsing exactly the head-relative distinction this
      #check needs (verify_uf_hybrid caught the resulting false acceptance: an
      #edge straight into an INNER loop's body, bypassing its own immediate
      #header, read as safe because the OUTER header's ancestor test happened to
      #pass). If y already belongs to hy's loop and x sits OUTSIDE hy's DFS
      #subtree, this edge is a second entry into hy's loop from the outside --
      #reject, regardless of forward/cross. Otherwise: a plain forward edge needs
      #no further work (x, being inside hy's subtree, was already accounted for
      #when hy's body was discovered); a cross edge into an UNCLASSIFIED y is
      #equally trivial; only a cross edge into an established hy that x newly
      #reaches needs the same dry-run extension the back-edge case uses.
      hy = self.loopParent.get(y, 0)
      #REDUCIBLE specifically, not "hy != 0" alone, though the two happen to
      #coincide (loopParent only ever points at a REDUCIBLE header once
      #committed) -- kept explicit as a defense-in-depth cross-check.
      hy_established = hy != 0 and self.looptype.get(hy, NONHEADER) == REDUCIBLE
      if hy_established and not dfs.do_isAncestor(self.dfs_int, hy, x): return reject()
      is_cross = dfs.do_isCrossEdge(self.dfs_int, x, y)
      if not is_cross or not hy_established:
        self.work += 1; self._maybe_rebuild(); return True
      head = hy
    verdict, body = self._dry_run_extend(head, {x})
    if verdict == "ESCAPE": return reject()
    if verdict == "FOREIGN": return fallback()
    for v in body: self.lp.union(head, v, True); self.loopParent[v] = head
    if self.looptype[head] == NONHEADER or self.looptype[head] == SELF:
      if self.looptype[head] == SELF: self.loopcounts[0] -= 1
      self.looptype[head] = REDUCIBLE
      self.loopcounts[1] += 1
    self.fast_path_ops += 1
    self.work += max(1, len(body))
    self._maybe_rebuild()
    return True

  def delete_edge(self, x, y):
    """Precondition: (x, y) already removed from succ/pred by the caller (matches
    lnf_red.py's own convention). ALWAYS rebuilds -- see module docstring point 2
    for why plain union-find cannot un-merge; this is the honest, tested boundary,
    not a missing optimization. Never rejects (removing an edge from an already-
    reducible graph cannot make it irreducible).
    """
    self.fallback_ops += 1
    cost = self.last_size
    self._rebuild()
    self.work += cost
    self._maybe_rebuild()

# ── self-test: cross-check against lnf_offline.do_tarjan_loops on random reducible
# ── sequences (independent oracle instance, same discipline as lnf_dom.py).
def _reachable_from(succ, root):
  seen, stack = {root}, [root]
  while len(stack) != 0:
    x = stack.pop()
    for y in succ[x]:
      if not y in seen: seen.add(y); stack.append(y)
  return seen
def _crosscheck_rejected_add(succ, pred, root, a, b):
  #REJECTION_CROSSCHECK, matching lnf_verify.py's own _crosscheck_rejected_add:
  #a rejection is only meaningful if the offline oracle independently agrees the
  #post-insertion graph is irreducible. Without this, "verify against the oracle"
  #only ever checked ACCEPTED edges -- a systematic FALSE rejection (refusing an
  #edge that is actually fine) would sail through unnoticed, since the harness
  #never replayed a rejected edge to ask whether the refusal was warranted.
  import lnf_offline
  succ2 = {k: set(v) for k, v in succ.items()}
  pred2 = {k: set(v) for k, v in pred.items()}
  succ2[a].add(b); pred2[b].add(a)
  dfs_tree, dfs_int, dfs_revint = dfs.do_dfs([root], succ2)
  if lnf_offline.do_tarjan_is_reducible(pred2, dfs_tree, dfs_int, dfs_revint):
    raise ValueError("insertion rejection FALSE POSITIVE", a, b, {x: sorted(y) for x, y in succ.items()})
def verify_uf_hybrid(seeds=200, steps=150, maxnodes=9, seed0=0, rebuild_factor=8):
  import random, lnf_offline
  root = 1
  ops = [0, 0, 0, 0] #accepted adds, rejected (would-be-irreducible) adds, removes, total rebuilds
  for s in range(seed0, seed0 + seeds):
    rng = random.Random(s)
    h = UFHybridLNF(root, rebuild_factor=rebuild_factor)
    next_node = 2
    def check(op):
      _dfs_tree, _dfs_int, _dfs_revint = dfs.do_dfs([root], h.succ)
      oracle_parent, oracle_type = lnf_offline.do_tarjan_loops(h.pred, _dfs_tree, _dfs_int, _dfs_revint)
      oracle_parent = {v: p for v, p in oracle_parent.items() if v != 0}
      oracle_type = {v: t for v, t in oracle_type.items() if v != 0}
      cur_parent = {v: h.loopParent[v] for v in h.loopParent if v != 0}
      cur_type = {v: h.looptype[v] for v in h.looptype if v != 0}
      if oracle_parent != cur_parent or oracle_type != cur_type:
        raise ValueError("uf_hybrid diverged from oracle", op, {x: sorted(y) for x, y in h.succ.items()},
                          (oracle_parent, oracle_type), (cur_parent, cur_type))
    for step in range(steps):
      edges = [(a, b) for a in h.succ for b in h.succ[a]]
      if len(edges) == 0 or rng.random() < 0.6:
        seen, ab = _reachable_from(h.succ, root), None
        for _ in range(30):
          a = rng.choice(sorted(seen))
          b = next_node if (next_node <= maxnodes and rng.random() < 0.3) else rng.choice(sorted(h.succ))
          if not b in h.succ or not b in h.succ[a]: ab = (a, b); break
        if ab is None: continue
        a, b = ab
        is_new_b = b not in h.succ
        if is_new_b: next_node += 1
        ok = h.insert_edge(a, b, irreducible_is_error=False)
        if ok:
          ops[0] += 1
          check(("add", a, b, s, step))
        else:
          _crosscheck_rejected_add(h.succ, h.pred, root, a, b)
          ops[1] += 1
          if is_new_b: next_node -= 1 #insert_edge auto-registers new nodes even on
            #rejection (see its docstring); undo the counter bump to match, though
            #the vertex itself stays registered (isolated) until the caller reaps it
      else:
        rng.shuffle(edges)
        picked = None
        for a, b in edges:
          h.succ[a].remove(b); h.pred[b].remove(a)
          seen = _reachable_from(h.succ, root)
          if all(x in seen or (len(h.succ[x]) == 0 and len(h.pred[x]) == 0) for x in h.succ): picked = (a, b); break
          h.succ[a].add(b); h.pred[b].add(a)
        if picked is None: continue
        a, b = picked
        h.delete_edge(a, b)
        for n in (a, b):
          if n != root and n in h.succ and len(h.pred[n]) == 0 and len(h.succ[n]) == 0:
            h.remove_node(n)
        ops[2] += 1
        check(("rem", a, b, s, step))
    ops[3] += h.rebuilds
  return ops
if __name__ == "__main__":
  print(verify_uf_hybrid())
  print("lnf_inc_unionfind: OK")
