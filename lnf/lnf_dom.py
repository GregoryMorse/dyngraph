"""Dominator-tree-driven fully dynamic LNF (reducible flow graphs only).

lnf_red.py's dynamic LNF is anchored on the maintained DFS spanning tree: loop
headers are DFS-tree ancestors of their bodies, back edges are DFS-tree-relative,
and the repair machinery (`_make_overlay`/`_rehang_repair`) walks re-hung DFS
subtrees. This module builds the SAME kind of change-bounded repair, but anchored
on the maintained DOMINATOR tree instead -- the substrate the offline oracle
`lnf_offline.sreedhar_gao_lee_loops` uses. The point of a second substrate: a
consumer that already needs a dominator tree (e.g. SSA construction) gets the loop
forest "for free" alongside it, without maintaining two separate spanning
structures, and it is a genuinely independent construction to cross-check the
DFS-tree-anchored production code against.

Substrate translation (both landmines confirmed against dfs.py/graph.py/dominators.py
before writing a line of repair logic):
  - `dfs.do_isAncestor(dfs_int, a, b)` means "a is an ancestor of b" (ancestor first).
    `graph.Tree.isAncestor(x, y)` means "y is an ancestor of x" (ancestor SECOND,
    the opposite order). `_dom_anc(dom_tree, a, b)` below normalizes to the first
    (ancestor-first) convention everywhere in this file.
  - `dfs.do_isBackEdge(dfs_tree, dfs_int, x, y)` (edge x->y, target y dominates
    source x in the DFS tree, non-tree) corresponds exactly to
    `dominators.isBackJEdge(dom_tree, x, y)` (same edge direction, same "target
    dominates source" semantics, just dominance instead of DFS-tree ancestry).

Scope: REDUCIBLE graphs only (mirrors lnf_red.py's own do_inc/dec_reducible_tarjan_lnf
scoping choice). An earlier draft of this module claimed the dominator tree alone
was enough to certify reducibility incrementally; verify_dom_lnf's own oracle
cross-check disproved that (a two-cycle between dominance-INCOMPARABLE siblings,
e.g. 1->8, 1->7->9, 8->9, 9->8: neither 8 nor 9 dominates the other, so BOTH
directions of the 8<->9 cycle classify as CROSS_J_EDGE and neither triggers the
back-J-edge repair path at all -- yet the graph is irreducible, since 8 and 9's
cycle has two independent entries, 1->8 and 7->9). Dominance genuinely cannot see
this: two graphs can share a dominator tree while differing in reducibility, which
is exactly why lnf_offline.sreedhar_gao_lee_loops's own irreducible-detection
branch tests a cross-J-edge against an ADDITIONAL, independent DFS-tree back-edge
predicate, not dominance alone (Hecht-Ullman: a graph is reducible iff, for ANY
depth-first spanning tree, every DFS-tree back edge is also a dominance back edge;
"cross-J yet DFS-back" is a direct, unconditional witness against that). So this
module maintains a companion incremental DFS tree (dfs.py, reused untouched) purely
as that auxiliary witness -- loop HEADER DISCOVERY and BODY computation stay
entirely dominance-driven (dom_tree.isAncestor, isBackJEdge/isCrossJEdge; the DFS
tree is never consulted for those), only the specific "is this cross-J edge secretly
a cycle-closer" question reads it. verify_dom_lnf's randomized cross-check (not
hand proof) is what surfaced this and two further hardening fixes worth recording
honestly: (1) the witness check on the freshly-inserted edge alone is not enough --
restructuring the dominator OR the DFS tree can reclassify an unrelated,
already-present edge into the same pattern, so inc_dom_lnf also rescans every edge
incident to whichever region either tree just restructured; (2) dominators.isCrossJEdge
is only correct as the last arm of classify_dom_edge's 3-way priority (dom edge,
then back-J, then cross-J as catch-all) -- called bare on a re-inserted edge that
already IS the dominator-tree edge, it wrongly says "cross", so every call site here
goes through the `_is_cross_j` wrapper instead, which excludes dom edges first.

Complexity / what is proven vs. tested:
  - The dominator-tree maintenance itself (dominators.inc_dom_sreedhar_gao_lee /
    dec_dom_sreedhar_gao_lee) is untouched, independently proven code reused as-is;
    this file only reads its result.
  - INSERTION: change-bounded by construction, same argument as lnf_red.py's
    _rehang_repair -- the repair only ever touches vertices in the union of (a) the
    post-update dominator subtrees rooted at every vertex whose immediate dominator
    changed, and (b) the loop headers discovered/collapsed while resolving those.
  - DELETION: the dominator-tree-restructuring part reuses the identical repair.
    The residual "dominator tree unchanged, but an edge that fed a loop's body was
    removed" case is handled by a FROM-SCRATCH re-derivation of each potentially
    affected header's body (bounded to that header's own dominator subtree, not the
    whole graph) rather than a bespoke incremental branch -- simpler to prove right
    because it appeals directly to the definitional reachUnder formula instead of a
    new invariant, at the honest cost of not being maximally change-bounded (an
    open tightening, exactly the kind of gap this codebase documents rather than
    hides -- see the irred paper's own history of exactly this kind of residue).
    Deletion never rejects (removing edges from a reducible graph cannot make it
    irreducible -- do_dec_reducible_tarjan_lnf has no raise path either).
  - Both directions are cross-checked empirically against lnf_offline.do_tarjan_loops
    (an independent, DFS-substrate, already-proven oracle) by verify_dom_lnf below,
    the same discipline every dynamic algorithm in this package is held to.

Timing (lnf_bench_compare.py, replaying byte-identical operation sequences):
this module is consistently SLOWER than lnf_red.py for LNF alone (roughly 2-5x
across n in [20, 320], mixed insert/delete workloads) -- unsurprising, since it
maintains the strictly richer dominator-tree invariant on top. The theoretically
appealing claim ("get LNF for free alongside a dominator tree you needed anyway")
does NOT hold up empirically as currently implemented: measured against the
realistic alternative of running dominators.inc/dec_dom_sreedhar_gao_lee alone
(METHOD_LNF, no LNF bookkeeping) and lnf_red.py's independent LNF maintenance
side by side as two unconnected structures, this module's fused cost was 15-75%
HIGHER than that sum across every measured size, not lower -- the LNF overlay's
own coordination overhead (moved-region rescans, the auxiliary DFS witness) is
not currently cheap enough to pay for itself. Recorded honestly as an open
question (is this an implementation gap in the overlay/rescan machinery, or an
intrinsic cost of the dual invariant?) rather than claimed as a win it isn't.
"""
import os as _os, sys as _sys
_HERE = _os.path.dirname(_os.path.abspath(__file__))
for _p in (_HERE, _os.path.dirname(_HERE)):
  if _p not in _sys.path: _sys.path.insert(0, _p)
del _os, _sys, _HERE, _p
import dfs
import dominators
from lnf_common import NONHEADER, REDUCIBLE, IRREDUCIBLE, SELF

def init_dom_lnf(root):
  #Returns (dom_tree, jsucc, dfs_tree, dfs_int, dfs_revint, loopcounts, loopheaders,
  #looptypes). The DFS triple is the auxiliary irreducibility witness described in
  #the module docstring; it is otherwise never consulted for header/body
  #computation, only maintained in lockstep via dfs.py's own proven maintenance.
  #loopheaders/looptypes carry a permanent `0` sentinel key mapping to itself
  #(matching lnf_common.init_lnf's own convention), so that a climb which lifts a
  #vertex all the way to "no header" can keep querying loopheaders[0] instead of
  #KeyError-ing on it.
  dom_tree, jsucc = dominators.init_dom(root)
  dfs_tree, dfs_int, dfs_revint = dfs.init_dfs()
  dfs.add_node_dfs(dfs_tree, dfs_int, dfs_revint, root)
  return dom_tree, jsucc, dfs_tree, dfs_int, dfs_revint, [0, 0, 0], {0: 0, root: 0}, {0: NONHEADER, root: NONHEADER}
def add_node_dom_lnf(n, loopheaders, looptypes):
  loopheaders[n] = 0
  looptypes[n] = NONHEADER
def remove_node_dom_lnf(n, loopheaders, looptypes):
  del loopheaders[n]
  del looptypes[n]

def _dom_anc(dom_tree, ancestor, v):
  #True iff `ancestor` dominates `v` (ancestor-first convention; see module docstring).
  #0 is the "no header" sentinel find_loop_head's climb can terminate at (mirroring
  #lnf_common.init_lnf's loopheaders[0]=0 convention); it is NOT a dom_tree vertex
  #(unlike the DFS substrate, where the analogous sentinel IS the DFS tree's actual
  #structural root, so dfs.do_isAncestor handles it natively -- 0 there trivially
  #dominates every real vertex, being the tree's own top, while no real vertex
  #dominates 0). Mirror that asymmetry exactly: as ANCESTOR, 0 dominates everything
  #(this is what lets find_loop_head's climb correctly STOP the instant it reaches
  #a vertex the overlay has lifted to "no header", rather than wrongly continuing
  #to climb past it -- an escape found this way was traced to exactly that
  #asymmetry being collapsed to a blanket False); as the vertex being tested, 0 is
  #dominated by nothing real (a genuine escape signal for collapse's seed check).
  if ancestor == 0: return True
  if v == 0: return False
  return dom_tree.isAncestor(v, ancestor)
def _is_cross_j(dom_tree, x, y):
  #dominators.isCrossJEdge is only correct as the LAST arm of classify_dom_edge's
  #3-way priority (isDomEdge, then isBackJEdge, then isCrossJEdge as a catch-all)
  #-- called bare it does NOT exclude a plain dominator-tree edge, which trivially
  #satisfies "not dom_tree.isAncestor(x, y)" too (verify_dom_lnf caught a RE-
  #inserted edge that was already the dom-tree edge being misclassified as cross
  #and collapsed into a bogus loop containing the root itself). isBackJEdge
  #self-excludes dom edges in its own definition; this wraps isCrossJEdge to do
  #the same, so every call site here gets the correct 3-way priority for free.
  if y not in dom_tree.pred: return False #not yet dominator-reachable: can't be
    #a stale dom edge, and (being brand new) can't be part of any PRE-existing cycle
  return dom_tree.pred[y] != x and dominators.isCrossJEdge(dom_tree, x, y)
def _snapshot_dom(dom_tree, jsucc):
  return ({x: list(y) for x, y in dom_tree.succ.items()}, dict(dom_tree.pred),
          list(dom_tree.root_succ), dict(dom_tree.level) if dom_tree.use_depth else None,
          {x: set(y) for x, y in jsucc.items()})
def _restore_dom(snap, dom_tree, jsucc):
  tsucc, tpred, root_succ, level, j = snap
  dom_tree.succ.clear(); dom_tree.succ.update({x: list(y) for x, y in tsucc.items()})
  dom_tree.pred.clear(); dom_tree.pred.update(tpred)
  dom_tree.root_succ[:] = root_succ
  if level is not None: dom_tree.level.clear(); dom_tree.level.update(level)
  jsucc.clear(); jsucc.update({x: set(y) for x, y in j.items()})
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
def _diff_moved(dom_tree, before):
  #Vertices whose immediate dominator changed (or who are brand new), expanded to
  #their full POST-update dominator subtree: a descendant's own immediate-parent
  #pointer may be untouched, yet its full ancestor chain re-routes through a
  #reparented ancestor, so its loop-header validity can still be affected.
  #`removed`: vertices dom_tree dropped entirely (pruned as dominator-unreachable --
  #the reachable-model discipline used throughout this codebase expects the caller
  #to physically forget these once confirmed graph-isolated; see dec_dom_lnf).
  moved, removed = set(), set()
  for v, p in dom_tree.pred.items():
    if v not in before or before[v] != p: moved |= dom_tree.subTree(v)
  for v in before:
    if v not in dom_tree.pred: removed.add(v)
  return moved, removed

# ---- overlay/repair machinery: a direct port of lnf_red.py's _make_overlay /
# ---- _rehang_repair, re-anchored on the dominator tree (see module docstring for
# ---- why the substitutions preserve the correctness argument).
def _make_overlay(pred, dom_tree, loopheaders):
  newloopheads, committed = {}, []
  def eff(z): return newloopheads[z] if z in newloopheads else loopheaders[z]
  def find_loop_head(xs, head):
    #NOTE the argument order: this tests whether xs's OWN CURRENT header (eff(xs))
    #dominates `head` -- not whether `head` dominates xs. Climbing stops once xs's
    #recorded header has already climbed up to (or past) head's own position, i.e.
    #once xs has been fully resolved outward as far as head requires; while xs's
    #header remains strictly BELOW head, we keep climbing through it as an opaque
    #already-resolved unit. (Mistakenly swapping this to "does head dominate xs" is
    #vacuously true near a head that dominates almost everything, e.g. the root,
    #and silently stops the climb on the very first vertex -- this was caught by
    #verify_dom_lnf finding a case where it dropped an established inner loop.)
    while (loopheaders[xs] != 0 or xs in newloopheads) and not _dom_anc(dom_tree, eff(xs), head):
      xs = eff(xs)
    return xs
  def collapse(head, seeds):
    for s in seeds:
      if not _dom_anc(dom_tree, head, s): return None
    loopBody = set()
    worklist = set(seeds)
    while len(worklist) != 0:
      v = worklist.pop()
      loopBody.add(v)
      for w in pred[v]:
        if w == v or dominators.isBackJEdge(dom_tree, w, v): continue
        wprime = find_loop_head(w, head)
        if not _dom_anc(dom_tree, head, wprime): return None #escapes: second entry
        if wprime != head and eff(wprime) != head and not wprime in loopBody: worklist.add(wprime)
    for v in loopBody: newloopheads[v] = head
    committed.append((head, loopBody))
    return loopBody
  return newloopheads, committed, eff, find_loop_head, collapse
def _commit_overlay(overlay, demotes, pred, loopcounts, loopheaders, looptypes):
  newloopheads, committed = overlay[0], overlay[1]
  for head, body in committed:
    if head is None: #stale-header lift record: write overlay value, no type change
      for v in body: loopheaders[v] = newloopheads[v]
      continue
    if looptypes[head] == NONHEADER or looptypes[head] == SELF:
      if looptypes[head] == SELF: loopcounts[0] -= 1
      looptypes[head] = REDUCIBLE
      loopcounts[1] += 1
    for v in body: loopheaders[v] = head
  for h in demotes:
    loopcounts[1] -= 1
    looptypes[h] = SELF if h in pred[h] else NONHEADER
    if h in pred[h]: loopcounts[0] += 1
def _rehang_repair(moved, overlay, pred, dom_tree, loopheaders, looptypes):
  #Repair after a dominator-tree restructuring that moved `moved`. Mirrors
  #lnf_red.py's _rehang_repair vertex-for-vertex; the processing order uses
  #dom_tree.level (descending) in place of DFS discovery time -- the natural
  #"innermost loop candidates first" order on this substrate, since a loop header
  #nested inside another always sits at a strictly greater dominator-tree level.
  newloopheads, committed, eff, find_loop_head, collapse = overlay
  affected = set()
  for v2 in moved:
    if looptypes[v2] == REDUCIBLE: affected.add(v2)
    h2 = loopheaders.get(v2, 0)
    if h2 != 0: affected.add(h2)
    while h2 != 0 and not _dom_anc(dom_tree, h2, v2):
      h2 = loopheaders[h2]
      if h2 != 0: affected.add(h2)
  def lift(v2):
    h2 = loopheaders.get(v2, 0)
    h0 = h2
    while h2 != 0 and (h2 in affected or not _dom_anc(dom_tree, h2, v2)):
      h2 = loopheaders[h2]
    if h2 != h0: newloopheads[v2] = h2; committed.append((None, {v2}))
  for v2 in moved: lift(v2)
  if len(affected) != 0: #non-moved members of affected headers need clearing too
    for v2 in loopheaders:
      if v2 == 0 or v2 in moved or v2 in newloopheads: continue
      lift(v2)
  for m in sorted(set(moved) | affected, key=lambda v2: dom_tree.level.get(v2, -1), reverse=True):
    b = {find_loop_head(z, m) for z in pred[m] if z != m and dominators.isBackJEdge(dom_tree, z, m) and (eff(z) == 0 or _dom_anc(dom_tree, m, find_loop_head(z, m)))}
    b = {z for z in b if eff(z) != m and z != m}
    if len(b) != 0 and collapse(m, b) is None: return None
  parents = {dom_tree.pred[v] for v in moved if v in dom_tree.pred} - set(moved) - {None}
  seen_heads = set()
  for p in parents:
    h2 = p
    while not h2 is None and not h2 in seen_heads:
      seen_heads.add(h2)
      b = {find_loop_head(z, h2) for z in pred[h2] if z != h2 and dominators.isBackJEdge(dom_tree, z, h2) and (eff(z) == 0 or _dom_anc(dom_tree, h2, find_loop_head(z, h2)))}
      b = {z for z in b if eff(z) != h2}
      if len(b) != 0 and collapse(h2, b) is None: return None
      h2 = dom_tree.pred[h2]
  new_heads = {hd for hd, bd in committed if hd is not None}
  return [h for h in affected if looptypes[h] == REDUCIBLE and h not in new_heads]

def inc_dom_lnf(succ, pred, dom_tree, jsucc, dfs_tree, dfs_int, dfs_revint, loopcounts, loopheaders, looptypes, x, y, irreducible_is_error=True):
  """Precondition: the caller has already added (x, y) to succ/pred (matching
  lnf_red.py's convention). On rejection (introducing irreducibility) EVERY piece
  of state this function owns -- dom_tree, jsucc, the auxiliary dfs_tree/dfs_int/
  dfs_revint, loopheaders, looptypes, loopcounts -- is restored to its exact
  pre-call value; this is a deliberately STRONGER atomicity guarantee than
  lnf_red.py's split probe/commit convention (which leaves a probed DFS tree
  mutated on success), chosen because dominator maintenance is fused into this
  single call rather than performed by the caller. irreducible_is_error picks
  raise-vs-return-False on rejection; it does not change what gets rolled back.
  """
  snap = _snapshot_dom(dom_tree, jsucc)
  dfs_snap = _snapshot_dfs(dfs_tree, dfs_int, dfs_revint)
  #The dominance-invisible-cycle witness (module docstring) must be evaluated
  #against x, y's classification BEFORE the dominator tree absorbs this edge --
  #inserting a cross-J edge can itself restructure the dominator tree (a new
  #predecessor can move a vertex's idom up to a shared ancestor), and once that
  #happens x==y's original cross/back classification is gone. Checking first, and
  #entirely skipping the dominator update on rejection, keeps the two structures
  #from ever observing an edge the loop layer is about to refuse.
  was_cross = _is_cross_j(dom_tree, x, y)
  dfs_before = dict(dfs_tree.pred)
  for v in (x, y): #do_inc_add_edge_dfs only needs its two endpoints pre-registered;
    if v not in dfs_int: dfs.add_node_dfs(dfs_tree, dfs_int, dfs_revint, v) #it discovers any further newly-reachable descendants of y itself
  dfs.do_inc_add_edge_dfs(succ, dfs_tree, dfs_int, dfs_revint, x, y)
  if x != y and was_cross and dfs.do_isBackEdge(dfs_tree, dfs_int, x, y):
    #dominance-invisible cycle (see module docstring): unconditional witness of
    #irreducibility, per Hecht-Ullman -- reject before ever touching dom_tree
    _restore_dfs(dfs_snap, dfs_tree, dfs_int, dfs_revint)
    if not irreducible_is_error: return False
    raise ValueError("Irreducible")
  #The DFS tree can itself re-hang a subtree on THIS insertion for reasons
  #unrelated to dominance (verify_dom_lnf found a case where inserting 2->9 left
  #the dominator tree untouched -- 2 and 9 stayed siblings under 1 -- yet the DFS
  #re-hang moved 9 under 2, which newly exposed the pre-existing edge 9->2 as a
  #DFS back edge against a dominance-cross pair). Any such re-hung region needs
  #the same rescan below as a dominator-restructured one.
  dfs_moved = set()
  for v, p in dfs_tree.pred.items():
    if v not in dfs_before or dfs_before[v] != p: dfs_moved |= dfs_tree.subTree(v)
  before = dict(dom_tree.pred)
  dominators.inc_dom_sreedhar_gao_lee(succ, dom_tree, jsucc, x, y)
  newly_added = [v for v in dom_tree.pred if v not in before]
  for v in newly_added: add_node_dom_lnf(v, loopheaders, looptypes)
  moved, _ = _diff_moved(dom_tree, before)
  moved |= {v for v in dfs_moved if v in dom_tree.pred} #dfs_tree's own virtual root (0) isn't a dom_tree vertex
  overlay = _make_overlay(pred, dom_tree, loopheaders)
  newloopheads, committed, eff, find_loop_head, collapse = overlay
  demotes = []
  def reject():
    for v in newly_added: remove_node_dom_lnf(v, loopheaders, looptypes)
    _restore_dom(snap, dom_tree, jsucc)
    _restore_dfs(dfs_snap, dfs_tree, dfs_int, dfs_revint)
    if not irreducible_is_error: return False
    raise ValueError("Irreducible")
  def accept():
    _commit_overlay(overlay, demotes, pred, loopcounts, loopheaders, looptypes)
    return True
  #The upfront (x, y)-only check above misses a subtler case the offline oracle's
  #own per-level sweep catches by re-examining every edge: restructuring the
  #dominator tree can reclassify an UNRELATED, already-present edge (z, w) with
  #w in the newly-restructured region into the same dominance-invisible pattern,
  #even though (z, w) itself was not touched by this insertion (verify_dom_lnf
  #found this via a 3-vertex mutual cycle where inserting 1->7 moved 7 out from
  #under 9, exposing the pre-existing edge 9->7 as cross-J + DFS-back against the
  #NEW tree). Re-scan every edge incident to the restructured region for the same
  #witness before committing.
  for w in moved:
    for z in pred[w]:
      if z == w: continue
      if _is_cross_j(dom_tree, z, w) and dfs.do_isBackEdge(dfs_tree, dfs_int, z, w): return reject()
    for z in succ[w]:
      if z == w: continue
      if _is_cross_j(dom_tree, w, z) and dfs.do_isBackEdge(dfs_tree, dfs_int, w, z): return reject()
  if x == y:
    if looptypes[x] == NONHEADER: looptypes[x] = SELF; loopcounts[0] += 1
    return True
  if len(moved) != 0: #dominator tree restructured: full re-hang repair
    demotes = _rehang_repair(moved, overlay, pred, dom_tree, loopheaders, looptypes)
    if demotes is None: return reject()
    return accept()
  if dominators.isBackJEdge(dom_tree, x, y): #new back edge: extend/create loop at y
    h = find_loop_head(x, y)
    if y == eff(h): return accept()
    if collapse(y, {h}) is None: return reject()
    return accept()
  if _is_cross_j(dom_tree, x, y) and loopheaders[y] != 0: #cross edge extends an existing loop
    h = find_loop_head(x, loopheaders[y])
    if loopheaders[y] == eff(h): return accept()
    if collapse(loopheaders[y], {h}) is None: return reject()
    return accept()
  return accept() #dominator tree edge, or a cross/forward edge into a non-header: trivial

def _find_loop_head(loopheaders, dom_tree, xs, head):
  #Same corrected climb as _make_overlay's find_loop_head (see its comment), read
  #directly off loopheaders since _reshrink_header has no overlay: keep climbing
  #through xs's own already-established header chain -- each inner loop treated as
  #an opaque resolved unit -- WHILE that header is still strictly below head (does
  #not itself dominate head); stop once it has climbed up to (or past) head's own
  #position, which for xs == head is immediate (head trivially dominates itself).
  while loopheaders[xs] != 0 and not _dom_anc(dom_tree, loopheaders[xs], head):
    xs = loopheaders[xs]
  return xs
def _reshrink_header(h, pred, dom_tree, loopcounts, loopheaders, looptypes):
  #From-scratch re-derivation of h's body via the definitional reachUnder formula,
  #bounded to h's own dominator subtree via _find_loop_head's chain climb. Correct
  #regardless of whether OTHER candidate headers in the same pass have been
  #reshrunk yet: _find_loop_head only ever uses loopheaders as a "skip already
  #covered" hint, never as ground truth about reachability, so a stale entry can
  #only cost extra work, never a wrong answer (the definitional walk below still
  #visits every predecessor transitively). See dec_dom_lnf for why this can never
  #discover a NEW escape (deletion is body-shrinking only, for an already-reducible
  #graph): removing edges can only remove reachUnder candidates, never add one
  #outside the header's subtree.
  seeds = {_find_loop_head(loopheaders, dom_tree, z, h) for z in pred[h] if z != h and dominators.isBackJEdge(dom_tree, z, h)}
  seeds -= {h}
  newbody, worklist = set(), set(seeds)
  while len(worklist) != 0:
    v = worklist.pop()
    if v in newbody: continue
    newbody.add(v)
    for w in pred[v]:
      if w == v or dominators.isBackJEdge(dom_tree, w, v): continue
      wprime = _find_loop_head(loopheaders, dom_tree, w, h)
      if wprime != h and wprime not in newbody: worklist.add(wprime)
  oldbody = {v for v in loopheaders if loopheaders[v] == h}
  parent = loopheaders[h]
  for v in oldbody - newbody: loopheaders[v] = parent
  for v in newbody: loopheaders[v] = h
  if len(newbody) == 0 and looptypes[h] == REDUCIBLE:
    loopcounts[1] -= 1
    looptypes[h] = SELF if h in pred[h] else NONHEADER
    if h in pred[h]: loopcounts[0] += 1

def dec_dom_lnf(succ, pred, dom_tree, jsucc, dfs_tree, dfs_int, dfs_revint, loopcounts, loopheaders, looptypes, x, y):
  """Precondition: the caller has already removed (x, y) from succ/pred. Never
  rejects (deleting an edge from a reducible graph cannot make it irreducible: no
  new escaping reachUnder closure can appear from removing edges, and the
  dominance-invisible-cycle witness inc_dom_lnf checks for is likewise monotone --
  removing edges can only remove such witnesses, never create one). Returns the
  set of vertices the dominator-tree maintenance pruned as dominator-unreachable
  (their loopheaders/looptypes entries are reset to the initial NONHEADER state
  but NOT deleted); the caller is expected to physically forget them, mirroring
  remove_node_lnf, once it confirms they are graph-isolated -- the same
  reachable-model discipline lnf_red.py's callers already follow. The auxiliary
  DFS tree is kept in lockstep the same way (dfs.py's own maintenance, reused
  as-is) so it stays a valid witness for future insertions; unlike the dominator
  tree it does not prune unreachable vertices on its own (dfs.py's virtual-root
  model keeps them, reattached), matching how the rest of this codebase leaves
  DFS-tree vertex lifecycle to the caller (dfs.remove_node_dfs).
  """
  if x == y: #self-loop: never a dominator-tree edge, so no repair needed -- but the
    #dominator maintenance still owns jsucc[x]'s bookkeeping for it (see
    #do_inc_dom_sreedhar_gao_lee's own x==y branch), so still call it
    dfs.do_dec_remove_edge_dfs(succ, pred, dfs_tree, dfs_int, dfs_revint, x, y)
    dominators.dec_dom_sreedhar_gao_lee(succ, pred, dom_tree, jsucc, dfs_tree, dfs_int, {}, x, y, dominators.METHOD_LNF)
    if looptypes[x] == SELF: looptypes[x] = NONHEADER; loopcounts[0] -= 1
    return set()
  candidates = set()
  for v in (x, y):
    h = loopheaders.get(v, 0)
    while h != 0 and h not in candidates:
      candidates.add(h); h = loopheaders[h]
  before = dict(dom_tree.pred)
  #METHOD_LNF (not METHOD_SGL): dominators.py's own do_dec_dom_sreedhar_gao_lee
  #offers a second deletion algorithm keyed off a caller-supplied `loopentries`
  #dict, which filters DFS-back-edge predecessors out of each affected vertex's
  #immDom-candidate set (one direct LCA-reduction pass per affected vertex, no
  #monitor/fixpoint machinery -- see dominators.py:176-187 vs. the SGL branch's
  #domSt/domDy/pseudoAffected apparatus). It was originally skipped here on the
  #theory that `loopentries` meant depending on an externally-maintained
  #DFS-substrate LNF core (the opposite direction from this file). That's wrong:
  #`loopentries` only ever matters for IRREDUCIBLE headers (multi-entry loops),
  #and this module is reducible-only by construction (inc_dom_lnf rejects every
  #insertion that would create one) -- so the dict is always, structurally,
  #empty here, and passing `{}` is exact, not an approximation. The DFS pair
  #this file already maintains as the insertion-side irreducibility witness is
  #reused as METHOD_LNF's own back-edge oracle -- no new dependency, since DFS
  #maintenance was already paid for and is provably unavoidable regardless
  #(Hecht-Ullman: reducibility cannot be decided from the dominator tree alone,
  #see module docstring), it just now also buys a cheaper deletion repair.
  #Call order matches lnf_verify.verify_dyn_dominators_lnf's proven pairing:
  #DFS is updated FIRST, so METHOD_LNF's do_isBackEdge queries see the
  #post-removal jungle, not a stale pre-removal one.
  dfs.do_dec_remove_edge_dfs(succ, pred, dfs_tree, dfs_int, dfs_revint, x, y)
  dominators.dec_dom_sreedhar_gao_lee(succ, pred, dom_tree, jsucc, dfs_tree, dfs_int, {}, x, y, dominators.METHOD_LNF)
  moved, removed = _diff_moved(dom_tree, before)
  orphaned = set()
  for v in removed:
    if v in loopheaders:
      loopheaders[v] = 0; looptypes[v] = NONHEADER
      orphaned.add(v)
  moved -= removed
  if len(moved) != 0:
    overlay = _make_overlay(pred, dom_tree, loopheaders)
    demotes = _rehang_repair(moved, overlay, pred, dom_tree, loopheaders, looptypes)
    #_rehang_repair returning None means an escaping closure -- by the deletion-
    #never-rejects argument in this function's own docstring, that should be
    #unreachable here; surface it loudly rather than silently commit a possibly
    #inconsistent overlay (see verify_dom_lnf, which exercises this path heavily)
    if demotes is None: raise ValueError("dec_dom_lnf: unexpected escape during rehang repair", x, y, moved)
    _commit_overlay(overlay, demotes, pred, loopcounts, loopheaders, looptypes)
  for h in sorted((c for c in candidates if c not in removed and c in loopheaders), key=lambda v: dom_tree.level.get(v, -1), reverse=True):
    if looptypes.get(h, NONHEADER) != REDUCIBLE: continue
    _reshrink_header(h, pred, dom_tree, loopcounts, loopheaders, looptypes)
  return orphaned

# ── self-test: cross-check against lnf_offline.do_tarjan_loops on random reducible
# ── sequences, reusing the reachable-model generation idioms lnf_verify.py already
# ── established (kept self-contained here rather than importing lnf_verify, to
# ── avoid pulling the whole DFS-substrate production stack into this module).
def _reachable_from(succ, root):
  seen, stack = {root}, [root]
  while len(stack) != 0:
    x = stack.pop()
    for y in succ[x]:
      if not y in seen: seen.add(y); stack.append(y)
  return seen
def _crosscheck_rejected_add(succ, pred, root, a, b):
  #REJECTION_CROSSCHECK (matching lnf_verify.py's own _crosscheck_rejected_add,
  #and lnf_inc_unionfind.py's twin of this function): a rejection is only
  #meaningful if the offline oracle independently agrees the post-insertion
  #graph is irreducible. Checking only ACCEPTED edges against the oracle (as
  #this file did until a sibling bug surfaced in lnf_inc_unionfind.py) cannot
  #see a systematic FALSE rejection -- refusing an edge that was actually fine.
  import dfs as _dfs, lnf_offline
  succ2 = {k: set(v) for k, v in succ.items()}
  pred2 = {k: set(v) for k, v in pred.items()}
  succ2[a].add(b); pred2[b].add(a)
  dfs_tree, dfs_int, dfs_revint = _dfs.do_dfs([root], succ2)
  if lnf_offline.do_tarjan_is_reducible(pred2, dfs_tree, dfs_int, dfs_revint):
    raise ValueError("insertion rejection FALSE POSITIVE", a, b, {x: sorted(y) for x, y in succ.items()})
def verify_dom_lnf(seeds=200, steps=150, maxnodes=9, seed0=0):
  import random, lnf_offline
  root = 1
  ops = [0, 0, 0, 0] #accepted adds, rejected (would-be-irreducible) adds, removes, orphan cleanups
  for s in range(seed0, seed0 + seeds):
    rng = random.Random(s)
    succ, pred = {root: set()}, {root: set()}
    dom_tree, jsucc, dfs_tree, dfs_int, dfs_revint, loopcounts, loopheaders, looptypes = init_dom_lnf(root)
    next_node = 2
    def check(op):
      #independent throwaway oracle DFS -- deliberately NOT the persistent dfs_tree
      #this module maintains, so a bug shared between the two could not hide
      _dfs_tree, _dfs_int, _dfs_revint = dfs.do_dfs([root], succ)
      oracle_parent, oracle_type = lnf_offline.do_tarjan_loops(pred, _dfs_tree, _dfs_int, _dfs_revint)
      oracle_parent = {v: p for v, p in oracle_parent.items() if v != 0} #do_tarjan_loops always injects a 0 sentinel key
      oracle_type = {v: t for v, t in oracle_type.items() if v != 0}
      cur_parent = {v: loopheaders[v] for v in loopheaders if v != 0}
      cur_type = {v: looptypes[v] for v in looptypes if v != 0}
      if oracle_parent != cur_parent or oracle_type != cur_type:
        raise ValueError("lnf_dom diverged from oracle", op, {x: sorted(y) for x, y in succ.items()},
                          (oracle_parent, oracle_type), (cur_parent, cur_type))
    for step in range(steps):
      edges = [(a, b) for a in succ for b in succ[a]]
      if len(edges) == 0 or rng.random() < 0.6:
        seen, ab = _reachable_from(succ, root), None
        for _ in range(30):
          a = rng.choice(sorted(seen))
          b = next_node if (next_node <= maxnodes and rng.random() < 0.3) else rng.choice(sorted(succ))
          if not b in succ or not b in succ[a]: ab = (a, b); break
        if ab is None: continue
        a, b = ab
        for n in (a, b):
          if not n in succ: succ[n] = set(); pred[n] = set()
        is_new_b = b == next_node
        succ[a].add(b); pred[b].add(a)
        if is_new_b: next_node += 1
        ok = inc_dom_lnf(succ, pred, dom_tree, jsucc, dfs_tree, dfs_int, dfs_revint, loopcounts, loopheaders, looptypes, a, b, irreducible_is_error=False)
        if ok:
          ops[0] += 1
          check(("add", a, b, s, step))
        else:
          succ[a].remove(b); pred[b].remove(a)
          if is_new_b: del succ[b]; del pred[b]; next_node -= 1
          _crosscheck_rejected_add(succ, pred, root, a, b)
          ops[1] += 1
      else:
        rng.shuffle(edges)
        picked = None
        for a, b in edges:
          succ[a].remove(b); pred[b].remove(a)
          seen = _reachable_from(succ, root)
          if all(x in seen or (len(succ[x]) == 0 and len(pred[x]) == 0) for x in succ): picked = (a, b); break
          succ[a].add(b); pred[b].add(a)
        if picked is None: continue
        a, b = picked
        orphaned = dec_dom_lnf(succ, pred, dom_tree, jsucc, dfs_tree, dfs_int, dfs_revint, loopcounts, loopheaders, looptypes, a, b)
        for n in orphaned: remove_node_dom_lnf(n, loopheaders, looptypes)
        for n in (a, b):
          if n != root and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0:
            del succ[n]; del pred[n]
            if n in dom_tree.pred: dom_tree.remove_node(n); jsucc.pop(n, None)
            dfs.remove_node_dfs(dfs_tree, dfs_int, dfs_revint, n)
        ops[2] += 1; ops[3] += len(orphaned)
        check(("rem", a, b, s, step))
  return ops
if __name__ == "__main__":
  print(verify_dom_lnf())
  print("lnf_dom: OK")
