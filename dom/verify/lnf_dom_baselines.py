"""Literature baselines for the dynamic-dominators benchmarks
(lnf_bench_dommethods.py): independent Python implementations of the
PUBLISHED UPDATE RULES of (not ports of, and not claimed faithful to,
the authors' engineered code)

  DSNCA -- Georgiadis-Italiano-Laura-Santaroni, "An Experimental Study of
           Dynamic Dominators" (ESA 2012; arXiv:1604.02711), Section 3.1:
           SNCA (Semi-NCA) recomputations gated by the paper's exact
           update tests.  Insertion (x,y): full SNCA iff y was unreachable
           or (pre(x) < pre(y) and post(x) < post(y)) (the DFS tree T stops
           being valid); otherwise the semidominator pass is repeated for
           the preorder interval [2, pre(y)] (retained sd values stand in
           for the rest -- the paper's "repeat the computation" made
           concrete) followed by a full NCA phase.  Deletion (x,y): the
           Lemma 3.1 test -- D can change only if x = t(y) (DFS parent;
           full SNCA, T is destroyed) or x = g(y) (recorded semidominator-
           path predecessor; partial pass + NCA phase); otherwise no-op.

  DBS   -- same paper, Section 3.2 (their best performer): insertion by
           depth-based search (bucketed by dominator-tree depth, scanning
           deepest-first; affected vertices all re-parent to nca_D(x,y),
           which invalidates their t/g deletion-test witnesses), deletion
           by the Lemma 3.1 test where valid followed by an SNCA
           recomputation of the subgraph induced by the dominator subtree
           of d(y) -- correct by their Lemma 2.6 + the parent property
           (edges enter that subtree only at its root).

  ESA19 -- Georgiadis-Giannis-Italiano-Karanasiou-Laura, "Dynamic
           Dominators and Low-High Orders in DAGs" (ESA 2019, LIPIcs 144
           art. 50), algorithm Decr: DECREMENTAL-only maintenance for
           DAGs/REDUCIBLE flowgraphs via derived edges.  Deleting (x,y):
           null-derived (back) edges are no-ops; y is affected iff its
           last distinct sibling-source is gone (InSiblings = 1) and there
           is no edge from d(y); the new parent of y is NCA_D of its kept
           in-neighbors, and subsequently affected vertices (found through
           DerivedOut lists and a FIFO queue, in topological order)
           re-attach to the parent of the first critical-path vertex whose
           subtree does not contain all their kept in-edges; a bridge
           routes every subtree-leaving edge through the regular machinery
           and drops the subtree.  Reducibility is closed under edge
           deletion (dominators only grow, so back edges stay back edges
           and every surviving cycle keeps one), so a teardown of a
           reducible graph stays in the algorithm's class throughout.

Fidelity notes (engineering substitutions, disclosed in the paper): all
three run over the same dict-based adjacency the other drivers use;
ancestry/NCA tests use exact depth-aligned parent climbs instead of O(1)
order-list queries, and DBS recomputes depth/preorder/size with an O(n)
pass after each structural change -- the ESA 2019 paper states the
O(n)-recompute alternative stays within the same O(mn) total bound.
ESA19 recomputes derived sources of the repair set S (in-edges of
affected vertices, edges leaving moved subtrees) by climbs and rebuilds
the touched counters from full in-edge lists, instead of the batch
bucket sort; during the cascade, a moved source's count is credited to
the critical-path child c (the derived source its edges are about to
acquire), which keeps the transient InSiblings test exact.  None of the
baselines maintains join edges (jsucc), which every selfdom*/SGL-family
driver pays for -- an advantage conceded TO the baselines.  Each driver
exposes idom() for the per-operation oracle (dominator-tree equality
against tarjan_doms); the oracle certifies OUTPUTS, not engineering
fidelity.

Pseudocode-to-function mapping (paper routine -> this module):

  ESA 2012 (arXiv:1604.02711)
    Semi-NCA (Sec. 2.2, phases (a)+(b))        -> snca() / _snca_phases()
      partial phase (a) over preorder <= pre(y) -> _snca_phases(..., ylim)
    DSNCA insertion, condition (1) test         -> DSNCA.add()
    DSNCA deletion, Lemma 3.1 test x=t(y)/g(y)  -> DSNCA.rem()
    DBS insertion, depth-based search
      (bucketed deepest-first scan, affected
      iff depth(nca)+1 < depth(w) <= lhat)      -> DBS.add()
    DBS deletion (Lemma 3.1 gate + SNCA on the
      dominator subtree of d(y), Lemma 2.6)     -> DBS.rem()
    O(n) renumbering (depth/preorder/size)      -> DBS._renumber()

  ESA 2019 (LIPIcs 144 art. 50), algorithm Decr
    derived edge / sibling-source counters
      (InSiblings, DerivedOut)                  -> ESA19._init(), _add_dsrc(),
                                                   _del_dsrc()
    Delete(x,y) top-level incl. back-edge no-op -> ESA19.rem() / _delete()
    affected test (InSiblings==1, no edge from
      d(y)) + NCA_D of kept in-neighbors        -> ESA19._delete()
    cascade over derived edges, FIFO in
      topological order, critical-path
      reattachment                              -> ESA19._push_updates(),
                                                   _repair()
    bridges (subtree-leaving edges as regular
      deletions, then purge)                    -> ESA19._unreach(), _purge()
"""
import os as _os, sys as _sys
_HERE = _os.path.dirname(_os.path.abspath(__file__))
for _p in (_HERE, _os.path.dirname(_os.path.dirname(_HERE))):
  if _p not in _sys.path: _sys.path.insert(0, _p)
del _os, _sys, _HERE, _p
from collections import deque


# ---------------------------------------------------------------- SNCA ----
def snca(root, succ):
  """Static Semi-NCA (Georgiadis-Tarjan-Werneck simple variant): returns
  (t, pre, post, order, semi, g, idom) over the vertices reachable from
  root; semi maps to preorder NUMBERS, g[w] is the predecessor of w that
  yielded the final semidominator (the DSNCA/DBS deletion-test witness)."""
  pre, post, t, order = {}, {}, {}, []
  cnt = [0, 0]
  stack = [(root, None, None)]  #vertex, dfs parent, iterator
  while stack:
    v, par, it = stack.pop()
    if it is None:
      if v in pre: continue
      cnt[0] += 1; pre[v] = cnt[0]; t[v] = par; order.append(v)
      it = iter(sorted(succ[v]))
    advanced = False
    for w in it:
      if w not in pre:
        stack.append((v, par, it)); stack.append((w, v, None))
        advanced = True; break
    if not advanced:
      cnt[1] += 1; post[v] = cnt[1]
  semi = {v: pre[v] for v in order}
  g = {v: t[v] for v in order}
  idom = _snca_phases(root, succ, t, pre, order, semi, g, cnt[0])
  return t, pre, post, order, semi, g, idom


def _snca_phases(root, succ, t, pre, order, semi, g, ylim):
  """Phase (a) recomputing semidominators for vertices with pre <= ylim
  (retained semi values stand in for the rest), then a full phase (b).
  Mutates semi/g in place; returns idom.  ylim = n gives full SNCA."""
  label = {v: v for v in order}
  anc = {v: None for v in order}
  def _eval(v):
    if anc[v] is None: return v
    path = []
    u = v
    while anc[anc[u]] is not None:
      path.append(u); u = anc[u]
    for u in reversed(path):
      a = anc[u]
      if semi[label[a]] < semi[label[u]]: label[u] = label[a]
      anc[u] = anc[a]
    return label[v]
  preds = {v: [] for v in order}
  for v in order:
    for w in succ[v]:
      if w in pre: preds[w].append(v)
  for v in order[1:]:
    #reset BEFORE the pass: an unprocessed low-preorder predecessor must
    #contribute its own preorder number, not a stale previous-pass value
    if pre[v] <= ylim: semi[v] = pre[v]; g[v] = t[v]
  for w in reversed(order[1:]):
    if pre[w] <= ylim:
      for v in preds[w]:
        u = _eval(v)
        if semi[u] < semi[w]: semi[w] = semi[u]; g[w] = v
    anc[w] = t[w]
  idom = {root: None}
  for w in order[1:]:
    x = t[w]
    while pre[x] > semi[w]: x = idom[x]
    idom[w] = x
  return idom


# --------------------------------------------------------------- DSNCA ----
class DSNCA:
  def __init__(self, root):
    self.root = root
    self.succ, self.pred = {root: set()}, {root: set()}
    self._rebuild()
  def _rebuild(self):
    self.t, self.pre, self.post, self.order, self.semi, self.g, self._idom = \
      snca(self.root, self.succ)
  def idom(self): return self._idom
  def _partial(self, ylim):
    self._idom = _snca_phases(self.root, self.succ, self.t, self.pre,
                              self.order, self.semi, self.g, ylim)
  def add(self, a, b):
    for n in (a, b):
      if n not in self.succ: self.succ[n] = set(); self.pred[n] = set()
    self.succ[a].add(b); self.pred[b].add(a)
    if a not in self.pre: return  #x unreachable: adjacency only
    if b not in self.pre or (self.pre[a] < self.pre[b] and self.post[a] < self.post[b]):
      self._rebuild()  #condition (1): y unreachable, or T no longer a DFS tree
    else:
      self._partial(self.pre[b])
  def rem(self, a, b):
    self.succ[a].remove(b); self.pred[b].remove(a)
    if self._drop_isolated(a, b): self._rebuild(); return
    if a not in self.pre or b not in self.pre: return
    if a == self.t[b]: self._rebuild()  #T destroyed (also the unreachability route)
    elif a == self.g[b]: self._partial(self.pre[b])
    #else: Lemma 3.1 -- D unaffected, no-op
  def _drop_isolated(self, a, b):
    dropped = False
    for n in (a, b):
      if n != self.root and n in self.succ and not self.succ[n] and not self.pred[n]:
        del self.succ[n]; del self.pred[n]; dropped = True
    return dropped


# ----------------------------------------------------------------- DBS ----
class DBS:
  def __init__(self, root):
    self.root = root
    self.succ, self.pred = {root: set()}, {root: set()}
    self._rebuild()
  def _rebuild(self):
    t, pre_dfs, post, order, semi, g, idom = snca(self.root, self.succ)
    self._idom = idom
    self.t = t          #DFS parent: deletion-test witness 1
    self.g = g          #sdom-path predecessor: deletion-test witness 2
    self._renumber()
  def idom(self): return self._idom
  def _renumber(self):
    #O(n) refresh of depth + dominator-tree preorder/size (O(1) descendance)
    ch = {v: [] for v in self._idom}
    for v, p in self._idom.items():
      if p is not None: ch[p].append(v)
    self.depth, self.dpre, self.size = {}, {}, {}
    cnt = 0
    stack = [(self.root, 0, False)]
    while stack:
      v, d, out = stack.pop()
      if out:
        s = 1
        for w in ch[v]: s += self.size[w]
        self.size[v] = s
        continue
      cnt += 1; self.dpre[v] = cnt; self.depth[v] = d
      stack.append((v, d, True))
      for w in ch[v]: stack.append((w, d + 1, False))
  def _is_desc(self, v, u):
    #v a descendant of u in the dominator tree (inclusive)
    return self.dpre[u] <= self.dpre[v] < self.dpre[u] + self.size[u]
  def _nca(self, x, y):
    while x != y:
      if self.depth[x] > self.depth[y]: x = self._idom[x]
      elif self.depth[y] > self.depth[x]: y = self._idom[y]
      else: x = self._idom[x]; y = self._idom[y]
    return x
  def add(self, a, b):
    for n in (a, b):
      if n not in self.succ: self.succ[n] = set(); self.pred[n] = set()
    self.succ[a].add(b); self.pred[b].add(a)
    if a not in self._idom: return       #x unreachable: adjacency only
    if b not in self._idom:              #y newly reachable: from scratch (the
      self._rebuild(); return            #paper's stated choice; revalidates t/g)
    if b == self.root: return
    z = self._nca(a, b)
    if self.depth[z] >= self.depth[self._idom[b]]:
      return                             #z = d(y) or z = y: D unchanged
    #depth-based search: buckets by (old) depth, deepest first
    aff = {b}
    buckets = {self.depth[b]: [b]}
    scanned = set()
    zd = self.depth[z]
    while buckets:
      lhat = max(buckets)
      v = buckets[lhat].pop()
      if not buckets[lhat]: del buckets[lhat]
      stack = [v]
      while stack:
        u = stack.pop()
        if u in scanned: continue
        scanned.add(u)
        for w in self.succ[u]:
          if w not in self._idom: continue
          if self.depth[w] > lhat:
            if w not in scanned: stack.append(w)
          elif zd + 1 < self.depth[w] <= lhat and w not in aff:
            aff.add(w); buckets.setdefault(self.depth[w], []).append(w)
    for v in aff:
      self._idom[v] = z
      self.t[v] = None; self.g[v] = None   #d(v) no longer SNCA-computed:
    self._renumber()                       #Lemma 3.1 test unusable for v
  def rem(self, a, b):
    self.succ[a].remove(b); self.pred[b].remove(a)
    if self._drop_isolated(a, b): self._rebuild(); return
    if a not in self._idom or b not in self._idom: return
    tb, gb = self.t.get(b), self.g.get(b)
    if tb is not None and gb is not None and a != tb and a != gb:
      return                             #Lemma 3.1: D unaffected
    #y still reachable iff some remaining in-edge enters its subtree from
    #outside (parent property); otherwise fall back to a full rebuild
    if b == self.root or not any(p in self._idom and not self._is_desc(p, b)
                                 for p in self.pred[b]):
      self._rebuild(); return
    r = self._idom[b]                    #recompute the subgraph induced by d(y)
    sub = {v for v in self._idom if self._is_desc(v, r)}
    subsucc = {v: {w for w in self.succ[v] if w in sub} for v in sub}
    t2, pre2, post2, order2, semi2, g2, idom2 = snca(r, subsucc)
    for v in sub:
      if v == r: continue
      #while y stays reachable no vertex loses reachability (any path that
      #used (x,y) reroutes through y's surviving entry)
      self._idom[v] = idom2[v]; self.t[v] = t2[v]; self.g[v] = g2[v]
    self._renumber()
  def _drop_isolated(self, a, b):
    dropped = False
    for n in (a, b):
      if n != self.root and n in self.succ and not self.succ[n] and not self.pred[n]:
        del self.succ[n]; del self.pred[n]
        self._idom.pop(n, None); self.t.pop(n, None); self.g.pop(n, None)
        dropped = True
    return dropped


# --------------------------------------------------------------- ESA19 ----
class ESA19:
  """Decremental-only (algorithm Decr); valid on DAGs and reducible
  flowgraphs (class closed under deletion).  Build the graph with add()
  (adjacency only); the derived-edge structures initialize lazily at the
  first rem(), so a teardown replay charges initialization to the
  deletion phase (disclosed).  idom() before the first rem() answers
  from a throwaway static computation."""
  def __init__(self, root):
    self.root = root
    self.succ, self.pred = {root: set()}, {root: set()}
    self._ready = False
  def idom(self):
    if not self._ready:
      import dominators
      T = dominators.tarjan_doms(self.root, self.succ)
      return {v: (None if v == self.root else T.pred[v]) for v in T.pred}
    return self.d
  def add(self, a, b):
    assert not self._ready, "ESA19 is decremental-only"
    for n in (a, b):
      if n not in self.succ: self.succ[n] = set(); self.pred[n] = set()
    self.succ[a].add(b); self.pred[b].add(a)
  def _init(self):
    import dominators
    T = dominators.tarjan_doms(self.root, self.succ)
    self.d = {v: (None if v == self.root else T.pred[v]) for v in T.pred}
    self.depth, self.children = {}, {v: set() for v in self.d}
    for v, p in self.d.items():
      if p is not None: self.children[p].add(v)
    stack = [(self.root, 0)]
    while stack:
      v, dep = stack.pop()
      self.depth[v] = dep
      for w in self.children[v]: stack.append((w, dep + 1))
    self.dsrc = {}                       #edge -> derived source (None = back edge)
    self.srcCount = {v: {} for v in self.d}
    self.derivedOut = {}
    for u in self.succ:
      if u not in self.d: continue
      for v in self.succ[u]:
        if v in self.d: self._set_dsrc(u, v, self._derived_source(u, v))
    self._ready = True
  def _is_anc(self, u, v):
    #u an ancestor of v in D (inclusive), by depth-aligned climb
    while self.depth[v] > self.depth[u]: v = self.d[v]
    return u == v
  def _derived_source(self, u, v):
    if self._is_anc(v, u): return None   #back edge (head dominates tail)
    if u == self.d[v]: return u
    w = u
    while self.depth[w] > self.depth[self.d[v]] + 1: w = self.d[w]
    return w                             #sibling of v that is an ancestor of u
  def _set_dsrc(self, u, v, s):
    self.dsrc[(u, v)] = s
    if s is None: return
    m = self.srcCount[v]
    m[s] = m.get(s, 0) + 1
    if m[s] == 1: self.derivedOut.setdefault(s, set()).add(v)
  def _del_dsrc(self, u, v):
    s = self.dsrc.pop((u, v), None)
    if s is None: return
    m = self.srcCount[v]
    m[s] -= 1
    if not m[s]:
      del m[s]
      out = self.derivedOut.get(s)
      if out: out.discard(v)
  def _affected(self, v):
    m = self.srcCount[v]
    if self.d[v] in m: return False      #an edge from d(v) pins the parent
    return sum(1 for s in m if s != self.d[v]) == 1
  def _nca(self, xs):
    it = iter(xs); x = next(it)
    for y in it:
      while x != y:
        if self.depth[x] > self.depth[y]: x = self.d[x]
        elif self.depth[y] > self.depth[x]: y = self.d[y]
        else: x = self.d[x]; y = self.d[y]
    return x
  def _kept_in(self, v):
    return [p for p in self.pred[v] if p in self.d and not self._is_anc(v, p)]
  def _move(self, v, newp):
    self.children[self.d[v]].discard(v)
    self.d[v] = newp
    self.children[newp].add(v)
    delta = self.depth[newp] + 1 - self.depth[v]
    if delta:
      stack = [v]
      while stack:
        u = stack.pop()
        self.depth[u] += delta
        stack.extend(self.children[u])
  def rem(self, a, b):
    if not self._ready: self._init()
    self.succ[a].remove(b); self.pred[b].remove(a)
    if a in self.d and b in self.d:
      self._delete(a, b)
    for n in (a, b):
      if n != self.root and n in self.succ and not self.succ[n] and not self.pred[n]:
        del self.succ[n]; del self.pred[n]
        if n in self.d: self._purge({n})  #safety net; bridges purge already
  def _delete(self, x, y):
    self._del_dsrc(x, y)
    if y == self.root: return            #edges into the root are back edges
    kept = self._kept_in(y)
    if not kept:
      self._unreach(y); return           #bridge: y (and its subtree) unreachable
    if not self._affected(y): return
    #y affected: new parent z = NCA_D of kept in-neighbors; critical path c->z
    z = self._nca(kept)
    c = z
    while self.d[c] != self.d[y]: c = self.d[c]
    path = []
    u = z
    while u != c: path.append(u); u = self.d[u]
    path.append(c); path.reverse()       #c = path[0], ..., z = path[-1]
    pathset = set(path)
    Q = deque(); enq = set()
    moved = set()
    affected = []
    self._move(y, z); affected.append(y); moved.add(y)
    self._push_updates(y, Q, enq, c, pathset, moved)
    while Q:
      v = Q.popleft()
      if v in moved or v in pathset: continue
      newp = z
      for u in path[1:]:
        if any(not self._is_anc(u, p) for p in self._kept_in(v)):
          newp = self.d[u]; break
      self._move(v, newp); affected.append(v); moved.add(v)
      self._push_updates(v, Q, enq, c, pathset, moved)
    self._repair(affected)
  def _push_updates(self, v, Q, enq, c, pathset, moved):
    #v moved below its former siblings: its outgoing derived edges are about
    #to re-derive through the critical-path child c, so transfer the counts
    #(keeping the transient InSiblings test exact) and enqueue new affecteds
    out = self.derivedOut.get(v)
    if not out: return
    for t in list(out):
      m = self.srcCount.get(t)
      if m is None or v not in m: out.discard(t); continue
      if self.d.get(t) == v: continue    #parent edge: t rides in v's carried
      k = m.pop(v)                       #subtree, its derived edge unchanged
      out.discard(t)
      if t in pathset or t in moved or t == c:
        continue                         #path vertices are unaffected (Lemma 1(d))
      m[c] = m.get(c, 0) + k
      self.derivedOut.setdefault(c, set()).add(t)
      if t not in enq and self._affected(t):
        enq.add(t); Q.append(t)
  def _repair(self, affected):
    #recompute derived sources of the repair set S (in-edges of affected
    #vertices + edges leaving the moved subtrees), then rebuild the counters
    #of every touched target from its full in-edge list
    movedset = set()
    for v in affected:
      stack = [v]
      while stack:
        u = stack.pop()
        movedset.add(u)
        stack.extend(self.children[u])
    S = set()
    for v in affected:
      for p in self.pred[v]:
        if p in self.d: S.add((p, v))
    for u in movedset:
      for w in self.succ[u]:
        if w in self.d and w not in movedset: S.add((u, w))
    for e in S:
      self.dsrc[e] = self._derived_source(*e)
    for t in {t for _, t in S}:
      cnt = {}
      for p in self.pred[t]:
        if p not in self.d: continue
        s = self.dsrc.get((p, t))
        if s is not None: cnt[s] = cnt.get(s, 0) + 1
      old = set(self.srcCount[t])
      self.srcCount[t] = cnt
      for s in old | set(cnt):
        if s in cnt: self.derivedOut.setdefault(s, set()).add(t)
        else:
          out = self.derivedOut.get(s)
          if out: out.discard(t)
  def _unreach(self, y):
    #the deleted edge was a bridge: process every edge leaving Dom(y) as a
    #regular deletion, then drop the subtree (ESA 2019, Section 3.1)
    sub = set()
    stack = [y]
    while stack:
      u = stack.pop()
      sub.add(u)
      stack.extend(self.children[u])
    Y = [(u, w) for u in sub for w in self.succ[u] if w in self.d and w not in sub]
    for u, w in Y:
      self.succ[u].remove(w); self.pred[w].remove(u)
      self._delete(u, w)
      self.succ[u].add(w); self.pred[w].add(u)  #the graph keeps the edge; only
    self._purge(sub)                            #its influence is forgotten
  def _purge(self, sub):
    for u in sub:
      p = self.d.get(u)
      if p is not None and p not in sub:
        self.children[p].discard(u)
      for w in list(self.succ.get(u, ())):
        if (u, w) in self.dsrc:
          if w in sub: self.dsrc.pop((u, w), None)
          else: self._del_dsrc(u, w)
      for q in list(self.pred.get(u, ())):
        self.dsrc.pop((q, u), None)
      for t in list(self.derivedOut.get(u, ())):
        m = self.srcCount.get(t)
        if m and u in m: del m[u]
      self.derivedOut.pop(u, None)
    for u in sub:
      self.d.pop(u, None); self.depth.pop(u, None)
      self.children.pop(u, None); self.srcCount.pop(u, None)
