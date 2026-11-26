"""Exact counting and enumeration of digraphs, DAGs and control-flow graphs.

Self-contained (stdlib only).  Companion to graph.py; everything here is
rebuilt from scratch around one internal representation:

  * a labeled digraph on n vertices 0..n-1 is an integer bitmask where bit
    x*n + y set means the edge x -> y exists;
  * public enumerators yield the 1-based dict-of-tuples form used everywhere
    else in this repo, e.g. {1: (2, 3), 2: (), 3: (1,)}.

Taxonomy covered (three axes):
  family:    all digraphs | DAGs
  shape:     unrestricted | weakly connected
             | CFG (distinguished entry) / single-source (structural)
             | the same with a distinguished exit / global sink
  counting:  labeled ("isomorphic" enumeration) | up to isomorphism
             ("non-isomorphic" enumeration via canonical labeling)

Terminology (important nuance):
  CFG           a digraph with a DISTINGUISHED entry vertex r (canonically
                vertex 0 internally, vertex 1 in yielded dicts) from which
                every vertex is reachable.  The entry may have incoming edges
                -- a loop back to the entry is a legal CFG.  Isomorphism must
                map entry to entry (vertex-colored isomorphism).  A
                single-sink CFG adds a distinguished exit reachable from
                every vertex.
  single-source the STRUCTURAL notion used by OEIS ("global source"): a
                vertex of in-degree 0 that reaches every vertex, necessarily
                unique, so plain isomorphism suffices.  Dually "global sink"
                (out-degree 0, reached by all).  This is what a CFG becomes
                after inserting a virtual root -- required for genuinely
                multi-entry code (e.g. binary exports whose distinct
                prologues converge on shared code) -- and a virtual exit
                (always a global sink), the form used when maintaining
                dominators and postdominators together.
  On DAGs the two notions coincide (a reach-all entry is forced to have
  in-degree 0), and the single-source nomenclature is preferred there to
  match OEIS (A350415, A345258); CFG is the decompilation reading.  On cyclic
  digraphs they genuinely differ, and both are provided: count_/enum_
  *_cfgs and *_single_source.  The loop-encoding bijection ties them:
  entry-pointed simple CFGs == single-source digraphs with self-loops
  allowed (A351052), by replacing each edge x->entry with a self-loop at x.

Self-loops: every reachability/connectivity condition here is invariant under
adding or removing self-loops, so each LABELED loops=True count equals the
simple count times 2^n.  UNLABELED loops=True counts are genuinely different
sequences (the loop decoration interacts with automorphisms).  Acyclic
families forbid loops outright.

Every count_ function is an exact formula (recurrence or cycle-index series);
brute-force enumeration is used only inside verify_graph_enum() to validate
the formulas.  OEIS correspondence is documented per function; accepted
entries, active drafts, and future candidates are catalogued in
OEIS_PROPOSALS / print_oeis_proposals().
"""

import math
from math import comb
from functools import lru_cache
from itertools import product
from collections import Counter

_NATIVE_BIT_COUNT = getattr(int, "bit_count", None)


def _bit_count(value):
  """Count set bits on both Python 3.9 and newer interpreters."""
  if _NATIVE_BIT_COUNT is not None:
    return _NATIVE_BIT_COUNT(value)
  return bin(value).count("1")

# ── representation helpers ───────────────────────────────────────────────────

def mask_to_succ(mask, n):
  return {x+1: tuple(y+1 for y in range(n) if mask >> (x*n + y) & 1)
          for x in range(n)}

def succ_to_mask(succ):
  keys = sorted(succ)
  idx = {k: i for i, k in enumerate(keys)}
  n = len(keys)
  mask = 0
  for x in succ:
    for y in succ[x]:
      mask |= 1 << (idx[x]*n + idx[y])
  return mask, n

def _rows(mask, n):
  full = (1 << n) - 1
  return [(mask >> (x*n)) & full for x in range(n)]

def _transpose(rows, n):
  cols = [0]*n
  for x in range(n):
    r = rows[x]
    while r:
      y = (r & -r).bit_length() - 1
      cols[y] |= 1 << x
      r &= r - 1
  return cols

def _closure(rows, start_bits):
  seen = start_bits
  frontier = start_bits
  while frontier:
    nxt = 0
    while frontier:
      v = (frontier & -frontier).bit_length() - 1
      nxt |= rows[v]
      frontier &= frontier - 1
    frontier = nxt & ~seen
    seen |= nxt
  return seen

def _is_acyclic(rows, n):
  remaining = (1 << n) - 1
  changed = True
  while remaining and changed:
    changed = False
    r2 = remaining
    while r2:
      v = (r2 & -r2).bit_length() - 1
      r2 &= r2 - 1
      if rows[v] & remaining == 0:
        remaining &= ~(1 << v)
        changed = True
  return remaining == 0

def _is_weakly_connected(rows, n):
  if n == 0: return True
  cols = _transpose(rows, n)
  und = [rows[v] | cols[v] for v in range(n)]
  return _closure(und, 1) == (1 << n) - 1

# ── labeled counting ─────────────────────────────────────────────────────────
# All internal recurrences count simple digraphs (no self-loops); the loops
# flag multiplies by 2^n since self-loops never affect any condition here.

def count_labeled_digraphs(n, loops=False):
  """A053763 (simple) / A002416 (loops)."""
  return 1 << (n*n if loops else n*(n-1))

@lru_cache(maxsize=None)
def count_labeled_dags(n):
  """A003024: labeled acyclic digraphs (Robinson/Stanley recurrence)."""
  if n == 0: return 1
  return sum((-1)**(k-1) * math.comb(n, k) * (1 << (k*(n-k)))
             * count_labeled_dags(n-k) for k in range(1, n+1))

@lru_cache(maxsize=None)
def _connected_simple(n):
  # A003027: weakly connected simple digraphs
  if n == 0: return 1
  return (1 << (n*(n-1))) - sum(
    k * math.comb(n, k) * _connected_simple(k) * (1 << ((n-k)*(n-k-1)))
    for k in range(1, n)) // n

def count_labeled_connected_digraphs(n, loops=False):
  """A003027 (simple) / A062738 (loops): weakly connected digraphs."""
  return _connected_simple(n) << (n if loops else 0)

@lru_cache(maxsize=None)
def count_labeled_connected_dags(n):
  """A082402: weakly connected labeled DAGs (a(0)=1 here for the empty graph)."""
  if n == 0: return 1
  return count_labeled_dags(n) - sum(
    math.comb(n-1, k-1) * count_labeled_connected_dags(k) * count_labeled_dags(n-k)
    for k in range(1, n))

# -- CFG counts: the new ground ------------------------------------------------
# _itilda(n): simple digraphs on n labeled vertices in which a *fixed* source
# vertex reaches every vertex ("initially connected" with fixed root); this is
# exactly the labeled single-source multi-sink CFG count.  Not in OEIS as a
# standalone sequence (Robinson uses it as an intermediate for A003030/A003028).
@lru_cache(maxsize=None)
def _itilda(n):
  if n == 0: return 1
  return (1 << (n*(n-1))) - sum(
    math.comb(n-1, k-1) * _itilda(k) * (1 << ((n-k)*(n-1)))
    for k in range(1, n))

# _lam(m, n): Robinson's lambda_m(n) -- configurations of a simple digraph on n
# internal vertices plus one-directional edges between the internals and m
# external vertices such that every internal vertex is connected (through
# internals) to the external set.  By edge reversal the same number counts
# "every internal reaches an external" and "every internal reachable from an
# external"; both readings are used below.
@lru_cache(maxsize=None)
def _lam(m, n):
  if n == 0: return 1
  return (1 << (n*(n+m-1))) - sum(
    math.comb(n, k) * (1 << ((n-k)*(n-1))) * _lam(m, k) for k in range(n))

# _sssink(n): simple digraphs on n labeled vertices where fixed source s
# reaches every vertex AND every vertex reaches fixed sink t (s != t for
# n >= 2).  Derivation: among the _itilda(n) digraphs with coreach(t) = V
# (edge-reversal of the fixed-source count), classify by S = reach(s).  t must
# lie in S (s reaches t since coreach(t) = V), edges S -> V\S are absent by
# maximality of S, G[S] is itself a source/sink digraph on k = |S| vertices,
# and the remaining vertices with their edges into S form a lambda
# configuration (every outside vertex must still reach t, hence reach S).
@lru_cache(maxsize=None)
def _sssink(n):
  if n <= 1: return 1
  return _itilda(n) - sum(
    math.comb(n-2, k-2) * _sssink(k) * _lam(k, n-k) for k in range(2, n))

# _rooted_dags(n): labeled DAGs where a fixed vertex reaches every vertex.
# In a DAG the entry is forced to be the unique indegree-0 vertex, so
# n * _rooted_dags(n) = A003025(n) (labeled DAGs with exactly one out-point).
# Same reach-set decomposition as _itilda, restricted to DAGs: crossing edges
# only run V\S -> S, so acyclicity splits across the two sides.
@lru_cache(maxsize=None)
def _rooted_dags(n):
  if n == 0: return 1
  return count_labeled_dags(n) - sum(
    math.comb(n-1, k-1) * _rooted_dags(k) * count_labeled_dags(n-k)
    * (1 << (k*(n-k))) for k in range(1, n))

# _lam_dag(k, m): the acyclic analogue of _lam -- DAG on m internal vertices
# plus internal->external edges to k externals, every internal reaching an
# external.  b = number of vertices that fail to reach an external.
@lru_cache(maxsize=None)
def _lam_dag(k, m):
  if m == 0: return 1
  return count_labeled_dags(m) * (1 << (m*k)) - sum(
    math.comb(m, b) * count_labeled_dags(b) * (1 << ((m-b)*b)) * _lam_dag(k, m-b)
    for b in range(1, m+1))

# _sssink_dag(n): labeled DAGs with fixed source reaching all and all reaching
# fixed sink; same decomposition as _sssink with the acyclic ingredients.
@lru_cache(maxsize=None)
def _sssink_dag(n):
  if n <= 1: return 1
  return _rooted_dags(n) - sum(
    math.comb(n-2, k-2) * _sssink_dag(k) * _lam_dag(k, n-k) for k in range(2, n))

def count_labeled_cfgs(n, single_sink=False, dag=False, loops=False):
  """Labeled CFGs on n vertices with fixed entry (vertex 1) reaching all
  vertices; single_sink additionally requires all vertices to reach a fixed
  exit (vertex n).  Entry and exit are *distinguished* vertices and may have
  in-/out-edges (a loop back to the entry is a legal CFG); for the structural
  in-degree-0 / out-degree-0 notion use count_labeled_single_source.  dag
  restricts to acyclic (loops must then be False)."""
  if dag:
    if loops: raise ValueError("DAGs cannot have self-loops")
    return _sssink_dag(n) if single_sink else _rooted_dags(n)
  base = _sssink(n) if single_sink else _itilda(n)
  return base << (n if loops else 0)

# -- single-source / single-sink counts (structural, OEIS nomenclature) --------
# A "global source" is a vertex of in-degree 0 with a directed path to every
# vertex (necessarily unique); a "global sink" dually.  This differs from the
# distinguished-entry CFG notion whenever the graph has cycles through the
# entry: a CFG becomes single-source exactly by inserting a virtual root, the
# construction needed for genuinely multi-entry code (e.g. binary exports
# with distinct prologues converging on shared code) and for maintaining
# dominators; a virtual exit likewise forces a global sink for postdominators.
# On DAGs the two notions coincide (a reach-all entry has in-degree 0).

@lru_cache(maxsize=None)
def _strong_labeled(n):
  # A003030: strongly connected labeled digraphs (Robinson)
  if n <= 1: return 1
  return _itilda(n) - sum(
    math.comb(n-1, j-1) * _lam(j, n-j) * _strong_labeled(j)
    for j in range(1, n))

def count_labeled_single_source(n, single_sink=False, dag=False, loops=False):
  """Labeled digraphs where vertex 1 is a global source (in-degree 0,
  reaches every vertex); single_sink: vertex n is additionally a global sink
  (out-degree 0, reached by every vertex).  loops=True permits self-loops on
  the non-endpoint vertices only (a loop would give the endpoint nonzero
  degree).  OEIS relations, both verified in verify_graph_enum():
    A350792(n) = n * a(n)                      (source anywhere)
    A350790(n) = n*(n-1) * a_ss(n) for n >= 2  (source and sink anywhere)
    a_ss(n) = 2 * A003030(n-1) for n >= 3      (Robinson's Eqn 22)
  dag=True delegates to count_labeled_cfgs(dag=True): on DAGs single-source
  and distinguished-entry (CFG) coincide."""
  if dag:
    if loops: raise ValueError("DAGs cannot have self-loops")
    return count_labeled_cfgs(n, single_sink=single_sink, dag=True)
  if single_sink:
    base = 1 if n <= 2 else 2 * _strong_labeled(n-1)
    return base << (max(n-2, 0) if loops else 0)
  base = _lam(1, n-1) if n else 1
  return base << (max(n-1, 0) if loops else 0)

# ── labeled enumeration ──────────────────────────────────────────────────────

def _iter_masks(n, loops=False):
  if loops:
    yield from range(1 << (n*n))
  else:
    bits = [x*n + y for x in range(n) for y in range(n) if x != y]
    for i in range(1 << len(bits)):
      mask, j, k = 0, i, 0
      while j:
        if j & 1: mask |= 1 << bits[k]
        j >>= 1
        k += 1
      yield mask

def _enum_masks(n, dag=False, connected=False, entry=False, exit_=False,
                loops=False, source=False, sink=False):
  # entry/exit_: vertex 0 reaches all / all reach vertex n-1 (distinguished
  # endpoints, CFG style).  source/sink: additionally require in-degree 0 at
  # vertex 0 / out-degree 0 at vertex n-1 (structural global source/sink).
  full = (1 << n) - 1
  entry = entry or source
  exit_ = exit_ or sink
  if source or sink:
    # the degree constraints zero out whole rows/columns: enumerate only the
    # free cells (this is what makes n = 6 feasible for these families)
    cells = [x*n + y for x in range(n) for y in range(n)
             if ((loops and not dag) or x != y)
             and not (source and y == 0) and not (sink and x == n-1)]
    def _free_masks():
      for i in range(1 << len(cells)):
        mask, j, k = 0, i, 0
        while j:
          if j & 1: mask |= 1 << cells[k]
          j >>= 1
          k += 1
        yield mask
    masks = _free_masks()
  else:
    masks = _iter_masks(n, loops and not dag)
  for mask in masks:
    rows = _rows(mask, n)
    if source and n and any(rows[x] & 1 for x in range(n)): continue
    if sink and n and rows[n-1]: continue
    if dag and not _is_acyclic(rows, n): continue
    if entry and n and _closure(rows, 1) != full: continue
    if exit_ and n and _closure(_transpose(rows, n), 1 << (n-1)) != full:
      continue
    if connected and not entry and n and not _is_weakly_connected(rows, n):
      continue
    yield mask

def enum_labeled_digraphs(n, loops=False):
  return (mask_to_succ(m, n) for m in _enum_masks(n, loops=loops))

def enum_labeled_dags(n):
  return (mask_to_succ(m, n) for m in _enum_masks(n, dag=True))

def enum_labeled_connected_digraphs(n, loops=False):
  return (mask_to_succ(m, n)
          for m in _enum_masks(n, connected=True, loops=loops))

def enum_labeled_connected_dags(n):
  return (mask_to_succ(m, n) for m in _enum_masks(n, dag=True, connected=True))

def enum_labeled_cfgs(n, single_sink=False, dag=False, loops=False):
  """Labeled CFGs: entry is vertex 1, exit (if single_sink) is vertex n."""
  if dag and loops: raise ValueError("DAGs cannot have self-loops")
  return (mask_to_succ(m, n)
          for m in _enum_masks(n, dag=dag, entry=True, exit_=single_sink,
                               loops=loops))

def enum_labeled_single_source(n, single_sink=False, dag=False, loops=False):
  """Labeled single-source digraphs: vertex 1 is a global source (in-degree
  0, reaches all); single_sink: vertex n is a global sink (out-degree 0,
  reached by all).  See count_labeled_single_source."""
  if dag and loops: raise ValueError("DAGs cannot have self-loops")
  return (mask_to_succ(m, n)
          for m in _enum_masks(n, dag=dag, source=True, sink=single_sink,
                               loops=loops))

# ── canonical labeling (individualization-refinement, mini-nauty) ────────────
# Correct for any digraph with optional vertex colors; exponential worst case
# but with color refinement the practical cost is small at the sizes where
# exhaustive enumeration is feasible anyway (n <= 6).  This is the working
# replacement for the search_tree stub in graph.py.

def _neighbor_lists(mask, n):
  outs = [[y for y in range(n) if mask >> (x*n + y) & 1] for x in range(n)]
  ins = [[x for x in range(n) if mask >> (x*n + y) & 1] for y in range(n)]
  return outs, ins

def _refine(n, outs, ins, colors):
  # Iterated color refinement: a vertex's new color is determined by its old
  # color plus the multisets of colors on its out- and in-neighborhoods.
  # Renumbering by sorted signature keeps the refinement isomorphism-invariant.
  while True:
    sigs = [(colors[v],
             tuple(sorted(colors[u] for u in outs[v])),
             tuple(sorted(colors[u] for u in ins[v]))) for v in range(n)]
    order = {s: i for i, s in enumerate(sorted(set(sigs)))}
    new = tuple(order[s] for s in sigs)
    if new == colors: return colors
    colors = new

def _relabel_mask(mask, n, perm):
  m2 = 0
  for x in range(n):
    for y in range(n):
      if mask >> (x*n + y) & 1:
        m2 |= 1 << (perm[x]*n + perm[y])
  return m2

def canonical_mask(mask, n, colors=None):
  """Canonical form of a (vertex-colored) digraph: the minimum adjacency mask
  over all color-preserving relabelings, computed by refinement plus
  individualization of the first non-singleton color class.  Two digraphs are
  isomorphic (respecting colors) iff their canonical masks are equal.  In the
  canonical labeling, lower colors come first, so a root colored 0 lands on
  vertex 0 and a sink colored above all others lands on vertex n-1."""
  if n == 0: return 0
  outs, ins = _neighbor_lists(mask, n)
  colors = tuple(colors) if colors is not None else (0,)*n
  best = [None]
  def rec(colors):
    colors = _refine(n, outs, ins, colors)
    counts = {}
    for c in colors: counts[c] = counts.get(c, 0) + 1
    target = min((c for c in counts if counts[c] > 1), default=None)
    if target is None:
      perm = [0]*n
      for pos, v in enumerate(sorted(range(n), key=lambda u: colors[u])):
        perm[v] = pos
      m2 = _relabel_mask(mask, n, perm)
      if best[0] is None or m2 < best[0]: best[0] = m2
      return
    for v in range(n):
      if colors[v] == target:
        rec(tuple(colors[u]*2 if u == v else colors[u]*2 + 1
                  for u in range(n)))
  rec(colors)
  return best[0]

def _cfg_colors(n, single_sink=False):
  # entry gets the strictly smallest color, exit the strictly largest, so
  # color-preserving isomorphism fixes them and the canonical labeling puts
  # entry at 0 and exit at n-1.
  colors = [1]*n
  if n: colors[0] = 0
  if single_sink and n > 1: colors[n-1] = 2
  return tuple(colors)

def are_isomorphic(succ_a, succ_b, colors_a=None, colors_b=None):
  ma, na = succ_to_mask(succ_a)
  mb, nb = succ_to_mask(succ_b)
  if na != nb: return False
  return canonical_mask(ma, na, colors_a) == canonical_mask(mb, nb, colors_b)

# ── non-isomorphic enumeration (canonical-form deduplication) ────────────────

def _enum_noniso_masks(n, colors=None, **flags):
  seen = set()
  for mask in _enum_masks(n, **flags):
    c = canonical_mask(mask, n, colors)
    if c not in seen:
      seen.add(c)
      yield c

def enum_nonisomorphic_digraphs(n, loops=False):
  return (mask_to_succ(m, n) for m in _enum_noniso_masks(n, loops=loops))

def enum_nonisomorphic_dags(n):
  return (mask_to_succ(m, n) for m in _enum_noniso_masks(n, dag=True))

def enum_nonisomorphic_connected_digraphs(n, loops=False):
  return (mask_to_succ(m, n)
          for m in _enum_noniso_masks(n, connected=True, loops=loops))

def enum_nonisomorphic_connected_dags(n):
  return (mask_to_succ(m, n)
          for m in _enum_noniso_masks(n, dag=True, connected=True))

# -- vertex-augmentation generation --------------------------------------------
# Non-isomorphic generation by extension: every (pointed) digraph on k
# vertices restricts to a (pointed) digraph on k-1 vertices by deleting any
# non-distinguished vertex, so the classes on k vertices are exactly the
# canonical forms obtained by adding one vertex (with every possible in/out
# neighborhood) to each class on k-1 vertices.  This avoids iterating all
# 2^(k(k-1)) labeled masks: the work is #classes(k-1) * 4^(k-1) canonical
# calls instead of 2^(k(k-1)).  Reachability conditions (entry reaches all /
# all reach exit) are NOT closed under vertex deletion, so the augmentation
# runs over the unrestricted pointed superfamily and the CFG conditions are
# filtered only at the final level.  DAG-ness IS closed under deletion, so
# dag=True prunes at every level.

def _embed_mask(mask, m):
  # re-index an m-vertex mask into m+1-vertex bit layout (new vertex = m)
  out = 0
  for x in range(m):
    row = (mask >> (x*m)) & ((1 << m) - 1)
    out |= row << (x*(m+1))
  return out

@lru_cache(maxsize=None)
def _aug_level(k, single_sink=False, dag=False, loops=False):
  """All entry-pointed (and exit-pointed if single_sink) digraph classes on
  k vertices, as a frozenset of canonical masks (entry at 0, exit at k-1)."""
  base = 2 if single_sink else 1
  if k < base:
    return frozenset([0] if k == 0 else [0, 1] if loops else [0])
  if k == base:
    reps = set()
    for mask in _iter_masks(k, loops and not dag):
      if dag and not _is_acyclic(_rows(mask, k), k): continue
      reps.add(canonical_mask(mask, k, _cfg_colors(k, single_sink)))
    return frozenset(reps)
  m = k - 1
  # colors for the augmented graph: entry at 0, old exit at m-1, new vertex m
  colors = [1]*k
  colors[0] = 0
  if single_sink: colors[m-1] = 2
  colors = tuple(colors)
  new_in = [sum(1 << (i*k + m) for i in range(m) if bits >> i & 1)
            for bits in range(1 << m)]
  new_out = [sum(1 << (m*k + i) for i in range(m) if bits >> i & 1)
             for bits in range(1 << m)]
  reps = set()
  for rep in _aug_level(m, single_sink, dag, loops):
    embedded = _embed_mask(rep, m)
    for ib in range(1 << m):
      for ob in range(1 << m):
        for lp in ((0, 1 << (m*k + m)) if loops and not dag else (0,)):
          mask = embedded | new_in[ib] | new_out[ob] | lp
          if dag and not _is_acyclic(_rows(mask, k), k): continue
          reps.add(canonical_mask(mask, k, colors))
  return frozenset(reps)

def enum_nonisomorphic_cfgs(n, single_sink=False, dag=False, loops=False):
  """CFGs up to entry-preserving (and exit-preserving) isomorphism, generated
  by vertex augmentation.  Yields canonical representatives (deterministic
  sorted order) with the entry at vertex 1 and, if single_sink, the exit at
  vertex n."""
  if dag and loops: raise ValueError("DAGs cannot have self-loops")
  if n == 0:
    yield {}
    return
  full = (1 << n) - 1
  if single_sink and n == 1:
    for mask in ((0, 1) if loops else (0,)):
      yield mask_to_succ(mask, 1)
    return
  for mask in sorted(_aug_level(n, single_sink, dag, loops)):
    rows = _rows(mask, n)
    if _closure(rows, 1) != full: continue
    if single_sink and _closure(_transpose(rows, n), 1 << (n-1)) != full:
      continue
    yield mask_to_succ(mask, n)

# ── unlabeled counting ───────────────────────────────────────────────────────

def _partitions(n, maxpart=None):
  if maxpart is None: maxpart = n
  if n == 0:
    yield []
    return
  for first in range(min(n, maxpart), 0, -1):
    for rest in _partitions(n - first, first):
      yield [first] + rest

def count_nonisomorphic_digraphs(n, loops=False):
  """A000273 (simple) / A000595 (loops) by Burnside over cycle types: a
  permutation with cycles of lengths l_i fixes 2^(sum gcd(l_i, l_j)) digraphs
  with loops; without loops subtract one orbit (the diagonal) per cycle."""
  total = 0
  nfact = math.factorial(n)
  for part in _partitions(n):
    z = 1
    mult = {}
    for l in part:
      mult[l] = mult.get(l, 0) + 1
    for l, m in mult.items():
      z *= l**m * math.factorial(m)
    orbits = sum(math.gcd(a, b) for a in part for b in part)
    if not loops: orbits -= len(part)
    total += (nfact // z) << orbits
  return total // nfact

# ── cycle-index series machinery ─────────────────────────────────────────────
# Python port of Andrew Howroyd's PARI programs from OEIS A122078 and A350794,
# which implement R. W. Robinson's method ("Counting digraphs with restrictions
# on the strong components", Combinatorics and Graph Theory '95, Eqns 18-21).
# A cycle index series is stored as a list indexed by vertex count n, each
# entry a dict mapping a cycle type (partition of n, ascending tuple) to an
# integer: the contribution of permutations with that cycle type.
# sum(values)/n! is then the unlabeled count by Burnside.  All arc-tracking
# variables specialize to plain integers here (yf(e) = 2 in Howroyd's code).

from fractions import Fraction

@lru_cache(maxsize=None)
def _parts(n):
  return tuple(tuple(reversed(p)) for p in _partitions(n))

def _permcount(p):
  # number of permutations of sum(p) elements with cycle type p
  denom = 1
  mult = {}
  for l in p: mult[l] = mult.get(l, 0) + 1
  for l, m in mult.items(): denom *= l**m * math.factorial(m)
  return math.factorial(sum(p)) // denom

def _cross(pi, pj):
  # arc orbits between cycles of pi and cycles of pj (one direction)
  return sum(math.gcd(a, b) for a in pi for b in pj)

def _mobius(n):
  m, i = 1, 2
  while i * i <= n:
    if n % i == 0:
      n //= i
      if n % i == 0: return 0
      m = -m
    i += 1
  if n > 1: m = -m
  return m

# -- acyclic digraph cycle index data (A122078 script, version 2) -------------

@lru_cache(maxsize=None)
def _dag_ci(nmax):
  # DagCycleIndexData: res[n] over partitions of n; A003087(n) = sum/n!
  res = [{(): 1}]
  for n in range(1, nmax+1):
    v = {}
    for i in range(1, n+1):
      j = n - i
      b = math.comb(n, i)
      for pj, ujv in res[j].items():
        for pi in _parts(i):
          w = (ujv * b * _permcount(pi) * (-1)**(len(pi)-1)
               * (1 << _cross(pi, pj)))
          col = tuple(sorted(pi + pj))
          v[col] = v.get(col, 0) + w
    res.append(v)
  return res

@lru_cache(maxsize=None)
def _dag_source_ci(nmax):
  # DagWithGlobalSourceCIData: res[n] (n >= 1) over partitions of the n-1
  # non-source vertices; the global source is a distinguished vertex, so
  # automorphisms act on the rest and A350415(n) = sum(res[n].values())/(n-1)!.
  res = [None, {(): 1}]
  for n in range(2, nmax+1):
    v = {}
    for i in range(1, n):
      j = n - i - 1
      b = math.comb(n-1, i)
      for pj, ujv in res[j+1].items():
        for pi in _parts(i):
          f = 1
          for s in pi:
            # source arcs into the cycle and arcs down to lower layers; the
            # -1 excludes "no incoming arc", forcing reachability from source
            f *= 2 * (1 << sum(math.gcd(s, t) for t in pj)) - 1
          col = tuple(sorted(pi + pj))
          v[col] = v.get(col, 0) + (ujv * b * _permcount(pi)
                                    * (-1)**(len(pi)-1) * f)
    res.append(v)
  return res

@lru_cache(maxsize=None)
def _dag_source_sink_ci(nmax):
  # DagWithGlobalSourceAndSinkCIData: like _dag_source_ci but the top layer
  # additionally carries a pointed sink, which must be a fixed point of the
  # automorphism (factor = number of 1-cycles in the top-layer cycle type).
  src = _dag_source_ci(max(nmax-1, 1))
  res = [None, {(): 1}]
  for n in range(2, nmax+1):
    v = {}
    for i in range(1, n):
      j = n - i - 1
      b = math.comb(n-1, i)
      for pj, ujv in src[j+1].items():
        for pi in _parts(i):
          w1 = pi.count(1)
          if w1 == 0: continue
          f = 1
          for s in pi:
            f *= 2 * (1 << sum(math.gcd(s, t) for t in pj)) - 1
          col = tuple(sorted(pi + pj))
          v[col] = v.get(col, 0) + (ujv * b * w1 * _permcount(pi)
                                    * (-1)**(len(pi)-1) * f)
    res.append(v)
  return res

# -- general digraph cycle index algebra (A350794 script) ---------------------

def _graph_ci(nmax, loops=False):
  # GraphCIData with DigraphEdges / DigraphWithLoopEdges: for each cycle type,
  # permcount * 2^(number of arc orbits under a permutation of that type)
  res = []
  for n in range(nmax+1):
    d = {}
    for p in _parts(n):
      e = 2 * sum(math.gcd(p[a], p[b])
                  for a in range(len(p)) for b in range(a))
      e += sum(p) - (0 if loops else len(p))
      d[p] = _permcount(p) << e
    res.append(d)
  return res

def _inv_ggf(blocks):
  # InvGgfCIData: z with z X blocks = 1, where X is the special product that
  # glues two structures with arbitrary arcs from one side to the other;
  # blocks = D (all digraphs) gives exp(-S), S = strongly connected
  nmax = len(blocks) - 1
  res = [{(): 1}]
  for n in range(1, nmax+1):
    v = {}
    for i in range(1, n+1):
      j = n - i
      b = math.comb(n, i)
      for pj, ujv in res[j].items():
        for pi, uiv in blocks[i].items():
          col = tuple(sorted(pi + pj))
          v[col] = v.get(col, 0) - ujv * b * uiv * (1 << _cross(pi, pj))
    res.append(v)
  return res

def _mul_ggf(lhs, rhs):
  # MulGgfCIData: lhs X rhs (special product with connecting arcs)
  nmax = min(len(lhs), len(rhs)) - 1
  out = []
  for n in range(nmax+1):
    v = {}
    for i in range(n+1):
      j = n - i
      b = math.comb(n, i)
      for pj, ujv in rhs[j].items():
        for pi, uiv in lhs[i].items():
          col = tuple(sorted(pi + pj))
          v[col] = v.get(col, 0) + ujv * b * uiv * (1 << _cross(pi, pj))
    out.append(v)
  return out

def _mul_ci(lhs, rhs):
  # MulCIData: ordinary product (disjoint union, no connecting arcs)
  nmax = min(len(lhs), len(rhs)) - 1
  out = []
  for n in range(nmax+1):
    v = {}
    for i in range(n+1):
      j = n - i
      b = math.comb(n, i)
      for pj, ujv in rhs[j].items():
        for pi, uiv in lhs[i].items():
          col = tuple(sorted(pi + pj))
          v[col] = v.get(col, 0) + ujv * b * uiv
    out.append(v)
  return out

def _shift_ci(inp, mult=1):
  # ShiftCIData: multiply by x, i.e. adjoin one distinguished extra vertex
  # (necessarily a fixed point of the automorphism); mult carries an optional
  # decoration count for that vertex (e.g. 2 for an optional self-loop).
  out = [{(): 0}]
  for n in range(1, len(inp)+1):
    v = {}
    for pi, uiv in inp[n-1].items():
      v[tuple(sorted((1,) + pi))] = n * uiv * mult
    out.append(v)
  return out

def _point_ci(inp):
  # PointCIData: distinguish one vertex (must be a fixed point)
  return [{p: val * p.count(1) for p, val in lvl.items()} for lvl in inp]

def _prim_log(inp):
  # power-series logarithm (input has constant term 1 at n = 0)
  nmax = len(inp) - 1
  res = [{(): 0}]
  for n in range(1, nmax+1):
    v = dict(inp[n])
    for i in range(1, n):
      j = n - i
      b = math.comb(n-1, i)
      for pj, ujv in res[j].items():
        for pi, uiv in inp[i].items():
          col = tuple(sorted(pi + pj))
          v[col] = v.get(col, 0) - ujv * b * uiv
    res.append(v)
  return res

def _log_ci(inp):
  # LogCIData: combinatorial (multiset-sense) logarithm;
  # -_log_ci(_inv_ggf(D)) is the cycle index data of strongly connected graphs
  nmax = len(inp) - 1
  lg = _prim_log(inp)
  res = [{(): 0}]
  for n in range(1, nmax+1):
    v = {}
    for d in range(1, n+1):
      if n % d: continue
      i = n // d
      r = _mobius(d) * (math.factorial(n) // math.factorial(i)) // d
      if r == 0: continue
      for pi, uiv in lg[i].items():
        col = tuple(sorted(x * d for x in pi))
        v[col] = v.get(col, 0) + r * uiv
    res.append(v)
  return res

def _neg_ci(inp):
  return [{p: -val for p, val in lvl.items()} for lvl in inp]

def _unlabeled_ogf(data):
  # UnlabeledOgf: Burnside sum; exact rationals (integral for genuine counts)
  return [Fraction(sum(lvl.values()), math.factorial(n))
          for n, lvl in enumerate(data)]

# -- ordinary power series helpers over Fraction (for Euler transforms) -------

def _ser_log(a):
  # a[0] == 1
  N = len(a)
  q = [Fraction(0)] * N
  for n in range(1, N):
    q[n] = a[n] - sum((Fraction(k) * q[k] * a[n-k]
                       for k in range(1, n)), Fraction(0)) / n
  return q

def _ser_exp(a):
  # a[0] == 0
  N = len(a)
  b = [Fraction(0)] * N
  b[0] = Fraction(1)
  for n in range(1, N):
    b[n] = sum((Fraction(k) * a[k] * b[n-k] for k in range(1, n+1)),
               Fraction(0)) / n
  return b

def _inv_euler_ogf(p):
  # InvEulerMTS: recover connected pieces from multisets; p[0] == 1
  N = len(p)
  q = _ser_log([Fraction(x) for x in p])
  out = [Fraction(0)] * N
  for i in range(1, N):
    mu = _mobius(i)
    if mu == 0: continue
    for k in range(1, (N-1)//i + 1):
      out[k*i] += Fraction(mu, i) * q[k]
  return out

def _euler_ogf(p):
  # EulerMTS: multisets of connected pieces; p[0] == 0 expected
  N = len(p)
  s = [Fraction(0)] * N
  for i in range(1, N):
    for k in range(1, (N-1)//i + 1):
      s[k*i] += Fraction(p[k], i)
  return _ser_exp(s)

def _to_ints(fr):
  for x in fr: assert x.denominator == 1, fr
  return [int(x) for x in fr]

def _monotone_cache(fn):
  # cache the longest series computed per flag; every level is computed
  # independently from lower levels, so prefixes are stable and a shorter
  # request can reuse a longer computation (callers index [n], never rely on
  # the returned length)
  cache = {}
  def wrapper(nmax, loops=False):
    cur = cache.get(loops)
    if cur is None or len(cur) <= nmax:
      cache[loops] = fn(nmax, loops)
    return cache[loops]
  wrapper.__name__ = fn.__name__
  wrapper.__doc__ = fn.__doc__
  return wrapper

@_monotone_cache
def _initially_v(nmax, loops=False):
  # InitiallyV: unlabeled digraphs with a global source (in-degree 0, reaches
  # every vertex): D X x*exp(-S).  loops=True gives A351052, loops=False
  # gives A350360.  Kept as an independent cross-check of the pointed-CFG
  # bijection (see count_nonisomorphic_cfgs).
  graphs = _graph_ci(nmax, loops=loops)
  tmp = _mul_ggf(graphs, _shift_ci(_inv_ggf(graphs))[:nmax+1])
  return _to_ints(_unlabeled_ogf(tmp))

@lru_cache(maxsize=None)
def _digraph_algebra(nmax, loops=False):
  # (D, exp(-S), S) cycle index data for digraphs / digraphs-with-loops
  D = _graph_ci(nmax, loops=loops)
  E = _inv_ggf(D)
  S = _neg_ci(_log_ci(E))
  return D, E, S

@_monotone_cache
def _init_finally_v(nmax, loops=False):
  # InitFinallyV (Robinson's Eqn 21): unlabeled digraphs with a global source
  # AND a global sink: x - x^2 + Euler(S) * (x*exp(-S) X x*exp(-S) X D).
  # loops=False gives A350794; loops=True (self-loops on the non-endpoint
  # vertices) is a new sequence.
  graphs = _graph_ci(nmax, loops=loops)
  E = _inv_ggf(graphs)
  xE = _shift_ci(E)[:nmax+1]
  big = _unlabeled_ogf(_mul_ggf(graphs, _mul_ggf(xE, xE)))
  sogf = [-x for x in _inv_euler_ogf(_unlabeled_ogf(E))]
  euler = _euler_ogf(sogf)
  out = [sum(euler[i] * big[n-i] for i in range(n+1)) for n in range(nmax+1)]
  if nmax >= 1: out[1] += 1
  if nmax >= 2: out[2] -= 1
  out[0] = Fraction(1)
  return _to_ints(out)

@_monotone_cache
def _pointed_initially(nmax, loops=False):
  # Entry-pointed digraphs whose entry reaches every vertex, counted up to
  # entry-preserving isomorphism: D X (Point(S)*exp(-S)) -- the pointed
  # analogue of Robinson's "initially connected" identity.  Its labeled
  # shadow, D X (n*S(n) . exp(-S)) under the special product
  # (A X B)(n) = sum C(n,k) 2^(k(n-k)) A(k) B(n-k), equals n*_itilda(n),
  # verified to n = 8.  For loops=False this coincides term-by-term with
  # A351052 (loopy digraphs with a global source) via the loop-encoding
  # bijection: replace each edge x->entry by a self-loop at x, making the
  # entry a genuine in-degree-0 global source that needs no pointing.
  D, E, S = _digraph_algebra(nmax, loops)
  out = _unlabeled_ogf(_mul_ggf(D, _mul_ci(_point_ci(S), E)))
  return _to_ints(out)

@_monotone_cache
def _doubly_pointed(nmax, loops=False):
  # Entry+exit-pointed digraphs (entry reaches all, all reach exit, entry !=
  # exit for n >= 2) up to isomorphism fixing both points.  This is the
  # pointed analogue of Robinson's Eqn 20 with every endpoint factor S
  # replaced by its pointed version:
  #   DPt(S) - Pt(S)^2 + Euler(S) * (Pt(S)e^-S X Pt(S)e^-S X D)
  # where Pt marks one fixed point of the automorphism (the endpoint inside
  # the source/sink strong component) and DPt marks an ordered pair of
  # distinct fixed points (both endpoints in one strong graph).  The labeled
  # shadow reproduces n(n-1)*_sssink(n) exactly for n <= 8, and the values
  # match brute-force canonical enumeration for n <= 5 (simple) / n <= 4
  # (loops).
  D, E, S = _digraph_algebra(nmax, loops)
  Pt = _point_ci(S)
  DPt = [{p: v * p.count(1) * (p.count(1) - 1) for p, v in lvl.items()}
         for lvl in S]
  PtE = _mul_ci(Pt, E)
  big = _unlabeled_ogf(_mul_ggf(PtE, _mul_ggf(PtE, D)))
  euler = _euler_ogf(_to_ints(_unlabeled_ogf(S)))
  prod = [sum(euler[i] * big[n-i] for i in range(n+1))
          for n in range(nmax+1)]
  dpt = _unlabeled_ogf(DPt)
  ptpt = _unlabeled_ogf(_mul_ci(Pt, Pt))
  out = [dpt[n] - ptpt[n] + prod[n] for n in range(nmax+1)]
  out[0] = Fraction(1)
  if nmax >= 1: out[1] = Fraction(2 if loops else 1)  # entry = exit, n = 1
  return _to_ints(out)

# -- unlabeled counts, all via exact formulas (no brute force) ----------------

@lru_cache(maxsize=None)
def count_nonisomorphic_dags(n):
  """A003087: acyclic digraphs up to isomorphism (Robinson's method)."""
  ci = _dag_ci(n)
  return sum(ci[n].values()) // math.factorial(n)

def count_nonisomorphic_connected_digraphs(n, loops=False):
  """A003085 (simple): weakly connected digraphs up to isomorphism, by
  inverse Euler transform of A000273 (A000595 for loops)."""
  if n == 0: return 1
  tot = [1] + [count_nonisomorphic_digraphs(k, loops) for k in range(1, n+1)]
  return _to_ints(_inv_euler_ogf(tot))[n]

def count_nonisomorphic_connected_dags(n):
  """A101228: weakly connected DAGs up to isomorphism, by inverse Euler
  transform of A003087."""
  if n == 0: return 1
  tot = [count_nonisomorphic_dags(k) for k in range(n+1)]
  return _to_ints(_inv_euler_ogf(tot))[n]

def count_nonisomorphic_cfgs(n, single_sink=False, dag=False, loops=False):
  """CFGs up to entry-(and exit-)preserving isomorphism, all via exact
  cycle-index formulas.  OEIS status:
    dag, multi-sink:  A350415 (global-source DAGs; in a DAG the reach-all
                      entry is forced to be the unique in-degree-0 vertex,
                      so entry-pointed iso = plain iso)
    dag, single-sink: A345258 (one-source one-sink DAGs)
    cyclic, multi-sink, simple: A351052 via the loop-encoding bijection
    cyclic, single-sink, and every loops=True cyclic variant: new sequences
                      (see OEIS_PROPOSALS)."""
  if dag:
    if loops: raise ValueError("DAGs cannot have self-loops")
    if n == 0: return 1
    ci = _dag_source_sink_ci(n) if single_sink else _dag_source_ci(n)
    return sum(ci[n].values()) // math.factorial(n-1)
  if n == 0: return 1
  seq = _doubly_pointed(n, loops) if single_sink else _pointed_initially(n, loops)
  return seq[n]

def count_nonisomorphic_single_source(n, single_sink=False, dag=False,
                                      loops=False):
  """Single-source digraphs (global source: in-degree 0, reaches all) up to
  isomorphism; single_sink adds a global sink.  Plain isomorphism suffices:
  the endpoints are structurally unique, so nothing needs pointing.  OEIS:
    simple, source only:  A350360      loops, source only:  A351052
    simple, source+sink:  A350794      loops, source+sink:  new sequence
    dag=True delegates to count_nonisomorphic_cfgs(dag=True) = A350415 /
    A345258 (on DAGs single-source and distinguished-entry coincide).
  Note A351052 = count_nonisomorphic_cfgs(n) as well -- the loop-encoding
  bijection identifies loopy single-source digraphs with simple pointed
  CFGs."""
  if dag:
    if loops: raise ValueError("DAGs cannot have self-loops")
    return count_nonisomorphic_cfgs(n, single_sink=single_sink, dag=True)
  if n == 0: return 1
  seq = _init_finally_v(n, loops) if single_sink else _initially_v(n, loops)
  return seq[n]

def enum_nonisomorphic_single_source(n, single_sink=False, dag=False,
                                     loops=False):
  """Non-isomorphic single-source (and -sink) digraphs; yields canonical
  representatives with the source at vertex 1 (and sink at vertex n).
  Coloring the structurally-unique endpoints does not alter the isomorphism
  classes, so the CFG canonical labeler is reused for stable output."""
  if dag:
    yield from enum_nonisomorphic_cfgs(n, single_sink=single_sink, dag=True)
    return
  if n == 0:
    yield {}
    return
  seen = set()
  for mask in _enum_masks(n, source=True, sink=single_sink, loops=loops):
    c = canonical_mask(mask, n, _cfg_colors(n, single_sink))
    if c not in seen:
      seen.add(c)
      yield mask_to_succ(c, n)

def _count_noniso_by_enum(n, single_sink=False, dag=False, loops=False,
                          structural=False):
  # brute-force reference implementation of count_nonisomorphic_cfgs /
  # count_nonisomorphic_single_source, kept for cross-validation of the
  # formulas (feasible to n = 5)
  if structural:
    return sum(1 for _ in enum_nonisomorphic_single_source(
      n, single_sink=single_sink, dag=dag, loops=loops))
  return sum(1 for _ in _enum_noniso_masks(
    n, colors=_cfg_colors(n, single_sink), dag=dag, entry=True,
    exit_=single_sink, loops=loops))

# ── the reducibility axis ────────────────────────────────────────────────────
# Reducibility (Hecht--Ullman T1/T2) is defined for any family with a
# distinguished entry from which every vertex is reachable, so it splits every
# CFG and single-source family (with or without exit/sink, loops) into
# reducible/irreducible.  Self-loops never affect reducibility (T1 deletes
# them), so labeled loops=True counts are again the simple counts times 2^n
# (times 2^(n-1) / 2^(n-2) for single-source / -sink, whose endpoints cannot
# carry loops); unlabeled loopy counts are genuinely distinct.  Edges into the
# entry are always back edges (the entry dominates everything), which makes
# the loop-encoding bijection reducibility-preserving: reducible loopy
# single-source digraphs == reducible simple CFGs, both labeled (up to the
# free 2^(n-1) entry-in-edge factor) and unlabeled.  DAG families are entirely
# reducible (no cycles), so their reducible counts equal the existing DAG
# counts and get no separate functions.
#
# EVERY reducible flow-graph family here has an exact polynomial-time
# formula: the labeled families via the SCC-decomposition recurrences
# (_reducible_labeled_system; the exit/sink variants add a second, mirrored
# co-reachability inclusion-exclusion), and the unlabeled families via exact
# Burnside formulas from the equivariant version of the same system
# (_reducible_unlabeled).  The enumeration paths are retained as
# cross-validation oracles.  Election-based reducibility of general digraphs
# (no root at all) is further below; only its some/every graph counts remain
# enumeration-only (the missing piece is the number of strong digraphs with
# at least one / with all valid headers, which the assembly layer would
# consume via the marked-source identity).  Known structure of the all-valid
# stratum: m <= |E| <= 2(m-1) (tree density; the maximum is attained by
# doubled trees; verified exhaustively through m = 6), closure under edge
# reversal, and an exactly-solvable subfamily: the unique-entry-EDGE strong
# digraphs (count_labeled_strong_uee) match A052873 shifted by one at every
# computed term, a closed form -- an OEIS comment-contribution candidate.

def _mask_reducible(mask, n, entry=0):
  #T1/T2 collapsibility: reducible iff self-loop deletion (T1) and
  #unique-predecessor contraction (T2, never the entry) collapse the graph to
  #the entry alone.  Precondition: every vertex reachable from entry.
  if n == 0: return True
  rows = _rows(mask, n)
  g, pred = {}, {v: set() for v in range(n)}
  for x in range(n):
    s = set()
    r = rows[x] & ~(1 << x)
    while r:
      y = (r & -r).bit_length() - 1
      s.add(y); pred[y].add(x)
      r &= r - 1
    g[x] = s
  work = True
  while work:
    work = False
    for v in [u for u in g if u != entry and len(pred[u]) == 1]:
      p = next(iter(pred[v]))
      g[p].discard(v)
      for w in g[v]:
        pred[w].discard(v)
        if w != p: g[p].add(w); pred[w].add(p)
      del g[v]; del pred[v]
      work = True
  return len(g) == 1

def _mask_reducible_dom(mask, n, entry=0):
  #independent reducibility oracle for cross-validation: compute dominators
  #(naive iterative), remove the retreating edges (u,v) with v dominating u,
  #and test acyclicity of the rest -- the classical characterization.
  if n == 0: return True
  rows = _rows(mask, n)
  full = (1 << n) - 1
  dom = [full] * n
  dom[entry] = 1 << entry
  preds = _transpose(rows, n)
  changed = True
  while changed:
    changed = False
    for v in range(n):
      if v == entry: continue
      p = preds[v] & ~(1 << v)
      new = full
      while p:
        u = (p & -p).bit_length() - 1
        new &= dom[u]
        p &= p - 1
      new |= 1 << v
      if new != dom[v]: dom[v] = new; changed = True
  fwd = [rows[v] & ~(1 << v) for v in range(n)]
  for u in range(n):
    r = fwd[u]
    while r:
      v = (r & -r).bit_length() - 1
      if dom[u] >> v & 1: fwd[u] &= ~(1 << v)
      r &= r - 1
  return _is_acyclic(fwd, n)

def is_reducible(succ, entry=1):
  """Hecht--Ullman T1/T2 reducibility of a graph in the repo's 1-based dict
  form.  Precondition: every vertex reachable from entry (true for everything
  the CFG/single-source enumerators yield, whose entry is vertex 1)."""
  mask, n = succ_to_mask(succ)
  return _mask_reducible(mask, n, sorted(succ).index(entry))

# The exact labeled recurrences.  A reducible flow graph rooted at r
# decomposes uniquely by its strongly connected components (Hecht--Ullman:
# reducible <=> every SCC has a single entry, recursively):
#   * each SCC is either a trivial vertex or a REGION -- a strongly connected
#     digraph with a header h such that deleting the (necessarily back-)edges
#     into h leaves a single-source reducible digraph rooted at h;
#   * cross edges run from arbitrary vertices to HEADERS of other blocks only
#     (single entry), the block-level relation is acyclic (the blocks are
#     exactly the SCCs), every block is reachable from the root block, and the
#     root block receives no cross edges (an edge into it would merge SCCs);
#   * a region on m vertices = a single-source reducible core D plus a
#     nonempty back-edge set into h meeting every sink SCC of D (that is what
#     makes it strongly connected):  #regions(m) =
#     sum_D prod_{sink blocks}(2^|s| - 1) * 2^(m - 1 - sum|s|).
# The system below computes, entirely in integer arithmetic,
#   B(v,k)  blocks-only assemblies (no cross edges),
#   D(v,k)  acyclic cross-assemblies (source-peeling inclusion-exclusion with
#           kernel 2^{v'(k-k')}: cross edges leave any vertex, enter headers),
#   A(v,K,a)     root-reachable assemblies, root out-capacity a,
#   Am(vu,vm,K)  the same with "marked" out-edge-free blocks of alternating
#                sign implementing the exact-sink weights via
#                prod_{sinks}(1 - 2^{-|s|}) expanded over out-free subsets
#                (the dyadic denominators aggregate to a global 2^{-vm}),
# and closes the loop with W(m) = #regions, c(m) = m*W(m) block contents.
# Validated against brute-force enumeration: R(1..5), S(1..6) and W(2..5)
# all match -- S(6) = 2274106 was confirmed by exhaustive T1/T2
# classification of all 27,344,896 labeled single-source digraphs on six
# nodes -- and the recurrences reproduce R(n) = 2^(n-1)*S(n) unprompted.

def _reducible_labeled_system(nmax):
  """Exact counts for all n <= nmax, cached at power-of-two capacities."""
  N = 8
  while N < nmax:
    N *= 2
  return _reducible_labeled_system_cached(N)

@lru_cache(maxsize=None)
def _reducible_labeled_system_cached(N):
  """Compute the six labeled reducible sequences through capacity N:
  returns (R, S, W, T, R2, S2): R[n-1] = reducible labeled CFGs rooted at
  node 1,
  S[n-1] = reducible labeled single-source digraphs (source = node 1),
  W[n-1] = strongly connected labeled digraphs reducible from node 1,
  T[n-1] = (digraph, election) pairs: labeled digraphs with an election of
  one valid header per source SCC (= sum_k D(n, k): no root, so no A-table),
  R2[n-1] = reducible CFGs with an exit reached by every node,
  S2[n-1] = reducible single-source digraphs with a global sink.
  The sink variants add a SECOND, mirrored exact-subset inclusion-exclusion:
  the set of blocks that reach the exit receives no edges from the rest (an
  edge into a co-reaching header would extend co-reachability), so it factors
  off self-contained, and the rest is root-reachable from the combined pool
  (the A-table's capacity parameter)."""
  if N >= 1:
    c, B, D, W = {1: 1}, {(0, 0): 1}, {(0, 0): 1}, {1: 1}
    A, Am = {}, {(0, 0, 0): 1}
    def extend_tables(v):
      for k in range(1, v + 1):
        B[(v, k)] = sum(comb(v - 1, m - 1) * c[m] * B.get((v - m, k - 1), 0)
                        for m in range(1, v - k + 2))
        tot = 0
        for kp in range(1, k + 1):
          sgn = 1 if kp % 2 == 1 else -1
          for vp in range(kp, v + 1):
            b = B.get((vp, kp), 0)
            if not b: continue
            rest = D.get((v - vp, k - kp), 0)
            if not rest: continue
            tot += sgn * comb(v, vp) * b * (1 << (vp * (k - kp))) * rest
        D[(v, k)] = tot
    def dm(vu, ku, vm, km):
      d = D.get((vu, ku), 0)
      if not d: return 0
      b = B.get((vm, km), 0)
      if not b: return 0
      return (d if km % 2 == 0 else -d) * b * (1 << (vu * km))
    def dmagg(vu, vm, K):
      return sum(dm(vu, ku, vm, K - ku) for ku in range(0, K + 1))
    def build_A(vu, a):
      for K in range(0, vu + 1):
        if vu == 0:
          A[(0, K, a)] = 1 if K == 0 else 0
          continue
        if K == 0:
          A[(vu, 0, a)] = 0
          continue
        tot = D.get((vu, K), 0) * (1 << (a * K))
        sub = 0
        for Kp in range(0, K):
          for vup in range(0, vu + 1):
            ar = A.get((vup, Kp, a), 0)
            if not ar: continue
            rest = D.get((vu - vup, K - Kp), 0)
            if not rest: continue
            sub += comb(vu, vup) * ar * rest * (1 << ((vu - vup) * Kp))
        A[(vu, K, a)] = tot - sub
    def build_Am(vu, vm):
      for K in range(0, vu + vm + 1):
        if vu == 0 and vm == 0: continue
        if K == 0:
          Am[(vu, vm, 0)] = 0
          continue
        tot = dmagg(vu, vm, K) * (1 << K)
        sub = 0
        for Kp in range(0, K):
          for vup in range(0, vu + 1):
            for vmp in range(0, vm + 1):
              ar = Am.get((vup, vmp, Kp), 0)
              if not ar: continue
              rest = dmagg(vu - vup, vm - vmp, K - Kp)
              if not rest: continue
              sub += (comb(vu, vup) * comb(vm, vmp) * ar * rest
                      * (1 << ((vu - vup) * Kp)))
        Am[(vu, vm, K)] = tot - sub
    for v in range(1, N + 1):
      if v >= 2:
        m1 = v - 1
        for vm in range(0, m1 + 1):
          build_Am(m1 - vm, vm)
        W[v] = sum(comb(m1, vm) * (1 << (m1 - vm))
                   * sum(Am.get((m1 - vm, vm, K), 0) for K in range(0, m1 + 1))
                   for vm in range(0, m1 + 1))
      c[v] = 1 if v == 1 else v * W[v]
      extend_tables(v)
    R, S, T = [], [], []
    for n in range(1, N + 1):
      for a in range(1, n + 1):
        build_A(n - a, a)
      S.append(1 if n == 1 else
               sum(A.get((n - 1, K, 1), 0) for K in range(n)))
      R.append(sum(comb(n - 1, a - 1) * W[a]
                   * sum(A.get((n - a, K, a), 0) for K in range(n - a + 1))
                   for a in range(1, n + 1)))
      T.append(sum(D.get((n, k), 0) for k in range(1, n + 1)))
    #sink variants (A is now built for every (vu, K, a) with vu + a <= N):
    #G2[v][K] = assemblies on v middle vertices plus free edges into a global
    #sink t, root capacity 1 (the source), acyclic + root-reachable + every
    #block reaches t; G3[(v, a)][K] = the same for a pointed exit living in
    #one of the middle blocks (forced into the co-reaching part), root
    #capacity a, and no separate sink vertex (the exit keeps its out-edges)
    G2 = {0: {0: 1}}
    for v in range(1, N - 1):
      out = {}
      for K in range(1, v + 1):
        a1 = A.get((v, K, 1), 0)
        if a1: out[K] = a1 << v
      for u in range(0, v):
        cu = comb(v, u)
        for Ku, gu in G2[u].items():
          if not gu: continue
          for Kr in range(1, v - u + 1):
            ar = A.get((v - u, Kr, 1 + u), 0)
            if not ar: continue
            out[Ku + Kr] = out.get(Ku + Kr, 0) - cu * gu * ar
      G2[v] = out
    S2 = [1, 1] + [2 * sum(G2[n - 2].values()) for n in range(3, N + 1)]
    G3 = {}
    for a in range(1, N):
      G3[(0, a)] = {}
      for v in range(1, N - a + 1):
        out = {}
        for K in range(1, v + 1):
          ar = A.get((v, K, a), 0)
          if ar: out[K] = ar
        for u in range(1, v):
          cu = comb(v - 1, u - 1)
          for Ku, gu in G3[(u, a)].items():
            if not gu: continue
            for Kr in range(1, v - u + 1):
              ar = A.get((v - u, Kr, a + u), 0)
              if not ar: continue
              out[Ku + Kr] = out.get(Ku + Kr, 0) - cu * gu * ar
        G3[(v, a)] = out
    R2 = [1] + [W[n] + sum(comb(n - 2, a - 1) * W[a]
                           * sum(G3[(n - a, a)].values())
                           for a in range(1, n))
                for n in range(2, N + 1)]
    return tuple(tuple(seq) for seq in
                 (R, S, [W[n] for n in range(1, N + 1)], T, R2, S2))
  return ((),) * 6

def enum_labeled_reducible_cfgs(n, single_sink=False, loops=False):
  return (mask_to_succ(m, n)
          for m in _enum_masks(n, entry=True, exit_=single_sink, loops=loops)
          if _mask_reducible(m, n))

def count_labeled_reducible_cfgs(n, single_sink=False, loops=False):
  """Reducible labeled CFGs (entry = node 1; single_sink: node n reached by
  all).  loops=True is 2^n times the simple count (T1).  Both counts are
  exact recurrences (_reducible_labeled_system): the entry-only count is
  also 2^(n-1) times the single-source count via the entry-in-edge factor,
  and the exit variant adds the mirrored co-reachability
  inclusion-exclusion."""
  if loops: return (1 << n) * count_labeled_reducible_cfgs(n, single_sink)
  if n == 0: return 1
  return _reducible_labeled_system(n)[4 if single_sink else 0][n - 1]

def enum_labeled_reducible_single_source(n, single_sink=False, loops=False):
  return (mask_to_succ(m, n)
          for m in _enum_masks(n, source=True, sink=single_sink, loops=loops)
          if _mask_reducible(m, n))

def count_labeled_reducible_single_source(n, single_sink=False, loops=False):
  """Reducible labeled single-source digraphs (global source = node 1;
  single_sink: global sink = node n).  loops=True is 2^(n-1) times the simple
  count when single_sink is False (the source cannot carry a loop) and
  2^(n-2) times when it is (nor can the sink), n >= 2.  Both counts are
  exact recurrences (_reducible_labeled_system)."""
  if loops:
    if n <= 1: return count_labeled_reducible_single_source(n, single_sink)
    shift = n - (2 if single_sink else 1)
    return (1 << shift) * count_labeled_reducible_single_source(n, single_sink)
  if n == 0: return 1
  return _reducible_labeled_system(n)[5 if single_sink else 1][n - 1]

def count_labeled_reducible_strong(n):
  """Strongly connected labeled digraphs on n nodes that are reducible as a
  flow graph rooted at node 1 (T1/T2 from node 1 collapses the graph) --
  the 'regions' of the SCC decomposition.  Exact recurrence."""
  if n == 0: return 1
  return _reducible_labeled_system(n)[2][n - 1]

def count_nonisomorphic_reducible_strong(n, loops=False):
  """Pointed regions up to pointed isomorphism: strongly connected digraphs
  with a distinguished vertex at which they are reducible.  EXACT via the
  equivariant system."""
  if n == 0: return 1
  return _reducible_unlabeled(n, "W", loops=loops)

# ── the equivariant system: exact UNLABELED reducible counts ─────────────────
# For a permutation sigma fixing the root, a sigma-invariant reducible flow
# graph decomposes sigma-invariantly into its SCC blocks (the decomposition is
# canonical), and the entire labeled system transfers to the ORBIT level:
#   * sigma permutes the blocks; an orbit of length l has return map
#     alpha = sigma^l|B, a pointed automorphism of the block (headers map to
#     headers, so alpha fixes the header).  An orbit whose alpha has cycle
#     type gamma (t parts summing to the block size m) occupies vertex cycles
#     of lengths l*gamma_i; a given set of t concrete sigma-cycles admits
#     l^(t-1) distinct orbit partitions (relative offsets modulo simultaneous
#     rotation), each carrying one invariant structure per alpha-invariant
#     pointed region:  content(l, gamma) = l^(t-1) * f1(gamma) * Wfix(gamma
#     minus one part 1)  (f1 counts the alpha-fixed points available as
#     headers; no fixed point, no invariant pointed block).
#   * there are NO cross edges inside an orbit (any such edge closes a cycle
#     around the orbit at block level), the block relation is acyclic iff the
#     ORBIT relation is acyclic, and a block is reachable from the sigma-fixed
#     root block iff its orbit is: acyclicity peeling (inclusion-exclusion
#     over invariant source sets = sets of source orbits, sign by ORBIT count)
#     and the reachable-exact-subset subtraction go through verbatim.
#   * kernels: each orbit's headers form one sigma-cycle of length exactly l,
#     so invariant cross-edge sets from vertex cycles V into header cycles K
#     number 2^kappa(V, K) with kappa = sum of gcd(p, q); invariant back-edge
#     sets into a region's header have one cell orbit per vertex cycle, and an
#     invariant set hits a sink block iff it hits the block's whole orbit, so
#     the sink-hitting product becomes prod_{sink orbits}(2^{t_O} - 1),
#     expanded by marked out-edge-free orbits with sign (-1)^{#marked orbits}.
# Tables mirror the labeled ones with (v, k) generalized to multisets of
# concrete-cycle lengths (ascending tuples; binomials over multiplicities
# choose concrete cycles); the labeled system is the specialization to the
# all-ones type.  Burnside over the types mu of the non-root vertices then
# gives the unlabeled counts:  u(n) = sum_mu permcount(mu)*fix(mu) / (n-1)!.
# (Entry-preserving isomorphism IS the S_{n-1} action for CFGs; a single
# source is canonical, so plain isomorphism classes of single-source graphs
# also biject with root-fixing orbits.)  Self-loops contribute an invariant
# factor 2^{#cycles fixed} per type, whence the loopy variants.  Validated:
# identity types reproduce R, S, W (n <= 8); every cycle type at n <= 5
# matches brute enumeration of the sigma-invariant graphs for all three
# families; the Burnside sums reproduce every enumeration-derived unlabeled
# term (n <= 6, including single-source 19,794 and loopy CFG 275,878) and the
# loop-encoding bijection identity (unlabeled reducible CFGs = unlabeled
# reducible loopy single-source graphs) emerges unprompted.

_red_eq_state = {"B": {}, "D": {}, "A": {}, "dm": {}, "Am": {}, "W": {},
                 "cont": {}}

def _ms_subs(V):
  #all sub-multisets of the multiset V (ascending tuples)
  items = sorted(Counter(V).items())
  def rec(i):
    if i == len(items):
      yield ()
      return
    L, m = items[i]
    for rest in rec(i + 1):
      for k in range(m + 1):
        yield (L,) * k + rest
  for s in rec(0):
    yield tuple(sorted(s))

def _ms_choice(V, U):
  cv, cu = Counter(V), Counter(U)
  out = 1
  for l, m in cu.items(): out *= comb(cv[l], m)
  return out

def _ms_sub(V, U):
  c = Counter(V)
  c.subtract(U)
  out = []
  for l, m in c.items(): out += [l] * m
  return tuple(sorted(out))

def _ms_kappa(V, K):
  return sum(math.gcd(p, q) for p in V for q in K)

def _eq_content(l, gamma):
  cont = _red_eq_state["cont"]
  key = (l, gamma)
  if key not in cont:
    f1 = gamma.count(1)
    cont[key] = 0 if f1 == 0 else \
      (l ** (len(gamma) - 1)) * f1 * _eq_W(_ms_sub(gamma, (1,)))
  return cont[key]

def _eq_B(V):
  memo = _red_eq_state["B"]
  if V not in memo:
    if not V:
      memo[V] = {(): 1}
    else:
      L = V[-1]
      Vp = _ms_sub(V, (L,))
      out = {}
      for l in range(1, L + 1):
        if L % l: continue
        Vdiv = tuple(x for x in Vp if x % l == 0)
        for U in _ms_subs(Vdiv):
          gamma = tuple(sorted((L // l,) + tuple(u // l for u in U)))
          c = _eq_content(l, gamma)
          if not c: continue
          ch = _ms_choice(Vp, U) * c
          for K2, b in _eq_B(_ms_sub(Vp, U)).items():
            K = tuple(sorted(K2 + (l,)))
            out[K] = out.get(K, 0) + ch * b
      memo[V] = out
  return memo[V]

def _eq_D(V):
  memo = _red_eq_state["D"]
  if V not in memo:
    if not V:
      memo[V] = {(): 1}
    else:
      out = {}
      for P in _ms_subs(V):
        if not P: continue
        ch = _ms_choice(V, P)
        Dr = _eq_D(_ms_sub(V, P))
        for Kp, bp in _eq_B(P).items():
          if not bp: continue
          sgn = 1 if len(Kp) % 2 == 1 else -1
          for Kr, dr in Dr.items():
            if not dr: continue
            K = tuple(sorted(Kp + Kr))
            out[K] = out.get(K, 0) + sgn*ch*bp*(1 << _ms_kappa(P, Kr))*dr
      memo[V] = out
  return memo[V]

def _eq_A(V, rho):
  memo = _red_eq_state["A"]
  key = (V, rho)
  if key not in memo:
    if not V:
      memo[key] = {(): 1}
    else:
      out = {}
      for K, d in _eq_D(V).items():
        if d: out[K] = out.get(K, 0) + (d << _ms_kappa(rho, K))
      for Vp in _ms_subs(V):
        if Vp == V: continue
        rest = _ms_sub(V, Vp)
        ch = _ms_choice(V, Vp)
        Dr = _eq_D(rest)
        for Kp, a in _eq_A(Vp, rho).items():
          if not a: continue
          for Kr, d in Dr.items():
            if not d: continue
            K = tuple(sorted(Kp + Kr))
            out[K] = out.get(K, 0) - ch*a*d*(1 << _ms_kappa(rest, Kp))
      memo[key] = out
  return memo[key]

def _eq_dm(Vu, Vm):
  memo = _red_eq_state["dm"]
  key = (Vu, Vm)
  if key not in memo:
    out = {}
    Bm = _eq_B(Vm)
    for Ku, d in _eq_D(Vu).items():
      if not d: continue
      for Km, b in Bm.items():
        if not b: continue
        sgn = 1 if len(Km) % 2 == 0 else -1
        K = tuple(sorted(Ku + Km))
        out[K] = out.get(K, 0) + sgn*d*b*(1 << _ms_kappa(Vu, Km))
    memo[key] = out
  return memo[key]

def _eq_Am(Vu, Vm):
  memo = _red_eq_state["Am"]
  key = (Vu, Vm)
  if key not in memo:
    if not Vu and not Vm:
      memo[key] = {(): 1}
    else:
      out = {}
      for K, d in _eq_dm(Vu, Vm).items():
        if d: out[K] = out.get(K, 0) + (d << len(K))
      for Vup in _ms_subs(Vu):
        for Vmp in _ms_subs(Vm):
          if Vup == Vu and Vmp == Vm: continue
          ru, rm = _ms_sub(Vu, Vup), _ms_sub(Vm, Vmp)
          ch = _ms_choice(Vu, Vup) * _ms_choice(Vm, Vmp)
          Dr = _eq_dm(ru, rm)
          for Kp, a in _eq_Am(Vup, Vmp).items():
            if not a: continue
            for Kr, d in Dr.items():
              if not d: continue
              K = tuple(sorted(Kp + Kr))
              out[K] = out.get(K, 0) - ch*a*d*(1 << _ms_kappa(ru, Kp))
      memo[key] = out
  return memo[key]

def _eq_W(delta):
  memo = _red_eq_state["W"]
  if delta not in memo:
    if not delta:
      memo[delta] = 1
    else:
      tot = 0
      for Vm in _ms_subs(delta):
        Vu = _ms_sub(delta, Vm)
        s = sum(_eq_Am(Vu, Vm).values())
        if s: tot += _ms_choice(delta, Vm) * (1 << len(Vu)) * s
      memo[delta] = tot
  return memo[delta]

def _eq_G2(V):
  #equivariant sink table: sigma-invariant assemblies on cycle multiset V
  #plus invariant edge sets into a fixed global sink t (one cell orbit per
  #cycle), root capacity one fixed cell, every block reaches t
  memo = _red_eq_state.setdefault("G2", {})
  if V not in memo:
    out = {}
    for K, a in _eq_A(V, (1,)).items():
      if a: out[K] = a << len(V)
    for U in _ms_subs(V):
      if U == V: continue
      ch = _ms_choice(V, U)
      rest = _ms_sub(V, U)
      for Ku, gu in _eq_G2(U).items():
        if not gu: continue
        for Kr, ar in _eq_A(rest, (1,) + U).items():
          if not ar: continue
          K = tuple(sorted(Ku + Kr))
          out[K] = out.get(K, 0) - ch * gu * ar
    memo[V] = out
  return memo[V]

def _eq_G3(V, rho):
  #the pointed-exit version: V includes the exit's designated fixed cell
  #(forced into the co-reaching part), root-region profile rho
  memo = _red_eq_state.setdefault("G3", {})
  key = (V, rho)
  if key not in memo:
    out = {K: a for K, a in _eq_A(V, rho).items() if a}
    Vp = _ms_sub(V, (1,))
    for U0 in _ms_subs(Vp):
      if U0 == Vp: continue
      U = tuple(sorted(U0 + (1,)))
      ch = _ms_choice(Vp, U0)
      rest = _ms_sub(V, U)
      for Ku, gu in _eq_G3(U, rho).items():
        if not gu: continue
        for Kr, ar in _eq_A(rest, tuple(sorted(rho + U))).items():
          if not ar: continue
          K = tuple(sorted(Ku + Kr))
          out[K] = out.get(K, 0) - ch * gu * ar
    memo[key] = out
  return memo[key]

def _eq_S2(mu):
  return sum(_eq_G2(mu).values()) * (2 if mu else 1)

def _eq_R2(mu):
  tot = _eq_W(tuple(sorted((1,) + mu)))  #single region containing the exit
  for g0 in _ms_subs(mu):
    w = _eq_W(g0)
    if not w: continue
    V = tuple(sorted((1,) + _ms_sub(mu, g0)))
    tot += _ms_choice(mu, g0) * w * sum(_eq_G3(V, (1,) + g0).values())
  return tot

def _eq_S(mu):
  return sum(_eq_A(mu, (1,)).values())

def _eq_R(mu):
  tot = 0
  for g0 in _ms_subs(mu):
    w = _eq_W(g0)
    if not w: continue
    rho = tuple(sorted((1,) + g0))
    tot += _ms_choice(mu, g0) * w * sum(_eq_A(_ms_sub(mu, g0), rho).values())
  return tot

def _eq_brute_fix(n, mu, kind):
  #reference for the equivariant tables: count the digraphs invariant under a
  #concrete permutation (root 0 fixed -- and for the sink kinds the exit
  #n-1 -- with cycles of lengths mu on the rest) by enumerating the
  #invariant edge sets, one bit per cell orbit
  perm = list(range(n))
  nxt = 1
  for L in mu:
    cyc = list(range(nxt, nxt + L))
    for i in range(L): perm[cyc[i]] = cyc[(i + 1) % L]
    nxt += L
  t = n - 1
  cells = [(x, y) for x in range(n) for y in range(n)
           if x != y and not (kind in ("S", "S2") and y == 0)
           and not (kind == "S2" and x == t)]
  seen, orbits = set(), []
  for c in cells:
    if c in seen: continue
    orb, cur = [], c
    while cur not in seen:
      seen.add(cur); orb.append(cur)
      cur = (perm[cur[0]], perm[cur[1]])
    orbits.append(orb)
  full = (1 << n) - 1
  count = 0
  for pick in range(1 << len(orbits)):
    mask, p, i = 0, pick, 0
    while p:
      if p & 1:
        for (x, y) in orbits[i]: mask |= 1 << (x * n + y)
      p >>= 1; i += 1
    rows = _rows(mask, n)
    if _closure(rows, 1) != full: continue
    if kind == "W" and _closure(_transpose(rows, n), 1) != full: continue
    if kind in ("R2", "S2") and \
       _closure(_transpose(rows, n), 1 << t) != full: continue
    if _mask_reducible(mask, n, 0): count += 1
  return count

def _reducible_unlabeled(n, kind, loops=False):
  """Burnside over the cycle types of the non-distinguished vertices.
  kind: "S" = reducible single-source, "R" = reducible CFG (pointed),
  "W" = pointed regions (strong digraphs reducible at the distinguished
  vertex), "R2" = reducible CFGs with a pointed exit reached by every node,
  "S2" = reducible single-source digraphs with a global sink (R2/S2 fix two
  vertices, so the sum runs over the types of the other n-2)."""
  if n == 0: return 1
  fx = {"S": _eq_S, "R": _eq_R, "W": _eq_W, "R2": _eq_R2, "S2": _eq_S2}[kind]
  fixed = 2 if kind in ("R2", "S2") else 1
  if n < fixed:
    #n = 1 with a sink kind: entry = exit, a single vertex (loopable only in
    #the pointed-exit family, where neither endpoint is degree-constrained)
    return 2 if loops and kind == "R2" else 1
  tot = 0
  for mu in _parts(n - fixed):
    f = fx(mu)
    if loops:
      #one invariant self-loop orbit per cycle; the CFG entry/exit (and a
      #region header) may carry a loop, the global source and sink may not
      extra = {"S": 0, "S2": 0, "R": 1, "W": 1, "R2": 2}[kind]
      f *= 1 << (len(mu) + extra)
    tot += _permcount(mu) * f
  q, r = divmod(tot, math.factorial(n - fixed))
  assert r == 0, (n, kind, loops)
  return q

def enum_nonisomorphic_reducible_cfgs(n, single_sink=False, loops=False):
  for succ in enum_nonisomorphic_cfgs(n, single_sink=single_sink, loops=loops):
    mask, nn = succ_to_mask(succ)
    if _mask_reducible(mask, nn): yield succ

def count_nonisomorphic_reducible_cfgs(n, single_sink=False, loops=False):
  """Reducible CFGs up to entry-(and exit-)preserving isomorphism.  EXACT
  via the equivariant system for every variant (entry-only and
  entry-and-exit, with or without self-loops)."""
  if n == 0: return 1
  return _reducible_unlabeled(n, "R2" if single_sink else "R", loops=loops)

def enum_nonisomorphic_reducible_single_source(n, single_sink=False,
                                               loops=False):
  #filter BEFORE canonicalizing: reducibility is isomorphism-invariant, and
  #canonical labeling dominates the cost, so classifying the labeled masks
  #first makes n = 6 feasible for the degree-constrained families
  if n == 0:
    yield {}
    return
  seen = set()
  colors = _cfg_colors(n, single_sink)
  for mask in _enum_masks(n, source=True, sink=single_sink, loops=loops):
    if not _mask_reducible(mask, n): continue
    c = canonical_mask(mask, n, colors)
    if c not in seen:
      seen.add(c)
      yield mask_to_succ(c, n)

def count_nonisomorphic_reducible_single_source(n, single_sink=False,
                                                loops=False):
  """Reducible single-source (and -sink) digraphs up to isomorphism.  EXACT
  via the equivariant system for every variant (the source, and the sink
  when present, are unique, so plain isomorphism suffices)."""
  if n == 0: return 1
  return _reducible_unlabeled(n, "S2" if single_sink else "S", loops=loops)

# ── general digraphs: election-based reducibility ────────────────────────────
# Reducibility extends beyond flow graphs, but NOT root-independently: the
# strongly connected digraph 0->1, 0->2, 1->2, 2->1, 1->0 is reducible as a
# flow graph rooted at 1 or at 2, yet irreducible rooted at 0, although every
# vertex reaches the whole graph (both the T1/T2 and the dominator oracle
# agree).  The well-defined general notion is by ELECTION: choose one header
# per source SCC (an SCC receiving no external edge) and attach a virtual
# root to the elected headers; the digraph is reducible with respect to the
# election when that flow graph is reducible.  By the SCC decomposition this
# holds iff every non-source SCC has exactly one entry and is a region there
# (election-independent), and every source SCC is a region at its elected
# header -- so elections of distinct source SCCs are independent, and
# "reducible for some election" / "for every election" are the two canonical
# root-free notions.  They agree on DAGs (every election works: DAGs are
# reducible) and differ first at n = 3 by the counterexample above; weakly
# connected components contribute independently.  (digraph, election) PAIRS
# inherit an exact recurrence: dropping root-reachability from the reducible
# system is exactly dropping the A-tables, so pairs(n) = sum_k D(n, k).

def _mask_sccs(rows, n):
  #iterative Tarjan over bitmask adjacency rows; returns the strongly
  #connected components as vertex bitmasks (reverse topological order)
  index, low, onstk = [0] * n, [0] * n, [False] * n
  rem = [0] * n
  counter = 1
  stk, out = [], []
  for s in range(n):
    if index[s]: continue
    index[s] = low[s] = counter; counter += 1
    stk.append(s); onstk[s] = True
    rem[s] = rows[s] & ~(1 << s)
    work = [s]
    while work:
      v = work[-1]
      if rem[v]:
        w = (rem[v] & -rem[v]).bit_length() - 1
        rem[v] &= rem[v] - 1
        if not index[w]:
          index[w] = low[w] = counter; counter += 1
          stk.append(w); onstk[w] = True
          rem[w] = rows[w] & ~(1 << w)
          work.append(w)
        elif onstk[w] and index[w] < low[v]:
          low[v] = index[w]
      else:
        work.pop()
        if work and low[v] < low[work[-1]]: low[work[-1]] = low[v]
        if low[v] == index[v]:
          comp = 0
          while True:
            w = stk.pop(); onstk[w] = False
            comp |= 1 << w
            if w == v: break
          out.append(comp)
  return out

def _mask_election_counts(mask, n):
  """SCC analysis of a general digraph.  Returns None when some non-source
  SCC violates the decomposition (more than one entry, or not a region at its
  entry); otherwise the list of valid-header counts of the source SCCs (a
  header h of a strong digraph is valid when the digraph is reducible as a
  flow graph rooted at h)."""
  rows = _rows(mask, n)
  simple = [rows[v] & ~(1 << v) for v in range(n)]
  counts = []
  for comp in _mask_sccs(simple, n):
    entries = 0
    for u in range(n):
      if not comp >> u & 1: entries |= simple[u] & comp
    verts, b = [], comp
    while b:
      verts.append((b & -b).bit_length() - 1)
      b &= b - 1
    m = len(verts)
    pos = {v: i for i, v in enumerate(verts)}
    sub = 0
    for v in verts:
      r = simple[v] & comp
      while r:
        w = (r & -r).bit_length() - 1
        sub |= 1 << (pos[v] * m + pos[w])
        r &= r - 1
    if entries:
      if entries & (entries - 1): return None
      h = (entries & -entries).bit_length() - 1
      if not _mask_reducible(sub, m, pos[h]): return None
    else:
      counts.append(sum(1 for i in range(m) if _mask_reducible(sub, m, i)))
  return counts

def _mask_general_reducible(mask, n, mode="some"):
  cs = _mask_election_counts(mask, n)
  if cs is None: return False
  if mode == "some": return all(c > 0 for c in cs)
  if mode == "every":
    rows = _rows(mask, n)
    simple = [rows[v] & ~(1 << v) for v in range(n)]
    sizes = []
    for comp in _mask_sccs(simple, n):
      if not any(simple[u] & comp for u in range(n) if not comp >> u & 1):
        sizes.append(bin(comp).count("1"))
    return sorted(cs) == sorted(sizes)
  raise ValueError(mode)

def _mask_election_reducible_vr(mask, n, heads):
  #ground truth for validation: attach virtual root n -> heads and test
  #rooted reducibility of the (n+1)-vertex flow graph directly
  nn = n + 1
  big = 0
  for x in range(n):
    r = (mask >> (x * n)) & ((1 << n) - 1)
    while r:
      y = (r & -r).bit_length() - 1
      big |= 1 << (x * nn + y)
      r &= r - 1
  for h in heads: big |= 1 << (n * nn + h)
  if _closure(_rows(big, nn), 1 << n) != (1 << nn) - 1: return None
  return _mask_reducible(big, nn, n)

def is_reducible_general(succ, mode="some"):
  """Election-based reducibility of an arbitrary digraph in the repo's dict
  form (no root or connectivity requirement): mode="some" -- reducible for
  some election of one header per source SCC; mode="every" -- for every
  election.  See the section comment above."""
  mask, n = succ_to_mask(succ)
  return _mask_general_reducible(mask, n, mode)

def count_labeled_reducible_digraphs(n, mode="some", loops=False):
  """Labeled digraphs on n nodes (no root, no connectivity) reducible for
  some/every election of source-SCC headers; mode="elections" counts
  (digraph, election) pairs, which has the exact recurrence sum_k D(n, k)
  (30+ terms in seconds); some/every are by enumeration (feasible to n = 5;
  the assembly reduction count_labeled_election_exact is exact to all orders
  for "every" and reproduces "some" wherever its V_some kernel is known).
  loops=True is 2^n times the simple count (T1 ignores self-loops)."""
  if loops: return (1 << n) * count_labeled_reducible_digraphs(n, mode)
  if n == 0: return 1
  if mode == "elections": return _reducible_labeled_system(n)[3][n - 1]
  return sum(1 for m in _iter_masks(n) if _mask_general_reducible(m, n, mode))

@lru_cache(None)
def count_labeled_election_exact(n, mode="every"):
  """Exact election-mode graph counts by the TWO-COLOR ASSEMBLY reduction:
  a digraph is election-mode reducible iff every non-source SCC is a
  single-entry region (weight m*W(m), header position times region count)
  and every source SCC has some/all headers valid (weight V_mode(m)).
  Marked-block telescope: color a subset of in-edge-free blocks 'marked'
  with weight V_mode(m) - m*W(m) and everything else m*W(m); marked blocks
  receive no cross edges, so summing over markings gives V_mode on exactly
  the source blocks (a non-source block cannot be marked) and m*W elsewhere.
  The two-color source-peeling table mirrors the D table of
  _reducible_labeled_system with kernel 2^{vp*(ku-kup)} (cross edges enter
  unmarked headers only).  Machine-verified against exhaustive election
  classification for n <= 5, both modes: every = 1, 4, 54, 1916, 155840 and
  some = 1, 4, 60, 3008, 449440.  With V_all = count_all_valid_flat_
  composition now closed to all orders (flat_return_closed), mode="every"
  is exact for ALL n: 1, 4, 54, 1916, 155840, 28340772, 11732200032, ...;
  mode="some" uses the V_some kernel, now CLOSED to all orders by the
  degree-refined tree-of-towers grammar (valid_header_distribution);
  the some terms are 1, 4, 60, 3008, 449440, ... (assembly-bounded)."""
  if n == 0: return 1
  def compute():
    if mode == "every":
      vmode = [0] + [count_all_valid_flat_composition(m)
                     for m in range(1, n + 1)]
    elif mode == "some":
      vmode = [0] + [count_labeled_strong_valid_headers(m, "some")
                     for m in range(1, n + 1)]
    else:
      raise ValueError(mode)
    W = _reducible_labeled_system(n)[2]
    c = [0] + [1 if m == 1 else m * W[m - 1] for m in range(1, n + 1)]
    ch = [0] + [vmode[m] - c[m] for m in range(1, n + 1)]
    B2, D2 = {(0, 0, 0): 1}, {(0, 0, 0): 1}
    def b2(v, ku, km):
      if (v, ku, km) not in B2:
        if ku + km == 0:
          B2[(v, ku, km)] = 1 if v == 0 else 0
        elif v <= 0:
          B2[(v, ku, km)] = 0
        else:
          tot = 0
          for m in range(1, v + 1):
            w = comb(v - 1, m - 1)
            if ku: tot += w * c[m] * b2(v - m, ku - 1, km)
            if km: tot += w * ch[m] * b2(v - m, ku, km - 1)
          B2[(v, ku, km)] = tot
      return B2[(v, ku, km)]
    def d2(v, ku, km):
      if (v, ku, km) not in D2:
        tot = 0
        for kup in range(ku + 1):
          for kmp in range(km + 1):
            kp = kup + kmp
            if kp == 0: continue
            sgn = 1 if kp % 2 == 1 else -1
            for vp in range(kp, v + 1):
              b = b2(vp, kup, kmp)
              if not b: continue
              rest = d2(v - vp, ku - kup, km - kmp)
              if not rest: continue
              tot += sgn * comb(v, vp) * b * (1 << (vp * (ku - kup))) * rest
        D2[(v, ku, km)] = tot
      return D2[(v, ku, km)]
    return sum(d2(n, ku, km) for ku in range(n + 1)
               for km in range(n + 1) if 1 <= ku + km <= n)
  return compute()

def count_nonisomorphic_reducible_digraphs(n, mode="some", loops=False):
  """Election-based reducible digraphs up to (plain) isomorphism, by
  enumeration (feasible to n = 5 simple / n = 4 loopy)."""
  if n == 0: return 1
  seen = set()
  for m in _iter_masks(n, loops):
    if not _mask_general_reducible(m, n, mode): continue
    c = canonical_mask(m, n)
    seen.add(c)
  return len(seen)

def _mask_uee(mask, n):
  #unique-entry-EDGE property: at every rooting h, every SCC of D - h
  #receives exactly ONE edge from outside (counting edges, not entry nodes)
  rows = _rows(mask, n)
  simple = [rows[v] & ~(1 << v) for v in range(n)]
  for h in range(n):
    sub = [simple[v] & ~(1 << h) if v != h else 0 for v in range(n)]
    for c in _mask_sccs(sub, n):
      if c >> h & 1: continue
      e = 0
      for u in range(n):
        if not c >> u & 1:
          e += bin(simple[u] & c).count("1")
          if e > 1: return False
      if e != 1: return False
  return True

def count_labeled_strong_uee(n):
  """Strongly connected labeled digraphs on n nodes with the unique-entry-
  EDGE property: at every rooting h, every SCC of D - h receives exactly one
  edge from outside.  UEE implies reducibility at every node (verified with
  no exception on all strong digraphs with n <= 5), and the counts coincide
  with A052873 shifted by one -- e.g.f. A(x) = exp(x*A(x)/(1-x*A(x))), a
  set-of-chains structure matching the UEE decomposition (each block hangs
  by a single edge; regions recurse) -- at every computed term
  (1, 1, 5, 46, 629, and 11496 at n = 6 by edge-bounded exhaustive
  enumeration), giving the closed form below."""
  if n <= 1: return 1
  m = n - 1
  return sum(n ** (k - 1) * (math.factorial(m) // math.factorial(k))
             * comb(m - 1, k - 1) for k in range(1, m + 1))

_unlabeled_uee_state = {}

def unlabeled_strong_uee_closed(nmax):
  """Return the unlabeled UEE counts through *nmax* from their ordinary
  generating function, with no stored sequence terms.

  A UEE strong digraph is a directed cactus assembled from oriented cycle
  blocks.  If A is the vertex-rooted class and B=x*A, then

      A = MSET(SEQ_{>=1}(B)).

  Dissymmetry for the block tree gives the unrooted class

      U = CYC(B) - B*SEQ_{>=1}(B).

  The implementation below is exact Fraction arithmetic on truncated formal
  power series.  It is intentionally self-contained so generated OEIS
  programs compute their terms rather than importing a certificate table.
  """
  if nmax < 0: return []
  cached = _unlabeled_uee_state.get("terms")
  if cached is not None and len(cached) > nmax:
    return cached[:nmax + 1]

  N = nmax
  zero = Fraction(0)

  def mul(a, b):
    out = [zero] * (N + 1)
    for i, x in enumerate(a):
      if not x: continue
      for j in range(min(len(b), N + 1 - i)):
        if b[j]: out[i + j] += x * b[j]
    return out

  def inv1minus(b):
    out = [zero] * (N + 1)
    out[0] = 1
    for k in range(1, N + 1):
      out[k] = sum((b[i] * out[k - i] for i in range(1, k + 1)), zero)
    return out

  def compose_xk(a, k):
    out = [zero] * (N + 1)
    for i in range(min(len(a), N // k + 1)):
      out[i * k] = a[i]
    return out

  def log1minus_inv(b):
    out = [zero] * (N + 1)
    power = [zero] * (N + 1)
    power[0] = 1
    for k in range(1, N + 1):
      power = mul(power, b)
      for i, value in enumerate(power):
        out[i] += value / k
    return out

  def phi(k):
    return sum(math.gcd(j, k) == 1 for j in range(1, k + 1))

  # Fixed-point iteration is coefficientwise stable after at most N rounds.
  A = [zero] * (N + 1)
  A[0] = 1
  for _ in range(N + 1):
    B = [zero] + A[:N]
    seq = mul(B, inv1minus(B))
    exponent = [zero] * (N + 1)
    for k in range(1, N + 1):
      sk = compose_xk(seq, k)
      for i, value in enumerate(sk):
        exponent[i] += value / k
    A = _ser_exp(exponent)

  B = [zero] + A[:N]
  seq = mul(B, inv1minus(B))
  cyc = [zero] * (N + 1)
  for k in range(1, N + 1):
    lk = log1minus_inv(compose_xk(B, k))
    scale = Fraction(phi(k), k)
    for i, value in enumerate(lk):
      cyc[i] += scale * value
  incidence = mul(B, seq)
  vals = [cyc[i] - incidence[i] for i in range(N + 1)]
  assert all(v.denominator == 1 for v in vals), vals
  terms = [int(v) for v in vals]
  _unlabeled_uee_state["terms"] = terms
  return terms

def count_nonisomorphic_strong_uee_closed(n):
  """All-orders unlabeled UEE count from block-tree dissymmetry."""
  return unlabeled_strong_uee_closed(n)[n]

_all_valid_rooted_ci_state = {}

def all_valid_rooted_cycle_index(nmax):
  """Normalized cycle index of the vertex-rooted all-valid species V'.

  A monomial p_lambda has coefficient fix(lambda)/z_lambda.  This is the
  equivariant lift of the proved flat/SESE system: weighted focus forests
  define Flat, the return-attachment construction defines Phi, SESE blocks
  satisfy C=X*Phi(C), and V'=Flat(C).  It computes every Burnside class of
  the unrooted class having at least one fixed vertex, without graph scans.
  """
  cached = _all_valid_rooted_ci_state.get("series")
  if cached is not None and _all_valid_rooted_ci_state.get("degree", -1) >= nmax:
    return {p: v for p, v in cached.items() if sum(p) <= nmax}
  N = nmax
  Q = Fraction

  def clean(a):
    return {p: v for p, v in a.items() if v and sum(p) <= N}
  def add(*args):
    out = {}
    for a in args:
      for p, v in a.items(): out[p] = out.get(p, Q(0)) + v
    return clean(out)
  def scale(a, c):
    return clean({p: c * v for p, v in a.items()})
  def mul(a, b):
    out = {}
    bterms = [(q, y, sum(q)) for q, y in b.items()]
    for p, x in a.items():
      dp = sum(p)
      for q, y, dq in bterms:
        if dp + dq <= N:
          r = tuple(sorted(p + q))
          out[r] = out.get(r, Q(0)) + x * y
    return clean(out)
  def adams(a, k):
    return clean({tuple(i * k for i in p): v for p, v in a.items()
                  if sum(p) * k <= N})
  one, X = {(): Q(1)}, {(1,): Q(1)}
  def exp0(a):
    out, power = dict(one), dict(one)
    for k in range(1, N + 1):
      power = mul(power, a)
      out = add(out, scale(power, Q(1, math.factorial(k))))
    return out
  def mset(a):
    exponent = {}
    for k in range(1, N + 1):
      exponent = add(exponent, scale(adams(a, k), Q(1, k)))
    return exp0(exponent)
  def compose(a, b):
    out, powers = {}, {}
    products = {(): dict(one)}
    def product(part):
      old = products.get(part)
      if old is not None: return old
      prefix, i = part[:-1], part[-1]
      if i not in powers: powers[i] = adams(b, i)
      value = mul(product(prefix), powers[i])
      products[part] = value
      return value
    for part, coeff in a.items():
      for q, value in product(part).items():
        out[q] = out.get(q, Q(0)) + coeff * value
    return clean(out)

  T = {}
  for _ in range(N + 1):
    F = mset(T)
    G = mul(X, add(scale(F, 2), scale(one, -1)))
    B = add(scale(F, 2), scale(one, -1), scale(T, -1))
    T = mul(G, B)
  F = mset(T)
  G = mul(X, add(scale(F, 2), scale(one, -1)))
  B = add(scale(F, 2), scale(one, -1), scale(T, -1))
  M = {}
  for _ in range(N + 1):
    M = add(G, scale(mul(mul(mul(X, M), B), F), 2))
  Phi = add(F, mul(mul(M, B), F))
  C = {}
  for _ in range(N + 1):
    C = mul(X, compose(Phi, C))
  result = compose(F, C)
  _all_valid_rooted_ci_state["degree"] = N
  _all_valid_rooted_ci_state["series"] = result
  return result

# -- all-orders unlabeled all-valid SP block species -------------------------
# Every biconnected support block of an all-valid strong digraph is
# series-parallel.  The eleven exact two-terminal residual states below,
# RMT dissymmetry, and block-tree dissymmetry eliminate the former residual
# derangement scans.  We evaluate the cycle-index system directly at ordinary
# series and differentiate simultaneously in p_1, avoiding partition tables.

_AV_RAP = (2, 0, "P", 0); _AV_RAS0 = (2, 0, "S", 0)
_AV_RAS1 = (2, 0, "S", 1); _AV_RA1 = (2, 1)
_AV_RBP = (4, 0, "P", 0); _AV_RBS0 = (4, 0, "S", 0)
_AV_RBS1 = (4, 0, "S", 1); _AV_RB1 = (4, 1)
_AV_CC = (10, 0); _AV_DD = (12, 0); _AV_EE = (14, 0)
_AV_STATES = (_AV_RAP, _AV_RAS0, _AV_RAS1, _AV_RA1,
              _AV_RBP, _AV_RBS0, _AV_RBS1, _AV_RB1,
              _AV_CC, _AV_DD, _AV_EE)
_AV_SERIES = {
  (_AV_CC, _AV_CC): _AV_CC,
  (_AV_CC, _AV_EE): _AV_RAS1, (_AV_CC, _AV_RAP): _AV_RAS1,
  (_AV_CC, _AV_RAS0): _AV_RAS1, (_AV_CC, _AV_RAS1): _AV_RAS1,
  (_AV_CC, _AV_RA1): _AV_CC,
  (_AV_DD, _AV_DD): _AV_DD,
  (_AV_DD, _AV_EE): _AV_RBS1, (_AV_DD, _AV_RBP): _AV_RBS1,
  (_AV_DD, _AV_RBS0): _AV_RBS1, (_AV_DD, _AV_RBS1): _AV_RBS1,
  (_AV_DD, _AV_RB1): _AV_DD,
  (_AV_EE, _AV_CC): _AV_RA1, (_AV_EE, _AV_DD): _AV_RB1,
  (_AV_EE, _AV_RAS1): _AV_RAS0, (_AV_EE, _AV_RBS1): _AV_RBS0,
  (_AV_RAP, _AV_CC): _AV_RA1, (_AV_RAP, _AV_RAS1): _AV_RAS0,
  (_AV_RBP, _AV_DD): _AV_RB1, (_AV_RBP, _AV_RBS1): _AV_RBS0,
}

def _av_z(N): return [Fraction(0)] * (N + 1)

def _av_z_like(a):
  """Zero series in the coefficient ring of ``a`` (rational or power-sum)."""
  return [a[0] * 0 for _ in a]

def _av_add(*args):
  return [sum((a[i] for a in args), Fraction(0))
          for i in range(len(args[0]))]

def _av_scale(a, c): return [c * x for x in a]

def _av_mul(a, b):
  N = len(a) - 1; out = _av_z_like(a)
  for i, x in enumerate(a):
    if not x: continue
    for j in range(N + 1 - i):
      if b[j]: out[i+j] += x * b[j]
  return out

def _av_exp(h):
  N = len(h) - 1; out = _av_z_like(h); out[0] = 1
  for n in range(1, N + 1):
    out[n] = sum((k*h[k]*out[n-k] for k in range(1, n+1)),
                 Fraction(0)) / n
  return out

def _av_xk(a, k):
  N = len(a) - 1; out = _av_z_like(a)
  for j in range(N // k + 1): out[j*k] = a[j]
  return out

def _av_dadd(*args):
  return _av_add(*(a[0] for a in args)), _av_add(*(a[1] for a in args))

def _av_dscale(a, c): return _av_scale(a[0], c), _av_scale(a[1], c)

def _av_dmul(a, b):
  return (_av_mul(a[0], b[0]),
          _av_add(_av_mul(a[1], b[0]), _av_mul(a[0], b[1])))

def _av_network_levels(rooted, X_override=None):
  N = len(rooted) - 1
  X = (X_override if X_override is not None else
       [None] + [_av_xk(rooted, d) for d in range(1, N + 1)])
  SV, SD, PV, PD, AV, AD = {}, {}, {}, {}, {}, {}
  zero, one = _av_z_like(rooted), _av_z_like(rooted); one[0] = 1
  for d in range(N, 0, -1):
    S = {q: _av_z_like(rooted) for q in _AV_STATES}
    dS = {q: _av_z_like(rooted) for q in _AV_STATES}
    for _ in range(N + 3):
      hC, hD = _av_z_like(rooted), _av_z_like(rooted)
      for k in range(1, N // d + 1):
        src = S if k == 1 else SV[d*k]
        hC = _av_add(hC, _av_scale(src[_AV_CC], Fraction(1, k)))
        hD = _av_add(hD, _av_scale(src[_AV_DD], Fraction(1, k)))
      MCv, MDv = _av_exp(hC), _av_exp(hD)
      MC = (MCv, _av_mul(MCv, dS[_AV_CC]))
      MD = (MDv, _av_mul(MDv, dS[_AV_DD]))
      sd = {q: (S[q], dS[q]) for q in _AV_STATES}; ONE = (one, zero)
      P = {q: (_av_z_like(rooted), _av_z_like(rooted)) for q in _AV_STATES}
      P[_AV_RAP] = _av_dmul(
        _av_dadd(sd[_AV_RAS0], sd[_AV_RAS1], sd[_AV_RA1]),
        _av_dadd(_av_dscale(MD, 2), _av_dscale(ONE, -1)))
      P[_AV_RBP] = _av_dmul(
        _av_dadd(sd[_AV_RBS0], sd[_AV_RBS1], sd[_AV_RB1]),
        _av_dadd(_av_dscale(MC, 2), _av_dscale(ONE, -1)))
      P[_AV_CC] = _av_dadd(_av_dscale(MC, 2), _av_dscale(ONE, -2),
                            _av_dscale(sd[_AV_CC], -1))
      P[_AV_DD] = _av_dadd(_av_dscale(MD, 2), _av_dscale(ONE, -2),
                            _av_dscale(sd[_AV_DD], -1))
      P[_AV_EE] = _av_dadd(_av_dscale(_av_dmul(MC, MD), 4),
                            _av_dscale(MC, -2), _av_dscale(MD, -2))
      A = dict(P)
      for q in (_AV_CC, _AV_DD, _AV_EE): A[q] = _av_dadd(A[q], ONE)
      D = {q: _av_dadd(A[q], sd[q]) for q in _AV_STATES}
      new = {q: (_av_z_like(rooted), _av_z_like(rooted))
             for q in _AV_STATES}; XD = (X[d], one)
      for (left, right), target in _AV_SERIES.items():
        new[target] = _av_dadd(
          new[target], _av_dmul(XD, _av_dmul(A[left], D[right])))
      nS = {q: new[q][0] for q in _AV_STATES}
      ndS = {q: new[q][1] for q in _AV_STATES}
      if nS == S and ndS == dS: S, dS = nS, ndS; break
      S, dS = nS, ndS
    SV[d], SD[d] = S, dS
    PV[d] = {q: P[q][0] for q in _AV_STATES}
    PD[d] = {q: P[q][1] for q in _AV_STATES}
    AV[d] = {q: A[q][0] for q in _AV_STATES}
    AD[d] = {q: A[q][1] for q in _AV_STATES}
  return X, SV, SD, PV, PD, AV, AD

def _av_dmatmul(a, b):
  return [[_av_dadd(*(_av_dmul(a[i][h], b[h][j]) for h in range(2)))
           for j in range(2)] for i in range(2)]

def _av_phi(n): return sum(math.gcd(k, n) == 1 for k in range(1, n + 1))

def _av_block_levels(rooted, X_override=None):
  N = len(rooted) - 1
  X, S, dS, P, dP, A, dA = _av_network_levels(rooted, X_override)
  zero, one = _av_z_like(rooted), _av_z_like(rooted); one[0] = 1
  out, prime = {}, {}
  for d in range(N, 0, -1):
    ONE, XD = (one, zero), (X[d], one)
    sd = {q: (S[d][q], dS[d][q]) for q in _AV_STATES}
    pd = {q: (P[d][q], dP[d][q]) for q in _AV_STATES}
    hC, hD = _av_z_like(rooted), _av_z_like(rooted)
    for k in range(1, N // d + 1):
      hC = _av_add(hC, _av_scale(S[d*k][_AV_CC], Fraction(1, k)))
      hD = _av_add(hD, _av_scale(S[d*k][_AV_DD], Fraction(1, k)))
    MCv, MDv = _av_exp(hC), _av_exp(hD)
    MC = (MCv, _av_mul(MCv, dS[d][_AV_CC]))
    MD = (MDv, _av_mul(MDv, dS[d][_AV_DD]))
    A0 = _av_dadd(sd[_AV_RAS0], sd[_AV_RAS1], sd[_AV_RA1])
    B0 = _av_dadd(sd[_AV_RBS0], sd[_AV_RBS1], sd[_AV_RB1])
    PMR = _av_dmul(A0, _av_dadd(_av_dscale(MD, 2),
      _av_dscale(ONE, -2), _av_dscale(sd[_AV_DD], -1)))
    PMB = _av_dmul(B0, _av_dadd(_av_dscale(MC, 2),
      _av_dscale(ONE, -2), _av_dscale(sd[_AV_CC], -1)))
    cross = _av_dmul(_av_dadd(MC, _av_dscale(ONE, -1)),
                     _av_dadd(MD, _av_dscale(ONE, -1)))
    ge2C = _av_dadd(MC, _av_dscale(ONE, -1), _av_dscale(sd[_AV_CC], -1))
    ge2D = _av_dadd(MD, _av_dscale(ONE, -1), _av_dscale(sd[_AV_DD], -1))
    PME = _av_dadd(_av_dscale(cross, 4),
      _av_dscale(_av_dmul(sd[_AV_CC], sd[_AV_DD]), -1),
      _av_dscale(ge2C, 2), _av_dscale(ge2D, 2))
    Pgood = _av_dadd(PMR, PMB, PME)

    # Pole-exchanging multiedge bricks: only complementary CC/DD series
    # branches pair; degree two is suppressed in the RMT tree.
    hpair = _av_z_like(rooted)
    for k in range(1, N // (2*d) + 1):
      pair = _av_add(S[2*d*k][_AV_CC], S[2*d*k][_AV_DD])
      hpair = _av_add(hpair, _av_scale(pair, Fraction(1, 2*k)))
    H = _av_exp(hpair)
    onepair = (_av_add(S[2*d][_AV_CC], S[2*d][_AV_DD])
               if 2*d <= N else zero)
    barPM = _av_add(_av_scale(H, 2), _av_scale(one, -2),
                    _av_scale(onepair, Fraction(-1, 2)))
    x2 = X[2*d] if 2*d <= N else zero
    BM = _av_dscale(_av_dadd(_av_dmul(_av_dmul(XD, XD), Pgood),
                              (_av_mul(x2, barPM), zero)), Fraction(1, 2))

    compatible = [
      (_AV_RAS0, _AV_DD), (_AV_RAS1, _AV_DD), (_AV_RA1, _AV_DD),
      (_AV_RBS0, _AV_CC), (_AV_RBS1, _AV_CC), (_AV_RB1, _AV_CC),
      (_AV_CC, _AV_RBP), (_AV_CC, _AV_DD), (_AV_CC, _AV_EE),
      (_AV_DD, _AV_RAP), (_AV_DD, _AV_CC), (_AV_DD, _AV_EE)]
    SP = _av_dadd(*(_av_dmul(sd[s], pd[p]) for s, p in compatible))
    BRM = _av_dscale(_av_dmul(_av_dmul(XD, XD), SP), Fraction(1, 2))

    # Ring bricks are cyclic hard-core words.  In one orientation CC is
    # empty and RAP/EE occupied, with no adjacent occupied positions; pole
    # reversal gives the disjoint mirror family, so no reflection term stays.
    BR = (_av_z_like(rooted), _av_z_like(rooted))
    for k in range(1, N // d + 1):
      if k == 1:
        E = _av_dmul(XD, (A[d][_AV_CC], dA[d][_AV_CC]))
        V = _av_dmul(XD, _av_dadd((A[d][_AV_RAP], dA[d][_AV_RAP]),
                                   (A[d][_AV_EE], dA[d][_AV_EE])))
      else:
        E = (_av_mul(X[d*k], A[d*k][_AV_CC]), zero)
        V = (_av_mul(X[d*k], _av_add(A[d*k][_AV_RAP], A[d*k][_AV_EE])), zero)
      T = [[E, V], [E, (zero, zero)]]
      power = [[(one, zero), (zero, zero)],
               [(zero, zero), (one, zero)]]
      # B' may retain one ring position beyond the unmarked degree cutoff.
      top = N // (d*k) + (1 if k == 1 else 0)
      for m in range(1, top + 1):
        power = _av_dmatmul(power, T)
        if k*m >= 3:
          BR = _av_dadd(BR, _av_dscale(
            _av_dadd(power[0][0], power[1][1]), Fraction(_av_phi(k), k*m)))
    link = _av_dscale(_av_dadd(_av_dmul(XD, XD), (x2, zero)), Fraction(1, 2))
    total = _av_dadd(link, BR, BM, _av_dscale(BRM, -1))
    out[d], prime[d] = total
  return out, prime

_all_valid_unlabeled_state = {}

def unlabeled_strong_all_valid_closed(nmax):
  """Exact all-orders unlabeled all-valid counts, with no stored terms.

  The normalized SP block species B is evaluated above.  Block-tree
  dissymmetry is C^bullet=X*SET(B'(C^bullet)) and
  C=C^bullet+B(C^bullet)-C^bullet*B'(C^bullet).
  """
  if nmax < 0: return []
  old = _all_valid_unlabeled_state.get("terms")
  if old is not None and len(old) > nmax: return old[:nmax+1]
  x = _av_z(nmax)
  if nmax: x[1] = 1
  rooted = list(x)
  for _ in range(nmax + 2):
    _, bp = _av_block_levels(rooted)
    h = _av_z(nmax)
    for k in range(1, nmax + 1):
      h = _av_add(h, _av_scale(bp[k], Fraction(1, k)))
    nxt = _av_mul(x, _av_exp(h))
    if nxt == rooted: break
    rooted = nxt
  b, bp = _av_block_levels(rooted)
  plain = _av_add(rooted, b[1], _av_scale(_av_mul(rooted, bp[1]), -1))
  assert all(q.denominator == 1 for q in plain), plain
  terms = [int(q) for q in plain]
  _all_valid_unlabeled_state["terms"] = terms
  return terms

def count_nonisomorphic_strong_all_valid_closed(n):
  return unlabeled_strong_all_valid_closed(n)[n]


@lru_cache(None)
def unlabeled_strong_all_valid_colored_closed(nmax, colors):
  """All-valid strong graphs with ``colors`` freely chosen vertex colors.

  A permutation cycle of vertices must have one constant color, so the
  Burnside weight of a class of type lambda is colors^len(lambda).  The
  same eleven-state SP block species evaluates this decoration by setting
  the single-vertex series X to colors*x; all its Adams operations preserve
  the color choice on a whole vertex cycle.  At colors=1 this is the
  uncolored all-orders formula.  colors=2 also counts independent loops.
  """
  if nmax < 0 or colors < 1: raise ValueError((nmax, colors))
  if colors == 1: return tuple(unlabeled_strong_all_valid_closed(nmax))
  x = _av_z(nmax)
  if nmax: x[1] = colors
  rooted = list(x)
  for _ in range(nmax+2):
    _, bp = _av_block_levels(rooted)
    h = _av_z(nmax)
    for k in range(1, nmax+1):
      h = _av_add(h, _av_scale(bp[k], Fraction(1, k)))
    nxt = _av_mul(x, _av_exp(h))
    if nxt == rooted: break
    rooted = nxt
  b, bp = _av_block_levels(rooted)
  plain = _av_add(rooted, b[1], _av_scale(_av_mul(rooted, bp[1]), -1))
  assert all(q.denominator == 1 for q in plain), plain
  return tuple(int(q) for q in plain)


@lru_cache(None)
def all_valid_derangement_burnside_total(nmax):
  """Normalized all-valid Burnside sum over vertex derangements only.

  Specialize the all-valid block cycle index at p_1=0 and p_i=1 for
  i>1. The vertex-rooted class then vanishes, so block-tree
  dissymmetry leaves just the unrooted block term. At every Adams level
  d>=2, the rooted class instead has the ordinary uncolored value.
  This computes the derangement sum without a partition-indexed rooted
  cycle index or any permutation-fixed graph scan.
  """
  if nmax < 0: raise ValueError(nmax)
  if nmax == 0: return (Fraction(0),)
  x = _av_z(nmax); x[1] = 1
  rooted = list(x)
  for _ in range(nmax+2):
    _, bp = _av_block_levels(rooted)
    h = _av_z(nmax)
    for k in range(1, nmax+1):
      h = _av_add(h, _av_scale(bp[k], Fraction(1, k)))
    nxt = _av_mul(x, _av_exp(h))
    if nxt == rooted: break
    rooted = nxt
  zero = _av_z(nmax)
  X = [None, zero] + [_av_xk(rooted, d)
                      for d in range(2, nmax+1)]
  b, _ = _av_block_levels(zero, X)
  return tuple(b[1])


class _AVSym:
  """Sparse power-sum coefficient ring for the all-valid block species."""

  def __init__(self, terms=()):
    self.terms = {p: Fraction(v) for p, v in dict(terms).items() if v}

  @staticmethod
  def _coerce(value):
    return value if isinstance(value, _AVSym) else _AVSym({(): value})

  def __bool__(self): return bool(self.terms)

  def __eq__(self, other):
    return self.terms == self._coerce(other).terms

  def __add__(self, other):
    out = dict(self.terms)
    for key, value in self._coerce(other).terms.items():
      out[key] = out.get(key, Fraction(0)) + value
    return _AVSym(out)

  __radd__ = __add__

  def __neg__(self):
    return _AVSym({p: -v for p, v in self.terms.items()})

  def __sub__(self, other): return self + (-self._coerce(other))

  def __rsub__(self, other): return self._coerce(other) - self

  def __mul__(self, other):
    out = {}
    for p, x in self.terms.items():
      for q, y in self._coerce(other).terms.items():
        key = tuple(sorted(p + q))
        out[key] = out.get(key, Fraction(0)) + x*y
    return _AVSym(out)

  __rmul__ = __mul__

  def __truediv__(self, scalar):
    return _AVSym({p: value/scalar for p, value in self.terms.items()})


@lru_cache(None)
def all_valid_derangement_cycle_index(n):
  """All derangement fixed classes in one exact sparse species evaluation.

  The rooted all-valid cycle index gives the articulation substitution
  ``X[d] = p_d * Adams_d(V')``.  With p_1=0, the rooted term in block-tree
  dissymmetry vanishes; the same eleven-state SP block grammar, now over
  the power-sum ring, returns every derangement coefficient at once.
  Coefficient [p_lambda] is fix(lambda)/z_lambda.
  """
  if n < 1: raise ValueError(n)
  rooted = all_valid_rooted_cycle_index(n-1)
  zero = [_AVSym() for _ in range(n+1)]
  X = [None, zero]
  for d in range(2, n+1):
    series = [_AVSym() for _ in range(n+1)]
    for part, coeff in rooted.items():
      degree = d * (1 + sum(part))
      if degree <= n:
        key = tuple(sorted((d,) + tuple(d*i for i in part)))
        series[degree] = series[degree] + _AVSym({key: coeff})
    X.append(series)
  b, _ = _av_block_levels(zero, X)
  terms = b[1][n].terms
  assert all(1 not in p and sum(p) == n for p in terms), n
  return terms


@lru_cache(None)
def unlabeled_strong_all_valid_color_action(nmax, color_cycles):
  """All-valid strong graphs fixed under vertex relabeling AND a color action.

  ``color_cycles`` is a cycle type for a permutation tau of a finite color
  palette. A vertex permutation cycle of length i has fix(tau**i) choices
  of a compatible color; hence Burnside class lambda is weighted by
  product_i fix(tau**i)**m_i(lambda). The SP block grammar is evaluated
  simultaneously at the powers tau**e, since an Adams operation on a
  vertex cycle of length d changes the color action from tau**e to
  tau**(e*d). This is a univariate evaluation of the full cycle index,
  not a stored term or a fixed-graph scan.
  """
  if nmax < 1 or not color_cycles or any(k < 1 for k in color_cycles):
    raise ValueError((nmax, color_cycles))
  if all(k == 1 for k in color_cycles):
    return unlabeled_strong_all_valid_colored_closed(
        nmax, len(color_cycles))
  order = math.lcm(*color_cycles)
  def fixed_colors(power):
    return sum(k for k in color_cycles if power % k == 0)
  xs = {}
  rooted = {}
  for e in range(order):
    x = _av_z(nmax); x[1] = fixed_colors(e)
    xs[e] = x
    rooted[e] = list(x)
  for _ in range(nmax + 2):
    nxt = {}
    for e in range(order):
      X = [None] + [_av_xk(rooted[(e*d) % order], d)
                    for d in range(1, nmax+1)]
      _, bp = _av_block_levels(rooted[e], X)
      h = _av_z(nmax)
      for k in range(1, nmax+1):
        h = _av_add(h, _av_scale(bp[k], Fraction(1, k)))
      nxt[e] = _av_mul(xs[e], _av_exp(h))
    if nxt == rooted: break
    rooted = nxt
  e = 1 % order
  X = [None] + [_av_xk(rooted[(e*d) % order], d)
                for d in range(1, nmax+1)]
  b, bp = _av_block_levels(rooted[e], X)
  plain = _av_add(rooted[e], b[1],
                  _av_scale(_av_mul(rooted[e], bp[1]), -1))
  assert all(v.denominator == 1 for v in plain), plain
  return tuple(int(v) for v in plain)

def count_nonisomorphic_strong_uee(n):
  """Unique-entry-edge strong digraphs up to isomorphism, by enumeration
  (n <= 5; a(6) = 26 by the edge-bounded enumeration): 1, 1, 2, 4, 9, 26.
  count_nonisomorphic_by_burnside extends this beyond isomorphism reach."""
  if n == 0: return 1
  seen = set()
  for mask in _iter_masks(n):
    rows = _rows(mask, n)
    if len(_mask_sccs(rows, n)) != 1: continue
    if not _mask_uee(mask, n): continue
    seen.add(canonical_mask(mask, n))
  return len(seen)

# -- Burnside extension of the unlabeled families -----------------------------
# The labeled kernels being closed to all orders (count_labeled_election_exact,
# count_all_valid_flat_composition, count_labeled_strong_uee) makes the
# identity term of Burnside's lemma free, so the unlabeled counts need only
# the sigma-fixed digraphs of the non-identity conjugacy classes: 2^(arc
# orbits) masks per class -- at most 2^21 at n = 6 (the transposition class)
# and, for the strong families, edge-bounded by |E| <= 2(n-1), which reaches
# n = 7.  This is how the unlabeled every-election / all-valid / UEE sequences
# get past the canonical-form enumeration wall (n = 5 simple, n = 4 loopy).

def _cycle_type_perm(part):
  #canonical permutation with the given cycle type: consecutive cycles
  perm, base = [], 0
  for l in part:
    perm.extend(base + (i + 1) % l for i in range(l))
    base += l
  return perm

def _perm_arc_orbits(perm, n):
  #orbits of the permutation on ordered pairs (x, y) with x != y, returned as
  #(orbit mask, size, out-coverage bits, in-coverage bits)
  seen, orbits = set(), []
  for x in range(n):
    for y in range(n):
      if x == y or (x, y) in seen: continue
      m = out = inn = w = 0
      cx, cy = x, y
      while (cx, cy) not in seen:
        seen.add((cx, cy))
        m |= 1 << (cx * n + cy)
        out |= 1 << cx
        inn |= 1 << cy
        w += 1
        cx, cy = perm[cx], perm[cy]
      orbits.append((m, w, out, inn))
  return orbits

def _induced_mask(simple, verts):
  #adjacency mask of the sub-digraph induced on verts (rows given as bitmasks)
  idx = {v: i for i, v in enumerate(verts)}
  k = len(verts)
  m = 0
  for i, v in enumerate(verts):
    r = simple[v]
    while r:
      w = (r & -r).bit_length() - 1
      if w in idx: m |= 1 << (i * k + idx[w])
      r &= r - 1
  return m

def _mask_election_fast(mask, n, mode="every"):
  """Election reducibility via the two-color criterion (machine-verified
  against direct election classification for n <= 5, and re-checked mask by
  mask against _mask_general_reducible in verify_graph_enum): every
  non-source SCC must be a single-entry region reducible from its entry
  target, and every source SCC must have every (mode="every") or some
  (mode="some") valid header.  Much faster than _mask_general_reducible,
  which enumerates elections -- this is what makes the Burnside class scans
  feasible."""
  rows = _rows(mask, n)
  simple = [rows[v] & ~(1 << v) for v in range(n)]
  for c in _mask_sccs(simple, n):
    ent = 0
    for u in range(n):
      if not c >> u & 1:
        ent |= simple[u] & c
    verts = [v for v in range(n) if c >> v & 1]
    k = len(verts)
    if ent == 0:                      # source SCC: header quantifier
      if k == 1: continue
      sub = _induced_mask(simple, verts)
      if mode == "every":
        if not _mask_all_valid_local(sub, k): return False
      else:
        if not any(_mask_reducible(sub, k, e) for e in range(k)):
          return False
    else:                             # non-source SCC: single-entry region
      if bin(ent).count("1") > 1: return False
      if k == 1: continue
      sub = _induced_mask(simple, verts)
      if not _mask_reducible(sub, k, verts.index(ent.bit_length() - 1)):
        return False
  return True

def _count_fixed_masks(n, part, props, maxedges=None):
  """Per-property counts of the sigma-fixed simple digraph masks for the
  canonical permutation of cycle type part.  props is a list of (name,
  predicate) pairs.  With maxedges=None the full 2^orbits Gray-code scan is
  used; with maxedges set, a weighted-orbit DFS generates only the masks
  with at most that many arcs, pre-filtered by full in/out-degree coverage
  and strong connectivity (the mode used for the strong families)."""
  orbits = _perm_arc_orbits(_cycle_type_perm(list(part)), n)
  counts = {name: 0 for name, _ in props}
  if maxedges is None:
    om = [o[0] for o in orbits]
    m = 0
    for name, fn in props:
      if fn(0): counts[name] += 1
    for i in range(1, 1 << len(om)):
      m ^= om[(i & -i).bit_length() - 1]   # Gray-code subset walk
      for name, fn in props:
        if fn(m): counts[name] += 1
    return counts
  full = (1 << n) - 1
  orbs = sorted(orbits, key=lambda o: o[1])
  K = len(orbs)
  def rec(i, mask, edges, out, inn):
    if out == full and inn == full and edges >= n:
      if len(_mask_sccs(_rows(mask, n), n)) == 1:
        for name, fn in props:
          if fn(mask): counts[name] += 1
    for j in range(i, K):
      om, w, o, ii = orbs[j]
      if edges + w > maxedges: break   # weights ascending
      rec(j + 1, mask | om, edges + w, out | o, inn | ii)
  rec(0, 0, 0, 0, 0)
  return counts

_burnside_state = {}

def _burnside_class_data(n, kind, slack=0, derangements_only=False):
  #sigma-fixed property counts for every non-identity cycle type, cached;
  #kind "election" scans all 2^orbits masks (property not edge-bounded),
  #kind "strong" scans strong masks with <= 2(n-1)+slack arcs and counts
  #the all-valid (SEM certificate), UEE, and two witness diagnostics that
  #must stay zero: UEE without all-valid, and all-valid above 2(n-1) arcs
  key = (n, kind, derangements_only)
  if key not in _burnside_state:
    res = []
    for part in _parts(n):
      if len(part) == n: continue     # identity term is the labeled count
      if derangements_only and 1 in part: continue
      if kind == "election":
        props = [("every", lambda m: _mask_election_fast(m, n, "every")),
                 ("some", lambda m: _mask_election_fast(m, n, "some"))]
        cnts = _count_fixed_masks(n, part, props)
      else:
        bound = 2 * (n - 1)
        props = [
          ("all_valid", lambda m: _mask_all_valid_local(m, n)),
          ("uee", lambda m: _mask_uee(m, n)),
          ("uee_not_av", lambda m: _mask_uee(m, n)
             and not _mask_all_valid_local(m, n)),
          ("av_over_bound", lambda m: bin(m).count("1") > bound
             and _mask_all_valid_local(m, n))]
        cnts = _count_fixed_masks(n, part, props, maxedges=bound + slack)
      res.append((tuple(part), cnts))
    _burnside_state[key] = res
  return _burnside_state[key]


# Equivariant SCC-orbit assembly for the every-election family.  It is the
# unlabeled lift of the two-color marked-block telescope used by
# count_labeled_election_exact.  The old whole-graph Burnside scan has
# 2^((n-2)(n-3)+2n-3) masks already at a transposition; this assembly never
# enumerates those cross-SCC edge masks.

def _election_eq_z(part):
  return math.prod(length**multiplicity * math.factorial(multiplicity)
                   for length, multiplicity in Counter(part).items())


def _election_eq_bounded_masks(n, part):
  """Number of invariant arc sets within the proved all-valid edge bound.

  This is only a workload estimate, computed by subset-sum DP; no masks are
  visited.  It decides whether to use the small derangement source oracle
  or recover the one remaining class from the all-valid Burnside total.
  """
  cap = 2*(n-1)
  dp = [0]*(cap+1); dp[0] = 1
  for _, w, _, _ in _perm_arc_orbits(_cycle_type_perm(part), n):
    for j in range(cap, w-1, -1): dp[j] += dp[j-w]
  return sum(dp)


def _election_eq_color_weight(part, action):
  """Fixed colorings of vertex cycles under the palette action ``action``."""
  return math.prod(sum(d for d in action if cycle % d == 0)
                   for cycle in part)


def _election_eq_deferred_actions(deferred):
  """Choose cheap palette actions whose exact Burnside rows have full rank."""
  if not deferred: return ()
  basis, selected = {}, []
  for palette_size in range(1, max(8, len(deferred) + 1)):
    actions = [tuple(sorted(p)) for q in range(1, palette_size + 1)
               for p in _parts(q) if math.lcm(*p) <= 8]
    actions.sort(key=lambda a: (math.lcm(*a), sum(a), len(a), a))
    basis.clear(); selected.clear()
    for action in actions:
      row = [Fraction(_election_eq_color_weight(p, action))
             for p in deferred]
      for pivot, vec in sorted(basis.items()):
        if row[pivot]:
          factor = row[pivot]
          row = [x-factor*y for x, y in zip(row, vec)]
      pivot = next((i for i, value in enumerate(row) if value), None)
      if pivot is None: continue
      row = [x/row[pivot] for x in row]
      for old_pivot, old_vec in basis.items():
        if old_vec[pivot]:
          factor = old_vec[pivot]
          basis[old_pivot] = [x-factor*y for x, y in zip(old_vec, row)]
      basis[pivot] = row
      selected.append(action)
      if len(selected) == len(deferred): return tuple(selected)
  raise NotImplementedError(
      f"palette actions of size <{max(8, len(deferred) + 1)} "
      f"do not separate {len(deferred)} deferred cycle types")


@lru_cache(None)
def _election_eq_derangement_sources_legacy(n):
  """All-valid strong source-SCC fixed counts for derangement types.

  Source components obey the proved |E| <= 2(n-1) edge bound.  A small
  number of classes can be expensive to enumerate.  The closed uncolored
  and freely vertex-colored all-valid totals give independent Burnside
  equations.  A color permutation acting simultaneously with the vertex
  permutation supplies additional cycle-sensitive equations, even when
  deferred classes have the same number of cycles. Exact rational
  elimination recovers their fixed counts; no frontier answer or large
  targeted fixed-mask scan is embedded here.
  """
  parts = [tuple(sorted(p)) for p in _parts(n) if 1 not in p]
  ncycle = (n,)
  cycle_count = _count_fixed_masks(
      n, ncycle, [("all_valid", lambda m:
                  _mask_all_valid_local(m, n))],
      maxedges=2*(n-1))["all_valid"]
  residual = (all_valid_derangement_burnside_total(n)[n]
              * math.factorial(n) - _permcount(ncycle)*cycle_count)
  assert residual.denominator == 1 and residual >= 0, (n, residual)
  residual = int(residual)
  if residual == 0:
    return {part: (cycle_count if part == ncycle else 0)
            for part in parts}
  counts, deferred = {ncycle: cycle_count}, []
  for part in parts:
    if part == ncycle: continue
    if _election_eq_bounded_masks(n, part) > 5_000_000:
      deferred.append(part)
      continue
    value = _count_fixed_masks(
        n, part, [("all_valid", lambda m:
                   _mask_all_valid_local(m, n))],
        maxedges=2*(n-1))["all_valid"]
    counts[part] = value
    residual -= _permcount(part)*value
  if deferred:
    # Every unknown is a nonnegative fixed-structure count.  If their
    # total contribution to the uncolored Burnside equation is zero,
    # all are zero individually; no extra palette actions are needed.
    assert residual >= 0, (n, deferred, residual)
    if residual == 0:
      counts.update({part: 0 for part in deferred})
      return counts
    for part in deferred[:]:
      if _permcount(part) > residual:
        counts[part] = 0
        deferred.remove(part)
    assert deferred, (n, residual)
    if len(deferred) == 1:
      value, rem = divmod(residual, _permcount(deferred[0]))
      assert rem == 0, (n, deferred, residual)
      counts[deferred[0]] = value
      return counts
    # Color-action evaluations of the full all-valid cycle index supply
    # linearly independent rows beyond the ordinary q-color Vandermonde.
    d = len(deferred)
    matrix = []
    for action in _election_eq_deferred_actions(deferred):
      target = (unlabeled_strong_all_valid_color_action(n, action)[n]
                * math.factorial(n))
      for p in _parts(n):
        part = tuple(sorted(p))
        if part in deferred: continue
        value = (counts[part] if 1 not in part else
                 _election_eq_source_fixed(part))
        target -= (_permcount(part)*_election_eq_color_weight(part, action)
                   *value)
      matrix.append([Fraction(_permcount(p)*
                              _election_eq_color_weight(p, action))
                     for p in deferred] + [Fraction(target)])
    for col in range(d):
      pivot = next((row for row in range(col, d)
                    if matrix[row][col]), None)
      if pivot is None: raise AssertionError((n, deferred, matrix))
      matrix[col], matrix[pivot] = matrix[pivot], matrix[col]
      scale = matrix[col][col]
      matrix[col] = [v/scale for v in matrix[col]]
      for row in range(d):
        if row == col: continue
        factor = matrix[row][col]
        matrix[row] = [matrix[row][j]-factor*matrix[col][j]
                       for j in range(d+1)]
    for i, part in enumerate(deferred):
      value = matrix[i][-1]
      assert value.denominator == 1 and value >= 0, (n, part, value)
      counts[part] = int(value)
  assert (sum(_permcount(part)*counts[part] for part in parts)
          == all_valid_derangement_burnside_total(n)[n]
             * math.factorial(n)), n
  return counts


@lru_cache(None)
def _election_eq_derangement_sources(n):
  """Fixed all-valid source counts from one full derangement cycle index."""
  cycle_index = all_valid_derangement_cycle_index(n)
  out = {}
  for p in _parts(n):
    part = tuple(sorted(p))
    if 1 in part: continue
    value = cycle_index.get(part, Fraction(0)) * _election_eq_z(part)
    assert value.denominator == 1 and value >= 0, (n, part, value)
    out[part] = int(value)
  return out


@lru_cache(None)
def _election_eq_source_fixed(part):
  """Fixed all-valid source SCCs of cycle type part (unpointed)."""
  n = sum(part)
  if 1 not in part:
    return _election_eq_derangement_sources(n)[part]
  # Choose one sigma-fixed vertex as root.  The rooted all-valid cycle index
  # has degree n-1 because the root is outside the power-sum variables.
  rest = _ms_sub(part, (1,))
  coeff = all_valid_rooted_cycle_index(n-1).get(rest, Fraction(0))
  value = coeff * _election_eq_z(rest)
  assert value.denominator == 1, (part, value)
  return int(value)


@lru_cache(None)
def _election_eq_blocks(V):
  """Partition vertex cycles V into unmarked/marked SCC orbits.

  Unmarked content is a pointed region.  Marked content is the signed
  correction V_all - pointed-region; marked blocks must receive no cross
  edges, so only actual source blocks retain the V_all weight.
  """
  if not V: return {((), ()): 1}
  L = V[-1]; Vp = _ms_sub(V, (L,)); out = {}
  for l in range(1, L+1):
    if L % l: continue
    Vdiv = tuple(x for x in Vp if x % l == 0)
    for U in _ms_subs(Vdiv):
      gamma = tuple(sorted((L//l,) + tuple(u//l for u in U)))
      ordinary = _eq_content(l, gamma)
      all_source = l**(len(gamma)-1) * _election_eq_source_fixed(gamma)
      marked = all_source - ordinary
      if not ordinary and not marked: continue
      choice = _ms_choice(Vp, U)
      for (Ku, Km), b in _election_eq_blocks(_ms_sub(Vp, U)).items():
        if ordinary:
          key = (tuple(sorted(Ku + (l,))), Km)
          out[key] = out.get(key, 0) + choice*ordinary*b
        if marked:
          key = (Ku, tuple(sorted(Km + (l,))))
          out[key] = out.get(key, 0) + choice*marked*b
  return {key: value for key, value in out.items() if value}


@lru_cache(None)
def _election_eq_assemble(V):
  """Acyclic SCC-orbit assembly by invariant-source inclusion-exclusion."""
  if not V: return {((), ()): 1}
  out = {}
  for P in _ms_subs(V):
    if not P: continue
    R = _ms_sub(V, P); choice = _ms_choice(V, P)
    for (Kpu, Kpm), b in _election_eq_blocks(P).items():
      sign = 1 if (len(Kpu)+len(Kpm)) % 2 else -1
      for (Kru, Krm), d in _election_eq_assemble(R).items():
        key = (tuple(sorted(Kpu+Kru)), tuple(sorted(Kpm+Krm)))
        # Only unmarked target headers may receive edges.  Invariant edge
        # choices from vertex cycles P to header cycles Kru are 2^kappa.
        out[key] = (out.get(key, 0) + sign*choice*b*d *
                    (1 << _ms_kappa(P, Kru)))
  return {key: value for key, value in out.items() if value}


@lru_cache(None)
def _election_eq_fixed(part, mode="every"):
  return sum(_election_eq_assemble_unmarked(part, mode).values())


@lru_cache(None)
def _election_eq_blocks_signed(V, mode="every"):
  """Collapse marked block cycles after their final inclusion-exclusion sign.

  A marked cycle cannot receive a cross-SCC edge, so no later assembly
  operation examines its length.  Retaining its whole cycle type in every
  intermediate state is unnecessary: only its parity contribution to the
  source-block sign survives.
  """
  if not V: return {(): -1}
  L = V[-1]; Vp = _ms_sub(V, (L,)); out = {}
  for l in range(1, L+1):
    if L % l: continue
    Vdiv = tuple(x for x in Vp if x % l == 0)
    for U in _ms_subs(Vdiv):
      gamma = tuple(sorted((L//l,) + tuple(u//l for u in U)))
      ordinary = _eq_content(l, gamma)
      source_fixed = (_t2eq_some(_t2eq_initial(gamma)) if mode == "some"
                      else _election_eq_source_fixed(gamma))
      all_source = l**(len(gamma)-1) * source_fixed
      marked = all_source - ordinary
      if not ordinary and not marked: continue
      choice = _ms_choice(Vp, U)
      for Ku, b in _election_eq_blocks_signed(_ms_sub(Vp, U), mode).items():
        if ordinary:
          key = tuple(sorted(Ku + (l,)))
          out[key] = out.get(key, 0) - choice*ordinary*b
        if marked:
          out[Ku] = out.get(Ku, 0) - choice*marked*b
  return {key: value for key, value in out.items() if value}


@lru_cache(None)
def _election_eq_assemble_unmarked(V, mode="every"):
  """SCC-orbit assembly projected onto its future-relevant unmarked state."""
  if not V: return {(): 1}
  out = {}
  for P in _ms_subs(V):
    if not P: continue
    R = _ms_sub(V, P); choice = _ms_choice(V, P)
    for Kpu, b in _election_eq_blocks_signed(P, mode).items():
      for Kru, d in _election_eq_assemble_unmarked(R, mode).items():
        key = tuple(sorted(Kpu + Kru))
        out[key] = (out.get(key, 0) + choice * b * d *
                    (1 << _ms_kappa(P, Kru)))
  return {key: value for key, value in out.items() if value}


def count_nonisomorphic_election_every_equivariant(n, loops=False):
  """Exact unlabeled every-election count via equivariant SCC assembly.

  Uses the full all-valid derangement cycle index and a projected SCC state;
  no whole-graph fixed-mask or palette scan is needed in this path.
  Self-loops are independent binary choices on permutation vertex cycles.
  """
  if n == 0: return 1
  total = 0
  for p in _parts(n):
    part = tuple(sorted(p))
    fixed = _election_eq_fixed(part)
    total += _permcount(part) * (fixed << (len(part) if loops else 0))
  q, r = divmod(total, math.factorial(n))
  assert r == 0, (n, loops, total)
  return q

# Exact unpointed T2 contraction: vertex masses and equivariant payloads.
# The inverse forest sum is evaluated by weighted Cayley / matrix-tree.
# Memo tables below are computed from these rules, never seeded by counts.


def _t2_subs(weights):
    counts = sorted(Counter(weights).items())
    for multiplicities in product(*(range(c + 1) for _, c in counts)):
        sub = tuple(w for (w, _), c in zip(counts, multiplicities) for _ in range(c))
        factor = 1
        for (_, available), selected in zip(counts, multiplicities):
            factor *= comb(available, selected)
        yield sub, factor


def _t2_sub(weights, sub):
    counts = Counter(weights)
    counts.subtract(sub)
    return tuple(w for w in sorted(counts) for _ in range(counts[w]))


@lru_cache(None)
def _t2m_block(weights):
    """Sum rooted parent forests and optional excluded leaf sets."""
    a = len(weights)
    if a == 1:
        return ((weights[0], 1),)
    out = Counter()
    for retained, multiplicity in _t2_subs(weights):
        if not retained:
            continue
        mass = sum(retained)
        qsum = sum((1 << w) - 1 for w in retained)
        root_sum = sum(((1 << w) - 1) << (mass - w) for w in retained)
        sign = -1 if (a - len(retained)) % 2 else 1
        out[mass] += sign * multiplicity * qsum ** (a - 2) * root_sum
    return tuple(sorted((mass, value) for mass, value in out.items() if value))


@lru_cache(None)
def _t2m_assemblies(weights):
    if not weights:
        return (((), 1),)
    anchor, rest = weights[0], weights[1:]
    out = Counter()
    for selected, multiplicity in _t2_subs(rest):
        block = tuple(sorted((anchor,) + selected))
        remainder = _t2_sub(rest, selected)
        for mass, value in _t2m_block(block):
            for masses, suffix in _t2m_assemblies(remainder):
                key = tuple(sorted((mass,) + masses))
                out[key] += multiplicity * value * suffix
    return tuple(sorted((masses, value) for masses, value in out.items() if value))


@lru_cache(None)
def _t2m_some(weights):
    n = len(weights)
    if n == 1:
        return 1
    cycle = math.factorial(n - 1)
    for w in weights:
        cycle *= (1 << w) - 1
    total = cycle if n % 2 else -cycle
    for masses, coefficient in _t2m_assemblies(weights):
        m = len(masses)
        if m == n:
            assert masses == weights and coefficient == 1
            continue
        sign = -1 if (n - m) % 2 == 0 else 1
        total += sign * coefficient * _t2m_some(masses)
    assert total >= 0, (weights, total)
    return total


@lru_cache(None)
def _t2m_two_terminal(a, b, ordinary):
    """Protected two-root terminal kernel, by root-a predecessor mass.

    The terminal theorem gives a flat fan, or a flat fan whose first
    vertex is replaced by a smaller terminal with entry e and mark b.
    Its sole exit is e or the unique predecessor of e.  The distribution
    retains exactly the extra datum consumed by that recursive choice.
    """
    qa, qb = (1 << a) - 1, (1 << b) - 1
    r = len(ordinary)
    flat = qa ** (r + 1) * qb
    for mass in ordinary:
        flat *= (1 << mass) - 1
    out = Counter()
    if r:
        for parent, count in Counter(ordinary).items():
            out[parent] += count * math.factorial(r - 1) * flat
    else:
        out[b] += flat
    for entry, root_choices in Counter(ordinary).items():
        available = _t2_sub(ordinary, (entry,))
        qe = (1 << entry) - 1
        for inner, choices in _t2_subs(available):
            tail = _t2_sub(available, inner)
            child = _t2m_two_terminal(entry, b, inner)
            child_total = sum(count for _, count in child)
            factor = root_choices * choices * qa ** (len(tail) + 1)
            for mass in tail:
                factor *= (1 << mass) - 1
            if tail:
                exits = qe * child_total + sum(((1 << p) - 1) * c
                                              for p, c in child)
                for parent, count in Counter(tail).items():
                    out[parent] += (factor * exits * count *
                                    math.factorial(len(tail) - 1))
            else:
                out[entry] += factor * qe * child_total
                for parent, count in child:
                    out[parent] += factor * ((1 << parent) - 1) * count
    return tuple(sorted(out.items()))


@lru_cache(None)
def _t2m_root_block(root_mass, selected):
    """Inverse-forest block with its specified protected root retained."""
    if not selected:
        return ((root_mass, 1),)
    qr = (1 << root_mass) - 1
    out = Counter()
    for retained, choices in _t2_subs(selected):
        mass = root_mass + sum(retained)
        qsum = qr + sum((1 << w) - 1 for w in retained)
        sign = -1 if (len(selected) - len(retained)) % 2 else 1
        out[mass] += (sign * choices * qr * qsum ** (len(selected) - 1)
                      * (1 << sum(retained)))
    return tuple(sorted((m, v) for m, v in out.items() if v))


@lru_cache(None)
def _t2m_two_assemblies(a, b, ordinary):
    out = Counter()
    for left, left_choices in _t2_subs(ordinary):
        after_left = _t2_sub(ordinary, left)
        for right, right_choices in _t2_subs(after_left):
            rest = _t2_sub(after_left, right)
            for am, av in _t2m_root_block(a, left):
                for bm, bv in _t2m_root_block(b, right):
                    for masses, value in _t2m_assemblies(rest):
                        key = (min(am, bm), max(am, bm), masses)
                        out[key] += left_choices * right_choices * av * bv * value
    return tuple(sorted((state, value) for state, value in out.items() if value))


@lru_cache(None)
def _t2m_two(a, b, ordinary):
    """Weighted strong digraphs with two specified valid headers.

    Invariant: a <= b, ordinary sorted.  All arithmetic is exact; each
    recursive state has fewer vertices and at most the original mass.
    No degree-profile tables or stored frontier terms are required.
    """
    assert 0 < a <= b and ordinary == tuple(sorted(ordinary))
    n = len(ordinary) + 2
    total = sum(count for _, count in _t2m_two_terminal(a, b, ordinary))
    for (am, bm, masses), coefficient in _t2m_two_assemblies(a, b, ordinary):
        m = len(masses) + 2
        if m == n:
            assert (am, bm, masses) == (a, b, ordinary) and coefficient == 1
            continue
        sign = -1 if (n - m) % 2 == 0 else 1
        total += sign * coefficient * _t2m_two(am, bm, masses)
    assert total >= 0, (a, b, ordinary, total)
    return total


def count_labeled_strong_two_valid(n):
    """R_2(n), by the proved two-protected-root inverse-T2 recurrence.

    Counts loopless strong digraphs reducible from each of two fixed
    distinct roots.  Mass states and a recursive terminal fan kernel
    replace the full degree-profile fiber machinery.  Standard library
    only; every term is computed from structural base cases.
    """
    if n < 2:
        raise ValueError(n)
    return _t2m_two(1, 1, (1,) * (n - 2))


def _t2_phi(n):
    value, divisor = n, 2
    while divisor * divisor <= n:
        if n % divisor == 0:
            value -= value // divisor
            while n % divisor == 0:
                n //= divisor
        divisor += 1
    if n > 1:
        value -= value // n
    return value


def _t2_det(matrix):
    """Exact Bareiss elimination; integer quotients are checked."""
    a = [list(row) for row in matrix]
    n = len(a)
    if not n:
        return 1
    previous, sign = 1, 1
    for k in range(n - 1):
        if not a[k][k]:
            pivot_row = next((i for i in range(k + 1, n) if a[i][k]), None)
            if pivot_row is None:
                return 0
            a[k], a[pivot_row] = a[pivot_row], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                numerator = pivot * a[i][j] - a[i][k] * a[k][j]
                a[i][j], remainder = divmod(numerator, previous)
                assert not remainder, (matrix, k, previous, numerator)
            a[i][k] = 0
        previous = pivot
    return sign * a[-1][-1]


def _t2eq_tree(root, retained, excluded):
    vertices = (root,) + retained + excluded
    size = len(vertices)
    allowed_parents = len(retained) + 1
    matrix = [[0] * (size - 1) for _ in range(size - 1)]
    for child in range(1, size):
        target_length = vertices[child][0]
        for parent in range(allowed_parents):
            if child == parent:
                continue
            length, payload = vertices[parent]
            if target_length % length:
                continue
            ratio = target_length // length
            capacity = sum(math.gcd(part, ratio) for part in payload)
            weight = length * ((1 << capacity) - 1)
            matrix[child - 1][child - 1] += weight
            if parent:
                matrix[child - 1][parent - 1] -= weight
    value = _t2_det(matrix)
    assert value >= 0, (root, retained, excluded, value)
    return value


@lru_cache(None)
def _t2eq_block(orbits):
    if len(orbits) == 1:
        return ((orbits[0], 1),)
    if all(length == 1 and all(p == 1 for p in gamma) for length, gamma in orbits):
        masses = tuple(sorted(len(gamma) for _, gamma in orbits))
        return tuple(((1, (1,) * mass), value) for mass, value in _t2m_block(masses))
    out = Counter()
    for root, root_choices in Counter(orbits).items():
        length, payload = root
        if any(part % length for part, _ in orbits):
            continue
        rest = _t2_sub(orbits, (root,))
        for retained, multiplicity in _t2_subs(rest):
            excluded = _t2_sub(rest, retained)
            trees = _t2eq_tree(root, retained, excluded)
            if not trees:
                continue
            new_payload = list(payload)
            for part, gamma in retained:
                new_payload.extend((part // length) * g for g in gamma)
            new_orbit = (length, tuple(sorted(new_payload)))
            returns = 1 << sum(len(gamma) for _, gamma in retained)
            sign = -1 if len(excluded) % 2 else 1
            out[new_orbit] += sign * root_choices * multiplicity * trees * returns
    return tuple(sorted((orbit, value) for orbit, value in out.items() if value))


@lru_cache(None)
def _t2eq_assemblies(orbits):
    if not orbits:
        return (((), 1),)
    anchor, rest = orbits[0], orbits[1:]
    out = Counter()
    for selected, multiplicity in _t2_subs(rest):
        block = tuple(sorted((anchor,) + selected))
        for orbit, value in _t2eq_block(block):
            for suffix, coefficient in _t2eq_assemblies(_t2_sub(rest, selected)):
                state = tuple(sorted((orbit,) + suffix))
                # Sorted anchors force every preceding root to be fixed if
                # this suffix is all-fixed. Future target lengths are one,
                # so payload cycle counts suffice; their periods are dead.
                if all(length == 1 for length, _ in state):
                    state = tuple(sorted((1, (1,) * len(gamma)) for _, gamma in state))
                out[state] += multiplicity * value * coefficient
    return tuple(sorted((state, value) for state, value in out.items() if value))


@lru_cache(None)
def _t2eq_some(orbits):
    if all(length == 1 for length, _ in orbits):
        return _t2m_some(tuple(sorted(len(payload) for _, payload in orbits)))
    k = len(orbits)
    lengths = {length for length, _ in orbits}
    cycle = 0
    if len(lengths) == 1:
        length = orbits[0][0]
        cycle = _t2_phi(length) * math.factorial(k - 1) * length ** (k - 1)
        for _, payload in orbits:
            cycle *= (1 << len(payload)) - 1
    total = cycle if k % 2 else -cycle
    for state, coefficient in _t2eq_assemblies(orbits):
        m = len(state)
        if m == k:
            assert state == orbits and coefficient == 1
            continue
        sign = -1 if (k - m) % 2 == 0 else 1
        total += sign * coefficient * _t2eq_some(state)
    assert total >= 0, (orbits, total)
    return total


def _t2eq_initial(part):
    return tuple((length, (1,)) for length in sorted(part))


def count_nonisomorphic_election_some_equivariant(n, loops=False):
  """Exact some-election Burnside sum with inverse-T2 source kernels.

  Decorated permutation cycles carry payload cycle types; weighted directed
  matrix-tree minors sum every inverse contraction forest.  This path reads
  no fixed-mask certificate, degree table, checkpoint, or stored term.
  """
  if n == 0: return 1
  total = 0
  for p in _parts(n):
    part = tuple(sorted(p))
    fixed = _election_eq_fixed(part, "some")
    total += _permcount(part) * (fixed << (len(part) if loops else 0))
  quotient, remainder = divmod(total, math.factorial(n))
  assert remainder == 0, (n, loops, total)
  return quotient


def count_nonisomorphic_by_burnside(n, family):
  """Unlabeled counts by Burnside's lemma with the identity term supplied by
  the closed labeled kernels.  family is one of "some", "every",
  "some_loops", "every_loops", "all_valid", "uee".  The some/every election
  families use all-orders equivariant source and SCC-orbit recurrences;
  no stored frontier value is used.  Self-loops never affect the
  election property (T1), so a sigma-fixed loopy digraph is a sigma-fixed
  simple one plus a fixed loop set, giving a factor 2^(#cycles) per class.
  The all-valid and UEE strong families now both have all-orders block
  species; the permutation-fixed scanner remains an independent low-order
  verifier.  Cross-checked against the canonical-form enumerations for every
  family in verify_graph_enum.
  The native OpenMP scanners probes/burn_scan.c and probes/burn_scan9.c are
  independent accelerators and certificate producers, never sources of
  embedded answers: this public routine always evaluates the Burnside sum.
  For every-election families it now uses the exact SCC-orbit assembly,
  independently checked against all 21 native n=8 nonidentity class rows;
  The some-election pair now uses the inverse-T2 equivariant source kernel;
  the old scanner remains an independent low-order oracle only."""
  if n == 0: return 1
  # The UEE family has an all-orders directed-cactus OGF; use that exact
  # construction instead of the permutation-fixed mask scanner.
  if family == "uee":
    return count_nonisomorphic_strong_uee_closed(n)
  if family == "all_valid":
    return count_nonisomorphic_strong_all_valid_closed(n)
  if family in ("every", "every_loops"):
    return count_nonisomorphic_election_every_equivariant(
        n, loops=family.endswith("_loops"))
  if family in ("some", "some_loops"):
    return count_nonisomorphic_election_some_equivariant(
        n, loops=family.endswith("_loops"))
  raise ValueError(family)

_flat_state = {"W": {}, "F": {}, "Wtab": None}

def _flat_assembly_brute(j):
  """W_top(j) by brute force over all j^j focus maps and 2^j direct-sets --
  the reference implementation, feasible to about j = 7.  An assembly is an
  acyclic focus map phi (each cone -> UP or a sibling) together with a valid
  direct-set T: every cone is entered directly (in T) or by at least two
  sibling foci, and all cones are reachable from the root via direct and
  focus edges."""
  from itertools import product
  if j == 0: return 1
  total = 0
  for phi in product(*[[-1] + [x for x in range(j) if x != i]
                       for i in range(j)]):
    ok = True
    for i in range(j):
      seen, cur = set(), i
      while cur != -1:
        if cur in seen:
          ok = False
          break
        seen.add(cur)
        cur = phi[cur]
      if not ok: break
    if not ok: continue
    nf = [0] * j
    for i in range(j):
      if phi[i] != -1: nf[phi[i]] += 1
    for T in range(1 << j):
      if not all((T >> i & 1) or nf[i] >= 2 for i in range(j)): continue
      reached, changed = T, True
      while changed:
        changed = False
        for i in range(j):
          if reached >> i & 1 and phi[i] != -1 \
             and not reached >> phi[i] & 1:
            reached |= 1 << phi[i]
            changed = True
      if reached == (1 << j) - 1: total += 1
  return total

def _wtop_table(N):
  """W_top(0..N) by the closed-form weighted rooted-forest EGF, replacing
  the j^j brute force.  A valid assembly's focus map is an acyclic function
  (each cone -> UP or a sibling) = a rooted forest on j nodes (parent =
  focus, roots point UP), and the direct-sets T are FORCED: every leaf
  (in-degree 0) and every in-degree-1 cone must be in T (reachability plus
  the enter-directly-or-by->=2 rule), while in-degree->=2 cones are free,
  contributing a factor 2 each.  Hence W_top(j) = sum over rooted forests of
  2^{#nodes with >=2 children}.  With per-node weight w(c) = 1 for c in
  {0,1} and 2 for c >= 2 children, B(t) = (1+t) + 2(e^t - 1 - t) =
  2e^t - 1 - t, and T(x) = x*B(T(x)), F(x) = e^{T(x)}, W_top(j) =
  j! [x^j] F(x)."""
  cache = _flat_state["Wtab"]
  if cache is not None and len(cache) > N:
    return cache
  from fractions import Fraction as Fr
  def mul(a, b):
    c = [Fr(0)] * (N + 1)
    for i in range(N + 1):
      if a[i]:
        for k in range(N + 1 - i):
          if b[k]: c[i + k] += a[i] * b[k]
    return c
  def expser(a):
    r = [Fr(0)] * (N + 1); r[0] = Fr(1)
    term = [Fr(0)] * (N + 1); term[0] = Fr(1)
    for n in range(1, N + 1):
      term = mul(term, a)
      f = Fr(1, math.factorial(n))
      for k in range(N + 1):
        if term[k]: r[k] += f * term[k]
    return r
  T = [Fr(0)] * (N + 1)
  for _ in range(N + 1):                    # coefficient-by-coefficient fixpoint
    eT = expser(T)
    rhs = [2 * eT[k] for k in range(N + 1)]
    rhs[0] -= 1
    for k in range(N + 1): rhs[k] -= T[k]
    T = [Fr(0)] + rhs[:N]                    # multiply by x
  F = expser(T)
  tab = [int(F[j] * math.factorial(j)) for j in range(N + 1)]
  _flat_state["Wtab"] = tab
  return tab

def _flat_assembly(j):
  """W_top(j) = 1, 3, 19, 177, 2211, 34663, 655075, 14501217, ... via the
  EGF of _wtop_table (matches _flat_assembly_brute for every j <= 7)."""
  W = _flat_state["W"]
  if j not in W:
    W[j] = _wtop_table(max(j, 8))[j]
  return W[j]

def count_flat_all_valid(n):
  """THE FLAT CORE, counted exactly.  a(n) = number of triples (A, S, R)
  with A an acyclic digraph on n labeled nodes and S, R node sets such that
  adding a new node h with edges h -> S and R -> h yields a strongly
  connected digraph that is reducible as a flow graph from EVERY node.
  Equivalently: (D, h) pairs with D everywhere-reducible on n+1 nodes and
  D - h acyclic, divided by n+1.

  Rests on the Flat Master Theorem (machine-verified on all 10,285 such
  pairs with n <= 4, both directions): such a D is everywhere-reducible
  iff for every x != h the edges from the dominance cone of x (its
  dominator-tree subtree) into the h-core (the SCC of h in D - x) target
  at most one vertex.  The resulting grammar -- dominator forest of cones,
  one focus per cone, acyclic sibling foci, enter-directly-or-twice, full
  reachability -- gives the recurrence below, whose g(k) = 2*a(k-1)
  collapse makes it self-referential.  Validated: a(1..4) = 1, 7, 97, 2057
  against exhaustive classification, and a(5) = 59081 against the
  edge-bounded m = 6 enumeration (354,486 rooted pairs / 6)."""
  F = _flat_state["F"]
  if n not in F:
    def g(k):
      #cone content on k labeled vertices with a designated root:
      #g(1) = 1 and g(k) = 2 * F(k-1) by the W_in = 2*W_top identity
      return 1 if k == 1 else 2 * count_flat_all_valid(k - 1)
    def B(nn, j, memo={}):
      if (nn, j) not in memo:
        if j == 0:
          memo[(nn, j)] = 1 if nn == 0 else 0
        else:
          memo[(nn, j)] = sum(
            comb(nn - 1, sz - 1) * sz * g(sz) * B(nn - sz, j - 1)
            for sz in range(1, nn - j + 2))
      return memo[(nn, j)]
    F[n] = sum(B(n, j) * _flat_assembly(j) for j in range(1, n + 1))
  return F[n]

def _mask_all_valid_local(mask, n):
  """SEM (Simplified Everywhere-reducibility Master) certificate for
  all-validity, a purely LOCAL, decomposition-free test:

    a strong digraph D is reducible from EVERY root  <=>  for every vertex
    x, every strongly connected component of D - x has at most one entry
    target (a vertex that receives an edge from outside that component,
    x's own out-edges counted).

  This generalizes the flat cone-focus theorem off flat instances: the
  dominance cones K_x^h of the flat theorem, swept over all roots h, are
  exactly the non-reaching sets of the SCCs of D - x, and every edge
  entering an SCC leaves such a set -- so the per-root focus discipline
  collapses to this single-deletion statement.  Machine-verified with zero
  exceptions on all 565,080 strongly connected labeled digraphs with
  n <= 5.  Unlike the sink-hop, dominator-union and sink-descent rules --
  all falsified -- this one is sound AND complete, because the universal
  ('every root') quantifier is what makes a local certificate possible; the
  existential 'some root' notion (V_some) admits no such non-recursive
  characterization (the top-level single-entry condition is necessary but
  not sufficient)."""
  rows = _rows(mask, n)
  simple = [rows[v] & ~(1 << v) for v in range(n)]
  for x in range(n):
    dx = [simple[v] & ~(1 << x) if v != x else 0 for v in range(n)]
    for c in _mask_sccs(dx, n):
      if c >> x & 1: continue
      ent = 0
      for u in range(n):
        if not c >> u & 1:
          ent |= simple[u] & c
      if bin(ent).count("1") > 1:
        return False
  return True

@lru_cache(None)
def count_labeled_strong_valid_headers(n, mode="some"):
  """Strongly connected labeled digraphs on n nodes with at least one
  (mode="some") or with every (mode="every") valid header -- a header h is
  valid when the digraph is reducible as a flow graph rooted at h.  This is
  the open kernel of the election-based some/every counts: the assembly
  layer reduces to it exactly (weight each source block of size m by
  V_mode(m) - m*W(m) on marked in-edge-free blocks; the product over source
  blocks telescopes to the mode indicator), so a formula here would make
  all six some/every families exact.  Known structure: the header of every
  SINK block of the core decomposition at a valid h is itself valid
  (machine-verified on all 220,133 reducible-somewhere strong digraphs with
  n <= 5), so the number of valid headers is never exactly one.  For
  mode="every" (V_all) a complete LOCAL certificate is now known -- the SEM
  theorem of _mask_all_valid_local: D is reducible from every root iff for
  every vertex x each SCC of D - x has at most one entry target -- so the
  all-valid count needs no per-root reducibility test; it also composes,
  by the RET theorem, into a flat skeleton (the block condensation at any
  reducible root, itself flat all-valid) with each block replaced by its
  return-augmentation (add r; header <- r; r <- every block vertex that
  emits an external edge), each of which must again be all-valid (both
  directions verified on every strong digraph with n <= 5).  The mode="some"
  existential (V_some) admits no such non-recursive local characterization,
  but its moments R_s factor exactly through marked cores -- the CORE
  REDUCTION THEOREM, see core_collapse below.
  For FLAT-rooted instances
  (D - h acyclic for some h) an exact local characterization exists -- the
  cone-focus theorem, verified on all 438,776 (flat root, x) cases with
  n <= 5: x is valid iff the edges from the dominance cone of x (its
  dominator-tree subtree) into the h-core (the SCC of h in D - x) all
  target one vertex, at which the core is recursively reducible; splitting
  h into a source/sink pair turns flat instances into s-t DAGs, so
  counting the flat stratum is a DAG-enumeration problem (flat all-valid
  graphs: 1, 1, 11, 214, 5829, ...; graphs flat at EVERY root are exactly
  the directed Hamiltonian cycles, (n-1)! of them).  By enumeration for
  n <= 5; n >= 6 via the valid-header distribution, CLOSED to all orders
  by the degree-refined tree-of-towers grammar (see
  valid_header_distribution; V_some(6) = 97569396, V_some(7) =
  98072563749, V_some(8) = 220385638395840)."""
  if n == 0: return 1
  if mode == "some":
    # Unpointed T2 is terminating and locally confluent on strong graphs.
    # Invert its predecessor forests, exclude leaf rows unable to return,
    # and merge only integer vertex masses.  The older core-major evaluator
    # remains an independent oracle; no frontier values enter this path.
    return _t2m_some((1,) * n)
  total = 0
  for mask in _iter_masks(n):
    rows = _rows(mask, n)
    if len(_mask_sccs(rows, n)) != 1: continue
    if mode == "every":
      ok = _mask_all_valid_local(mask, n)      # SEM local certificate
    else:
      ok = any(_mask_reducible(mask, n, h) for h in range(n))
    if ok: total += 1
  return total

# -- the CORE REDUCTION of the intermediate binomial moments R_s ---------------
# CORE REDUCTION THEOREM (machine-verified, see verify_graph_enum): let D be
# strong with valid header h1 and M a set of marked vertices (h1 not in M).
# Collapsing every maximal M-free block of the h1-region-decomposition (a
# strong single-entry region avoiding all of M) to its entry vertex preserves
# h1-validity AND the validity/invalidity of every marked vertex, in both
# directions.  Rationale: an M-free block is strong, so its internal
# avoid-M reachability is full -- the sibling-block obstruction that defeats
# every chain-local certificate for V_some lives entirely in the skeleton
# arrangement, which the collapse keeps, never inside clean blocks.
# Consequence (fiber factorization, verified exactly on every labeled core
# at n <= 5 for both |M| = 1 and |M| = 2): grouping the R_s instances
# (strong D with the fixed roots 0..s-1 all valid; h1 = 0, M = {1..s-1}) by
# their labeled core, each fiber is the product over the core's inflatable
# positions v (its singleton clean blocks) of
#     sum_a  C(free labels; a) * W(1+a) * (2^(1+a) - 1)^outdeg(v),
# W = count_labeled_reducible_strong (the region series) and (2^k - 1) the
# lift of each core out-edge to a nonempty subset of region vertices.  Hence
# R_s = sum over self-cores of these weights: the open V_some kernel reduces
# to enumerating CORES -- both-valid (all-marked-valid) strong digraphs in
# which every clean block is a single vertex, i.e. every level of the
# h1-decomposition is a flat skeleton of singletons plus the chain blocks.
# Labeled self-core counts (roots fixed): s=2: 1, 13, 434, 32122, 5306624
# (n=2..6) of R_2 = 1, 13, 548, 60139, 16481768; s=3: 364, 23863 (n=4..5) of
# R_3 = 364, 28885.  The called-for core grammar exists: see the PEEL
# THEOREM section below (self-cores are towers of flat levels, counted
# exactly by count_labeled_selfcores).

def _core_region_blocks(simple, n, verts, entry):
  #SCC blocks of the region (verts, entry) with their unique entry targets
  #(single by validity of the enclosing decomposition)
  inner = verts & ~(1 << entry)
  sub = [simple[v] & inner if inner >> v & 1 else 0 for v in range(n)]
  out = []
  for c in _mask_sccs(sub, n):
    if not c & inner: continue
    ent = 0
    for u in range(n):
      if not c >> u & 1:
        ent |= simple[u] & c
    assert bin(ent).count("1") == 1, "non-single entry in valid decomposition"
    out.append((c, ent.bit_length() - 1))
  return out

def _core_walk(simple, n, verts, entry, marked, clean, singles):
  #collect maximal clean (marked-free) blocks of size >= 2 and the singleton
  #clean blocks (the inflatable positions), recursing into marked blocks
  for c, e in _core_region_blocks(simple, n, verts, entry):
    if not c & marked:
      (clean if bin(c).count("1") >= 2 else singles).append((c, e))
    elif bin(c).count("1") >= 2:
      _core_walk(simple, n, c, e, marked, clean, singles)

def core_collapse(mask, n, h1, marked):
  """Collapse every maximal marked-free block of the h1-decomposition to its
  entry, to fixpoint (the CORE REDUCTION; see the section comment).  Returns
  (coremask, size, ids) with ids the surviving original vertex labels."""
  ids = list(range(n))
  while True:
    rows = _rows(mask, n)
    simple = [rows[v] & ~(1 << v) for v in range(n)]
    clean, singles = [], []
    _core_walk(simple, n, (1 << n) - 1, h1, marked, clean, singles)
    if not clean:
      return mask, n, ids
    group = list(range(n))
    for c, e in clean:
      r = c
      while r:
        group[(r & -r).bit_length() - 1] = e
        r &= r - 1
    keep = sorted(v for v in range(n) if group[v] == v)
    pos = {v: i for i, v in enumerate(keep)}
    k = len(keep)
    m2 = 0
    for u in range(n):
      r = simple[u]
      while r:
        w = (r & -r).bit_length() - 1
        if group[u] != group[w]:
          m2 |= 1 << (pos[group[u]] * k + pos[group[w]])
        r &= r - 1
    ids = [ids[v] for v in keep]
    nm = 0
    r = marked
    while r:
      nm |= 1 << pos[(r & -r).bit_length() - 1]
      r &= r - 1
    mask, n, h1, marked = m2, k, pos[h1], nm

def core_inflatable_degrees(mask, n, h1, marked):
  """Out-degrees of the inflatable positions (singleton clean blocks) of a
  core; asserts the input is its own core."""
  rows = _rows(mask, n)
  simple = [rows[v] & ~(1 << v) for v in range(n)]
  clean, singles = [], []
  _core_walk(simple, n, (1 << n) - 1, h1, marked, clean, singles)
  assert not clean, "not a core"
  return [bin(simple[e]).count("1") for _, e in singles]

def core_fiber(degs, extra):
  """Number of instances over a core with inflatable out-degrees degs and
  `extra` free labels: the label-distribution sum of the fiber
  factorization (see the section comment)."""
  def rec(i, rem):
    if i == len(degs):
      return 0 if rem else 1
    return sum(comb(rem, a) * count_labeled_reducible_strong(1 + a)
               * ((1 << (1 + a)) - 1) ** degs[i] * rec(i + 1, rem - a)
               for a in range(rem + 1))
  return rec(0, extra)

# -- the PEEL THEOREM: a block-splitting recursion for valid headers ----------
# PEEL THEOREM (PROVED 2026-07-15 -- dominator-calculus section of the enum
# paper; the exhaustive sweep below remains as a regression check:
# machine-verified on EVERY strong 0-valid digraph with n <= 5
# whose top decomposition puts the probe vertex in a fat block -- 81,528
# instances, zero exceptions; no self-core hypothesis needed): let D be strong
# and reducible at h, and let x lie inside a non-singleton block B (entry b)
# of the top level of the h-region-decomposition.  Then x is a valid header
# of D if and only if
#   (C1) the collapsed graph D/B (B contracted to a single vertex) is
#        reducible rooted AT THE CONTRACTED VERTEX, and
#   (C2) the return-augmented block B^r (fresh r, u -> r for every u in B
#        with an edge leaving B, r -> b) is reducible rooted at x.
# B^r is again strong, reducible at b, with r a clean singleton of its own
# decomposition, so the theorem ITERATES down the nesting chain of x; on a
# self-core (the CORE REDUCTION kernel: every clean block a singleton) the
# chain bottoms out in FLAT graphs, turning marked validity into a
# conjunction of per-level flat-rooted reducibility conditions.  Decisive
# consequence for counting: the exits of the subtower influence validity only
# through (i) WHICH level vertices receive one (the collapsed vertex's
# out-edges, the C1 side) and (ii) WHICH subtower vertices emit one (the r
# in-edges, the C2 side) -- the bipartite fine structure in between cancels.
# (Per-exit-edge source-class marginals alone do NOT suffice: grouping the
# n = 5 instances by any per-edge class decoration mixes valid with invalid;
# the two SIDES jointly are exactly the right data.)  A self-core is thus a
# TOWER of flat levels decorated by target sets T_j = out(b*) and per-vertex
# minimum exit levels f(u), each level drawn from a finite region-free
# alphabet of flat strong skeletons, and the number of exit patterns
# realizing given decorations factors per level as
#     L(t, a, b) = sum_v (-1)^(t-v) C(t,v) 2^(v*a) (2^v - 1)^b,
# t = |T_j|, a = #deeper vertices with f < j, b = # with f = j.  The grammar
# (count_labeled_selfcores) reproduces the self-core counts 1, 13, 434,
# 32122 exactly, stratum by stratum, and yields SC(6) = 5306624; with the
# CORE REDUCTION fibers this closes R_2 through n = 6 (16481768), previously
# behind a 2^30 enumeration wall.

def peel_conditions(mask, n, h, x):
  """The two peel predicates for probe x in a fat top-level block of the
  h-decomposition of a strong digraph reducible at h: returns (C1, C2), or
  None when x is not inside a fat top block.  PEEL THEOREM:
  x valid  <=>  C1 and C2."""
  rows = _rows(mask, n)
  simple = [rows[v] & ~(1 << v) for v in range(n)]
  sub = [simple[v] & ~(1 << h) if v != h else 0 for v in range(n)]
  Bm = None
  for c in _mask_sccs(sub, n):
    if c >> h & 1 or bin(c).count("1") < 2: continue
    if c >> x & 1: Bm = c
  if Bm is None: return None
  ent = 0
  for u in range(n):
    if not Bm >> u & 1: ent |= simple[u] & Bm
  assert bin(ent).count("1") == 1, "non-single entry at a valid root"
  b = ent.bit_length() - 1
  keep = [v for v in range(n) if not Bm >> v & 1] + [b]
  pos = {v: i for i, v in enumerate(keep)}
  k = len(keep)
  cm = 0
  for u in range(n):
    gu = pos[b] if Bm >> u & 1 else pos[u]
    r = simple[u]
    while r:
      w = (r & -r).bit_length() - 1
      gw = pos[b] if Bm >> w & 1 else pos[w]
      if gu != gw: cm |= 1 << (gu * k + gw)
      r &= r - 1
  C1 = _mask_reducible(cm, k, pos[b])
  vsB = []
  r = Bm
  while r:
    vsB.append((r & -r).bit_length() - 1)
    r &= r - 1
  posB = {v: i for i, v in enumerate(vsB)}
  kB = len(vsB) + 1
  bm2 = 0
  for u in vsB:
    rr = simple[u] & Bm
    while rr:
      w = (rr & -rr).bit_length() - 1
      bm2 |= 1 << (posB[u] * kB + posB[w])
      rr &= rr - 1
    if simple[u] & ~Bm: bm2 |= 1 << (posB[u] * kB + kB - 1)
  bm2 |= 1 << ((kB - 1) * kB + posB[b])
  C2 = _mask_reducible(bm2, kB, posB[x])
  return C1, C2

_selfcore_state = {}

def _sc_loopless(d):
  #all loop-free digraph row-lists on d vertices, cached
  st = _selfcore_state
  if ("digs", d) not in st:
    bitpos = [(x, y) for x in range(d) for y in range(d) if x != y]
    out = []
    for i in range(1 << len(bitpos)):
      rows = [0] * d
      for j, (x, y) in enumerate(bitpos):
        if i >> j & 1: rows[x] |= 1 << y
      out.append(rows)
    st[("digs", d)] = out
  return st[("digs", d)]

def _sc_dags(d):
  st = _selfcore_state
  if ("dags", d) not in st:
    out = []
    for rows in _sc_loopless(d):
      alive = (1 << d) - 1
      while alive:
        snk = 0
        for v in range(d):
          if alive >> v & 1 and rows[v] & alive == 0: snk |= 1 << v
        if not snk: break
        alive &= ~snk
      if not alive: out.append(rows)
    st[("dags", d)] = out
  return st[("dags", d)]

def _sc_flat(k):
  """Yield out-row lists of the FLAT strong digraphs on k vertices with
  entry 0 (D - 0 acyclic, strongly connected): the level alphabet of the
  self-core tower grammar."""
  if k == 1:
    yield [0]
    return
  d = k - 1
  full = (1 << k) - 1
  for drows in _sc_dags(d):
    base = [r << 1 for r in drows]
    for eout in range(1, 1 << d):
      for ein in range(1, 1 << d):
        rows = [eout << 1] + list(base)
        m = ein
        while m:
          rows[1 + (m & -m).bit_length() - 1] |= 1
          m &= m - 1
        seen, fr = 1, 1
        while fr:
          nx = 0
          f = fr
          while f:
            nx |= rows[(f & -f).bit_length() - 1]
            f &= f - 1
          fr = nx & ~seen
          seen |= fr
        if seen != full: continue
        cols = [0] * k
        for v in range(k):
          m2 = rows[v]
          while m2:
            cols[(m2 & -m2).bit_length() - 1] |= 1 << v
            m2 &= m2 - 1
        seen, fr = 1, 1
        while fr:
          nx = 0
          f = fr
          while f:
            nx |= cols[(f & -f).bit_length() - 1]
            f &= f - 1
          fr = nx & ~seen
          seen |= fr
        if seen == full: yield rows

def _sc_mask(rows, k):
  m = 0
  for v in range(k):
    m |= rows[v] << (v * k)
  return m

def _sc_with_r(rows, k, Rm, gbit, bstar, e):
  #extend by return vertex r = index k: u -> r for u in Rm, bstar -> r if
  #gbit, r -> e
  k2 = k + 1
  rr = [rows[v] for v in range(k)] + [1 << e]
  m = Rm
  while m:
    rr[(m & -m).bit_length() - 1] |= 1 << k
    m &= m - 1
  if gbit: rr[bstar] |= 1 << k
  return _sc_mask(rr, k2), k2

def _sc_table(kind, s):
  """Level-alphabet tables of the self-core grammar (see the PEEL THEOREM
  comment): 'A' level 0 (flat strong on {e} u S u {b*}, reducible at b*,
  keyed by t = |out(b*)|); 'M' mid level (+ lit subset R of the level, g
  bit; F with return vertex reducible at b*; keyed (q, g, t)); 'FS' flat
  strong count on {e} u S (inner level, m = entry: condition automatic);
  'Is' inner level with m in S (F with return vertex reducible at m; keyed
  q); 'FL' the depth-1 stratum (flat strong on s vertices reducible at
  vertex 1).  CLOSED TO ALL ORDERS by the flat marked master grammar (see
  the _fmm_* section); _sc_table_brute is the enumeration reference,
  verified equal key by key for FL s <= 6, A s <= 4, M s <= 3, Is s <= 4,
  FS s <= 5."""
  st = _selfcore_state
  key = ("closed", kind, s)
  if key not in st:
    if kind == "A": st[key] = _fmm_A(s)
    elif kind == "M": st[key] = _fmm_M(s)
    elif kind == "Is": st[key] = _fmm_Is(s)
    elif kind == "FS": st[key] = count_labeled_flat_strong(s + 1)
    elif kind == "FL": st[key] = count_labeled_flat_marked(s)
    else: raise ValueError(kind)
  return st[key]

def _sc_table_brute(kind, s):
  #the original exhaustive computation of _sc_table, kept as the
  #verification reference for the closed tables
  st = _selfcore_state
  key = (kind, s)
  if key in st: return st[key]
  if kind == "A":
    k, bstar = s + 2, s + 1
    tab = {}
    for rows in _sc_flat(k):
      if _mask_reducible(_sc_mask(rows, k), k, bstar):
        t = bin(rows[bstar]).count("1")
        tab[t] = tab.get(t, 0) + 1
  elif kind == "M":
    k, bstar = s + 2, s + 1
    tab = {}
    for rows in _sc_flat(k):
      t = bin(rows[bstar]).count("1")
      for Rm in range(1 << (k - 1)):
        for g in (0, 1):
          if not Rm and not g: continue
          m2, k2 = _sc_with_r(rows, k, Rm, g, bstar, 0)
          if _mask_reducible(m2, k2, bstar):
            kk = (bin(Rm).count("1"), g, t)
            tab[kk] = tab.get(kk, 0) + 1
  elif kind == "FS":
    tab = sum(1 for _ in _sc_flat(s + 1))
  elif kind == "Is":
    k = s + 1
    tab = {}
    for rows in _sc_flat(k):
      for Rm in range(1, 1 << k):
        m2, k2 = _sc_with_r(rows, k, Rm, 0, 0, 0)
        if _mask_reducible(m2, k2, 1):
          q = bin(Rm).count("1")
          tab[q] = tab.get(q, 0) + 1
  elif kind == "FL":
    tab = sum(1 for rows in _sc_flat(s)
              if _mask_reducible(_sc_mask(rows, s), s, 1))
  else:
    raise ValueError(kind)
  st[key] = tab
  return tab

@lru_cache(None)
def _sc_lift(t, a, b):
  #exit-pattern count for one level: coverage inclusion-exclusion over the
  #t targets; a free shooters (f < j), b mandatory shooters (f = j)
  return sum((-1) ** (t - v) * comb(t, v) * (1 << (v * a))
             * ((1 << v) - 1) ** b for v in range(t + 1))

def _sc_hists(q, parts):
  if parts <= 1:
    yield (q,) if parts else ()
    return
  for h0 in range(q + 1):
    for rest in _sc_hists(q - h0, parts - 1):
      yield (h0,) + rest

@lru_cache(None)
def _sc_hist_tuples(q, parts):
  """Materialize a weak-composition family once for histogram DPs."""
  return tuple(_sc_hists(q, parts))

@lru_cache(None)
def _sc_hist_options(q, parts):
  """Weak compositions with their multinomial weights."""
  out = []
  for h in _sc_hist_tuples(q, parts):
    ways = 1
    rem = q
    for x in h:
      ways *= comb(rem, x)
      rem -= x
    out.append((h, ways))
  return tuple(out)

def count_labeled_selfcores(n):
  """Labeled s = 2 self-cores on n vertices (h1 = 0, m = 1 fixed): strong,
  both roots valid, every clean block of the 0-decomposition a singleton --
  the open kernel of R_2 after CORE REDUCTION.  Counted exactly by the
  self-core tower grammar of the PEEL THEOREM (see the section comment):
  sum over depth, level sizes, m innermost as entry or single (a fat
  innermost block either way), per-level alphabet tables, f-histograms and
  lift factors.  CLOSED TO ALL ORDERS: the alphabet tables are the flat
  marked master grammar (_fmm_* section), so the once-blocking flat
  stratum is now a formula.  Terms: 1, 13, 434, 32122, 5306624,
  2093306860, 2036018293028, 4766252188002868, 25914187249646215088,
  319172882606379084552292, 8761674445095289130784553580,
  529870570572262581338700484652212,
  69961799526206001472764820269801790856,
  20021058329693196613572413341715611163397556 (n = 2..15); reproduces the mask enumeration
  exactly, stratum by stratum, for n <= 5, and the independent
  region-composition sweep value at n = 6.  The original forward histogram
  recursion took 71 minutes at n = 11; the exact packed reverse-boundary DP
  now recomputes that order in seconds and shares equal prefix states across
  all boundary instances.  No sequence terms are embedded in this routine."""
  if n < 2: raise ValueError(n)
  total = _sc_table("FL", n)
  for k in range(1, n - 1):
    for ts in _compositions_pos(n, k + 1):
      if ts[k] < 2: continue                     # innermost block is fat
      svec = [t - 1 for t in ts]
      for mpos in ("entry", "single"):
        if mpos == "single" and ts[k] < 2: continue
        pools = [svec[0]] + [ts[j] for j in range(1, k)] + [ts[k] - 1]
        lf = 1
        rem = n - 2
        for p in pools:
          lf *= comb(rem, p)
          rem -= p
        for j in range(1, k):
          lf *= ts[j]                            # entry designation
        if mpos == "single":
          lf *= ts[k] - 1
        sub = 0
        for t0, c0 in _sc_table("A", svec[0]).items():
          sub += c0 * _sc_mid(n, k, svec, mpos, [t0])
        total += lf * sub
  return total

def _compositions_pos(n, k):
  if k == 1:
    yield (n,)
    return
  for first in range(1, n - k + 2):
    for rest in _compositions_pos(n - first, k - 1):
      yield (first,) + rest

def _sc_mid(n, k, svec, mpos, tvec):
  #sum over mid/inner level decorations then f-histograms
  def rec(j, qgts):
    if j == k:
      out = 0
      if mpos == "entry":
        smax = svec[k]
        fs = _sc_table("FS", svec[k])
        for q in range(smax + 2):
          out += fs * comb(smax + 1, q) * _sc_fsum(
              k, qgts + [(q,)], tvec, n + 1)
      else:
        for q, cnt in _sc_table("Is", svec[k]).items():
          out += cnt * _sc_fsum(k, qgts + [(q,)], tvec, n + 1)
      return out
    out = 0
    for (q, g, t), cnt in _sc_table("M", svec[j]).items():
      tvec.append(t)
      out += cnt * rec(j + 1, qgts + [(q, g)])
      tvec.pop()
    return out
  return rec(1, [])

def _sc_fsum(k, qgts, tvec, base=None):
  qgts = tuple(tuple(x) for x in qgts)
  tvec = tuple(tvec)
  if base is None:
    base = max(2, 1 + sum(x[0] for x in qgts))
  return _sc_fsum_state(_sc_fsum_context(qgts, tvec, base), 0)

_sc_fsum_context_ids = {}
_sc_fsum_contexts = []
_sc_fsum_caches = []
_sc_fsum_cache_counts = [0, 0]              # hits, misses

def _sc_fsum_context(qgts, tvec, base):
  """Intern one recurrence prefix so state keys do not repeat it."""
  root_key = ("root", base)
  parent = _sc_fsum_context_ids.get(root_key)
  if parent is None:
    parent = len(_sc_fsum_contexts)
    _sc_fsum_context_ids[root_key] = parent
    _sc_fsum_contexts.append((0, 0, None, 0, -1, base))
    _sc_fsum_caches.append({})
  for z, (qgt, t) in enumerate(zip(qgts, tvec)):
    key = (parent, qgt, t)
    cid = _sc_fsum_context_ids.get(key)
    if cid is None:
      g_final = (qgts[z - 1][1]
                 if z >= 1 and len(qgts[z - 1]) > 1 else None)
      cid = len(_sc_fsum_contexts)
      _sc_fsum_context_ids[key] = cid
      _sc_fsum_contexts.append(
          (z + 1, qgt[0], g_final, t, parent, base))
      _sc_fsum_caches.append({})
    parent = cid
  return parent

@lru_cache(None)
def _sc_hist_packed_options(q, parts, base):
  """Histogram options encoded in the lower ``parts-1`` base digits."""
  out = []
  for h, ways in _sc_hist_options(q, parts):
    code = 0
    place = 1
    for x in h[:-1]:
      code += x * place
      place *= base
    out.append((h[-1], ways, code))
  return tuple(out)

def _sc_fsum_state(cid, code):
  """Reverse-boundary DP keyed by an interned recurrence context."""
  cache = _sc_fsum_caches[cid]
  if code in cache:
    _sc_fsum_cache_counts[0] += 1
    return cache[code]
  _sc_fsum_cache_counts[1] += 1
  j, q, g_final, t_final, parent, base = _sc_fsum_contexts[cid]
  if j == 0:
    cache[code] = 1
    return 1
  i_final = j - 1
  upper_place = base ** i_final
  lower_code = code % upper_place
  b_existing = code // upper_place
  a_existing = 0
  work = lower_code
  for _ in range(i_final):
    work, digit = divmod(work, base)
    a_existing += digit
  out = 0
  for h_last, ways, h_lower_code in _sc_hist_packed_options(q, j, base):
    a_final = a_existing + q - h_last
    b_final = b_existing + h_last
    if i_final >= 1:
      if g_final is not None and g_final != (1 if a_final > 0 else 0):
        continue
    lift = _sc_lift(t_final, a_final, b_final)
    if lift:
      out += ways * lift * _sc_fsum_state(parent, lower_code + h_lower_code)
  cache[code] = out
  return out

def _sc_fsum_cache_info():
  return (_sc_fsum_cache_counts[0], _sc_fsum_cache_counts[1],
          sum(len(x) for x in _sc_fsum_caches))

@lru_cache(None)
def _sc_fsum_global_cached(qgts, tvec, cvec):
  """Reverse-boundary DP shared by all self-core boundary instances."""
  j = len(qgts)
  if j == 0:
    return 1
  q = qgts[j - 1][0]
  i_final = j - 1
  out = 0
  for h, ways in _sc_hist_options(q, j):
    nc = tuple(cvec[i] + h[i] for i in range(j))
    a_final = sum(nc[:i_final])
    b_final = nc[i_final]
    if i_final >= 1:
      g = (qgts[i_final - 1][1]
           if len(qgts[i_final - 1]) > 1 else None)
      if g is not None and g != (1 if a_final > 0 else 0):
        continue
    lift = _sc_lift(tvec[i_final], a_final, b_final)
    if lift:
      out += ways * lift * _sc_fsum_global_cached(
          qgts[:i_final], tvec[:i_final], nc[:i_final])
  return out

@lru_cache(None)
def _sc_fsum_dual_cached(k, qgts, tvec):
  """Dual IE evaluator: factor the multinomial sum shooter by shooter.

  Expanding every lift over its selected target count ``v_i`` makes the
  shooters independent.  A shooter assigned to level ``f`` contributes
  ``(2**v_f-1)*2**sum(v[f+1:j])``; summing over an allowed interval
  telescopes to ``2**sum(v[lower:j])-1``.  Zero mark bits impose lower
  bounds directly, while positive mark bits are enforced by a second
  inclusion-exclusion over their missing events.
  """
  zeros = tuple(i for i in range(1, k)
                if len(qgts[i - 1]) > 1 and qgts[i - 1][1] == 0)
  ones = tuple(i for i in range(1, k)
               if len(qgts[i - 1]) > 1 and qgts[i - 1][1] == 1)
  total = 0
  for vs in product(*(range(t + 1) for t in tvec)):
    choose = 1
    parity = 0
    prefix = [0]
    for i, v in enumerate(vs):
      choose *= comb(tvec[i], v)
      parity += tvec[i] - v
      prefix.append(prefix[-1] + v)
    inner = 0
    for mask in range(1 << len(ones)):
      forbidden = zeros + tuple(ones[z] for z in range(len(ones))
                                if mask & (1 << z))
      term = 1
      for j in range(1, k + 1):
        lower = max((i for i in forbidden if i < j), default=0)
        term *= ((1 << (prefix[j] - prefix[lower])) - 1) ** qgts[j - 1][0]
        if term == 0:
          break
      inner += (-term if _bit_count(mask) & 1 else term)
    total += (-choose * inner if parity & 1 else choose * inner)
  return total

@lru_cache(None)
def _sc_fsum_cached(k, qgts, tvec):
  #sum over per-level f-histograms of multinomials * lift factors, with
  #g-bit consistency at mid levels.  Process source levels in reverse.
  #After choosing level j, target i=j-1 is final: no lower source level can
  #shoot into it.  This both rejects inconsistent g bits immediately and
  #memoizes all continuations by the still-live triangular count boundary.
  @lru_cache(None)
  def rec(j, cvec):
    if j == 0:
      return 1
    q = qgts[j - 1][0]
    i_final = j - 1
    out = 0
    for h, ways in _sc_hist_options(q, j):
      nc = tuple(cvec[i] + h[i] for i in range(j))
      a_final = sum(nc[:i_final])
      b_final = nc[i_final]
      if i_final >= 1:
        g = (qgts[i_final - 1][1]
             if len(qgts[i_final - 1]) > 1 else None)
        if g is not None and g != (1 if a_final > 0 else 0):
          continue
      lift = _sc_lift(tvec[i_final], a_final, b_final)
      if lift:
        out += ways * lift * rec(j - 1, nc[:i_final])
    return out
  answer = rec(k, (0,) * k)
  # ``rec`` is a fresh DP for this boundary instance.  Release its often
  # large state table immediately; frontier drivers deliberately disable
  # cyclic GC, and retaining thousands of dead nested caches otherwise
  # turns the time improvement into avoidable multi-gigabyte growth.
  rec.cache_clear()
  return answer

def _sc_core_degrees(c):
  """Counter of inflatable-degree multisets over the labeled s = 2
  self-cores of size c (mask enumeration; c <= 5)."""
  st = _selfcore_state
  if ("deg", c) not in st:
    tal = {}
    for mask in _iter_masks(c):
      rows = _rows(mask, c)
      if len(_mask_sccs(rows, c)) != 1: continue
      if not (_mask_reducible(mask, c, 0) and _mask_reducible(mask, c, 1)):
        continue
      if core_collapse(mask, c, 0, 2)[1] != c: continue
      degs = tuple(sorted(core_inflatable_degrees(mask, c, 0, 2)))
      tal[degs] = tal.get(degs, 0) + 1
    st[("deg", c)] = tal
  return st[("deg", c)]

# Inflatable-degree multisets of the 5,306,624 labeled size-6 self-cores,
# tallied 2026-07-15 by the region-composition sweep (deg6_sweep: every
# 0-valid strong 6-vertex digraph materialized once by
# enum_zero_valid_strong, two-valid count 16481768 == R_2(6) and self-core
# total == count_labeled_selfcores(6) verified on the spot).  Feeds the
# c = 6 stratum of the R_2 fiber sum; sizes >= 7 come CLOSED from the
# degree-refined tree-of-towers grammar (count_labeled_s_core_degrees),
# which reproduces this table key-by-key.
_SC_DEGS6 = {
  (1, 1, 1, 1): 21004, (1, 1, 1, 2): 126112, (1, 1, 2, 2): 250740,
  (1, 2, 2, 2): 191260, (2, 2, 2, 2): 44572, (1, 1, 1, 3): 112960,
  (1, 1, 2, 3): 404424, (1, 2, 2, 3): 410736, (2, 2, 2, 3): 108512,
  (1, 1, 1, 4): 55040, (1, 1, 2, 4): 181764, (1, 2, 2, 4): 173532,
  (2, 2, 2, 4): 44800, (1, 1, 1, 5): 11200, (1, 1, 2, 5): 34560,
  (1, 2, 2, 5): 32064, (2, 2, 2, 5): 8192, (1, 1, 3, 3): 148332,
  (1, 2, 3, 3): 259032, (2, 2, 3, 3): 80928, (1, 1, 3, 4): 119844,
  (1, 2, 3, 4): 193176, (2, 2, 3, 4): 59136, (1, 1, 3, 5): 20352,
  (1, 2, 3, 5): 32640, (2, 2, 3, 5): 9984, (1, 1, 4, 4): 19584,
  (1, 2, 4, 4): 27744, (2, 2, 4, 4): 8160, (1, 1, 4, 5): 4608,
  (1, 2, 4, 5): 6528, (2, 2, 4, 5): 1920, (1, 3, 3, 3): 44720,
  (2, 3, 3, 3): 17888, (1, 3, 3, 4): 41280, (2, 3, 3, 4): 16512,
  (1, 3, 3, 5): 6720, (2, 3, 3, 5): 2688, (1, 3, 4, 4): 8160,
  (2, 3, 4, 4): 3264, (1, 3, 4, 5): 1920, (2, 3, 4, 5): 768,
  (1, 1, 1): 32572, (1, 1, 2): 141600, (1, 2, 2): 187008,
  (2, 2, 2): 75276, (1, 1): 18744, (1, 2): 53976, (2, 2): 36528,
  (1, 1, 3): 108852, (1, 2, 3): 268608, (2, 2, 3): 152208,
  (1, 1, 4): 44448, (1, 2, 4): 106536, (2, 2, 4): 59388,
  (1, 1, 5): 7680, (1, 2, 5): 18432, (2, 2, 5): 10368, (1, 3): 43056,
  (2, 3): 56304, (1,): 4512, (2,): 6528, (1, 4): 19080, (2, 4): 25032,
  (1, 5): 3456, (2, 5): 4608, (1, 3, 3): 92256, (2, 3, 3): 96120,
  (1, 3, 4): 70128, (2, 3, 4): 69336, (1, 3, 5): 11520, (2, 3, 5): 11520,
  (1, 4, 4): 11424, (2, 4, 4): 9792, (1, 4, 5): 2688, (2, 4, 5): 2304,
  (3, 3): 21192, (3, 4): 18072, (3,): 5640, (3, 5): 3072, (): 384,
  (4,): 3096, (4, 4): 3264, (5,): 768, (4, 5): 768, (3, 3, 3): 17888,
  (3, 3, 4): 16512, (3, 3, 5): 2688, (3, 4, 4): 3264, (3, 4, 5): 768,
}

def _count_labeled_strong_two_valid_fibers(n):
  """R_2(n) = strongly connected labeled digraphs on n vertices reducible
  from BOTH of two fixed roots, assembled through the CORE REDUCTION fiber
  factorization over self-cores:

      R_2(n) = sum_{c=2}^{n} C(n-2, c-2)
               * sum_{self-cores of size c} core_fiber(degs, n - c).

  The truncated fiber-polynomial tower grammar evaluates each core-size
  stratum directly without materializing its degree-multiset table; it
  reproduces the enumerated tables through size 6 and the former refined
  grammar through size 8.  The size-n stratum is count_labeled_selfcores(n)
  (its fiber is empty; closed to all orders by the flat marked master
  grammar).  Terms 1, 13, 548, 60139, 16481768,
  11215157605, 18504875088260 (n = 2..8); n <= 5 matches
  reducible_from_fixed_root_set(n, 2), R_2(6) is confirmed by the
  independent region-composition sweep of enum_zero_valid_strong, and
  R_2(8) by the eight conspiring moments of valid_header_distribution(8)
  (N_1 = 0 emerges).  Any n, assembly-bounded."""
  if n < 2: raise ValueError(n)
  total = 0
  for c in range(2, n):
    if n - c == 1:
      sub = count_labeled_s_core_fiber1_quotient(c, 2)
    else:
      sub = count_labeled_s_core_fiber(c, 2, n - c)
    total += comb(n - 2, c - 2) * sub
    clear_ttd_fiber_caches()
  total += count_labeled_selfcores(n)
  return total

# -- the FLAT MARKED MASTER GRAMMAR: the tower alphabet in closed form --------
# THE FLAT MARKED MASTER THEOREM (machine-verified: the peeling recursion on
# every flat strong digraph with n <= 5, zero mismatches; the closed count
# reproduces the enumerated FL totals 1, 8, 187, 11650 stratum by stratum and
# FL(6) = 1901303 on the nose).  For FLAT strong D (entry h, D - h acyclic)
# and mark x != h, reducibility at x peels deterministically: the h-SCC C of
# D - x is the only fat component, its entries must target a single vertex y,
# and the condition recurses on (C, y) until y = h or |C| = 1.  A valid
# instance therefore decomposes UNIQUELY into a chain of L >= 1 SHELLS around
# a residual flat-strong CORE at h: shell i = portal x_i (x_0 = x) + cone
# K'_i + limbo Y_i, with a completely rigid edge discipline -- cones are
# single-sourced at their portal, receive nothing from outside and shoot
# nothing but the next portal (their portal-shooter set must contain the
# cone's sinks); limbo vertices form a level DAG whose portal-shooter set
# contains its sinks (forward coverage) and whose pool-hit set contains its
# sources (reverse coverage, pool = core + deeper limbo); portals need one
# pool hit when their limbo is empty; global acyclicity holds by
# construction.  Every coverage condition collapses to sources/sinks algebra
# on labeled DAGs, so the whole alphabet of the self-core tower grammar
# (tables FL, A, M, Is, FS of _sc_table) is CLOSED TO ALL ORDERS via joint
# source/sink-refined DAG tables:
#   _fmm_dagss  (src, snk)                       source-layer peeling
#   _fmm_ssd    (srcdeg, snk)                    single source, fixed label
#   _fmm_msk3   (src, snk, indeg_r, ro)          marked sink r; ro = #vertices
#                                                whose only out-edge is r
#   _fmm_ssmsk3 (srcdeg, snk, dn, sh, ro, so)    single source + marked sink
# (each machine-verified against exhaustive DAG enumeration for n <= 5).
# The r-vertex of the M/Is tables (out-edge only to h) can live in exactly
# three places -- core interior, sink-shooter of the last cone, or the last
# portal -- and the requirement that the level F = F' - r be strong on its
# own kills the portal case, forces the last-cone case to promote every
# vertex whose only out-edge was r into a direct h-shooter, and in the core
# case reduces to an inclusion-exclusion over the vertices whose only
# A-out-edge is r (each must shoot h or a shell; pools shrink by the banned
# set, and at core size 2 the entry itself must shoot a shell).  Verified
# key by key against the brute tables: A s <= 4 (the full 4,577,041-graph
# flat(6) enumeration), M s <= 3, Is s <= 4, FL s <= 6.  Consequences:
# FL(7) = 791098172 (previously behind a 15.5-billion-instance wall),
# count_labeled_selfcores closed to all orders: SC = 1, 13, 434, 32122,
# 5306624, 2093306860, 2036018293028, 4766252188002868,
# 25914187249646215088, ... (n = 2..10).

_fmm_state = {}

def _fmm_shoot(p, m, r):
  #edge sets from p shooters (each with >= 1 edge) onto m must-covered
  #targets plus r free targets
  return sum((-1) ** (m - v) * comb(m, v) * ((1 << (v + r)) - 1) ** p
             for v in range(m + 1))

def _fmm_shootM(p, mcov, free, dh, ro):
  #as _fmm_shoot with a separate marked coordinate: exactly dh shooters hit
  #the mark, exactly ro of those hit nothing else
  return comb(p, dh) * comb(dh, ro) * sum(
    (-1) ** (mcov - v) * comb(mcov, v)
    * ((1 << (v + free)) - 1) ** (p - ro) for v in range(mcov + 1))

def _fmm_dagss(n):
  """Labeled DAGs on n vertices jointly by (#sources, #sinks), by
  source-layer peeling with an isolated-vertex split (an isolated source is
  also a sink; removing the source layer never changes the sinks of the
  remainder)."""
  st = _fmm_state
  if ("d", n) in st: return st[("d", n)]
  if n == 0:
    st[("d", 0)] = {(0, 0): 1}; return st[("d", 0)]
  tab = {}
  for k in range(1, n + 1):
    for i in range(k + 1):
      if (k < n and i == k) or (k == n and i != k): continue
      for (m, l2), cnt in _fmm_dagss(n - k).items():
        w = _fmm_shoot(k - i, m, n - k - m)
        if w:
          key = (k, l2 + i)
          tab[key] = tab.get(key, 0) + comb(n, k) * comb(k, i) * cnt * w
  st[("d", n)] = tab
  return tab

def _fmm_ssd(n):
  #single-source DAGs, source = a FIXED label, keyed (source outdeg, #sinks)
  st = _fmm_state
  if ("s", n) in st: return st[("s", n)]
  if n == 1:
    st[("s", 1)] = {(0, 1): 1}; return st[("s", 1)]
  tab = {}
  for (m, snk), cnt in _fmm_dagss(n - 1).items():
    for d in range(m, n):
      w = comb(n - 1 - m, d - m)
      if w: tab[(d, snk)] = tab.get((d, snk), 0) + cnt * w
  st[("s", n)] = tab
  return tab

def _fmm_msk3(n):
  #marked sink r (fixed label), keyed (src, snk, indeg_r, ro), ro =
  # #vertices whose out-set is exactly {r}
  st = _fmm_state
  if ("m3", n) in st: return st[("m3", n)]
  if n == 1:
    st[("m3", 1)] = {(1, 1, 0, 0): 1}; return st[("m3", 1)]
  tab = {}
  def add(key, w):
    if w: tab[key] = tab.get(key, 0) + w
  for k in range(1, n + 1):
    for i in range(k + 1):
      if (k < n and i == k) or (k == n and i != k): continue
      if i >= 1:                               # r peeled as an isolated source
        for (m, l2), cnt in _fmm_dagss(n - k).items():
          add((k, l2 + i, 0, 0), comb(n - 1, k - 1) * comb(k - 1, i - 1)
              * cnt * _fmm_shoot(k - i, m, n - k - m))
      if k < n:                                # r in the remainder
        for (m, l2, d0, ro0), cnt in _fmm_msk3(n - k).items():
          rsrc = (d0 == 0)
          mcov = m - 1 if rsrc else m
          free = n - k - m - (0 if rsrc else 1)
          for dh in range((1 if rsrc else 0), k - i + 1):
            for ro in range(dh + 1):
              add((k, l2 + i, d0 + dh, ro0 + ro),
                  comb(n - 1, k) * comb(k, i) * cnt
                  * _fmm_shootM(k - i, mcov, free, dh, ro))
  st[("m3", n)] = tab
  return tab

def _fmm_ssmsk3(n):
  #single-source (fixed) + marked sink r, keyed (srcdeg incl. the possible
  #source -> r edge, snk, indeg_r from non-source, srchit, ro of
  #non-source vertices, so = [source out == {r}])
  st = _fmm_state
  if ("sm3", n) in st: return st[("sm3", n)]
  tab = {}
  def add(key, w):
    if w: tab[key] = tab.get(key, 0) + w
  for (m, snk, d0, ro0), cnt in _fmm_msk3(n - 1).items():
    if d0 == 0:                                # r is a source of the sub-DAG
      for d in range(m, n):
        add((d, snk, 0, 1, ro0, 1 if d == 1 else 0),
            cnt * comb(n - 1 - m, d - m))
    else:
      for s in (0, 1):
        for d in range(m + s, n):
          add((d, snk, d0, s, ro0, 0), cnt * comb(n - 2 - m, d - m - s))
  st[("sm3", n)] = tab
  return tab

def count_labeled_flat_strong(n):
  """FS(n) = flat strong digraphs on n labeled vertices with entry at a
  fixed vertex h (strongly connected, D - h acyclic): a DAG A on n - 1
  vertices plus h -> S, R -> h with S containing the sources of A and R its
  sinks, so FS(n) = sum 2^(n-1-src) 2^(n-1-snk) over _fmm_dagss.  Closed to
  all orders: 1, 1, 9, 265, 21777, 4577041, 2335257369, ...; matches the
  _sc_flat generator exhaustively for n <= 6."""
  if n == 1: return 1
  d = n - 1
  return sum(cnt * (1 << (d - k)) * (1 << (d - l))
             for (k, l), cnt in _fmm_dagss(d).items())

def _fmm_conefac(m):
  #cone content: single-source DAG at the portal, portal-shooter set Z'
  #containing the sinks (every cone vertex must reach a shooter)
  return sum(cnt * (1 << (m - t)) for (d, t), cnt in _fmm_ssd(m).items())

def _fmm_conefacT(m):
  #level-0 cone keyed j = mark outdeg = source outdeg + [source in Z']
  if m == 1: return {1: 1}
  out = {}
  for (d, t), cnt in _fmm_ssd(m).items():
    w = cnt * (1 << (m - t - 1))
    for xz in (0, 1):
      out[d + xz] = out.get(d + xz, 0) + w
  return out

def _fmm_conefacP2(m):
  #last cone containing the return vertex r as a sink-shooter, filtered by
  #F-strongness (every vertex whose only out-edge is r must shoot h):
  #keyed q = indeg(r)
  out = {}
  for (sd, t, dn, sh, ro, so), cnt in _fmm_ssmsk3(m).items():
    w = cnt * (1 << (m - t - ro - 1)) * (1 if so else 2)
    out[dn + sh] = out.get(dn + sh, 0) + w
  return out

def _fmm_conefacP2bM(m):
  #depth-1 cone whose source is the MARK b* and which contains r:
  #keyed (t_level, g, q); a source whose only out is r must shoot h
  out = {}
  for (sd, t, dn, sh, ro, so), cnt in _fmm_ssmsk3(m).items():
    w = cnt * (1 << (m - t - ro - 1))
    for xz in ((1,) if so else (0, 1)):
      key = (sd - sh + xz, sh, dn)
      out[key] = out.get(key, 0) + w
  return out

def _fmm_yfac(gam, p):
  #limbo factor: level DAG, portal-shooters contain the sinks, pool hits
  #cover the sources, remaining pool edges free
  if gam == 0: return 1
  return sum(cnt * (1 << (gam - t)) * ((1 << p) - 1) ** s
             * (1 << (p * (gam - s)))
             for (s, t), cnt in _fmm_dagss(gam).items())

def _fmm_FSP1core(c):
  """Flat strong core on c vertices with a designated interior A-sink r,
  out(r) = {h}, keyed (q = indeg(r), ro = #interior vertices whose only
  A-out-edge is r); the onlyR vertices' shoot-h choice is left to the
  assembly's save-by-R-or-pool-shot inclusion-exclusion."""
  d = c - 1
  out = {}
  def add(key, w):
    if w: out[key] = out.get(key, 0) + w
  for (s, t, dg, ro), cnt in _fmm_msk3(d).items():
    base = cnt * (1 << (d - t - ro))
    if dg == 0:
      add((1, ro), base * (1 << (d - s)))
    else:
      w = base * (1 << (d - s - 1))
      for rS in (0, 1):
        add((dg + rS, ro), w)
  return out

def _fmm_shapes(n):
  #decomposition shapes: [(kappa_i, gamma_i)] per shell plus core size
  def rec(rem, kg):
    if kg and rem >= 1:
      yield (list(kg), rem)
    if rem >= 2:
      for k_ in range(rem - 1):
        for g_ in range(rem - 1 - k_):
          kg.append((k_, g_))
          yield from rec(rem - 1 - k_ - g_, kg)
          kg.pop()
  yield from rec(n, [])

def _fmm_labels(freetot, groups):
  mult = 1
  rem = freetot
  for sz in groups:
    mult *= comb(rem, sz); rem -= sz
  assert rem == 0
  return mult

def _fmm_shellprod(kg, c, delta, skipcone0=False):
  #product of cone * limbo * portal-hit factors, pools shifted by delta
  w = 1
  sufg = 0
  for i in range(len(kg) - 1, -1, -1):
    k_, g_ = kg[i]
    p = c + sufg + delta
    if p < 0: return 0
    cf = 1 if (skipcone0 and i == 0) else _fmm_conefac(1 + k_)
    w *= cf * _fmm_yfac(g_, p) * ((1 << p) - (1 if g_ == 0 else 0))
    if w == 0: return 0
    sufg += g_
  return w

def count_labeled_flat_marked(n):
  """FL(n) = flat strong digraphs on n labeled vertices (entry 0) that are
  reducible as a flow graph rooted at vertex 1 -- the depth-1 stratum of the
  self-core tower grammar, closed to all orders by the flat marked master
  grammar: 1, 8, 187, 11650, 1901303, 791098172, 804006388319, ...
  (n = 2..8).  Matches the exhaustive classification for n <= 6."""
  total = 0
  for kg, c in _fmm_shapes(n):
    L = len(kg)
    groups = [kg[0][0], kg[0][1]]
    for i in range(1, L): groups += [1, kg[i][0], kg[i][1]]
    groups.append(c - 1)
    total += (_fmm_labels(n - 2, groups) * count_labeled_flat_strong(c)
              * _fmm_shellprod(kg, c, 0))
  return total

def _fmm_A(s):
  #closed A table: flat strong on s+2, reducible at b*, keyed t = outdeg(b*)
  n = s + 2
  out = {}
  for kg, c in _fmm_shapes(n):
    L = len(kg)
    groups = [kg[0][0], kg[0][1]]
    for i in range(1, L): groups += [1, kg[i][0], kg[i][1]]
    groups.append(c - 1)
    base = (_fmm_labels(n - 2, groups) * count_labeled_flat_strong(c)
            * _fmm_shellprod(kg, c, 0, skipcone0=True))
    for j, cf in _fmm_conefacT(1 + kg[0][0]).items():
      out[j] = out.get(j, 0) + base * cf
  return out

def _fmm_Is(s):
  #closed Is table: level on s+1 + return r, reducible at the mark in S,
  #keyed q = |Rm|
  N = s + 2
  out = {}
  def add(q, w):
    if w: out[q] = out.get(q, 0) + w
  for kg, c in _fmm_shapes(N):
    L = len(kg)
    k0, g0 = kg[0]
    if c >= 2:                                 # r = core interior
      groups = [k0, g0]
      for i in range(1, L): groups += [1, kg[i][0], kg[i][1]]
      groups.append(c - 2)
      mult = _fmm_labels(N - 3, groups)
      for (q, ro), fr in _fmm_FSP1core(c).items():
        w = 0
        for j in range(ro + 1):
          sp = _fmm_shellprod(kg, c, -1 - j)
          if c == 2: sp -= _fmm_shellprod(kg, c, -2 - j)
          w += (-1) ** j * comb(ro, j) * (1 << (ro - j)) * sp
        add(q, mult * fr * w)
    kL = kg[L - 1][0]
    if kL >= 1:                                # r in the last cone
      groups = [k0 - (1 if L == 1 else 0), g0]
      for i in range(1, L):
        groups += [1, kg[i][0] - (1 if i == L - 1 else 0), kg[i][1]]
      groups.append(c - 1)
      mult = _fmm_labels(N - 3, groups) * count_labeled_flat_strong(c)
      w0 = 1
      sufg = 0
      for i in range(L - 1, -1, -1):
        k_, g_ = kg[i]
        p = c + sufg
        f = _fmm_yfac(g_, p) * ((1 << p) - (1 if g_ == 0 else 0))
        if i != L - 1: f *= _fmm_conefac(1 + k_)
        w0 *= f
        sufg += g_
      for q, cf in _fmm_conefacP2(1 + kL).items():
        add(q, mult * w0 * cf)
    #(r = last portal always breaks the strongness of the level: zero)
  return out

def _fmm_M(s):
  #closed M table: level on s+2 + return r, reducible at b*, keys (q, g, t)
  N = s + 3
  out = {}
  def add(key, w):
    if w: out[key] = out.get(key, 0) + w
  for kg, c in _fmm_shapes(N):
    L = len(kg)
    k0, g0 = kg[0]
    cT = _fmm_conefacT(1 + k0)
    if c >= 2:                                 # r = core interior; g = 0
      groups = [k0, g0]
      for i in range(1, L): groups += [1, kg[i][0], kg[i][1]]
      groups.append(c - 2)
      mult = _fmm_labels(N - 3, groups)
      for (q, ro), fr in _fmm_FSP1core(c).items():
        w = 0
        for j in range(ro + 1):
          #banned onlyR vertices leave every pool; at c = 2 the entry
          #itself must shoot a shell
          sp = _fmm_shellprod(kg, c, -1 - j, skipcone0=True)
          if c == 2: sp -= _fmm_shellprod(kg, c, -2 - j, skipcone0=True)
          w += (-1) ** j * comb(ro, j) * (1 << (ro - j)) * sp
        for t, cf in cT.items():
          add((q, 0, t), mult * fr * w * cf)
    kL = kg[L - 1][0]
    if kL >= 1:                                # r in the last cone
      groups = [k0 - (1 if L == 1 else 0), g0]
      for i in range(1, L):
        groups += [1, kg[i][0] - (1 if i == L - 1 else 0), kg[i][1]]
      groups.append(c - 1)
      mult = _fmm_labels(N - 3, groups) * count_labeled_flat_strong(c)
      if L == 1:
        p0 = c
        rest = (_fmm_yfac(g0, p0)
                * ((1 << p0) - (1 if g0 == 0 else 0)))
        for (t, g, q), cf in _fmm_conefacP2bM(1 + k0).items():
          add((q, g, t), mult * rest * cf)
      else:
        w0 = 1
        sufg = 0
        for i in range(L - 1, -1, -1):
          k_, g_ = kg[i]
          p = c + sufg
          f = _fmm_yfac(g_, p) * ((1 << p) - (1 if g_ == 0 else 0))
          if i != 0 and i != L - 1: f *= _fmm_conefac(1 + k_)
          w0 *= f
          sufg += g_
        for q, cf in _fmm_conefacP2(1 + kL).items():
          for t, cf0 in cT.items():
            add((q, 0, t), mult * w0 * cf * cf0)
    #(r = last portal always breaks the strongness of the level: zero)
  return out

# -- the TREE-OF-TOWERS GRAMMAR: the multi-root moments R_s closed at n <= 7 --
# THE LEVEL-CONJUNCTION THEOREM (PROVED 2026-07-15, from the peel theorem and
# the quotient/unquotient lemmas -- see the enum paper; the sweep remains as
# a regression check: machine-verified on EVERY 0-valid strong
# digraph with n <= 5 and EVERY marked subset of sizes 1..3 -- 1,679,622
# marked instances, zero mismatches, 2026-07-15): let D be strong and
# reducible at h, M any set of marks.  All marks are valid if and only if,
# at every node of the BLOCK TREE (the nesting tree of marked fat blocks of
# the recursive h-decomposition), the return-augmented level quotient
# Lambda + r (children collapsed to their entries, r representing the
# environment with out = {entry}) is reducible at every singleton mark and
# at every child entry.  The joint validity of arbitrarily many marks thus
# factors through per-level FLAT multi-marked conditions; the exits algebra
# factors per (node, child) into the same coverage lifts L(t, a, b) as the
# chain grammar, because the level quotients determine the predicate (the
# bipartite fine structure of exits cancels, as in the PEEL THEOREM).
# Supporting structure facts (each machine-verified exhaustively on all
# multi-valid flat strong digraphs with k <= 6, 3,196,791 instances):
#   * PORTAL VALIDITY: every portal of a valid mark's peel chain is itself
#     a valid mark;
#   * TAIL MERGE: any two valid marks' portal chains, once they share a
#     portal, coincide from there on -- the valid set of a flat strong
#     digraph is a TREE of portals rooted at the entry;
#   * NO ORPHANS: every flat strong digraph on >= 2 vertices has at least
#     one valid mark besides the entry (FN_0 = 0 through k = 7).
# Consequently an s-core (strong, roots 0..s-1 valid, every clean block a
# singleton) is a TREE OF FLAT TOWERS, counted exactly by composing flat
# multi-marked level tables over block trees:
#   _TT_TABLES_RAW: for every level size m <= 6 and every configuration
#   (J children, sigma singleton marks), the count of flat strong levels
#   (entry position 0, marks 1..sigma, children last J positions) keyed by
#   the child out-degrees t_c (root tables "R"), resp. by (q = #owned
#   vertices shooting the return r, child (t_c, g_c) with g_c = child
#   exits beyond this block) for return-augmented non-root tables "M",
#   with the condition = reducible at every mark and child entry.  The
#   tables were enumerated over all flat strong levels (flat_tables.c,
#   OpenMP, 19 s; 2,335,257,369-instance total mass) and are verified in
#   verify_graph_enum against an independent Python re-enumeration for
#   m <= 4 and against the chain tables (A/M/Is/FS/FL) of _sc_table_brute;
#   the fully-marked return column M(m, 0, m-1, q=1) reproduces the
#   return-attachment series FRE = 2, 19, 310, 7297, 225666 exactly.
# The depth-0 stratum at n = 7 (whole core one flat level) comes from the
# flat valid-set distribution FN_j(7) swept in C over all 2,335,257,369
# flat strong 7-vertex digraphs (flat7_sweep.c, sum check = FS(7), first
# moment check = 6*FL(7) against the closed flat marked master grammar).
# Verification of the assembled grammar: SC_2 == count_labeled_selfcores
# for n <= 7 (two independent implementations, chain vs tree); SC_s ==
# mask enumeration for s <= 5, n <= 5; SC_s(6) == the region-composition
# sweep; SC_n(n) == count_all_valid_flat_composition(n) (the SESE species
# composition -- disjoint theorem chains agreeing at SC_7(7) = 32615491);
# R_s(6) via CORE-REDUCTION fibers == the swept valid-header distribution
# moments (s = 3, 4, 5).

_TT_TABLES_RAW = """\
R 2 0 0 =1
R 2 0 1 =1
R 2 1 0 1=1
R 3 0 0 =9
R 3 0 1 =8
R 3 0 2 =7
R 3 1 0 1=7;2=1
R 3 1 1 1=6;2=1
R 3 2 0 1,1=5;1,2=1;2,1=1
R 4 0 0 =265
R 4 0 1 =187
R 4 0 2 =131
R 4 0 3 =97
R 4 1 0 1=161;2=21;3=5
R 4 1 1 1=108;2=19;3=4
R 4 1 2 1=77;2=17;3=3
R 4 2 0 1,1=87;1,2=17;1,3=4;2,1=17;2,2=2;3,1=4
R 4 2 1 1,1=59;1,2=15;1,3=3;2,1=15;2,2=2;3,1=3
R 4 3 0 1,1,1=43;1,1,2=13;1,1,3=3;1,2,1=13;1,2,2=2;1,3,1=3;2,1,1=13;2,1,2=2;2,2,1=2;3,1,1=3
R 5 0 0 =21777
R 5 0 1 =11650
R 5 0 2 =6005
R 5 0 3 =3316
R 5 0 4 =2057
R 5 1 0 1=10487;2=783;3=301;4=79
R 5 1 1 1=5136;2=610;3=210;4=49
R 5 1 2 1=2671;2=474;3=143;4=28
R 5 1 3 1=1566;2=375;3=100;4=16
R 5 2 0 1,1=4365;1,2=525;1,3=197;1,4=49;2,1=525;2,2=72;2,3=13;3,1=197;3,2=13;4,1=49
R 5 2 1 1,1=2114;1,2=397;1,3=132;1,4=28;2,1=397;2,2=66;2,3=11;3,1=132;3,2=11;4,1=28
R 5 2 2 1,1=1153;1,2=306;1,3=91;1,4=16;2,1=306;2,2=60;2,3=9;3,1=91;3,2=9;4,1=16
R 6 0 0 =4577041
R 6 0 1 =1901303
R 6 0 2 =711729
R 6 0 3 =270203
R 6 0 4 =114659
R 6 0 5 =59081
R 6 1 0 1=1796561;2=61630;3=25694;4=14041;5=3377
R 6 1 1 1=648756;2=39022;3=15004;4=7297;5=1650
R 6 1 2 1=232839;2=24480;3=8644;4=3523;5=717
R 6 1 3 1=91586;2=15821;3=5233;4=1718;5=301
R 6 1 4 1=43823;2=10862;3=3390;4=881;5=125
M 2 0 0 1=2;2=1
M 2 0 1 1=2
M 2 1 0 0,1.1=1;1,1.0=1
M 3 0 0 1=27;2=27;3=9
M 3 0 1 1=23;2=7
M 3 0 2 1=19
M 3 1 0 0,1.1=6;0,2.1=1;1,1.0=14;1,1.1=1;1,2.0=2;1,2.1=1;2,1.0=5
M 3 1 1 0,1.1=5;0,2.1=1;1,1.0=11;1,2.0=2
M 3 2 0 0,1.0,1.1=4;0,1.0,2.1=1;0,1.1,1.0=4;0,1.1,2.0=1;0,2.0,1.1=1;0,2.1,1.0=1;1,1.0,1.0=5;1,1.0,2.0=1;1,2.0,1.0=1
M 4 0 0 1=1060;2=1590;3=1060;4=265
M 4 0 1 1=698;2=447;3=123
M 4 0 2 1=448;2=107
M 4 0 3 1=310
M 4 1 0 0,1.1=119;0,2.1=19;0,3.1=5;1,1.0=479;1,1.1=18;1,2.0=61;1,2.1=28;1,3.0=15;1,3.1=10;2,1.0=367;2,1.1=4;2,2.0=19;2,2.1=9;2,3.0=5;2,3.1=5;3,1.0=105
M 4 1 1 0,1.1=75;0,2.1=17;0,3.1=4;1,1.0=288;1,1.1=6;1,2.0=53;1,2.1=9;1,3.0=11;1,3.1=3;2,1.0=82;2,2.0=7
M 4 1 2 0,1.1=53;0,2.1=15;0,3.1=3;1,1.0=187;1,2.0=45;1,3.0=7
M 4 2 0 0,1.0,1.1=58;0,1.0,2.1=15;0,1.0,3.1=4;0,1.1,1.0=58;0,1.1,2.0=14;0,1.1,3.0=3;0,2.0,1.1=14;0,2.0,2.1=2;0,2.1,1.0=15;0,2.1,2.0=2;0,3.0,1.1=3;0,3.1,1.0=4;1,1.0,1.0=170;1,1.0,1.1=5;1,1.0,2.0=33;1,1.0,2.1=8;1,1.0,3.0=8;1,1.0,3.1=3;1,1.1,1.0=5;1,1.1,2.0=1;1,2.0,1.0=33;1,2.0,1.1=1;1,2.0,2.0=4;1,2.0,2.1=1;1,2.1,1.0=8;1,2.1,2.0=1;1,3.0,1.0=8;1,3.1,1.0=3;2,1.0,1.0=61;2,1.0,2.0=5;2,2.0,1.0=5
M 4 2 1 0,1.0,1.1=39;0,1.0,2.1=13;0,1.0,3.1=3;0,1.1,1.0=39;0,1.1,2.0=12;0,1.1,3.0=2;0,2.0,1.1=12;0,2.0,2.1=2;0,2.1,1.0=13;0,2.1,2.0=2;0,3.0,1.1=2;0,3.1,1.0=3;1,1.0,1.0=100;1,1.0,2.0=27;1,1.0,3.0=5;1,2.0,1.0=27;1,2.0,2.0=4;1,3.0,1.0=5
M 5 0 0 1=108885;2=217770;3=217770;4=108885;5=21777
M 5 0 1 1=54005;2=55971;3=32497;4=7231
M 5 0 2 1=25007;2=13593;3=3603
M 5 0 3 1=12551;2=2633
M 5 0 4 1=7297
M 5 1 0 0,1.1=7130;0,2.1=636;0,3.1=286;0,4.1=79;1,1.0=41432;1,1.1=597;1,2.0=2952;1,2.1=1143;1,3.0=1174;1,3.1=783;1,4.0=316;1,4.1=237;2,1.0=50304;2,1.1=222;2,2.0=1887;2,2.1=693;2,3.0=783;2,3.1=708;2,4.0=237;2,4.1=237;3,1.0=29846;3,1.1=54;3,2.0=501;3,2.1=186;3,3.0=211;3,3.1=211;3,4.0=79;3,4.1=79;4,1.0=6701
M 5 1 1 0,1.1=3105;0,2.1=483;0,3.1=197;0,4.1=49;1,1.0=18073;1,1.1=228;1,2.0=2169;1,2.1=430;1,3.0=753;1,3.1=282;1,4.0=178;1,4.1=80;2,1.0=11590;2,1.1=36;2,2.0=789;2,2.1=108;2,3.0=161;2,3.1=105;2,4.0=33;2,4.1=33;3,1.0=3198;3,2.0=123
M 5 1 2 0,1.1=1542;0,2.1=367;0,3.1=132;0,4.1=28;1,1.0=8364;1,1.1=71;1,2.0=1576;1,2.1=131;1,3.0=456;1,3.1=81;1,4.0=86;1,4.1=21;2,1.0=2069;2,2.0=237;2,3.0=23
M 5 1 3 0,1.1=915;0,2.1=288;0,3.1=91;0,4.1=16;1,1.0=4491;1,2.0=1173;1,3.0=283;1,4.0=40
M 6 0 0 1=27462246;2=68655615;3=91540820;4=68655615;5=27462246;6=4577041
M 6 0 1 1=10633062;2=15783602;3=14268930;4=6506043;5=1190259
M 6 0 2 1=3565674;2=3348708;3=1927016;4=424163
M 6 0 3 1=1204610;2=619177;3=168537
M 6 0 4 1=463618;2=90473
M 6 0 5 1=225666
"""

# flat valid-set distributions FN_j(k) = number of flat strong digraphs on
# k labeled vertices (entry 0) with exactly j valid marks among 1..k-1;
# k = 6 and 7 swept in C (flat7_sweep.c: k = 7 covers all 2,335,257,369
# flat strong instances; sum == FS(k) and first moment == (k-1)*FL(k)
# verified against the closed flat marked master grammar).
_FN_FLAT = {
  6: [0, 1380250, 1860160, 999660, 277890, 59081],
  7: [0, 730327572, 963165180, 498924920, 123188340, 17505162, 2146195],
}

_tt_state = {}

def _tt_tables():
  #parse _TT_TABLES_RAW into (root, mid) dicts
  st = _tt_state
  if "tabs" not in st:
    R, M = {}, {}
    for line in _TT_TABLES_RAW.strip().splitlines():
      kind, m, J, sig, body = line.split(" ", 4)
      m, J, sig = int(m), int(J), int(sig)
      tab = {}
      for item in body.split(";"):
        lhs, cnt = item.split("=")
        if kind == "R":
          key = tuple(int(x) for x in lhs.split(",")) if lhs else ()
        else:
          parts = lhs.split(",")
          q = int(parts[0])
          key = (q, tuple(tuple(int(y) for y in p.split("."))
                          for p in parts[1:]))
        tab[key] = int(cnt)
      (R if kind == "R" else M)[(m, J, sig)] = tab
    st["tabs"] = (R, M)
  return st["tabs"]

def _tt_brute_tables(m):
  """Independent Python re-enumeration of the level tables of size m
  (verification reference for the _TT_TABLES_RAW constants)."""
  R, M = {}, {}
  for rows in _sc_flat(m):
    mask = _sc_mask(rows, m)
    for J in range(0, m):
      for sig in range(0, m - J):
        marks = list(range(1, sig + 1))
        childs = list(range(m - J, m))
        if m + J <= 7:                              # root table
          if all(_mask_reducible(mask, m, x) for x in marks + childs):
            key = tuple(bin(rows[c]).count("1") for c in childs)
            R.setdefault((m, J, sig), {})
            R[(m, J, sig)][key] = R[(m, J, sig)].get(key, 0) + 1
        if m + J <= 6:                              # non-root table
          for Rm in range(1 << (m - J)):
            for gb in range(1 << J):
              if not Rm and not gb: continue
              rr = list(rows) + [1]                 # r -> entry
              t8 = Rm
              while t8:
                u = (t8 & -t8).bit_length() - 1
                t8 &= t8 - 1
                rr[u] |= 1 << m
              for b in range(J):
                if gb >> b & 1: rr[m - J + b] |= 1 << m
              m2 = _sc_mask(rr, m + 1)
              if all(_mask_reducible(m2, m + 1, x) for x in marks + childs):
                key = (bin(Rm).count("1"),
                       tuple((bin(rows[c]).count("1"), gb >> i & 1)
                             for i, c in enumerate(childs)))
                M.setdefault((m, J, sig), {})
                M[(m, J, sig)][key] = M[(m, J, sig)].get(key, 0) + 1
  return R, M

def _tt_level_conj(simple, n, verts, entry, marked, rvert):
  """The LEVEL-CONJUNCTION predicate on region (verts, entry) with return
  vertex rvert (None at the root) and marked bitmask: conjunction over the
  block tree of 'level quotient + r reducible at every singleton mark and
  every marked-child entry'.  THEOREM (see the section comment): on a
  0-valid strong digraph this equals 'every mark valid'."""
  try:
    blks = _core_region_blocks(simple, n, verts, entry)
  except AssertionError:
    return False
  levelset = 1 << entry
  fat = []
  for c, e in blks:
    if bin(c).count("1") == 1: levelset |= c
    else:
      levelset |= 1 << e
      fat.append((c, e))
  if rvert is not None: levelset |= 1 << rvert
  grp = {}
  for c, e in fat:
    mm = c
    while mm:
      grp[(mm & -mm).bit_length() - 1] = e
      mm &= mm - 1
  vs = [v for v in range(n) if levelset >> v & 1]
  pos = {v: i for i, v in enumerate(vs)}
  k = len(vs)
  lm = 0
  allowed = verts | (0 if rvert is None else 1 << rvert)
  for u in range(n):
    if not allowed >> u & 1: continue
    gu = grp.get(u, u)
    mm = simple[u] & allowed
    while mm:
      w = (mm & -mm).bit_length() - 1
      mm &= mm - 1
      gw = grp.get(w, w)
      if gu != gw: lm |= 1 << (pos[gu] * k + pos[gw])
  need = set()
  mm = marked
  while mm:
    x = (mm & -mm).bit_length() - 1
    mm &= mm - 1
    if not any(c >> x & 1 for c, _ in fat): need.add(x)
  for c, e in fat:
    if c & marked: need.add(e)
  if not all(_mask_reducible(lm, k, pos[x]) for x in need):
    return False
  for c, e in fat:
    if not c & marked: continue
    vsB = [v for v in range(n) if c >> v & 1]
    posB = {v: i for i, v in enumerate(vsB)}
    kB = len(vsB) + 1
    rowsB = [0] * kB
    for u in vsB:
      mm = simple[u] & c
      while mm:
        w = (mm & -mm).bit_length() - 1
        mm &= mm - 1
        rowsB[posB[u]] |= 1 << posB[w]
      if simple[u] & allowed & ~c:
        rowsB[posB[u]] |= 1 << (kB - 1)
    rowsB[kB - 1] = 1 << posB[e]
    markB = 0
    subm = marked & c
    while subm:
      x = (subm & -subm).bit_length() - 1
      subm &= subm - 1
      markB |= 1 << posB[x]
    if not _tt_level_conj(rowsB, kB, (1 << (kB - 1)) - 1, posB[e], markB,
                          kB - 1):
      return False
  return True

def flat_valid_header_distribution(k):
  """[FN_0, ..., FN_{k-1}]: flat strong digraphs on k labeled vertices
  (entry 0) by their number of valid marks; k <= 5 by enumeration, k = 6, 7
  from the C sweep (see _FN_FLAT).  FN_0 = 0 for all k >= 2 (every flat
  strong digraph has a valid mark besides the entry) and the first moment
  is (k-1) * count_labeled_flat_marked(k).  Any k: beyond the swept
  constants the distribution is CLOSED by binomial inversion of the
  focus-forest FL_p (assembly-bounded)."""
  if k in _FN_FLAT: return list(_FN_FLAT[k])
  if k > 5:
    FL = [count_labeled_flat_p_marked_closed(k, p) for p in range(k)]
    return [sum((-1) ** (p - j) * comb(p, j) * comb(k - 1, p) * FL[p]
                for p in range(j, k)) for j in range(k)]
  dist = [0] * k
  for rows in _sc_flat(k):
    mask = _sc_mask(rows, k)
    j = sum(1 for x in range(1, k) if _mask_reducible(mask, k, x))
    dist[j] += 1
  return dist

def count_labeled_flat_p_marked(k, p):
  """FL_p(k) = flat strong digraphs on k labeled vertices (entry 0) with p
  fixed marks all valid = sum_j C(j,p) FN_j(k) / C(k-1,p); FL_1 =
  count_labeled_flat_marked.  Known through k = 7."""
  fn = flat_valid_header_distribution(k)
  num = sum(comb(j, p) * fn[j] for j in range(len(fn)))
  q, r = divmod(num, comb(k - 1, p))
  assert r == 0, (k, p)
  return q

def _tt_children(sz_tot, mk_tot, J, depth, freetot, tg):
  #combine J ordered children against slot keys tg; returns dict mapping
  #summed pass-through exit signature (length depth) -> weight, including
  #the label distribution among the children; caller divides by J!
  if J == 0:
    return {(0,) * depth: 1} if sz_tot == 0 and mk_tot == 0 else {}
  res = {}
  def rec(i, szr, mkr, fr, acc, wacc):
    if i == J:
      if szr == 0 and mkr == 0:
        res[acc] = res.get(acc, 0) + wacc
      return
    t_c, g_c = tg[i]
    for sz in range(2, szr + 1):
      for mk in range(1, min(mkr, sz) + 1):
        for em_c in (0, 1):
          sub = _tt_W(sz, mk, em_c, depth + 1)
          if not sub: continue
          lfc = comb(fr, sz - mk) * comb(mkr, mk)
          if em_c: lfc *= mk                       # which mark is the entry
          if lfc == 0: continue
          for fvec_c, wc in sub.items():
            a_c = sum(fvec_c[:depth])
            b_c = fvec_c[depth]
            if (1 if a_c > 0 else 0) != g_c: continue
            lift = _sc_lift(t_c, a_c, b_c)
            if lift == 0: continue
            acc2 = tuple(acc[i2] + fvec_c[i2] for i2 in range(depth))
            rec(i + 1, szr - sz, mkr - mk, fr - (sz - mk), acc2,
                wacc * lfc * wc * lift)
  rec(0, sz_tot, mk_tot, freetot, (0,) * depth, 1)
  return res

def _tt_W(size, marks, em, depth):
  """Weight table of a non-root block: subtree of `size` vertices carrying
  `marks` marks, entry a mark iff em, at tree depth `depth`; maps exit
  signature fvec (fvec[i] = number of subtree vertices whose shallowest
  exit lands at tree depth i < depth) to the count of internal structures
  including internal label multinomials over generic label sets."""
  st = _tt_state
  key = ("W", size, marks, em, depth)
  if key in st: return st[key]
  out = {}
  ownmk = 1 if em else 0
  for sigma in range(0, marks - ownmk + 1):
    for J in range(0, marks - ownmk + 1):
      mk_rem = marks - ownmk - sigma
      if J == 0 and mk_rem != 0: continue
      if J > 0 and mk_rem < J: continue
      for sing in range(0, size):
        m = 1 + sigma + sing + J
        sz_rem = size - 1 - sigma - sing
        if sz_rem < 2 * J or (J == 0 and sz_rem != 0): continue
        tab = _ff_M_table(m, J, sigma)      # closed, any m
        if not tab: continue
        ownfree = sing + (0 if em else 1)
        lf = comb(size - marks, ownfree) * comb(marks - ownmk, sigma)
        if not em: lf *= (sing + 1)                # designate the entry
        if lf == 0: continue
        freerem = size - marks - ownfree
        fJ = 1
        for i in range(2, J + 1): fJ *= i
        # accumulate over ALL ordered tg keys before dividing by J!:
        # the J! orderings contribute equally per fv, but individual
        # terms need not be divisible (first seen at n = 8, s = 5)
        tmp = {}
        for (q, tg), cnt in tab.items():
          combs = _tt_children(sz_rem, mk_rem, J, depth, freerem, tg)
          if not combs: continue
          for h in _sc_hists(q, depth):
            ways = 1
            remq = q
            for x in h:
              ways *= comb(remq, x); remq -= x
            base = lf * cnt * ways
            if base == 0: continue
            for cf, cw in combs.items():
              fv = tuple(h[i] + cf[i] for i in range(depth))
              tmp[fv] = tmp.get(fv, 0) + base * cw
        for fv, v in tmp.items():
          w, r = divmod(v, fJ)
          assert r == 0
          out[fv] = out.get(fv, 0) + w
  st[key] = out
  return out

def count_labeled_s_cores(n, s):
  """Labeled s-cores on n vertices (strong, fixed roots 0..s-1 all valid,
  every clean block of the 0-decomposition a singleton), counted exactly
  by the TREE-OF-TOWERS grammar over the flat multi-marked level tables
  (see the section comment).  count_labeled_s_cores(n, 2) ==
  count_labeled_selfcores(n); the fully marked diagonal reproduces
  count_all_valid_flat_composition (SC_n(n) = V_all(n), e.g. SC_7(7) =
  32615491).  Any n: levels beyond the swept m <= 6 tables come from the
  CLOSED focus-forest tables (assembly-bounded)."""
  p = s - 1
  if p < 1 or n < s: raise ValueError((n, s))
  disk = _deg_disk()
  if (n, s) in disk:
    #the degree-refined table is on disk; its total is this count
    return sum(disk[(n, s)].values())
  # depth-0 stratum: the whole core is one flat level
  total = count_labeled_flat_p_marked_closed(n, p)
  freeavail = n - s
  for sigma in range(0, p + 1):
    for J in range(1, p + 1):
      mk_rem = p - sigma
      if mk_rem < J: continue
      for sing in range(0, n):
        m = 1 + sigma + sing + J
        sz_rem = n - 1 - sigma - sing
        if sz_rem < 2 * J: continue
        tab = _ff_R_table(m, J, sigma)
        if not tab: continue
        lf = comb(freeavail, sing) * comb(p, sigma)
        if lf == 0: continue
        freerem = freeavail - sing
        fJ = 1
        for i in range(2, J + 1): fJ *= i
        acc = 0                    # sum over ordered keys, THEN divide
        for ts, cnt in tab.items():
          tg = tuple((t, 0) for t in ts)           # root children never exit
          combs = _tt_children(sz_rem, mk_rem, J, 0, freerem, tg)
          for cf, cw in combs.items():
            acc += lf * cnt * cw
        w, r = divmod(acc, fJ)
        assert r == 0
        total += w
  return total

def _s_core_degrees(c, s):
  """Counter of inflatable-degree multisets over the labeled s-cores of
  size c by mask enumeration (c <= 5); s = 2 is _sc_core_degrees."""
  if s == 2: return _sc_core_degrees(c)
  st = _selfcore_state
  key = ("deg", c, s)
  if key not in st:
    p = s - 1
    marked = 0
    for x in range(1, p + 1): marked |= 1 << x
    tal = {}
    for mask in _iter_masks(c):
      rows = _rows(mask, c)
      if len(_mask_sccs(rows, c)) != 1: continue
      if not all(_mask_reducible(mask, c, x) for x in range(p + 1)):
        continue
      if core_collapse(mask, c, 0, marked)[1] != c: continue
      degs = tuple(sorted(core_inflatable_degrees(mask, c, 0, marked)))
      tal[degs] = tal.get(degs, 0) + 1
    st[key] = tal
  return st[key]

# Inflatable-degree multisets of the size-6 s-cores for s = 3..6 (fixed
# marks 1..s-1), tallied by the extended region-composition sweep
# (deg6_sweep_s, 2026-07-15, 4566 s: every 0-valid strong 6-vertex digraph
# materialized once, validity bits of all five non-root vertices, every
# all-valid marked subset core-collapsed; (graph, M)-pair tallies divided
# by C(5, s-1) classwise, all divisions exact).  Cross-checks from the same
# pass: R_s(6) for s = 1..6 reproduce the swept valid-header distribution
# moments exactly; the fixed-mark core totals 5306624, 3140415, 1685664,
# 904566, 500916 independently confirm count_labeled_s_cores(6, s); and
# the s = 2 tally reproduces _SC_DEGS6 verbatim.  The s = 6 table is the
# single empty-degree class (all five non-root vertices marked), whose
# fibers vanish at extra >= 1 -- R_6(7) is pure size-7 cores.
_SC_DEGS6_S = {
  3: {
    (): 4848, (1,): 34830, (1, 1): 75546, (1, 1, 1): 48651, (1, 1, 2): 195888,
    (1, 1, 3): 152892, (1, 1, 4): 66240, (1, 1, 5): 12240, (1, 2): 198354,
    (1, 2, 2): 239340, (1, 2, 3): 344820, (1, 2, 4): 140124, (1, 2, 5): 24480,
    (1, 3): 138444, (1, 3, 3): 120000, (1, 3, 4): 93564, (1, 3, 5): 15456,
    (1, 4): 52296, (1, 4, 4): 15504, (1, 4, 5): 3648, (1, 5): 8352,
    (2,): 45594, (2, 2): 120768, (2, 2, 2): 88068, (2, 2, 3): 174660,
    (2, 2, 4): 67452, (2, 2, 5): 11664, (2, 3): 160188, (2, 3, 3): 108972,
    (2, 3, 4): 78264, (2, 3, 5): 12960, (2, 4): 59952, (2, 4, 4): 11016,
    (2, 4, 5): 2592, (2, 5): 9792, (3,): 32196, (3, 3): 53316,
    (3, 3, 3): 20124, (3, 3, 4): 18576, (3, 3, 5): 3024, (3, 4): 40512,
    (3, 4, 4): 3672, (3, 4, 5): 864, (3, 5): 6528, (4,): 13176, (4, 4): 6936,
    (4, 5): 1632, (5,): 2400,
  },
  4: {
    (): 31558, (1,): 125166, (1, 1): 109152, (1, 2): 270684, (1, 3): 188012,
    (1, 4): 73572, (1, 5): 12448, (2,): 153294, (2, 2): 155262,
    (2, 3): 202520, (2, 4): 75842, (2, 5): 12288, (3,): 98446, (3, 3): 66794,
    (3, 4): 50934, (3, 5): 8192, (4,): 35244, (4, 4): 8704, (4, 5): 2048,
    (5,): 5504,
  },
  5: {
    (): 142171, (1,): 237235, (2,): 277272, (3,): 174832, (4,): 63056,
    (5,): 10000,
  },
  6: {
    (): 500916,
  },
}

def _tt_distribution(n):
  """N_j(n) by binomial-moment inversion from the closed R_s(n):
  N_j = sum_{s>=j} (-1)^(s-j) C(s,j) C(n,s) R_s(n), with B_0 = A003030(n).
  The inversion is fully determined; N_1 = 0 comes out of the numbers (a
  strong check: all n+1 moments conspire), as does N_n = V_all(n).  Any
  n, assembly-bounded: n = 8 verified 2026-07-15 (N_1(8) = 0 emerges
  from alternating sums of 16-digit moments; V_some(8) =
  220385638395840); n = 9 likewise (V_some(9) = 1103491661163503409).
  Values are recomputed from the moments; no frontier rows are embedded."""
  st = _tt_state
  key = ("dist", n)
  if key not in st:
    B = [_strong_labeled(n)] + [comb(n, s) *
                                count_labeled_strong_s_valid(n, s)
                                for s in range(1, n + 1)]
    dist = []
    for j in range(n + 1):
      Nj = sum((-1) ** (s - j) * comb(s, j) * B[s]
               for s in range(j, n + 1))
      assert Nj >= 0, (j, Nj)
      dist.append(Nj)
    assert dist[1] == 0, dist
    assert sum(dist) == B[0]
    st[key] = dist
  return list(st[key])

def count_labeled_strong_s_valid(n, s):
  """R_s(n) = strongly connected labeled digraphs on n vertices reducible
  from EVERY root of a fixed s-subset, assembled through the CORE
  REDUCTION fiber factorization over s-cores:

      R_s(n) = sum_{c=s}^{n} C(n-s, c-s)
               * sum_{s-cores of size c} core_fiber(degs, n - c).

  Every proper core-size stratum is contracted by the truncated
  fiber-polynomial tree-of-towers grammar, which retains only the e+1
  coefficients consumed by its e free labels instead of materializing full
  degree multisets; the size-n stratum is count_labeled_s_cores(n, s).
  Endpoints:
  R_1 = W (region recurrence), R_n = V_all (SESE species composition);
  R_2 uses the protected inverse-T2 mass recurrence; the self-core
  fiber grammar remains an independent reference implementation.
  Verified against the swept valid-header distribution moments at n <= 6
  for every s; at n = 7 and 8 the inverted distribution conspires
  (N_1 = 0, N_n = V_all, all N_j >= 0).  Any n, assembly-bounded."""
  if not 1 <= s <= n: raise ValueError((n, s))
  if s == 1: return count_labeled_reducible_strong(n)
  if s == n: return count_all_valid_flat_composition(n)
  if s == 2: return count_labeled_strong_two_valid(n)
  total = 0
  for c in range(s, n):
    # With one free label, core_fiber(degs, 1) is
    # W(2) * sum_d 3**d.  Carry that single power sum through the tower
    # grammar instead of materializing the exponentially larger table of
    # complete degree multisets.
    if n - c == 1:
      total += (comb(n - s, c - s)
                * count_labeled_s_core_fiber1_quotient(c, s))
      clear_ttd_fiber_caches()
      continue
    total += comb(n - s, c - s) * count_labeled_s_core_fiber(
        c, s, n - c)
    clear_ttd_fiber_caches()
  total += count_labeled_s_cores(n, s)
  return total

# -- the FOCUS-FOREST GRAMMAR: multi-marked flat counts CLOSED (2026-07-15) --
# THE FOCUS-ORBIT THEOREM (PROVED 2026-07-15 -- enum paper; the sweep remains
# as a regression check: machine-verified on EVERY flat strong digraph with
# k <= 6 and every vertex -- 22,973,127 (D, x) pairs over 4,599,093 graphs,
# ZERO mismatches): for flat strong D (entry 0) and any x != 0, let
# K_x = the dominance cone of x (x plus every vertex unreachable from 0
# without x).  Then x is a valid header of D if and only if all edges
# leaving K_x target a single vertex e_x AND (e_x = 0 or e_x is valid).
# Validity is thus LOCAL: the valid set is exactly the set of vertices whose
# focus orbit x -> e_x -> e_{e_x} -> ... reaches 0.  (Escapes of K_x always
# land in the 0-SCC of D - x: an escape into a dying vertex closes a cycle
# avoiding 0.)  Consequences, each machine-verified on all 99,026
# (D, valid mark set) instances k <= 5 with zero violations:
#   * the cones of the orbit closure ("tree nodes" = marks + portals) form a
#     LAMINAR family; cone interiors receive edges only from inside; nested
#     focused cones' outward escapes tie to the enclosing target;
#   * the per-level quotient (cone roots collapsed) is a DAG in which cone
#     nodes have OUT-DEGREE EXACTLY ONE (their focus target: a sibling root
#     or the level exit), frees are unconstrained fillers, and the exactness
#     of domination is "every node fed from the root avoiding each single
#     cone node"; unmarked tree nodes (portals) must be f-targeted;
#   * on the return-augmented tables, r is NEVER an f-target (F-strongness
#     kills the portal spot in general), r's owned feeders live at r's own
#     level (q), the enclosing chain of the r-spot is exit-tied, and at most
#     one child can shoot r (whence no multi-g keys in the swept tables).
# THE GRAMMAR: cone content = a level assembly (acyclic quotients with the
# conditions above, enumerated exactly per (c cones, ff frees) by
# _ff_asm_brute / ff_asm_kernel.c, cached in ff_asm_tables.json) composed
# recursively via _ff_levelG with label multinomials; the root escape bit
# is free unless the root has no other out-edge in F (F-strongness).
# VERIFIED: FL_p(k) closed == brute for all k <= 5, == the flat marked
# master grammar (p = 1) through k = 8, == the k = 7 C-sweep constants for
# p = 2..6, == the all-valid series F(k) at p = k-1; FN_j(k) by binomial
# inversion reproduces the swept _FN_FLAT distributions at k = 6, 7 with
# FN_0 = 0 emerging; the closed R/M level tables reproduce ALL 75 swept
# _TT_TABLES_RAW configurations KEY BY KEY.  The m <= 6 table ceiling and
# the k <= 7 flat-distribution ceiling are hereby removed: every count is
# an explicit finite recursion, bounded in practice only by the level
# assembly enumeration (the same complexity frontier as W_top).

_ff_state = {}

def _ff_asm_brute(c, ff, embits, rflag=0):
  """Definitional level-assembly enumeration (pure Python port of
  ff_asm_kernel.c): returns {(d, exitmask, rin, rdir): count}."""
  N = c + ff
  rslot = ff - 1 if rflag else -1
  pairs = [(u, v) for u in range(ff) for v in range(ff)
           if u != v and u != rslot]
  out = {}
  for fe in range(1 << len(pairs)):
    fadj = [0] * ff
    for b, (u, v) in enumerate(pairs):
      if fe >> b & 1: fadj[u] |= 1 << v
    alive = (1 << ff) - 1
    prog = True
    while alive and prog:
      prog = False
      for u in range(ff):
        if alive >> u & 1 and not fadj[u] & alive:
          alive &= ~(1 << u); prog = True
    if alive: continue
    ncf = ff - 1 if rflag else ff
    for cr in range(1 << (ncf * c)):
      full = [0] * N
      for u in range(ff):
        a = 0
        m = fadj[u]
        while m:
          v = (m & -m).bit_length() - 1
          m &= m - 1
          a |= 1 << (c + v)
        if u != rslot:
          a |= (cr >> (u * c)) & ((1 << c) - 1)
        full[c + u] = a
      fmapmax = c ** c if c else 1
      for fm in range(fmapmax):
        fc = fm
        ftgt = []
        exitmask = targeted = 0
        for i in range(c):
          o = fc % c; fc //= c
          if o == c - 1:
            ftgt.append(-1); exitmask |= 1 << i
          else:
            t = o + 1 if o >= i else o
            ftgt.append(t); targeted |= 1 << t
        alive = (1 << c) - 1
        prog = True
        while alive and prog:
          prog = False
          for i in range(c):
            if alive >> i & 1 and (ftgt[i] < 0 or
                                   not alive >> ftgt[i] & 1):
              alive &= ~(1 << i); prog = True
        if alive: continue
        if (~embits & ((1 << c) - 1)) & ~targeted: continue
        for i in range(c):
          full[i] = (1 << ftgt[i]) if ftgt[i] >= 0 else 0
        rbit = 1 << (c + rslot) if rslot >= 0 else 0
        freebits = rin = 0
        for u in range(ff):
          if u == rslot: continue
          if full[c + u] & ~rbit: freebits += 1
          if full[c + u] & rbit: rin += 1
        exf = 1 << freebits
        allmask = (1 << N) - 1
        for dr in range(1 << N):
          ok = True
          for av in range(-1, c):
            avm = 0 if av < 0 else 1 << av
            seen = dr & ~avm
            while True:
              nxt = seen
              m = seen
              while m:
                x = (m & -m).bit_length() - 1
                m &= m - 1
                nxt |= full[x] & ~avm
              if nxt == seen: break
              seen = nxt
            if (allmask & ~avm) & ~seen:
              ok = False; break
          if not ok: continue
          d = bin(dr).count("1")
          rdir = dr >> (c + rslot) & 1 if rslot >= 0 else 0
          key = (d, exitmask, rin, rdir)
          out[key] = out.get(key, 0) + exf
  return out

def _ff_asm(c, ff, embits, rflag=0):
  """Level-assembly table, from the shipped ff_asm_tables.json when
  available, else by the layered DP (_ffdp_solve; == the definitional
  enumeration _ff_asm_brute on all 367 brute-feasible shipped
  configurations, key-by-key; the width-7 tables are DP-only, validated
  by the n = 8 anchors)."""
  st = _ff_state
  if "asm" not in st:
    import json as _json, os as _os
    tabs = {}
    path = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)),
                         "ff_asm_tables.json")
    if _os.path.exists(path):
      with open(path) as fh:
        for kk, v in _json.load(fh).items():
          key = tuple(int(x) for x in kk.split(","))
          tabs[key] = {tuple(int(x) for x in k2.split(",")): int(v2)
                       for k2, v2 in v.items()}
    st["asm"] = tabs
  key = (c, ff, embits, rflag)
  if key not in st["asm"]:
    st["asm"][key] = {k: v for k, v in
                      _ffdp_solve(c, ff, embits, rflag).items() if v}
  return st["asm"][key]

def _ff_slot_types(smax, mor, chr_, har):
  for s in range(1, smax + 1):
    for mtot in range(0, min(s, mor) + 1):
      for ctot in range(0, min(s - mtot, chr_) + 1):
        for r_i in ((0, 1) if har else (0,)):
          if mtot + ctot + r_i > s: continue
          for em in ("m", "c", "f"):
            if em == "m" and mtot < 1: continue
            if em == "c" and ctot < 1: continue
            if em == "f" and s - mtot - ctot - r_i < 1: continue
            yield (s, mtot, ctot, em, r_i)

@lru_cache(None)
def _ff_mapped_slot(s, mtot, ctot, em, r_i):
  """Map a recursive slot once, in the reduced _ff_levelG coordinates.

  A child root keeps its return arc in its own g bit.  Any other slot
  root joins the non-root/non-child shooter marginal, hence q_i + rd_i.
  This is not an addition to a full return in-degree.
  """
  sub = _ff_levelG(s - 1, mtot - (em == "m"), ctot - (em == "c"), r_i)
  mapped = {}
  for (d_i, rd_i, tgs_i, q_i), w_i in sub.items():
    for bit in ((1,) if d_i - rd_i == 0 else (0, 1)):
      if em == "c":
        kk = (tgs_i + ((d_i - rd_i + bit, rd_i),), q_i)
      else:
        kk = (tgs_i, q_i + rd_i)
      mapped[kk] = mapped.get(kk, 0) + w_i
  return mapped

def _ff_levelG(k, mo, ch, har):
  """One level below a root: k subtree vertices, mo sigma-marks, ch
  degree-keyed children, har = return vertex at/below.  Returns
  {(d, rd, tgs, qbar): weight}.  d is the full root out-degree, rd
  its return arc bit, and tgs the multiset of (t, g) child keys, with
  t excluding the physical-return arc and g recording that arc.
  qbar counts return arcs from vertices other than the root and all
  children: full return in-degree = qbar + rd + sum(g).
  All marks and children are consumed by slots, not assembly fillers.
  """
  st = _ff_state
  mkey = ("lvl", k, mo, ch, har)
  if mkey in st: return st[mkey]
  res = {}
  if 0 <= mo + ch + har <= k and min(mo, ch) >= 0:
    for c in range(0, k + 1):
      acc = {}
      def rec(i, szr, mor, chr_, fr, harr, emb, exreq, slots, descs,
              wacc):
        if i == c:
          if mor or chr_ or szr - harr != fr: return
          mult = Counter(descs)
          permfac = math.factorial(c)
          for multiplicity in mult.values():
            permfac //= math.factorial(multiplicity)
          # The child-slot Cartesian product is independent of the level-
          # assembly key.  Form and quotient it once, rather than traversing
          # it anew for every key in (potentially very large) ``ktab``.
          slotprod = {((), 0): 1}
          for slot in slots:
            nxt = {}
            for (tgs, qa), wp in slotprod.items():
              for (tga, qa2), sw in slot.items():
                kk = (tuple(sorted(tgs + tga)), qa + qa2)
                nxt[kk] = nxt.get(kk, 0) + wp * sw
            slotprod = nxt
          ktab = _ff_asm(c, szr, emb, harr)
          for (dk, exm, rin, rdk), kcnt in ktab.items():
            if exm & exreq != exreq: continue
            if not harr and (rin or rdk): continue
            for (tgs, qa), wp in slotprod.items():
              key = (dk, rdk if harr else 0, tgs,
                     qa + (rin if harr else 0))
              acc[key] = acc.get(key, 0) + wacc * permfac * kcnt * wp
          return
        for (s, mtot, ctot, em, r_i) in _ff_slot_types(szr, mor, chr_,
                                                       harr):
          desc = (s, mtot, ctot, {"m": 0, "c": 1, "f": 2}[em], r_i)
          if descs and desc < descs[-1]: continue
          nftot = s - mtot - ctot - r_i
          if nftot > fr: continue
          lf = comb(mor, mtot) * comb(chr_, ctot) * comb(fr, nftot)
          lf *= {"m": mtot, "c": ctot, "f": nftot}[em]
          if lf == 0: continue
          mapped = _ff_mapped_slot(s, mtot, ctot, em, r_i)
          if not mapped: continue
          embit = 1 if em in ("m", "c") else 0
          rec(i + 1, szr - s, mor - mtot, chr_ - ctot, fr - nftot,
              harr - r_i, emb | (embit << i), exreq | (r_i << i),
              slots + [mapped], descs + (desc,), wacc * lf)
      rec(0, k, mo, ch, k - mo - ch - har, har, 0, 0, [], (), 1)
      fJ = 1
      for t in range(2, c + 1): fJ *= t
      for kk, v in acc.items():
        q, r = divmod(v, fJ)
        assert r == 0, (k, mo, ch, har, c, kk)
        res[kk] = res.get(kk, 0) + q
  st[mkey] = res
  return res

def _ff_levelG_full(k, mo, ch, har):
  """The same weights in full-degree manuscript-master coordinates.

  Keys are (d, rd, ((T, g), ...), Q), where T includes the return
  arc and Q is the full physical-return in-degree.  This explicit
  invertible projection leaves the underlying counting algorithm intact.
  """
  out = {}
  for (d, rd, tgs, qbar), weight in _ff_levelG(k, mo, ch, har).items():
    full_word = tuple(sorted((t + g, g) for t, g in tgs))
    key = (d, rd, full_word, qbar + rd + sum(g for _t, g in tgs))
    out[key] = out.get(key, 0) + weight
  return out


def _ff_ordered(acc, J):
  from itertools import permutations as _perms
  out = {}
  for ms, v in acc.items():
    pm = set(_perms(ms))
    q, r = divmod(v, len(pm))
    assert r == 0
    for p2 in pm:
      out[p2] = out.get(p2, 0) + q
  return out

def _ff_R_table(m, J, sig):
  """Closed root level table (== _TT_TABLES_RAW R entries), any m."""
  acc = {}
  for (d, rd, tgs, q), w in _ff_levelG(m - 1, sig, J, 0).items():
    ts = tuple(sorted(t for t, _g in tgs))
    acc[ts] = acc.get(ts, 0) + w
  return _ff_ordered(acc, J)

def _ff_M_table(m, J, sig):
  """Closed reduced tower table (== _TT_TABLES_RAW M), any m.

  Keys (qH, ((t_j, g_j), ...)) retain named child order.  Each t_j
  excludes the physical-return arc.  qH counts all non-child return
  shooters, including the entry, singleton marks and ordinary fillers.
  Thus full return in-degree = qH + sum(g_j).
  """
  acc = {}
  for (d, rd, tgs, q0), w in _ff_levelG(m, sig, J, 1).items():
    acc[(q0 + rd, tgs)] = acc.get((q0 + rd, tgs), 0) + w
  out = {}
  from itertools import permutations as _perms
  for (q, ms), v in acc.items():
    pm = set(_perms(ms))
    qq, r = divmod(v, len(pm))
    assert r == 0
    for p2 in pm:
      out[(q, p2)] = out.get((q, p2), 0) + qq
  return out

def _ff_M_full_table(m, J, sig):
  """Named full-degree coordinates for the same return-level weights.

  This is the full-key version used by the formal native evaluator;
  the paper's M retains non-return child degrees and full return Q.
  Named child positions must not be sorted during this conversion.
  """
  out = {}
  for (qH, word), weight in _ff_M_table(m, J, sig).items():
    full_word = tuple((t + g, g) for t, g in word)
    key = (qH + sum(g for _t, g in word), full_word)
    out[key] = out.get(key, 0) + weight
  return out


def count_labeled_flat_p_marked_closed(k, p):
  """FL_p(k) by the focus-forest grammar (any k, assembly-bounded)."""
  if p == 0: return count_labeled_flat_strong(k)
  return sum(_ff_levelG(k - 1, p, 0, 0).values())

# -- the LAYERED ASSEMBLY DP: level assemblies at ANY width (2026-07-15) ------
# The brute kernel enumerates 2^(ff(ff-1)) free-edge subsets, capping usable
# width at c + ff ~ 6.  The DP below removes the cap (width 7 = seconds):
#   * DOMINATOR REDUCTION (provable; gate: reproduces the brute kernel
#     key-by-key on every brute-feasible configuration -- the complete
#     367-config corpus of width <= 6; the 374 width-7 tables are DP-only
#     and validated by the independent n = 8 anchors): in a
#     DAG fed from the virtual root z (the direct set), "every node
#     reachable from z avoiding each single cone, and avoiding none" ==
#     "every node reachable AND no node's in-neighbourhood is exactly one
#     cone".  Proof: failing avoid-i coverage at v means cone i strictly
#     dominates v; on a DAG dom(v) = {v} u INTERSECT_{u->v} dom(u), and
#     inductively dom(u) n cones <= {u} for every clean node, so the
#     intersection acquires a cone exactly when pred(v) is that one cone.
#   * Every assembly DAG has a unique longest-path layering: each node's
#     in-edges come from strictly earlier layers, >= 1 from the immediately
#     previous layer.  The DP places layers; frees are tracked as
#     (zone, state) classes, the fixed f-map edges are forced, and the
#     per-picker constraints are resolved by a signed regime algebra
#     (U = pick any placed free / NP = old-zone only / NONE), which keeps
#     the per-free pick choices independent.  Acyclic f-maps are represented
#     by rooted-unlabeled trees after adjoining the exit; one DP is run per
#     tree shape and every labeling is recovered analytically from its four
#     invariant vertex classes.  embits then enters only through binomial
#     portal-subset counts.
#   * refined=True additionally tracks per-free (out-degree, shot-r) and
#     emits the final multiset -- escape resolved: forced +1 at non-r
#     out-degree 0 (F-strongness), else the x2 freedom splits into +0/+1.
#     This is the degree data the CORE-REDUCTION fibers consume.  Verified
#     against a refined definitional enumeration on all 71 configurations
#     with c + ff <= 4 plus spot width-5 configs, and by marginalization
#     to the plain tables on every config.

def _ffdp_comps(n, k):
  if k == 0:
    if n == 0: yield ()
    return
  if k == 1:
    yield (n,)
    return
  for f in range(n + 1):
    for rest in _ffdp_comps(n - f, k - 1):
      yield (f,) + rest

@lru_cache(None)
def _ffdp_comp_table(n, k):
  """Materialized weak compositions reused throughout the layer DP."""
  return tuple(_ffdp_comps(n, k))

@lru_cache(None)
def _ffdp_multinom(total, parts):
  w = 1
  r = total
  for p in parts:
    w *= comb(r, p)
    r -= p
  return w

@lru_cache(None)
def _ff_rooted_tree_shapes(n):
  """Canonical rooted-unlabeled trees on ``n`` vertices.

  A shape is the sorted tuple of its child shapes.  Adjoining the level exit
  to an acyclic focus map turns that map into exactly one such rooted tree.
  Enumerating shapes therefore replaces the former scan of all ``c**c``
  focus functions; all labelings of one shape are summed analytically below.
  """
  if n == 1: return ((),)
  smaller = []
  for sz in range(1, n):
    for shape in _ff_rooted_tree_shapes(sz):
      smaller.append((sz, shape))
  smaller.sort(key=lambda z: (z[0], z[1]))
  out = []
  def rec(rem, start, children):
    if rem == 0:
      out.append(tuple(children)); return
    for i in range(start, len(smaller)):
      sz, shape = smaller[i]
      if sz > rem: break
      rec(rem - sz, i, children + [shape])
  rec(n - 1, 0, [])
  return tuple(out)

@lru_cache(None)
def _ff_shape_aut(shape):
  """Order of the root-preserving automorphism group of ``shape``."""
  a = 1
  i = 0
  while i < len(shape):
    child = shape[i]
    j = i + 1
    while j < len(shape) and shape[j] == child: j += 1
    mult = j - i
    a *= _ff_shape_aut(child) ** mult * math.factorial(mult)
    i = j
  return a

@lru_cache(None)
def _ff_shape_focus_data(shape):
  """Representative focus map and invariant four-color class sizes.

  Nonroot tree vertices are classified by (child of the external root?,
  nonleaf/targeted?).  Both properties are invariant under rooted-tree
  automorphisms and are the only label data used after the layer DP.
  """
  parents, root_children, nonleaves = [], [], []
  def add(node, parent):
    idx = len(parents)
    parents.append(parent)
    root_children.append(parent == -1)
    nonleaves.append(bool(node))
    for child in node: add(child, idx)
  for child in shape: add(child, -1)
  cnt = [0, 0, 0, 0]
  for rc, nl in zip(root_children, nonleaves):
    cnt[(2 if rc else 0) + int(nl)] += 1
  return tuple(parents), tuple(cnt)

@lru_cache(None)
def _ff_masks_of_size(n, k):
  from itertools import combinations as _combs
  out = []
  for pos in _combs(range(n), k):
    m = 0
    for i in pos: m |= 1 << i
    out.append(m)
  return tuple(out)

@lru_cache(None)
def _ffdp_cone_regimes(n_plain, n_single, n_late):
  """Aggregate the signed cone regimes used by :meth:`_FFDP._expand`.

  A selected cone whose focus predecessor is already in the immediately
  previous layer contributes two unrestricted regimes (degree increment
  zero/one); when that predecessor is its only focus predecessor it also
  has the negative ``NONE`` correction.  A cone without such a predecessor
  contributes those same unrestricted regimes and two negative
  previous-layer-only regimes.  The recursive child state depends only on
  the *numbers* of unrestricted/previous-only pickers and on their total
  degree increment, not on which syntactic product term supplied them.
  Convolving the three tiny polynomials therefore replaces a
  ``3**n_single * 4**n_late`` Cartesian product by a polynomial-size table.
  """
  # key = (unrestricted pickers, previous-only pickers, degree increment)
  acc = {(0, 0, 0): 1}
  cells = (((1, 0, 0, 1), (1, 0, 1, 1)),
           ((1, 0, 0, 1), (1, 0, 1, 1), (0, 0, 0, -1)),
           ((1, 0, 0, 1), (1, 0, 1, 1),
            (0, 1, 0, -1), (0, 1, 1, -1)))
  for count, terms in zip((n_plain, n_single, n_late), cells):
    for _ in range(count):
      nxt = {}
      for (u, p, d), w in acc.items():
        for du, dp, dd, coeff in terms:
          key = (u + du, p + dp, d + dd)
          nxt[key] = nxt.get(key, 0) + w * coeff
      acc = {key: value for key, value in nxt.items() if value}
  return tuple((u, p, d, w) for (u, p, d), w in sorted(acc.items()))

class _FFDP:
  def __init__(self, c, ff, rflag, refined=False, stat_refined=False):
    self.c = c
    self.rflag = 1 if rflag else 0
    self.nf = ff - self.rflag                       # non-r frees
    if self.nf < 0: raise ValueError((c, ff, rflag))
    self.stat_refined = bool(stat_refined)
    self.refined = bool(refined or stat_refined)
    self._cls_memo = {}
    self._pair_memo = {}

  def _add_result(self, out, key, value, scale=1):
    """Accumulate a scalar or a weighted degree-statistic triple."""
    if self.stat_refined:
      mass, sum0, sum1 = value
      old = out.get(key, (0, 0, 0))
      out[key] = (old[0] + scale * mass,
                  old[1] + scale * sum0,
                  old[2] + scale * sum1)
    else:
      out[key] = out.get(key, 0) + scale * value

  def _dp(self, fpred):
    #fpred[j] = bitmask of cones whose f-target is j
    c, nf = self.c, self.nf
    allc = (1 << c) - 1
    memo = {}
    fresh = (0, False) if self.refined else 0

    def rec(prevc, oldc, prevf, oldf, unpl, rstat):
      key = (prevc, oldc, prevf, oldf, unpl, rstat)
      if key in memo: return memo[key]
      placedc = prevc | oldc
      if placedc == allc and unpl == 0 and rstat != 1:
        if not self.refined:
          nh = sum(m for st2, m in prevf if st2) + \
               sum(m for st2, m in oldf if st2)
          memo[key] = {((0, 0, 0), ()): 1 << nh}
          return memo[key]
        if self.stat_refined:
          mass = 1
          sum0 = sum1 = n0 = n1 = 0
          for (deg, shoots_return), m in list(prevf) + list(oldf):
            if deg == 0:
              cmass = 1
              csum = m * 3
            else:
              cmass = 1 << m
              csum = (m * (1 << (m - 1))
                      * (3 ** deg + 3 ** (deg + 1)))
            if shoots_return:
              sum1 = sum1 * cmass + mass * csum
              sum0 *= cmass
              n1 += m
            else:
              sum0 = sum0 * cmass + mass * csum
              sum1 *= cmass
              n0 += m
            mass *= cmass
          memo[key] = {((0, 0, 0), (n0, n1)):
                       (mass, sum0, sum1)}
          return memo[key]
        outs = {(): 1}
        for st2, m in list(prevf) + list(oldf):
          deg, rf = st2
          nxt = {}
          if deg == 0:
            for ms, ww in outs.items():
              k2 = tuple(sorted(ms + ((1, rf),) * m))
              nxt[k2] = nxt.get(k2, 0) + ww
          else:
            for a in range(m + 1):      # a of the m take the escape edge
              wv = comb(m, a)
              add = ((deg + 1, rf),) * a + ((deg, rf),) * (m - a)
              for ms, ww in outs.items():
                k2 = tuple(sorted(ms + add))
                nxt[k2] = nxt.get(k2, 0) + ww * wv
          outs = nxt
        memo[key] = {((0, 0, 0), ms): ww for ms, ww in outs.items()}
        return memo[key]
      res = {}
      first = (placedc == 0 and not prevf and not oldf and rstat != 2)
      unplc = allc & ~placedc
      cands = [j for j in range(c) if (unplc >> j & 1)
               and not (fpred[j] & ~placedc)]
      # with no previous-layer frees, only cones with an f-pred in the
      # previous layer can satisfy the >=1-prev rule (the signed terms of
      # new frees / r cancel exactly)
      noprevf = (not first) and not prevf
      if noprevf:
        cands = [j for j in cands if fpred[j] & prevc]
      kfmax = 0 if noprevf else unpl
      for scbits in range(1 << len(cands)):
        S = [cands[i] for i in range(len(cands)) if scbits >> i & 1]
        for kf in range(kfmax + 1):
          for pr in ((0, 1) if rstat == 1 and not noprevf else (0,)):
            if not S and kf == 0 and not pr: continue
            if first:
              # every layer-1 node: in-set = {z}, dir forced
              if any(fpred[j] for j in S): continue
              dd = len(S) + kf + pr
              npf = ((fresh, kf),) if kf else ()
              sub = rec(self._m(S), placedc, npf, (), unpl - kf,
                        2 if pr else rstat)
              lf = comb(unpl, kf)
              for (dk, ms), wv in sub.items():
                k2 = ((dk[0] + dd, dk[1], dk[2] | (1 if pr else 0)), ms)
                self._add_result(res, k2, wv, lf)
              continue
            self._expand(res, rec, fpred, prevc, oldc, prevf, oldf,
                         unpl, rstat, S, kf, pr)
      memo[key] = res
      return res

    return rec(0, 0, (), (), nf, 1 if self.rflag else 0)

  @staticmethod
  def _m(S):
    m = 0
    for j in S: m |= 1 << j
    return m

  def _expand(self, res, rec, fpred, prevc, oldc, prevf, oldf,
              unpl, rstat, S, kf, pr):
    placedc = prevc | oldc
    lf0 = comb(unpl, kf)
    smask = self._m(S)
    fresh = (0, False) if self.refined else 0
    prevf2 = ((fresh, kf),) if kf else ()
    next_rstat = 2 if (pr or rstat == 2) else rstat
    n_plain = n_single = n_late = 0
    for j in S:
      fp = fpred[j]
      if fp & prevc:
        if _bit_count(fp) == 1:
          n_single += 1                 # negative NONE correction
        else:
          n_plain += 1
      else:
        n_late += 1                     # negative previous-only correction
    r_terms = [(1, 'U', 0), (1, 'U', 1), (-1, 'P', 0), (-1, 'P', 1)] \
        if pr else [(1, '-', 0)]
    # Many signed-regime/composition choices collapse to the same recursive
    # state and the same output increments.  Summing those coefficients
    # before touching the (often large) child table is crucial: the former
    # loop iterated that child table once for every syntactic derivation,
    # even though ``rec`` had already memoized it.  This is an exact local
    # quotient, not a pruning rule.
    transitions = {}
    for tU, tNP, dd0, sgn0 in _ffdp_cone_regimes(
        n_plain, n_single, n_late):
      for cell in _ffdp_comp_table(kf, 4):         # free pickers U0/U1/P0/P1
        nU0, nU1, nP0, nP1 = cell
        sgn1 = sgn0 * ((-1) ** (nP0 + nP1))
        wf = _ffdp_multinom(kf, cell)
        tU1 = tU + nU0 + nU1
        tNP1 = tNP + nP0 + nP1
        dd1 = dd0 + nU1 + nP1
        for sgr, rgr, drr in r_terms:
          sgn = sgn1 * sgr
          relig_prev = (rgr == 'U')
          relig_old = (rgr in ('U', 'P'))
          for w23, oldf2, rinadd in self._both_cls(
              prevf, oldf, tU1, tNP1, relig_prev, relig_old):
            w = sgn * lf0 * wf * w23
            if w == 0: continue
            dd = dd1 + drr if pr else dd1
            tk = (oldf2, rinadd, dd, drr if pr else 0)
            transitions[tk] = transitions.get(tk, 0) + w
    for (oldf2, rinadd, dd, rdadd), w in transitions.items():
      if w == 0: continue
      sub = rec(smask, placedc, prevf2, oldf2, unpl - kf, next_rstat)
      for (dk, ms), wv in sub.items():
        k2 = ((dk[0] + dd, dk[1] + rinadd, dk[2] | rdadd), ms)
        self._add_result(res, k2, wv, w)

  def _both_cls(self, prevf, oldf, tU, tNP, relig_prev, relig_old):
    """Memoized joint transition of the two placed-free populations.

    `_expand` formerly rebuilt this Cartesian product, class merge, and sort
    millions of times.  Its inputs completely determine the result, so sum
    equal `(new classes, r-increment)` outcomes once and reuse them across
    every rooted-tree shape handled by this engine.
    """
    ck = (prevf, oldf, tU, tNP, bool(relig_prev), bool(relig_old))
    if ck in self._pair_memo: return self._pair_memo[ck]
    acc = {}
    for w2, newprev, rin2 in self._cls(prevf, tU, relig_prev):
      for w3, newold, rin3 in self._cls(oldf, tU + tNP, relig_old):
        merged = {}
        for st2, m in newprev + newold:
          merged[st2] = merged.get(st2, 0) + m
        kk = (tuple(sorted(merged.items())), rin2 + rin3)
        acc[kk] = acc.get(kk, 0) + w2 * w3
    out = tuple((w, classes, rin) for (classes, rin), w in acc.items() if w)
    self._pair_memo[ck] = out
    return out

  def _cls(self, classes, t, relig):
    #update the placed-free classes given t eligible non-r pickers and r
    #eligibility; yields (weight, new class list, rin_added)
    ck = (classes, t, bool(relig))
    if ck in self._cls_memo: return self._cls_memo[ck]
    outs = [(1, [], 0)]
    for st2, m in classes:
      cells = []
      if not self.refined:
        h = st2
        bs = (0, 1) if relig else (0,)
        for b in bs:
          if h == 0:
            cells.append((1, 0, b))
            if t: cells.append(((1 << t) - 1, 1, b))
          else:
            cells.append((1 << t, 1, b))
      else:
        deg, rf = st2
        bs = (0,) if rf else ((0, 1) if relig else (0,))
        for b in bs:
          for j in range(t + 1):
            cells.append((comb(t, j), (deg + j, rf or bool(b)), b))
      nxt = []
      for cnt in _ffdp_comp_table(m, len(cells)):
        w = _ffdp_multinom(m, cnt)
        radd = 0
        newcl = {}
        for (cw, nst, b), k in zip(cells, cnt):
          if k == 0: continue
          w *= cw ** k
          radd += b * k
          newcl[nst] = newcl.get(nst, 0) + k
        for w0, cl0, r0 in outs:
          nxt.append((w0 * w, cl0 + list(newcl.items()), r0 + radd))
      outs = nxt
    self._cls_memo[ck] = outs
    return outs

  def buckets(self):
    """Legacy labeled-map bucket construction, retained as an oracle.

    Production calls use the rooted-tree orbit compression in
    _ffdp_shape_groups/_ffdp_solve.  Keeping this implementation makes the
    new summation independently checkable at small widths.
    """
    from itertools import product as _prod, permutations as _perms
    c = self.c
    if c == 0:
      tab = self._dp(())
      out = {}
      for ((d, rin, rd), ms), w in tab.items():
        out[(d, rin, rd, ms)] = out.get((d, rin, rd, ms), 0) + w
      return {(0, 0): out}
    group = list(_perms(range(c)))
    done = {}
    bkt = {}
    for fm in _prod(range(c), repeat=c):
      ftgt = tuple((-1 if o == c - 1 else (o + 1 if o >= i else o))
                   for i, o in enumerate(fm))
      targeted = 0
      exitmask = 0
      for i, tg in enumerate(ftgt):
        if tg < 0: exitmask |= 1 << i
        else: targeted |= 1 << tg
      if ftgt not in done:
        fpred = [0] * c
        for i, tg in enumerate(ftgt):
          if tg >= 0: fpred[tg] |= 1 << i
        tab = self._dp(tuple(fpred))
        for p in group:
          ft2 = [0] * c
          for i, tg in enumerate(ftgt):
            ft2[p[i]] = -1 if tg < 0 else p[tg]
          done[tuple(ft2)] = tab
      cell = bkt.setdefault((exitmask, targeted), {})
      for ((d, rin, rd), ms), w in done[ftgt].items():
        cell[(d, rin, rd, ms)] = cell.get((d, rin, rd, ms), 0) + w
    return bkt

def _ffdp_shape_groups(c, ff, rflag=0, refined=False,
                       stat_refined=False):
  """Layer-DP tables summed over rooted-tree shapes by four-color profile.

  For a rooted shape, every labeling has the same layer-DP table.  If
  n_ab vertices have attributes a=(child of exit) and b=(targeted/nonleaf),
  then each fixed pair of corresponding label subsets has

      prod_ab n_ab! / |Aut(shape)|

  labelings.  Grouping shapes with the same four counts leaves only the
  inexpensive subset arithmetic in _ffdp_solve and avoids both the c**c
  function scan and the former dictionary of every relabeled focus map.
  """
  st = _ff_state
  key = ("dpshapes", c, ff, rflag, bool(refined), bool(stat_refined))
  if key in st: return st[key]
  eng = _FFDP(c, ff, rflag, refined, stat_refined)
  groups = {}
  if c == 0:
    groups[(0, 0, 0, 0)] = (
        _ffdp_stat_tree(0, ff, rflag, ()) if stat_refined else eng._dp(()))
  else:
    nlabel = 0
    for shape in _ff_rooted_tree_shapes(c + 1):
      ftgt, counts = _ff_shape_focus_data(shape)
      fpred = [0] * c
      for i, tg in enumerate(ftgt):
        if tg >= 0: fpred[tg] |= 1 << i
      tab = (_ffdp_stat_tree(c, ff, rflag, tuple(fpred))
             if stat_refined else eng._dp(tuple(fpred)))
      n00, n01, n10, n11 = counts
      mul, rem = divmod(math.factorial(n00) * math.factorial(n01) *
                        math.factorial(n10) * math.factorial(n11),
                        _ff_shape_aut(shape))
      assert rem == 0, (shape, counts)
      nlabel += math.factorial(c) // _ff_shape_aut(shape)
      dst = groups.setdefault(counts, {})
      for k, v in tab.items():
        if stat_refined:
          old = dst.get(k, (0, 0, 0))
          dst[k] = tuple(old[i] + mul * v[i] for i in range(3))
        else:
          dst[k] = dst.get(k, 0) + mul * v
    assert nlabel == (c + 1) ** (c - 1), (c, nlabel)
  st[key] = groups
  return groups

# Four sufficient-statistic classes used by the no-cone forward DP:
#   0 = ordinary, degree zero; 1 = ordinary, positive degree;
#   2 = shoots return, degree zero; 3 = shoots return, positive degree.
# Future layers act symmetrically on every object in a class.  Their exact
# action on both total mass and sum(3**degree) is therefore linear, so no
# positive degree partition is needed in the dynamic-programming state.

@lru_cache(None)
def _ffdp_stat_category_transitions(category, multiplicity, targets,
                                    return_eligible):
  """One homogeneous class transition.

  Returns ``(out_counts, return_edges, mass_factor, power_row)``.  The row
  maps the aggregate input power sum of this class to the four output
  classes, already summed over every labeled allocation and edge choice.
  """
  if multiplicity == 0:
    return (((0, 0, 0, 0), 0, 1, (0, 0, 0, 0)),)
  shoots_return = category >= 2
  is_zero = category % 2 == 0
  if is_zero:
    edge_cells = [(True, 1, 1)]
    if targets:
      edge_cells.append((False, (1 << targets) - 1,
                         4 ** targets - 1))
  else:
    edge_cells = [(False, 1 << targets, 4 ** targets)]
  return_bits = ((0, 1) if return_eligible and not shoots_return else (0,))
  cells = []
  for remains_zero, choice_mass, power_multiplier in edge_cells:
    for return_bit in return_bits:
      out_return = shoots_return or bool(return_bit)
      out_category = (2 if out_return else 0) + (0 if remains_zero else 1)
      cells.append((out_category, return_bit,
                    choice_mass, power_multiplier))
  out = {}
  for counts in _ffdp_comp_table(multiplicity, len(cells)):
    multinomial = _ffdp_multinom(multiplicity, counts)
    mass_factor = multinomial
    out_counts = [0, 0, 0, 0]
    return_edges = 0
    for count, (out_category, return_bit, choice_mass, _power) in \
        zip(counts, cells):
      if count:
        mass_factor *= choice_mass ** count
        out_counts[out_category] += count
        return_edges += return_bit * count
    power_row = [0, 0, 0, 0]
    for chosen, (out_category, _return_bit, choice_mass,
                 power_multiplier) in enumerate(cells):
      if counts[chosen] == 0:
        continue
      reduced = list(counts)
      reduced[chosen] -= 1
      coefficient = _ffdp_multinom(multiplicity - 1, tuple(reduced))
      coefficient *= power_multiplier
      for count, (_oc, _rb, other_mass, _op) in zip(reduced, cells):
        if count:
          coefficient *= other_mass ** count
      power_row[out_category] += coefficient
    key = (tuple(out_counts), return_edges)
    old_mass, old_row = out.get(key, (0, (0, 0, 0, 0)))
    out[key] = (old_mass + mass_factor,
                tuple(old_row[i] + power_row[i] for i in range(4)))
  return tuple((counts, return_edges, mass, row)
               for (counts, return_edges), (mass, row) in out.items())

@lru_cache(None)
def _ffdp_stat_population_transitions(counts, targets, return_eligible):
  """Transition four sufficient-statistic classes simultaneously."""
  # Matrix rows correspond to input classes, columns to output classes.
  states = {((0, 0, 0, 0), 0):
            (1, ((0, 0, 0, 0),) * 4)}
  for category, multiplicity in enumerate(counts):
    nxt = {}
    for (prior_counts, prior_return), (prior_mass, prior_matrix) in \
        states.items():
      for added_counts, added_return, added_mass, added_row in \
          _ffdp_stat_category_transitions(
              category, multiplicity, targets, return_eligible):
        key = (tuple(prior_counts[i] + added_counts[i]
                     for i in range(4)),
               prior_return + added_return)
        mass = prior_mass * added_mass
        matrix = [tuple(added_mass * x for x in row)
                  for row in prior_matrix]
        matrix[category] = tuple(prior_mass * x for x in added_row)
        old_mass, old_matrix = nxt.get(
            key, (0, ((0, 0, 0, 0),) * 4))
        nxt[key] = (
            old_mass + mass,
            tuple(tuple(old_matrix[i][j] + matrix[i][j]
                        for j in range(4)) for i in range(4)))
    states = nxt
  return tuple((out_counts, return_edges, mass, matrix)
               for (out_counts, return_edges), (mass, matrix)
               in states.items())

def _ffdp_stat_apply(sums, matrix):
  """Apply the fixed four-class transition matrix without Python iterators."""
  s0, s1, s2, s3 = sums
  m0, m1, m2, m3 = matrix
  return (s0 * m0[0] + s1 * m1[0] + s2 * m2[0] + s3 * m3[0],
          s0 * m0[1] + s1 * m1[1] + s2 * m2[1] + s3 * m3[1],
          s0 * m0[2] + s1 * m1[2] + s2 * m2[2] + s3 * m3[2],
          s0 * m0[3] + s1 * m1[3] + s2 * m2[3] + s3 * m3[3])

def _ffdp_stat_state_add(out, key, value, scale=1):
  mass, prev_sums, old_sums = value
  old_mass, old_prev, old_old = out.get(
      key, (0, (0, 0, 0, 0), (0, 0, 0, 0)))
  p0, p1, p2, p3 = prev_sums
  q0, q1, q2, q3 = old_sums
  op0, op1, op2, op3 = old_prev
  oq0, oq1, oq2, oq3 = old_old
  merged = (
      old_mass + scale * mass,
      (op0 + scale * p0, op1 + scale * p1,
       op2 + scale * p2, op3 + scale * p3),
      (oq0 + scale * q0, oq1 + scale * q1,
       oq2 + scale * q2, oq3 + scale * q3))
  if (merged[0] or merged[1][0] or merged[1][1] or merged[1][2]
      or merged[1][3] or merged[2][0] or merged[2][1]
      or merged[2][2] or merged[2][3]):
    out[key] = merged
  elif key in out:
    del out[key]

@lru_cache(None)
def _ffdp_stat_tree(c, ff, rflag, fpred):
  """Exact sufficient-statistic DP for one fixed focus-tree shape.

  The legacy refined DP keys states by the complete partition of every
  positive degree.  Here positive degrees are quotiented during every
  transition; zero degree remains explicit only because its terminal escape
  edge is mandatory rather than optional.  Cone placement remains exact.
  """
  rflag = 1 if rflag else 0
  nf = ff - rflag
  if nf < 0 or len(fpred) != c:
    raise ValueError((c, ff, rflag, fpred))
  allc = (1 << c) - 1
  zero_counts = (0, 0, 0, 0)
  # key = (previous/old cones, previous/old free classes, unplaced frees,
  #        return status, accumulated d/rin/rd)
  start_key = (0, 0, zero_counts, zero_counts,
               nf, 1 if rflag else 0, 0, 0, 0)
  layers = [dict() for _ in range(c + ff + 1)]
  layers[0][start_key] = (1, zero_counts, zero_counts)
  result = {}
  for placed, states in enumerate(layers):
    for key, value in states.items():
      (prevc, oldc, prev_counts, old_counts,
       unplaced, rstat, d, rin, rd) = key
      mass, prev_sums, old_sums = value
      placedc = prevc | oldc
      if placedc == allc and unplaced == 0 and rstat != 1:
        counts = tuple(prev_counts[i] + old_counts[i]
                       for i in range(4))
        sums = tuple(prev_sums[i] + old_sums[i] for i in range(4))
        positive = counts[1] + counts[3]
        escape_mass = 1 << positive
        positive_sum_factor = 0 if positive == 0 else 4 << (positive - 1)
        final_mass = mass * escape_mass
        final_sum0 = (3 * sums[0] * escape_mass
                      + sums[1] * positive_sum_factor)
        final_sum1 = (3 * sums[2] * escape_mass
                      + sums[3] * positive_sum_factor)
        out_key = ((d, rin, rd),
                   (counts[0] + counts[1], counts[2] + counts[3]))
        _f1qs_add(result, out_key,
                   (final_mass, final_sum0, final_sum1))
        continue

      first = (placedc == 0 and not any(prev_counts)
               and not any(old_counts) and rstat != 2)
      unplaced_cones = allc & ~placedc
      candidates = [j for j in range(c)
                    if (unplaced_cones >> j & 1)
                    and not (fpred[j] & ~placedc)]
      no_previous_free = (not first) and not any(prev_counts)
      if no_previous_free:
        candidates = [j for j in candidates if fpred[j] & prevc]
      kfmax = 0 if no_previous_free else unplaced
      for subset_bits in range(1 << len(candidates)):
        selected = [candidates[i] for i in range(len(candidates))
                    if subset_bits >> i & 1]
        selected_mask = _FFDP._m(selected)
        for kf in range(kfmax + 1):
          for pr in ((0, 1) if rstat == 1 and not no_previous_free
                     else (0,)):
            if not selected and kf == 0 and not pr:
              continue
            if first:
              if any(fpred[j] for j in selected):
                continue
              weight = comb(unplaced, kf)
              new_mass = mass * weight
              new_prev_counts = (kf, 0, 0, 0)
              new_prev_sums = (new_mass * kf, 0, 0, 0)
              increment = len(selected) + kf + pr
              next_key = (
                  selected_mask, placedc, new_prev_counts, zero_counts,
                  unplaced - kf, 2 if pr else rstat,
                  d + increment, rin, rd | (1 if pr else 0))
              _ffdp_stat_state_add(
                  layers[placed + increment], next_key,
                  (new_mass, new_prev_sums, zero_counts))
              continue

            lf0 = comb(unplaced, kf)
            next_rstat = 2 if (pr or rstat == 2) else rstat
            n_plain = n_single = n_late = 0
            for j in selected:
              predecessors = fpred[j]
              if predecessors & prevc:
                if _bit_count(predecessors) == 1:
                  n_single += 1
                else:
                  n_plain += 1
              else:
                n_late += 1
            r_terms = ([(1, 'U', 0), (1, 'U', 1),
                        (-1, 'P', 0), (-1, 'P', 1)]
                       if pr else [(1, '-', 0)])
            for tU, tNP, dd0, sign0 in _ffdp_cone_regimes(
                n_plain, n_single, n_late):
              for cell in _ffdp_comp_table(kf, 4):
                nU0, nU1, nP0, nP1 = cell
                sign1 = sign0 * ((-1) ** (nP0 + nP1))
                picker_weight = _ffdp_multinom(kf, cell)
                eligible_u = tU + nU0 + nU1
                eligible_np = tNP + nP0 + nP1
                dd1 = dd0 + nU1 + nP1
                for sign_r, regime_r, dr in r_terms:
                  scale = sign1 * sign_r * lf0 * picker_weight
                  if scale == 0:
                    continue
                  religious_prev = (regime_r == 'U')
                  religious_old = (regime_r in ('U', 'P'))
                  prev_transitions = _ffdp_stat_population_transitions(
                      prev_counts, eligible_u, religious_prev)
                  old_transitions = _ffdp_stat_population_transitions(
                      old_counts, eligible_u + eligible_np, religious_old)
                  old_rows = tuple(
                      (oc, orin, omult,
                       _ffdp_stat_apply(old_sums, omatrix))
                      for oc, orin, omult, omatrix in old_transitions)
                  for pc, prin, pmult, pmatrix in prev_transitions:
                    transformed_prev = _ffdp_stat_apply(prev_sums, pmatrix)
                    for oc, orin, omult, transformed_old in old_rows:
                      new_mass = mass * pmult * omult
                      merged_counts = (pc[0] + oc[0], pc[1] + oc[1],
                                       pc[2] + oc[2], pc[3] + oc[3])
                      merged_sums = (
                          transformed_prev[0] * omult
                          + transformed_old[0] * pmult,
                          transformed_prev[1] * omult
                          + transformed_old[1] * pmult,
                          transformed_prev[2] * omult
                          + transformed_old[2] * pmult,
                          transformed_prev[3] * omult
                          + transformed_old[3] * pmult)
                      fresh_counts = (kf, 0, 0, 0)
                      fresh_sums = (new_mass * kf, 0, 0, 0)
                      increment = len(selected) + kf + pr
                      next_key = (
                          selected_mask, placedc, fresh_counts, merged_counts,
                          unplaced - kf, next_rstat,
                          d + dd1 + (dr if pr else 0),
                          rin + prin + orin, rd | (dr if pr else 0))
                      _ffdp_stat_state_add(
                          layers[placed + increment], next_key,
                          (new_mass, fresh_sums, merged_sums), scale)
  return result

@lru_cache(None)
def _ffdp_solve_stat_c0(ff, rflag):
  """Flattened zero-cone compatibility wrapper for direct callers."""
  out = {}
  for ((d, rin, rd), (n0, n1)), stat in _ffdp_stat_tree(
      0, ff, rflag, ()).items():
    _f1qs_add(out, (d, 0, rin, rd, n0, n1), stat)
  return out

def _ffdp_solve(c, ff, embits, rflag=0, refined=False,
                stat_refined=False):
  """Level-assembly table by orbit-compressed rooted-tree/layer DP.

  Acyclic focus maps become rooted trees after adjoining the external exit.
  The layer DP is run once per unlabeled rooted-tree shape, while all labeled
  realizations compatible with ``embits`` are summed by four category sizes.
  This is value-equivalent to _FFDP.buckets (retained as the small-width
  oracle), but removes its c**c map scan and its relabeling dictionary.
  """
  st = _ff_state
  if refined and stat_refined:
    raise ValueError("choose exact-multiset or sufficient-statistic refinement")
  if stat_refined and c == 0:
    if embits:
      raise ValueError((c, embits))
    return dict(_ffdp_solve_stat_c0(ff, rflag))
  sk = ("dptree", c, ff, embits, rflag, bool(refined),
        bool(stat_refined))
  if sk in st: return dict(st[sk])
  allc = (1 << c) - 1
  portals = ~embits & allc
  out = {}
  for counts, cell in _ffdp_shape_groups(
      c, ff, rflag, refined, stat_refined).items():
    n00, n01, n10, n11 = counts
    nexit = n10 + n11
    for exm in _ff_masks_of_size(c, nexit):
      pin = _bit_count(portals & exm)
      pout = _bit_count(portals & ~exm & allc)
      cin, cout = n11 - pin, n01 - pout
      if not (0 <= cin <= nexit - pin and
              0 <= cout <= c - nexit - pout):
        continue
      mult = comb(nexit - pin, cin) * comb(c - nexit - pout, cout)
      if mult == 0: continue
      for ((d, rin, rd), ms), w in cell.items():
        if stat_refined:
          n0, n1 = ms
          k = (d, exm, rin, rd, n0, n1)
          old = out.get(k, (0, 0, 0))
          out[k] = tuple(old[i] + mult * w[i] for i in range(3))
        else:
          k = ((d, exm, rin, rd) if not refined else
               (d, exm, rin, rd, ms))
          out[k] = out.get(k, 0) + mult * w
  st[sk] = out
  return dict(out)

# -- the DEGREE-REFINED focus-forest grammar (fiber data, 2026-07-15) ---------
# The CORE-REDUCTION fibers need, per s-core, the multiset of out-degrees
# of its inflatable positions (singleton clean blocks).  Those positions
# are exactly the FREES of the grammar: level fillers and portal roots at
# every focus depth; sigma-marks, children and block entries are never
# inflatable.  A free's degree decomposes as (in-level out-degree incl.
# its escape edge) + (exit edges added by the coverage lifts).  The level
# tables below carry the multiset fmul of (in-level degree, shoots-r) per
# free -- shoots-r marks the block EXITERS, whose actual exit edges are
# resolved later by the (1+x)^v lift polynomials -- while q splits into
# the HARD shooters (entry / sigma-marks) that need no degree tracking.
# Verified: refined brute re-enumeration of all 37 level tables with
# m <= 4, marginals == all 75 swept _TT_TABLES_RAW configurations.

def _ffd_disk():
  """Persistent refined-assembly tables (ffd_asm_tables.json, next to the
  module; written by the sweep drivers, only read here)."""
  st = _ff_state
  if "dasmdisk" not in st:
    import json as _json, os as _os, ast as _ast
    tabs = {}
    path = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)),
                         "ffd_asm_tables.json")
    if _os.path.exists(path):
      with open(path) as fh:
        for kk, v in _json.load(fh).items():
          key = tuple(int(x) for x in kk.split(","))
          tabs[key] = {_ast.literal_eval(k2): int(v2)
                       for k2, v2 in v.items()}
    st["dasmdisk"] = tabs
  return st["dasmdisk"]

def _ffd_disk_get(key):
  """Load one refined-assembly table without expanding the 396 MB JSON.

  ``build_ffd_index.py`` converts the archival JSON into a read-only SQLite
  index whose values are independently zlib-compressed marshal objects.  A
  moment worker normally touches only a small fraction of the configurations,
  so querying on demand avoids several gigabytes of Python dictionaries per
  worker.  The canonical JSON remains the portable fallback and source of
  truth.
  """
  st = _ff_state
  ck = ("dasmdisk-one",) + tuple(key)
  if ck in st: return st[ck]
  import ast as _ast, json as _json, os as _os
  path = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)),
                       "ffd_asm_tables.sqlite3")
  tab = None
  if _os.path.exists(path):
    import marshal as _marshal, sqlite3 as _sqlite3, zlib as _zlib
    conn = st.get("dasmdisk-conn")
    if conn is None:
      conn = _sqlite3.connect("file:%s?mode=ro" % path, uri=True)
      st["dasmdisk-conn"] = conn
      fmtrow = conn.execute(
          "SELECT value FROM metadata WHERE name='format'").fetchone()
      st["dasmdisk-format"] = fmtrow[0] if fmtrow else ""
    row = conn.execute(
        "SELECT payload FROM tables WHERE c=? AND ff=? AND embits=? "
        "AND rflag=?", tuple(key)).fetchone()
    if row is not None:
      payload = _zlib.decompress(row[0])
      if st.get("dasmdisk-format") == "zlib-compressed-marshal-v1":
        tab = _marshal.loads(payload)
      else:                         # v1 index / portable JSON fallback
        raw = _json.loads(payload.decode("utf-8"))
        tab = {_ast.literal_eval(k2): int(v2) for k2, v2 in raw.items()}
  # The index contains every table in the archival JSON.  An indexed miss
  # means this configuration was not archived; the caller must construct it
  # from the exact recurrence.  Loading all 396 MB of JSON on that miss only
  # wastes memory and can make a tiny new table look intractable.
  if tab is None and not _os.path.exists(path):
    tab = _ffd_disk().get(tuple(key))
  st[ck] = tab
  return tab

def _ffd_asm(c, ff, embits, rflag=0):
  st = _ff_state
  key = ("dasm", c, ff, embits, rflag)
  if key not in st:
    disk = _ffd_disk_get((c, ff, embits, rflag))
    if disk is not None:
      st[key] = disk
    else:
      st[key] = {k: v for k, v in
                 _ffdp_solve(c, ff, embits, rflag, refined=True).items()
                 if v}
  return st[key]

@lru_cache(None)
def _ffd_mapped_slot(s, mtot, ctot, em, r_i):
  """Refined recursive slot summary, mapped once per structural type."""
  sub = _ffd_levelG(s - 1, mtot - (em == "m"), ctot - (em == "c"), r_i)
  mapped = {}
  for (d_i, rd_i, tgs_i, qh_i, fm_i), w_i in sub.items():
    for bit in ((1,) if d_i - rd_i == 0 else (0, 1)):
      t_i = d_i - rd_i + bit
      if em == "c":
        kk = (tgs_i + ((t_i, rd_i),), qh_i, fm_i)
      elif em == "m":
        kk = (tgs_i, qh_i + rd_i, fm_i)
      else:                     # portal root: inflatable
        kk = (tgs_i, qh_i,
              tuple(sorted(fm_i + ((t_i, bool(rd_i)),))))
      mapped[kk] = mapped.get(kk, 0) + w_i
  return mapped

def _ffd_levelG(k, mo, ch, har):
  """Degree-refined _ff_levelG: {(d, rd, tgs, qh, fmul): weight} with
  qh = hard r-shooters and fmul = sorted multiset of (outdeg, shot_r)
  over every inflatable position (fillers and portal roots)."""
  st = _ff_state
  mkey = ("dlvl", k, mo, ch, har)
  if mkey in st: return st[mkey]
  res = {}
  if 0 <= mo + ch + har <= k and min(mo, ch) >= 0:
    for c in range(0, k + 1):
      acc = {}
      def rec(i, szr, mor, chr_, fr, harr, emb, exreq, slots, descs,
              wacc):
        if i == c:
          if mor or chr_ or szr - harr != fr: return
          mult = Counter(descs)
          permfac = math.factorial(c)
          for multiplicity in mult.values():
            permfac //= math.factorial(multiplicity)
          # As in the plain level recurrence, the product of child-slot
          # summaries does not depend on the assembly key.  Quotient equal
          # intermediate summaries after each slot and reuse the result for
          # the whole refined table.
          slotprod = {((), 0, ()): 1}
          for slot in slots:
            nxt = {}
            for (tgs, qh, fm), wp in slotprod.items():
              for (tga, qa2, fma), sw in slot.items():
                kk = (tuple(sorted(tgs + tga)), qh + qa2,
                      tuple(sorted(fm + fma)))
                nxt[kk] = nxt.get(kk, 0) + wp * sw
            slotprod = nxt
          ktab = _ffd_asm(c, szr, emb, harr)
          for (dk, exm, rin, rdk, ms), kcnt in ktab.items():
            if exm & exreq != exreq: continue
            if not harr and (rin or rdk): continue
            for (tgs, qh, fm), wp in slotprod.items():
              key = (dk, rdk if harr else 0, tgs, qh,
                     tuple(sorted(fm + ms)))
              acc[key] = acc.get(key, 0) + wacc * permfac * kcnt * wp
          return
        for (s, mtot, ctot, em, r_i) in _ff_slot_types(szr, mor, chr_,
                                                       harr):
          desc = (s, mtot, ctot, {"m": 0, "c": 1, "f": 2}[em], r_i)
          if descs and desc < descs[-1]: continue
          nftot = s - mtot - ctot - r_i
          if nftot > fr: continue
          lf = comb(mor, mtot) * comb(chr_, ctot) * comb(fr, nftot)
          lf *= {"m": mtot, "c": ctot, "f": nftot}[em]
          if lf == 0: continue
          mapped = _ffd_mapped_slot(s, mtot, ctot, em, r_i)
          if not mapped: continue
          embit = 1 if em in ("m", "c") else 0
          rec(i + 1, szr - s, mor - mtot, chr_ - ctot, fr - nftot,
              harr - r_i, emb | (embit << i), exreq | (r_i << i),
              slots + [mapped], descs + (desc,), wacc * lf)
      rec(0, k, mo, ch, k - mo - ch - har, har, 0, 0, [], (), 1)
      fJ = 1
      for t in range(2, c + 1): fJ *= t
      for kk, v in acc.items():
        q, r = divmod(v, fJ)
        assert r == 0, (k, mo, ch, har, c, kk)
        res[kk] = res.get(kk, 0) + q
  st[mkey] = res
  return res

def _ff_poly_add(dst, src, scale=1):
  """Add a small ordinary polynomial, trimming only trailing zeroes."""
  if not src or scale == 0:
    return dst
  n = max(len(dst), len(src))
  out = list(dst) + [0] * (n - len(dst))
  for i, value in enumerate(src):
    out[i] += scale * value
  while len(out) > 1 and out[-1] == 0:
    out.pop()
  return tuple(out)

def _ff_poly_mul(left, right):
  if not left or not right:
    return ()
  out = [0] * (len(left) + len(right) - 1)
  for i, a in enumerate(left):
    if a:
      for j, b in enumerate(right):
        if b:
          out[i + j] += a * b
  while len(out) > 1 and out[-1] == 0:
    out.pop()
  return tuple(out)

@lru_cache(None)
def _ff_mapped_slot_optional(s, ctot, em, r_i):
  """One slot of the binomially transformed optional-mark grammar.

  ``em`` is ``c`` for a fixed child entry, ``m`` for a selected ordinary
  entry, and ``f`` for an unselected ordinary entry.  All other ordinary
  labels in the slot are marked or unmarked by the polynomial returned by
  the recursive call.
  """
  sub = _ff_levelG_optional(
      s - 1, ctot - (em == "c"), r_i)
  mapped = {}
  for (d_i, rd_i, tgs_i, q_i), poly in sub.items():
    p2 = ((0,) + poly) if em == "m" else poly
    for bit in ((1,) if d_i - rd_i == 0 else (0, 1)):
      if em == "c":
        kk = (tgs_i + ((d_i - rd_i + bit, rd_i),), q_i)
      else:
        kk = (tgs_i, q_i + rd_i)
      mapped[kk] = _ff_poly_add(mapped.get(kk, (0,)), p2)
  return mapped

@lru_cache(None)
def _ff_levelG_optional(k, ch, har):
  """Focus-forest level with all ordinary valid marks selected at once.

  The coefficient of ``z**p`` is the sum over every choice of ``p``
  ordinary labels required to be valid.  Equivalently, for every interface
  key ``q`` it is

      C(k-ch-har,p) * _ff_levelG(k,p,ch,har)[q].

  Carrying the whole polynomial through one recurrence shares the focus
  shapes, level assemblies, and child products across all mark counts.  It
  is the flat-world prototype for the signed optional-mark transform needed
  by the existential valid-header kernel.
  """
  res = {}
  if not (0 <= ch + har <= k and ch >= 0):
    return res
  ordinary = k - ch - har
  for c in range(0, k + 1):
    acc = {}

    def rec(i, szr, chr_, orr, harr, emb, exreq, slots, descs, wacc):
      if i == c:
        if chr_ or szr - harr != orr:
          return
        mult = Counter(descs)
        permfac = math.factorial(c)
        for multiplicity in mult.values():
          permfac //= math.factorial(multiplicity)
        slotprod = {((), 0): (1,)}
        for slot in slots:
          nxt = {}
          for (tgs, qa), pp in slotprod.items():
            for (tga, qa2), sp in slot.items():
              kk = (tuple(sorted(tgs + tga)), qa + qa2)
              prod = _ff_poly_mul(pp, sp)
              nxt[kk] = _ff_poly_add(nxt.get(kk, (0,)), prod)
          slotprod = nxt
        ktab = _ff_asm(c, szr, emb, harr)
        for (dk, exm, rin, rdk), kcnt in ktab.items():
          if exm & exreq != exreq:
            continue
          if not harr and (rin or rdk):
            continue
          for (tgs, qa), poly in slotprod.items():
            key = (dk, rdk if harr else 0, tgs,
                   qa + (rin if harr else 0))
            acc[key] = _ff_poly_add(
                acc.get(key, (0,)), poly, wacc * permfac * kcnt)
        return

      for s in range(1, szr + 1):
        for ctot in range(0, min(s, chr_) + 1):
          for r_i in ((0, 1) if harr else (0,)):
            ordtot = s - ctot - r_i
            if not 0 <= ordtot <= orr:
              continue
            for em in ("c", "m", "f"):
              if em == "c" and ctot < 1:
                continue
              if em in ("m", "f") and ordtot < 1:
                continue
              desc = (s, ctot, {"c": 0, "m": 1, "f": 2}[em], r_i)
              if descs and desc < descs[-1]:
                continue
              lf = comb(chr_, ctot) * comb(orr, ordtot)
              lf *= ctot if em == "c" else ordtot
              if lf == 0:
                continue
              mapped = _ff_mapped_slot_optional(s, ctot, em, r_i)
              if not mapped:
                continue
              embit = 1 if em in ("m", "c") else 0
              rec(i + 1, szr - s, chr_ - ctot, orr - ordtot,
                  harr - r_i, emb | (embit << i),
                  exreq | (r_i << i), slots + [mapped],
                  descs + (desc,), wacc * lf)

    rec(0, k, ch, ordinary, har, 0, 0, [], (), 1)
    fJ = math.factorial(c)
    for kk, poly in acc.items():
      divided = []
      for value in poly:
        q, r = divmod(value, fJ)
        assert r == 0, (k, ch, har, c, kk)
        divided.append(q)
      res[kk] = _ff_poly_add(res.get(kk, (0,)), tuple(divided))
  return res

# Complete one-label quotient of the refined focus-forest layer.  A free
# degree pair (d, shoots_return) is replaced, separately for the two return
# flags, by (count, sum 3**d).  Union is componentwise addition, and adding
# one edge to a portal degree multiplies its power contribution by three.

@lru_cache(None)
def _ffd_fm_stat(fm):
  n0 = s0 = n1 = s1 = 0
  for degree, shoots_return in fm:
    if shoots_return:
      n1 += 1
      s1 += 3 ** degree
    else:
      n0 += 1
      s0 += 3 ** degree
  return n0, s0, n1, s1

def _ffd_fm_add(left, right):
  return tuple(x + y for x, y in zip(left, right))

@lru_cache(None)
def _ffd_mapped_slot_f1q(s, mtot, ctot, em, r_i):
  sub = _ffd_levelG_f1q(
      s - 1, mtot - (em == "m"), ctot - (em == "c"), r_i)
  mapped = {}
  for (d_i, rd_i, tgs_i, qh_i, fs_i), w_i in sub.items():
    for bit in ((1,) if d_i - rd_i == 0 else (0, 1)):
      t_i = d_i - rd_i + bit
      if em == "c":
        kk = (tgs_i + ((t_i, rd_i),), qh_i, fs_i)
      elif em == "m":
        kk = (tgs_i, qh_i + rd_i, fs_i)
      elif rd_i:
        kk = (tgs_i, qh_i,
              (fs_i[0], fs_i[1], fs_i[2] + 1,
               fs_i[3] + 3 ** t_i))
      else:
        kk = (tgs_i, qh_i,
              (fs_i[0] + 1, fs_i[1] + 3 ** t_i,
               fs_i[2], fs_i[3]))
      mapped[kk] = mapped.get(kk, 0) + w_i
  return mapped

@lru_cache(None)
def _ffd_mapped_slot_f1q_optional(s, ctot, em, r_i):
  """Degree-statistic slot for the fused optional-mark transform."""
  sub = _ffd_levelG_f1q_optional(
      s - 1, ctot - (em == "c"), r_i)
  mapped = {}
  for (d_i, rd_i, tgs_i, qh_i, fs_i), poly in sub.items():
    p2 = ((0,) + poly) if em == "m" else poly
    for bit in ((1,) if d_i - rd_i == 0 else (0, 1)):
      t_i = d_i - rd_i + bit
      if em == "c":
        kk = (tgs_i + ((t_i, rd_i),), qh_i, fs_i)
      elif em == "m":
        kk = (tgs_i, qh_i + rd_i, fs_i)
      elif rd_i:
        kk = (tgs_i, qh_i,
              (fs_i[0], fs_i[1], fs_i[2] + 1,
               fs_i[3] + 3 ** t_i))
      else:
        kk = (tgs_i, qh_i,
              (fs_i[0] + 1, fs_i[1] + 3 ** t_i,
               fs_i[2], fs_i[3]))
      mapped[kk] = _ff_poly_add(mapped.get(kk, (0,)), p2)
  return mapped

@lru_cache(None)
def _ffd_levelG_f1q_optional(k, ch, har):
  """Optional-mark transform of the complete one-label level statistic.

  For every interface key, coefficient ``p`` equals
  ``C(k-ch-har,p)`` times the corresponding fixed-mark quotient table.
  Thus the same focus-forest traversal supplies every mark count while
  retaining only the four sufficient statistics consumed by a one-label
  core-reduction fiber.
  """
  res = {}
  if not (0 <= ch + har <= k and ch >= 0):
    return res
  ordinary = k - ch - har
  for c in range(0, k + 1):
    acc = {}

    def rec(i, szr, chr_, orr, harr, emb, exreq, slots, descs, wacc):
      if i == c:
        if chr_ or szr - harr != orr:
          return
        mult = Counter(descs)
        permfac = math.factorial(c)
        for multiplicity in mult.values():
          permfac //= math.factorial(multiplicity)
        slotprod = {((), 0, (0, 0, 0, 0)): (1,)}
        for slot in slots:
          nxt = {}
          for (tgs, qh, fs), pp in slotprod.items():
            for (tga, qa2, fsa), sp in slot.items():
              kk = (tuple(sorted(tgs + tga)), qh + qa2,
                    _ffd_fm_add(fs, fsa))
              prod = _ff_poly_mul(pp, sp)
              nxt[kk] = _ff_poly_add(nxt.get(kk, (0,)), prod)
          slotprod = nxt
        ktab = _ffd_asm(c, szr, emb, harr)
        for (dk, exm, rin, rdk, ms), kcnt in ktab.items():
          if exm & exreq != exreq:
            continue
          if not harr and (rin or rdk):
            continue
          msstat = _ffd_fm_stat(ms)
          for (tgs, qh, fs), poly in slotprod.items():
            key = (dk, rdk if harr else 0, tgs, qh,
                   _ffd_fm_add(fs, msstat))
            acc[key] = _ff_poly_add(
                acc.get(key, (0,)), poly, wacc * permfac * kcnt)
        return

      for s in range(1, szr + 1):
        for ctot in range(0, min(s, chr_) + 1):
          for r_i in ((0, 1) if harr else (0,)):
            ordtot = s - ctot - r_i
            if not 0 <= ordtot <= orr:
              continue
            for em in ("c", "m", "f"):
              if em == "c" and ctot < 1:
                continue
              if em in ("m", "f") and ordtot < 1:
                continue
              desc = (s, ctot, {"c": 0, "m": 1, "f": 2}[em], r_i)
              if descs and desc < descs[-1]:
                continue
              lf = comb(chr_, ctot) * comb(orr, ordtot)
              lf *= ctot if em == "c" else ordtot
              if lf == 0:
                continue
              mapped = _ffd_mapped_slot_f1q_optional(s, ctot, em, r_i)
              if not mapped:
                continue
              embit = 1 if em in ("m", "c") else 0
              rec(i + 1, szr - s, chr_ - ctot, orr - ordtot,
                  harr - r_i, emb | (embit << i),
                  exreq | (r_i << i), slots + [mapped],
                  descs + (desc,), wacc * lf)

    rec(0, k, ch, ordinary, har, 0, 0, [], (), 1)
    fJ = math.factorial(c)
    for kk, poly in acc.items():
      divided = []
      for value in poly:
        q, r = divmod(value, fJ)
        assert r == 0, (k, ch, har, c, kk)
        divided.append(q)
      res[kk] = _ff_poly_add(res.get(kk, (0,)), tuple(divided))
  return res

@lru_cache(None)
def _ffd_levelG_f1q(k, mo, ch, har):
  """Refined focus-forest level with no explicit free-degree tuple."""
  res = {}
  if 0 <= mo + ch + har <= k and min(mo, ch) >= 0:
    for c in range(0, k + 1):
      acc = {}

      def rec(i, szr, mor, chr_, fr, harr, emb, exreq, slots, descs,
              wacc):
        if i == c:
          if mor or chr_ or szr - harr != fr:
            return
          mult = Counter(descs)
          permfac = math.factorial(c)
          for multiplicity in mult.values():
            permfac //= math.factorial(multiplicity)
          slotprod = {((), 0, (0, 0, 0, 0)): 1}
          for slot in slots:
            nxt = {}
            for (tgs, qh, fs), wp in slotprod.items():
              for (tga, qa2, fsa), sw in slot.items():
                kk = (tuple(sorted(tgs + tga)), qh + qa2,
                      _ffd_fm_add(fs, fsa))
                nxt[kk] = nxt.get(kk, 0) + wp * sw
            slotprod = nxt
          ktab = _ffd_asm(c, szr, emb, harr)
          for (dk, exm, rin, rdk, ms), kcnt in ktab.items():
            if exm & exreq != exreq:
              continue
            if not harr and (rin or rdk):
              continue
            msstat = _ffd_fm_stat(ms)
            for (tgs, qh, fs), wp in slotprod.items():
              key = (dk, rdk if harr else 0, tgs, qh,
                     _ffd_fm_add(fs, msstat))
              acc[key] = acc.get(key, 0) + wacc * permfac * kcnt * wp
          return
        for (sz, mtot, ctot, em, r_i) in _ff_slot_types(
            szr, mor, chr_, harr):
          desc = (sz, mtot, ctot, {"m": 0, "c": 1, "f": 2}[em], r_i)
          if descs and desc < descs[-1]:
            continue
          nftot = sz - mtot - ctot - r_i
          if nftot > fr:
            continue
          lf = comb(mor, mtot) * comb(chr_, ctot) * comb(fr, nftot)
          lf *= {"m": mtot, "c": ctot, "f": nftot}[em]
          if lf == 0:
            continue
          mapped = _ffd_mapped_slot_f1q(sz, mtot, ctot, em, r_i)
          if not mapped:
            continue
          embit = 1 if em in ("m", "c") else 0
          rec(i + 1, szr - sz, mor - mtot, chr_ - ctot, fr - nftot,
              harr - r_i, emb | (embit << i), exreq | (r_i << i),
              slots + [mapped], descs + (desc,), wacc * lf)

      rec(0, k, mo, ch, k - mo - ch - har, har, 0, 0, [], (), 1)
      fJ = math.factorial(c)
      for kk, value in acc.items():
        q, r = divmod(value, fJ)
        assert r == 0, (k, mo, ch, har, c, kk)
        res[kk] = res.get(kk, 0) + q
  return res

@lru_cache(None)
def _ffd_levelG_f1q_c(k, mo, ch, har, c):
  """One independent child-count stratum of ``_ffd_levelG_f1q``."""
  res = {}
  if not (0 <= mo + ch + har <= k and min(mo, ch) >= 0
          and 0 <= c <= k):
    return res
  acc = {}

  def rec(i, szr, mor, chr_, fr, harr, emb, exreq, slots, descs, wacc):
    if i == c:
      if mor or chr_ or szr - harr != fr:
        return
      mult = Counter(descs)
      permfac = math.factorial(c)
      for multiplicity in mult.values():
        permfac //= math.factorial(multiplicity)
      slotprod = {((), 0, (0, 0, 0, 0)): 1}
      for slot in slots:
        nxt = {}
        for (tgs, qh, fs), wp in slotprod.items():
          for (tga, qa2, fsa), sw in slot.items():
            kk = (tuple(sorted(tgs + tga)), qh + qa2,
                  _ffd_fm_add(fs, fsa))
            nxt[kk] = nxt.get(kk, 0) + wp * sw
        slotprod = nxt
      ktab = _ffd_asm(c, szr, emb, harr)
      for (dk, exm, rin, rdk, ms), kcnt in ktab.items():
        if exm & exreq != exreq:
          continue
        if not harr and (rin or rdk):
          continue
        msstat = _ffd_fm_stat(ms)
        for (tgs, qh, fs), wp in slotprod.items():
          key = (dk, rdk if harr else 0, tgs, qh,
                 _ffd_fm_add(fs, msstat))
          acc[key] = acc.get(key, 0) + wacc * permfac * kcnt * wp
      return
    for (sz, mtot, ctot, em, r_i) in _ff_slot_types(
        szr, mor, chr_, harr):
      desc = (sz, mtot, ctot, {"m": 0, "c": 1, "f": 2}[em], r_i)
      if descs and desc < descs[-1]:
        continue
      nftot = sz - mtot - ctot - r_i
      if nftot > fr:
        continue
      lf = comb(mor, mtot) * comb(chr_, ctot) * comb(fr, nftot)
      lf *= {"m": mtot, "c": ctot, "f": nftot}[em]
      if lf == 0:
        continue
      mapped = _ffd_mapped_slot_f1q(sz, mtot, ctot, em, r_i)
      if not mapped:
        continue
      embit = 1 if em in ("m", "c") else 0
      rec(i + 1, szr - sz, mor - mtot, chr_ - ctot, fr - nftot,
          harr - r_i, emb | (embit << i), exreq | (r_i << i),
          slots + [mapped], descs + (desc,), wacc * lf)

  rec(0, k, mo, ch, k - mo - ch - har, har, 0, 0, [], (), 1)
  fJ = math.factorial(c)
  for kk, value in acc.items():
    q, r = divmod(value, fJ)
    assert r == 0, (k, mo, ch, har, c, kk)
    res[kk] = res.get(kk, 0) + q
  return res

def _ttd_fiber1q_base_c(n, s, child_count):
  """One independent child-count contribution to the J=0 root level."""
  p = s - 1
  total = 0
  for (d, rd, tgs, qh, fs), weight in _ffd_levelG_f1q_c(
      n - 1, p, 0, 0, child_count).items():
    assert rd == 0 and qh == 0 and not tgs and fs[2] == 0 and fs[3] == 0
    total += weight * fs[1]
  return total

@lru_cache(None)
def _ffd_R_orbit_table_f1q_c(m, J, sig, child_count):
  """One root child-count stratum of ``_ffd_R_orbit_table_f1q``.

  The focus-forest grammar already divides each fixed child-count layer by
  its internal child permutation factor.  Keeping that layer exposed makes
  the largest one-label top strata independently checkpointable without
  changing their orbit quotient.
  """
  acc = {}
  for (d, rd, tgs, qh, fs), weight in _ffd_levelG_f1q_c(
      m - 1, sig, J, 0, child_count).items():
    assert rd == 0 and qh == 0 and fs[2] == 0 and fs[3] == 0
    key = (tuple(sorted(t for t, _g in tgs)), fs)
    acc[key] = acc.get(key, 0) + weight
  return acc

@lru_cache(None)
def _ffd_R_orbit_table_f1q(m, J, sig):
  acc = {}
  for (d, rd, tgs, qh, fs), weight in _ffd_levelG_f1q(
      m - 1, sig, J, 0).items():
    assert rd == 0 and qh == 0 and fs[2] == 0 and fs[3] == 0
    key = (tuple(sorted(t for t, _g in tgs)), fs)
    acc[key] = acc.get(key, 0) + weight
  return acc

@lru_cache(None)
def _ffd_M_orbit_table_f1q(m, J, sig):
  acc = {}
  for (d, rd, tgs, qh, fs), weight in _ffd_levelG_f1q(
      m, sig, J, 1).items():
    key = (qh + rd, tuple(sorted(tgs)), fs)
    acc[key] = acc.get(key, 0) + weight
  return acc

@lru_cache(None)
def _ffd_M_orbit_table_f1q_c(m, J, sig, child_count):
  """One focus-root child-count stratum of the return-augmented table."""
  acc = {}
  for (d, rd, tgs, qh, fs), weight in _ffd_levelG_f1q_c(
      m, sig, J, 1, child_count).items():
    key = (qh + rd, tuple(sorted(tgs)), fs)
    acc[key] = acc.get(key, 0) + weight
  return acc

# -- Sufficient-statistic construction of the one-label quotient -----------
#
# The exact ``f1q`` grammar above first constructs a degree multiset and only
# then maps it to (count, sum 3**degree), separately for ordinary frees and
# frees that shoot the return.  No later operation distinguishes two degree
# multisets with the same four statistics.  The following semiring performs
# that quotient inside the focus-forest DP, before the large multiset table is
# materialized.

def _f1qs_add(out, key, stat, scale=1):
  mass, sum0, sum1 = stat
  old = out.get(key, (0, 0, 0))
  out[key] = (old[0] + scale * mass,
              old[1] + scale * sum0,
              old[2] + scale * sum1)

def _f1qs_mul(left, right):
  """Cartesian product of two weighted sufficient-statistic families."""
  lm, l0, l1 = left
  rm, r0, r1 = right
  return lm * rm, l0 * rm + lm * r0, l1 * rm + lm * r1

def _f1qs_add_free(stat, degree, shoots_return):
  """Adjoin one deterministic free to every object in ``stat``."""
  mass, sum0, sum1 = stat
  power = mass * 3 ** degree
  return ((mass, sum0, sum1 + power) if shoots_return else
          (mass, sum0 + power, sum1))

@lru_cache(None)
def _ffd_mapped_slot_f1qs(s, mtot, ctot, em, r_i):
  """Sufficient-statistic analogue of :func:`_ffd_mapped_slot_f1q`."""
  sub = _ffd_levelG_f1qs(
      s - 1, mtot - (em == "m"), ctot - (em == "c"), r_i)
  mapped = {}
  for (d_i, rd_i, tgs_i, qh_i, n0, n1), stat in sub.items():
    for bit in ((1,) if d_i - rd_i == 0 else (0, 1)):
      t_i = d_i - rd_i + bit
      if em == "c":
        key = (tgs_i + ((t_i, rd_i),), qh_i, n0, n1)
        value = stat
      elif em == "m":
        key = (tgs_i, qh_i + rd_i, n0, n1)
        value = stat
      elif rd_i:
        key = (tgs_i, qh_i, n0, n1 + 1)
        value = _f1qs_add_free(stat, t_i, True)
      else:
        key = (tgs_i, qh_i, n0 + 1, n1)
        value = _f1qs_add_free(stat, t_i, False)
      _f1qs_add(mapped, key, value)
  return mapped

@lru_cache(None)
def _ffd_levelG_f1qs(k, mo, ch, har):
  """Focus-forest level quotiented to downstream sufficient statistics."""
  res = {}
  if 0 <= mo + ch + har <= k and min(mo, ch) >= 0:
    for child_count in range(k + 1):
      for key, stat in _ffd_levelG_f1qs_c(
          k, mo, ch, har, child_count).items():
        _f1qs_add(res, key, stat)
  return res

@lru_cache(None)
def _ffd_levelG_f1qs_c(k, mo, ch, har, c):
  """One child-count layer of the sufficient-statistic focus grammar."""
  res = {}
  if not (0 <= mo + ch + har <= k and min(mo, ch) >= 0
          and 0 <= c <= k):
    return res
  acc = {}

  def rec(i, szr, mor, chr_, fr, harr, emb, exreq, slots, descs, wacc):
    if i == c:
      if mor or chr_ or szr - harr != fr:
        return
      mult = Counter(descs)
      permfac = math.factorial(c)
      for multiplicity in mult.values():
        permfac //= math.factorial(multiplicity)
      slotprod = {((), 0, 0, 0): (1, 0, 0)}
      for slot in slots:
        nxt = {}
        for (tgs, qh, n0, n1), left in slotprod.items():
          for (tga, qa2, a0, a1), right in slot.items():
            key = (tuple(sorted(tgs + tga)), qh + qa2,
                   n0 + a0, n1 + a1)
            _f1qs_add(nxt, key, _f1qs_mul(left, right))
        slotprod = nxt
      ktab = _ffdp_solve(
          c, szr, emb, harr, stat_refined=True)
      for (dk, exm, rin, rdk, k0, k1), kstat in ktab.items():
        if exm & exreq != exreq:
          continue
        if not harr and (rin or rdk):
          continue
        for (tgs, qh, n0, n1), sstat in slotprod.items():
          key = (dk, rdk if harr else 0, tgs, qh,
                 n0 + k0, n1 + k1)
          _f1qs_add(
              acc, key, _f1qs_mul(sstat, kstat), wacc * permfac)
      return
    for (sz, mtot, ctot, em, r_i) in _ff_slot_types(
        szr, mor, chr_, harr):
      desc = (sz, mtot, ctot, {"m": 0, "c": 1, "f": 2}[em], r_i)
      if descs and desc < descs[-1]:
        continue
      nftot = sz - mtot - ctot - r_i
      if nftot > fr:
        continue
      lf = comb(mor, mtot) * comb(chr_, ctot) * comb(fr, nftot)
      lf *= {"m": mtot, "c": ctot, "f": nftot}[em]
      if lf == 0:
        continue
      mapped = _ffd_mapped_slot_f1qs(sz, mtot, ctot, em, r_i)
      if not mapped:
        continue
      embit = 1 if em in ("m", "c") else 0
      rec(i + 1, szr - sz, mor - mtot, chr_ - ctot, fr - nftot,
          harr - r_i, emb | (embit << i), exreq | (r_i << i),
          slots + [mapped], descs + (desc,), wacc * lf)

  rec(0, k, mo, ch, k - mo - ch - har, har, 0, 0, [], (), 1)
  fJ = math.factorial(c)
  for key, stat in acc.items():
    divided = []
    for value in stat:
      quotient, remainder = divmod(value, fJ)
      assert remainder == 0, (k, mo, ch, har, c, key)
      divided.append(quotient)
    _f1qs_add(res, key, tuple(divided))
  return res

@lru_cache(None)
def _ffd_M_orbit_table_f1qs_c(m, J, sig, child_count):
  """Return-augmented orbit table without an intermediate degree multiset."""
  acc = {}
  for (d, rd, tgs, qh, n0, n1), stat in _ffd_levelG_f1qs_c(
      m, sig, J, 1, child_count).items():
    key = (qh + rd, tuple(sorted(tgs)), n0, n1)
    _f1qs_add(acc, key, stat)
  return acc

@lru_cache(None)
def _ffd_R_orbit_table_f1qs_c(m, J, sig, child_count):
  """Root-orbit layer in the direct sufficient-statistic quotient.

  At an ``R`` root there are no return-shooting frees and no open focus
  statistic.  Downstream code consumes only the number of forests and the
  sum of ``3**degree`` over their ordinary free vertices, so the complete
  degree multiset and its cardinality can be quotiented out here.
  """
  acc = {}
  for (d, rd, tgs, qh, _n0, n1), stat in _ffd_levelG_f1qs_c(
      m - 1, sig, J, 0, child_count).items():
    assert rd == 0 and qh == 0 and n1 == 0
    key = tuple(sorted(t for t, _g in tgs))
    _f1qs_add(acc, key, stat)
  return acc

@lru_cache(None)
def _ffd_R_table(m, J, sig):
  """Degree-refined root level table: {(ts, degs): count}."""
  from itertools import permutations as _perms
  acc = {}
  for (d, rd, tgs, qh, fm), w in _ffd_levelG(m - 1, sig, J, 0).items():
    assert rd == 0 and qh == 0 and not any(rf for _dg, rf in fm)
    ts = tuple(sorted(t for t, _g in tgs))
    key = (ts, tuple(dg for dg, _rf in fm))
    acc[key] = acc.get(key, 0) + w
  out = {}
  for (ts, fm), v in acc.items():
    pm = set(_perms(ts))
    q, r = divmod(v, len(pm))
    assert r == 0
    for p2 in pm:
      out[(p2, fm)] = out.get((p2, fm), 0) + q
  return out

@lru_cache(None)
def _ffd_R_orbit_table(m, J, sig):
  """Degree-refined root table modulo permutations of target slots.

  ``_ffd_R_table`` exposes the historically ordered interface used by the
  independent table checks.  The tree-of-towers consumer, however, sums
  over all target-slot orders and finally divides by ``J!``.  Its child
  allocation is invariant under a simultaneous permutation of those slots,
  so retaining the sorted target multiset with its full orbit weight avoids
  expanding and caching every distinct permutation.
  """
  acc = {}
  for (d, rd, tgs, qh, fm), w in _ffd_levelG(m - 1, sig, J, 0).items():
    assert rd == 0 and qh == 0 and not any(rf for _dg, rf in fm)
    key = (tuple(sorted(t for t, _g in tgs)),
           tuple(dg for dg, _rf in fm))
    acc[key] = acc.get(key, 0) + w
  return acc

@lru_cache(None)
def _ffd_M_table(m, J, sig):
  """Degree-refined return-augmented table: {(qh, tg, fmul): count}."""
  from itertools import permutations as _perms
  acc = {}
  for (d, rd, tgs, qh, fm), w in _ffd_levelG(m, sig, J, 1).items():
    key = (qh + rd, tgs, fm)
    acc[key] = acc.get(key, 0) + w
  out = {}
  for (qh, ms, fm), v in acc.items():
    pm = set(_perms(ms))
    q, r = divmod(v, len(pm))
    assert r == 0
    for p2 in pm:
      out[(qh, p2, fm)] = out.get((qh, p2, fm), 0) + q
  return out

@lru_cache(None)
def _ffd_M_orbit_table(m, J, sig):
  """Return-augmented table modulo permutations of target slots.

  This is the unordered-orbit companion of ``_ffd_M_table``.  The stored
  count is the sum over the complete orbit, exactly compensating for the
  omitted permutation expansion in the symmetric child recurrence.
  """
  acc = {}
  for (d, rd, tgs, qh, fm), w in _ffd_levelG(m, sig, J, 1).items():
    key = (qh + rd, tuple(sorted(tgs)), fm)
    acc[key] = acc.get(key, 0) + w
  return acc

# -- the DEGREE-REFINED TREE-OF-TOWERS: s-core fiber data to all orders ------
# Wd(size, marks, em, depth) refines _tt_W: keys (hvec, ovec, settled)
# with hvec[i] = hard exiters landing shallowest at depth i, ovec[i] =
# sorted partial degrees of OPEN free exiters with shallowest depth i,
# settled = final free degrees.  The coverage lift of a child with
# quotient out-degree t upgrades to polynomials: liftd = sum_v (-1)^(t-v)
# C(t,v) 2^(v*a_h) (2^v-1)^(b_h) prod_pass (1+x)^v prod_mand ((1+x)^v-1)
# -- pass-through frees keep accumulating exit edges, mandatory frees
# settle here.  count_labeled_s_core_degrees(n, s) then reproduces the
# mask-enumerated degree multisets for every c <= 5 and all five swept
# size-6 tables (_SC_DEGS6, _SC_DEGS6_S) key-by-key, and its totals equal
# count_labeled_s_cores at every order (verified through 7).

@lru_cache(None)
def _ttd_open_splits(degs, parts):
  #distribute the multiset degs over `parts` depth bins
  if parts == 0:
    return (((), 1),) if not degs else ()
  vals = {}
  for dg in degs: vals[dg] = vals.get(dg, 0) + 1
  items = sorted(vals.items())
  out = []
  def rec(i, bins, w):
    if i == len(items):
      out.append((tuple(tuple(sorted(b)) for b in bins), w))
      return
    dg, k = items[i]
    for cnt in _sc_hists(k, parts):
      w2 = w
      rem = k
      for x in cnt:
        w2 *= comb(rem, x); rem -= x
      nb = [list(b) + [dg] * cnt[j] for j, b in enumerate(bins)]
      rec(i + 1, nb, w2)
  rec(0, [[] for _ in range(parts)], 1)
  return tuple(out)

@lru_cache(None)
def _ttd_degree_lift(degs, v, jmin):
  """Lift a degree multiset without ordering its equal-degree members."""
  if not degs: return {(): 1}
  vals = Counter(degs)
  states = {(): 1}
  choices = tuple(range(jmin, v + 1))
  if not choices: return {}
  for dg, multiplicity in sorted(vals.items()):
    opts = {}
    for hist in _sc_hists(multiplicity, len(choices)):
      w = math.factorial(multiplicity)
      lifted = []
      for cnt, j in zip(hist, choices):
        w //= math.factorial(cnt)
        w *= comb(v, j) ** cnt
        lifted.extend([dg + j] * cnt)
      kt = tuple(lifted)
      opts[kt] = opts.get(kt, 0) + w
    nxt = {}
    for prior, wp in states.items():
      for add, wa in opts.items():
        kk = tuple(sorted(prior + add))
        nxt[kk] = nxt.get(kk, 0) + wp * wa
    states = nxt
  return states

@lru_cache(None)
def _ttd_lift(t, pass_bins, b_h, a_h, mand):
  """Coverage lift with degree tracking; returns {(new_pass_bins,
  settled_add): weight} over the t targets."""
  out = {}
  for v in range(t + 1):
    hard = (1 << (v * a_h)) * ((1 << v) - 1) ** b_h
    if hard == 0: continue
    base = (-1) ** (t - v) * comb(t, v) * hard
    states = {(): 1}
    for degree_bin in pass_bins:
      opts = _ttd_degree_lift(degree_bin, v, 0)
      nxt = {}
      for bins, wb in states.items():
        for lifted, wl in opts.items():
          kk = bins + (lifted,)
          nxt[kk] = nxt.get(kk, 0) + wb * wl
      states = nxt
    mand_opts = _ttd_degree_lift(mand, v, 1)
    for bins, wb in states.items():
      for settled, ws in mand_opts.items():
        key = (bins, settled)
        out[key] = out.get(key, 0) + base * wb * ws
  return out

# For one extra fiber label the final weight of a degree multiset is
# W(2)*sum_d 3**d.  The pair (mass, weighted power sum) is closed under
# disjoint union, so finalized degrees need never be retained individually.
# These routines are the first sufficient-statistic quotient of the
# degree-refined tower grammar; open degrees remain explicit until they
# settle, while every settled multiset is immediately replaced by its first
# power sum.

def _ttd_pair_add(dst, key, mass, psum):
  om, os = dst.get(key, (0, 0))
  dst[key] = (om + mass, os + psum)

@lru_cache(None)
def _ttd_lift_f1(t, pass_bins, b_h, a_h, mand):
  """Coverage lift aggregated by (mass, sum weight*sum(3**degree))."""
  out = {}
  for (nbins, settled), weight in _ttd_lift(
      t, pass_bins, b_h, a_h, mand).items():
    sval = sum(3 ** d for d in settled)
    _ttd_pair_add(out, nbins, weight, weight * sval)
  return out

@lru_cache(None)
def _ttd_child_options_f1(sz, mk, em_c, depth, t_c, g_c):
  """One child contracted after quotienting all settled degrees."""
  out = {}
  sub = _ttd_W_f1(sz, mk, em_c, depth + 1)
  for (hv, ov), (wc, sc) in sub.items():
    a_h = sum(hv[:depth])
    b_h = hv[depth]
    a_c = a_h + sum(len(b) for b in ov[:depth])
    if (1 if a_c > 0 else 0) != g_c: continue
    for nbins, (lw, ls) in _ttd_lift_f1(
        t_c, ov[:depth], b_h, a_h, ov[depth]).items():
      key = (tuple(hv[:depth]), nbins)
      _ttd_pair_add(out, key, wc * lw, sc * lw + wc * ls)
  return out

@lru_cache(None)
def _ttd_children_f1(sz_tot, mk_tot, J, depth, freetot, tg):
  """Child allocator with settled degrees represented by their power sum."""
  z = ((0,) * depth, ((),) * depth)
  if J == 0:
    return {z: (1, 0)} if sz_tot == 0 and mk_tot == 0 else {}
  states = {(sz_tot, mk_tot, freetot, z): (1, 0)}
  for i in range(J):
    nxt = {}
    t_c, g_c = tg[i]
    for (szr, mkr, fr, acc), (wm, ws) in states.items():
      for sz in range(2, szr + 1):
        for mk in range(1, min(mkr, sz) + 1):
          nf = sz - mk
          if nf > fr: continue
          for em_c in (0, 1):
            opts = _ttd_child_options_f1(sz, mk, em_c, depth, t_c, g_c)
            if not opts: continue
            lfc = comb(fr, nf) * comb(mkr, mk)
            if em_c: lfc *= mk
            if lfc == 0: continue
            for (hadd, oadd), (om, os) in opts.items():
              ah2, ov2 = acc
              nh = tuple(ah2[i2] + hadd[i2] for i2 in range(depth))
              no = tuple(tuple(sorted(ov2[i2] + oadd[i2]))
                         for i2 in range(depth))
              key = (szr - sz, mkr - mk, fr - nf, (nh, no))
              _ttd_pair_add(nxt, key, lfc * wm * om,
                            lfc * (ws * om + wm * os))
    states = nxt
  res = {}
  for (szr, mkr, _fr, acc), (mass, psum) in states.items():
    if szr == 0 and mkr == 0:
      _ttd_pair_add(res, acc, mass, psum)
  return res

@lru_cache(None)
def _ttd_W_f1(size, marks, em, depth):
  """Degree-refined tower table quotient for exactly one fiber label."""
  out = {}
  ownmk = 1 if em else 0
  for sigma in range(0, marks - ownmk + 1):
    for J in range(0, marks - ownmk + 1):
      mk_rem = marks - ownmk - sigma
      if J == 0 and mk_rem != 0: continue
      if J > 0 and mk_rem < J: continue
      for sing in range(0, size):
        m = 1 + sigma + sing + J
        sz_rem = size - 1 - sigma - sing
        if sz_rem < 2 * J or (J == 0 and sz_rem != 0): continue
        tab = _ffd_M_orbit_table(m, J, sigma)
        if not tab: continue
        ownfree = sing + (0 if em else 1)
        lf = comb(size - marks, ownfree) * comb(marks - ownmk, sigma)
        if not em: lf *= sing + 1
        if lf == 0: continue
        freerem = size - marks - ownfree
        fJ = math.factorial(J)
        tmp = {}
        for (qh, tg, fm), cnt in tab.items():
          combs = _ttd_children_f1(
              sz_rem, mk_rem, J, depth, freerem, tg)
          if not combs: continue
          own_set_sum = sum(3 ** dg for dg, rf in fm if not rf)
          own_open = tuple(dg for dg, rf in fm if rf)
          for h in _sc_hists(qh, depth):
            ways = math.factorial(qh)
            for x in h: ways //= math.factorial(x)
            factor = lf * cnt * ways
            if factor == 0: continue
            for obins, ow in _ttd_open_splits(own_open, depth):
              for (hv, ov), (cw, cs) in combs.items():
                nh = tuple(h[i] + hv[i] for i in range(depth))
                no = tuple(tuple(sorted(obins[i] + ov[i]))
                           for i in range(depth))
                _ttd_pair_add(tmp, (nh, no), factor * ow * cw,
                              factor * ow * (cs + cw * own_set_sum))
        for state, (mass, psum) in tmp.items():
          wm, rm = divmod(mass, fJ)
          ws, rs = divmod(psum, fJ)
          assert rm == 0 and rs == 0, (size, marks, em, depth, state)
          _ttd_pair_add(out, state, wm, ws)
  return out

def count_labeled_s_core_fiber1(n, s):
  """Sum of ``core_fiber(degrees, 1)`` over all labeled s-cores.

  This is the sufficient-statistic path used by the c=n-1 moment stratum;
  it avoids constructing the complete degree-multiset table.
  """
  p = s - 1
  if p < 1 or n < s: raise ValueError((n, s))
  total_psum = 0
  for (ts, fm), cnt in _ffd_R_orbit_table(n, 0, p).items():
    assert ts == ()
    total_psum += cnt * sum(3 ** dg for dg in fm)
  freeavail = n - s
  for sigma in range(0, p + 1):
    for J in range(1, p + 1):
      mk_rem = p - sigma
      if mk_rem < J: continue
      for sing in range(0, n):
        m = 1 + sigma + sing + J
        sz_rem = n - 1 - sigma - sing
        if sz_rem < 2 * J: continue
        tab = _ffd_R_orbit_table(m, J, sigma)
        if not tab: continue
        lf = comb(freeavail, sing) * comb(p, sigma)
        if lf == 0: continue
        freerem = freeavail - sing
        fJ = math.factorial(J)
        acc_psum = 0
        for (ts, fm), cnt in tab.items():
          tg = tuple((t, 0) for t in ts)
          own_sum = sum(3 ** dg for dg in fm)
          for (_hv, _ov), (cw, cs) in _ttd_children_f1(
              sz_rem, mk_rem, J, 0, freerem, tg).items():
            acc_psum += lf * cnt * (cs + cw * own_sum)
        q, r = divmod(acc_psum, fJ)
        assert r == 0
        total_psum += q
  return count_labeled_reducible_strong(2) * total_psum

# The first quotient above still keeps the degrees of OPEN vertices in its
# state key.  For one fiber label that is unnecessary as well.  In each open
# depth bin retain only
#
#     (number of vertices, sum 3**degree).
#
# If a lift offers v new targets to a bin of m vertices, its total number of
# edge choices is 2**(v*m), while the aggregate new power sum is
#
#     (sum 3**degree) * 4**v * 2**(v*(m-1)).
#
# For a mandatory bin the corresponding factors are (2**v-1)**m and
# (sum 3**degree) * (4**v-1) * (2**v-1)**(m-1).  Consequently the coverage
# inclusion-exclusion lift is linear in the mass, settled power sum, and one
# open power sum per depth.  No individual degree survives.  This is the
# complete one-extra-label sufficient statistic.

def _ttd_stat_add(dst, key, mass, settled, open_sums):
  old = dst.get(key)
  if old is None:
    dst[key] = (mass, settled, tuple(open_sums))
  else:
    om, os, oo = old
    dst[key] = (om + mass, os + settled,
                tuple(x + y for x, y in zip(oo, open_sums)))

@lru_cache(None)
def _ttd_open_stat_splits(count, psum, parts):
  """Distribute objects over bins, retaining only counts and power sums."""
  if parts == 0:
    return (((), 1, ()),) if count == 0 else ()
  if count == 0:
    return (((0,) * parts, 1, (0,) * parts),)
  out = []
  for counts in _sc_hists(count, parts):
    ways = math.factorial(count)
    for x in counts:
      ways //= math.factorial(x)
    # Across every allocation with these bin sizes, each object occurs in
    # bin i in exactly counts[i]/count of the allocations.
    sums = tuple(psum * ways * x // count for x in counts)
    out.append((counts, ways, sums))
  return tuple(out)

@lru_cache(None)
def _ttd_lift_f1q(t, pass_counts, b_h, a_h, mand_count):
  """Linear coefficients for the fully quotiented one-label lift.

  Returns (mass multiplier, pass-power multiplier, mandatory-power
  multiplier).  The pass multiplier is common to every nonempty pass bin.
  """
  total_pass = sum(pass_counts)
  mass_mult = pass_mult = mand_mult = 0
  for v in range(t + 1):
    two = 1 << v
    hard = (1 << (v * a_h)) * (two - 1) ** b_h
    if hard == 0:
      continue
    base = (-1) ** (t - v) * comb(t, v) * hard
    pass_choices = two ** total_pass
    mand_choices = (two - 1) ** mand_count
    mass_mult += base * pass_choices * mand_choices
    if total_pass:
      pass_mult += (base * (4 ** v) * two ** (total_pass - 1)
                    * mand_choices)
    if mand_count:
      mand_mult += (base * pass_choices * (4 ** v - 1)
                    * (two - 1) ** (mand_count - 1))
  return mass_mult, pass_mult, mand_mult

def _ttd_child_options_f1q_one(
    sz, mk, em_c, depth, t_c, g_c, sigma, J, sing,
    focus_child_count=None):
  """One additive internal stratum of a contracted child-options table."""
  contracted = {}
  fJ = math.factorial(J)
  for (hv, counts), wc, sc, open_sums, divisor in \
      _ttd_W_f1q_one_terms(
          sz, mk, em_c, depth + 1, sigma, J, sing,
          focus_child_count):
    assert divisor == fJ
    a_h = sum(hv[:depth])
    b_h = hv[depth]
    a_c = a_h + sum(counts[:depth])
    if (1 if a_c > 0 else 0) != g_c:
      continue
    lm, lp, lmand = _ttd_lift_f1q(
        t_c, counts[:depth], b_h, a_h, counts[depth])
    key = (tuple(hv[:depth]), tuple(counts[:depth]))
    _ttd_stat_add(contracted, key, wc * lm,
                  sc * lm + open_sums[depth] * lmand,
                  tuple(x * lp for x in open_sums[:depth]))
  out = {}
  for key, (mass, settled, opens) in contracted.items():
    wm, rm = divmod(mass, fJ)
    ws, rs = divmod(settled, fJ)
    divided_opens = []
    for value in opens:
      q, r = divmod(value, fJ)
      assert r == 0, (sz, mk, em_c, depth, key)
      divided_opens.append(q)
    assert rm == 0 and rs == 0, (sz, mk, em_c, depth, key)
    _ttd_stat_add(out, key, wm, ws, tuple(divided_opens))
  return out

@lru_cache(None)
def _ttd_child_options_f1q(sz, mk, em_c, depth, t_c, g_c):
  out = {}
  ownmk = 1 if em_c else 0
  for sigma in range(0, mk - ownmk + 1):
    for J in range(0, mk - ownmk + 1):
      for sing in range(0, sz):
        for key, (mass, settled, opens) in _ttd_child_options_f1q_one(
            sz, mk, em_c, depth, t_c, g_c,
            sigma, J, sing).items():
          _ttd_stat_add(out, key, mass, settled, opens)
  return out

def _ttd_child_options_f1q_bounded(sz, mk, em_c, depth, t_c, g_c):
  """Contract child options while releasing each nested-stratum cache."""
  out = {}
  ownmk = 1 if em_c else 0
  for sigma in range(0, mk - ownmk + 1):
    for J in range(0, mk - ownmk + 1):
      for sing in range(0, sz):
        inner_m = 1 + sigma + J + sing
        for focus_child_count in range(inner_m + 1):
          for key, (mass, settled, opens) in \
              _ttd_child_options_f1q_one(
                  sz, mk, em_c, depth, t_c, g_c,
                  sigma, J, sing, focus_child_count).items():
            _ttd_stat_add(out, key, mass, settled, opens)
          # The contracted ``out`` is the only information consumed by the
          # parent.  Every recursive table used to obtain this additive
          # focus-child layer may therefore be released immediately.
          _ttd_children_f1q.cache_clear()
          _ttd_child_options_f1q.cache_clear()
          _ttd_W_f1q.cache_clear()
  return out

def _ttd_poly_shift(poly, amount):
  return (0,) * amount + tuple(poly) if poly else ()

def _ttd_stat_poly_add(out, key, mass, settled, opens, scale=1,
                        shift=0):
  """Add polynomial sufficient statistics to one tower boundary state."""
  if scale == 0:
    return
  mass = _ttd_poly_shift(tuple(scale * x for x in mass), shift)
  settled = _ttd_poly_shift(tuple(scale * x for x in settled), shift)
  opens = tuple(_ttd_poly_shift(tuple(scale * x for x in poly), shift)
                for poly in opens)
  if key not in out:
    out[key] = (mass, settled, opens)
    return
  om, os, oo = out[key]
  out[key] = (
      _ff_poly_add(om, mass),
      _ff_poly_add(os, settled),
      tuple(_ff_poly_add(oo[i], opens[i]) for i in range(len(opens))))

def _ttd_stat_eval_add(out, key, mass, settled, opens, scale=1, mod=0):
  """Scalar specialization of :func:`_ttd_stat_poly_add`.

  This is the coefficient-semiring homomorphism ``z -> value``.  It lets the
  optional-mark grammar run without retaining a polynomial at every boundary
  state; exact interpolation is performed only after the complete scalar
  evaluations have been checkpointed.
  """
  if scale == 0:
    return
  if mod:
    mass = mass * scale % mod
    settled = settled * scale % mod
    opens = tuple(scale * x % mod for x in opens)
  else:
    mass *= scale
    settled *= scale
    opens = tuple(scale * x for x in opens)
  if key not in out:
    out[key] = (mass, settled, opens)
    return
  om, os, oo = out[key]
  if mod:
    out[key] = ((om + mass) % mod, (os + settled) % mod,
                tuple((oo[i] + opens[i]) % mod
                      for i in range(len(opens))))
  else:
    out[key] = (om + mass, os + settled,
                tuple(oo[i] + opens[i] for i in range(len(opens))))

@lru_cache(None)
def _ttd_child_options_f1q_optional(sz, depth, t_c, g_c):
  """One child relation with every nonempty valid-mark set selected.

  The unmarked-entry table already sums over the choice of its entry.  In
  the marked-entry table the entry label is fixed, so multiplying by ``sz``
  and shifting by one selects that entry and records it as a mark.  The
  resulting polynomial coefficient counts all mark sets and entry choices
  on the child's labeled vertex set; coefficient zero is discarded because
  a child block in the marked tower must contain a selected mark.
  """
  contracted = {}
  for em_c in (0, 1):
    for (hv, counts), (wc, sc, open_sums) in \
        _ttd_W_f1q_optional(sz, em_c, depth + 1).items():
      a_h = sum(hv[:depth])
      b_h = hv[depth]
      a_c = a_h + sum(counts[:depth])
      if (1 if a_c > 0 else 0) != g_c:
        continue
      lm, lp, lmand = _ttd_lift_f1q(
          t_c, counts[:depth], b_h, a_h, counts[depth])
      key = (tuple(hv[:depth]), tuple(counts[:depth]))
      shift = 1 if em_c else 0
      scale = sz if em_c else 1
      mass = tuple(lm * x for x in wc)
      settled = _ff_poly_add(
          tuple(lm * x for x in sc),
          tuple(lmand * x for x in open_sums[depth]))
      opens = tuple(tuple(lp * x for x in open_sums[i])
                    for i in range(depth))
      _ttd_stat_poly_add(
          contracted, key, mass, settled, opens, scale=scale, shift=shift)
  # Every child is generated by at least one selected mark.  Removing the
  # constant coefficient here is the polynomial counterpart of mk >= 1 in
  # the fixed-mark allocator.
  out = {}
  for key, (mass, settled, opens) in contracted.items():
    mass = (0,) + tuple(mass[1:]) if mass else ()
    settled = (0,) + tuple(settled[1:]) if settled else ()
    opens = tuple((0,) + tuple(poly[1:]) if poly else ()
                  for poly in opens)
    if any(mass) or any(settled) or any(any(poly) for poly in opens):
      out[key] = (mass, settled, opens)
  return out

@lru_cache(None)
def _ttd_child_options_f1q_optional_inner_stratum(
    sz, depth, t_c, g_c, em_c, inner_sigma, inner_J, inner_sing):
  """One additive inner-root stratum of an optional child relation."""
  contracted = {}
  sub = _ttd_W_f1q_optional_stratum(
      sz, em_c, depth + 1, inner_sigma, inner_J, inner_sing)
  for (hv, counts), (wc, sc, open_sums) in sub.items():
    a_h = sum(hv[:depth])
    b_h = hv[depth]
    a_c = a_h + sum(counts[:depth])
    if (1 if a_c > 0 else 0) != g_c:
      continue
    lm, lp, lmand = _ttd_lift_f1q(
        t_c, counts[:depth], b_h, a_h, counts[depth])
    key = (tuple(hv[:depth]), tuple(counts[:depth]))
    shift = 1 if em_c else 0
    scale = sz if em_c else 1
    mass = tuple(lm * x for x in wc)
    settled = _ff_poly_add(
        tuple(lm * x for x in sc),
        tuple(lmand * x for x in open_sums[depth]))
    opens = tuple(tuple(lp * x for x in open_sums[i])
                  for i in range(depth))
    _ttd_stat_poly_add(
        contracted, key, mass, settled, opens, scale=scale, shift=shift)
  out = {}
  for key, (mass, settled, opens) in contracted.items():
    mass = (0,) + tuple(mass[1:]) if mass else ()
    settled = (0,) + tuple(settled[1:]) if settled else ()
    opens = tuple((0,) + tuple(poly[1:]) if poly else ()
                  for poly in opens)
    if any(mass) or any(settled) or any(any(poly) for poly in opens):
      out[key] = (mass, settled, opens)
  return out

@lru_cache(None)
def _ttd_children_f1q_optional(sz_tot, J, depth, tg):
  """Allocate labeled child blocks while carrying the mark polynomial."""
  zkey = ((0,) * depth, (0,) * depth)
  zstat = ((1,), (0,), tuple((0,) for _ in range(depth)))
  if J == 0:
    return {zkey: zstat} if sz_tot == 0 else {}
  states = {(sz_tot, zkey): zstat}
  for slot in range(J):
    nxt = {}
    t_c, g_c = tg[slot]
    for (szr, acc), (wm, ws, wo) in states.items():
      for sz in range(2, szr + 1):
        opts = _ttd_child_options_f1q_optional(
            sz, depth, t_c, g_c)
        if not opts:
          continue
        lfc = comb(szr, sz)
        for (hadd, cadd), (om, os, oo) in opts.items():
          ah, ac = acc
          nh = tuple(ah[i] + hadd[i] for i in range(depth))
          nc = tuple(ac[i] + cadd[i] for i in range(depth))
          mass = _ff_poly_mul(wm, om)
          settled = _ff_poly_add(
              _ff_poly_mul(ws, om), _ff_poly_mul(wm, os))
          opens = tuple(_ff_poly_add(
              _ff_poly_mul(wo[i], om), _ff_poly_mul(wm, oo[i]))
              for i in range(depth))
          _ttd_stat_poly_add(
              nxt, (szr - sz, (nh, nc)), mass, settled, opens, scale=lfc)
    states = nxt
  res = {}
  for (szr, acc), stat in states.items():
    if szr == 0:
      mass, settled, opens = stat
      _ttd_stat_poly_add(res, acc, mass, settled, opens)
  return res

def _ttd_W_f1q_optional_tasks(size, em):
  max_sigma = size - 1 if em else size
  for sigma in range(max_sigma + 1):
    for sing in range(size):
      if em:
        available = size - 1
        if sigma + sing > available:
          continue
        root_lf = comb(available, sigma) * comb(
            available - sigma, sing)
        sz_rem = available - sigma - sing
      else:
        ownfree = sing + 1
        if sigma + ownfree > size:
          continue
        root_lf = (comb(size, sigma) * comb(size - sigma, ownfree)
                   * ownfree)
        sz_rem = size - sigma - ownfree
      for J in range(size + 1):
        if sz_rem < 2 * J or (J == 0 and sz_rem != 0):
          continue
        yield (sigma, J, sing)

@lru_cache(None)
def _ttd_W_f1q_optional_stratum(size, em, depth, sigma, J, sing):
  if em:
    available = size - 1
    if sigma + sing > available:
      return {}
    root_lf = comb(available, sigma) * comb(
        available - sigma, sing)
    sz_rem = available - sigma - sing
  else:
    ownfree = sing + 1
    if sigma + ownfree > size:
      return {}
    root_lf = (comb(size, sigma) * comb(size - sigma, ownfree)
               * ownfree)
    sz_rem = size - sigma - ownfree
  if sz_rem < 2 * J or (J == 0 and sz_rem != 0):
    return {}
  m = 1 + sigma + sing + J
  tab = _ffd_M_orbit_table_f1q(m, J, sigma)
  if not tab:
    return {}
  fJ = math.factorial(J)
  tmp = {}
  for (qh, tg, fs), cnt in tab.items():
    combs = _ttd_children_f1qs_optional(sz_rem, J, depth, tg)
    if not combs:
      continue
    own_set_sum = fs[1]
    own_open_count = fs[2]
    own_open_sum = fs[3]
    for h in _sc_hists(qh, depth):
      hardways = math.factorial(qh)
      for x in h:
        hardways //= math.factorial(x)
      factor = root_lf * cnt * hardways
      if factor == 0:
        continue
      for counts, openways, own_sums in _ttd_open_stat_splits(
          own_open_count, own_open_sum, depth):
        for (hv, cv), (cw, cs, co) in combs.items():
          nh = tuple(h[i] + hv[i] for i in range(depth))
          nc = tuple(counts[i] + cv[i] for i in range(depth))
          mass = tuple(openways * x for x in cw)
          settled = tuple(openways * x for x in _ff_poly_add(
              cs, tuple(own_set_sum * x for x in cw)))
          opens = tuple(_ff_poly_add(
              tuple(openways * x for x in co[i]),
              tuple(own_sums[i] * x for x in cw))
              for i in range(depth))
          _ttd_stat_poly_add(
              tmp, (nh, nc), mass, settled, opens,
              scale=factor, shift=sigma)
  out = {}
  for state, (mass, settled, opens) in tmp.items():
    dm, ds, dos = [], [], [[] for _ in opens]
    for value in mass:
      q, r = divmod(value, fJ)
      assert r == 0, (size, em, depth, sigma, J, sing, state)
      dm.append(q)
    for value in settled:
      q, r = divmod(value, fJ)
      assert r == 0, (size, em, depth, sigma, J, sing, state)
      ds.append(q)
    for i, poly in enumerate(opens):
      for value in poly:
        q, r = divmod(value, fJ)
        assert r == 0, (size, em, depth, sigma, J, sing, state)
        dos[i].append(q)
    _ttd_stat_poly_add(
        out, state, tuple(dm), tuple(ds),
        tuple(tuple(poly) for poly in dos))
  return out

@lru_cache(None)
def _ttd_W_f1q_optional(size, em, depth):
  """All valid-mark counts in one complete one-label tower recurrence.

  If ``em`` is true, the entry is one distinguished selected mark and the
  polynomial records the other marks.  If false, the polynomial records all
  marks and the recurrence also sums over the unmarked entry choice, exactly
  matching the convention of ``_ttd_W_f1q(size, marks, 0, depth)``.
  """
  out = {}
  for sigma, J, sing in _ttd_W_f1q_optional_tasks(size, em):
    for state, (mass, settled, opens) in \
        _ttd_W_f1q_optional_stratum(
            size, em, depth, sigma, J, sing).items():
      _ttd_stat_poly_add(out, state, mass, settled, opens)
  return out

@lru_cache(None)
def _ttd_children_f1q(sz_tot, mk_tot, J, depth, freetot, tg):
  z = ((0,) * depth, (0,) * depth)
  if J == 0:
    return {z: (1, 0, (0,) * depth)} \
        if sz_tot == 0 and mk_tot == 0 else {}
  states = {(sz_tot, mk_tot, freetot, z): (1, 0, (0,) * depth)}
  for slot in range(J):
    nxt = {}
    t_c, g_c = tg[slot]
    for (szr, mkr, fr, acc), (wm, ws, wo) in states.items():
      for sz in range(2, szr + 1):
        for mk in range(1, min(mkr, sz) + 1):
          nf = sz - mk
          if nf > fr:
            continue
          for em_c in (0, 1):
            opts = _ttd_child_options_f1q(
                sz, mk, em_c, depth, t_c, g_c)
            if not opts:
              continue
            lfc = comb(fr, nf) * comb(mkr, mk)
            if em_c:
              lfc *= mk
            if lfc == 0:
              continue
            for (hadd, cadd), (om, os, oo) in opts.items():
              ah, ac = acc
              nh = tuple(ah[i] + hadd[i] for i in range(depth))
              nc = tuple(ac[i] + cadd[i] for i in range(depth))
              _ttd_stat_add(
                  nxt, (szr - sz, mkr - mk, fr - nf, (nh, nc)),
                  lfc * wm * om,
                  lfc * (ws * om + wm * os),
                  tuple(lfc * (wo[i] * om + wm * oo[i])
                        for i in range(depth)))
    states = nxt
  res = {}
  for (szr, mkr, _fr, acc), (mass, settled, opens) in states.items():
    if szr == 0 and mkr == 0:
      _ttd_stat_add(res, acc, mass, settled, opens)
  return res

def _ttd_children_f1q_bounded(sz_tot, mk_tot, J, depth, freetot, tg):
  """Memory-bounded outer child allocator for an independent top cell."""
  z = ((0,) * depth, (0,) * depth)
  if J == 0:
    return {z: (1, 0, (0,) * depth)} \
        if sz_tot == 0 and mk_tot == 0 else {}
  states = {(sz_tot, mk_tot, freetot, z): (1, 0, (0,) * depth)}
  for slot in range(J):
    nxt = {}
    t_c, g_c = tg[slot]
    for (szr, mkr, fr, acc), (wm, ws, wo) in states.items():
      for sz in range(2, szr + 1):
        for mk in range(1, min(mkr, sz) + 1):
          nf = sz - mk
          if nf > fr:
            continue
          for em_c in (0, 1):
            opts = _ttd_child_options_f1q_bounded(
                sz, mk, em_c, depth, t_c, g_c)
            if not opts:
              continue
            lfc = comb(fr, nf) * comb(mkr, mk)
            if em_c:
              lfc *= mk
            if lfc == 0:
              continue
            for (hadd, cadd), (om, os, oo) in opts.items():
              ah, ac = acc
              nh = tuple(ah[i] + hadd[i] for i in range(depth))
              nc = tuple(ac[i] + cadd[i] for i in range(depth))
              _ttd_stat_add(
                  nxt, (szr - sz, mkr - mk, fr - nf, (nh, nc)),
                  lfc * wm * om,
                  lfc * (ws * om + wm * os),
                  tuple(lfc * (wo[i] * om + wm * oo[i])
                        for i in range(depth)))
    states = nxt
  res = {}
  for (szr, mkr, _fr, acc), (mass, settled, opens) in states.items():
    if szr == 0 and mkr == 0:
      _ttd_stat_add(res, acc, mass, settled, opens)
  return res

def _ttd_W_f1q_one_terms(
    size, marks, em, depth, sigma, J, sing, focus_child_count=None):
  """Yield undivided contributions from one internal tower stratum."""
  ownmk = 1 if em else 0
  if not (0 <= sigma <= marks - ownmk and
          0 <= J <= marks - ownmk and 0 <= sing < size):
    return
  mk_rem = marks - ownmk - sigma
  if J == 0 and mk_rem != 0:
    return
  if J > 0 and mk_rem < J:
    return
  m = 1 + sigma + sing + J
  sz_rem = size - 1 - sigma - sing
  if sz_rem < 2 * J or (J == 0 and sz_rem != 0):
    return
  tab = (_ffd_M_orbit_table_f1q(m, J, sigma)
         if focus_child_count is None else
         _ffd_M_orbit_table_f1q_c(m, J, sigma, focus_child_count))
  if not tab:
    return
  ownfree = sing + (0 if em else 1)
  lf = comb(size - marks, ownfree) * comb(marks - ownmk, sigma)
  if not em:
    lf *= sing + 1
  if lf == 0:
    return
  freerem = size - marks - ownfree
  fJ = math.factorial(J)
  for (qh, tg, fs), cnt in tab.items():
    combs = _ttd_children_f1q(
        sz_rem, mk_rem, J, depth, freerem, tg)
    if not combs:
      continue
    own_set_sum = fs[1]
    own_open_count = fs[2]
    own_open_sum = fs[3]
    for h in _sc_hists(qh, depth):
      hardways = math.factorial(qh)
      for x in h:
        hardways //= math.factorial(x)
      factor = lf * cnt * hardways
      if factor == 0:
        continue
      for counts, openways, own_sums in _ttd_open_stat_splits(
          own_open_count, own_open_sum, depth):
        for (hv, cv), (cw, cs, co) in combs.items():
          nh = tuple(h[i] + hv[i] for i in range(depth))
          nc = tuple(counts[i] + cv[i] for i in range(depth))
          yield (
              (nh, nc), factor * openways * cw,
              factor * openways * (cs + cw * own_set_sum),
              tuple(factor * (openways * co[i] + cw * own_sums[i])
                    for i in range(depth)), fJ)

def _ttd_W_f1q_one(size, marks, em, depth, sigma, J, sing):
  """One internal tower stratum, consumed before the next is built."""
  out = {}
  tmp = {}
  fJ = math.factorial(J)
  for state, mass, settled, opens, divisor in _ttd_W_f1q_one_terms(
      size, marks, em, depth, sigma, J, sing):
    assert divisor == fJ
    _ttd_stat_add(tmp, state, mass, settled, opens)
  for state, (mass, settled, opens) in tmp.items():
    wm, rm = divmod(mass, fJ)
    ws, rs = divmod(settled, fJ)
    divided_opens = []
    for value in opens:
      q, r = divmod(value, fJ)
      assert r == 0, (size, marks, em, depth, state)
      divided_opens.append(q)
    assert rm == 0 and rs == 0, (size, marks, em, depth, state)
    _ttd_stat_add(out, state, wm, ws, tuple(divided_opens))
  return out

@lru_cache(None)
def _ttd_W_f1q(size, marks, em, depth):
  """Tower table with every degree (settled and open) quotiented out."""
  out = {}
  ownmk = 1 if em else 0
  for sigma in range(0, marks - ownmk + 1):
    for J in range(0, marks - ownmk + 1):
      for sing in range(0, size):
        for state, (mass, settled, opens) in _ttd_W_f1q_one(
            size, marks, em, depth, sigma, J, sing).items():
          _ttd_stat_add(out, state, mass, settled, opens)
  return out

def _ttd_fiber1q_top_stratum(n, s, sigma, J, sing):
  """One independent top-level summand of the complete one-label quotient."""
  p = s - 1
  mk_rem = p - sigma
  if not (0 <= sigma <= p and 1 <= J <= p and mk_rem >= J):
    return 0
  if not 0 <= sing < n:
    return 0
  m = 1 + sigma + sing + J
  sz_rem = n - 1 - sigma - sing
  if sz_rem < 2 * J:
    return 0
  tab = _ffd_R_orbit_table_f1q(m, J, sigma)
  if not tab:
    return 0
  freeavail = n - s
  lf = comb(freeavail, sing) * comb(p, sigma)
  if lf == 0:
    return 0
  freerem = freeavail - sing
  fJ = math.factorial(J)
  acc_psum = 0
  for (ts, fs), cnt in tab.items():
    tg = tuple((t, 0) for t in ts)
    own_sum = fs[1]
    for (_hv, _counts), (cw, cs, _opens) in _ttd_children_f1q(
        sz_rem, mk_rem, J, 0, freerem, tg).items():
      acc_psum += lf * cnt * (cs + cw * own_sum)
  q, r = divmod(acc_psum, fJ)
  assert r == 0, (n, s, sigma, J, sing)
  return q

def _ttd_fiber1q_top_stratum_c(
    n, s, sigma, J, sing, child_count, bounded=False):
  """One root child-count contribution to a one-label top stratum.

  In bounded mode the tower-child caches are released after each distinct
  target signature from the root table.  That signature is a complete
  additive summand, so cache release changes time only; it prevents a hard
  stratum from retaining every unrelated child table simultaneously.
  """
  p = s - 1
  mk_rem = p - sigma
  if not (0 <= sigma <= p and 1 <= J <= p and mk_rem >= J):
    return 0
  if not 0 <= sing < n:
    return 0
  m = 1 + sigma + sing + J
  sz_rem = n - 1 - sigma - sing
  if sz_rem < 2 * J:
    return 0
  tab = _ffd_R_orbit_table_f1q_c(m, J, sigma, child_count)
  if not tab:
    return 0
  freeavail = n - s
  lf = comb(freeavail, sing) * comb(p, sigma)
  if lf == 0:
    return 0
  freerem = freeavail - sing
  fJ = math.factorial(J)
  acc_psum = 0
  child_allocator = (_ttd_children_f1q_bounded
                     if bounded else _ttd_children_f1q)
  for (ts, fs), cnt in tab.items():
    tg = tuple((t, 0) for t in ts)
    own_sum = fs[1]
    for (_hv, _counts), (cw, cs, _opens) in child_allocator(
        sz_rem, mk_rem, J, 0, freerem, tg).items():
      acc_psum += lf * cnt * (cs + cw * own_sum)
    if bounded:
      _ttd_children_f1q.cache_clear()
      _ttd_child_options_f1q.cache_clear()
      _ttd_W_f1q.cache_clear()
  q, r = divmod(acc_psum, fJ)
  assert r == 0, (n, s, sigma, J, sing, child_count)
  return q

def _ttd_fiber1q_top_stratum_c_signature(
    n, s, sigma, J, sing, child_count, signature_index,
    bounded=True):
  """Undivided contribution of one root-table signature.

  A ``topc`` cell is a sum over the rows of its root orbit table followed
  by one common division by ``J!``.  Individual rows need not be divisible
  by that orbit factor, so this deliberately returns the numerator.  The
  parallel frontier driver checkpoints these integer numerators separately
  and performs the exact rational sum only after every sibling is present.
  This is a strictly finer additive partition of the hardest ``J >= 2``
  cells; it does not alter the orbit quotient.
  """
  p = s - 1
  mk_rem = p - sigma
  if not (0 <= sigma <= p and 1 <= J <= p and mk_rem >= J):
    return 0
  if not 0 <= sing < n:
    return 0
  m = 1 + sigma + sing + J
  sz_rem = n - 1 - sigma - sing
  if sz_rem < 2 * J:
    return 0
  tab = _ffd_R_orbit_table_f1q_c(m, J, sigma, child_count)
  rows = sorted(tab.items(), key=repr)
  if not 0 <= signature_index < len(rows):
    return 0
  (ts, fs), cnt = rows[signature_index]
  freeavail = n - s
  lf = comb(freeavail, sing) * comb(p, sigma)
  if lf == 0:
    return 0
  freerem = freeavail - sing
  child_allocator = (_ttd_children_f1q_bounded
                     if bounded else _ttd_children_f1q)
  tg = tuple((t, 0) for t in ts)
  own_sum = fs[1]
  acc_psum = 0
  for (_hv, _counts), (cw, cs, _opens) in child_allocator(
      sz_rem, mk_rem, J, 0, freerem, tg).items():
    acc_psum += lf * cnt * (cs + cw * own_sum)
  if bounded:
    _ttd_children_f1q.cache_clear()
    _ttd_child_options_f1q.cache_clear()
    _ttd_W_f1q.cache_clear()
  return acc_psum

def _ttd_fiber1q_top_signature_count(
    n, s, sigma, J, sing, child_count):
  """Number of independently checkpointable rows in a ``topc`` cell."""
  p = s - 1
  if not (0 <= sigma <= p and 1 <= J <= p and p - sigma >= J):
    return 0
  if not 0 <= sing < n:
    return 0
  m = 1 + sigma + sing + J
  if n - 1 - sigma - sing < 2 * J:
    return 0
  return len(_ffd_R_orbit_table_f1q_c(m, J, sigma, child_count))

def _ttd_fiber1q_top1_inner_stratum(
    n, s, sigma, sing, child_count, em_c,
    inner_sigma, inner_J, inner_sing, inner_child_count=None):
  """One nested-tower summand of a one-child top stratum.

  When the outer tower has one child, its label allocation is forced.  The
  remaining child-options table is additive over its internal
  ``(sigma,J,sing)`` strata, so these pieces may be checkpointed and summed
  without ever constructing the complete child table.
  """
  outer_J = 1
  p = s - 1
  mk_rem = p - sigma
  if not (0 <= sigma <= p and mk_rem >= outer_J and 0 <= sing < n):
    return 0
  m = 1 + sigma + sing + outer_J
  sz_rem = n - 1 - sigma - sing
  if sz_rem < 2:
    return 0
  tab = _ffd_R_orbit_table_f1q_c(
      m, outer_J, sigma, child_count)
  if not tab:
    return 0
  freeavail = n - s
  root_lf = comb(freeavail, sing) * comb(p, sigma)
  if root_lf == 0:
    return 0
  freerem = freeavail - sing
  nf = sz_rem - mk_rem
  if nf != freerem:
    return 0
  child_lf = 1
  if em_c:
    child_lf *= mk_rem
  acc_psum = 0
  for (ts, fs), cnt in tab.items():
    assert len(ts) == 1
    t_c = ts[0]
    own_sum = fs[1]
    opts = _ttd_child_options_f1q_one(
        sz_rem, mk_rem, em_c, 0, t_c, 0,
        inner_sigma, inner_J, inner_sing, inner_child_count)
    for (hadd, cadd), (cw, cs, _opens) in opts.items():
      assert hadd == () and cadd == ()
      acc_psum += root_lf * cnt * child_lf * (cs + cw * own_sum)
  return acc_psum

def _ttd_fiber1q_top_tasks(n, s):
  p = s - 1
  return tuple((sigma, J, sing)
               for sigma in range(p + 1)
               for J in range(1, p + 1)
               for sing in range(n)
               if p - sigma >= J
               and n - 1 - sigma - sing >= 2 * J)

def _ttd_fiber1q_base(n, s):
  p = s - 1
  total = 0
  for (ts, fs), cnt in _ffd_R_orbit_table_f1q(n, 0, p).items():
    assert ts == ()
    total += cnt * fs[1]
  return total

def count_labeled_s_core_fiber1_quotient(n, s, bounded=False):
  """Fully quotiented sum of one-extra-label fibers over labeled s-cores.

  With ``bounded=True`` the large recursive table values are released after
  each independent top-level stratum.  This trades repeated small-subproblem
  work for a substantially lower frontier peak without changing the sum.
  """
  p = s - 1
  if p < 1 or n < s:
    raise ValueError((n, s))
  total_psum = _ttd_fiber1q_base(n, s)
  for sigma, J, sing in _ttd_fiber1q_top_tasks(n, s):
    total_psum += _ttd_fiber1q_top_stratum(n, s, sigma, J, sing)
    if bounded:
      for fn in (_ttd_child_options_f1q, _ttd_children_f1q,
                 _ttd_W_f1q):
        fn.cache_clear()
  return count_labeled_reducible_strong(2) * total_psum

def _ttd_core_fiber1_optional_tasks(n):
  """Root strata whose sum is the fused one-label core polynomial."""
  available = n - 1
  for sigma in range(available + 1):
    for sing in range(available - sigma + 1):
      sz_rem = available - sigma - sing
      for J in range(n + 1):
        if sz_rem < 2 * J or (J == 0 and sz_rem != 0):
          continue
        yield (sigma, J, sing)

@lru_cache(None)
def _ttd_core_fiber1_optional_signature_rows(m, J, sigma):
  """Root rows aggregated by the only statistics consumed downstream."""
  grouped = {}
  for (ts, fs), cnt in _ffd_R_orbit_table_f1q(m, J, sigma).items():
    key = (ts, fs[1])
    grouped[key] = grouped.get(key, 0) + cnt
  return tuple(sorted(grouped.items()))

@lru_cache(None)
def _ttd_core_fiber1_optional_signature_rows_c(
    m, J, sigma, focus_child_count):
  """One additive focus-child layer of the optional-root signatures.

  ``_ffd_R_orbit_table_f1q`` is the sum of independent child-count layers.
  Keeping the layer exposed prevents the largest order-10 root tables from
  coexisting in memory.  Downstream use is linear in each signature weight,
  so summing these rows gives exactly the unsplit table, including when the
  same signature occurs in several layers.
  """
  grouped = {}
  for (ts, fs), cnt in _ffd_R_orbit_table_f1q_c(
      m, J, sigma, focus_child_count).items():
    key = (ts, fs[1])
    grouped[key] = grouped.get(key, 0) + cnt
  return tuple(sorted(grouped.items()))

def _ttd_core_fiber1_optional_signature_count(n, sigma, J, sing):
  available = n - 1
  if not (0 <= sigma <= available and 0 <= sing <= available - sigma):
    return 0
  sz_rem = available - sigma - sing
  if sz_rem < 2 * J or (J == 0 and sz_rem != 0):
    return 0
  m = 1 + sigma + sing + J
  return len(_ttd_core_fiber1_optional_signature_rows(m, J, sigma))

def _ttd_core_fiber1_optional_signature_count_c(
    n, sigma, J, sing, focus_child_count):
  """Number of root signatures in one focus-child layer."""
  available = n - 1
  if not (0 <= sigma <= available and 0 <= sing <= available - sigma):
    return 0
  sz_rem = available - sigma - sing
  if sz_rem < 2 * J or (J == 0 and sz_rem != 0):
    return 0
  m = 1 + sigma + sing + J
  if not 0 <= focus_child_count < m:
    return 0
  return len(_ttd_core_fiber1_optional_signature_rows_c(
      m, J, sigma, focus_child_count))

@lru_cache(None)
def _ttd_core_fiber1_optional_signature_numerator(
    n, sigma, J, sing, signature_index, bounded=False):
  """One root-signature numerator; the common ``J!`` is not divided."""
  available = n - 1
  sz_rem = available - sigma - sing
  root_lf = comb(available, sigma) * comb(
      available - sigma, sing)
  m = 1 + sigma + sing + J
  rows = _ttd_core_fiber1_optional_signature_rows(m, J, sigma)
  if not 0 <= signature_index < len(rows):
    raise IndexError((n, sigma, J, sing, signature_index))
  (ts, own_sum), cnt = rows[signature_index]
  tg = tuple((t, 0) for t in ts)
  numerator = (0,)
  for (_hv, _counts), (mass, settled, _opens) in \
      _ttd_children_f1q_optional(sz_rem, J, 0, tg).items():
    poly = _ff_poly_add(
        settled, tuple(own_sum * x for x in mass))
    numerator = _ff_poly_add(numerator, poly, root_lf * cnt)
  result = _ttd_poly_shift(numerator, sigma)
  if bounded:
    for fn in (_ttd_child_options_f1q_optional,
               _ttd_children_f1q_optional, _ttd_W_f1q_optional):
      fn.cache_clear()
  return tuple(count_labeled_reducible_strong(2) * x for x in result)

@lru_cache(None)
def _ttd_core_fiber1_optional_signature_numerator_c(
    n, sigma, J, sing, focus_child_count, signature_index,
    bounded=False):
  """One focus-child layer of one root-signature numerator."""
  available = n - 1
  sz_rem = available - sigma - sing
  root_lf = comb(available, sigma) * comb(
      available - sigma, sing)
  m = 1 + sigma + sing + J
  rows = _ttd_core_fiber1_optional_signature_rows_c(
      m, J, sigma, focus_child_count)
  if not 0 <= signature_index < len(rows):
    raise IndexError((n, sigma, J, sing, focus_child_count,
                      signature_index))
  (ts, own_sum), cnt = rows[signature_index]
  tg = tuple((t, 0) for t in ts)
  numerator = (0,)
  for (_hv, _counts), (mass, settled, _opens) in \
      _ttd_children_f1q_optional(sz_rem, J, 0, tg).items():
    poly = _ff_poly_add(settled, tuple(own_sum * x for x in mass))
    numerator = _ff_poly_add(numerator, poly, root_lf * cnt)
  result = _ttd_poly_shift(numerator, sigma)
  if bounded:
    for fn in (_ttd_child_options_f1q_optional,
               _ttd_children_f1q_optional, _ttd_W_f1q_optional):
      fn.cache_clear()
  return tuple(count_labeled_reducible_strong(2) * x for x in result)

@lru_cache(None)
def _ttd_core_fiber1_optional_stratum_numerator_c(
    n, sigma, J, sing, focus_child_count, bounded=False):
  """All signatures in one additive root focus-child layer.

  This returns the numerator before the common ``J!`` division.  A single
  layer need not itself be divisible by ``J!``; callers sum every layer and
  divide once, exactly as :func:`_ttd_core_fiber1_optional_stratum` does.
  """
  m = 1 + sigma + sing + J
  rows = _ttd_core_fiber1_optional_signature_rows_c(
      m, J, sigma, focus_child_count)
  numerator = (0,)
  for signature_index in range(len(rows)):
    numerator = _ff_poly_add(
        numerator, _ttd_core_fiber1_optional_signature_numerator_c(
            n, sigma, J, sing, focus_child_count,
            signature_index, bounded=False))
  if bounded:
    for fn in (_ttd_core_fiber1_optional_signature_rows_c,
               _ffd_R_orbit_table_f1q_c,
               _ttd_child_options_f1q_optional,
               _ttd_children_f1q_optional, _ttd_W_f1q_optional):
      fn.cache_clear()
  return numerator

@lru_cache(None)
def _ttd_core_fiber1_optional_stratum_numerator_c_f1qs(
    n, sigma, J, sing, focus_child_count, bounded=False):
  """One root layer evaluated directly in the statistic quotient.

  For a fixed target signature ``ts``, summing the legacy rows gives

  ``count * child.settled + sum(own_sum) * child.mass``.

  Thus neither the individual root rows nor their degree multisets are
  required.  This is exactly the same numerator as
  :func:`_ttd_core_fiber1_optional_stratum_numerator_c`.
  """
  available = n - 1
  sz_rem = available - sigma - sing
  root_lf = comb(available, sigma) * comb(
      available - sigma, sing)
  m = 1 + sigma + sing + J
  tab = _ffd_R_orbit_table_f1qs_c(
      m, J, sigma, focus_child_count)
  numerator = (0,)
  for ts, (count, own_sum, return_sum) in tab.items():
    assert return_sum == 0
    tg = tuple((t, 0) for t in ts)
    for (_hv, _counts), (mass, settled, _opens) in \
        _ttd_children_f1qs_optional(sz_rem, J, 0, tg).items():
      poly = _ff_poly_add(
          tuple(count * x for x in settled),
          tuple(own_sum * x for x in mass))
      numerator = _ff_poly_add(numerator, poly, root_lf)
  result = _ttd_poly_shift(numerator, sigma)
  if bounded:
    for fn in (_ffd_R_orbit_table_f1qs_c,
               _ffd_levelG_f1qs_c, _ffd_levelG_f1qs,
               _ffd_mapped_slot_f1qs,
               _ttd_child_options_f1qs_optional_many,
               _ttd_child_options_f1qs_optional,
               _ttd_children_f1qs_optional,
               _ttd_W_f1qs_optional_stratum_c):
      fn.cache_clear()
    _ffdp_stat_tree.cache_clear()
    _ffdp_solve_stat_c0.cache_clear()
    _ff_state.clear()
  return tuple(count_labeled_reducible_strong(2) * x for x in result)


@lru_cache(None)
def _ttd_core_fiber1_optional_signature_rows_c_f1qs(
    m, J, sigma, focus_child_count):
  """Deterministic root-signature rows in the statistic quotient."""
  return tuple(sorted(_ffd_R_orbit_table_f1qs_c(
      m, J, sigma, focus_child_count).items()))


def _ttd_core_fiber1_optional_signature_count_c_f1qs(
    n, sigma, J, sing, focus_child_count):
  """Number of additive quotient rows in one root focus layer."""
  m = 1 + sigma + sing + J
  return len(_ttd_core_fiber1_optional_signature_rows_c_f1qs(
      m, J, sigma, focus_child_count))


@lru_cache(None)
def _ttd_core_fiber1_optional_signature_numerator_c_f1qs(
    n, sigma, J, sing, focus_child_count, signature_index,
    bounded=False):
  """One additive root target-signature numerator in the quotient.

  Summing these rows over ``signature_index`` reproduces
  :func:`_ttd_core_fiber1_optional_stratum_numerator_c_f1qs`.  Exposing this
  boundary makes the last wide order-10 cells independently checkpointable.
  """
  available = n - 1
  sz_rem = available - sigma - sing
  root_lf = comb(available, sigma) * comb(
      available - sigma, sing)
  m = 1 + sigma + sing + J
  rows = _ttd_core_fiber1_optional_signature_rows_c_f1qs(
      m, J, sigma, focus_child_count)
  if not 0 <= signature_index < len(rows):
    raise IndexError((n, sigma, J, sing, focus_child_count,
                      signature_index))
  ts, (count, own_sum, return_sum) = rows[signature_index]
  assert return_sum == 0
  tg = tuple((t, 0) for t in ts)
  numerator = (0,)
  for (_hv, _counts), (mass, settled, _opens) in \
      _ttd_children_f1qs_optional(sz_rem, J, 0, tg).items():
    poly = _ff_poly_add(
        tuple(count * x for x in settled),
        tuple(own_sum * x for x in mass))
    numerator = _ff_poly_add(numerator, poly, root_lf)
  result = _ttd_poly_shift(numerator, sigma)
  if bounded:
    for fn in (_ttd_core_fiber1_optional_signature_rows_c_f1qs,
               _ffd_R_orbit_table_f1qs_c,
               _ffd_levelG_f1qs_c, _ffd_levelG_f1qs,
               _ffd_mapped_slot_f1qs,
               _ttd_child_options_f1qs_optional_many,
               _ttd_child_options_f1qs_optional,
               _ttd_children_f1qs_optional,
               _ttd_W_f1qs_optional_stratum_c):
      fn.cache_clear()
    _ffdp_stat_tree.cache_clear()
    _ffdp_solve_stat_c0.cache_clear()
    _ff_state.clear()
  return tuple(count_labeled_reducible_strong(2) * x for x in result)


@lru_cache(None)
def _ttd_core_fiber1_optional_signature_composition_numerator_c_f1qs(
    n, sigma, J, sing, focus_child_count, signature_index,
    child_sizes, bounded=False):
  """One ordered child-size summand of a quotient root signature."""
  child_sizes = tuple(child_sizes)
  available = n - 1
  sz_rem = available - sigma - sing
  if (len(child_sizes) != J or sum(child_sizes) != sz_rem
      or any(size < 2 for size in child_sizes)):
    raise ValueError((n, sigma, J, sing, child_sizes))
  root_lf = comb(available, sigma) * comb(
      available - sigma, sing)
  m = 1 + sigma + sing + J
  rows = _ttd_core_fiber1_optional_signature_rows_c_f1qs(
      m, J, sigma, focus_child_count)
  if not 0 <= signature_index < len(rows):
    raise IndexError((n, sigma, J, sing, focus_child_count,
                      signature_index))
  ts, (count, own_sum, return_sum) = rows[signature_index]
  assert return_sum == 0
  tg = tuple((t, 0) for t in ts)
  numerator = (0,)
  for (_hv, _counts), (mass, settled, _opens) in \
      _ttd_children_f1qs_optional_composition(
          child_sizes, 0, tg).items():
    poly = _ff_poly_add(
        tuple(count * x for x in settled),
        tuple(own_sum * x for x in mass))
    numerator = _ff_poly_add(numerator, poly, root_lf)
  result = _ttd_poly_shift(numerator, sigma)
  if bounded:
    # Keep the small immutable root-signature row table alive while a
    # checkpoint driver evaluates sibling compositions.  Reconstructing it
    # dominated wall time at order 11; the large recursive tables below are
    # still cleared after every cell.
    for fn in (_ttd_children_f1qs_optional_composition,
               _ffd_R_orbit_table_f1qs_c,
               _ffd_levelG_f1qs_c, _ffd_levelG_f1qs,
               _ffd_mapped_slot_f1qs,
               _ttd_child_options_f1qs_optional_many,
               _ttd_child_options_f1qs_optional,
               _ttd_children_f1qs_optional,
               _ttd_W_f1qs_optional_stratum_c):
      fn.cache_clear()
    _ffdp_stat_tree.cache_clear()
    _ffdp_solve_stat_c0.cache_clear()
    _ff_state.clear()
  return tuple(count_labeled_reducible_strong(2) * x for x in result)


@lru_cache(None)
def _ttd_core_fiber0_optional_signature_composition_numerator_c_f1qs(
    n, sigma, J, sing, focus_child_count, signature_index,
    child_sizes, bounded=False):
  """Zero-extra analogue retaining only the quotient mass polynomial.

  At extra count zero every settled-degree atom is
  ``W(1) * (2**1-1)**degree = 1``.  Consequently the derivative-like
  ``settled`` and ``opens`` statistics used by the one-extra fiber vanish
  from the root functional; only ``count * mass`` remains.
  """
  child_sizes = tuple(child_sizes)
  available = n - 1
  sz_rem = available - sigma - sing
  if (len(child_sizes) != J or sum(child_sizes) != sz_rem
      or any(size < 2 for size in child_sizes)):
    raise ValueError((n, sigma, J, sing, child_sizes))
  root_lf = comb(available, sigma) * comb(
      available - sigma, sing)
  m = 1 + sigma + sing + J
  rows = _ttd_core_fiber1_optional_signature_rows_c_f1qs(
      m, J, sigma, focus_child_count)
  if not 0 <= signature_index < len(rows):
    raise IndexError((n, sigma, J, sing, focus_child_count,
                      signature_index))
  ts, (count, _own_sum, return_sum) = rows[signature_index]
  assert return_sum == 0
  tg = tuple((t, 0) for t in ts)
  numerator = (0,)
  for (_hv, _counts), (mass, _settled, _opens) in \
      _ttd_children_f1qs_optional_composition(
          child_sizes, 0, tg).items():
    numerator = _ff_poly_add(
        numerator, tuple(count * x for x in mass), root_lf)
  result = _ttd_poly_shift(numerator, sigma)
  if bounded:
    # See the one-extra composition routine above: the signature rows are
    # shared read-only metadata for sibling cells, not the memory-heavy
    # recursive state that bounded mode is intended to release.
    for fn in (_ttd_children_f1qs_optional_composition,
               _ffd_R_orbit_table_f1qs_c,
               _ffd_levelG_f1qs_c, _ffd_levelG_f1qs,
               _ffd_mapped_slot_f1qs,
               _ttd_children_f1qs_optional,
               _ttd_W_f1qs_optional_stratum_c):
      fn.cache_clear()
    _ffdp_stat_tree.cache_clear()
    _ffdp_solve_stat_c0.cache_clear()
    _ff_state.clear()
  return result


@lru_cache(None)
def _ttd_core_fiber0_optional_signature_numerator_c_f1qs(
    n, sigma, J, sing, focus_child_count, signature_index,
    bounded=False):
  """Sum every ordered child-size composition of one zero-extra row."""
  sz_rem = n - 1 - sigma - sing
  result = (0,)
  for child_sizes in _ttd_child_size_compositions(sz_rem, J):
    result = _ff_poly_add(
        result,
        _ttd_core_fiber0_optional_signature_composition_numerator_c_f1qs(
            n, sigma, J, sing, focus_child_count, signature_index,
            child_sizes, bounded=bounded))
  return result


@lru_cache(None)
def _ttd_core_fiber0_optional_stratum_numerator_c_f1qs(
    n, sigma, J, sing, focus_child_count, bounded=False):
  """One zero-extra root focus layer before its common ``J!`` division."""
  count = _ttd_core_fiber1_optional_signature_count_c_f1qs(
      n, sigma, J, sing, focus_child_count)
  result = (0,)
  for signature_index in range(count):
    result = _ff_poly_add(
        result,
        _ttd_core_fiber0_optional_signature_numerator_c_f1qs(
            n, sigma, J, sing, focus_child_count, signature_index,
            bounded=bounded))
  return result


def count_labeled_core_fiber0_optional_f1qs(n, bounded=True):
  """Optional-mark polynomial for zero-extra cores via the quotient.

  Coefficient ``p`` is ``C(n-1,p) * count_labeled_s_cores(n,p+1)``.
  The implementation is a low-memory reference constructor; checkpointed
  frontier drivers may split the same additive rows and compositions.
  """
  if n < 2:
    raise ValueError(n)
  total = (0,)
  for sigma, J, sing in _ttd_core_fiber1_optional_tasks(n):
    numerator = (0,)
    m = 1 + sigma + sing + J
    for focus_child_count in range(m):
      numerator = _ff_poly_add(
          numerator,
          _ttd_core_fiber0_optional_stratum_numerator_c_f1qs(
              n, sigma, J, sing, focus_child_count,
              bounded=bounded))
    divided = []
    for value in numerator:
      quotient, remainder = divmod(value, math.factorial(J))
      assert remainder == 0, (n, sigma, J, sing)
      divided.append(quotient)
    total = _ff_poly_add(total, tuple(divided))
  return total

def _ttd_core_fiber1_optional_signature_inner_tasks(n, sigma, sing):
  """Inner child-root strata for an outer one-child signature."""
  sz_rem = n - 1 - sigma - sing
  for em_c in (0, 1):
    for inner_sigma, inner_J, inner_sing in \
        _ttd_W_f1q_optional_tasks(sz_rem, em_c):
      yield (em_c, inner_sigma, inner_J, inner_sing)

@lru_cache(None)
def _ttd_core_fiber1_optional_signature_inner_numerator(
    n, sigma, sing, signature_index, em_c,
    inner_sigma, inner_J, inner_sing, bounded=False):
  """One inner-tower summand of an outer ``J=1`` signature numerator."""
  J = 1
  available = n - 1
  sz_rem = available - sigma - sing
  root_lf = comb(available, sigma) * comb(
      available - sigma, sing)
  m = 1 + sigma + sing + J
  rows = _ttd_core_fiber1_optional_signature_rows(m, J, sigma)
  if not 0 <= signature_index < len(rows):
    raise IndexError((n, sigma, sing, signature_index))
  (ts, own_sum), cnt = rows[signature_index]
  assert len(ts) == 1
  t_c = ts[0]
  opts = _ttd_child_options_f1q_optional_inner_stratum(
      sz_rem, 0, t_c, 0, em_c,
      inner_sigma, inner_J, inner_sing)
  numerator = (0,)
  for (_hv, _counts), (mass, settled, _opens) in opts.items():
    poly = _ff_poly_add(
        settled, tuple(own_sum * x for x in mass))
    numerator = _ff_poly_add(numerator, poly, root_lf * cnt)
  result = _ttd_poly_shift(numerator, sigma)
  if bounded:
    for fn in (_ttd_child_options_f1q_optional_inner_stratum,
               _ttd_W_f1q_optional_stratum,
               _ttd_child_options_f1q_optional,
               _ttd_children_f1q_optional, _ttd_W_f1q_optional):
      fn.cache_clear()
  return tuple(count_labeled_reducible_strong(2) * x for x in result)

@lru_cache(None)
def _ttd_W_f1q_optional_stratum_c(
    size, em, depth, sigma, J, sing, focus_child_count):
  """One focus-child layer of ``_ttd_W_f1q_optional_stratum``."""
  if em:
    available = size - 1
    if sigma + sing > available:
      return {}
    root_lf = comb(available, sigma) * comb(available - sigma, sing)
    sz_rem = available - sigma - sing
  else:
    ownfree = sing + 1
    if sigma + ownfree > size:
      return {}
    root_lf = (comb(size, sigma) * comb(size - sigma, ownfree)
               * ownfree)
    sz_rem = size - sigma - ownfree
  if sz_rem < 2 * J or (J == 0 and sz_rem != 0):
    return {}
  m = 1 + sigma + sing + J
  if not 0 <= focus_child_count <= m:
    return {}
  tab = _ffd_M_orbit_table_f1q_c(
      m, J, sigma, focus_child_count)
  if not tab:
    return {}
  fJ = math.factorial(J)
  tmp = {}
  for (qh, tg, fs), cnt in tab.items():
    combs = _ttd_children_f1q_optional(sz_rem, J, depth, tg)
    if not combs:
      continue
    own_set_sum = fs[1]
    own_open_count = fs[2]
    own_open_sum = fs[3]
    for h in _sc_hists(qh, depth):
      hardways = math.factorial(qh)
      for x in h:
        hardways //= math.factorial(x)
      factor = root_lf * cnt * hardways
      if factor == 0:
        continue
      for counts, openways, own_sums in _ttd_open_stat_splits(
          own_open_count, own_open_sum, depth):
        for (hv, cv), (cw, cs, co) in combs.items():
          nh = tuple(h[i] + hv[i] for i in range(depth))
          nc = tuple(counts[i] + cv[i] for i in range(depth))
          mass = tuple(openways * x for x in cw)
          settled = tuple(openways * x for x in _ff_poly_add(
              cs, tuple(own_set_sum * x for x in cw)))
          opens = tuple(_ff_poly_add(
              tuple(openways * x for x in co[i]),
              tuple(own_sums[i] * x for x in cw))
              for i in range(depth))
          _ttd_stat_poly_add(
              tmp, (nh, nc), mass, settled, opens,
              scale=factor, shift=sigma)
  out = {}
  for state, (mass, settled, opens) in tmp.items():
    dm, ds, dos = [], [], [[] for _ in opens]
    for value in mass:
      q, r = divmod(value, fJ)
      assert r == 0, (size, em, depth, sigma, J, sing, state)
      dm.append(q)
    for value in settled:
      q, r = divmod(value, fJ)
      assert r == 0, (size, em, depth, sigma, J, sing, state)
      ds.append(q)
    for i, poly in enumerate(opens):
      for value in poly:
        q, r = divmod(value, fJ)
        assert r == 0, (size, em, depth, sigma, J, sing, state)
        dos[i].append(q)
    _ttd_stat_poly_add(
        out, state, tuple(dm), tuple(ds),
        tuple(tuple(poly) for poly in dos))
  return out

@lru_cache(None)
def _ttd_child_options_f1q_optional_inner_stratum_c(
    sz, depth, t_c, g_c, em_c,
    inner_sigma, inner_J, inner_sing, focus_child_count):
  """One focus-child layer of an optional inner-root stratum."""
  contracted = {}
  sub = _ttd_W_f1q_optional_stratum_c(
      sz, em_c, depth + 1, inner_sigma, inner_J, inner_sing,
      focus_child_count)
  for (hv, counts), (wc, sc, open_sums) in sub.items():
    a_h = sum(hv[:depth])
    b_h = hv[depth]
    a_c = a_h + sum(counts[:depth])
    if (1 if a_c > 0 else 0) != g_c:
      continue
    lm, lp, lmand = _ttd_lift_f1q(
        t_c, counts[:depth], b_h, a_h, counts[depth])
    key = (tuple(hv[:depth]), tuple(counts[:depth]))
    shift = 1 if em_c else 0
    scale = sz if em_c else 1
    mass = tuple(lm * x for x in wc)
    settled = _ff_poly_add(
        tuple(lm * x for x in sc),
        tuple(lmand * x for x in open_sums[depth]))
    opens = tuple(tuple(lp * x for x in open_sums[i])
                  for i in range(depth))
    _ttd_stat_poly_add(
        contracted, key, mass, settled, opens, scale=scale, shift=shift)
  out = {}
  for key, (mass, settled, opens) in contracted.items():
    mass = (0,) + tuple(mass[1:]) if mass else ()
    settled = (0,) + tuple(settled[1:]) if settled else ()
    opens = tuple((0,) + tuple(poly[1:]) if poly else ()
                  for poly in opens)
    if any(mass) or any(settled) or any(any(poly) for poly in opens):
      out[key] = (mass, settled, opens)
  return out

@lru_cache(None)
def _ttd_core_fiber1_optional_signature_inner_numerator_c(
    n, sigma, sing, focus_child_count, signature_index, em_c,
    inner_sigma, inner_J, inner_sing, inner_focus_child_count,
    bounded=False):
  """Two-level focus-child summand of an outer one-child numerator."""
  J = 1
  available = n - 1
  sz_rem = available - sigma - sing
  root_lf = comb(available, sigma) * comb(available - sigma, sing)
  m = 1 + sigma + sing + J
  rows = _ttd_core_fiber1_optional_signature_rows_c(
      m, J, sigma, focus_child_count)
  if not 0 <= signature_index < len(rows):
    raise IndexError((n, sigma, sing, focus_child_count, signature_index))
  (ts, own_sum), cnt = rows[signature_index]
  assert len(ts) == 1
  t_c = ts[0]
  opts = _ttd_child_options_f1q_optional_inner_stratum_c(
      sz_rem, 0, t_c, 0, em_c,
      inner_sigma, inner_J, inner_sing, inner_focus_child_count)
  numerator = (0,)
  for (_hv, _counts), (mass, settled, _opens) in opts.items():
    poly = _ff_poly_add(settled, tuple(own_sum * x for x in mass))
    numerator = _ff_poly_add(numerator, poly, root_lf * cnt)
  result = _ttd_poly_shift(numerator, sigma)
  if bounded:
    for fn in (_ttd_child_options_f1q_optional_inner_stratum_c,
               _ttd_W_f1q_optional_stratum_c,
               _ttd_child_options_f1q_optional,
               _ttd_children_f1q_optional, _ttd_W_f1q_optional):
      fn.cache_clear()
  return tuple(count_labeled_reducible_strong(2) * x for x in result)

@lru_cache(None)
def _ttd_W_f1qs_optional_stratum_c(
    size, em, depth, sigma, J, sing, focus_child_count):
  """One optional stratum built directly in the statistic quotient.

  The returned interface is identical to
  :func:`_ttd_W_f1q_optional_stratum_c`; only its internal focus-forest
  representation differs.
  """
  if em:
    available = size - 1
    if sigma + sing > available:
      return {}
    root_lf = comb(available, sigma) * comb(available - sigma, sing)
    sz_rem = available - sigma - sing
  else:
    ownfree = sing + 1
    if sigma + ownfree > size:
      return {}
    root_lf = (comb(size, sigma) * comb(size - sigma, ownfree)
               * ownfree)
    sz_rem = size - sigma - ownfree
  if sz_rem < 2 * J or (J == 0 and sz_rem != 0):
    return {}
  m = 1 + sigma + sing + J
  if not 0 <= focus_child_count <= m:
    return {}
  tab = _ffd_M_orbit_table_f1qs_c(
      m, J, sigma, focus_child_count)
  if not tab:
    return {}
  fJ = math.factorial(J)
  tmp = {}
  for (qh, tg, _own_set_count, own_open_count), stat in tab.items():
    count, own_set_sum, own_open_sum = stat
    combs = _ttd_children_f1q_optional(sz_rem, J, depth, tg)
    if not combs:
      continue
    for h in _sc_hists(qh, depth):
      hardways = math.factorial(qh)
      for x in h:
        hardways //= math.factorial(x)
      base = root_lf * hardways
      if base == 0:
        continue
      for counts, openways, own_sums in _ttd_open_stat_splits(
          own_open_count, own_open_sum, depth):
        for (hv, cv), (cw, cs, co) in combs.items():
          nh = tuple(h[i] + hv[i] for i in range(depth))
          nc = tuple(counts[i] + cv[i] for i in range(depth))
          mass = tuple(openways * count * x for x in cw)
          settled = _ff_poly_add(
              tuple(openways * count * x for x in cs),
              tuple(openways * own_set_sum * x for x in cw))
          opens = tuple(_ff_poly_add(
              tuple(openways * count * x for x in co[i]),
              tuple(own_sums[i] * x for x in cw))
              for i in range(depth))
          _ttd_stat_poly_add(
              tmp, (nh, nc), mass, settled, opens,
              scale=base, shift=sigma)
  out = {}
  for state, (mass, settled, opens) in tmp.items():
    dm, ds, dos = [], [], [[] for _ in opens]
    for value in mass:
      quotient, remainder = divmod(value, fJ)
      assert remainder == 0, (size, em, depth, sigma, J, sing, state)
      dm.append(quotient)
    for value in settled:
      quotient, remainder = divmod(value, fJ)
      assert remainder == 0, (size, em, depth, sigma, J, sing, state)
      ds.append(quotient)
    for i, poly in enumerate(opens):
      for value in poly:
        quotient, remainder = divmod(value, fJ)
        assert remainder == 0, (size, em, depth, sigma, J, sing, state)
        dos[i].append(quotient)
    _ttd_stat_poly_add(
        out, state, _ff_poly_add((), tuple(dm)),
        _ff_poly_add((), tuple(ds)),
        tuple(_ff_poly_add((), tuple(poly)) for poly in dos))
  # The direct quotient can encounter fewer syntactic summands than the
  # multiset route.  Canonicalize here so harmless trailing zeroes do not
  # leak through the otherwise identical public table interface.
  for state, (mass, settled, opens) in tuple(out.items()):
    out[state] = (_ff_poly_add((), mass), _ff_poly_add((), settled),
                  tuple(_ff_poly_add((), poly) for poly in opens))
  return out

@lru_cache(None)
def _ttd_child_options_f1qs_optional_many(
    sz, depth, g_c, t_values):
  """Several target lifts over one streamed optional-child construction.

  The expensive child strata are independent of ``t_c``; only the final
  lift coefficients depend on it.  Contracting a small tuple of targets in
  one pass is therefore exact and avoids rebuilding the same order-8+
  child table once per root signature.
  """
  t_values = tuple(sorted(set(t_values)))
  contracted = {t_c: {} for t_c in t_values}
  for em_c in (0, 1):
    for sigma, J, sing in _ttd_W_f1q_optional_tasks(sz, em_c):
      m = 1 + sigma + sing + J
      for focus_child_count in range(m + 1):
        sub = _ttd_W_f1qs_optional_stratum_c(
            sz, em_c, depth + 1, sigma, J, sing,
            focus_child_count)
        for (hv, counts), (wc, sc, open_sums) in sub.items():
          a_h = sum(hv[:depth])
          b_h = hv[depth]
          a_c = a_h + sum(counts[:depth])
          if (1 if a_c > 0 else 0) != g_c:
            continue
          key = (tuple(hv[:depth]), tuple(counts[:depth]))
          shift = 1 if em_c else 0
          scale = sz if em_c else 1
          for t_c in t_values:
            lm, lp, lmand = _ttd_lift_f1q(
                t_c, counts[:depth], b_h, a_h, counts[depth])
            mass = tuple(lm * x for x in wc)
            settled = _ff_poly_add(
                tuple(lm * x for x in sc),
                tuple(lmand * x for x in open_sums[depth]))
            opens = tuple(tuple(lp * x for x in open_sums[i])
                          for i in range(depth))
            _ttd_stat_poly_add(
                contracted[t_c], key, mass, settled, opens,
                scale=scale, shift=shift)
        # Only the contracted polynomial statistics survive this layer.
        # Dropping the complete stratum and its construction caches here is
        # essential: retaining all layers simultaneously recreates the
        # multiset path's order-10 memory wall even though every individual
        # layer is small.
        del sub
        for fn in (_ttd_W_f1qs_optional_stratum_c,
                   _ffd_M_orbit_table_f1qs_c,
                   _ffd_levelG_f1qs_c, _ffd_levelG_f1qs,
                   _ffd_mapped_slot_f1qs,
                   _ttd_child_options_f1q_optional,
                   _ttd_children_f1q_optional,
                   _ttd_W_f1q_optional):
          fn.cache_clear()
        _ffdp_stat_tree.cache_clear()
        _ffdp_solve_stat_c0.cache_clear()
        _ff_state.clear()
  all_out = {}
  for t_c, table in contracted.items():
    out = {}
    for key, (mass, settled, opens) in table.items():
      mass = (0,) + tuple(mass[1:]) if mass else ()
      settled = (0,) + tuple(settled[1:]) if settled else ()
      opens = tuple((0,) + tuple(poly[1:]) if poly else ()
                    for poly in opens)
      if any(mass) or any(settled) or any(any(poly) for poly in opens):
        out[key] = (mass, settled, opens)
    all_out[t_c] = out
  return all_out


@lru_cache(None)
def _ttd_child_options_f1qs_optional(sz, depth, t_c, g_c):
  """One optional child relation from a batched target lift.

  Targets 0 through 4 are the repeatedly shared frontier alphabet and are
  constructed together.  Larger parent targets remain exact via a singleton
  batch.  Keeping this batch independent of ``sz`` avoids constructing eleven
  unused target tables at order 9 when the parent needs only targets 1 and 2.
  """
  targets = (tuple(range(5)) if 0 <= t_c <= 4 else (t_c,))
  return _ttd_child_options_f1qs_optional_many(
      sz, depth, g_c, targets)[t_c]

@lru_cache(None)
def _ttd_children_f1qs_optional(sz_tot, J, depth, tg):
  """Allocate labeled optional children using quotiented child tables."""
  zkey = ((0,) * depth, (0,) * depth)
  zstat = ((1,), (0,), tuple((0,) for _ in range(depth)))
  if J == 0:
    return {zkey: zstat} if sz_tot == 0 else {}
  states = {(sz_tot, zkey): zstat}
  for slot in range(J):
    nxt = {}
    t_c, g_c = tg[slot]
    for (szr, acc), (wm, ws, wo) in states.items():
      for sz in range(2, szr + 1):
        opts = _ttd_child_options_f1qs_optional(
            sz, depth, t_c, g_c)
        if not opts:
          continue
        lfc = comb(szr, sz)
        for (hadd, cadd), (om, os, oo) in opts.items():
          ah, ac = acc
          nh = tuple(ah[i] + hadd[i] for i in range(depth))
          nc = tuple(ac[i] + cadd[i] for i in range(depth))
          mass = _ff_poly_mul(wm, om)
          settled = _ff_poly_add(
              _ff_poly_mul(ws, om), _ff_poly_mul(wm, os))
          opens = tuple(_ff_poly_add(
              _ff_poly_mul(wo[i], om), _ff_poly_mul(wm, oo[i]))
              for i in range(depth))
          _ttd_stat_poly_add(
              nxt, (szr - sz, (nh, nc)), mass, settled, opens,
              scale=lfc)
    states = nxt
  res = {}
  for (szr, acc), stat in states.items():
    if szr == 0:
      mass, settled, opens = stat
      _ttd_stat_poly_add(res, acc, mass, settled, opens)
  return res


@lru_cache(None)
def _ttd_child_size_compositions(sz_tot, J):
  """Ordered compositions of ``sz_tot`` into ``J`` parts of size at least 2."""
  if J == 0:
    return ((),) if sz_tot == 0 else ()
  out = []
  maximum = sz_tot - 2 * (J - 1)
  for first in range(2, maximum + 1):
    for rest in _ttd_child_size_compositions(sz_tot - first, J - 1):
      out.append((first,) + rest)
  return tuple(out)


@lru_cache(None)
def _ttd_children_f1qs_optional_composition(sizes, depth, tg):
  """One additive ordered child-size composition.

  Summing this table over :func:`_ttd_child_size_compositions` gives
  :func:`_ttd_children_f1qs_optional` exactly.  The sequential binomial
  factors retain the labeled allocation used by the unsplit recurrence.
  """
  if len(sizes) != len(tg) or any(size < 2 for size in sizes):
    return {}
  zkey = ((0,) * depth, (0,) * depth)
  zstat = ((1,), (0,), tuple((0,) for _ in range(depth)))
  states = {(sum(sizes), zkey): zstat}
  for slot, sz in enumerate(sizes):
    nxt = {}
    t_c, g_c = tg[slot]
    opts = _ttd_child_options_f1qs_optional(sz, depth, t_c, g_c)
    if not opts:
      return {}
    for (szr, acc), (wm, ws, wo) in states.items():
      if sz > szr:
        continue
      lfc = comb(szr, sz)
      for (hadd, cadd), (om, os, oo) in opts.items():
        ah, ac = acc
        nh = tuple(ah[i] + hadd[i] for i in range(depth))
        nc = tuple(ac[i] + cadd[i] for i in range(depth))
        mass = _ff_poly_mul(wm, om)
        settled = _ff_poly_add(
            _ff_poly_mul(ws, om), _ff_poly_mul(wm, os))
        opens = tuple(_ff_poly_add(
            _ff_poly_mul(wo[i], om), _ff_poly_mul(wm, oo[i]))
            for i in range(depth))
        _ttd_stat_poly_add(
            nxt, (szr - sz, (nh, nc)), mass, settled, opens,
            scale=lfc)
    states = nxt
  res = {}
  for (szr, acc), stat in states.items():
    if szr == 0:
      _ttd_stat_poly_add(res, acc, *stat)
  return res

@lru_cache(None)
def _ttd_child_options_f1qs_optional_inner_stratum_c_many(
    sz, depth, g_c, em_c,
    inner_sigma, inner_J, inner_sing, focus_child_count, t_values):
  """Contract several target lifts over one inner-root stratum."""
  t_values = tuple(sorted(set(t_values)))
  contracted = {t_c: {} for t_c in t_values}
  sub = _ttd_W_f1qs_optional_stratum_c(
      sz, em_c, depth + 1, inner_sigma, inner_J, inner_sing,
      focus_child_count)
  for (hv, counts), (wc, sc, open_sums) in sub.items():
    a_h = sum(hv[:depth])
    b_h = hv[depth]
    a_c = a_h + sum(counts[:depth])
    if (1 if a_c > 0 else 0) != g_c:
      continue
    key = (tuple(hv[:depth]), tuple(counts[:depth]))
    shift = 1 if em_c else 0
    scale = sz if em_c else 1
    for t_c in t_values:
      lm, lp, lmand = _ttd_lift_f1q(
          t_c, counts[:depth], b_h, a_h, counts[depth])
      mass = tuple(lm * x for x in wc)
      settled = _ff_poly_add(
          tuple(lm * x for x in sc),
          tuple(lmand * x for x in open_sums[depth]))
      opens = tuple(tuple(lp * x for x in open_sums[i])
                    for i in range(depth))
      _ttd_stat_poly_add(
          contracted[t_c], key, mass, settled, opens,
          scale=scale, shift=shift)
  all_out = {}
  for t_c, table in contracted.items():
    out = {}
    for key, (mass, settled, opens) in table.items():
      mass = (0,) + tuple(mass[1:]) if mass else ()
      settled = (0,) + tuple(settled[1:]) if settled else ()
      opens = tuple((0,) + tuple(poly[1:]) if poly else ()
                    for poly in opens)
      if any(mass) or any(settled) or any(any(poly) for poly in opens):
        out[key] = (mass, settled, opens)
    all_out[t_c] = out
  return all_out


@lru_cache(None)
def _ttd_child_options_f1qs_optional_inner_stratum_c(
    sz, depth, t_c, g_c, em_c,
    inner_sigma, inner_J, inner_sing, focus_child_count):
  """One target view of a batched optional inner-root stratum."""
  targets = (tuple(range(5)) if 0 <= t_c <= 4 else (t_c,))
  return _ttd_child_options_f1qs_optional_inner_stratum_c_many(
      sz, depth, g_c, em_c, inner_sigma, inner_J, inner_sing,
      focus_child_count, targets)[t_c]

@lru_cache(None)
def _ttd_core_fiber1_optional_signature_inner_numerator_c_f1qs(
    n, sigma, sing, focus_child_count, signature_index, em_c,
    inner_sigma, inner_J, inner_sing, inner_focus_child_count,
    bounded=False):
  """Two-level numerator using the direct sufficient-statistic quotient."""
  J = 1
  available = n - 1
  sz_rem = available - sigma - sing
  root_lf = comb(available, sigma) * comb(available - sigma, sing)
  m = 1 + sigma + sing + J
  rows = _ttd_core_fiber1_optional_signature_rows_c(
      m, J, sigma, focus_child_count)
  if not 0 <= signature_index < len(rows):
    raise IndexError((n, sigma, sing, focus_child_count, signature_index))
  (ts, own_sum), cnt = rows[signature_index]
  assert len(ts) == 1
  t_c = ts[0]
  opts = _ttd_child_options_f1qs_optional_inner_stratum_c(
      sz_rem, 0, t_c, 0, em_c,
      inner_sigma, inner_J, inner_sing, inner_focus_child_count)
  numerator = (0,)
  for (_hv, _counts), (mass, settled, _opens) in opts.items():
    poly = _ff_poly_add(settled, tuple(own_sum * x for x in mass))
    numerator = _ff_poly_add(numerator, poly, root_lf * cnt)
  result = _ttd_poly_shift(numerator, sigma)
  if bounded:
    for fn in (_ttd_child_options_f1qs_optional_inner_stratum_c,
               _ttd_child_options_f1qs_optional_inner_stratum_c_many,
               _ttd_W_f1qs_optional_stratum_c,
               _ffd_M_orbit_table_f1qs_c,
               _ffd_levelG_f1qs_c, _ffd_levelG_f1qs,
               _ffd_mapped_slot_f1qs,
               _ttd_children_f1q_optional,
               _ttd_child_options_f1q_optional,
               _ttd_W_f1q_optional):
      fn.cache_clear()
    _ffdp_stat_tree.cache_clear()
    _ffdp_solve_stat_c0.cache_clear()
    _ff_state.clear()
  return tuple(count_labeled_reducible_strong(2) * x for x in result)


@lru_cache(None)
def _ttd_core_fiber0_optional_signature_inner_numerator_c_f1qs(
    n, sigma, sing, focus_child_count, signature_index, em_c,
    inner_sigma, inner_J, inner_sing, inner_focus_child_count,
    bounded=False):
  """One inner-stratum summand of a zero-extra one-child root.

  The zero-extra functional consumes only the mass polynomial.  Summing
  these values over every inner optional-root stratum and focus-child layer
  exactly reproduces the corresponding composition numerator while keeping
  the large size-9 child relation out of memory.
  """
  J = 1
  available = n - 1
  sz_rem = available - sigma - sing
  root_lf = comb(available, sigma) * comb(
      available - sigma, sing)
  m = 1 + sigma + sing + J
  rows = _ttd_core_fiber1_optional_signature_rows_c_f1qs(
      m, J, sigma, focus_child_count)
  if not 0 <= signature_index < len(rows):
    raise IndexError((n, sigma, sing, focus_child_count, signature_index))
  ts, (count, _own_sum, return_sum) = rows[signature_index]
  assert return_sum == 0 and len(ts) == 1
  opts = _ttd_child_options_f1qs_optional_inner_stratum_c(
      sz_rem, 0, ts[0], 0, em_c,
      inner_sigma, inner_J, inner_sing, inner_focus_child_count)
  numerator = (0,)
  for (_hv, _counts), (mass, _settled, _opens) in opts.items():
    numerator = _ff_poly_add(
        numerator, tuple(count * x for x in mass), root_lf)
  result = _ttd_poly_shift(numerator, sigma)
  if bounded:
    # Retain the small contracted inner-stratum result for sibling outer
    # signatures with the same target.  The large construction tables are
    # still released immediately below.
    for fn in (_ttd_W_f1qs_optional_stratum_c,
               _ffd_M_orbit_table_f1qs_c,
               _ffd_levelG_f1qs_c, _ffd_levelG_f1qs,
               _ffd_mapped_slot_f1qs,
               _ttd_children_f1q_optional,
               _ttd_child_options_f1q_optional,
               _ttd_W_f1q_optional):
      fn.cache_clear()
    _ffdp_stat_tree.cache_clear()
    _ffdp_solve_stat_c0.cache_clear()
    _ff_state.clear()
  return result


def _ttd_core_fiber0_optional_signature_inner_numerator_eval_f1qs(
    n, sigma, sing, focus_child_count, signature_index, em_c,
    inner_sigma, inner_J, inner_sing, inner_focus_child_count, z,
    bounded=False, mod=0):
  """Evaluate one zero-extra inner-stratum numerator at ``z``.

  This is the scalar specialization of
  :func:`_ttd_core_fiber0_optional_signature_inner_numerator_c_f1qs`.
  It is used for the width-nine child frontier, where retaining a polynomial
  at every sufficient-statistic state is needlessly expensive.  Every
  nonzero inner stratum contains a selected mark, so its optional-child
  constant term is identically zero and no second evaluation at ``z=0`` is
  required.
  """
  if em_c + inner_sigma + inner_J == 0 or z == 0:
    return 0
  J = 1
  available = n - 1
  sz_rem = available - sigma - sing
  root_lf = comb(available, sigma) * comb(
      available - sigma, sing)
  m = 1 + sigma + sing + J
  rows = _ttd_core_fiber1_optional_signature_rows_c_f1qs(
      m, J, sigma, focus_child_count)
  if not 0 <= signature_index < len(rows):
    raise IndexError((n, sigma, sing, focus_child_count, signature_index))
  ts, (count, _own_sum, return_sum) = rows[signature_index]
  assert return_sum == 0 and len(ts) == 1
  t_c = ts[0]
  sub = _ttd_W_f1qs_optional_eval_stratum_c(
      sz_rem, em_c, 1, inner_sigma, inner_J, inner_sing,
      inner_focus_child_count, z, mod)
  scale = sz_rem * z if em_c else 1
  numerator = 0
  for (hv, counts), (mass, _settled, _opens) in sub.items():
    a_h = 0
    b_h = hv[0]
    a_c = 0
    lm, _lp, _lmand = _ttd_lift_f1q(
        t_c, (), b_h, a_h, counts[0])
    numerator += root_lf * count * scale * lm * mass
    if mod:
      numerator %= mod
  numerator *= z ** sigma
  if mod:
    numerator %= mod
  if bounded:
    _ttd_clear_f1qs_optional_eval_caches()
  return numerator


def _ttd_interpolate_integer_polynomial(nodes, values):
  """Return integer power-basis coefficients through exact Lagrange data."""
  if len(nodes) != len(values) or len(set(nodes)) != len(nodes):
    raise ValueError((nodes, values))
  result = [Fraction(0)]
  for j, xj in enumerate(nodes):
    basis = [Fraction(1)]
    denominator = 1
    for i, xi in enumerate(nodes):
      if i == j:
        continue
      nxt = [Fraction(0)] * (len(basis) + 1)
      for power, coefficient in enumerate(basis):
        nxt[power] -= xi * coefficient
        nxt[power + 1] += coefficient
      basis = nxt
      denominator *= xj - xi
    scale = Fraction(values[j], denominator)
    if len(result) < len(basis):
      result.extend([Fraction(0)] * (len(basis) - len(result)))
    for power, coefficient in enumerate(basis):
      result[power] += scale * coefficient
  while len(result) > 1 and result[-1] == 0:
    result.pop()
  if any(value.denominator != 1 for value in result):
    raise ArithmeticError((nodes, values, result))
  return tuple(value.numerator for value in result)


def _ttd_core_fiber0_optional_signature_inner_numerator_interp_f1qs(
    n, sigma, sing, focus_child_count, signature_index, em_c,
    inner_sigma, inner_J, inner_sing, inner_focus_child_count,
    bounded=False):
  """Reconstruct one deep zero-extra cell from scalar evaluations."""
  nodes = _ttd_fiber1_optional_eval_nodes(n - 1)
  values = []
  for z in nodes:
    values.append(
        _ttd_core_fiber0_optional_signature_inner_numerator_eval_f1qs(
            n, sigma, sing, focus_child_count, signature_index, em_c,
            inner_sigma, inner_J, inner_sing, inner_focus_child_count, z,
            bounded=bounded))
  return _ttd_interpolate_integer_polynomial(nodes, tuple(values))

@lru_cache(None)
def _ttd_core_fiber1_optional_stratum(n, sigma, J, sing,
                                        bounded=False):
  available = n - 1
  if not (0 <= sigma <= available and 0 <= sing <= available - sigma):
    raise ValueError((n, sigma, J, sing))
  sz_rem = available - sigma - sing
  if sz_rem < 2 * J or (J == 0 and sz_rem != 0):
    return ()
  nrows = _ttd_core_fiber1_optional_signature_count(
      n, sigma, J, sing)
  if nrows == 0:
    return ()
  fJ = math.factorial(J)
  numerator = (0,)
  for signature_index in range(nrows):
    numerator = _ff_poly_add(
        numerator, _ttd_core_fiber1_optional_signature_numerator(
            n, sigma, J, sing, signature_index, bounded=False))
  divided = []
  for value in numerator:
    q, r = divmod(value, fJ)
    assert r == 0, (n, sigma, J, sing)
    divided.append(q)
  result = tuple(divided)
  if bounded:
    for fn in (_ttd_child_options_f1q_optional,
               _ttd_children_f1q_optional, _ttd_W_f1q_optional):
      fn.cache_clear()
  return result

@lru_cache(None)
def count_labeled_core_fiber1_optional(n, bounded=False):
  """All one-label fixed-root core fibers in one mark polynomial.

  Coefficient ``p`` is

      C(n-1,p) * count_labeled_s_core_fiber1_quotient(n,p+1).

  The root is the distinguished selected header and the polynomial chooses
  every subset of the remaining labels.  Unlike the reference binomial
  transform, this propagates the optional-mark polynomial through every
  nested tower and evaluates each focus assembly only once.
  """
  if n < 2:
    raise ValueError(n)
  total = (0,)
  for sigma, J, sing in _ttd_core_fiber1_optional_tasks(n):
    total = _ff_poly_add(total, _ttd_core_fiber1_optional_stratum(
        n, sigma, J, sing, bounded=bounded))
  return total

@lru_cache(None)
def count_labeled_core_fiber1_optional_signed(n, bounded=False):
  """Signed all-mark contraction for the one-extra-label core stratum.

  If ``A[p]`` is coefficient ``p`` of
  :func:`count_labeled_core_fiber1_optional`, then

      A[p] = C(n-1,p) F(n,p+1,1).

  Hence the complete inclusion-exclusion contribution of this core order is

      sum_{s=2}^n (-1)^(s+1) C(n,s) F(n,s,1)
        = sum_{p=1}^{n-1} (-1)^p n/(p+1) A[p].

  Individual summands need not be integral, so the contraction is performed
  over exact rationals and integrality is asserted only after the sum.
  """
  poly = count_labeled_core_fiber1_optional(n, bounded=bounded)
  signed = sum(((-1) ** p * Fraction(n * poly[p], p + 1)
                for p in range(1, len(poly))), Fraction(0))
  assert signed.denominator == 1, (n, signed)
  return signed.numerator

# A polynomial at every boundary state is convenient for certificates but
# unnecessarily expensive when only the final signed contraction is wanted.
# The following evaluator is the exact scalar specialization z -> integer.
# Values at sufficiently many small integer nodes determine the contraction;
# interpolation is performed once, outside the tower grammar.

@lru_cache(None)
def _ttd_W_f1q_optional_eval(size, em, depth, z, mod=0):
  out = {}
  for sigma, J, sing in _ttd_W_f1q_optional_tasks(size, em):
    for state, (mass, settled, opens) in \
        _ttd_W_f1q_optional_eval_stratum(
            size, em, depth, sigma, J, sing, z, mod=mod).items():
      _ttd_stat_eval_add(out, state, mass, settled, opens, mod=mod)
  return out

@lru_cache(None)
def _ttd_child_options_f1q_optional_eval_raw(
    sz, depth, t_c, g_c, z, mod=0):
  """Evaluate the child mark polynomial, including its empty-mark term."""
  contracted = {}
  for em_c in (0, 1):
    scale = sz * z if em_c else 1
    if scale == 0:
      continue
    for (hv, counts), (wc, sc, open_sums) in \
        _ttd_W_f1q_optional_eval(sz, em_c, depth + 1, z, mod).items():
      a_h = sum(hv[:depth])
      b_h = hv[depth]
      a_c = a_h + sum(counts[:depth])
      if (1 if a_c > 0 else 0) != g_c:
        continue
      lm, lp, lmand = _ttd_lift_f1q(
          t_c, counts[:depth], b_h, a_h, counts[depth])
      key = (tuple(hv[:depth]), tuple(counts[:depth]))
      mass = lm * wc
      settled = lm * sc + lmand * open_sums[depth]
      opens = tuple(lp * open_sums[i] for i in range(depth))
      _ttd_stat_eval_add(
          contracted, key, mass, settled, opens, scale=scale, mod=mod)
  return contracted

@lru_cache(None)
def _ttd_child_options_f1q_optional_eval(
    sz, depth, t_c, g_c, z, mod=0):
  """Evaluate the nonempty-mark child polynomial exactly at ``z``."""
  if z == 0:
    return {}
  raw = _ttd_child_options_f1q_optional_eval_raw(
      sz, depth, t_c, g_c, z, mod)
  constant = _ttd_child_options_f1q_optional_eval_raw(
      sz, depth, t_c, g_c, 0, mod)
  out = {}
  for key in set(raw) | set(constant):
    mass, settled, opens = raw.get(
        key, (0, 0, (0,) * depth))
    cmass, csettled, copens = constant.get(
        key, (0, 0, (0,) * depth))
    value = (mass - cmass, settled - csettled,
             tuple(opens[i] - copens[i] for i in range(depth)))
    if mod:
      value = tuple(x % mod if i < 2 else tuple(y % mod for y in x)
                    for i, x in enumerate(value))
    if value[0] or value[1] or any(value[2]):
      out[key] = value
  return out

@lru_cache(None)
def _ttd_children_f1q_optional_eval(
    sz_tot, J, depth, tg, z, mod=0):
  zkey = ((0,) * depth, (0,) * depth)
  zstat = (1, 0, (0,) * depth)
  if J == 0:
    return {zkey: zstat} if sz_tot == 0 else {}
  states = {(sz_tot, zkey): zstat}
  for slot in range(J):
    nxt = {}
    t_c, g_c = tg[slot]
    for (szr, acc), (wm, ws, wo) in states.items():
      for sz in range(2, szr + 1):
        opts = _ttd_child_options_f1q_optional_eval(
            sz, depth, t_c, g_c, z, mod)
        if not opts:
          continue
        lfc = comb(szr, sz)
        for (hadd, cadd), (om, os, oo) in opts.items():
          ah, ac = acc
          nh = tuple(ah[i] + hadd[i] for i in range(depth))
          nc = tuple(ac[i] + cadd[i] for i in range(depth))
          _ttd_stat_eval_add(
              nxt, (szr - sz, (nh, nc)), wm * om,
              ws * om + wm * os,
              tuple(wo[i] * om + wm * oo[i] for i in range(depth)),
              scale=lfc, mod=mod)
    states = nxt
  res = {}
  for (szr, acc), (mass, settled, opens) in states.items():
    if szr == 0:
      _ttd_stat_eval_add(res, acc, mass, settled, opens, mod=mod)
  return res

def _ttd_child_options_f1q_optional_eval_raw_bounded(
    sz, depth, t_c, g_c, z, mod=0):
  """Raw scalar child evaluation, streaming one inner stratum at a time."""
  contracted = {}
  for em_c in (0, 1):
    scale = sz * z if em_c else 1
    if scale == 0:
      continue
    for sigma, J, sing in _ttd_W_f1q_optional_tasks(sz, em_c):
      sub = _ttd_W_f1q_optional_eval_stratum(
          sz, em_c, depth + 1, sigma, J, sing, z,
          bounded=False, mod=mod)
      for (hv, counts), (wc, sc, open_sums) in sub.items():
        a_h = sum(hv[:depth])
        b_h = hv[depth]
        a_c = a_h + sum(counts[:depth])
        if (1 if a_c > 0 else 0) != g_c:
          continue
        lm, lp, lmand = _ttd_lift_f1q(
            t_c, counts[:depth], b_h, a_h, counts[depth])
        key = (tuple(hv[:depth]), tuple(counts[:depth]))
        _ttd_stat_eval_add(
            contracted, key, lm * wc,
            lm * sc + lmand * open_sums[depth],
            tuple(lp * open_sums[i] for i in range(depth)),
            scale=scale, mod=mod)
      _ttd_W_f1q_optional_eval_stratum.cache_clear()
      _ttd_children_f1q_optional_eval.cache_clear()
      _ttd_child_options_f1q_optional_eval.cache_clear()
      _ttd_child_options_f1q_optional_eval_raw.cache_clear()
  return contracted

def _ttd_child_options_f1q_optional_eval_bounded(
    sz, depth, t_c, g_c, z, mod=0):
  if z == 0:
    return {}
  raw = _ttd_child_options_f1q_optional_eval_raw_bounded(
      sz, depth, t_c, g_c, z, mod)
  constant = _ttd_child_options_f1q_optional_eval_raw_bounded(
      sz, depth, t_c, g_c, 0, mod)
  out = {}
  for key in set(raw) | set(constant):
    mass, settled, opens = raw.get(
        key, (0, 0, (0,) * depth))
    cmass, csettled, copens = constant.get(
        key, (0, 0, (0,) * depth))
    value = (mass - cmass, settled - csettled,
             tuple(opens[i] - copens[i] for i in range(depth)))
    if mod:
      value = tuple(x % mod if i < 2 else tuple(y % mod for y in x)
                    for i, x in enumerate(value))
    if value[0] or value[1] or any(value[2]):
      out[key] = value
  return out

def _ttd_children_f1q_optional_eval_bounded(
    sz_tot, J, depth, tg, z, mod=0):
  """Low-memory scalar child allocator used by independent root cells."""
  zkey = ((0,) * depth, (0,) * depth)
  zstat = (1, 0, (0,) * depth)
  if J == 0:
    return {zkey: zstat} if sz_tot == 0 else {}
  states = {(sz_tot, zkey): zstat}
  for slot in range(J):
    nxt = {}
    t_c, g_c = tg[slot]
    for (szr, acc), (wm, ws, wo) in states.items():
      for sz in range(2, szr + 1):
        opts = _ttd_child_options_f1q_optional_eval_bounded(
            sz, depth, t_c, g_c, z, mod)
        if not opts:
          continue
        lfc = comb(szr, sz)
        for (hadd, cadd), (om, os, oo) in opts.items():
          ah, ac = acc
          nh = tuple(ah[i] + hadd[i] for i in range(depth))
          nc = tuple(ac[i] + cadd[i] for i in range(depth))
          _ttd_stat_eval_add(
              nxt, (szr - sz, (nh, nc)), wm * om,
              ws * om + wm * os,
              tuple(wo[i] * om + wm * oo[i] for i in range(depth)),
              scale=lfc, mod=mod)
    states = nxt
  res = {}
  for (szr, acc), stat in states.items():
    if szr == 0:
      _ttd_stat_eval_add(res, acc, *stat, mod=mod)
  return res


_ttd_f1qs_eval_child_option_cache_registry = {}


@lru_cache(None)
def _ttd_W_f1qs_optional_eval_stratum_c(
    size, em, depth, sigma, J, sing, focus_child_count, z, mod=0,
    child_option_cache_token=None):
  """Evaluate one focus-child layer in the sufficient-statistic quotient.

  This is the scalar specialization of
  :func:`_ttd_W_f1qs_optional_stratum_c`.  It never constructs a degree
  multiset or a boundary-state polynomial: only the three statistics used
  by the parent recurrence survive.
  """
  if em:
    available = size - 1
    if sigma + sing > available:
      return {}
    root_lf = comb(available, sigma) * comb(
        available - sigma, sing)
    sz_rem = available - sigma - sing
  else:
    ownfree = sing + 1
    if sigma + ownfree > size:
      return {}
    root_lf = (comb(size, sigma) * comb(size - sigma, ownfree)
               * ownfree)
    sz_rem = size - sigma - ownfree
  if sz_rem < 2 * J or (J == 0 and sz_rem != 0):
    return {}
  m = 1 + sigma + sing + J
  if not 0 <= focus_child_count <= m:
    return {}
  tab = _ffd_M_orbit_table_f1qs_c(
      m, J, sigma, focus_child_count)
  if not tab:
    return {}
  fJ = math.factorial(J)
  tmp = {}
  for (qh, tg, _own_set_count, own_open_count), stat in tab.items():
    count, own_set_sum, own_open_sum = stat
    combs = _ttd_children_f1qs_optional_eval_bounded(
        sz_rem, J, depth, tg, z, mod,
        option_cache=_ttd_f1qs_eval_child_option_cache_registry.get(
            child_option_cache_token))
    if not combs:
      continue
    for h in _sc_hists(qh, depth):
      hardways = math.factorial(qh)
      for x in h:
        hardways //= math.factorial(x)
      base = root_lf * hardways * z ** sigma
      if base == 0:
        continue
      for counts, openways, own_sums in _ttd_open_stat_splits(
          own_open_count, own_open_sum, depth):
        for (hv, cv), (cw, cs, co) in combs.items():
          nh = tuple(h[i] + hv[i] for i in range(depth))
          nc = tuple(counts[i] + cv[i] for i in range(depth))
          _ttd_stat_eval_add(
              tmp, (nh, nc), openways * count * cw,
              openways * (count * cs + own_set_sum * cw),
              tuple(openways * count * co[i] + cw * own_sums[i]
                    for i in range(depth)), scale=base, mod=mod)
  out = {}
  for state, (mass, settled, opens) in tmp.items():
    if mod:
      inv = pow(fJ, -1, mod)
      dm, ds = mass * inv % mod, settled * inv % mod
      divided_opens = tuple(value * inv % mod for value in opens)
    else:
      dm, rm = divmod(mass, fJ)
      ds, rs = divmod(settled, fJ)
      divided_opens = []
      for value in opens:
        quotient, remainder = divmod(value, fJ)
        assert remainder == 0, (
            size, em, depth, sigma, J, sing, focus_child_count,
            state, z)
        divided_opens.append(quotient)
      assert rm == 0 and rs == 0, (
          size, em, depth, sigma, J, sing, focus_child_count,
          state, z)
      divided_opens = tuple(divided_opens)
    _ttd_stat_eval_add(
        out, state, dm, ds, divided_opens, mod=mod)
  return out


def _ttd_clear_f1qs_optional_eval_caches():
  """Release all transient tables used by one quotiented scalar layer."""
  for fn in (_ttd_W_f1qs_optional_eval_stratum_c,
             _ffd_M_orbit_table_f1qs_c,
             _ffd_R_orbit_table_f1qs_c,
             _ffd_levelG_f1qs_c, _ffd_levelG_f1qs,
             _ffd_mapped_slot_f1qs):
    fn.cache_clear()
  _ffdp_stat_tree.cache_clear()
  _ffdp_solve_stat_c0.cache_clear()
  _ff_state.clear()


def _ttd_child_options_f1qs_optional_eval_raw_bounded(
    sz, depth, t_c, g_c, z, mod=0):
  """Stream a scalar child relation through quotiented focus layers."""
  contracted = {}
  for em_c in (0, 1):
    scale = sz * z if em_c else 1
    if scale == 0:
      continue
    for sigma, J, sing in _ttd_W_f1q_optional_tasks(sz, em_c):
      m = 1 + sigma + sing + J
      for focus_child_count in range(m + 1):
        sub = _ttd_W_f1qs_optional_eval_stratum_c(
            sz, em_c, depth + 1, sigma, J, sing,
            focus_child_count, z, mod)
        for (hv, counts), (wc, sc, open_sums) in sub.items():
          a_h = sum(hv[:depth])
          b_h = hv[depth]
          a_c = a_h + sum(counts[:depth])
          if (1 if a_c > 0 else 0) != g_c:
            continue
          lm, lp, lmand = _ttd_lift_f1q(
              t_c, counts[:depth], b_h, a_h, counts[depth])
          key = (tuple(hv[:depth]), tuple(counts[:depth]))
          _ttd_stat_eval_add(
              contracted, key, lm * wc,
              lm * sc + lmand * open_sums[depth],
              tuple(lp * open_sums[i] for i in range(depth)),
              scale=scale, mod=mod)
        del sub
        _ttd_clear_f1qs_optional_eval_caches()
  return contracted


def _ttd_child_options_f1qs_optional_eval_bounded(
    sz, depth, t_c, g_c, z, mod=0):
  """Evaluate a nonempty-mark child relation without retained strata."""
  if z == 0:
    return {}
  raw = _ttd_child_options_f1qs_optional_eval_raw_bounded(
      sz, depth, t_c, g_c, z, mod)
  constant = _ttd_child_options_f1qs_optional_eval_raw_bounded(
      sz, depth, t_c, g_c, 0, mod)
  out = {}
  for key in set(raw) | set(constant):
    mass, settled, opens = raw.get(
        key, (0, 0, (0,) * depth))
    cmass, csettled, copens = constant.get(
        key, (0, 0, (0,) * depth))
    value = (mass - cmass, settled - csettled,
             tuple(opens[i] - copens[i] for i in range(depth)))
    if mod:
      value = (value[0] % mod, value[1] % mod,
               tuple(item % mod for item in value[2]))
    if value[0] or value[1] or any(value[2]):
      out[key] = value
  return out


def _ttd_eval_stat_polynomial_table(table, z, mod=0):
  """Evaluate a polynomial sufficient-statistic table at one node."""
  out = {}
  for key, (mass, settled, opens) in table.items():
    emass = sum(value * z ** power
                for power, value in enumerate(mass))
    esettled = sum(value * z ** power
                   for power, value in enumerate(settled))
    eopens = tuple(
        sum(value * z ** power for power, value in enumerate(poly))
        for poly in opens)
    if mod:
      emass %= mod
      esettled %= mod
      eopens = tuple(value % mod for value in eopens)
    if emass or esettled or any(eopens):
      out[key] = (emass, esettled, eopens)
  return out


@lru_cache(None)
def _ttd_child_options_f1qs_optional_eval_polynomial(
    sz, depth, t_c, g_c, z, mod=0):
  """Evaluate one reusable polynomial child relation."""
  table = _ttd_child_options_f1qs_optional(sz, depth, t_c, g_c)
  result = _ttd_eval_stat_polynomial_table(table, z, mod)
  # Keep the contracted child table itself, but release its construction
  # scaffolding before another target relation is built.
  for fn in (_ttd_W_f1qs_optional_stratum_c,
             _ttd_children_f1qs_optional,
             _ttd_children_f1qs_optional_composition,
             _ffd_M_orbit_table_f1qs_c,
             _ffd_levelG_f1qs_c, _ffd_levelG_f1qs,
             _ffd_mapped_slot_f1qs):
    fn.cache_clear()
  _ffdp_stat_tree.cache_clear()
  _ffdp_solve_stat_c0.cache_clear()
  _ff_state.clear()
  return result


@lru_cache(maxsize=300000)
def _ttd_ffmass_w_stratum(
    size, em, depth, sigma, J, sing, focus, z, hard, mandatory):
  """Mass character of one optional-root stratum, without histogram states.

  ``hard`` and ``mandatory`` are exponential weights for the two depth
  histograms.  The root histograms distribute multinomially, so their
  characters are powers of the sums of these weights.  Independent child
  characters multiply in the size-allocation convolution.
  """
  assert len(hard) == len(mandatory) == depth
  if em:
    available = size - 1
    if sigma + sing > available:
      return 0
    root_lf = comb(available, sigma) * comb(available - sigma, sing)
    remaining = available - sigma - sing
  else:
    ownfree = sing + 1
    if sigma + ownfree > size:
      return 0
    root_lf = (comb(size, sigma) * comb(size - sigma, ownfree)
               * ownfree)
    remaining = size - sigma - ownfree
  if remaining < 2 * J or (J == 0 and remaining != 0):
    return 0
  m = 1 + sigma + sing + J
  if not 0 <= focus <= m:
    return 0
  table = _ffd_M_orbit_table_f1qs_c(m, J, sigma, focus)
  if not table:
    return 0
  hsum, csum = sum(hard), sum(mandatory)
  numerator = 0
  for (qh, tg, _own_set_count, own_open_count), stat in table.items():
    numerator += (stat[0] * hsum ** qh * csum ** own_open_count
                  * _ttd_ffmass_children(
                      remaining, depth, tg, z, hard, mandatory))
  numerator *= root_lf * z ** sigma
  quotient, remainder = divmod(numerator, math.factorial(J))
  assert remainder == 0, (size, em, depth, sigma, J, sing, focus, z)
  return quotient


@lru_cache(maxsize=100000)
def _ttd_ffmass_children(size, depth, targets, z, hard, mandatory):
  states = {size: 1}
  for target, guard in targets:
    next_states = {}
    for remaining, ways in states.items():
      for child_size in range(2, remaining + 1):
        value = _ttd_ffmass_option(
            child_size, depth, target, guard, z, hard, mandatory)
        if value:
          left = remaining - child_size
          next_states[left] = (
              next_states.get(left, 0) + ways
              * comb(remaining, child_size) * value)
    states = next_states
  return states.get(0, 0)


@lru_cache(maxsize=50000)
def _ttd_ffmass_option(size, depth, target, guard, z, hard, mandatory):
  if z == 0:
    return 0
  return (_ttd_ffmass_option_raw(
              size, depth, target, guard, z, hard, mandatory)
          - _ttd_ffmass_option_raw(
              size, depth, target, guard, 0, hard, mandatory))


@lru_cache(maxsize=50000)
def _ttd_ffmass_option_raw(
    size, depth, target, guard, z, hard, mandatory):
  total = 0
  for v in range(target + 1):
    base = 1 << v
    coefficient = (-1) ** (target - v) * comb(target, v)
    zero_hard = (0,) * depth + (base - 1,)
    zero_mandatory = (0,) * depth + (base - 1,)
    zero_pass = _ttd_ffmass_w_all(
        size, depth + 1, z, zero_hard, zero_mandatory)
    if guard:
      pass_hard = tuple(a * base for a in hard) + (base - 1,)
      pass_mandatory = tuple(b * base for b in mandatory) + (base - 1,)
      selected = (_ttd_ffmass_w_all(
          size, depth + 1, z, pass_hard, pass_mandatory) - zero_pass)
    else:
      selected = zero_pass
    total += coefficient * selected
  return total


@lru_cache(maxsize=100000)
def _ttd_ffmass_w_all(size, depth, z, hard, mandatory):
  total = 0
  for em in (0, 1):
    scale = size * z if em else 1
    if scale == 0:
      continue
    for sigma, J, sing in _ttd_W_f1q_optional_tasks(size, em):
      m = 1 + sigma + sing + J
      for focus in range(m + 1):
        total += scale * _ttd_ffmass_w_stratum(
            size, em, depth, sigma, J, sing, focus,
            z, hard, mandatory)
  return total


def _ttd_ffmass_root(size, targets, z, em, sigma, J, sing):
  targets = tuple(sorted(set(targets)))
  scale = size * z if em else 1
  if scale == 0:
    return {target: 0 for target in targets}
  m = 1 + sigma + sing + J
  moments = []
  for v in range(max(targets, default=0) + 1):
    base = (1 << v) - 1
    moments.append(sum(
        _ttd_ffmass_w_stratum(
            size, em, 1, sigma, J, sing, focus,
            z, (base,), (base,))
        for focus in range(m + 1)))
  return {target: scale * sum(
      (-1) ** (target - v) * comb(target, v) * moments[v]
      for v in range(target + 1)) for target in targets}


def _ttd_ffmass_clear():
  for function in (_ttd_ffmass_w_stratum, _ttd_ffmass_children,
                   _ttd_ffmass_option, _ttd_ffmass_option_raw,
                   _ttd_ffmass_w_all):
    function.cache_clear()


# -- Mass-only focus-shape quotient for zero-extra optional marks --------
# The source implementation and independent controls are shipped in
# probes/ffd_mass_shape.py.  These functions retain only the mass and the
# count of free vertices that shoot the return; first degree moments are
# unnecessary for the zero-extra core polynomial.

def _ffmass_add(table, key, value):
    if not value:
        return
    new = table.get(key, 0) + value
    if new:
        table[key] = new
    else:
        table.pop(key, None)


@lru_cache(None)
def _ffmass_category_transitions(category, multiplicity, targets,
                               return_eligible):
    """Exact homogeneous-class transition, without unused first moments."""
    if not multiplicity:
        return (((0, 0, 0, 0), 0, 1),)
    shoots_return = category >= 2
    if category % 2 == 0:
        edges = ((0, 1), (1, (1 << targets) - 1)) if targets else ((0, 1),)
    else:
        edges = ((1, 1 << targets),)
    cells = tuple(((2 if shoots_return or bit else 0) + positive,
                   bit, edge_mass)
                  for positive, edge_mass in edges
                  for bit in ((0, 1) if return_eligible and
                              not shoots_return else (0,)))
    out = {}
    for allocation in _ffdp_comp_table(multiplicity, len(cells)):
        counts = [0, 0, 0, 0]
        return_edges = 0
        mass = _ffdp_multinom(multiplicity, allocation)
        for take, (category_out, bit, edge_mass) in zip(allocation, cells):
            if take:
                counts[category_out] += take
                return_edges += bit * take
                mass *= edge_mass ** take
        _ffmass_add(out, (tuple(counts), return_edges), mass)
    return tuple((counts, returns, mass) for (counts, returns), mass
                 in out.items())


@lru_cache(None)
def _ffmass_population_transitions(counts, targets, return_eligible):
    states = {((0, 0, 0, 0), 0): 1}
    for category, multiplicity in enumerate(counts):
        if not multiplicity:
            continue
        rows = _ffmass_category_transitions(category, multiplicity,
                                          targets, return_eligible)
        nxt = {}
        for (prior, prior_return), prior_mass in states.items():
            for added, added_return, added_mass in rows:
                key = (tuple(prior[i] + added[i] for i in range(4)),
                       prior_return + added_return)
                _ffmass_add(nxt, key, prior_mass * added_mass)
        states = nxt
    return tuple((output, returns, mass) for (output, returns), mass
                 in states.items())


@lru_cache(None)
def _ffmass_joint_transitions(previous, old, targets_u, targets_np,
                            regime):
    """Compose two population kernels once, before repeated shape states.

    The full Cartesian product is independent of cone masks, remaining free
    labels, and accumulated degree.  Equal output-class/return-edge rows
    are summed here rather than repeatedly in every DP layer.
    """
    prior_rows = _ffmass_population_transitions(
        previous, targets_u, regime == 'U')
    older_rows = _ffmass_population_transitions(
        old, targets_u + targets_np, regime in ('U', 'P'))
    out = {}
    for pc, prin, pmult in prior_rows:
        for oc, orin, omult in older_rows:
            merged = (pc[0] + oc[0], pc[1] + oc[1],
                      pc[2] + oc[2], pc[3] + oc[3])
            _ffmass_add(out, (merged, prin + orin), pmult * omult)
    return tuple((merged, returns, mult)
                 for (merged, returns), mult in out.items())


@lru_cache(None)
def _ffmass_tree(child_count, free_count, return_flag, predecessors,
              tree_orbits=False):
    """Retain four classes and quotient rooted-tree automorphisms."""
    n, ff, rf = child_count, free_count, int(bool(return_flag))
    if ff < rf or len(predecessors) != n:
        raise ValueError((n, ff, rf, predecessors))
    tree_children = None
    tree_shapes = None
    root_children = None
    if tree_orbits:
        children_mask = 0
        for mask in predecessors:
            children_mask |= mask
        tree_children = tuple(tuple(i for i in range(n) if mask >> i & 1)
                              for mask in predecessors)
        root_children = tuple(i for i in range(n)
                              if not (children_mask >> i & 1))

        @lru_cache(None)
        def shape(node):
            return tuple(sorted(shape(child) for child in
                                tree_children[node]))

        tree_shapes = tuple(shape(i) for i in range(n))

    @lru_cache(None)
    def canonical_pair(previous_mask, old_mask):
        if not tree_orbits:
            return previous_mask, old_mask
        colors = tuple(1 if previous_mask >> i & 1 else
                       2 if old_mask >> i & 1 else 0
                       for i in range(n))
        code_cache = {}

        def colored_code(node):
            if node not in code_cache:
                code_cache[node] = (
                    colors[node],
                    tuple(sorted((tree_shapes[child], colored_code(child))
                                 for child in tree_children[node])))
            return code_cache[node]

        new_previous = new_old = 0

        def assign(source, target):
            nonlocal new_previous, new_old
            if colors[source] == 1:
                new_previous |= 1 << target
            elif colors[source] == 2:
                new_old |= 1 << target
            source_children = sorted(tree_children[source],
                                     key=lambda i: (tree_shapes[i],
                                                    colored_code(i)))
            target_children = sorted(tree_children[target],
                                     key=lambda i: (tree_shapes[i], i))
            for child_source, child_target in zip(source_children,
                                                  target_children):
                assert tree_shapes[child_source] == tree_shapes[child_target]
                assign(child_source, child_target)

        source_roots = sorted(root_children,
                              key=lambda i: (tree_shapes[i],
                                             colored_code(i)))
        target_roots = sorted(root_children,
                              key=lambda i: (tree_shapes[i], i))
        for source, target in zip(source_roots, target_roots):
            assert tree_shapes[source] == tree_shapes[target]
            assign(source, target)
        return new_previous, new_old
    all_cones = (1 << n) - 1
    zero = (0, 0, 0, 0)
    start = (0, 0, zero, zero, ff - rf, rf, 0, 0, 0)
    layers = [{} for _ in range(n + ff + 1)]
    layers[0][start] = 1
    result = {}
    for placed, states in enumerate(layers):
        for key, mass in states.items():
            (previous_cones, old_cones, previous, old,
             unplaced, return_state, degree, return_in, return_out) = key
            placed_cones = previous_cones | old_cones
            if (placed_cones == all_cones and unplaced == 0
                    and return_state != 1):
                counts = tuple(previous[i] + old[i]
                               for i in range(4))
                positive = counts[1] + counts[3]
                output = (degree, return_in, return_out,
                          counts[2] + counts[3])
                _ffmass_add(result, output, mass << positive)
                continue

            first = (placed_cones == 0 and not any(previous)
                     and not any(old) and return_state != 2)
            candidates = [j for j in range(n)
                          if (all_cones & ~placed_cones) >> j & 1
                          and not (predecessors[j] & ~placed_cones)]
            no_previous_free = not first and not any(previous)
            if no_previous_free:
                candidates = [j for j in candidates
                              if predecessors[j] & previous_cones]
            max_free = 0 if no_previous_free else unplaced
            for subset in range(1 << len(candidates)):
                selected = [candidates[i]
                            for i in range(len(candidates))
                            if subset >> i & 1]
                selected_mask = _FFDP._m(selected)
                for fresh in range(max_free + 1):
                    return_choices = ((0, 1) if return_state == 1
                                      and not no_previous_free else (0,))
                    for place_return in return_choices:
                        if not selected and not fresh and not place_return:
                            continue
                        increment = len(selected) + fresh + place_return
                        if first:
                            if any(predecessors[j] for j in selected):
                                continue
                            next_previous, next_old = canonical_pair(
                                selected_mask, placed_cones)
                            new_key = (
                                next_previous, next_old,
                                (fresh, 0, 0, 0), zero,
                                unplaced - fresh,
                                2 if place_return else return_state,
                                degree + increment, return_in,
                                return_out | place_return)
                            _ffmass_add(layers[placed + increment], new_key,
                                 mass * comb(unplaced, fresh))
                            continue

                        plain = single = late = 0
                        for j in selected:
                            preds = predecessors[j]
                            if preds & previous_cones:
                                if _bit_count(preds) == 1:
                                    single += 1
                                else:
                                    plain += 1
                            else:
                                late += 1
                        r_terms = (
                            ((1, 'U', 0), (1, 'U', 1),
                             (-1, 'P', 0), (-1, 'P', 1))
                            if place_return else ((1, '-', 0),))
                        for eligible_u, eligible_np, degree_cones, sign0 \
                                in _ffdp_cone_regimes(
                                    plain, single, late):
                            for cell in _ffdp_comp_table(fresh, 4):
                                u0, u1, p0, p1 = cell
                                sign1 = sign0 * (-1) ** (p0 + p1)
                                picker = _ffdp_multinom(fresh, cell)
                                targets_u = eligible_u + u0 + u1
                                targets_np = eligible_np + p0 + p1
                                degree_add = degree_cones + u1 + p1
                                for rsign, regime, rout in r_terms:
                                    scale = (sign1 * rsign
                                             * comb(unplaced, fresh)
                                             * picker)
                                    if not scale:
                                        continue
                                    next_previous, next_old = canonical_pair(
                                        selected_mask, placed_cones)
                                    for merged, rin_add, mult in \
                                            _ffmass_joint_transitions(
                                                previous, old, targets_u,
                                                targets_np, regime):
                                        new_key = (
                                            next_previous, next_old,
                                            (fresh, 0, 0, 0), merged,
                                            unplaced - fresh,
                                            2 if place_return or
                                            return_state == 2 else
                                            return_state,
                                            degree + degree_add
                                            + (rout if place_return else 0),
                                            return_in + rin_add,
                                            return_out | (
                                                rout if place_return
                                                else 0))
                                        _ffmass_add(layers[placed + increment],
                                             new_key, mass * mult * scale)
    return result


@lru_cache(None)
def _ffmass_tree_star(child_count, free_count, return_flag):
    """Orbit-quotient the star focus tree by permutations of its cones.

    All predecessor masks are zero, so cone labels are exchangeable at every
    layer.  Counts of previous/old cones replace their bitmasks; selecting
    ``s`` of the remaining cones receives its exact binomial multiplicity.
    """
    n, ff, rf = child_count, free_count, int(bool(return_flag))
    if ff < rf:
        raise ValueError((n, ff, rf))
    zero = (0, 0, 0, 0)
    start = (0, 0, zero, zero, ff - rf, rf, 0, 0, 0)
    layers = [{} for _ in range(n + ff + 1)]
    layers[0][start] = 1
    result = {}
    for placed, states in enumerate(layers):
        for key, mass in states.items():
            (previous_cones, old_cones, previous, old,
             unplaced, return_state, degree, return_in, return_out) = key
            placed_cones = previous_cones + old_cones
            if (placed_cones == n and unplaced == 0
                    and return_state != 1):
                counts = tuple(previous[i] + old[i]
                               for i in range(4))
                positive = counts[1] + counts[3]
                output = (degree, return_in, return_out,
                          counts[2] + counts[3])
                _ffmass_add(result, output, mass << positive)
                continue

            first = (placed_cones == 0 and not any(previous)
                     and not any(old) and return_state != 2)
            no_previous_free = not first and not any(previous)
            max_cones = 0 if no_previous_free else n - placed_cones
            max_free = 0 if no_previous_free else unplaced
            for selected_count in range(max_cones + 1):
                select_weight = comb(n - placed_cones, selected_count)
                for fresh in range(max_free + 1):
                    return_choices = ((0, 1) if return_state == 1
                                      and not no_previous_free else (0,))
                    for place_return in return_choices:
                        if not selected_count and not fresh and \
                                not place_return:
                            continue
                        increment = selected_count + fresh + place_return
                        if first:
                            new_key = (
                                selected_count, placed_cones,
                                (fresh, 0, 0, 0), zero,
                                unplaced - fresh,
                                2 if place_return else return_state,
                                degree + increment, return_in,
                                return_out | place_return)
                            _ffmass_add(layers[placed + increment], new_key,
                                 mass * select_weight
                                 * comb(unplaced, fresh))
                            continue

                        r_terms = (
                            ((1, 'U', 0), (1, 'U', 1),
                             (-1, 'P', 0), (-1, 'P', 1))
                            if place_return else ((1, '-', 0),))
                        for eligible_u, eligible_np, degree_cones, sign0 \
                                in _ffdp_cone_regimes(
                                    0, 0, selected_count):
                            for cell in _ffdp_comp_table(fresh, 4):
                                u0, u1, p0, p1 = cell
                                sign1 = sign0 * (-1) ** (p0 + p1)
                                picker = _ffdp_multinom(fresh, cell)
                                targets_u = eligible_u + u0 + u1
                                targets_np = eligible_np + p0 + p1
                                degree_add = degree_cones + u1 + p1
                                for rsign, regime, rout in r_terms:
                                    scale = (sign1 * rsign
                                             * select_weight
                                             * comb(unplaced, fresh)
                                             * picker)
                                    if not scale:
                                        continue
                                    for merged, rin_add, mult in \
                                            _ffmass_joint_transitions(
                                                previous, old, targets_u,
                                                targets_np, regime):
                                        new_key = (
                                            selected_count,
                                            placed_cones,
                                            (fresh, 0, 0, 0), merged,
                                            unplaced - fresh,
                                            2 if place_return or
                                            return_state == 2 else
                                            return_state,
                                            degree + degree_add
                                            + (rout if place_return else 0),
                                            return_in + rin_add,
                                            return_out | (
                                                rout if place_return
                                                else 0))
                                        _ffmass_add(layers[placed + increment],
                                             new_key, mass * mult * scale)
    return result


@lru_cache(None)
def _ffmass_eligible_assembly(child_count, free_count, embedded_bits,
                      return_flag, required):
    """Same key/message interface as the first-moment assembly."""
    n = child_count
    if required >> n:
        raise ValueError((n, required))
    embedded = _bit_count(embedded_bits)
    portals = n - embedded
    required_embedded = _bit_count(required & embedded_bits)
    required_portal = _bit_count(required & ~embedded_bits)

    def choose(total, selected):
        return comb(total, selected) if 0 <= selected <= total else 0

    out = {}
    for shape in (_ff_rooted_tree_shapes(n + 1) if n else (None,)):
        if n:
            targets, (n00, n01, n10, n11) = \
                _ff_shape_focus_data(shape)
        else:
            targets, n00, n01, n10, n11 = (), 0, 0, 0, 0
        exits = n10 + n11
        eligible = 0
        for pin in range(required_portal, portals + 1):
            pout = portals - pin
            eligible += (
                choose(portals - required_portal,
                       pin - required_portal)
                * choose(embedded - required_embedded,
                         exits - pin - required_embedded)
                * choose(exits - pin, n11 - pin)
                * choose(n - exits - pout, n01 - pout))
        if not eligible:
            continue
        if n:
            shape_factor, rem = divmod(
                math.factorial(n00) * math.factorial(n01)
                * math.factorial(n10) * math.factorial(n11),
                _ff_shape_aut(shape))
            assert rem == 0
        else:
            shape_factor = 1
        predecessors = [0] * n
        for i, target in enumerate(targets):
            if target >= 0:
                predecessors[target] |= 1 << i
        if not any(predecessors):
            shape_mass = _ffmass_tree_star(n, free_count, return_flag)
        else:
            shape_mass = _ffmass_tree(
                n, free_count, return_flag, tuple(predecessors),
                tree_orbits=True)
        for (degree, rin, rout, opened), mass in shape_mass.items():
            key = (degree, required, rin, rout, opened)
            _ffmass_add(out, key, mass * eligible * shape_factor)
    return {key: mass for key, mass in out.items() if mass}

def _ffmass_level_add(out, key, mass):
    if not mass:
        return
    value = out.get(key, 0) + mass
    if value:
        out[key] = value
    else:
        out.pop(key, None)


@lru_cache(None)
def _ffmass_mapped_slot(s, mtot, ctot, em, r_i):
    sub = _ffmass_level(s - 1, mtot - (em == "m"),
                ctot - (em == "c"), r_i)
    out = {}
    for (d_i, rd_i, tgs_i, qh_i, opened_i), mass in sub.items():
        for bit in ((1,) if d_i - rd_i == 0 else (0, 1)):
            t_i = d_i - rd_i + bit
            if em == "c":
                key = (tgs_i + ((t_i, rd_i),), qh_i, opened_i)
            elif em == "m":
                key = (tgs_i, qh_i + rd_i, opened_i)
            else:
                key = (tgs_i, qh_i, opened_i + bool(rd_i))
            _ffmass_level_add(out, key, mass)
    return out


@lru_cache(None)
def _ffmass_level(k, mo, ch, har):
    out = {}
    if not (0 <= mo + ch + har <= k and min(mo, ch) >= 0):
        return out
    for child_count in range(k + 1):
        acc = {}

        def rec(i, szr, mor, chr_, fr, harr, emb, exreq,
                slots, descs, wacc):
            if i == child_count:
                if mor or chr_ or szr - harr != fr:
                    return
                desc_mult = Counter(descs)
                permfac = math.factorial(child_count)
                for multiplicity in desc_mult.values():
                    permfac //= math.factorial(multiplicity)
                slotprod = {((), 0, 0): 1}
                for slot in slots:
                    nxt = {}
                    for (tgs, qh, opened), left in slotprod.items():
                        for (tga, qa, opena), right in slot.items():
                            key = (tuple(sorted(tgs + tga)),
                                   qh + qa, opened + opena)
                            _ffmass_level_add(nxt, key, left * right)
                    slotprod = nxt
                ktab = _ffmass_eligible_assembly(child_count, szr,
                                         emb, harr, exreq)
                for (dk, _exm, rin, rdk, open_count), message in ktab.items():
                    if not harr and (rin or rdk):
                        continue
                    asm_mass = message
                    for (tgs, qh, opened), mass in slotprod.items():
                        key = (dk, rdk if harr else 0, tgs, qh,
                               opened + open_count)
                        _ffmass_level_add(acc, key, wacc * permfac * mass * asm_mass)
                return
            for s, mtot, ctot, em, r_i in _ff_slot_types(
                    szr, mor, chr_, harr):
                desc = (s, mtot, ctot,
                        {"m": 0, "c": 1, "f": 2}[em], r_i)
                if descs and desc < descs[-1]:
                    continue
                nftot = s - mtot - ctot - r_i
                if nftot > fr:
                    continue
                lf = comb(mor, mtot) * comb(chr_, ctot) * comb(fr, nftot)
                lf *= {"m": mtot, "c": ctot, "f": nftot}[em]
                if not lf:
                    continue
                mapped = _ffmass_mapped_slot(s, mtot, ctot, em, r_i)
                if not mapped:
                    continue
                embit = int(em in ("m", "c"))
                rec(i + 1, szr - s, mor - mtot,
                    chr_ - ctot, fr - nftot, harr - r_i,
                    emb | (embit << i), exreq | (r_i << i),
                    slots + [mapped], descs + (desc,), wacc * lf)

        rec(0, k, mo, ch, k - mo - ch - har,
            har, 0, 0, [], (), 1)
        denominator = math.factorial(child_count)
        for key, mass in acc.items():
            q, r = divmod(mass, denominator)
            assert r == 0, (k, mo, ch, har, key)
            _ffmass_level_add(out, key, q)
    return out


@lru_cache(None)
def _ffmass_M_orbit_table(m, J, sigma):
    out = {}
    for (_d, rd, tgs, qh, opened), mass in _ffmass_level(
            m, sigma, J, 1).items():
        key = (qh + rd, tuple(sorted(tgs)), opened)
        _ffmass_level_add(out, key, mass)
    return out


@lru_cache(None)
def _ffmass_R_orbit_table(m, J, sigma):
    out = {}
    for (_d, rd, tgs, qh, opened), mass in _ffmass_level(
            m - 1, sigma, J, 0).items():
        assert rd == qh == 0
        if opened:
            continue
        key = tuple(sorted(t for t, _g in tgs))
        _ffmass_level_add(out, key, mass)
    return out




@lru_cache(maxsize=50000)
def _ttd_ffpoly_w_stratum(
    size, em, depth, sigma, J, sing, hard, mandatory):
  """Optional-mark polynomial of one exponential mass character.

  The scalar mass quotient factors the hard and mandatory histograms before
  constructing them.  Carrying its mark variable as a short polynomial
  shares the recursive traversal across every interpolation node.
  """
  assert len(hard) == len(mandatory) == depth
  if em:
    available = size - 1
    if sigma + sing > available:
      return (0,)
    root_lf = comb(available, sigma) * comb(available - sigma, sing)
    remaining = available - sigma - sing
  else:
    ownfree = sing + 1
    if sigma + ownfree > size:
      return (0,)
    root_lf = (comb(size, sigma) * comb(size - sigma, ownfree)
               * ownfree)
    remaining = size - sigma - ownfree
  if remaining < 2 * J or (J == 0 and remaining != 0):
    return (0,)
  m = 1 + sigma + sing + J
  tab = _ffmass_M_orbit_table(m, J, sigma)
  hsum, csum = sum(hard), sum(mandatory)
  numerator = (0,)
  for (qh, tg, own_open_count), mass in tab.items():
    scale = mass * hsum ** qh * csum ** own_open_count
    if scale:
      numerator = _ff_poly_add(
          numerator, _ttd_ffpoly_children(
              remaining, depth, tg, hard, mandatory), scale)
  numerator = (0,) * sigma + tuple(root_lf * v for v in numerator)
  divisor = math.factorial(J)
  quotients = tuple(divmod(v, divisor) for v in numerator)
  assert all(rem == 0 for _, rem in quotients), (
      size, em, depth, sigma, J, sing)
  return tuple(q for q, _ in quotients)


@lru_cache(maxsize=50000)
def _ttd_ffpoly_children(size, depth, targets, hard, mandatory):
  states = {size: (1,)}
  for target, guard in targets:
    next_states = {}
    for remaining, ways in states.items():
      for child_size in range(2, remaining + 1):
        value = _ttd_ffpoly_option(
            child_size, depth, target, guard, hard, mandatory)
        if value == (0,):
          continue
        left = remaining - child_size
        next_states[left] = _ff_poly_add(
            next_states.get(left, (0,)),
            _ff_poly_mul(ways, value), comb(remaining, child_size))
    states = next_states
  return states.get(0, (0,))


@lru_cache(maxsize=50000)
def _ttd_ffpoly_option(size, depth, target, guard, hard, mandatory):
  raw = _ttd_ffpoly_option_raw(
      size, depth, target, guard, hard, mandatory)
  # A child must contain at least one selected optional mark.
  return (0,) + raw[1:]


@lru_cache(maxsize=50000)
def _ttd_ffpoly_option_raw(size, depth, target, guard, hard, mandatory):
  total = (0,)
  for v in range(target + 1):
    base = 1 << v
    coefficient = (-1) ** (target - v) * comb(target, v)
    zero_hard = (0,) * depth + (base - 1,)
    zero_mandatory = (0,) * depth + (base - 1,)
    zero_pass = _ttd_ffpoly_w_all(
        size, depth + 1, zero_hard, zero_mandatory)
    if guard:
      pass_hard = tuple(a * base for a in hard) + (base - 1,)
      pass_mandatory = tuple(b * base for b in mandatory) + (base - 1,)
      selected = _ff_poly_add(_ttd_ffpoly_w_all(
          size, depth + 1, pass_hard, pass_mandatory), zero_pass, -1)
    else:
      selected = zero_pass
    total = _ff_poly_add(total, selected, coefficient)
  return total


@lru_cache(maxsize=50000)
def _ttd_ffpoly_w_all(size, depth, hard, mandatory):
  total = (0,)
  for em in (0, 1):
    for sigma, J, sing in _ttd_W_f1q_optional_tasks(size, em):
      value = _ttd_ffpoly_w_stratum(
          size, em, depth, sigma, J, sing, hard, mandatory)
      if em:
        value = (0,) + value
      total = _ff_poly_add(total, value, size if em else 1)
  return total


def _ttd_ffpoly_root_stratum(n, sigma, J, sing):
  available = n - 1
  remaining = available - sigma - sing
  root_lf = comb(available, sigma) * comb(available - sigma, sing)
  m = 1 + sigma + sing + J
  numerator = (0,)
  for targets, count in _ffmass_R_orbit_table(m, J, sigma).items():
    child = _ttd_ffpoly_children(
        remaining, 0, tuple((t, 0) for t in targets), (), ())
    numerator = _ff_poly_add(numerator, child, root_lf * count)
  numerator = (0,) * sigma + numerator
  divisor = math.factorial(J)
  quotients = tuple(divmod(v, divisor) for v in numerator)
  assert all(rem == 0 for _, rem in quotients), (n, sigma, J, sing)
  return tuple(q for q, _ in quotients)


def _ttd_ffpoly_clear():
  for fn in (_ttd_ffpoly_w_stratum, _ttd_ffpoly_children,
             _ttd_ffpoly_option, _ttd_ffpoly_option_raw,
             _ttd_ffpoly_w_all, _ffmass_category_transitions,
             _ffmass_population_transitions, _ffmass_joint_transitions,
             _ffmass_tree, _ffmass_tree_star, _ffmass_eligible_assembly,
             _ffmass_mapped_slot, _ffmass_level,
             _ffmass_M_orbit_table, _ffmass_R_orbit_table):
    fn.cache_clear()
  _ttd_clear_f1qs_optional_eval_caches()


def count_labeled_core_fiber0_optional_mass_poly(n, bounded=True):
  """Zero-extra optional-mark polynomial via shared mass characters."""
  if n < 2:
    raise ValueError(n)
  total = (0,)
  try:
    for sigma, J, sing in _ttd_core_fiber1_optional_tasks(n):
      total = _ff_poly_add(total,
          _ttd_ffpoly_root_stratum(n, sigma, J, sing))
    return total
  finally:
    if bounded:
      _ttd_ffpoly_clear()


def count_labeled_core_fiber0_optional_signed_poly(n, bounded=True):
  """Exact zero-extra signed contraction from one shared traversal."""
  poly = count_labeled_core_fiber0_optional_mass_poly(
      n, bounded=bounded)
  total = 0
  for p, coefficient in enumerate(poly[1:], 1):
    quotient, remainder = divmod(
        (-1) ** p * n * coefficient, p + 1)
    assert remainder == 0, (n, p, coefficient)
    total += quotient
  return total


def _ttd_child_options_f1qs_optional_eval_mass_many_raw_bounded(
    sz, targets, z, mod=0):
  """Stream all depth-zero target masses through each child stratum once."""
  targets = tuple(sorted(set(targets)))
  masses = {target: 0 for target in targets}
  if not mod:
    try:
      for em_c in (0, 1):
        if em_c and z == 0:
          continue
        for sigma, J, sing in _ttd_W_f1q_optional_tasks(sz, em_c):
          part = _ttd_ffmass_root(
              sz, targets, z, em_c, sigma, J, sing)
          for target in targets:
            masses[target] += part[target]
      return masses
    finally:
      _ttd_ffmass_clear()
      _ttd_clear_f1qs_optional_eval_caches()
  for em_c in (0, 1):
    scale = sz * z if em_c else 1
    if scale == 0:
      continue
    for sigma, J, sing in _ttd_W_f1q_optional_tasks(sz, em_c):
      m = 1 + sigma + sing + J
      for focus_child_count in range(m + 1):
        sub = _ttd_W_f1qs_optional_eval_stratum_c(
            sz, em_c, 1, sigma, J, sing, focus_child_count,
            z, mod)
        for (hv, counts), (mass, _settled, _opens) in sub.items():
          b_h = hv[0]
          for target in targets:
            lm, _lp, _lmand = _ttd_lift_f1q(
                target, (), b_h, 0, counts[0])
            masses[target] += scale * lm * mass
            if mod:
              masses[target] %= mod
        del sub
        _ttd_clear_f1qs_optional_eval_caches()
  return masses


def _ttd_child_options_f1qs_optional_eval_mass_many_raw_stratum_bounded(
    sz, targets, z, em_c, sigma, J, sing, focus_child_count, mod=0):
  """One additive scalar child stratum for checkpointed frontier runs."""
  targets = tuple(sorted(set(targets)))
  masses = {target: 0 for target in targets}
  scale = sz * z if em_c else 1
  if scale == 0:
    return masses
  if not mod:
    try:
      moments = []
      for v in range(max(targets, default=0) + 1):
        base = (1 << v) - 1
        moments.append(_ttd_ffmass_w_stratum(
            sz, em_c, 1, sigma, J, sing, focus_child_count,
            z, (base,), (base,)))
      return {target: scale * sum(
          (-1) ** (target - v) * comb(target, v) * moments[v]
          for v in range(target + 1)) for target in targets}
    finally:
      _ttd_ffmass_clear()
      _ttd_clear_f1qs_optional_eval_caches()
  sub = _ttd_W_f1qs_optional_eval_stratum_c(
      sz, em_c, 1, sigma, J, sing, focus_child_count, z, mod)
  for (hv, counts), (mass, _settled, _opens) in sub.items():
    b_h = hv[0]
    for target in targets:
      lm, _lp, _lmand = _ttd_lift_f1q(
          target, (), b_h, 0, counts[0])
      masses[target] += scale * lm * mass
      if mod:
        masses[target] %= mod
  del sub
  _ttd_clear_f1qs_optional_eval_caches()
  return masses


def _ttd_child_options_f1qs_optional_eval_mass_many_raw_root_stratum_bounded(
    sz, targets, z, em_c, sigma, J, sing, mod=0):
  """Sum one inner-root stratum, reusing child options across focus layers."""
  targets = tuple(sorted(set(targets)))
  masses = {target: 0 for target in targets}
  scale = sz * z if em_c else 1
  if scale == 0:
    return masses
  if not mod:
    try:
      return _ttd_ffmass_root(sz, targets, z, em_c, sigma, J, sing)
    finally:
      _ttd_ffmass_clear()
      _ttd_clear_f1qs_optional_eval_caches()
  option_cache = {}
  token = id(option_cache)
  _ttd_f1qs_eval_child_option_cache_registry[token] = option_cache
  try:
    m = 1 + sigma + sing + J
    moments = [0] * (max(targets, default=0) + 1)
    for focus_child_count in range(m + 1):
      layer = _ttd_W_f1qs_optional_eval_stratum_mass_moments_c(
          sz, em_c, sigma, J, sing, focus_child_count, z,
          len(moments) - 1, mod, option_cache)
      for v, value in enumerate(layer):
        moments[v] += value
        if mod:
          moments[v] %= mod
      _ttd_clear_f1qs_optional_eval_caches()
    for target in targets:
      masses[target] = scale * sum(
          (-1) ** (target - v) * comb(target, v) * moments[v]
          for v in range(target + 1))
      if mod:
        masses[target] %= mod
  finally:
    _ttd_f1qs_eval_child_option_cache_registry.pop(token, None)
    _ttd_clear_f1qs_optional_eval_caches()
  return masses


def _ttd_child_options_f1qs_optional_eval_mass_many_bounded(
    sz, targets, z, mod=0):
  """Evaluate all requested nonempty-mark depth-zero child masses."""
  targets = tuple(sorted(set(targets)))
  if z == 0:
    return {target: 0 for target in targets}
  raw = _ttd_child_options_f1qs_optional_eval_mass_many_raw_bounded(
      sz, targets, z, mod)
  constant = _ttd_child_options_f1qs_optional_eval_mass_many_raw_bounded(
      sz, targets, 0, mod)
  if mod:
    return {target: (raw[target] - constant[target]) % mod
            for target in targets}
  return {target: raw[target] - constant[target] for target in targets}


def _ttd_children_f1qs_optional_eval_bounded(
    sz_tot, J, depth, tg, z, mod=0, option_cache=None):
  """Allocate optional children through scalar sufficient statistics."""
  zkey = ((0,) * depth, (0,) * depth)
  zstat = (1, 0, (0,) * depth)
  if J == 0:
    return {zkey: zstat} if sz_tot == 0 else {}
  states = {(sz_tot, zkey): zstat}
  # The same slot relation is requested from many allocation states.  Keep
  # this memo local to one child allocator: it removes duplicate recursion
  # without extending the lifetime beyond one target signature.
  if option_cache is None:
    option_cache = {}
  for slot in range(J):
    nxt = {}
    t_c, g_c = tg[slot]
    for (szr, acc), (wm, ws, wo) in states.items():
      for sz in range(2, szr + 1):
        option_key = (sz, depth, t_c, g_c, z, mod)
        opts = option_cache.get(option_key)
        if opts is None:
          if sz == 8:
            opts = _ttd_child_options_f1qs_optional_eval_polynomial(
                sz, depth, t_c, g_c, z, mod)
          else:
            opts = _ttd_child_options_f1qs_optional_eval_bounded(
                sz, depth, t_c, g_c, z, mod)
          option_cache[option_key] = opts
        if not opts:
          continue
        lfc = comb(szr, sz)
        for (hadd, cadd), (om, os, oo) in opts.items():
          ah, ac = acc
          nh = tuple(ah[i] + hadd[i] for i in range(depth))
          nc = tuple(ac[i] + cadd[i] for i in range(depth))
          _ttd_stat_eval_add(
              nxt, (szr - sz, (nh, nc)), wm * om,
              ws * om + wm * os,
              tuple(wo[i] * om + wm * oo[i] for i in range(depth)),
              scale=lfc, mod=mod)
    states = nxt
  res = {}
  for (szr, acc), stat in states.items():
    if szr == 0:
      _ttd_stat_eval_add(res, acc, *stat, mod=mod)
  return res


def _ttd_core_fiber1_optional_eval_stratum_f1qs(
    n, sigma, J, sing, z, bounded=False, mod=0):
  """Evaluate a complete root stratum in the statistic quotient."""
  available = n - 1
  sz_rem = available - sigma - sing
  root_lf = comb(available, sigma) * comb(
      available - sigma, sing)
  m = 1 + sigma + sing + J
  numerator = 0
  for focus_child_count in range(m):
    tab = _ffd_R_orbit_table_f1qs_c(
        m, J, sigma, focus_child_count)
    for ts, (count, own_sum, return_sum) in tab.items():
      assert return_sum == 0
      tg = tuple((t, 0) for t in ts)
      for (_hv, _counts), (mass, settled, _opens) in \
          _ttd_children_f1qs_optional_eval_bounded(
              sz_rem, J, 0, tg, z, mod).items():
        numerator += root_lf * z ** sigma * (
            count * settled + own_sum * mass)
        if mod:
          numerator %= mod
    if bounded:
      _ttd_clear_f1qs_optional_eval_caches()
  numerator *= count_labeled_reducible_strong(2)
  if mod:
    return numerator * pow(math.factorial(J), -1, mod) % mod
  result, remainder = divmod(numerator, math.factorial(J))
  assert remainder == 0, (n, sigma, J, sing, z)
  return result


def _ttd_core_fiber0_optional_eval_root_f1qs(
    n, sigma, J, sing, z, bounded=False, mod=0):
  """Evaluate one complete zero-extra root stratum at ``z``.

  Unlike the polynomial frontier constructor, this contracts all root focus
  layers and signature rows while their child relations are scalar.  It is
  therefore the bounded-memory fallback for the final one-child strata.
  The returned value includes the common ``J!`` division.
  """
  available = n - 1
  sz_rem = available - sigma - sing
  root_lf = comb(available, sigma) * comb(
      available - sigma, sing)
  m = 1 + sigma + sing + J
  if J == 1:
    # With one child the root quotient depends on the child relation only
    # through its target value.  Aggregate every focus/signature multiplicity
    # first, then build each distinct child target exactly once.
    target_weights = {}
    for focus_child_count in range(m):
      tab = _ffd_R_orbit_table_f1qs_c(
          m, J, sigma, focus_child_count)
      for ts, (count, _own_sum, return_sum) in tab.items():
        assert return_sum == 0 and len(ts) == 1
        target_weights[ts[0]] = target_weights.get(ts[0], 0) + count
    common = root_lf * z ** sigma
    child_masses = _ttd_child_options_f1qs_optional_eval_mass_many_bounded(
        sz_rem, tuple(target_weights), z, mod)
    numerator = 0
    for target, weight in target_weights.items():
      numerator += common * weight * child_masses[target]
      if mod:
        numerator %= mod
    if bounded:
      _ttd_clear_f1qs_optional_eval_caches()
    return numerator % mod if mod else numerator
  numerator = 0
  for focus_child_count in range(m):
    tab = _ffd_R_orbit_table_f1qs_c(
        m, J, sigma, focus_child_count)
    for ts, (count, _own_sum, return_sum) in tab.items():
      assert return_sum == 0
      tg = tuple((t, 0) for t in ts)
      for (_hv, _counts), (mass, _settled, _opens) in \
          _ttd_children_f1qs_optional_eval_bounded(
              sz_rem, J, 0, tg, z, mod).items():
        numerator += root_lf * z ** sigma * count * mass
        if mod:
          numerator %= mod
    if bounded:
      _ttd_clear_f1qs_optional_eval_caches()
  divisor = math.factorial(J)
  if mod:
    return numerator * pow(divisor, -1, mod) % mod
  result, remainder = divmod(numerator, divisor)
  assert remainder == 0, (n, sigma, J, sing, z)
  return result

@lru_cache(None)
def _ttd_W_f1q_optional_eval_stratum(
    size, em, depth, sigma, J, sing, z, bounded=False, mod=0):
  if em:
    available = size - 1
    if sigma + sing > available:
      return {}
    root_lf = comb(available, sigma) * comb(
        available - sigma, sing)
    sz_rem = available - sigma - sing
  else:
    ownfree = sing + 1
    if sigma + ownfree > size:
      return {}
    root_lf = (comb(size, sigma) * comb(size - sigma, ownfree)
               * ownfree)
    sz_rem = size - sigma - ownfree
  if sz_rem < 2 * J or (J == 0 and sz_rem != 0):
    return {}
  m = 1 + sigma + sing + J
  tab = _ffd_M_orbit_table_f1q(m, J, sigma)
  if not tab:
    return {}
  fJ = math.factorial(J)
  tmp = {}
  for (qh, tg, fs), cnt in tab.items():
    child_allocator = (_ttd_children_f1q_optional_eval_bounded
                       if bounded else _ttd_children_f1q_optional_eval)
    combs = child_allocator(sz_rem, J, depth, tg, z, mod)
    if not combs:
      continue
    own_set_sum = fs[1]
    own_open_count = fs[2]
    own_open_sum = fs[3]
    for h in _sc_hists(qh, depth):
      hardways = math.factorial(qh)
      for x in h:
        hardways //= math.factorial(x)
      factor = root_lf * cnt * hardways * z ** sigma
      if factor == 0:
        continue
      for counts, openways, own_sums in _ttd_open_stat_splits(
          own_open_count, own_open_sum, depth):
        for (hv, cv), (cw, cs, co) in combs.items():
          nh = tuple(h[i] + hv[i] for i in range(depth))
          nc = tuple(counts[i] + cv[i] for i in range(depth))
          _ttd_stat_eval_add(
              tmp, (nh, nc), openways * cw,
              openways * (cs + cw * own_set_sum),
              tuple(openways * co[i] + cw * own_sums[i]
                    for i in range(depth)), scale=factor, mod=mod)
  out = {}
  for state, (mass, settled, opens) in tmp.items():
    if mod:
      inv = pow(fJ, -1, mod)
      dm, ds = mass * inv % mod, settled * inv % mod
      divided_opens = [value * inv % mod for value in opens]
    else:
      dm, rm = divmod(mass, fJ)
      ds, rs = divmod(settled, fJ)
      divided_opens = []
      for value in opens:
        q, r = divmod(value, fJ)
        assert r == 0, (size, em, depth, sigma, J, sing, state, z)
        divided_opens.append(q)
      assert rm == 0 and rs == 0, (
          size, em, depth, sigma, J, sing, state, z)
    _ttd_stat_eval_add(
        out, state, dm, ds, tuple(divided_opens), mod=mod)
  return out

@lru_cache(None)
def _ttd_core_fiber1_optional_eval_signature(
    n, sigma, J, sing, signature_index, z, bounded=False, mod=0):
  available = n - 1
  sz_rem = available - sigma - sing
  root_lf = comb(available, sigma) * comb(
      available - sigma, sing)
  m = 1 + sigma + sing + J
  rows = _ttd_core_fiber1_optional_signature_rows(m, J, sigma)
  if not 0 <= signature_index < len(rows):
    raise IndexError((n, sigma, J, sing, signature_index))
  (ts, own_sum), cnt = rows[signature_index]
  tg = tuple((t, 0) for t in ts)
  numerator = 0
  child_allocator = (_ttd_children_f1q_optional_eval_bounded
                     if bounded else _ttd_children_f1q_optional_eval)
  for (_hv, _counts), (mass, settled, _opens) in \
      child_allocator(sz_rem, J, 0, tg, z, mod).items():
    numerator += settled + own_sum * mass
    if mod:
      numerator %= mod
  result = (count_labeled_reducible_strong(2) * root_lf * cnt
            * z ** sigma * numerator)
  if mod:
    result %= mod
  if bounded:
    for fn in (_ttd_child_options_f1q_optional_eval_raw,
               _ttd_child_options_f1q_optional_eval,
               _ttd_children_f1q_optional_eval,
               _ttd_W_f1q_optional_eval_stratum,
               _ttd_W_f1q_optional_eval):
      fn.cache_clear()
  return result

@lru_cache(None)
def _ttd_core_fiber1_optional_eval_stratum(
    n, sigma, J, sing, z, bounded=False, mod=0):
  nrows = _ttd_core_fiber1_optional_signature_count(
      n, sigma, J, sing)
  if nrows == 0:
    return 0
  numerator = sum(
      _ttd_core_fiber1_optional_eval_signature(
          n, sigma, J, sing, signature_index, z,
          bounded=bounded, mod=mod)
      for signature_index in range(nrows))
  if mod:
    q = numerator * pow(math.factorial(J), -1, mod) % mod
  else:
    q, r = divmod(numerator, math.factorial(J))
    assert r == 0, (n, sigma, J, sing, z)
  if bounded:
    for fn in (_ttd_child_options_f1q_optional_eval_raw,
               _ttd_child_options_f1q_optional_eval,
               _ttd_children_f1q_optional_eval,
               _ttd_W_f1q_optional_eval_stratum,
               _ttd_W_f1q_optional_eval):
      fn.cache_clear()
  return q

@lru_cache(None)
def count_labeled_core_fiber1_optional_eval(
    n, z, bounded=False, mod=0):
  """Evaluate the complete one-label optional-mark polynomial at ``z``."""
  if n < 2:
    raise ValueError(n)
  total = sum(_ttd_core_fiber1_optional_eval_stratum(
      n, sigma, J, sing, z, bounded=bounded, mod=mod)
              for sigma, J, sing in _ttd_core_fiber1_optional_tasks(n))
  return total % mod if mod else total

@lru_cache(None)
def _ttd_fiber1_optional_eval_nodes(degree):
  """Small distinct integer nodes, ordered around the integration interval."""
  nodes = [0]
  distance = 1
  while len(nodes) <= degree:
    nodes.append(-distance)
    if len(nodes) <= degree:
      nodes.append(distance)
    distance += 1
  return tuple(nodes)

@lru_cache(None)
def _ttd_fiber1_optional_integral_weights(degree):
  """Lagrange weights for exact integration from 0 to -1."""
  nodes = _ttd_fiber1_optional_eval_nodes(degree)
  weights = []
  for j, xj in enumerate(nodes):
    basis = [Fraction(1)]
    denominator = 1
    for i, xi in enumerate(nodes):
      if i == j:
        continue
      nxt = [Fraction(0)] * (len(basis) + 1)
      for power, coefficient in enumerate(basis):
        nxt[power] -= xi * coefficient
        nxt[power + 1] += coefficient
      basis = nxt
      denominator *= xj - xi
    integral = sum(
        coefficient * Fraction((-1) ** (power + 1), power + 1)
        for power, coefficient in enumerate(basis))
    weights.append(integral / denominator)
  return tuple(weights)

# -- one-label optional-mark polynomial in a compact message semiring ---
# This carries only total mass and the first extra-label weight in the
# settled/open bins.  It is the one-label specialization of the independently
# checked colored-message tower in probes/fiber2_colored_tower.py.

_F1POLY_DEGREE_LIMIT = 0


class _F1Poly:
    __slots__ = ("coeffs",)

    def __init__(self, coeffs):
        coeffs = tuple(coeffs[:_F1POLY_DEGREE_LIMIT + 1])
        while coeffs and coeffs[-1] == 0:
            coeffs = coeffs[:-1]
        self.coeffs = coeffs

    @staticmethod
    def coerce(value):
        return value if isinstance(value, _F1Poly) else _F1Poly((value,))

    def __hash__(self):
        return hash(self.coeffs)

    def __eq__(self, other):
        return isinstance(other, _F1Poly) and self.coeffs == other.coeffs

    def __bool__(self):
        return bool(self.coeffs)

    def __add__(self, other):
        other = self.coerce(other)
        length = max(len(self.coeffs), len(other.coeffs))
        return _F1Poly(tuple(
            (self.coeffs[i] if i < len(self.coeffs) else 0)
            + (other.coeffs[i] if i < len(other.coeffs) else 0)
            for i in range(length)))

    __radd__ = __add__

    def __neg__(self):
        return _F1Poly(tuple(-x for x in self.coeffs))

    def __sub__(self, other):
        return self + (-self.coerce(other))

    def __rsub__(self, other):
        return self.coerce(other) + (-self)

    def __mul__(self, other):
        other = self.coerce(other)
        if not self or not other:
            return _F1Poly(())
        length = min(_F1POLY_DEGREE_LIMIT + 1,
                     len(self.coeffs) + len(other.coeffs) - 1)
        out = [0] * length
        for i, left in enumerate(self.coeffs):
            for j, right in enumerate(other.coeffs):
                if i + j < length:
                    out[i + j] += left * right
        return _F1Poly(out)

    __rmul__ = __mul__

    def __pow__(self, power):
        out = _F1Poly((1,))
        base = self
        while power:
            if power & 1:
                out *= base
            base *= base
            power >>= 1
        return out

    def __divmod__(self, divisor):
        pairs = tuple(divmod(value, divisor) for value in self.coeffs)
        remainder = tuple(r for _q, r in pairs)
        return _F1Poly(tuple(q for q, _r in pairs)), (
            0 if not any(remainder) else remainder)


def _f1poly_stat_add(out, key, stat, scale=1):
    if not scale:
        return
    old = out.get(key, (0, 0, 0))
    value = tuple(old[i] + scale * stat[i] for i in range(3))
    if any(value):
        out[key] = value
    else:
        out.pop(key, None)


def _f1poly_stat_mul(left, right):
    lm, ls, lo = left
    rm, rs, ro = right
    return lm * rm, ls * rm + lm * rs, lo * rm + lm * ro


@lru_cache(None)
def _f1poly_asm_eligible(child_count, free_count, embedded_bits,
                 return_flag, required):
    n = child_count
    embedded = _bit_count(embedded_bits)
    portals = n - embedded
    needed_embedded = _bit_count(required & embedded_bits)
    needed_portal = _bit_count(required & ~embedded_bits)

    def choose(total, selected):
        return comb(total, selected) if 0 <= selected <= total else 0

    out = {}
    for shape in (_ff_rooted_tree_shapes(n + 1) if n else (None,)):
        if n:
            targets, (n00, n01, n10, n11) = _ff_shape_focus_data(shape)
        else:
            targets, n00, n01, n10, n11 = (), 0, 0, 0, 0
        exits = n10 + n11
        eligible = 0
        for pin in range(needed_portal, portals + 1):
            pout = portals - pin
            eligible += (
                choose(portals - needed_portal, pin - needed_portal)
                * choose(embedded - needed_embedded,
                         exits - pin - needed_embedded)
                * choose(exits - pin, n11 - pin)
                * choose(n - exits - pout, n01 - pout))
        if not eligible:
            continue
        if n:
            shape_factor, remainder = divmod(
                math.factorial(n00) * math.factorial(n01) * math.factorial(n10)
                * math.factorial(n11), _ff_shape_aut(shape))
            assert remainder == 0
        else:
            shape_factor = 1
        predecessors = [0] * n
        for i, target in enumerate(targets):
            if target >= 0:
                predecessors[target] |= 1 << i
        for ((degree, rin, rout), (_n0, n1)), stat in _ffdp_stat_tree(
                n, free_count, return_flag, tuple(predecessors)).items():
            key = (degree, required, rin, rout, n1)
            _f1poly_stat_add(out, key, stat, eligible * shape_factor)
    return out


@lru_cache(None)
def _f1poly_mapped_slot(size, mtot, ctot, embedded, return_flag):
    sub = _f1poly_level(size - 1, mtot - (embedded == "m"),
                ctot - (embedded == "c"), return_flag)
    out = {}
    for (degree, return_degree, targets, hard, opened), stat in sub.items():
        for bit in ((1,) if degree - return_degree == 0 else (0, 1)):
            target = degree - return_degree + bit
            atom = (1, 0, 0)
            if embedded == "c":
                key = (targets + ((target, return_degree),), hard, opened)
            elif embedded == "m":
                key = (targets, hard + return_degree, opened)
            elif return_degree:
                key = (targets, hard, opened + 1)
                atom = (1, 0, 3 ** target)
            else:
                key = (targets, hard, opened)
                atom = (1, 3 ** target, 0)
            _f1poly_stat_add(out, key, _f1poly_stat_mul(stat, atom))
    return out


@lru_cache(None)
def _f1poly_level(k, marked, children_count, hard_count):
    result = {}
    if not (0 <= marked + children_count + hard_count <= k
            and min(marked, children_count) >= 0):
        return result
    for child_count in range(k + 1):
        acc = {}

        def rec(index, size_left, marked_left, children_left, free_left,
                hard_left, embits, required, slots, descriptions, weight):
            if index == child_count:
                if marked_left or children_left or size_left - hard_left != free_left:
                    return
                multiplicities = Counter(descriptions)
                permutation = math.factorial(child_count)
                for multiplicity in multiplicities.values():
                    permutation //= math.factorial(multiplicity)
                products = {((), 0, 0): (1, 0, 0)}
                for slot in slots:
                    nxt = {}
                    for (targets, hard, opened), left in products.items():
                        for (added_targets, added_hard, added_open), right in slot.items():
                            key = (tuple(sorted(targets + added_targets)),
                                   hard + added_hard, opened + added_open)
                            _f1poly_stat_add(nxt, key, _f1poly_stat_mul(left, right))
                    products = nxt
                table = _f1poly_asm_eligible(child_count, size_left, embits,
                                     hard_left, required)
                for (degree, _mask, rin, rout, open_count), assembly in table.items():
                    if not hard_left and (rin or rout):
                        continue
                    for (targets, hard, opened), product in products.items():
                        key = (degree, rout if hard_left else 0, targets,
                               hard, opened + open_count)
                        _f1poly_stat_add(acc, key, _f1poly_stat_mul(product, assembly),
                                 weight * permutation)
                return
            for size, mtot, ctot, embedded, return_bit in _ff_slot_types(
                    size_left, marked_left, children_left, hard_left):
                desc = (size, mtot, ctot,
                        {"m": 0, "c": 1, "f": 2}[embedded], return_bit)
                if descriptions and desc < descriptions[-1]:
                    continue
                ordinary = size - mtot - ctot - return_bit
                if ordinary > free_left:
                    continue
                labels = (comb(marked_left, mtot)
                          * comb(children_left, ctot)
                          * comb(free_left, ordinary))
                labels *= {"m": mtot, "c": ctot, "f": ordinary}[embedded]
                if not labels:
                    continue
                mapped = _f1poly_mapped_slot(size, mtot, ctot, embedded, return_bit)
                if not mapped:
                    continue
                embedded_bit = int(embedded in ("m", "c"))
                rec(index + 1, size_left - size,
                    marked_left - mtot, children_left - ctot,
                    free_left - ordinary, hard_left - return_bit,
                    embits | (embedded_bit << index),
                    required | (return_bit << index), slots + [mapped],
                    descriptions + (desc,), weight * labels)

        rec(0, k, marked, children_count, k - marked - children_count - hard_count,
            hard_count, 0, 0, [], (), 1)
        denominator = math.factorial(child_count)
        for key, stat in acc.items():
            divided = tuple(divmod(value, denominator) for value in stat)
            assert all(remainder == 0 for _value, remainder in divided)
            _f1poly_stat_add(result, key, tuple(value for value, _remainder in divided))
    return result


@lru_cache(None)
def _f1poly_M_orbit_table(m, J, sigma):
    out = {}
    for (_degree, rdegree, targets, hard, opened), stat in _f1poly_level(
            m, sigma, J, 1).items():
        _f1poly_stat_add(out, (hard + rdegree, tuple(sorted(targets)), opened), stat)
    return out


@lru_cache(None)
def _f1poly_R_orbit_table(m, J, sigma):
    out = {}
    for (_degree, rdegree, targets, hard, opened), stat in _f1poly_level(
            m - 1, sigma, J, 0).items():
        assert rdegree == hard == opened == 0
        _f1poly_stat_add(out, tuple(sorted(target for target, _guard in targets)), stat)
    return out


def _f1poly_msg_add(out, key, message, scale=1):
    if not scale:
        return
    old = out.get(key, (0,) * len(message))
    value = tuple(old[i] + scale * message[i] for i in range(len(message)))
    if any(value):
        out[key] = value
    else:
        out.pop(key, None)


def _f1poly_msg_mul(left, right):
    assert len(left) == len(right)
    return (left[0] * right[0],) + tuple(
        left[i] * right[0] + left[0] * right[i]
        for i in range(1, len(left)))


def _f1poly_lift_bin(message, count, location, targets, mandatory):
    b0 = 2 ** targets - int(mandatory)
    b3 = 4 ** targets - int(mandatory)
    base = b0 ** count
    out = [message[0] * base]
    for index, value in enumerate(message[1:], 1):
        if index == location + 1:
            factor = b3 * b0 ** (count - 1) if count else 0
        else:
            factor = base
        out.append(value * factor)
    return tuple(out)


def _f1poly_settle_last(message):
    out = list(message[:-1])
    out[1] += message[-1]
    return tuple(out)


def _f1poly_coverage_lift(message, counts, targets, hard_pass, hard_mandatory):
    out = {}
    for available in range(targets + 1):
        factor = ((-1) ** (targets - available) * comb(targets, available)
                  * 2 ** (available * hard_pass)
                  * (2 ** available - 1) ** hard_mandatory)
        if not factor:
            continue
        current = message
        for location, count in enumerate(counts, 1):
            current = _f1poly_lift_bin(current, count, location, available,
                               location == len(counts))
        _f1poly_msg_add(out, (), _f1poly_settle_last(current), factor)
    return out.get((), (0,) * (len(message) - 1))


def _f1poly_split_last(message, count, destinations):
    destinations = tuple(destinations)
    out = {}
    source_value = message[-1]
    for counts in _ffdp_comp_table(count, len(destinations)):
        ways = _ffdp_multinom(count, counts)
        value = [message[0] * ways, message[1] * ways]
        value.extend(message[2 + i] * ways for i in range(len(destinations)))
        if count and source_value:
            for i, amount in enumerate(counts):
                value[2 + i] += source_value * ways * amount // count
        _f1poly_msg_add(out, counts, tuple(value))
    return out


@lru_cache(None)
def _f1poly_W(size, embedded, depth, z):
    out = {}
    for sigma, J, sing in _ttd_W_f1q_optional_tasks(size, embedded):
        for state, message in _f1poly_W_stratum(
                size, embedded, depth, sigma, J, sing, z).items():
            _f1poly_msg_add(out, state, message)
    return out


@lru_cache(None)
def _f1poly_child_options_raw(size, depth, target, guard, z):
    out = {}
    for embedded in (0, 1):
        scale = size * z if embedded else 1
        if not scale:
            continue
        for (hard, counts), child_message in _f1poly_W(
                size, embedded, depth + 1, z).items():
            hard_pass = sum(hard[:depth])
            hard_mandatory = hard[depth]
            pass_count = hard_pass + sum(counts[:depth])
            if int(pass_count > 0) != guard:
                continue
            lifted = _f1poly_coverage_lift(child_message, counts, target,
                                   hard_pass, hard_mandatory)
            if any(lifted):
                key = (tuple(hard[:depth]), tuple(counts[:depth]))
                _f1poly_msg_add(out, key, lifted, scale)
    return out


@lru_cache(None)
def _f1poly_child_options(size, depth, target, guard, z):
    if z == 0:
        return {}
    raw = _f1poly_child_options_raw(size, depth, target, guard, z)
    constant = _f1poly_child_options_raw(size, depth, target, guard, 0)
    out = {}
    for key in set(raw) | set(constant):
        _f1poly_msg_add(out, key, raw.get(key, (0,) * (depth + 2)))
        _f1poly_msg_add(out, key, constant.get(key, (0,) * (depth + 2)), -1)
    return out


@lru_cache(None)
def _f1poly_children(total_size, J, depth, targets, z):
    zero_state = ((0,) * depth, (0,) * depth)
    unit = (1,) + (0,) * (depth + 1)
    if J == 0:
        return {zero_state: unit} if total_size == 0 else {}
    states = {(total_size, zero_state): unit}
    for slot in range(J):
        nxt = {}
        target, guard = targets[slot]
        for (remaining, acc), state_message in states.items():
            for size in range(2, remaining + 1):
                options = _f1poly_child_options(size, depth, target, guard, z)
                if not options:
                    continue
                label_factor = comb(remaining, size)
                for (hard_add, count_add), option_message in options.items():
                    hard, counts = acc
                    key = (remaining - size,
                           (tuple(hard[i] + hard_add[i] for i in range(depth)),
                            tuple(counts[i] + count_add[i] for i in range(depth))))
                    _f1poly_msg_add(nxt, key, _f1poly_msg_mul(state_message, option_message),
                            label_factor)
        states = nxt
    out = {}
    for (remaining, acc), message in states.items():
        if remaining == 0:
            _f1poly_msg_add(out, acc, message)
    return out


@lru_cache(None)
def _f1poly_W_stratum(size, embedded, depth, sigma, J, sing, z):
    if embedded:
        available = size - 1
        if sigma + sing > available:
            return {}
        root_labels = comb(available, sigma) * comb(available - sigma, sing)
        remaining = available - sigma - sing
    else:
        ownfree = sing + 1
        if sigma + ownfree > size:
            return {}
        root_labels = (comb(size, sigma) * comb(size - sigma, ownfree)
                       * ownfree)
        remaining = size - sigma - ownfree
    if remaining < 2 * J or (J == 0 and remaining != 0):
        return {}
    m = 1 + sigma + sing + J
    denominator = math.factorial(J)
    temporary = {}
    for (hard_count, targets, opened), own_stat in _f1poly_M_orbit_table(
            m, J, sigma).items():
        child_tables = _f1poly_children(remaining, J, depth, targets, z)
        if not child_tables:
            continue
        if depth == 0:
            if opened:
                continue
            splits = {(): (own_stat[0], own_stat[1])}
        else:
            own_message = (own_stat[0], own_stat[1]) + (0,) * depth + (own_stat[2],)
            splits = _f1poly_split_last(own_message, opened, range(1, depth + 1))
        for hard in _sc_hists(hard_count, depth):
            ways = math.factorial(hard_count)
            for count in hard:
                ways //= math.factorial(count)
            factor = root_labels * ways * z ** sigma
            if not factor:
                continue
            for own_counts, split_message in splits.items():
                for (child_hard, child_counts), child_message in child_tables.items():
                    key = (tuple(hard[i] + child_hard[i] for i in range(depth)),
                           tuple(own_counts[i] + child_counts[i] for i in range(depth)))
                    _f1poly_msg_add(temporary, key, _f1poly_msg_mul(split_message, child_message),
                            factor)
    out = {}
    for state, message in temporary.items():
        divided = tuple(divmod(value, denominator) for value in message)
        assert all(remainder == 0 for _value, remainder in divided)
        _f1poly_msg_add(out, state, tuple(value for value, _remainder in divided))
    return out


def _f1poly_core_stratum(n, sigma, J, sing, z):
    available = n - 1
    remaining = available - sigma - sing
    root_labels = comb(available, sigma) * comb(available - sigma, sing)
    m = 1 + sigma + sing + J
    denominator = math.factorial(J)
    numerator = (0, 0)
    for targets, own_stat in _f1poly_R_orbit_table(m, J, sigma).items():
        own_message = (own_stat[0], own_stat[1])
        child_targets = tuple((target, 0) for target in targets)
        for (_hard, _counts), child_message in _f1poly_children(
                remaining, J, 0, child_targets, z).items():
            numerator = tuple(a + root_labels * z ** sigma * b
                              for a, b in zip(
                                  numerator, _f1poly_msg_mul(own_message, child_message)))
    divided = tuple(divmod(value, denominator) for value in numerator)
    assert all(remainder == 0 for _value, remainder in divided)
    return tuple(value for value, _remainder in divided)


def _f1poly_optional_poly(n):
  global _F1POLY_DEGREE_LIMIT
  # Polynomial objects are truncated at a process-global degree.  Never
  # reuse a cached object created under another requested order.
  _f1poly_clear()
  _F1POLY_DEGREE_LIMIT = n - 1
  z = _F1Poly((0, 1))
  total = _F1Poly(())
  for sigma, J, sing in _ttd_core_fiber1_optional_tasks(n):
    total += _f1poly_core_stratum(n, sigma, J, sing, z)[1]
  return total.coeffs


def _f1poly_clear():
    for function in (_f1poly_asm_eligible, _f1poly_mapped_slot, _f1poly_level, _f1poly_M_orbit_table,
                     _f1poly_R_orbit_table, _f1poly_W, _f1poly_child_options_raw, _f1poly_child_options,
                     _f1poly_children, _f1poly_W_stratum):
        function.cache_clear()
    _ffdp_stat_tree.cache_clear()
    _ffdp_solve_stat_c0.cache_clear()
    _ff_state.clear()


def count_labeled_core_fiber1_optional_signed_eval(
    n, bounded=False, evaluations=None):
  """Signed contraction from a one-pass one-label mark polynomial.

  For ``P(z)=sum_p A[p] z^p`` the wanted contraction is

      -n * integral_0^-1 P(z) dz - n * P(0).

  The default carries the optional-mark variable once through a compact
  `(mass, settled first moment, open first moment)` message semiring.
  ``evaluations`` retains the independent scalar-node/checkpoint route.
  """
  if evaluations is None:
    try:
      poly = _f1poly_optional_poly(n)
      signed = sum(((-1) ** p * Fraction(n * poly[p], p + 1)
                    for p in range(1, len(poly))), Fraction(0))
      assert signed.denominator == 1, (n, signed)
      return signed.numerator
    finally:
      if bounded:
        _f1poly_clear()
  # A nonempty fiber needs an unmarked attachment vertex in the core, so the
  # coefficient of z**(n-1) vanishes for every positive extra count.
  degree = max(0, n - 2)
  nodes = _ttd_fiber1_optional_eval_nodes(degree)
  missing = [z for z in nodes if z not in evaluations]
  if missing:
    raise ValueError(("missing interpolation nodes", missing))
  integral = sum((weight * evaluations[z]
                  for z, weight in zip(
                      nodes, _ttd_fiber1_optional_integral_weights(degree))),
                 Fraction(0))
  signed = -n * integral - n * evaluations[0]
  assert signed.denominator == 1, (n, signed)
  return signed.numerator

def count_labeled_core_fiber0_optional_eval(n, z, bounded=True):
  """Evaluate the zero-extra optional-mark core polynomial at one node."""
  if n < 2:
    raise ValueError(n)
  return sum(_ttd_core_fiber0_optional_eval_root_f1qs(
      n, sigma, J, sing, z, bounded=bounded)
      for sigma, J, sing in _ttd_core_fiber1_optional_tasks(n))

def count_labeled_core_fiber0_optional_signed_eval(
    n, bounded=True, evaluations=None):
  """Exact zero-extra inclusion--exclusion via scalar evaluations.

  The optional-mark polynomial has degree at most ``n-1``.  Its signed
  contraction uses the same integral functional as the one-extra fiber,
  without constructing all fixed-mark core histograms independently.
  """
  degree = n - 1
  nodes = _ttd_fiber1_optional_eval_nodes(degree)
  if evaluations is None:
    evaluations = {
        z: count_labeled_core_fiber0_optional_eval(n, z, bounded=bounded)
        for z in nodes}
  missing = [z for z in nodes if z not in evaluations]
  if missing:
    raise ValueError(("missing interpolation nodes", missing))
  integral = sum((weight * evaluations[z]
                  for z, weight in zip(
                      nodes, _ttd_fiber1_optional_integral_weights(degree))),
                 Fraction(0))
  signed = -n * integral - n * evaluations[0]
  assert signed.denominator == 1, (n, signed)
  return signed.numerator

def count_labeled_core_fiber1_optional_signed_eval_mod(
    n, mod, bounded=False, evaluations=None):
  """Signed scalar contraction in ``Z/mod Z``.

  For a prime modulus larger than ``n``, every denominator in the Lagrange
  integration weights and every child-slot factorial is invertible.  This is
  the same recurrence as :func:`count_labeled_core_fiber1_optional_signed_eval`
  with all sufficient statistics reduced after each accumulation.  Several
  independent residues can therefore be combined by CRT into an exact
  integer certificate while avoiding the large Python integers that dominate
  the width-10 memory footprint.
  """
  if mod <= n:
    raise ValueError(("modulus must exceed interpolation degree", n, mod))
  degree = max(0, n - 2)
  nodes = _ttd_fiber1_optional_eval_nodes(degree)
  if evaluations is None:
    evaluations = {
        z: count_labeled_core_fiber1_optional_eval(
            n, z, bounded=bounded, mod=mod)
        for z in nodes}
  missing = [z for z in nodes if z not in evaluations]
  if missing:
    raise ValueError(("missing interpolation nodes", missing))
  integral = 0
  for z, weight in zip(
      nodes, _ttd_fiber1_optional_integral_weights(degree)):
    wmod = (weight.numerator * pow(weight.denominator, -1, mod)) % mod
    integral = (integral + wmod * evaluations[z]) % mod
  return (-n * integral - n * evaluations[0]) % mod

# The preceding pair quotient is the degree-one instance of a complete
# sufficient-statistic family.  For e free labels define the EGF-normalized
# atom
#
#   P_d[a] = W(a+1) (2^(a+1)-1)^d,             0 <= a <= e.
#
# Then core_fiber(degrees,e) is coefficient e of the binomial-convolution
# product of the atoms P_d.  Thus a settled degree multiset can be discarded
# in favour of only e+1 integers.  This removes the full degree-table
# materialization from every fixed-e moment stratum, not merely e=1.

@lru_cache(None)
def _ttd_fiber_atom(degree, extra):
  return tuple(count_labeled_reducible_strong(a + 1)
               * ((1 << (a + 1)) - 1) ** degree
               for a in range(extra + 1))

def _ttd_poly_mul(left, right):
  """Product in EGF-normalized coordinates (integer binomial convolution)."""
  e = len(left) - 1
  return tuple(sum(comb(k, i) * left[i] * right[k - i]
                   for i in range(k + 1))
               for k in range(e + 1))

def _ttd_poly_scale(poly, scalar):
  return tuple(scalar * x for x in poly)

def _ttd_fiber_vec_add(out, key, vec, mod=0):
  """Accumulate one fixed-width EGF fiber vector in an optional table."""
  if mod:
    vec = tuple(x % mod for x in vec)
  old = out.get(key)
  if old is None:
    if any(vec):
      out[key] = vec
    return
  if mod:
    value = tuple((x + y) % mod for x, y in zip(old, vec))
  else:
    value = tuple(x + y for x, y in zip(old, vec))
  if any(value):
    out[key] = value
  else:
    out.pop(key, None)

def _ttd_fiber_vec_scale(vec, scalar, mod=0):
  if mod:
    return tuple(scalar * x % mod for x in vec)
  return tuple(scalar * x for x in vec)

def _ttd_fiber_vec_mul(left, right, mod=0):
  """EGF binomial convolution, optionally in a finite field."""
  e = len(left) - 1
  if mod:
    return tuple(sum(comb(k, i) * left[i] * right[k - i]
                     for i in range(k + 1)) % mod
                 for k in range(e + 1))
  return _ttd_poly_mul(left, right)

def _ttd_mark_fe_add(left, right, extra):
  """Add mark polynomials whose coefficients are fiber EGF vectors."""
  zero = (0,) * (extra + 1)
  size = max(len(left), len(right))
  out = []
  for i in range(size):
    a = left[i] if i < len(left) else zero
    b = right[i] if i < len(right) else zero
    out.append(tuple(a[j] + b[j] for j in range(extra + 1)))
  while out and not any(out[-1]):
    out.pop()
  return tuple(out)

def _ttd_mark_fe_scale_shift(poly, scalar, shift, extra):
  if scalar == 0 or not poly:
    return ()
  zero = (0,) * (extra + 1)
  return ((zero,) * shift
          + tuple(_ttd_poly_scale(coefficient, scalar)
                  for coefficient in poly))

def _ttd_mark_fe_mul(left, right, extra):
  """Cauchy product in mark degree, EGF product in free-label degree."""
  if not left or not right:
    return ()
  zero = (0,) * (extra + 1)
  out = [zero for _ in range(len(left) + len(right) - 1)]
  for i, a in enumerate(left):
    if not any(a):
      continue
    for j, b in enumerate(right):
      if not any(b):
        continue
      product = _ttd_poly_mul(a, b)
      old = out[i + j]
      out[i + j] = tuple(old[k] + product[k]
                         for k in range(extra + 1))
  while out and not any(out[-1]):
    out.pop()
  return tuple(out)

def _ttd_mark_fe_add_to(dst, key, poly, extra):
  if not poly:
    return
  dst[key] = _ttd_mark_fe_add(dst.get(key, ()), poly, extra)

def _ttd_poly_add(dst, key, poly):
  old = dst.get(key)
  if old is None:
    dst[key] = poly
  else:
    dst[key] = tuple(x + y for x, y in zip(old, poly))

@lru_cache(None)
def _ttd_degree_poly(degrees, extra):
  poly = (1,) + (0,) * extra
  for degree in degrees:
    poly = _ttd_poly_mul(poly, _ttd_fiber_atom(degree, extra))
  return poly

@lru_cache(None)
def _ttd_lift_fe(t, pass_bins, b_h, a_h, mand, extra):
  """Coverage lift with every settled degree reduced to an EGF vector."""
  out = {}
  for (nbins, settled), weight in _ttd_lift(
      t, pass_bins, b_h, a_h, mand).items():
    poly = _ttd_poly_scale(_ttd_degree_poly(settled, extra), weight)
    _ttd_poly_add(out, nbins, poly)
  return out

@lru_cache(None)
def _ttd_child_options_fe(sz, mk, em_c, depth, t_c, g_c, extra):
  out = {}
  sub = _ttd_W_fe(sz, mk, em_c, depth + 1, extra)
  for (hv, ov), child_poly in sub.items():
    a_h = sum(hv[:depth])
    b_h = hv[depth]
    a_c = a_h + sum(len(b) for b in ov[:depth])
    if (1 if a_c > 0 else 0) != g_c: continue
    for nbins, lift_poly in _ttd_lift_fe(
        t_c, ov[:depth], b_h, a_h, ov[depth], extra).items():
      key = (tuple(hv[:depth]), nbins)
      _ttd_poly_add(out, key, _ttd_poly_mul(child_poly, lift_poly))
  return out

@lru_cache(None)
def _ttd_children_fe(sz_tot, mk_tot, J, depth, freetot, tg, extra):
  z = ((0,) * depth, ((),) * depth)
  unit = (1,) + (0,) * extra
  if J == 0:
    return {z: unit} if sz_tot == 0 and mk_tot == 0 else {}
  states = {(sz_tot, mk_tot, freetot, z): unit}
  for slot in range(J):
    nxt = {}
    t_c, g_c = tg[slot]
    for (szr, mkr, fr, acc), state_poly in states.items():
      for sz in range(2, szr + 1):
        for mk in range(1, min(mkr, sz) + 1):
          nf = sz - mk
          if nf > fr: continue
          for em_c in (0, 1):
            opts = _ttd_child_options_fe(
                sz, mk, em_c, depth, t_c, g_c, extra)
            if not opts: continue
            lfc = comb(fr, nf) * comb(mkr, mk)
            if em_c: lfc *= mk
            if lfc == 0: continue
            for (hadd, oadd), option_poly in opts.items():
              ah2, ov2 = acc
              nh = tuple(ah2[i] + hadd[i] for i in range(depth))
              no = tuple(tuple(sorted(ov2[i] + oadd[i]))
                         for i in range(depth))
              key = (szr - sz, mkr - mk, fr - nf, (nh, no))
              poly = _ttd_poly_scale(
                  _ttd_poly_mul(state_poly, option_poly), lfc)
              _ttd_poly_add(nxt, key, poly)
    states = nxt
  res = {}
  for (szr, mkr, _fr, acc), poly in states.items():
    if szr == 0 and mkr == 0:
      _ttd_poly_add(res, acc, poly)
  return res

@lru_cache(None)
def _ttd_W_fe(size, marks, em, depth, extra):
  """Tower table with settled degrees represented by e+1 coefficients."""
  out = {}
  ownmk = 1 if em else 0
  for sigma in range(0, marks - ownmk + 1):
    for J in range(0, marks - ownmk + 1):
      mk_rem = marks - ownmk - sigma
      if J == 0 and mk_rem != 0: continue
      if J > 0 and mk_rem < J: continue
      for sing in range(0, size):
        m = 1 + sigma + sing + J
        sz_rem = size - 1 - sigma - sing
        if sz_rem < 2 * J or (J == 0 and sz_rem != 0): continue
        tab = _ffd_M_orbit_table(m, J, sigma)
        if not tab: continue
        ownfree = sing + (0 if em else 1)
        lf = comb(size - marks, ownfree) * comb(marks - ownmk, sigma)
        if not em: lf *= sing + 1
        if lf == 0: continue
        freerem = size - marks - ownfree
        fJ = math.factorial(J)
        tmp = {}
        for (qh, tg, fm), cnt in tab.items():
          combs = _ttd_children_fe(
              sz_rem, mk_rem, J, depth, freerem, tg, extra)
          if not combs: continue
          own_poly = _ttd_degree_poly(
              tuple(dg for dg, rf in fm if not rf), extra)
          own_open = tuple(dg for dg, rf in fm if rf)
          for h in _sc_hists(qh, depth):
            ways = math.factorial(qh)
            for x in h: ways //= math.factorial(x)
            factor = lf * cnt * ways
            if factor == 0: continue
            for obins, ow in _ttd_open_splits(own_open, depth):
              for (hv, ov), child_poly in combs.items():
                nh = tuple(h[i] + hv[i] for i in range(depth))
                no = tuple(tuple(sorted(obins[i] + ov[i]))
                           for i in range(depth))
                poly = _ttd_poly_scale(
                    _ttd_poly_mul(child_poly, own_poly), factor * ow)
                _ttd_poly_add(tmp, (nh, no), poly)
        for state, poly in tmp.items():
          divided = []
          for coefficient in poly:
            q, r = divmod(coefficient, fJ)
            assert r == 0, (size, marks, em, depth, state)
            divided.append(q)
          _ttd_poly_add(out, state, tuple(divided))
  return out

@lru_cache(None)
def _ttd_child_options_fe_optional(sz, depth, t_c, g_c, extra):
  """One child relation with all nonempty mark sets, fiber-polynomial form."""
  out = {}
  for em_c in (0, 1):
    for (hv, ov), child_mark_poly in _ttd_W_fe_optional(
        sz, em_c, depth + 1, extra).items():
      a_h = sum(hv[:depth])
      b_h = hv[depth]
      a_c = a_h + sum(len(b) for b in ov[:depth])
      if (1 if a_c > 0 else 0) != g_c:
        continue
      for nbins, lift_poly in _ttd_lift_fe(
          t_c, ov[:depth], b_h, a_h, ov[depth], extra).items():
        key = (tuple(hv[:depth]), nbins)
        lifted = tuple(_ttd_poly_mul(coefficient, lift_poly)
                       for coefficient in child_mark_poly)
        # A marked entry is one selected label, chosen among all child
        # labels.  An unmarked entry has already been summed inside W.
        lifted = _ttd_mark_fe_scale_shift(
            lifted, sz if em_c else 1, 1 if em_c else 0, extra)
        _ttd_mark_fe_add_to(out, key, lifted, extra)
  # A child block is generated by at least one selected mark.
  zero = (0,) * (extra + 1)
  trimmed = {}
  for key, poly in out.items():
    if poly:
      poly = (zero,) + poly[1:]
      while poly and not any(poly[-1]):
        poly = poly[:-1]
    if poly:
      trimmed[key] = poly
  return trimmed

@lru_cache(None)
def _ttd_children_fe_optional(sz_tot, J, depth, tg, extra):
  """Allocate labeled child blocks, fusing every possible mark count."""
  z = ((0,) * depth, ((),) * depth)
  unit = (((1,) + (0,) * extra),)
  if J == 0:
    return {z: unit} if sz_tot == 0 else {}
  states = {(sz_tot, z): unit}
  for slot in range(J):
    nxt = {}
    t_c, g_c = tg[slot]
    for (szr, acc), state_poly in states.items():
      for sz in range(2, szr + 1):
        opts = _ttd_child_options_fe_optional(
            sz, depth, t_c, g_c, extra)
        if not opts:
          continue
        lfc = comb(szr, sz)
        for (hadd, oadd), option_poly in opts.items():
          ah, ov = acc
          nh = tuple(ah[i] + hadd[i] for i in range(depth))
          no = tuple(tuple(sorted(ov[i] + oadd[i]))
                     for i in range(depth))
          key = (szr - sz, (nh, no))
          poly = _ttd_mark_fe_scale_shift(
              _ttd_mark_fe_mul(state_poly, option_poly, extra),
              lfc, 0, extra)
          _ttd_mark_fe_add_to(nxt, key, poly, extra)
    states = nxt
  out = {}
  for (szr, acc), poly in states.items():
    if szr == 0:
      _ttd_mark_fe_add_to(out, acc, poly, extra)
  return out

@lru_cache(None)
def _ttd_W_fe_optional(size, em, depth, extra):
  """Complete tower with mark degree and free-label fiber degree fused."""
  out = {}
  max_sigma = size - 1 if em else size
  for sigma in range(max_sigma + 1):
    for sing in range(size):
      if em:
        available = size - 1
        if sigma + sing > available:
          continue
        root_lf = comb(available, sigma) * comb(
            available - sigma, sing)
        sz_rem = available - sigma - sing
      else:
        ownfree = sing + 1
        if sigma + ownfree > size:
          continue
        root_lf = (comb(size, sigma) * comb(size - sigma, ownfree)
                   * ownfree)
        sz_rem = size - sigma - ownfree
      for J in range(size + 1):
        if sz_rem < 2 * J or (J == 0 and sz_rem != 0):
          continue
        m = 1 + sigma + sing + J
        tab = _ffd_M_orbit_table(m, J, sigma)
        if not tab:
          continue
        fJ = math.factorial(J)
        tmp = {}
        for (qh, tg, fm), cnt in tab.items():
          combs = _ttd_children_fe_optional(
              sz_rem, J, depth, tg, extra)
          if not combs:
            continue
          own_poly = _ttd_degree_poly(
              tuple(dg for dg, rf in fm if not rf), extra)
          own_open = tuple(dg for dg, rf in fm if rf)
          for h in _sc_hists(qh, depth):
            ways = math.factorial(qh)
            for x in h:
              ways //= math.factorial(x)
            factor = root_lf * cnt * ways
            if factor == 0:
              continue
            for obins, ow in _ttd_open_splits(own_open, depth):
              for (hv, ov), child_mark_poly in combs.items():
                nh = tuple(h[i] + hv[i] for i in range(depth))
                no = tuple(tuple(sorted(obins[i] + ov[i]))
                           for i in range(depth))
                mark_poly = tuple(
                    _ttd_poly_mul(coefficient, own_poly)
                    for coefficient in child_mark_poly)
                mark_poly = _ttd_mark_fe_scale_shift(
                    mark_poly, factor * ow, sigma, extra)
                _ttd_mark_fe_add_to(tmp, (nh, no), mark_poly, extra)
        for state, mark_poly in tmp.items():
          divided = []
          for coefficient in mark_poly:
            row = []
            for value in coefficient:
              q, r = divmod(value, fJ)
              assert r == 0, (size, em, depth, extra, state)
              row.append(q)
            divided.append(tuple(row))
          _ttd_mark_fe_add_to(out, state, tuple(divided), extra)
  return out

@lru_cache(None)
def count_labeled_core_fiber_optional(n, extra):
  """All fixed-header core fibers at one order and one extra count.

  Coefficient ``p`` is ``C(n-1,p) * F(n,p+1,extra)``.  Each coefficient
  internally carries the complete length-``extra+1`` fiber EGF vector; only
  its terminal coefficient is returned here.
  """
  if n < 2 or extra < 0:
    raise ValueError((n, extra))
  available = n - 1
  total = ()
  for sigma in range(available + 1):
    for sing in range(available - sigma + 1):
      sz_rem = available - sigma - sing
      root_lf = comb(available, sigma) * comb(
          available - sigma, sing)
      for J in range(n + 1):
        if sz_rem < 2 * J or (J == 0 and sz_rem != 0):
          continue
        m = 1 + sigma + sing + J
        tab = _ffd_R_orbit_table(m, J, sigma)
        if not tab:
          continue
        fJ = math.factorial(J)
        numerator = ()
        for (ts, fm), cnt in tab.items():
          tg = tuple((t, 0) for t in ts)
          own_poly = _ttd_degree_poly(tuple(fm), extra)
          for (_hv, _ov), child_mark_poly in _ttd_children_fe_optional(
              sz_rem, J, 0, tg, extra).items():
            mark_poly = tuple(
                _ttd_poly_mul(coefficient, own_poly)
                for coefficient in child_mark_poly)
            mark_poly = _ttd_mark_fe_scale_shift(
                mark_poly, root_lf * cnt, sigma, extra)
            numerator = _ttd_mark_fe_add(
                numerator, mark_poly, extra)
        divided = []
        for coefficient in numerator:
          row = []
          for value in coefficient:
            q, r = divmod(value, fJ)
            assert r == 0, (n, extra, sigma, J, sing)
            row.append(q)
          divided.append(tuple(row))
        total = _ttd_mark_fe_add(total, tuple(divided), extra)
  return tuple(coefficient[extra] for coefficient in total)

@lru_cache(None)
def count_labeled_core_fiber_optional_signed(n, extra):
  """Signed all-mark contraction for one core order and any extra count."""
  poly = count_labeled_core_fiber_optional(n, extra)
  signed = sum(((-1) ** p * Fraction(n * poly[p], p + 1)
                for p in range(1, len(poly))), Fraction(0))
  assert signed.denominator == 1, (n, extra, signed)
  return signed.numerator

# The bivariate evaluator above retains a mark polynomial whose every
# coefficient is an (extra+1)-entry EGF vector.  Only the mark coordinate
# needs interpolation: the extra-label coordinate lives in the truncated EGF
# ring and must retain its short vector.  The following specialization sends
# mark z -> integer while keeping exactly that nilpotent EGF vector.

@lru_cache(None)
def _ttd_W_fe_optional_eval(size, em, depth, extra, z, mod=0):
  out = {}
  for sigma, J, sing in _ttd_W_f1q_optional_tasks(size, em):
    for state, vec in _ttd_W_fe_optional_eval_stratum(
        size, em, depth, extra, sigma, J, sing, z, mod).items():
      _ttd_fiber_vec_add(out, state, vec, mod)
  return out

@lru_cache(None)
def _ttd_child_options_fe_optional_eval_raw(
    sz, depth, t_c, g_c, extra, z, mod=0):
  out = {}
  for em_c in (0, 1):
    scale = sz * z if em_c else 1
    if scale == 0:
      continue
    for (hv, ov), child_vec in _ttd_W_fe_optional_eval(
        sz, em_c, depth + 1, extra, z, mod).items():
      a_h = sum(hv[:depth])
      b_h = hv[depth]
      a_c = a_h + sum(len(b) for b in ov[:depth])
      if (1 if a_c > 0 else 0) != g_c:
        continue
      for nbins, lift_vec in _ttd_lift_fe(
          t_c, ov[:depth], b_h, a_h, ov[depth], extra).items():
        key = (tuple(hv[:depth]), nbins)
        vec = _ttd_fiber_vec_mul(child_vec, lift_vec, mod)
        _ttd_fiber_vec_add(
            out, key, _ttd_fiber_vec_scale(vec, scale, mod), mod)
  return out

@lru_cache(None)
def _ttd_child_options_fe_optional_eval(
    sz, depth, t_c, g_c, extra, z, mod=0):
  """Evaluate the nonempty-mark child relation at mark value ``z``."""
  if z == 0:
    return {}
  raw = _ttd_child_options_fe_optional_eval_raw(
      sz, depth, t_c, g_c, extra, z, mod)
  constant = _ttd_child_options_fe_optional_eval_raw(
      sz, depth, t_c, g_c, extra, 0, mod)
  zero = (0,) * (extra + 1)
  out = {}
  for key in set(raw) | set(constant):
    left = raw.get(key, zero)
    right = constant.get(key, zero)
    vec = tuple(x - y for x, y in zip(left, right))
    if mod:
      vec = tuple(x % mod for x in vec)
    if any(vec):
      out[key] = vec
  return out

@lru_cache(None)
def _ttd_children_fe_optional_eval(
    sz_tot, J, depth, tg, extra, z, mod=0):
  state0 = ((0,) * depth, ((),) * depth)
  unit = (1,) + (0,) * extra
  if J == 0:
    return {state0: unit} if sz_tot == 0 else {}
  states = {(sz_tot, state0): unit}
  for slot in range(J):
    nxt = {}
    t_c, g_c = tg[slot]
    for (szr, acc), state_vec in states.items():
      for sz in range(2, szr + 1):
        opts = _ttd_child_options_fe_optional_eval(
            sz, depth, t_c, g_c, extra, z, mod)
        if not opts:
          continue
        lfc = comb(szr, sz)
        for (hadd, oadd), option_vec in opts.items():
          ah, ov = acc
          nh = tuple(ah[i] + hadd[i] for i in range(depth))
          no = tuple(tuple(sorted(ov[i] + oadd[i]))
                     for i in range(depth))
          key = (szr - sz, (nh, no))
          vec = _ttd_fiber_vec_mul(state_vec, option_vec, mod)
          _ttd_fiber_vec_add(
              nxt, key, _ttd_fiber_vec_scale(vec, lfc, mod), mod)
    states = nxt
  out = {}
  for (szr, acc), vec in states.items():
    if szr == 0:
      _ttd_fiber_vec_add(out, acc, vec, mod)
  return out

@lru_cache(None)
def _ttd_W_fe_optional_eval_stratum(
    size, em, depth, extra, sigma, J, sing, z, mod=0):
  if em:
    available = size - 1
    if sigma + sing > available:
      return {}
    root_lf = comb(available, sigma) * comb(
        available - sigma, sing)
    sz_rem = available - sigma - sing
  else:
    ownfree = sing + 1
    if sigma + ownfree > size:
      return {}
    root_lf = (comb(size, sigma) * comb(size - sigma, ownfree)
               * ownfree)
    sz_rem = size - sigma - ownfree
  if sz_rem < 2 * J or (J == 0 and sz_rem != 0):
    return {}
  m = 1 + sigma + sing + J
  tab = _ffd_M_orbit_table(m, J, sigma)
  if not tab:
    return {}
  fJ = math.factorial(J)
  tmp = {}
  for (qh, tg, fm), cnt in tab.items():
    combs = _ttd_children_fe_optional_eval(
        sz_rem, J, depth, tg, extra, z, mod)
    if not combs:
      continue
    own_vec = _ttd_degree_poly(
        tuple(dg for dg, rf in fm if not rf), extra)
    if mod:
      own_vec = tuple(x % mod for x in own_vec)
    own_open = tuple(dg for dg, rf in fm if rf)
    for h in _sc_hists(qh, depth):
      ways = math.factorial(qh)
      for x in h:
        ways //= math.factorial(x)
      factor = root_lf * cnt * ways * z ** sigma
      if factor == 0:
        continue
      for obins, ow in _ttd_open_splits(own_open, depth):
        for (hv, ov), child_vec in combs.items():
          nh = tuple(h[i] + hv[i] for i in range(depth))
          no = tuple(tuple(sorted(obins[i] + ov[i]))
                     for i in range(depth))
          vec = _ttd_fiber_vec_mul(child_vec, own_vec, mod)
          vec = _ttd_fiber_vec_scale(vec, factor * ow, mod)
          _ttd_fiber_vec_add(tmp, (nh, no), vec, mod)
  out = {}
  for state, vec in tmp.items():
    if mod:
      inv = pow(fJ, -1, mod)
      divided = tuple(x * inv % mod for x in vec)
    else:
      divided = []
      for value in vec:
        q, r = divmod(value, fJ)
        assert r == 0, (size, em, depth, extra, state, z)
        divided.append(q)
      divided = tuple(divided)
    _ttd_fiber_vec_add(out, state, divided, mod)
  return out

@lru_cache(None)
def _ttd_core_fiber_optional_eval_stratum(
    n, extra, sigma, J, sing, z, mod=0):
  available = n - 1
  sz_rem = available - sigma - sing
  root_lf = comb(available, sigma) * comb(
      available - sigma, sing)
  m = 1 + sigma + sing + J
  tab = _ffd_R_orbit_table(m, J, sigma)
  if not tab:
    return (0,) * (extra + 1)
  numerator = (0,) * (extra + 1)
  fJ = math.factorial(J)
  for (ts, fm), cnt in tab.items():
    tg = tuple((t, 0) for t in ts)
    own_vec = _ttd_degree_poly(tuple(fm), extra)
    if mod:
      own_vec = tuple(x % mod for x in own_vec)
    for (_hv, _ov), child_vec in _ttd_children_fe_optional_eval(
        sz_rem, J, 0, tg, extra, z, mod).items():
      vec = _ttd_fiber_vec_mul(child_vec, own_vec, mod)
      vec = _ttd_fiber_vec_scale(
          vec, root_lf * cnt * z ** sigma, mod)
      if mod:
        numerator = tuple((x + y) % mod
                          for x, y in zip(numerator, vec))
      else:
        numerator = tuple(x + y for x, y in zip(numerator, vec))
  if mod:
    inv = pow(fJ, -1, mod)
    return tuple(x * inv % mod for x in numerator)
  divided = []
  for value in numerator:
    q, r = divmod(value, fJ)
    assert r == 0, (n, extra, sigma, J, sing, z)
    divided.append(q)
  return tuple(divided)

@lru_cache(None)
def count_labeled_core_fiber_optional_eval(n, extra, z, mod=0):
  """Evaluate only the mark coordinate of the fused bivariate grammar."""
  if n < 2 or extra < 0:
    raise ValueError((n, extra))
  total = (0,) * (extra + 1)
  for sigma, J, sing in _ttd_core_fiber1_optional_tasks(n):
    vec = _ttd_core_fiber_optional_eval_stratum(
        n, extra, sigma, J, sing, z, mod)
    if mod:
      total = tuple((x + y) % mod for x, y in zip(total, vec))
    else:
      total = tuple(x + y for x, y in zip(total, vec))
  return total[extra]

def count_labeled_core_fiber_optional_signed_eval(
    n, extra, mod=0, evaluations=None):
  """Signed mark contraction with the short extra-label EGF retained."""
  # For ``extra > 0`` a nonempty fiber must attach at an unmarked core
  # vertex.  Hence F(n,n,extra)=0 and the optional-mark polynomial has degree
  # at most n-2.  Avoiding the redundant outer interpolation node is material
  # at the frontier because its large absolute value dominates integer size.
  degree = n - 1 if extra == 0 else max(0, n - 2)
  nodes = _ttd_fiber1_optional_eval_nodes(degree)
  if evaluations is None:
    evaluations = {
        z: count_labeled_core_fiber_optional_eval(n, extra, z, mod)
        for z in nodes}
  missing = [z for z in nodes if z not in evaluations]
  if missing:
    raise ValueError(("missing interpolation nodes", missing))
  weights = _ttd_fiber1_optional_integral_weights(degree)
  if mod:
    integral = 0
    for z, weight in zip(nodes, weights):
      wmod = weight.numerator * pow(weight.denominator, -1, mod) % mod
      integral = (integral + wmod * evaluations[z]) % mod
    return (-n * integral - n * evaluations[0]) % mod
  integral = sum((weight * evaluations[z]
                  for z, weight in zip(nodes, weights)), Fraction(0))
  signed = -n * integral - n * evaluations[0]
  assert signed.denominator == 1, (n, extra, signed)
  return signed.numerator

def count_labeled_s_core_fiber(n, s, extra):
  """Sum ``core_fiber(degrees, extra)`` over every labeled s-core.

  Only ``extra + 1`` aggregate coefficients are retained for settled
  degrees.  Open degrees remain explicit until the boundary on which they
  settle, exactly as in the degree-refined tower grammar.
  """
  p = s - 1
  if p < 1 or n < s or extra < 0: raise ValueError((n, s, extra))
  total = [0] * (extra + 1)
  for (ts, fm), cnt in _ffd_R_orbit_table(n, 0, p).items():
    assert ts == ()
    poly = _ttd_poly_scale(
        _ttd_degree_poly(tuple(fm), extra), cnt)
    total = [x + y for x, y in zip(total, poly)]
  freeavail = n - s
  for sigma in range(0, p + 1):
    for J in range(1, p + 1):
      mk_rem = p - sigma
      if mk_rem < J: continue
      for sing in range(0, n):
        m = 1 + sigma + sing + J
        sz_rem = n - 1 - sigma - sing
        if sz_rem < 2 * J: continue
        tab = _ffd_R_orbit_table(m, J, sigma)
        if not tab: continue
        lf = comb(freeavail, sing) * comb(p, sigma)
        if lf == 0: continue
        freerem = freeavail - sing
        fJ = math.factorial(J)
        acc = [0] * (extra + 1)
        for (ts, fm), cnt in tab.items():
          tg = tuple((t, 0) for t in ts)
          own_poly = _ttd_degree_poly(tuple(fm), extra)
          for (_hv, _ov), child_poly in _ttd_children_fe(
              sz_rem, mk_rem, J, 0, freerem, tg, extra).items():
            poly = _ttd_poly_scale(
                _ttd_poly_mul(child_poly, own_poly), lf * cnt)
            acc = [x + y for x, y in zip(acc, poly)]
        for a, coefficient in enumerate(acc):
          q, r = divmod(coefficient, fJ)
          assert r == 0, (n, s, extra, sigma, J, sing, a)
          total[a] += q
  return total[extra]

# Two-extra-label colored focus and tower recurrence.

_F2M_PAIR_INDEX = tuple(tuple(min(a,b)*8-min(a,b)*(min(a,b)-1)//2+abs(a-b) for b in range(8)) for a in range(8))

_F2M_ACTIVE = tuple(i for i in range(8) if i == 0 or i >= 4)

def _f2m_add(out, key, message, scale=1):
    old = out.get(key)
    if old is None:
        out[key] = [scale * message[0], [scale * value for value in message[1]], [scale * value for value in message[2]], [scale * value for value in message[3]]]
        return
    old[0] += scale * message[0]
    for target, source in zip(old[1:], message[1:]):
        for index, value in enumerate(source):
            if value:
                target[index] += scale * value

@lru_cache(None)
def _f2m_multinomial(counts):
    if any((value < 0 for value in counts)):
        return 0
    result = math.factorial(sum(counts))
    for count in counts:
        result //= math.factorial(count)
    return result

def _f2m_marked(counts, cells, selected, power):
    remaining = list(counts)
    for position in selected:
        remaining[position] -= 1
    if any((value < 0 for value in remaining)):
        return 0
    result = _f2m_multinomial(tuple(remaining))
    for count, (_out, _ret, mass, _three, _seven) in zip(remaining, cells):
        result *= mass ** count
    for position in selected:
        result *= cells[position][power]
    return result

@lru_cache(None)
def _f2m_class_transitions(category, count, targets, return_eligible):
    """Reserve zero, one, or two tagged free vertices in one input class."""
    shoots_return = category >= 2
    is_zero = category % 2 == 0
    edge_cells = ((True, 1, 1, 1),)
    if is_zero:
        if targets:
            edge_cells += ((False, (1 << targets) - 1, 4 ** targets - 1, 8 ** targets - 1),)
    else:
        edge_cells = ((False, 1 << targets, 4 ** targets, 8 ** targets),)
    return_bits = (0, 1) if return_eligible and (not shoots_return) else (0,)
    cells = []
    for remains_zero, mass, three, seven in edge_cells:
        for return_bit in return_bits:
            out_return = shoots_return or bool(return_bit)
            out_category = (2 if out_return else 0) + (0 if remains_zero else 1)
            cells.append((out_category, return_bit, mass, three, seven))
    merged = {}
    for counts in _ffdp_comp_table(count, len(cells)):
        mass = _f2m_marked(counts, cells, (), 3)
        if not mass:
            continue
        out_counts = tuple((sum((n for n, cell in zip(counts, cells) if cell[0] == h)) for h in range(4)))
        return_edges = sum((n * cell[1] for n, cell in zip(counts, cells)))
        first3 = [0] * 4
        first7 = [0] * 4
        pair = [0] * 16
        for j, cell in enumerate(cells):
            h = cell[0]
            first3[h] += _f2m_marked(counts, cells, (j,), 3)
            first7[h] += _f2m_marked(counts, cells, (j,), 4)
            for k, other in enumerate(cells):
                pair[4 * h + other[0]] += _f2m_marked(counts, cells, (j, k), 3)
        key = (out_counts, return_edges)
        prior = merged.get(key)
        if prior is None:
            merged[key] = (mass, first3, first7, pair)
        else:
            prior_mass, prior3, prior7, prior_pair = prior
            merged[key] = (prior_mass + mass, [x + y for x, y in zip(prior3, first3)], [x + y for x, y in zip(prior7, first7)], [x + y for x, y in zip(prior_pair, pair)])
    return tuple(((key[0], key[1], mass, tuple(first3), tuple(first7), tuple(pair)) for key, (mass, first3, first7, pair) in merged.items()))

def _f2m_fresh(count, mass):
    p3 = (mass * count,) + (0,) * 7
    pair = [0] * 36
    pair[0] = mass * count * (count - 1)
    return (mass, p3, p3, tuple(pair))

@lru_cache(65536)
def _f2m_advance(message, options, fresh):
    """Propagate mass, first moments, and symmetric distinct-pair moments.

    Fresh vertices occupy previous-category zero. Older populations move to
    categories 4..7, so previous categories 1..3 remain empty by induction.
    This justifies the five active categories and triangular pair indexing.
    """
    mass, p3, p7, pair = message
    factors = tuple((option[2] for option in options))
    factor_product = math.prod(factors)
    except_one = tuple((factor_product // value for value in factors))
    total_mass = mass * factor_product
    out3 = [0] * 4
    out7 = [0] * 4
    outpair = [[0] * 4 for _ in range(4)]
    for g in _F2M_ACTIVE:
        option = options[g]
        other = except_one[g]
        if p3[g]:
            for h, value in enumerate(option[3]):
                if value:
                    out3[h] += p3[g] * value * other
        if p7[g]:
            for h, value in enumerate(option[4]):
                if value:
                    out7[h] += p7[g] * value * other
        if pair[_F2M_PAIR_INDEX[g][g]]:
            for h in range(4):
                for k in range(4):
                    value = option[5][4 * h + k]
                    if value:
                        outpair[h][k] += pair[_F2M_PAIR_INDEX[g][g]] * value * other
    for g in _F2M_ACTIVE:
        for j in _F2M_ACTIVE:
            if j <= g:
                continue
            value = pair[_F2M_PAIR_INDEX[g][j]]
            if not value:
                continue
            other = except_one[g] // factors[j]
            left = options[g][3]
            right = options[j][3]
            for h, left_value in enumerate(left):
                if left_value:
                    for k, right_value in enumerate(right):
                        if right_value:
                            contribution = value * left_value * right_value * other
                            outpair[h][k] += contribution
                            outpair[k][h] += contribution
    new3 = [total_mass * fresh] + [0] * 3 + out3
    new7 = [total_mass * fresh] + [0] * 3 + out7
    newpair = [0] * 36
    newpair[0] = total_mass * fresh * (fresh - 1)
    for h in range(4):
        newpair[_F2M_PAIR_INDEX[0][h + 4]] = fresh * out3[h]
        for k in range(h, 4):
            newpair[_F2M_PAIR_INDEX[h + 4][k + 4]] = outpair[h][k]
    out_counts_list = [0, 0, 0, 0]
    for option in options:
        a, b, c, d = option[0]
        out_counts_list[0] += a
        out_counts_list[1] += b
        out_counts_list[2] += c
        out_counts_list[3] += d
    out_counts = tuple(out_counts_list)
    return (out_counts, sum((option[1] for option in options)), (total_mass, tuple(new3), tuple(new7), tuple(newpair)))

def _f2m_terminal(message, counts):
    mass, p3, p7, pair = message
    factors = tuple((1 if i % 2 == 0 else 2 for i in range(8)))
    threes = tuple((3 if i % 2 == 0 else 4 for i in range(8)))
    sevens = tuple((7 if i % 2 == 0 else 8 for i in range(8)))

    def others(*selected):
        left = list(counts)
        for position in selected:
            left[position] -= 1
        if any((value < 0 for value in left)):
            return 0
        result = 1
        for n, factor in zip(left, factors):
            result *= factor ** n
        return result
    total_mass = mass * others()
    first = [0, 0]
    same = [0, 0]
    distinct = [[0, 0], [0, 0]]
    for g in _F2M_ACTIVE:
        side = 1 if g % 4 >= 2 else 0
        first[side] += p3[g] * threes[g] * others(g)
        same[side] += p7[g] * sevens[g] * others(g)
        for j in _F2M_ACTIVE:
            if j < g:
                continue
            other_side = 1 if j % 4 >= 2 else 0
            contribution = pair[_F2M_PAIR_INDEX[g][j]] * threes[g] * threes[j] * others(g, j)
            distinct[side][other_side] += contribution
            if j != g:
                distinct[other_side][side] += contribution
    return (total_mass, first[0], first[1], 15 * same[0] + distinct[0][0], distinct[0][1], 15 * same[1], distinct[1][1])

@lru_cache(None)
def _f2m_tree(c_count, free_count, return_flag, predecessor_masks):
    """Packed two-label counterpart of ``core._ffdp_stat_tree``."""
    rflag = 1 if return_flag else 0
    nf = free_count - rflag
    if nf < 0 or len(predecessor_masks) != c_count:
        raise ValueError((c_count, free_count, rflag, predecessor_masks))
    zero_counts = (0, 0, 0, 0)
    all_cones = (1 << c_count) - 1
    start = (0, 0, zero_counts, zero_counts, nf, 1 if rflag else 0, 0, 0, 0)
    layers = [dict() for _ in range(c_count + free_count + 1)]
    layers[0][start] = (1, (0,) * 8, (0,) * 8, (0,) * 36)
    result = {}
    for placed, states in enumerate(layers):
        for key, message in states.items():
            frozen_message = (message[0], *(tuple(vector) for vector in message[1:]))
            prevc, oldc, prev_counts, old_counts, unplaced, rstat, d, rin, rd = key
            placedc = prevc | oldc
            if placedc == all_cones and unplaced == 0 and (rstat != 1):
                counts = prev_counts + old_counts
                out_key = ((d, rin, rd), (counts[0] + counts[1] + counts[4] + counts[5], counts[2] + counts[3] + counts[6] + counts[7]))
                packed = _f2m_terminal(message, counts)
                prior = result.get(out_key, (0,) * 7)
                result[out_key] = tuple((x + y for x, y in zip(prior, packed)))
                continue
            first = placedc == 0 and (not any(prev_counts)) and (not any(old_counts)) and (rstat != 2)
            available = all_cones & ~placedc
            candidates = [j for j in range(c_count) if available >> j & 1 and (not predecessor_masks[j] & ~placedc)]
            no_prev_free = not first and (not any(prev_counts))
            if no_prev_free:
                candidates = [j for j in candidates if predecessor_masks[j] & prevc]
            kfmax = 0 if no_prev_free else unplaced
            for bits in range(1 << len(candidates)):
                selected = [candidates[j] for j in range(len(candidates)) if bits >> j & 1]
                selected_mask = sum((1 << j for j in selected))
                for fresh in range(kfmax + 1):
                    for pr in (0, 1) if rstat == 1 and (not no_prev_free) else (0,):
                        if not selected and fresh == 0 and (not pr):
                            continue
                        if first:
                            if any((predecessor_masks[j] for j in selected)):
                                continue
                            weight = comb(unplaced, fresh)
                            new_mass = message[0] * weight
                            increment = len(selected) + fresh + pr
                            next_key = (selected_mask, placedc, (fresh, 0, 0, 0), zero_counts, unplaced - fresh, 2 if pr else rstat, d + increment, rin, rd | (1 if pr else 0))
                            _f2m_add(layers[placed + increment], next_key, _f2m_fresh(fresh, new_mass))
                            continue
                        n_plain = n_single = n_late = 0
                        for j in selected:
                            pred = predecessor_masks[j]
                            if pred & prevc:
                                if _bit_count(pred) == 1:
                                    n_single += 1
                                else:
                                    n_plain += 1
                            else:
                                n_late += 1
                        r_terms = [(1, 'U', 0), (1, 'U', 1), (-1, 'P', 0), (-1, 'P', 1)] if pr else [(1, '-', 0)]
                        for t_u, t_np, dd0, sign0 in _ffdp_cone_regimes(n_plain, n_single, n_late):
                            for picker in _ffdp_comp_table(fresh, 4):
                                u0, u1, p0, p1 = picker
                                sign1 = sign0 * (-1) ** (p0 + p1)
                                scale0 = comb(unplaced, fresh) * _f2m_multinomial(picker) * sign1
                                eligible_u = t_u + u0 + u1
                                eligible_np = t_np + p0 + p1
                                dd1 = dd0 + u1 + p1
                                for sign_r, regime, dr in r_terms:
                                    scale = scale0 * sign_r
                                    if not scale:
                                        continue
                                    prev_eligible = regime == 'U'
                                    old_eligible = regime in ('U', 'P')
                                    families = tuple((_f2m_class_transitions(i % 4, (prev_counts + old_counts)[i], eligible_u if i < 4 else eligible_u + eligible_np, prev_eligible if i < 4 else old_eligible) for i in range(8)))
                                    for options in product(*families):
                                        out_counts, rinadd, new_message = _f2m_advance(frozen_message, options, fresh)
                                        increment = len(selected) + fresh + pr
                                        next_key = (selected_mask, placedc, (fresh, 0, 0, 0), out_counts, unplaced - fresh, 2 if pr or rstat == 2 else rstat, d + dd1 + (dr if pr else 0), rin + rinadd, rd | (dr if pr else 0))
                                        _f2m_add(layers[placed + increment], next_key, new_message, scale)
        states.clear()
    completed = {key: vec for key, vec in result.items() if any(vec)}
    return completed

_F2P_ZERO = (0,) * 7

_F2P_UNIT = tuple(int(i == 0) for i in range(7))

def _f2p_settled_atom(degree):
    return (1, 3 ** degree, 0, 15 * 7 ** degree, 0, 0, 0)

def _f2p_open_atom(degree):
    return (1, 0, 3 ** degree, 0, 0, 15 * 7 ** degree, 0)

def _f2p_mul(a, b):
    am, aS, aO, aSS, aSO, aOS, aOD = a
    bm, bS, bO, bSS, bSO, bOS, bOD = b
    return (am * bm, aS * bm + am * bS, aO * bm + am * bO, aSS * bm + am * bSS + 2 * aS * bS, aSO * bm + am * bSO + aS * bO + aO * bS, aOS * bm + am * bOS, aOD * bm + am * bOD + 2 * aO * bO)

def _f2p_to_generic(packed):
    keys = ((-1, -1, False), (0, -1, False), (1, -1, False), (0, 0, False), (0, 1, False), (1, 1, True), (1, 1, False))
    out = {key: value for key, value in zip(keys, packed) if value}
    for first, mirrored in (((0, -1, False), (-1, 0, False)), ((1, -1, False), (-1, 1, False)), ((0, 1, False), (1, 0, False))):
        if first in out:
            out[mirrored] = out[first]
    return out

def _f2g_product_message(left, right):
    """Disjoint union, matching the labeled two-extra fiber EGF product."""
    out = {}
    for (al, bl, same_l), vl in left.items():
        for (ar, br, same_r), vr in right.items():
            if al != -1 and ar != -1 or (bl != -1 and br != -1):
                continue
            a = al if al != -1 else ar
            b = bl if bl != -1 else br
            same = same_l or same_r if a > 0 and a == b else False
            key = (a, b, same)
            out[key] = out.get(key, 0) + vl * vr
    return out

def _f2g_lift_bin_message(message, count, location, v, mandatory):
    """Closed two-label lift; no individual open degree is inspected."""
    b0 = 2 ** v - int(mandatory)
    b3 = 4 ** v - int(mandatory)
    b7 = 8 ** v - int(mandatory)
    out = {}
    for (a, b, same), value in message.items():
        occupied = int(a == location) + int(b == location)
        distinct = occupied - int(occupied == 2 and same)
        if occupied == 2 and same:
            factor = b7 * b0 ** (count - 1)
        elif distinct:
            factor = b3 ** distinct * b0 ** (count - distinct)
        else:
            factor = b0 ** count
        if value * factor:
            out[a, b, same] = value * factor
    return {key: value for key, value in out.items() if value}

def _f2g_settle_bin_message(message, location):
    """Once a bin cannot gain more edges, merge it into the settled pool."""
    out = {}
    for (a, b, same), value in message.items():
        new_a = 0 if a == location else a
        new_b = 0 if b == location else b
        key = (new_a, new_b, same if new_a > 0 and new_a == new_b else False)
        out[key] = out.get(key, 0) + value
    return {key: value for key, value in out.items() if value}

def _f2g_compositions(n, parts):
    if parts == 1:
        yield (n,)
    else:
        for first in range(n + 1):
            for tail in _f2g_compositions(n - first, parts - 1):
                yield ((first,) + tail)

def _f2g_split_open_bin_message(message, count, source, destinations):
    """Distribute a bin to new depth bins without inspecting its degrees.

    Returns {(destination_counts, colored_key): weight}.  The permutation
    count of the uncolored vertices is multinomial; the at-most-two colored
    vertices have explicit destinations.  This models _ttd_open_splits.
    """
    destinations = tuple(destinations)
    assert destinations and source not in destinations
    out = {}
    for (a, b, same), value in message.items():
        selected = int(a == source) + int(b == source)
        distinct = selected - int(selected == 2 and same)
        assert distinct <= count
        for chosen in product(destinations, repeat=distinct):
            moved_a, moved_b = (a, b)
            if selected == 2 and same:
                moved_a = moved_b = chosen[0]
            elif selected == 2:
                moved_a, moved_b = chosen
            elif a == source:
                moved_a = chosen[0]
            elif b == source:
                moved_b = chosen[0]
            moved_same = same if moved_a > 0 and moved_a == moved_b else False
            used = tuple((chosen.count(location) for location in destinations))
            free = count - distinct
            for free_counts in _f2g_compositions(free, len(destinations)):
                ways = math.factorial(free)
                for multiplicity in free_counts:
                    ways //= math.factorial(multiplicity)
                counts = tuple((x + y for x, y in zip(used, free_counts)))
                key = (counts, (moved_a, moved_b, moved_same))
                out[key] = out.get(key, 0) + value * ways
    return {key: value for key, value in out.items() if value}

def _f2a_add_scaled(out, key, msg, scalar=1):
    if not scalar:
        return
    old = out.get(key, _F2P_ZERO)
    out[key] = tuple((old[i] + scalar * msg[i] for i in range(7)))

def _f2a_cleaned(table):
    return {key: msg for key, msg in table.items() if any(msg)}

@lru_cache(None)
def _f2a_asm_eligible_two_label(child_count, szr, emb, harr, required):
    """Shape-filtered seven-moment assembly for a required exit mask.

    The structural eligibility sum is the same as in the one-label quotient.
    Each surviving shape uses the finite second-moment layer DP.  Neither
    positive-degree partitions nor the full exit-mask table are built.
    """
    n = child_count
    if required >> n:
        raise ValueError((n, szr, emb, harr, required))
    embedded = _bit_count(emb)
    portals = n - embedded
    needed_embedded = _bit_count(required & emb)
    needed_portal = _bit_count(required & ~emb)

    def choose(total, selected):
        return comb(total, selected) if 0 <= selected <= total else 0
    shapes = _ff_rooted_tree_shapes(n + 1) if n else (None,)
    out = {}
    for shape in shapes:
        if n:
            targets, profile = _ff_shape_focus_data(shape)
            n00, n01, n10, n11 = profile
        else:
            targets, n00, n01, n10, n11 = ((), 0, 0, 0, 0)
        exits = n10 + n11
        eligible = 0
        for pin in range(needed_portal, portals + 1):
            pout = portals - pin
            eligible += choose(portals - needed_portal, pin - needed_portal) * choose(embedded - needed_embedded, exits - pin - needed_embedded) * choose(exits - pin, n11 - pin) * choose(n - exits - pout, n01 - pout)
        if not eligible:
            continue
        if n:
            shape_factor, rem = divmod(math.factorial(n00) * math.factorial(n01) * math.factorial(n10) * math.factorial(n11), _ff_shape_aut(shape))
            assert rem == 0
        else:
            shape_factor = 1
        fpred = [0] * n
        for i, target in enumerate(targets):
            if target >= 0:
                fpred[target] |= 1 << i
        for ((dk, rin, rdk), (_settled, opened)), vec in _f2m_tree(n, szr, harr, tuple(fpred)).items():
            key = (dk, required, rin, rdk, opened)
            _f2a_add_scaled(out, key, vec, eligible * shape_factor)
    return _f2a_cleaned(out)

@lru_cache(None)
def _f2a_mapped_slot(s, mtot, ctot, em, r_i, one_label=False):
    sub = _f2a_level(s - 1, mtot - (em == 'm'), ctot - (em == 'c'), r_i, one_label)
    out = {}
    for (d_i, rd_i, tgs_i, qh_i, opened_i), msg in sub.items():
        for bit in (1,) if d_i - rd_i == 0 else (0, 1):
            t_i = d_i - rd_i + bit
            atom = _F2P_UNIT
            if em == 'c':
                key = (tgs_i + ((t_i, rd_i),), qh_i, opened_i)
            elif em == 'm':
                key = (tgs_i, qh_i + rd_i, opened_i)
            elif rd_i:
                key = (tgs_i, qh_i, opened_i + 1)
                atom = _f2p_open_atom(t_i)
            else:
                key = (tgs_i, qh_i, opened_i)
                atom = _f2p_settled_atom(t_i)
            _f2a_add_scaled(out, key, _f2p_mul(msg, atom))
    return _f2a_cleaned(out)

@lru_cache(None)
def _f2a_level(k, mo, ch, har, one_label=False):
    res = {}
    if not (0 <= mo + ch + har <= k and min(mo, ch) >= 0):
        return res
    for child_count in range(k + 1):
        acc = {}

        def rec(i, szr, mor, chr_, fr, harr, emb, exreq, slots, descs, wacc):
            if i == child_count:
                if mor or chr_ or szr - harr != fr:
                    return
                mult = Counter(descs)
                permfac = math.factorial(child_count)
                for multiplicity in mult.values():
                    permfac //= math.factorial(multiplicity)
                slotprod = {((), 0, 0): _F2P_UNIT}
                for slot in slots:
                    nxt = {}
                    for (tgs, qh, opened), msg in slotprod.items():
                        for (tga, qa, opena), smsg in slot.items():
                            key = (tuple(sorted(tgs + tga)), qh + qa, opened + opena)
                            _f2a_add_scaled(nxt, key, _f2p_mul(msg, smsg))
                    slotprod = _f2a_cleaned(nxt)
                ktab = _f2a_asm_eligible_two_label(child_count, szr, emb, harr, exreq)
                for (dk, exm, rin, rdk, open_count), amsg in ktab.items():
                    if exm & exreq != exreq:
                        continue
                    if not harr and (rin or rdk):
                        continue
                    for (tgs, qh, opened), msg in slotprod.items():
                        key = (dk, rdk if harr else 0, tgs, qh, opened + open_count)
                        _f2a_add_scaled(acc, key, _f2p_mul(msg, amsg), wacc * permfac)
                return
            for s, mtot, ctot, em, r_i in _ff_slot_types(szr, mor, chr_, harr):
                desc = (s, mtot, ctot, {'m': 0, 'c': 1, 'f': 2}[em], r_i)
                if descs and desc < descs[-1]:
                    continue
                nftot = s - mtot - ctot - r_i
                if nftot > fr:
                    continue
                lf = comb(mor, mtot) * comb(chr_, ctot) * comb(fr, nftot)
                lf *= {'m': mtot, 'c': ctot, 'f': nftot}[em]
                if not lf:
                    continue
                mapped = _f2a_mapped_slot(s, mtot, ctot, em, r_i, one_label)
                if not mapped:
                    continue
                embit = int(em in ('m', 'c'))
                rec(i + 1, szr - s, mor - mtot, chr_ - ctot, fr - nftot, harr - r_i, emb | embit << i, exreq | r_i << i, slots + [mapped], descs + (desc,), wacc * lf)
        rec(0, k, mo, ch, k - mo - ch - har, har, 0, 0, [], (), 1)
        denominator = math.factorial(child_count)
        for key, msg in acc.items():
            divided = []
            for index, value in enumerate(msg):
                q, r = divmod(value, denominator)
                assert r == 0, (k, mo, ch, har, key, index)
                divided.append(q)
            _f2a_add_scaled(res, key, divided)
    return _f2a_cleaned(res)

def _f2a_return_table(m, J, sigma, one_label=False):
    out = {}
    for (d, rd, tgs, qh, opened), msg in _f2a_level(m, sigma, J, 1, one_label).items():
        key = (qh + rd, tuple(sorted(tgs)), opened)
        _f2a_add_scaled(out, key, msg)
    return _f2a_cleaned(out)

def _f2a_root_table(m, J, sigma, one_label=False):
    out = {}
    for (d, rd, tgs, qh, opened), msg in _f2a_level(m - 1, sigma, J, 0, one_label).items():
        assert rd == qh == 0
        if opened:
            continue
        ts = tuple(sorted((t for t, _g in tgs)))
        _f2a_add_scaled(out, ts, msg)
    return _f2a_cleaned(out)

def _f2_tower(modulus):
    _unused_one_label = False

    def reduced(value):
        return value % modulus if modulus else value

    def reduced_message(message):
        if not modulus:
            return message
        return {key: value % modulus for key, value in message.items() if value % modulus}

    def first_order(message):
        return reduced_message(message)

    def product_message(left, right):
        return reduced_message(first_order(_f2g_product_message(left, right)))

    def add(out, key, msg, scale=1):
        if not scale:
            return
        target = out.setdefault(key, {})
        for tag, value in msg.items():
            target[tag] = reduced(target.get(tag, 0) + scale * value)

    def clean(out):
        return {key: {tag: value for tag, value in msg.items() if value} for key, msg in out.items() if any(msg.values())}

    def rename_open_bin(msg, new_location):
        out = {}
        for (a, b, same), value in msg.items():
            key = (new_location if a == 1 else a, new_location if b == 1 else b, same)
            out[key] = reduced(out.get(key, 0) + value)
        return reduced_message(out)

    def coverage_lift_existing(msg, counts, t, a_h, b_h):
        depth = len(counts) - 1
        out = {}
        for v in range(t + 1):
            factor = (-1) ** (t - v) * comb(t, v) * 2 ** (v * a_h) * (2 ** v - 1) ** b_h
            if not factor:
                continue
            cur = msg
            for location, count in enumerate(counts, 1):
                cur = reduced_message(_f2g_lift_bin_message(cur, count, location, v, location == depth + 1))
            cur = reduced_message(_f2g_settle_bin_message(cur, depth + 1))
            add(out, (), cur, factor)
        return clean(out).get((), {})

    @lru_cache(None)
    def return_projected(m, J, sigma):
        return {key: reduced_message(first_order(_f2p_to_generic(vec))) for key, vec in _f2a_return_table(m, J, sigma, one_label=_unused_one_label).items()}

    @lru_cache(None)
    def root_projected(m, J, sigma):
        return {key: reduced_message(first_order(_f2p_to_generic(vec))) for key, vec in _f2a_root_table(m, J, sigma, one_label=_unused_one_label).items()}

    @lru_cache(None)
    def W(size, em, depth, z):
        out = {}
        for sigma, J, sing in _ttd_W_f1q_optional_tasks(size, em):
            tab = W_stratum(size, em, depth, sigma, J, sing, z)
            for state, msg in tab.items():
                add(out, state, msg)
        return clean(out)

    @lru_cache(None)
    def child_options_raw(sz, depth, t_c, g_c, z):
        out = {}
        for em_c in (0, 1):
            scale = sz * z if em_c else 1
            if not scale:
                continue
            for (hv, counts), child_msg in W(sz, em_c, depth + 1, z).items():
                a_h = sum(hv[:depth])
                b_h = hv[depth]
                a_c = a_h + sum(counts[:depth])
                if int(a_c > 0) != g_c:
                    continue
                lifted = coverage_lift_existing(child_msg, counts, t_c, a_h, b_h)
                if lifted:
                    key = (tuple(hv[:depth]), tuple(counts[:depth]))
                    add(out, key, lifted, scale)
        return clean(out)

    @lru_cache(None)
    def child_options(sz, depth, t_c, g_c, z):
        if z == 0:
            return {}
        raw = child_options_raw(sz, depth, t_c, g_c, z)
        constant = child_options_raw(sz, depth, t_c, g_c, 0)
        out = {}
        for key in set(raw) | set(constant):
            add(out, key, raw.get(key, {}))
            add(out, key, constant.get(key, {}), -1)
        return clean(out)

    @lru_cache(None)
    def children(sz_tot, J, depth, tg, z):
        state0 = ((0,) * depth, (0,) * depth)
        if J == 0:
            return {state0: {(-1, -1, False): 1}} if sz_tot == 0 else {}
        states = {(sz_tot, state0): {(-1, -1, False): 1}}
        for slot in range(J):
            nxt = {}
            t_c, g_c = tg[slot]
            for (szr, acc), state_msg in states.items():
                for sz in range(2, szr + 1):
                    opts = child_options(sz, depth, t_c, g_c, z)
                    if not opts:
                        continue
                    lfc = comb(szr, sz)
                    for (hadd, oadd), option_msg in opts.items():
                        ah, ov = acc
                        nh = tuple((ah[i] + hadd[i] for i in range(depth)))
                        no = tuple((ov[i] + oadd[i] for i in range(depth)))
                        key = (szr - sz, (nh, no))
                        add(nxt, key, product_message(state_msg, option_msg), lfc)
            states = clean(nxt)
        out = {}
        for (szr, acc), msg in states.items():
            if szr == 0:
                add(out, acc, msg)
        return clean(out)

    @lru_cache(None)
    def W_stratum(size, em, depth, sigma, J, sing, z):
        if z == 0 and sigma:
            return {}
        if em:
            available = size - 1
            if sigma + sing > available:
                return {}
            root_lf = comb(available, sigma) * comb(available - sigma, sing)
            sz_rem = available - sigma - sing
        else:
            ownfree = sing + 1
            if sigma + ownfree > size:
                return {}
            root_lf = comb(size, sigma) * comb(size - sigma, ownfree) * ownfree
            sz_rem = size - sigma - ownfree
        if sz_rem < 2 * J or (J == 0 and sz_rem != 0):
            return {}
        m = 1 + sigma + sing + J
        tab = return_projected(m, J, sigma)
        if not tab:
            return {}
        denominator = math.factorial(J)
        tmp = {}
        for (qh, tg, opened), own_msg in tab.items():
            combs = children(sz_rem, J, depth, tg, z)
            if not combs:
                continue
            if depth == 0:
                if opened:
                    continue
                splits = {(): own_msg}
            else:
                renamed = rename_open_bin(own_msg, depth + 1)
                splits = {}
                for (counts, tag), value in _f2g_split_open_bin_message(renamed, opened, depth + 1, range(1, depth + 1)).items():
                    entry = splits.setdefault(counts, {})
                    entry[tag] = reduced(entry.get(tag, 0) + value)
            for h in _sc_hists(qh, depth):
                ways = math.factorial(qh)
                for x in h:
                    ways //= math.factorial(x)
                factor = root_lf * ways * z ** sigma
                if not factor:
                    continue
                for own_counts, split_msg in splits.items():
                    for (hv, child_counts), child_msg in combs.items():
                        nh = tuple((h[i] + hv[i] for i in range(depth)))
                        no = tuple((own_counts[i] + child_counts[i] for i in range(depth)))
                        add(tmp, (nh, no), product_message(split_msg, child_msg), factor)
        out = {}
        for state, msg in tmp.items():
            divided = {}
            for tag, value in msg.items():
                if modulus:
                    q = value * pow(denominator, -1, modulus) % modulus
                else:
                    q, r = divmod(value, denominator)
                    assert r == 0, (size, em, depth, sigma, J, sing, z, state, tag)
                if q:
                    divided[tag] = q
            add(out, state, divided)
        return clean(out)

    def core_stratum(n, sigma, J, sing, z):
        if z == 0 and sigma:
            return {}
        available = n - 1
        sz_rem = available - sigma - sing
        root_lf = comb(available, sigma) * comb(available - sigma, sing)
        m = 1 + sigma + sing + J
        tab = root_projected(m, J, sigma)
        denominator = math.factorial(J)
        numerator = {}
        for ts, own_msg in tab.items():
            tg = tuple(((t, 0) for t in ts))
            for (_hv, _ov), child_msg in children(sz_rem, J, 0, tg, z).items():
                add(numerator, (), product_message(own_msg, child_msg), root_lf * z ** sigma)
        out = {}
        for tag, value in numerator.get((), {}).items():
            if modulus:
                q = value * pow(denominator, -1, modulus) % modulus
            else:
                q, r = divmod(value, denominator)
                assert r == 0, (n, sigma, J, sing, z, tag)
            if q:
                out[tag] = q
        return out

    def evaluate(n, z, extra=2):
        tag = {0: (-1, -1, False), 1: (0, -1, False), 2: (0, 0, False)}[extra]
        total = 0
        for sigma, J, sing in _ttd_core_fiber1_optional_tasks(n):
            total = reduced(total + core_stratum(n, sigma, J, sing, z).get(tag, 0))
        return total

    def clear_evaluation_caches(all_tables=False):
        """Release every cache whose value depends on the mark node ``z``.

    A coefficient reconstruction evaluates several distinct nodes.  Retaining
    completed towers for all earlier nodes makes memory grow with the number of
    interpolation points even though no later node reuses them.  The packed
    focus tables and projected M/R tables are independent of ``z`` and are
    deliberately retained.
    """
        for function in (W, W_stratum, child_options, child_options_raw, children):
            function.cache_clear()
        if all_tables:
            return_projected.cache_clear()
            root_projected.cache_clear()
    return (evaluate, clear_evaluation_caches, core_stratum)

def _f2_certificate_modulus(n):
  """Derive a coprime modulus exceeding twice a graph-count absolute bound."""
  threshold = 1 << ((n + 2) ** 2 + 2 * n + 1)
  denominator = math.factorial(n)
  for weight in _ttd_fiber1_optional_integral_weights(n - 2):
    denominator *= weight.denominator
  modulus = 1
  candidate = (1 << 29) - 1
  while modulus <= threshold:
    if candidate < 3:
      raise ValueError("not enough certificate primes")
    if (all(candidate % d for d in range(3, math.isqrt(candidate) + 1, 2))
        and math.gcd(candidate, denominator) == 1):
      modulus *= candidate
    candidate -= 2
  return modulus

def clear_two_label_fiber_caches():
  """Release exact focus moments after a signed core-order contraction."""
  for function in (_f2m_multinomial, _f2m_class_transitions, _f2m_advance,
                   _f2m_tree, _f2a_asm_eligible_two_label, _f2a_mapped_slot,
                   _f2a_level):
    function.cache_clear()

def count_labeled_core_fiber2_optional_signed(n, bounded=True):
  """Exact two-extra contraction; no stored terms or on-disk tables.

  Seven settled/open moments and a finite focus second-moment tensor replace
  all degree partitions. Modular interpolation bounds integer size; its
  modulus is derived from the graph-count bound, not a frontier certificate.
  """
  if n < 2:
    raise ValueError(n)
  modulus = _f2_certificate_modulus(n)
  evaluate, clear_node, _stratum = _f2_tower(modulus)
  values = {}
  try:
    for z in _ttd_fiber1_optional_eval_nodes(n - 2):
      values[z] = evaluate(n, z)
      if bounded:
        clear_node()
    residue = count_labeled_core_fiber_optional_signed_eval(
        n, 2, mod=modulus, evaluations=values)
    return residue if residue <= modulus // 2 else residue - modulus
  finally:
    clear_node(all_tables=True)
    if bounded:
      clear_two_label_fiber_caches()

def _cft_compositions(n, parts):
    if parts == 1:
        yield (n,)
    else:
        for first in range(n + 1):
            for tail in _cft_compositions(n - first, parts - 1):
                yield ((first,) + tail)

class _ColoredFiberRing:

    def __init__(self, extra, weights):
        if extra < 0 or len(weights) != extra + 1:
            raise ValueError((extra, weights))
        self.extra = extra
        self.weights = tuple(weights)
        self.full = (1 << extra) - 1
        self.unit = {(0, ()): 1}

    @staticmethod
    def assigned(state):
        settled, blocks = state
        mask = settled
        for labels, _location in blocks:
            mask |= labels
        return mask

    @staticmethod
    def add(out, key, msg, scale=1):
        if not scale:
            return
        target = out.setdefault(key, {})
        for tag, value in msg.items():
            target[tag] = target.get(tag, 0) + scale * value

    @staticmethod
    def clean(msg):
        return {key: value for key, value in msg.items() if value}

    def atom(self, degree, location):
        out = dict(self.unit)
        for mask in range(1, self.full + 1):
            size = _bit_count(mask)
            weight = self.weights[size] * ((1 << size + 1) - 1) ** degree
            state = (mask, ()) if location == 0 else (0, ((mask, location),))
            out[state] = weight
        return out

    def multiply(self, left, right):
        out = {}
        for a, va in left.items():
            ma = self.assigned(a)
            for b, vb in right.items():
                if ma & self.assigned(b):
                    continue
                key = (a[0] | b[0], tuple(sorted(a[1] + b[1])))
                out[key] = out.get(key, 0) + va * vb
        return self.clean(out)

    def from_degrees(self, open_bins, settled=()):
        msg = self.unit
        for degree in settled:
            msg = self.multiply(msg, self.atom(degree, 0))
        for location, degrees in enumerate(open_bins, 1):
            for degree in degrees:
                msg = self.multiply(msg, self.atom(degree, location))
        return msg

    def lift_bin(self, msg, count, location, v, mandatory):
        base = lambda q: (1 + q) ** v - int(mandatory)
        uncolored = base(1)
        out = {}
        for state, value in msg.items():
            blocks = [mask for mask, loc in state[1] if loc == location]
            if len(blocks) > count:
                raise ValueError((count, location, state))
            factor = uncolored ** (count - len(blocks))
            for mask in blocks:
                q = (1 << (_bit_count(mask) + 1)) - 1
                factor *= base(q)
            if factor:
                out[state] = value * factor
        return out

    def settle_bin(self, msg, location):
        out = {}
        for (settled, blocks), value in msg.items():
            remain = []
            for mask, loc in blocks:
                if loc == location:
                    settled |= mask
                else:
                    remain.append((mask, loc))
            key = (settled, tuple(remain))
            out[key] = out.get(key, 0) + value
        return self.clean(out)

    def split_bin(self, msg, count, source, destinations):
        destinations = tuple(destinations)
        if not destinations or source in destinations:
            raise ValueError((source, destinations))
        out = {}
        for (settled, blocks), value in msg.items():
            selected = tuple((mask for mask, loc in blocks if loc == source))
            other = tuple((pair for pair in blocks if pair[1] != source))
            free = count - len(selected)
            if free < 0:
                raise ValueError((count, source, blocks))
            for placed in product(destinations, repeat=len(selected)):
                relocated = tuple(sorted(other + tuple(zip(selected, placed))))
                colored_counts = tuple((placed.count(loc) for loc in destinations))
                for free_counts in _cft_compositions(free, len(destinations)):
                    ways = math.factorial(free)
                    for multiplicity in free_counts:
                        ways //= math.factorial(multiplicity)
                    counts = tuple((a + b for a, b in zip(colored_counts, free_counts)))
                    key = (counts, (settled, relocated))
                    out[key] = out.get(key, 0) + value * ways
        return self.clean(out)

    def terminal(self, msg):
        return msg.get((self.full, ()), 0)

class _ColoredFiberTower:

    def __init__(self, extra):
        weights = tuple((count_labeled_reducible_strong(a + 1) for a in range(extra + 1)))
        self.ring = _ColoredFiberRing(extra, weights)

    @staticmethod
    def clean(table):
        return {key: {tag: v for tag, v in msg.items() if v} for key, msg in table.items() if any(msg.values())}

    def add(self, table, key, msg, scale=1):
        self.ring.add(table, key, msg, scale)

    @lru_cache(None)
    def return_projected(self, m, J, sigma):
        out = {}
        for (qh, tg, fm), weight in _ffd_M_orbit_table(m, J, sigma).items():
            opened = tuple((d for d, rf in fm if rf))
            settled = tuple((d for d, rf in fm if not rf))
            self.add(out, (qh, tg, len(opened)), self.ring.from_degrees((opened,), settled), weight)
        return self.clean(out)

    @lru_cache(None)
    def root_projected(self, m, J, sigma):
        out = {}
        for (ts, degrees), weight in _ffd_R_orbit_table(m, J, sigma).items():
            self.add(out, ts, self.ring.from_degrees((), degrees), weight)
        return self.clean(out)

    def rename_open(self, msg, new_location):
        out = {}
        for (settled, blocks), value in msg.items():
            moved = tuple(sorted(((mask, new_location if loc == 1 else loc) for mask, loc in blocks)))
            out[settled, moved] = out.get((settled, moved), 0) + value
        return out

    def coverage_lift(self, msg, counts, t, a_h, b_h):
        depth = len(counts) - 1
        out = {}
        for v in range(t + 1):
            factor = (-1) ** (t - v) * comb(t, v) * 2 ** (v * a_h) * (2 ** v - 1) ** b_h
            if not factor:
                continue
            cur = msg
            for loc, count in enumerate(counts, 1):
                cur = self.ring.lift_bin(cur, count, loc, v, loc == depth + 1)
            cur = self.ring.settle_bin(cur, depth + 1)
            self.add(out, (), cur, factor)
        return self.clean(out).get((), {})

    @lru_cache(None)
    def W(self, size, em, depth, z):
        out = {}
        for sigma, J, sing in _ttd_W_f1q_optional_tasks(size, em):
            for state, msg in self.W_stratum(size, em, depth, sigma, J, sing, z).items():
                self.add(out, state, msg)
        return self.clean(out)

    @lru_cache(None)
    def child_options_raw(self, sz, depth, t_c, g_c, z):
        out = {}
        for em_c in (0, 1):
            scale = sz * z if em_c else 1
            if not scale:
                continue
            for (hv, counts), msg in self.W(sz, em_c, depth + 1, z).items():
                a_h = sum(hv[:depth])
                b_h = hv[depth]
                a_c = a_h + sum(counts[:depth])
                if int(a_c > 0) != g_c:
                    continue
                lifted = self.coverage_lift(msg, counts, t_c, a_h, b_h)
                if lifted:
                    key = (tuple(hv[:depth]), tuple(counts[:depth]))
                    self.add(out, key, lifted, scale)
        return self.clean(out)

    @lru_cache(None)
    def child_options(self, sz, depth, t_c, g_c, z):
        if z == 0:
            return {}
        raw = self.child_options_raw(sz, depth, t_c, g_c, z)
        constant = self.child_options_raw(sz, depth, t_c, g_c, 0)
        out = {}
        for key in set(raw) | set(constant):
            self.add(out, key, raw.get(key, {}))
            self.add(out, key, constant.get(key, {}), -1)
        return self.clean(out)

    @lru_cache(None)
    def children(self, sz_tot, J, depth, tg, z):
        state0 = ((0,) * depth, (0,) * depth)
        if J == 0:
            return {state0: self.ring.unit} if sz_tot == 0 else {}
        states = {(sz_tot, state0): self.ring.unit}
        for slot in range(J):
            nxt = {}
            t_c, g_c = tg[slot]
            for (szr, acc), state_msg in states.items():
                for sz in range(2, szr + 1):
                    opts = self.child_options(sz, depth, t_c, g_c, z)
                    if not opts:
                        continue
                    lfc = comb(szr, sz)
                    for (hadd, oadd), option_msg in opts.items():
                        ah, ov = acc
                        nh = tuple((ah[i] + hadd[i] for i in range(depth)))
                        no = tuple((ov[i] + oadd[i] for i in range(depth)))
                        key = (szr - sz, (nh, no))
                        self.add(nxt, key, self.ring.multiply(state_msg, option_msg), lfc)
            states = self.clean(nxt)
        out = {}
        for (szr, acc), msg in states.items():
            if szr == 0:
                self.add(out, acc, msg)
        return self.clean(out)

    @lru_cache(None)
    def W_stratum(self, size, em, depth, sigma, J, sing, z):
        if z == 0 and sigma:
            return {}
        if em:
            available = size - 1
            if sigma + sing > available:
                return {}
            root_lf = comb(available, sigma) * comb(available - sigma, sing)
            sz_rem = available - sigma - sing
        else:
            ownfree = sing + 1
            if sigma + ownfree > size:
                return {}
            root_lf = comb(size, sigma) * comb(size - sigma, ownfree) * ownfree
            sz_rem = size - sigma - ownfree
        if sz_rem < 2 * J or (J == 0 and sz_rem != 0):
            return {}
        m = 1 + sigma + sing + J
        tab = self.return_projected(m, J, sigma)
        denominator = math.factorial(J)
        tmp = {}
        for (qh, tg, opened), own_msg in tab.items():
            combs = self.children(sz_rem, J, depth, tg, z)
            if not combs:
                continue
            if depth == 0:
                if opened:
                    continue
                splits = {(): own_msg}
            else:
                source = depth + 1
                renamed = self.rename_open(own_msg, source)
                splits = {}
                for (counts, tag), value in self.ring.split_bin(renamed, opened, source, range(1, depth + 1)).items():
                    entry = splits.setdefault(counts, {})
                    entry[tag] = entry.get(tag, 0) + value
            for h in _sc_hists(qh, depth):
                ways = math.factorial(qh)
                for x in h:
                    ways //= math.factorial(x)
                factor = root_lf * ways * z ** sigma
                if not factor:
                    continue
                for own_counts, split_msg in splits.items():
                    for (hv, child_counts), child_msg in combs.items():
                        nh = tuple((h[i] + hv[i] for i in range(depth)))
                        no = tuple((own_counts[i] + child_counts[i] for i in range(depth)))
                        self.add(tmp, (nh, no), self.ring.multiply(split_msg, child_msg), factor)
        out = {}
        for state, msg in tmp.items():
            divided = {}
            for tag, value in msg.items():
                q, r = divmod(value, denominator)
                assert r == 0, (size, em, depth, sigma, J, sing, z, state, tag)
                if q:
                    divided[tag] = q
            self.add(out, state, divided)
        return self.clean(out)

    def core_stratum(self, n, sigma, J, sing, z):
        if z == 0 and sigma:
            return {}
        available = n - 1
        sz_rem = available - sigma - sing
        root_lf = comb(available, sigma) * comb(available - sigma, sing)
        m = 1 + sigma + sing + J
        tab = self.root_projected(m, J, sigma)
        denominator = math.factorial(J)
        numerator = {}
        for ts, own_msg in tab.items():
            tg = tuple(((t, 0) for t in ts))
            for (_hv, _ov), child_msg in self.children(sz_rem, J, 0, tg, z).items():
                self.add(numerator, (), self.ring.multiply(own_msg, child_msg), root_lf * z ** sigma)
        out = {}
        for tag, value in numerator.get((), {}).items():
            q, r = divmod(value, denominator)
            assert r == 0, (n, sigma, J, sing, z, tag)
            if q:
                out[tag] = q
        return out

    def evaluate(self, n, z):
        total = 0
        for sigma, J, sing in _ttd_core_fiber1_optional_tasks(n):
            total += self.ring.terminal(self.core_stratum(n, sigma, J, sing, z))
        return total

def count_labeled_core_fiber_optional_signed_colored(n, extra, bounded=True):
  """General finite colored-partition contraction with node-local release.

  The color blocks retain labeled-extra attachments, not open degrees.  The
  focus structural grammar is unchanged, providing an independent path from
  the specialized two-label second-moment implementation.
  """
  if n < 2 or extra < 1:
    raise ValueError((n, extra))
  tower = _ColoredFiberTower(extra)
  values = {}
  node_functions = (tower.W, tower.W_stratum, tower.child_options_raw,
                    tower.child_options, tower.children)
  try:
    for z in _ttd_fiber1_optional_eval_nodes(n - 2):
      values[z] = tower.evaluate(n, z)
      if bounded:
        for function in node_functions:
          function.cache_clear()
    return count_labeled_core_fiber_optional_signed_eval(n, extra, evaluations=values)
  finally:
    for function in node_functions + (tower.return_projected, tower.root_projected):
      function.cache_clear()

def count_labeled_strong_some_valid_by_core(n, bounded=True):
  """Existential valid-header count in core-major rather than moment-major form.

  Interchanging the finite sums in the core-reduction identity gives

    V_some(n) = n*R_1(n)
      + sum_{c=2}^n C(n,c) sum_{s=2}^c (-1)^(s+1) C(c,s) F(c,s,n-c),

  where ``F(c,s,e)`` is the sum of the ``e``-label fiber over all labeled
  ``s``-cores of order ``c``.  This is exactly the usual inclusion-exclusion
  over the moments, but its outer checkpoint unit is a core order.  It is the
  useful staging form for an optional-mark implementation: every mark count
  belonging to one core order is consumed before any table at the next order
  is built.

  The one-extra-label stratum uses scalar evaluations of the fused
  optional-mark polynomial and removes its sum over ``s`` by exact
  interpolation of the integral functional.  At core order eight and above,
  the zero-extra stratum uses a mass-character polynomial grammar.  It shares
  child tables across all mark coefficients and avoids the large fixed-mark
  histogram frontier.  The two-extra stratum at core order six and above
  uses the finite second-moment focus tensor and modular scalar interpolation.
  Its modulus is derived from a graph-count bound; no sequence term, disk
  index, or checkpoint is read.  Larger extra counts at core order six and
  above use the finite colored-partition tower, releasing node-local tables
  between scalar evaluations.  Only smaller strata retain the independently
  verified fixed-mark contraction.
  """
  if n < 1:
    raise ValueError(n)
  total = n * count_labeled_reducible_strong(n)
  for c in range(2, n + 1):
    extra = n - c
    if extra == 0 and c >= 8:
      # Share all mark coefficients in the mass-character child grammar.
      signed = count_labeled_core_fiber0_optional_signed_poly(
          c, bounded=bounded)
    elif extra == 1:
      signed = count_labeled_core_fiber1_optional_signed_eval(
          c, bounded=bounded)
    elif extra == 2 and c >= 6:
      signed = count_labeled_core_fiber2_optional_signed(c, bounded=bounded)
    elif extra >= 3 and c >= 6:
      signed = count_labeled_core_fiber_optional_signed_colored(c, extra, bounded=bounded)
    else:
      signed = 0
      for s in range(2, c + 1):
        if extra == 0:
          fiber = count_labeled_s_cores(c, s)
        else:
          fiber = count_labeled_s_core_fiber(c, s, extra)
        signed += (-1) ** (s + 1) * comb(c, s) * fiber
        if bounded:
          clear_ttd_fiber_caches()
    total += comb(n, c) * signed
    if bounded:
      clear_ttd_fiber_caches()
  return total

def clear_ttd_fiber_caches():
  """Release per-stratum sufficient-statistic caches between moments."""
  for fn in (_ttd_lift_f1, _ttd_child_options_f1, _ttd_children_f1,
             _ttd_W_f1, _ttd_open_stat_splits, _ttd_lift_f1q,
             _ttd_child_options_f1q, _ttd_children_f1q, _ttd_W_f1q,
             _ffd_fm_stat, _ffd_mapped_slot_f1q, _ffd_levelG_f1q,
             _ffd_levelG_f1q_c, _ffd_R_orbit_table_f1q,
             _ffd_R_orbit_table_f1q_c,
             _ffd_M_orbit_table_f1q, _ffd_M_orbit_table_f1q_c,
             _ffdp_stat_category_transitions,
             _ffdp_stat_population_transitions,
             _ffdp_stat_tree, _ffdp_solve_stat_c0,
             _ffd_mapped_slot_f1qs, _ffd_levelG_f1qs,
             _ffd_levelG_f1qs_c, _ffd_M_orbit_table_f1qs_c,
             _ffd_R_orbit_table_f1qs_c,
             _ttd_core_fiber1_optional_signature_rows_c,
             _ttd_core_fiber1_optional_signature_numerator_c,
             _ttd_core_fiber1_optional_stratum_numerator_c,
             _ttd_core_fiber1_optional_stratum_numerator_c_f1qs,
             _ttd_W_f1q_optional_stratum_c,
             _ttd_child_options_f1q_optional_inner_stratum_c,
             _ttd_core_fiber1_optional_signature_inner_numerator_c,
             _ttd_W_f1qs_optional_stratum_c,
             _ttd_child_options_f1qs_optional_many,
             _ttd_child_options_f1qs_optional,
             _ttd_children_f1qs_optional,
             _ttd_child_options_f1qs_optional_inner_stratum_c_many,
             _ttd_child_options_f1qs_optional_inner_stratum_c,
             _ttd_core_fiber1_optional_signature_inner_numerator_c_f1qs,
             _ff_mapped_slot_optional, _ff_levelG_optional,
             _ffd_mapped_slot_f1q_optional, _ffd_levelG_f1q_optional,
             _ttd_child_options_f1q_optional,
             _ttd_children_f1q_optional, _ttd_W_f1q_optional,
             _ttd_child_options_f1q_optional_eval_raw,
             _ttd_child_options_f1q_optional_eval,
             _ttd_children_f1q_optional_eval,
             _ttd_W_f1q_optional_eval_stratum,
             _ttd_W_f1q_optional_eval,
             _ttd_W_f1qs_optional_eval_stratum_c,
             _ttd_core_fiber1_optional_eval_signature,
             _ttd_core_fiber1_optional_eval_stratum,
             count_labeled_core_fiber1_optional_eval,
             _ttd_child_options_fe_optional,
             _ttd_children_fe_optional, _ttd_W_fe_optional,
             _ttd_child_options_fe_optional_eval_raw,
             _ttd_child_options_fe_optional_eval,
             _ttd_children_fe_optional_eval,
             _ttd_W_fe_optional_eval_stratum,
             _ttd_W_fe_optional_eval,
             _ttd_core_fiber_optional_eval_stratum,
             count_labeled_core_fiber_optional_eval,
             _ttd_fiber_atom, _ttd_degree_poly, _ttd_lift_fe,
             _ttd_child_options_fe, _ttd_children_fe, _ttd_W_fe):
    fn.cache_clear()

@lru_cache(None)
def _ttd_child_options(sz, mk, em_c, depth, t_c, g_c):
  """Precontract one child against one target-slot signature.

  The former child DP repeated the traversal of the same ``_ttd_W`` table
  and the same coverage lifts for every reachable remaining-label state.
  Only the binomial choice of the child's labels depends on that outer
  state.  This cache performs the invariant contraction once and returns
  the child's additive degree-state increments with their exact weights.
  """
  out = {}
  sub = _ttd_W(sz, mk, em_c, depth + 1)
  for (hv, ov, se), wc in sub.items():
    a_h = sum(hv[:depth])
    b_h = hv[depth]
    a_c = a_h + sum(len(b) for b in ov[:depth])
    if (1 if a_c > 0 else 0) != g_c: continue
    for (nbins, sadd), lw in _ttd_lift(
        t_c, ov[:depth], b_h, a_h, ov[depth]).items():
      if lw == 0: continue
      key = (tuple(hv[:depth]), nbins, tuple(sorted(se + sadd)))
      out[key] = out.get(key, 0) + wc * lw
  return out

@lru_cache(None)
def _ttd_children(sz_tot, mk_tot, J, depth, freetot, tg):
  #degree-refined _tt_children: {(hvec, ovec, settled): weight}
  z = ((0,) * depth, ((),) * depth, ())
  if J == 0:
    return {z: 1} if sz_tot == 0 and mk_tot == 0 else {}
  # Dynamic programming over the ordered child slots.  The former recursive
  # enumerator carried every derivation separately to depth J, although many
  # derivations reached the same remaining sizes and accumulated degree
  # state.  Merging those states after every child is an exact quotient and
  # prevents a large multinomial blow-up at widths 10--11.
  states = {(sz_tot, mk_tot, freetot, z): 1}
  for i in range(J):
    nxt = {}
    t_c, g_c = tg[i]
    for (szr, mkr, fr, acc), wacc in states.items():
      for sz in range(2, szr + 1):
        for mk in range(1, min(mkr, sz) + 1):
          nf = sz - mk
          if nf > fr: continue
          for em_c in (0, 1):
            opts = _ttd_child_options(sz, mk, em_c, depth, t_c, g_c)
            if not opts: continue
            lfc = comb(fr, nf) * comb(mkr, mk)
            if em_c: lfc *= mk
            if lfc == 0: continue
            for (hadd, oadd, sadd), ow in opts.items():
              ah2, ov2, se2 = acc
              nh = tuple(ah2[i2] + hadd[i2] for i2 in range(depth))
              no = tuple(tuple(sorted(ov2[i2] + oadd[i2]))
                         for i2 in range(depth))
              ns = tuple(sorted(se2 + sadd))
              key = (szr - sz, mkr - mk, fr - nf, (nh, no, ns))
              nxt[key] = nxt.get(key, 0) + wacc * lfc * ow
    states = nxt
  res = {}
  for (szr, mkr, _fr, acc), weight in states.items():
    if szr == 0 and mkr == 0:
      res[acc] = res.get(acc, 0) + weight
  return res

def _ttd_W(size, marks, em, depth):
  st = _tt_state
  key = ("Wd", size, marks, em, depth)
  if key in st: return st[key]
  out = {}
  ownmk = 1 if em else 0
  for sigma in range(0, marks - ownmk + 1):
    for J in range(0, marks - ownmk + 1):
      mk_rem = marks - ownmk - sigma
      if J == 0 and mk_rem != 0: continue
      if J > 0 and mk_rem < J: continue
      for sing in range(0, size):
        m = 1 + sigma + sing + J
        sz_rem = size - 1 - sigma - sing
        if sz_rem < 2 * J or (J == 0 and sz_rem != 0): continue
        tab = _ffd_M_orbit_table(m, J, sigma)
        if not tab: continue
        ownfree = sing + (0 if em else 1)
        lf = comb(size - marks, ownfree) * comb(marks - ownmk, sigma)
        if not em: lf *= (sing + 1)
        if lf == 0: continue
        freerem = size - marks - ownfree
        fJ = 1
        for i in range(2, J + 1): fJ *= i
        tmp = {}
        for (qh, tg, fm), cnt in tab.items():
          combs = _ttd_children(sz_rem, mk_rem, J, depth, freerem, tg)
          if not combs: continue
          own_set = tuple(sorted(dg for dg, rf in fm if not rf))
          own_open = tuple(dg for dg, rf in fm if rf)
          for h in _sc_hists(qh, depth):
            ways = 1
            remq = qh
            for x in h:
              ways *= comb(remq, x); remq -= x
            base = lf * cnt * ways
            if base == 0: continue
            for obins, ow in _ttd_open_splits(own_open, depth):
              for (hv, ov, se), cw in combs.items():
                nh = tuple(h[i] + hv[i] for i in range(depth))
                no = tuple(tuple(sorted(obins[i] + ov[i]))
                           for i in range(depth))
                ns = tuple(sorted(own_set + se))
                k2 = (nh, no, ns)
                tmp[k2] = tmp.get(k2, 0) + base * ow * cw
        for k2, v in tmp.items():
          w, r = divmod(v, fJ)
          assert r == 0, (size, marks, em, depth, k2)
          out[k2] = out.get(k2, 0) + w
  st[key] = out
  return out

def _deg_disk():
  """Persistent {(n, s): degree-multiset table} cache
  (s_core_degree_tables.json, next to the module; written by the sweep
  drivers, only read here)."""
  st = _tt_state
  if "degdisk" not in st:
    import json as _json, os as _os, ast as _ast
    tabs = {}
    path = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)),
                         "s_core_degree_tables.json")
    if _os.path.exists(path):
      with open(path) as fh:
        for kk, v in _json.load(fh).items():
          n_, s_ = (int(x) for x in kk.split(","))
          tab = {}
          for k2, v2 in v.items():
            kt = _ast.literal_eval(k2)
            if not isinstance(kt, tuple): kt = (kt,)
            tab[kt] = int(v2)
          tabs[(n_, s_)] = tab
    st["degdisk"] = tabs
  return st["degdisk"]

def count_labeled_s_core_degrees(n, s):
  """{sorted inflatable-degree multiset: count} over the labeled s-cores
  of size n (roots 0..s-1 fixed) -- the CORE-REDUCTION fiber data --
  computed CLOSED by the degree-refined tree-of-towers grammar (any n,
  assembly-bounded).  Reproduces the mask enumeration (_s_core_degrees)
  for every size <= 5 and the swept size-6 tables _SC_DEGS6 /
  _SC_DEGS6_S key-by-key; totals == count_labeled_s_cores."""
  p = s - 1
  if p < 1 or n < s: raise ValueError((n, s))
  st = _tt_state
  mkey = ("degclosed", n, s)
  if mkey in st: return dict(st[mkey])
  disk = _deg_disk()
  if (n, s) in disk:
    st[mkey] = disk[(n, s)]
    return dict(st[mkey])
  res = {}
  for (ts, fm), cnt in _ffd_R_orbit_table(n, 0, p).items():
    assert ts == ()
    res[fm] = res.get(fm, 0) + cnt
  freeavail = n - s
  for sigma in range(0, p + 1):
    for J in range(1, p + 1):
      mk_rem = p - sigma
      if mk_rem < J: continue
      for sing in range(0, n):
        m = 1 + sigma + sing + J
        sz_rem = n - 1 - sigma - sing
        if sz_rem < 2 * J: continue
        tab = _ffd_R_orbit_table(m, J, sigma)
        if not tab: continue
        lf = comb(freeavail, sing) * comb(p, sigma)
        if lf == 0: continue
        freerem = freeavail - sing
        fJ = 1
        for i in range(2, J + 1): fJ *= i
        tmp = {}
        for (ts, fm), cnt in tab.items():
          tg = tuple((t, 0) for t in ts)
          combs = _ttd_children(sz_rem, mk_rem, J, 0, freerem, tg)
          for (hv, ov, se), cw in combs.items():
            k2 = tuple(sorted(fm + se))
            tmp[k2] = tmp.get(k2, 0) + lf * cnt * cw
        for k2, v in tmp.items():
          w, r = divmod(v, fJ)
          assert r == 0
          res[k2] = res.get(k2, 0) + w
  res = {k: v for k, v in res.items() if v}
  st[mkey] = res
  return dict(res)

def _region_catalog(k):
  #strong digraphs on k labeled vertices reducible at 0, as tuples of
  #self-loop-free out-rows (the block alphabet of enum_zero_valid_strong)
  st = _selfcore_state
  if ("cat", k) not in st:
    out = []
    for mask in _iter_masks(k):
      rows = _rows(mask, k)
      if len(_mask_sccs(rows, k)) != 1: continue
      if _mask_reducible(mask, k, 0): out.append(tuple(rows))
    st[("cat", k)] = out
  return st[("cat", k)]

def _rows_reducible(rows, n, h):
  #T1/T2 collapsibility on out-row lists (precondition: strong)
  rr = list(rows)
  alive = (1 << n) - 1
  hbit = 1 << h
  while alive != hbit:
    found = False
    av = alive & ~hbit
    while av:
      v = (av & -av).bit_length() - 1
      av &= av - 1
      vb = 1 << v
      p = cnt = 0
      uu = alive & ~vb
      while uu:
        u = (uu & -uu).bit_length() - 1
        uu &= uu - 1
        if rr[u] & vb:
          p = u
          cnt += 1
          if cnt > 1: break
      if cnt == 1:
        rr[p] = (rr[p] | rr[v]) & ~vb & ~(1 << p)
        alive &= ~vb
        found = True
        break
    if not found: return False
  return True

def _set_partitions(items):
  if not items:
    yield []
    return
  first, rest = items[0], items[1:]
  for part in _set_partitions(rest):
    for i in range(len(part)):
      yield part[:i] + [[first] + part[i]] + part[i + 1:]
    yield [[first]] + part

def enum_zero_valid_strong(n):
  """Yield the out-row lists of EVERY strongly connected labeled digraph on
  n vertices that is reducible at root 0, each exactly once, by composing
  the canonical region decomposition: blocks (SCCs of D - 0) drawn from the
  reducible-region catalog with in-edges only to their entries, an acyclic
  condensed arrangement, 0 shooting entries only, free back edges to 0, and
  strongness checked block-level.  Total = W(n) =
  count_labeled_reducible_strong(n); 0-validity holds by construction (the
  region composition theorem).  Feasible through n = 6 (43,242,106 graphs);
  this sweep is what computed the n = 6 valid-header distribution."""
  verts = list(range(1, n))
  for part in _set_partitions(verts):
    p = len(part)
    blocks = [sorted(B) for B in part]
    from itertools import product as _prod
    for entries in _prod(*blocks):
      lmaps = []
      for i, B in enumerate(blocks):
        lmaps.append([entries[i]] + [x for x in B if x != entries[i]])
      for choice in _prod(*(_region_catalog(len(B)) for B in blocks)):
        base = [0] * n
        for i, crows in enumerate(choice):
          lm = lmaps[i]
          for a, row in enumerate(crows):
            acc = 0
            r = row
            while r:
              acc |= 1 << lm[(r & -r).bit_length() - 1]
              r &= r - 1
            base[lm[a]] = acc
        bmask = [sum(1 << v for v in B) for B in blocks]
        ebit = [1 << entries[i] for i in range(p)]
        nsubv = []
        for i, B in enumerate(blocks):
          lst = []
          for m in range(1, 1 << len(B)):
            vm = 0
            mm = m
            while mm:
              vm |= 1 << B[(mm & -mm).bit_length() - 1]
              mm &= mm - 1
            lst.append(vm)
          nsubv.append(lst)
        for drows in _sc_dags(p):
          reach = []
          for i in range(p):
            seen = 1 << i
            fr = drows[i] & ~seen
            while fr:
              seen |= fr
              nx = 0
              f = fr
              while f:
                nx |= drows[(f & -f).bit_length() - 1]
                f &= f - 1
              fr = nx & ~seen
            reach.append(seen)
          edges = [(i, j) for i in range(p) for j in range(p)
                   if drows[i] >> j & 1]
          for zout in range(1, 1 << p):
            seen = 0
            z = zout
            while z:
              seen |= reach[(z & -z).bit_length() - 1]
              z &= z - 1
            if seen != (1 << p) - 1: continue
            zrow = 0
            z = zout
            while z:
              zrow |= ebit[(z & -z).bit_length() - 1]
              z &= z - 1
            for back in range(1, 1 << (n - 1)):
              backv = back << 1
              bb = 0
              for i in range(p):
                if backv & bmask[i]: bb |= 1 << i
              if any(not reach[i] & bb for i in range(p)): continue
              start = list(base)
              start[0] = zrow
              bv = backv
              while bv:
                start[(bv & -bv).bit_length() - 1] |= 1
                bv &= bv - 1
              stack = [(0, start)]
              while stack:
                ei, rows_now = stack.pop()
                if ei == len(edges):
                  yield rows_now
                  continue
                i, j = edges[ei]
                tgt = ebit[j]
                for vm in nsubv[i]:
                  r2 = list(rows_now)
                  vv = vm
                  while vv:
                    r2[(vv & -vv).bit_length() - 1] |= tgt
                    vv &= vv - 1
                  stack.append((ei + 1, r2))

def valid_header_distribution_by_regions(m):
  """valid_header_distribution computed from the region-composition sweep:
  each 0-valid strong digraph is materialized once (enum_zero_valid_strong)
  and its remaining m-1 roots tested, so N_j = (m/j) * #{0-valid with j
  valid headers} for j >= 1 and N_0 = A003030(m) - sum.  Matches the mask
  enumeration for m <= 5 (verify guard at m = 4) and is how the m = 6
  distribution was computed (43,242,106 graphs)."""
  tally = {}
  for rows in enum_zero_valid_strong(m):
    v = 1 + sum(1 for h in range(1, m)
                if _rows_reducible(rows, m, h))
    tally[v] = tally.get(v, 0) + 1
  dist = [0] * (m + 1)
  for j, cnt in tally.items():
    q, r = divmod(cnt * m, j)
    assert r == 0, (m, j, cnt)
    dist[j] = q
  dist[0] = _strong_labeled(m) - sum(dist)
  return dist

def _sese_block_count(k, _cache={5: 137025, 6: 8667936}):
  """C_k = number of single-entry-single-exit (SESE) all-valid blocks on k
  labeled vertices: triples (B, g, e) with B a strong digraph, g a header and
  e an exit vertex such that the return-augmentation  B + {e -> r, r -> g}
  (r a fresh vertex) is all-valid (SEM).

  THE SESE THEOREM (PROVED 2026-07-15 via the unique-return lemma: root the
  digraph at a well-chosen exit source u2 -- one from which the entry l still
  reaches another exit u1 -- and the SCC of the old root x in D - u2 acquires
  two entry targets, x from the root edge u2 -> x and a second one forced by
  strongness of D - x, contradicting Lemma uentry.  Proof steps machine-
  verified on all strong digraphs m <= 5, 1,326,975 pure-form instances,
  plus a 745k-strong n = 6 sample: probes/sese_proof_probe.py ALL-OK; the
  Mobius vanishing and m <= 6 certification remain as regression checks):
  the admissible exit set of a block is ALWAYS a single vertex.
  Consequently a block is single-entry (all external in-edges hit g) AND
  single-exit (all external out-edges leave from e); the out-degree marking of
  the RET colored substitution collapses (one real edge per condensation edge)
  and the everywhere-reducible count becomes the clean species composition of
  count_all_valid_flat_composition.  C = 1, 4, 81, 2800, 137025, 8667936, ...
  (this edge-bounded enumeration is exact but practical only to about k = 6:
  k = 5 takes ~13 s, k = 6 ~46 min; the return-augmentation obeys
  |E(B)| <= 2(k-1)).  The two expensive verified values C_5, C_6 are seeded in
  the cache so the composition reaches V_all(7); k <= 4 are still enumerated
  from scratch (and checked in verify_graph_enum)."""
  if k in _cache: return _cache[k]
  if k == 1:
    _cache[k] = 1; return 1
  from itertools import combinations
  cells = [(x, y) for x in range(k) for y in range(k) if x != y]
  rowbit = [1 << x for x, y in cells]
  colbit = [1 << y for x, y in cells]
  full = (1 << k) - 1
  total = 0
  for ne in range(k, 2 * (k - 1) + 1):
    for combo in combinations(range(len(cells)), ne):
      ro = co = 0
      for i in combo: ro |= rowbit[i]; co |= colbit[i]
      if ro != full or co != full: continue
      simple = [0] * k
      for i in combo:
        x, y = cells[i]; simple[x] |= 1 << y
      if len(_mask_sccs(simple, k)) != 1: continue
      for g in range(k):
        for e in range(k):
          n = k + 1
          rows = simple[:] + [0]
          rows[e] |= 1 << k
          rows[k] = 1 << g
          mask = 0
          for x in range(n):
            r = rows[x]
            while r:
              y = (r & -r).bit_length() - 1
              mask |= 1 << (x * n + y); r &= r - 1
          if _mask_all_valid_local(mask, n): total += 1
  _cache[k] = total
  return total

def flat_return_counts(K=None):
  """FRE = the flat-with-one-return-node counts: the EGF coefficients of Phi in
  the SESE-block functional equation  C(x) = x * Phi(C(x)),  where C(x) =
  sum_k C_k x^k/k! is the SESE all-valid block EGF (_sese_block_count).  Given
  the block counts C_1..C_{K+1} this extracts Phi order by order (pure integer /
  Fraction arithmetic) and returns [FRE_0, ..., FRE_K].  From the available
  blocks C = 1, 4, 81, 2800, 137025, 8667936 this yields

        FRE = 1, 2, 19, 310, 7297, 225666      (k = 0 .. 5)

  the last term 225666 coming from the expensive C_6 = 8667936.  This
  extraction is now the VERIFICATION path: flat_return_closed computes the
  same coefficients to all orders from the marked cone-focus grammar, and the
  six extracted terms (each an independent consequence of the edge-bounded
  block enumeration, the last resting on the 46-minute C_6 run) confirm the
  closed form with zero free parameters."""
  from fractions import Fraction as Fr
  blocks = {1: 1, 2: 4, 3: 81, 4: 2800, 5: 137025, 6: 8667936}
  kmax = max(blocks)
  if K is None: K = kmax - 1
  fact = [math.factorial(i) for i in range(kmax + 1)]
  c = [Fr(0)] * (kmax + 1)                     # c_k = C_k/k!, EGF of C, c_0 = 0
  for k in range(1, kmax + 1):
    c[k] = Fr(_sese_block_count(k) if k not in blocks else blocks[k], fact[k])
  p = [Fr(0)] * (kmax + 1)                      # ordinary-power coeffs of Phi(y)
  for n in range(1, kmax + 1):                  # [x^n] c = [x^{n-1}] Phi(c)
    powc = [Fr(0)] * (kmax + 1); powc[0] = Fr(1)
    known = Fr(0)
    for k in range(0, n):                        # accumulate p[k]*[x^{n-1}] c^k
      if k != n - 1:
        known += p[k] * powc[n - 1]
      newp = [Fr(0)] * (kmax + 1)                # advance powc -> c^{k+1}
      for i in range(kmax + 1):
        if powc[i]:
          for j in range(1, kmax + 1 - i):
            if c[j]: newp[i + j] += powc[i] * c[j]
      powc = newp
    p[n - 1] = c[n] - known                      # [x^{n-1}] c^{n-1} = 1
  return [int(p[k] * fact[k]) for k in range(min(K + 1, kmax))]

def flat_return_closed(K):
  """FRE in CLOSED FORM, all orders: FRE = 1, 2, 19, 310, 7297, 225666,
  8667295, 398284314, 21325203553, ...  Returns [FRE_0, ..., FRE_K].

  THE RETURN-ATTACHMENT THEOREM.  FRE_b (the EGF coefficients of Phi in the
  SESE-block equation C = x*Phi(C)) counts flat all-valid instances on b
  atoms plus one special node r with in-degree exactly one (its edge coming
  from the flat root h or from an atom u), sole out-edge r -> h, and D - r
  strong (machine-verified: intrinsic enumeration reproduces 1, 2, 19, 310,
  7297, 225666 exhaustively for b <= 5).  Splitting on r's parent: r under h
  always
  preserves all-validity (r joins every h-core as an entry-free appendage),
  contributing exactly count_flat_all_valid(b); and r attaches under atom u
  iff EVERY cone on u's dominator chain (top cone root down to u itself) has
  focus UP -- the r -> h edge exits every such cone, so their foci are forced
  to h, and an SEM sweep shows no other condition arises (equivalence with
  attachability machine-verified on all (structure, u) pairs with b <= 4,
  e.g. all 2057*4 pairs at b = 4).  Threading that marking through the closed
  W_top machinery (T = y*B(T), B(t) = 2e^t - 1 - t, assemblies e^T, marked
  UP cone = marked forest root = B(T)e^T, rooted-cone EGF G = x(2F - 1),
  chain = terminal rooted cone G or continue-with-2x-factor) collapses to

      tau = x (2e^tau - 1) (2e^tau - 1 - tau),      F = e^tau,
      Phi = F + tau F (2F - 1) / (2F - 1 - 2 tau F),

  with F the count_flat_all_valid EGF and tau its underlying tree function.
  Validation, all with ZERO free parameters: F reproduces 1, 1, 7, 97, 2057,
  59081, 2146195; the marked part reproduces FRE_b - cfav(b) = 0, 1, 12, 213,
  5240, 166585; and Phi reproduces all six extracted FRE terms including
  225666 (equivalent to the independently enumerated C_6 = 8667936).  Through
  C = x*Phi(C) this closes the SESE block counts (C_7 = 672150829, ...) and
  V_all = Flat(C) to ALL orders, eliminating the k ~ 6 enumeration ceiling:
  V_all(8) = 2580756032, V_all(9) = 240495307065, ...  The FRE kernel is
  all-orders.  The separate inverse-T2 recurrences now also compute V_some
  and R_2; their implementation does not depend on these return-level
  degree keys."""
  from fractions import Fraction as Fr
  N = K
  fact = [math.factorial(i) for i in range(N + 1)]
  def mulser(a, b):
    c = [Fr(0)] * (N + 1)
    for i in range(N + 1):
      if a[i]:
        for j in range(N + 1 - i):
          if b[j]: c[i + j] += a[i] * b[j]
    return c
  def expser(a):
    r = [Fr(0)] * (N + 1); r[0] = Fr(1)
    term = [Fr(0)] * (N + 1); term[0] = Fr(1)
    for n in range(1, N + 1):
      term = mulser(term, a)
      f = Fr(1, fact[n])
      for k in range(N + 1):
        if term[k]: r[k] += f * term[k]
    return r
  def invser(a):
    r = [Fr(0)] * (N + 1); r[0] = 1 / a[0]
    for n in range(1, N + 1):
      s = Fr(0)
      for k in range(1, n + 1):
        if a[k]: s += a[k] * r[n - k]
      r[n] = -s / a[0]
    return r
  tau = [Fr(0)] * (N + 1)
  for _ in range(N + 1):                    # coefficient-by-coefficient fixpoint
    E = expser(tau)
    a1 = [2 * e for e in E]; a1[0] -= 1                       # 2e^tau - 1
    a2 = [a1[k] - tau[k] for k in range(N + 1)]               # 2e^tau - 1 - tau
    tau = [Fr(0)] + mulser(a1, a2)[:N]                        # multiply by x
  F = expser(tau)
  twoF1 = [2 * f for f in F]; twoF1[0] -= 1
  tF = mulser(tau, F)
  P = mulser(mulser(tF, twoF1),
             invser([twoF1[k] - 2 * tF[k] for k in range(N + 1)]))
  return [int((F[n] + P[n]) * fact[n]) for n in range(N + 1)]

def sese_block_counts_closed(K):
  """SESE all-valid block counts C_k to ALL orders via C = x*Phi(C) with the
  closed Phi of flat_return_closed: C = 1, 4, 81, 2800, 137025, 8667936,
  672150829, 61709208800, ...  Returns [C_0, ..., C_K] (C_0 = 0); matches the
  independent edge-bounded enumeration wherever that is feasible (k <= 6),
  and extends it past the ~11-billion-configuration k = 7 wall."""
  from fractions import Fraction as Fr
  N = K
  fact = [math.factorial(i) for i in range(N + 1)]
  fre = flat_return_closed(N)
  phi = [Fr(fre[b], fact[b]) for b in range(N + 1)]
  C = [Fr(0)] * (N + 1)
  for _ in range(N + 1):
    comp = [Fr(0)] * (N + 1)
    powc = [Fr(0)] * (N + 1); powc[0] = Fr(1)
    for b in range(N + 1):
      for k in range(N + 1):
        if powc[k]: comp[k] += phi[b] * powc[k]
      newp = [Fr(0)] * (N + 1)
      for i in range(N + 1):
        if powc[i]:
          for j in range(1, N + 1 - i):
            if C[j]: newp[i + j] += powc[i] * C[j]
      powc = newp
    C = [Fr(0)] + comp[:N]
  return [int(C[k] * fact[k]) for k in range(N + 1)]

def count_all_valid_flat_composition(m):
  """V_all(m) = number of strongly connected labeled digraphs on m vertices
  reducible as a flow graph from EVERY root, computed as a SPECIES COMPOSITION
  rather than by SEM enumeration.

  Decomposing any such digraph at a fixed root gives a flat all-valid
  condensation (a skeleton) whose block-nodes are single-entry-single-exit
  all-valid blocks (the SESE theorem).  Because every block
  has a single exit, each condensation edge is realised by exactly one real
  edge, so the colored substitution has no multiplicity and V_all is the plain
  composition of the flat-skeleton EGF Flat(y) = sum_b F_flat(b) y^b/b!
  (F_flat(b) = count_flat_all_valid(b), F_flat(0) = 1) with the SESE block EGF
  C(x) = sum_k C_k x^k/k!:

        sum_m V_all(m) x^{m-1}/(m-1)!  =  Flat( C(x) ),

  i.e. V_all(m) = (m-1)! [x^{m-1}] Flat(C(x)).  Machine-verified to reproduce
  V_all = 1, 1, 11, 262, 9789, 500916 (m = 1..6, against SEM enumeration).
  At m = 7 it gives V_all(7) = 32615491, independently cross-checked against
  the edge-bounded value C_6 = 8667936: the composition is affine in C_6 with
  unit slope, and 32615491 - 8667936 = 23947555 is the independently computed
  C_6-free part.  The block series itself
  satisfies C(x) = x * Phi(C(x)) where Phi is the EGF of the flat-with-one-
  return-node counts FRE = 1, 2, 19, 310, 7297, 225666 (flat_return_counts),
  reducing V_all entirely to flat-world enumeration -- and Phi is now CLOSED
  by the return-attachment theorem (flat_return_closed), so V_all is closed to
  ALL orders: blocks beyond the k = 6 enumeration ceiling come from
  sese_block_counts_closed, giving V_all(8) = 2580756032, V_all(9) =
  240495307065, V_all(10) = 25800274705420, ..."""
  from fractions import Fraction as Fr
  if m <= 0: return 1
  N = m - 1
  fact = [math.factorial(i) for i in range(N + 1)]
  # SESE block EGF C(x), constant term 0.  Use the closed return-attachment
  # construction at every order; the edge-bounded enumerator is validation,
  # not a source of embedded coefficients in the public program.
  Cclosed = sese_block_counts_closed(N)
  Cser = [Fr(0)] * (N + 1)
  for k in range(1, N + 1):
    Cser[k] = Fr(Cclosed[k], fact[k])
  # Flat(y) = sum_b F_flat(b) y^b/b!, substitute y = C(x)
  res = [Fr(0)] * (N + 1)
  power = [Fr(0)] * (N + 1); power[0] = Fr(1)          # C(x)^b
  for b in range(0, N + 1):
    fb = Fr(1 if b == 0 else count_flat_all_valid(b), fact[b])
    for i in range(N + 1):
      if power[i]: res[i] += fb * power[i]
    newp = [Fr(0)] * (N + 1)
    for i in range(N + 1):
      if power[i]:
        for j in range(1, N + 1 - i):
          if Cser[j]: newp[i + j] += power[i] * Cser[j]
    power = newp
  return int(res[N] * fact[N])

def valid_header_distribution(m):
  """Distribution N_j = number of strongly connected labeled digraphs on m
  vertices with EXACTLY j valid headers (reducible from exactly j roots).
  Unifies the some/every kernels and is the group-theoretic frame for V_some:

    * N_1 = 0 always -- a strong digraph never has exactly one valid header
      (the sink-hop lemma, now a hard fact of the distribution);
    * V_some(m)  = sum_{j>=1} N_j  (reducible from at least one root);
    * V_all(m)   = N_m             (reducible from every root);
    * R_s(m) := #digraphs reducible from a FIXED s-subset of roots
              = (1/C(m,s)) sum_j C(j,s) N_j interpolates the two, with the
      symmetric group S_m acting on root-subsets; R_1 = the closed-form
      'regions' count and R_m = V_all.  Inclusion-exclusion then gives
        V_some(m) = sum_{s>=1} (-1)^{s+1} C(m,s) R_s(m),
      expressing the (non-local) existential count through the family R_s that
      is anchored by two solved endpoints.  Returns [N_0, N_1, ..., N_m].

  m <= 5 by mask enumeration; m >= 6 uses the moment grammar.  At m = 6 its
  result was independently cross-validated by the region-composition sweep
  valid_header_distribution_by_regions(6): N_6 = 500916 =
  count_all_valid_flat_composition(6) (independent closed form),
  sum_j j N_j = 6*W(6), and the second moment R_2(6) = 16481768 matches the
  self-core tower grammar (count_labeled_strong_two_valid) exactly, as does
  the sweep's self-core count 5306624 = count_labeled_selfcores(6) -- two
  disjoint theorem chains agreeing on 8-digit numbers.
  V_some(6) = 97569396.  m >= 7 is CLOSED for any m (assembly-bounded):
  binomial-moment inversion of the R_s assembled from the degree-refined
  tree-of-towers grammar (_tt_distribution; N_1 = 0 and N_m = V_all(m)
  emerge as checks at every computed order -- m = 7 and 8 so far;
  V_some(8) = 220385638395840)."""
  if m >= 6:
    return _tt_distribution(m)
  dist = [0] * (m + 1)
  for mask in _iter_masks(m):
    rows = _rows(mask, m)
    if len(_mask_sccs(rows, m)) != 1: continue
    j = sum(1 for h in range(m) if _mask_reducible(mask, m, h))
    dist[j] += 1
  return dist

def reducible_from_fixed_root_set(m, s, dist=None):
  """R_s(m) = number of strongly connected labeled digraphs on m vertices
  reducible from a FIXED s-subset of roots (all s chosen roots valid); by the
  S_m-symmetry of labelings this is independent of which s-set is fixed, and

    R_s(m) = (1/C(m,s)) * sum_j C(j,s) N_j(m)      (s-th binomial moment)

  with N_j the valid_header_distribution.  The endpoints are closed:
  R_1 = W = count_labeled_reducible_strong (region recurrence) and
  R_m = N_m = count_all_valid_flat_composition (Flat(C)); the intermediate
  R_s (1 < s < m) are the non-local kernel of V_some (see
  valid_header_distribution and the labeled_strong_some_valid_header
  proposal).  R_2 is closed through m = 7 by the self-core tower grammar plus the
  swept size-6 core degree data
  (count_labeled_strong_two_valid: 1, 13, 548, 60139, 16481768,
  11215157605), and the m = 6 sweep gives all intermediates:
  R_s(6) = 43242106, 16481768, 5539914, 2025432, 904566, 500916
  (s = 1..6)."""
  N = dist if dist is not None else valid_header_distribution(m)
  num = sum(comb(j, s) * N[j] for j in range(m + 1))
  q, r = divmod(num, comb(m, s))
  assert r == 0, (m, s, num)
  return q

def euler_transform(cs):
  """Euler transform of c[1..]: b[n] = number of multisets of connected pieces
  totalling n vertices.  Used to cross-validate connected vs unrestricted
  unlabeled counts without external references."""
  N = len(cs)
  b = [1] + [0]*N
  # b_n = (1/n) * sum_{k=1..n} (sum_{d|k} d*c_d) * b_{n-k}
  cd = [0]*(N+1)
  for k in range(1, N+1):
    cd[k] = sum(d * cs[d-1] for d in range(1, k+1) if k % d == 0)
  for m in range(1, N+1):
    b[m] = sum(cd[k] * b[m-k] for k in range(1, m+1)) // m
  return b[1:]

# ── verification ─────────────────────────────────────────────────────────────

def verify_graph_enum(nmax=4, verbose=True):
  """Cross-check every counting formula against OEIS reference values and
  against exhaustive enumeration up to nmax vertices.  The brute-force checks
  are what validate the *new* CFG recurrences (_sssink, _rooted_dags,
  _sssink_dag) and the canonical labeler.  Returns the number of verified
  check groups (PASS lines) -- a measured count, not a version label."""
  _npass = [0]
  def _log(msg):
    _npass[0] += 1
    if verbose: print("  PASS  " + msg)
  def _chk(label, got, expected):
    assert list(got) == list(expected), (
      f"{label} failed.\n  expected: {list(expected)}\n  got:      {list(got)}")
    _log(label)

  # -- labeled counts vs OEIS ------------------------------------------------
  _chk("A053763 count_labeled_digraphs (simple)",
    [count_labeled_digraphs(n) for n in range(8)],
    [1, 1, 4, 64, 4096, 1048576, 1073741824, 4398046511104])
  _chk("A002416 count_labeled_digraphs (loops)",
    [count_labeled_digraphs(n, loops=True) for n in range(7)],
    [1, 2, 16, 512, 65536, 33554432, 68719476736])
  _chk("A003024 count_labeled_dags",
    [count_labeled_dags(n) for n in range(9)],
    [1, 1, 3, 25, 543, 29281, 3781503, 1138779265, 783702329343])
  _chk("A003027 count_labeled_connected_digraphs (simple)",
    [count_labeled_connected_digraphs(n) for n in range(1, 8)],
    [1, 3, 54, 3834, 1027080, 1067308488, 4390480193904])
  _chk("A062738 count_labeled_connected_digraphs (loops)",
    [count_labeled_connected_digraphs(n, loops=True) for n in range(7)],
    [1, 2, 12, 432, 61344, 32866560, 68307743232])
  _chk("A082402 count_labeled_connected_dags",
    [count_labeled_connected_dags(n) for n in range(1, 8)],
    [1, 2, 18, 446, 26430, 3596762, 1111506858])
  # n * (fixed-root DAG count) must equal A003025 (DAGs with one out-point):
  # in a DAG a reach-all entry is forced to be the unique indegree-0 vertex.
  _chk("A003025 n*count_labeled_cfgs(dag=True)",
    [n * count_labeled_cfgs(n, dag=True) for n in range(1, 8)],
    [1, 2, 15, 316, 16885, 2174586, 654313415])

  # labeled DAG endpoint variants against their OEIS relatives:
  _chk("A165950 = n(n-1)*count_labeled_cfgs(ss,dag)",
    [n*(n-1)*count_labeled_cfgs(n, single_sink=True, dag=True)
     for n in range(2, 9)],
    [2, 12, 216, 10600, 1306620, 384471444, 261548825328])
  _chk("|A134531| = count_labeled_cfgs(dag=True)",
    [count_labeled_cfgs(n, dag=True) for n in range(1, 9)],
    [1, 1, 5, 79, 3377, 362431, 93473345, 56272471039])
  _chk("A003030 _strong_labeled",
    [_strong_labeled(n) for n in range(1, 8)],
    [1, 1, 18, 1606, 565080, 734774776, 3523091615568])
  _chk("A350792 = n*count_labeled_single_source",
    [n * count_labeled_single_source(n) for n in range(1, 8)],
    [1, 2, 24, 1216, 232960, 164069376, 428074336256])
  _chk("A350790 = n(n-1)*count_labeled_single_source(ss)",
    [n*(n-1) * count_labeled_single_source(n, single_sink=True)
     for n in range(2, 8)],
    [2, 12, 432, 64240, 33904800, 61721081184])

  # -- unlabeled counts vs OEIS (all via exact formulas) -----------------------
  _chk("A000273 count_nonisomorphic_digraphs (simple, Burnside)",
    [count_nonisomorphic_digraphs(n) for n in range(8)],
    [1, 1, 3, 16, 218, 9608, 1540944, 882033440])
  _chk("A000595 count_nonisomorphic_digraphs (loops, Burnside)",
    [count_nonisomorphic_digraphs(n, loops=True) for n in range(7)],
    [1, 2, 10, 104, 3044, 291968, 96928992])
  _chk("A003087 count_nonisomorphic_dags (cycle index)",
    [count_nonisomorphic_dags(n) for n in range(9)],
    [1, 1, 2, 6, 31, 302, 5984, 243668, 20286025])
  _chk("A003085 count_nonisomorphic_connected_digraphs",
    [count_nonisomorphic_connected_digraphs(n) for n in range(1, 8)],
    [1, 2, 13, 199, 9364, 1530843, 880471142])
  _chk("A101228 count_nonisomorphic_connected_dags",
    [count_nonisomorphic_connected_dags(n) for n in range(1, 9)],
    [1, 1, 4, 24, 267, 5647, 237317, 20035307])
  _chk("A350415 count_nonisomorphic_cfgs(dag=True)",
    [count_nonisomorphic_cfgs(n, dag=True) for n in range(1, 10)],
    [1, 1, 3, 16, 164, 3341, 138101, 11578037, 1961162564])
  _chk("A345258 count_nonisomorphic_cfgs(ss,dag)",
    [count_nonisomorphic_cfgs(n, single_sink=True, dag=True)
     for n in range(1, 10)],
    [1, 1, 2, 10, 98, 1960, 80176, 6686760, 1129588960])
  _chk("A351052 count_nonisomorphic_cfgs (pointed formula)",
    [count_nonisomorphic_cfgs(n) for n in range(1, 8)],
    [1, 2, 18, 440, 32404, 7423456, 5473328160])
  # the same values through the loop-encoding bijection (InitiallyV on loopy
  # digraphs) -- an independent derivation, so equality is a strong check:
  _chk("A351052 via loop-encoding bijection (InitiallyV)",
    _initially_v(7, loops=True)[1:8],
    [1, 2, 18, 440, 32404, 7423456, 5473328160])
  _chk("A350360 count_nonisomorphic_single_source",
    [count_nonisomorphic_single_source(n) for n in range(1, 8)],
    [1, 1, 5, 60, 2126, 236560, 86140208])
  _chk("A350794 count_nonisomorphic_single_source(ss)",
    [count_nonisomorphic_single_source(n, single_sink=True)
     for n in range(1, 9)],
    [1, 1, 2, 20, 574, 48854, 12444800, 9849180230])
  _chk("A351052 = noniso single_source(loops) = noniso cfgs (bijection)",
    [count_nonisomorphic_single_source(n, loops=True) for n in range(1, 8)],
    [count_nonisomorphic_cfgs(n) for n in range(1, 8)])
  # strongly connected via -Log(InvGgf(D)) validates the Log/InvGgf path:
  _chk("A035512 strongly connected (cycle index)",
    _to_ints(_unlabeled_ogf(_digraph_algebra(7)[2]))[1:],
    [1, 1, 5, 83, 5048, 1047008, 705422362])
  # the new doubly-pointed formula against brute-force enumeration:
  for loops in (False, True):
    top = 5 if not loops else 4
    got = [_count_noniso_by_enum(n, single_sink=True, loops=loops)
           for n in range(1, top+1)]
    want = [count_nonisomorphic_cfgs(n, single_sink=True, loops=loops)
            for n in range(1, top+1)]
    assert got == want, (loops, got, want)
    got = [_count_noniso_by_enum(n, loops=loops) for n in range(1, top+1)]
    want = [count_nonisomorphic_cfgs(n, loops=loops) for n in range(1, top+1)]
    assert got == want, (loops, got, want)
  _log("cross-check pointed/doubly-pointed formulas vs brute force (n<=5/4)")
  # the structural single-source formulas against brute-force dedup:
  for ss in (False, True):
    for loops in (False, True):
      for n in range(1, nmax + 1):
        got = _count_noniso_by_enum(n, single_sink=ss, loops=loops,
                                    structural=True)
        want = count_nonisomorphic_single_source(n, single_sink=ss,
                                                 loops=loops)
        assert got == want, ('structural', ss, loops, n, got, want)
  _log(f"cross-check single-source formulas vs brute force (n<={nmax})")
  # augmentation-based generation agrees with the formulas:
  for ss in (False, True):
    for dag in (False, True):
      for loops in ((False, True) if not dag else (False,)):
        for n in range(nmax + 1):
          got = sum(1 for _ in enum_nonisomorphic_cfgs(n, ss, dag, loops))
          assert got == count_nonisomorphic_cfgs(n, ss, dag, loops), \
            (ss, dag, loops, n, got)
  _log(f"cross-check augmentation enum == formula, all CFG families (n<=%d)"
       % nmax)

  # -- enumeration vs counting (validates enumerators AND new recurrences) ----
  pairs = [
    ("digraphs", lambda n: _enum_masks(n),
     lambda n: count_labeled_digraphs(n)),
    ("digraphs+loops", lambda n: _enum_masks(n, loops=True),
     lambda n: count_labeled_digraphs(n, loops=True)),
    ("dags", lambda n: _enum_masks(n, dag=True),
     lambda n: count_labeled_dags(n)),
    ("connected digraphs", lambda n: _enum_masks(n, connected=True),
     lambda n: count_labeled_connected_digraphs(n)),
    ("connected dags", lambda n: _enum_masks(n, dag=True, connected=True),
     lambda n: count_labeled_connected_dags(n)),
    ("cfgs", lambda n: _enum_masks(n, entry=True),
     lambda n: count_labeled_cfgs(n)),
    ("cfgs+loops", lambda n: _enum_masks(n, entry=True, loops=True),
     lambda n: count_labeled_cfgs(n, loops=True)),
    ("cfgs single-sink", lambda n: _enum_masks(n, entry=True, exit_=True),
     lambda n: count_labeled_cfgs(n, single_sink=True)),
    ("dag cfgs", lambda n: _enum_masks(n, dag=True, entry=True),
     lambda n: count_labeled_cfgs(n, dag=True)),
    ("dag cfgs single-sink",
     lambda n: _enum_masks(n, dag=True, entry=True, exit_=True),
     lambda n: count_labeled_cfgs(n, single_sink=True, dag=True)),
    ("single-source", lambda n: _enum_masks(n, source=True),
     lambda n: count_labeled_single_source(n)),
    ("single-source+loops", lambda n: _enum_masks(n, source=True, loops=True),
     lambda n: count_labeled_single_source(n, loops=True)),
    ("single-source single-sink",
     lambda n: _enum_masks(n, source=True, sink=True),
     lambda n: count_labeled_single_source(n, single_sink=True)),
    ("single-source single-sink+loops",
     lambda n: _enum_masks(n, source=True, sink=True, loops=True),
     lambda n: count_labeled_single_source(n, single_sink=True, loops=True)),
  ]
  for label, enum_fn, count_fn in pairs:
    for n in range(nmax + 1):
      got = sum(1 for _ in enum_fn(n))
      want = count_fn(n)
      assert got == want, f"labeled {label} n={n}: enum {got} != count {want}"
    _log(f"cross-check labeled {label} enum == count (n=0..{nmax})")

  # -- non-isomorphic enumeration internal consistency ------------------------
  # Burnside count vs canonical dedup for plain digraphs:
  for n in range(nmax + 1):
    got = sum(1 for _ in _enum_noniso_masks(n))
    assert got == count_nonisomorphic_digraphs(n), f"noniso digraphs n={n}"
    got = sum(1 for _ in _enum_noniso_masks(n, loops=True))
    assert got == count_nonisomorphic_digraphs(n, loops=True), \
      f"noniso digraphs+loops n={n}"
  _log(f"cross-check canonical dedup == Burnside (n=0..{nmax})")
  # Euler transform: multisets of connected pieces recover the totals, for
  # both unlabeled digraphs and unlabeled DAGs.
  conn = [count_nonisomorphic_connected_digraphs(n) for n in range(1, nmax+1)]
  assert euler_transform(conn) == \
    [count_nonisomorphic_digraphs(n) for n in range(1, nmax+1)]
  conn = [count_nonisomorphic_connected_dags(n) for n in range(1, nmax+1)]
  assert euler_transform(conn) == \
    [count_nonisomorphic_dags(n) for n in range(1, nmax+1)]
  _log(f"cross-check Euler transform connected -> all (n=1..{nmax})")
  # CFG sanity: a labeled family and its noniso family must be related by
  # orbit sizes: every labeled graph maps to exactly one canonical form, and
  # each canonical form is hit by at least 1 and at most (n-1)! (or (n-2)!)
  # labelings.  Spot-check via direct orbit expansion at small n.
  import itertools
  for n in range(1, min(nmax, 4) + 1):
    for single_sink in (False, True):
      reps = list(_enum_noniso_masks(n, colors=_cfg_colors(n, single_sink),
                                     entry=True, exit_=single_sink))
      # expand each representative's orbit under entry/exit-fixing perms
      seen = set()
      movable = list(range(1, n - 1 if single_sink and n > 1 else n))
      for rep in reps:
        for perm_rest in itertools.permutations(movable):
          perm = list(range(n))
          for i, v in enumerate(movable): perm[v] = perm_rest[i]
          seen.add(_relabel_mask(rep, n, perm))
      want = count_labeled_cfgs(n, single_sink=single_sink)
      assert len(seen) == want, \
        f"cfg orbit expansion n={n} ss={single_sink}: {len(seen)} != {want}"
  _log(f"cross-check CFG orbits: noniso reps expand to all labeled (n=1..{min(nmax,4)})")

  # -- the reducibility axis ---------------------------------------------------
  # two independent oracles agree on every entry-connected labeled digraph
  for n in range(1, min(nmax, 4) + 1):
    for m in _enum_masks(n, entry=True, loops=True):
      assert _mask_reducible(m, n) == _mask_reducible_dom(m, n), (n, m)
  _log(f"T1/T2 == dominator-characterization oracle (n=1..{min(nmax,4)}, loops)")
  # the exact recurrence system vs exhaustive enumeration (three sequences)
  _chk("reducible recurrence R = enumerated labeled reducible CFGs",
    [count_labeled_reducible_cfgs(n) for n in range(1, min(nmax, 5) + 1)],
    [sum(1 for m in _enum_masks(n, entry=True) if _mask_reducible(m, n))
     for n in range(1, min(nmax, 5) + 1)])
  _chk("reducible recurrence S = enumerated labeled reducible single-source",
    [count_labeled_reducible_single_source(n)
     for n in range(1, min(nmax, 5) + 1)],
    [sum(1 for m in _enum_masks(n, source=True) if _mask_reducible(m, n))
     for n in range(1, min(nmax, 5) + 1)])
  def _strong(mask, n):
    rows = _rows(mask, n)
    full = (1 << n) - 1
    return (_closure(rows, 1) == full
            and _closure(_transpose(rows, n), 1) == full)
  _chk("reducible recurrence W = enumerated strongly connected reducible",
    [count_labeled_reducible_strong(n) for n in range(1, min(nmax, 4) + 1)],
    [sum(1 for m in _iter_masks(n, False)
         if _strong(m, n) and _mask_reducible(m, n))
     for n in range(1, min(nmax, 4) + 1)])
  _chk("reducible CFG = 2^(n-1) * reducible single-source (entry-edge factor)",
    [count_labeled_reducible_cfgs(n) for n in range(2, 9)],
    [(1 << (n - 1)) * count_labeled_reducible_single_source(n)
     for n in range(2, 9)])
  # labeled loop factors by brute force
  for n in range(1, min(nmax, 3) + 1):
    assert count_labeled_reducible_cfgs(n, loops=True) == sum(
      1 for m in _enum_masks(n, entry=True, loops=True)
      if _mask_reducible(m, n))
    assert count_labeled_reducible_single_source(n, loops=True) == sum(
      1 for m in _enum_masks(n, source=True, loops=True)
      if _mask_reducible(m, n))
  _log(f"reducible labeled loop factors 2^n / 2^(n-1) (n=1..{min(nmax,3)})")
  # unlabeled reducible regression terms (triple-computed: enumeration here,
  # the dynamic-LNF exhaustive suite, and the recurrence-backed labeled data)
  _chk("unlabeled reducible CFGs (loops)",
    [count_nonisomorphic_reducible_cfgs(n, loops=True)
     for n in range(1, min(nmax, 4) + 1)],
    [2, 8, 116, 3896][:min(nmax, 4)])
  _chk("unlabeled reducible CFGs (simple)",
    [count_nonisomorphic_reducible_cfgs(n)
     for n in range(1, min(nmax, 4) + 1)],
    [1, 2, 15, 250][:min(nmax, 4)])
  # -- the equivariant system ------------------------------------------------
  Rl, Sl, Wl = _reducible_labeled_system(8)[:3]
  for n in range(1, 9):
    one = (1,) * (n - 1)
    assert _eq_S(one) == Sl[n - 1] and _eq_R(one) == Rl[n - 1], n
    assert n == 1 or _eq_W(one) == Wl[n - 1], n
  _log("equivariant tables reproduce labeled R, S, W at identity types (n<=8)")
  for n in range(1, min(nmax, 4) + 1):
    for mu in _parts(n - 1):
      for kind in ("S", "R", "W"):
        got = {"S": _eq_S, "R": _eq_R, "W": _eq_W}[kind](mu)
        ref = _eq_brute_fix(n, mu, kind)
        assert got == ref, (kind, n, mu, got, ref)
    if n >= 2:
      for mu in _parts(n - 2):
        for kind in ("S2", "R2"):
          got = {"S2": _eq_S2, "R2": _eq_R2}[kind](mu)
          ref = _eq_brute_fix(n, mu, kind)
          assert got == ref, (kind, n, mu, got, ref)
  _log(f"equivariant fixed counts = brute invariant enumeration "
       f"(all types, n<={min(nmax, 4)}, S/R/W/S2/R2)")
  _chk("labeled reducible sink recurrences R2/S2 = enumeration",
    [count_labeled_reducible_cfgs(n, single_sink=True)
     for n in range(1, min(nmax, 5) + 1)]
    + [count_labeled_reducible_single_source(n, single_sink=True)
       for n in range(1, min(nmax, 5) + 1)],
    [sum(1 for m in _enum_masks(n, entry=True, exit_=True)
         if _mask_reducible(m, n)) for n in range(1, min(nmax, 5) + 1)]
    + [sum(1 for m in _enum_masks(n, source=True, sink=True)
           if _mask_reducible(m, n)) for n in range(1, min(nmax, 5) + 1)])
  _chk("unlabeled reducible sink formulas = regression terms",
    [count_nonisomorphic_reducible_cfgs(n, single_sink=True)
     for n in range(1, 6)]
    + [count_nonisomorphic_reducible_cfgs(n, single_sink=True, loops=True)
       for n in range(1, 6)]
    + [count_nonisomorphic_reducible_single_source(n, single_sink=True)
       for n in range(1, 7)]
    + [count_nonisomorphic_reducible_single_source(n, single_sink=True,
                                                   loops=True)
       for n in range(1, 7)],
    [1, 2, 22, 528, 24072] + [2, 8, 176, 8376, 764080]
    + [1, 1, 2, 16, 284, 10310] + [1, 1, 4, 62, 2220, 162390])
  _chk("unlabeled reducible single-source: equivariant = enumeration",
    [count_nonisomorphic_reducible_single_source(n)
     for n in range(1, min(nmax, 5) + 1)],
    [1, 1, 4, 33, 569][:min(nmax, 5)])
  _chk("unlabeled pointed regions (equivariant)",
    [count_nonisomorphic_reducible_strong(n)
     for n in range(1, min(nmax, 5) + 1)],
    [1, 1, 8, 142, 5155][:min(nmax, 5)])
  assert all(count_nonisomorphic_reducible_cfgs(n) ==
             count_nonisomorphic_reducible_single_source(n, loops=True)
             for n in range(1, 11))
  _log("loop-encoding bijection: unlabeled reducible CFGs = loopy "
       "single-source, via the equivariant formulas (n<=10)")
  # -- general digraphs: election-based reducibility --------------------------
  import itertools
  for n in range(0, min(nmax, 4)):
    pairs = 0
    for mask in _iter_masks(n, loops=(n <= 3)):
      rows = _rows(mask, n)
      simple = [rows[v] & ~(1 << v) for v in range(n)]
      sccs = _mask_sccs(simple, n)
      srcs = [c for c in sccs
              if not any(simple[u] & c for u in range(n) if not c >> u & 1)]
      chs = [[i for i in range(n) if c >> i & 1] for c in srcs]
      oks = sum(1 for hs in itertools.product(*chs)
                if _mask_election_reducible_vr(mask, n, hs))
      tot = math.prod(len(c) for c in chs)
      cs = _mask_election_counts(mask, n)
      assert (oks > 0) == _mask_general_reducible(mask, n, "some"), (n, mask)
      assert (oks == tot) == _mask_general_reducible(mask, n, "every"), (n, mask)
      assert oks == (0 if cs is None else math.prod(cs)), (n, mask)
      if all(not mask >> (x * n + x) & 1 for x in range(n)):
        pairs += 0 if cs is None else math.prod(cs)
    if n: assert pairs == count_labeled_reducible_digraphs(n, "elections"), n
  _log(f"election reducibility (some/every/pairs) = virtual-root oracle on "
       f"every digraph, n<={min(nmax, 4) - 1} (loopy n<=3); pairs formula "
       f"sum_k D(n,k) matches")
  _chk("labeled election-reducible digraphs (some)",
    [count_labeled_reducible_digraphs(n) for n in range(1, min(nmax, 4) + 1)],
    [1, 4, 60, 3008][:min(nmax, 4)])
  _chk("labeled election-reducible digraphs (every)",
    [count_labeled_reducible_digraphs(n, "every")
     for n in range(1, min(nmax, 4) + 1)],
    [1, 4, 54, 1916][:min(nmax, 4)])
  # two-color assembly reduction: source blocks weighted V_mode, the rest
  # m*W(m); exact to all orders for "every" now that V_all is closed.
  _chk("election exact two-color assembly (every; n = 5 by prior exhaustive)",
    [count_labeled_election_exact(n, "every") for n in range(1, 6)],
    [1, 4, 54, 1916, 155840])
  _chk("election exact two-color assembly (some; V_some kernel to n = 5)",
    [count_labeled_election_exact(n, "some") for n in range(1, 6)],
    [1, 4, 60, 3008, 449440])
  # -- valid-header profiles of strong digraphs (the open some/every kernel) -
  _chk("strong digraphs with some/all valid headers (regression)",
    [count_labeled_strong_valid_headers(n, "some")
     for n in range(1, min(nmax, 4) + 1)]
    + [count_labeled_strong_valid_headers(n, "every")
       for n in range(1, min(nmax, 4) + 1)],
    [1, 1, 17, 1162][:min(nmax, 4)] + [1, 1, 11, 262][:min(nmax, 4)])
  for n in range(2, min(nmax, 4) + 1):
    pairs = 0
    never_one = True
    for mask in _iter_masks(n):
      rows = _rows(mask, n)
      if len(_mask_sccs(rows, n)) != 1: continue
      nv = sum(1 for h in range(n) if _mask_reducible(mask, n, h))
      pairs += nv
      if nv == 1: never_one = False
    assert pairs == n * count_labeled_reducible_strong(n), n
    assert never_one, n
  _log(f"valid-header pair sums = n*W(n), and no strong digraph has "
       f"exactly one valid header (n<={min(nmax, 4)})")
  for n in range(2, min(nmax, 4) + 1):
    lab = 0
    for mask in _iter_masks(n):
      rows = _rows(mask, n)
      if len(_mask_sccs(rows, n)) != 1: continue
      u = _mask_uee(mask, n)
      av = all(_mask_reducible(mask, n, h) for h in range(n))
      assert not u or av, (n, mask)  #UEE implies all-valid
      if av:
        assert bin(mask).count("1") <= 2 * (n - 1), (n, mask)
        simple = [_rows(mask, n)[v] & ~(1 << v) for v in range(n)]
        for h in range(n):
          sub = [simple[v] & ~(1 << h) if v != h else 0 for v in range(n)]
          for c in _mask_sccs(sub, n):
            if c >> h & 1: continue
            backs = sum(1 for w in range(n)
                        if c >> w & 1 and simple[w] >> h & 1)
            assert backs <= 1, (n, mask, h)  #one back edge per block
      if u: lab += 1
    assert lab == count_labeled_strong_uee(n), n
  _log(f"UEE closed form = enumeration, UEE => all-valid, all-valid edge "
       f"bound 2(n-1) and one-back-edge-per-block (n<={min(nmax, 4)})")
  # UEE(n) = A052873(n-1): an identity between two explicit formulas, not a
  # coincidence -- compare our closed form to the A052873 e.g.f. to order 14.
  from fractions import Fraction as _Fr
  _NA = 14
  def _ser_mul(a, b):
    c = [_Fr(0)] * (_NA + 1)
    for i in range(_NA + 1):
      if a[i]:
        for k in range(_NA + 1 - i):
          if b[k]: c[i + k] += a[i] * b[k]
    return c
  def _ser_exp(a):
    r = [_Fr(0)] * (_NA + 1); r[0] = _Fr(1)
    t = [_Fr(0)] * (_NA + 1); t[0] = _Fr(1)
    for nn in range(1, _NA + 1):
      t = _ser_mul(t, a); f = _Fr(1, math.factorial(nn))
      for k in range(_NA + 1):
        if t[k]: r[k] += f * t[k]
    return r
  _A = [_Fr(0)] * (_NA + 1); _A[0] = _Fr(1)
  for _ in range(_NA + 2):
    _xA = [_Fr(0)] + _A[:_NA]                 # x*A
    _den = [_Fr(0)] * (_NA + 1); _den[0] = _Fr(1)
    _p = [_Fr(0)] * (_NA + 1); _p[0] = _Fr(1)
    for _ in range(_NA):
      _p = _ser_mul(_p, _xA)
      for k in range(_NA + 1): _den[k] += _p[k]
    _A = _ser_exp(_ser_mul(_xA, _den))        # A = exp(xA/(1-xA))
  _a052873 = [int(_A[nn] * math.factorial(nn)) for nn in range(_NA + 1)]
  _chk("UEE(n) = A052873(n-1) as a formula identity (order 14)",
    [count_labeled_strong_uee(nn) for nn in range(1, _NA + 2)],
    _a052873)
  for m in range(2, min(nmax, 4) + 1):
    pairs = 0
    for mask in _iter_masks(m):
      rows = _rows(mask, m)
      if len(_mask_sccs(rows, m)) != 1: continue
      if not all(_mask_reducible(mask, m, h) for h in range(m)): continue
      simple = [rows[v] & ~(1 << v) for v in range(m)]
      for h in range(m):
        sub = [simple[v] & ~(1 << h) if v != h else 0 for v in range(m)]
        if all(bin(c).count("1") == 1 for c in _mask_sccs(sub, m)
               if not c >> h & 1):
          pairs += 1
    assert pairs == m * count_flat_all_valid(m - 1), (m, pairs)
  _log(f"flat-core recurrence: (everywhere-reducible, flat root) pairs = "
       f"m * F(m-1) vs exhaustive (m<={min(nmax, 4)})")
  # the closed-form assembly EGF reproduces the j^j brute force:
  _chk("W_top assembly EGF == brute force (j<=6)",
    [_flat_assembly(j) for j in range(7)],
    [_flat_assembly_brute(j) for j in range(7)])

  # SEM local certificate == reducible-from-every-root, and the RET block
  # composition, on every strong digraph up to nmax:
  def _ret_sem(simple, k, g, exits):
    aug = list(simple) + [1 << g]
    kk = k + 1
    for v in range(k):
      if exits >> v & 1: aug[v] |= 1 << k
    m2 = 0
    for v in range(kk):
      m2 |= aug[v] << (v * kk)
    return _mask_all_valid_local(m2, kk)
  for m in range(2, nmax + 1):
    for mask in _iter_masks(m):
      rows = _rows(mask, m)
      if len(_mask_sccs(rows, m)) != 1: continue
      av = all(_mask_reducible(mask, m, h) for h in range(m))
      assert _mask_all_valid_local(mask, m) == av, ("SEM", m, mask)
      simple = [rows[v] & ~(1 << v) for v in range(m)]
      # RET composition: at every reducible root, contraction all-valid AND
      # each block+return-vertex all-valid  <=>  D all-valid
      for h in range(m):
        if not _mask_reducible(mask, m, h): continue
        sub = [simple[v] & ~(1 << h) if v != h else 0 for v in range(m)]
        comps = [c for c in _mask_sccs(sub, m) if not c >> h & 1]
        cid = {h: 0}
        for i, c in enumerate(comps):
          for v in range(m):
            if c >> v & 1: cid[v] = i + 1
        cm = len(comps) + 1
        crows = [0] * cm
        for v in range(m):
          r = simple[v]
          while r:
            w = (r & -r).bit_length() - 1
            if cid[v] != cid[w]: crows[cid[v]] |= 1 << cid[w]
            r &= r - 1
        cmask = sum(crows[v] << (v * cm) for v in range(cm))
        conj = _mask_all_valid_local(cmask, cm)
        if conj:
          for c in comps:
            if bin(c).count("1") == 1: continue
            ent = 0
            for u in range(m):
              if not c >> u & 1: ent |= simple[u] & c
            g = (ent & -ent).bit_length() - 1
            verts = [v for v in range(m) if c >> v & 1]
            pos = {v: i for i, v in enumerate(verts)}
            k = len(verts)
            bsimple = [0] * k
            exits = 0
            for v in verts:
              inside = simple[v] & c
              while inside:
                w = (inside & -inside).bit_length() - 1
                bsimple[pos[v]] |= 1 << pos[w]
                inside &= inside - 1
              if simple[v] & ~c: exits |= 1 << pos[v]
            if not _ret_sem(bsimple, k, pos[g], exits):
              conj = False
              break
        assert conj == av, ("RET", m, mask, h)
  _log(f"SEM certificate == every-root reducibility and RET block "
       f"composition, all strong digraphs (n<={nmax})")

  # SESE single-exit block counts and the flat-composition form of V_all:
  # blocks are single-entry-single-exit, so the RET colored substitution
  # collapses to the plain composition V_all = Flat(C).
  _chk("SESE block counts C_k (single-entry-single-exit all-valid blocks)",
    [_sese_block_count(k) for k in range(1, 5)], [1, 4, 81, 2800])
  _chk("V_all = Flat(C) species composition == SEM enumeration",
    [count_all_valid_flat_composition(m) for m in range(1, nmax + 2)],
    [count_labeled_strong_valid_headers(m, "every") for m in range(1, nmax + 2)])
  # FRE = EGF of Phi in C(x) = x*Phi(C(x)); the return-attachment theorem
  # closes it, and the block extraction (independent enumeration, C_6 =
  # 8667936 included) verifies all six accessible coefficients.
  _chk("FRE flat_return_counts (Phi coeffs of C = x*Phi(C))",
    flat_return_counts(5), [1, 2, 19, 310, 7297, 225666])
  _chk("FRE closed form (return-attachment theorem) == block extraction",
    flat_return_closed(5), [1, 2, 19, 310, 7297, 225666])
  _chk("closed SESE blocks == edge-bounded enumeration (k <= 6)",
    sese_block_counts_closed(6)[1:], [1, 4, 81, 2800, 137025, 8667936])
  _chk("V_all all-orders composition (closed blocks past the ceiling)",
    [count_all_valid_flat_composition(m) for m in range(7, 10)],
    [32615491, 2580756032, 240495307065])
  # intrinsic anchor: FRE_b counts flat all-valid instances plus a return
  # node r (in-degree 1, sole out-edge r -> h, D - r strong); enumerate
  # directly at b = 2 (19 structures on 4 nodes) as a cheap live witness of
  # the interpretation behind the theorem (exhaustive runs cover b <= 5).
  def _fre_intrinsic(b):
    n, h, rr = b + 2, 0, b + 1
    atoms = list(range(1, b + 1))
    cells = [(x, y) for x in atoms for y in atoms if x != y]
    total = 0
    for eset in range(1 << len(cells)):
      rows0 = [0] * n
      for i, (x, y) in enumerate(cells):
        if eset >> i & 1: rows0[x] |= 1 << y
      for src in [h] + atoms:
        for S in range(1 << b):
          for R in range(1 << b):
            rows = rows0[:]
            rows[h] = S << 1
            for x in atoms:
              if R >> (x - 1) & 1: rows[x] |= 1
            rows[src] |= 1 << rr
            rows[rr] = 1 << h
            if len(_mask_sccs(rows, n)) != 1: continue
            sub = [rows[v] & ~(1 << rr) for v in range(n - 1)]
            if len(_mask_sccs(sub, n - 1)) != 1: continue
            if not _is_acyclic([rows[v] & ~1 if v else 0
                                for v in range(n)], n): continue
            mask = 0
            for x in range(n):
              r = rows[x]
              while r:
                y = (r & -r).bit_length() - 1
                mask |= 1 << (x * n + y); r &= r - 1
            if _mask_all_valid_local(mask, n): total += 1
    return total
  _chk("FRE intrinsic (return-node) enumeration at b = 2",
    [_fre_intrinsic(2)], [19])

  # valid-header-count distribution N_j: the group-theoretic frame for V_some.
  # N_1 = 0 (never exactly one valid header), V_all = N_m, and
  # V_some = sum_s (-1)^{s+1} C(m,s) R_s with R_s the fixed-s-set count.
  for m in range(2, nmax + 1):
    N = valid_header_distribution(m)
    assert N[1] == 0, ("N_1 should be 0", m, N)
    assert N[m] == count_all_valid_flat_composition(m), ("N_m == V_all", m)
    vsome = sum(N[1:])
    Rs = [reducible_from_fixed_root_set(m, s, N) for s in range(1, m + 1)]
    alt = sum((-1) ** (s + 1) * comb(m, s) * Rs[s - 1] for s in range(1, m + 1))
    assert alt == vsome == count_labeled_strong_valid_headers(m, "some"), \
        ("V_some inclusion-exclusion", m, alt, vsome)
    assert count_labeled_strong_some_valid_by_core(m) == vsome, \
        ("V_some core-major inclusion-exclusion", m, vsome)
    # three CLOSED moments: 0th = A003030, 1st = m*W (= m*R_1), top = V_all
    assert sum(N) == _strong_labeled(m), ("0th moment == A003030", m)
    assert Rs[0] == count_labeled_reducible_strong(m), ("R_1 == W", m)
    assert sum(j * N[j] for j in range(m + 1)) == m * Rs[0], ("1st moment", m)
  # the three closed anchors + N_1=0 DETERMINE V_some with no enumeration for
  # m <= 3 (over-/exactly-determined); demonstrate at m = 3 (gives V_some=17).
  S3, W3, V3 = _strong_labeled(3), count_labeled_reducible_strong(3), \
      count_all_valid_flat_composition(3)
  n2 = (3 * W3 - 3 * V3) // 2                 # from 2*N2 + 3*N3 = 3*W3, N3=V3
  assert S3 - n2 - V3 == valid_header_distribution(3)[0], "m=3 determination"
  assert n2 + V3 == count_labeled_strong_valid_headers(3, "some") == 17, \
      "V_some(3) from closed anchors"
  _log(f"valid-header distribution: N_1=0, V_all=N_m, V_some moment- and "
       f"core-major inclusion-exclusion, three closed moments "
       f"(A003030, m*W, N_m), m<=3 "
       f"determination (n<={nmax})")

  # -- Burnside engine for the unlabeled families ----------------------------
  # the fast two-color election checker must agree with direct election
  # classification mask by mask, and the Burnside totals (closed labeled
  # identity term + sigma-fixed class scans) must reproduce the
  # canonical-form enumerations
  for n in range(1, min(nmax, 4) + 1):
    for m in _iter_masks(n):
      for mode in ("every", "some"):
        assert (_mask_election_fast(m, n, mode)
                == _mask_general_reducible(m, n, mode)), (n, m, mode)
  _log(f"fast election checker == election classification (all masks, "
       f"n<={min(nmax, 4)})")
  nb = min(nmax, 4)
  _chk("Burnside == canonical-form enumeration (every/some, n <= 4)",
    [count_nonisomorphic_by_burnside(n, fam) for n in range(1, nb + 1)
     for fam in ("every", "some")],
    [count_nonisomorphic_reducible_digraphs(n, mode)
     for n in range(1, nb + 1) for mode in ("every", "some")])
  _chk("Burnside == canonical-form enumeration (loopy, n <= 3)",
    [count_nonisomorphic_by_burnside(n, fam) for n in range(1, min(nb, 3) + 1)
     for fam in ("every_loops", "some_loops")],
    [count_nonisomorphic_reducible_digraphs(n, mode, loops=True)
     for n in range(1, min(nb, 3) + 1) for mode in ("every", "some")])
  _chk("Burnside == enumeration (strong all-valid / UEE, n <= 4)",
    [count_nonisomorphic_by_burnside(n, fam) for n in range(1, nb + 1)
     for fam in ("all_valid", "uee")],
    [x for n in range(1, nb + 1) for x in
     (len({canonical_mask(m, n) for m in _iter_masks(n)
           if len(_mask_sccs(_rows(m, n), n)) == 1
           and all(_mask_reducible(m, n, h) for h in range(n))}),
      count_nonisomorphic_strong_uee(n))])

  # -- CORE REDUCTION: collapse invariance + fiber factorization at m = 4 ----
  c1 = 0
  fib2, fib3 = {}, {}
  for m in _iter_masks(4):
    if len(_mask_sccs(_rows(m, 4), 4)) != 1: continue
    vs = [h for h in range(4) if _mask_reducible(m, 4, h)]
    for h1 in vs:
      others = [v for v in range(4) if v != h1]
      for mk in [1 << a for a in others] + [
          (1 << others[i]) | (1 << others[j])
          for i in range(3) for j in range(i + 1, 3)]:
        cm, ck, ids = core_collapse(m, 4, h1, mk)
        assert _mask_reducible(cm, ck, ids.index(h1))
        r = mk
        while r:
          v = (r & -r).bit_length() - 1
          assert (_mask_reducible(cm, ck, ids.index(v))
                  == (v in vs)), ("C1", m, h1, mk, v)
          r &= r - 1
          c1 += 1
    if 0 in vs and 1 in vs:
      cm, ck, ids = core_collapse(m, 4, 0, 2)
      fib2[(tuple(ids), cm)] = fib2.get((tuple(ids), cm), 0) + 1
      if 2 in vs:
        cm, ck, ids = core_collapse(m, 4, 0, 6)
        fib3[(tuple(ids), cm)] = fib3.get((tuple(ids), cm), 0) + 1
  for fibers, mk, tot in ((fib2, 2, 548), (fib3, 6, 364)):
    assert sum(fibers.values()) == tot
    for (ids, cm), cnt in fibers.items():
      ck = len(ids)
      nm = 0
      r = mk
      while r:
        nm |= 1 << ids.index((r & -r).bit_length() - 1)
        r &= r - 1
      degs = core_inflatable_degrees(cm, ck, ids.index(0), nm)
      assert core_fiber(degs, 4 - ck) == cnt, ("fiber", cm, ids)
  _log(f"CORE REDUCTION at m=4: collapse invariance ({c1} marked checks), "
       f"fiber factorization exact (R_2 = 548 over {len(fib2)} cores, "
       f"R_3 = 364 over {len(fib3)} cores)")

  # -- PEEL THEOREM + self-core grammar + region-composition sweep at m = 4 --
  inst = viol = 0
  for m in _iter_masks(4):
    if len(_mask_sccs(_rows(m, 4), 4)) != 1: continue
    if not _mask_reducible(m, 4, 0): continue
    pc = peel_conditions(m, 4, 0, 1)
    if pc is None: continue
    inst += 1
    if _mask_reducible(m, 4, 1) != (pc[0] and pc[1]): viol += 1
  assert (inst, viol) == (471, 0), (inst, viol)
  _log("PEEL THEOREM at m=4: valid(x) == C1 and C2 on all 471 fat-block "
       "instances (no self-core hypothesis)")
  _chk("self-core tower grammar == mask enumeration (n <= 4)",
    [count_labeled_selfcores(c) for c in (2, 3, 4)],
    [sum(1 for m in _iter_masks(c)
         if len(_mask_sccs(_rows(m, c), c)) == 1
         and _mask_reducible(m, c, 0) and _mask_reducible(m, c, 1)
         and core_collapse(m, c, 0, 2)[1] == c) for c in (2, 3, 4)])
  _chk("R_2 inverse-T2 == independent fixed-root masks (n <= 4)",
    [count_labeled_strong_two_valid(c) for c in (2, 3, 4)],
    [reducible_from_fixed_root_set(c, 2) for c in (2, 3, 4)])
  _chk("R_2 inverse-T2 == independent self-core fibers (n <= 6)",
    [count_labeled_strong_two_valid(c) for c in range(2, 7)],
    [_count_labeled_strong_two_valid_fibers(c) for c in range(2, 7)])
  gen = 0
  for rows in enum_zero_valid_strong(4):
    mk = _sc_mask(rows, 4)
    assert len(_mask_sccs(list(rows), 4)) == 1
    assert _mask_reducible(mk, 4, 0)
    gen += 1
  assert gen == count_labeled_reducible_strong(4), gen
  _chk("region-composition sweep: distribution == enumeration (m = 4)",
    valid_header_distribution_by_regions(4), valid_header_distribution(4))

  # -- FLAT MARKED MASTER GRAMMAR: refined DAG tables + closed alphabet ------
  for nn in range(1, 5):
    bd, bs, bm, bsm = {}, {}, {}, {}
    for rows in _sc_dags(nn):
      src = [v for v in range(nn) if all(not rows[u] >> v & 1
                                         for u in range(nn) if u != v)]
      snk = [v for v in range(nn) if rows[v] == 0]
      k = (len(src), len(snk))
      bd[k] = bd.get(k, 0) + 1
      if len(src) == 1 and src[0] == 0:
        k = (bin(rows[0]).count("1"), len(snk))
        bs[k] = bs.get(k, 0) + 1
      if rows[0] == 0:
        d = sum(rows[u] & 1 for u in range(1, nn))
        ro = sum(1 for u in range(1, nn) if rows[u] == 1)
        k = (len(src), len(snk), d, ro)
        bm[k] = bm.get(k, 0) + 1
      if nn >= 2 and len(src) == 1 and src[0] == 0 and rows[1] == 0:
        sh = rows[0] >> 1 & 1
        dn = sum(rows[u] >> 1 & 1 for u in range(2, nn))
        ro = sum(1 for u in range(2, nn) if rows[u] == 2)
        so = 1 if rows[0] == 2 else 0
        k = (bin(rows[0]).count("1"), len(snk), dn, sh, ro, so)
        bsm[k] = bsm.get(k, 0) + 1
    assert bd == _fmm_dagss(nn), nn
    assert bs == _fmm_ssd(nn), nn
    assert bm == _fmm_msk3(nn), nn
    if nn >= 2: assert bsm == _fmm_ssmsk3(nn), nn
  _log("flat marked master grammar: refined DAG tables (dagss/ssd/msk3/"
       "ssmsk3) == exhaustive DAG classification (n <= 4)")
  for kinds, smax in ((("FL",), 5), (("A",), 3), (("M",), 2), (("Is",), 3),
                      (("FS",), 5)):
    for kind in kinds:
      lo = 2 if kind == "FL" else (0 if kind == "A" else 1)
      for s in range(lo, smax + 1):
        assert _sc_table(kind, s) == _sc_table_brute(kind, s), (kind, s)
  _log("closed alphabet tables == brute _sc_table (FL<=5, A<=3, M<=2, "
       "Is<=3, FS<=5); deeper checks (A=4 over flat(6), M=3, Is=4, FL=6) "
       "run once 2026-07-15, all OK")
  for s in range(0, 7):
    assert (sum(_sc_table("A", s).values())
            == count_labeled_flat_marked(s + 2)), s
  _log("A-table totals == closed flat marked counts (s <= 6)")
  assert count_labeled_selfcores(5) == 32122
  assert count_labeled_selfcores(6) == 5306624   # independent sweep value
  _log("self-core grammar over the CLOSED alphabet reproduces SC(5), SC(6)")

  # -- tree-of-towers grammar (the multi-root moments) -------------------------
  RT, MT = _tt_tables()
  for m in range(2, 5):
    Rb, Mb = _tt_brute_tables(m)
    for k2, tab in Rb.items():
      assert RT.get(k2) == tab, ("R", k2, RT.get(k2), tab)
    for k2, tab in Mb.items():
      assert MT.get(k2) == tab, ("M", k2, MT.get(k2), tab)
  _log("multi-marked level tables == independent Python re-enumeration "
       "(m <= 4; the constants were swept in C over all levels m <= 6)")
  from itertools import combinations as _combs
  lc_tested = 0
  for n in range(3, 5):
    for mask in _iter_masks(n):
      rows = _rows(mask, n)
      if len(_mask_sccs(rows, n)) != 1: continue
      if not _mask_reducible(mask, n, 0): continue
      simple = [rows[v] & ~(1 << v) for v in range(n)]
      for msz in (1, 2, 3):
        if msz > n - 1: continue
        for mk in _combs(range(1, n), msz):
          marked = 0
          for x in mk: marked |= 1 << x
          truth = all(_mask_reducible(mask, n, x) for x in mk)
          pred = _tt_level_conj(simple, n, (1 << n) - 1, 0, marked, None)
          assert pred == truth, (n, mk, truth)
          lc_tested += 1
  _log("LEVEL-CONJUNCTION theorem: block-tree predicate == joint mark "
       "validity on all %d marked 0-valid instances (n <= 4; "
       "n = 5 with 1,679,622 instances verified once 2026-07-15)"
       % lc_tested)
  assert flat_valid_header_distribution(5) == [0, 6104, 8580, 5036, 2057]
  for k2 in (6, 7):
    fn = flat_valid_header_distribution(k2)
    assert fn[0] == 0 and sum(fn) == count_labeled_flat_strong(k2)
    assert (sum(j * fn[j] for j in range(k2)) ==
            (k2 - 1) * count_labeled_flat_marked(k2))
  _log("flat valid-set distributions: FN(5) == C-sweep values; FN(6), FN(7) "
       "mass == FS and first moment == (k-1)*FL (closed grammar)")
  for n in range(2, 7):
    assert count_labeled_s_cores(n, 2) == count_labeled_selfcores(n), n
  _log("tree-of-towers grammar at s = 2 == self-core chain grammar (n <= 6)")
  for s in (3, 4):
    for n in range(s, 5):
      p = s - 1
      marked = (1 << (p + 1)) - 2
      ref = 0
      for mask in _iter_masks(n):
        rows = _rows(mask, n)
        if len(_mask_sccs(rows, n)) != 1: continue
        if not all(_mask_reducible(mask, n, x) for x in range(p + 1)):
          continue
        if core_collapse(mask, n, 0, marked)[1] == n: ref += 1
      assert count_labeled_s_cores(n, s) == ref, (n, s, ref)
  _log("tree-of-towers grammar == mask enumeration (s = 3, 4; n <= 4)")
  for n in (4, 5, 6):
    assert (count_labeled_s_cores(n, n) ==
            count_all_valid_flat_composition(n)), n
  _log("fully marked diagonal SC_n(n) == V_all(n) (SESE species "
       "composition; disjoint theorem chains, n <= 6)")
  dist6 = valid_header_distribution(6)
  for s in (3, 4, 5):
    ref = reducible_from_fixed_root_set(6, s, dist6)
    assert count_labeled_strong_s_valid(6, s) == ref, (s, ref)
  _log("R_s(6) via core-reduction fibers over s-cores == swept "
       "valid-header distribution moments (s = 3, 4, 5)")
  if _SC_DEGS6_S:
    assert (count_labeled_strong_s_valid(7, 2) ==
            _count_labeled_strong_two_valid_fibers(7))
    assert (count_labeled_strong_s_valid(7, 6) ==
            count_labeled_s_cores(7, 6))         # one free vertex: all cores
    dist7 = valid_header_distribution(7)         # asserts N_1 = 0 internally
    assert dist7[7] == count_all_valid_flat_composition(7)
    _log("R_s(7) assembly: R_2 matches the chain grammar, R_6 is pure "
         "cores, N_1(7) = 0 and N_7(7) = V_all(7) in the inverted "
         "distribution; V_some(7) = %d" % sum(dist7[1:]))

  # -- focus-forest grammar (multi-marked flat counts CLOSED) ------------------
  for (c2, ff2, eb2, rf2) in ((0, 2, 0, 0), (1, 1, 1, 0), (1, 2, 1, 1),
                              (2, 1, 3, 0), (2, 0, 2, 0)):
    assert _ff_asm(c2, ff2, eb2, rf2) == _ff_asm_brute(c2, ff2, eb2, rf2), \
        (c2, ff2, eb2, rf2)
  _log("focus-forest level assemblies: shipped tables == definitional "
       "enumeration (spot configs)")
  for k2 in range(2, 6):
    for p2 in range(1, k2):
      assert (count_labeled_flat_p_marked_closed(k2, p2) ==
              count_labeled_flat_p_marked(k2, p2)), (k2, p2)
  assert count_labeled_flat_p_marked_closed(6, 1) == \
      count_labeled_flat_marked(6)
  _log("FOCUS-ORBIT closure: closed FL_p == brute (k <= 5, all p) and == "
       "the chain master grammar at p = 1 (k = 6); the k = 7 sweep "
       "constants and FN(6), FN(7) were reproduced key-exactly 2026-07-15")
  for (m2, J2, s2) in ((2, 1, 0), (3, 1, 1), (4, 2, 0), (4, 0, 3)):
    assert _ff_R_table(m2, J2, s2) == RT[(m2, J2, s2)], (m2, J2, s2)
    if (m2, J2, s2) in MT:
      assert _ff_M_table(m2, J2, s2) == MT[(m2, J2, s2)], (m2, J2, s2)
  _log("closed focus-forest level tables == swept _TT_TABLES_RAW (spot "
       "configs in-suite; ALL 75 configurations verified key-by-key "
       "2026-07-15)")

  # The production degree recurrence retains target slots only up to their
  # permutation orbit.  Check both orbit-table projections against the
  # historical ordered interfaces, and independently check that the child
  # allocator is insensitive to target-slot order.
  for m2, J2, s2 in ((4, 2, 0), (5, 2, 1), (5, 3, 0)):
    rr = {}
    for (tg, fm), v in _ffd_R_table(m2, J2, s2).items():
      kk = (tuple(sorted(tg)), fm)
      rr[kk] = rr.get(kk, 0) + v
    assert rr == _ffd_R_orbit_table(m2, J2, s2), (m2, J2, s2, "R")
    mm = {}
    for (qh, tg, fm), v in _ffd_M_table(m2, J2, s2).items():
      kk = (qh, tuple(sorted(tg)), fm)
      mm[kk] = mm.get(kk, 0) + v
    assert mm == _ffd_M_orbit_table(m2, J2, s2), (m2, J2, s2, "M")
  tg0 = ((0, 0), (1, 0), (2, 1))
  child0 = _ttd_children(6, 3, 3, 1, 3, tg0)
  from itertools import permutations as _permutations
  assert all(_ttd_children(6, 3, 3, 1, 3, tg) == child0
             for tg in set(_permutations(tg0)))
  _log("target-slot orbit quotient == aggregation of the ordered refined "
       "tables, and child allocation is permutation-invariant (spot grids)")
  import hashlib as _hashlib
  wd_ref = _ttd_W(7, 3, 0, 1)
  assert (_hashlib.sha256(repr(sorted(wd_ref.items())).encode("ascii"))
          .hexdigest() ==
          "d624a93690a2dddeb9be9442755168bdc404527a61a367f77195d261401e4216")
  _log("child-option precontraction preserves the complete 741-state "
       "Wd(7,3,0,1) reference table (exact historical SHA-256 digest)")
  from itertools import product as _degree_product
  for degs in ((), (1,), (1, 1), (1, 2), (2, 2, 3)):
    for v in range(4):
      for jmin in (0, 1):
        ref = {}
        choices = range(jmin, v + 1)
        for incs in _degree_product(choices, repeat=len(degs)):
          lifted = tuple(sorted(d + j for d, j in zip(degs, incs)))
          w = math.prod(comb(v, j) for j in incs)
          ref[lifted] = ref.get(lifted, 0) + w
        assert _ttd_degree_lift(degs, v, jmin) == ref, (degs, v, jmin)
  _log("degree-multiset lift convolution == direct per-vertex Cartesian "
       "expansion on the complete small regression grid")

  # -- layered assembly DP + degree-refined grammar (n = 8 BY THEOREM) --------
  # Independent expansion of the tiny signed factors guards the polynomial
  # cone-regime quotient used by the production DP.
  from itertools import product as _product
  regime_cells = (((1, 0, 0, 1), (1, 0, 1, 1)),
                  ((1, 0, 0, 1), (1, 0, 1, 1), (0, 0, 0, -1)),
                  ((1, 0, 0, 1), (1, 0, 1, 1),
                   (0, 1, 0, -1), (0, 1, 1, -1)))
  for nr0 in range(4):
    for nr1 in range(4):
      for nr2 in range(4):
        factors = ([regime_cells[0]] * nr0 + [regime_cells[1]] * nr1
                   + [regime_cells[2]] * nr2)
        brute = {}
        for choice in _product(*factors):
          u = sum(x[0] for x in choice)
          p = sum(x[1] for x in choice)
          d = sum(x[2] for x in choice)
          w = math.prod(x[3] for x in choice)
          brute[(u, p, d)] = brute.get((u, p, d), 0) + w
        brute = {k3: v3 for k3, v3 in brute.items() if v3}
        got = {(u, p, d): w for u, p, d, w in
               _ffdp_cone_regimes(nr0, nr1, nr2)}
        assert got == brute, (nr0, nr1, nr2)
  _log("signed cone-regime convolution == direct Cartesian expansion "
       "(all class counts <= 3)")
  for (c2, ff2, eb2, rf2) in ((0, 3, 0, 0), (1, 2, 1, 1), (2, 1, 3, 0)):
    got = {k3: v3 for k3, v3 in _ffdp_solve(c2, ff2, eb2, rf2).items()
           if v3}
    assert got == _ff_asm_brute(c2, ff2, eb2, rf2), (c2, ff2, eb2, rf2)
    legacy = {}
    portals = ~eb2 & ((1 << c2) - 1)
    for (ex3, tg3), cell3 in _FFDP(c2, ff2, rf2).buckets().items():
      if portals & ~tg3: continue
      for (d3, ri3, rd3, _ms3), v3 in cell3.items():
        kk3 = (d3, ex3, ri3, rd3)
        legacy[kk3] = legacy.get(kk3, 0) + v3
    assert got == {k3: v3 for k3, v3 in legacy.items() if v3}, \
        (c2, ff2, eb2, rf2, "tree-orbit vs legacy")
    marg = {}
    for (d3, em3, ri3, rd3, ms3), v3 in _ffdp_solve(
        c2, ff2, eb2, rf2, refined=True).items():
      marg[(d3, em3, ri3, rd3)] = marg.get((d3, em3, ri3, rd3), 0) + v3
    assert {k3: v3 for k3, v3 in marg.items() if v3} == got
  _log("rooted-tree orbit DP == legacy focus-map buckets == definitional "
       "enumeration and the refined "
       "DP marginalizes to it (spot configs in-suite; all 367 "
       "brute-feasible shipped configurations and 71 refined widths <= 4 "
       "verified key-by-key 2026-07-15; width-7 tables validated by the "
       "n = 8 anchors)")
  for (c2, s2) in ((3, 2), (4, 2), (4, 3), (5, 2)):
    assert count_labeled_s_core_degrees(c2, s2) == \
        dict(_s_core_degrees(c2, s2)), (c2, s2)
  _log("degree-refined tree-of-towers: closed inflatable-degree "
       "multisets == mask enumeration (spot sizes in-suite; every size "
       "<= 5 table and all five swept size-6 tables reproduced "
       "key-by-key 2026-07-15)")
  for c2 in range(3, 7):
    for s2 in range(2, c2 + 1):
      degtab = count_labeled_s_core_degrees(c2, s2)
      for e2 in range(4):
        old = sum(cnt * core_fiber(list(degs), e2)
                  for degs, cnt in degtab.items())
        assert count_labeled_s_core_fiber(c2, s2, e2) == old, \
            (c2, s2, e2)
        if e2 == 1:
          assert count_labeled_s_core_fiber1(c2, s2) == old, (c2, s2)
          assert count_labeled_s_core_fiber1_quotient(c2, s2) == old, \
              (c2, s2, "complete one-label quotient")
  _log("truncated fiber-polynomial sufficient statistic == complete "
       "degree-multiset fiber sum (extras 0..3, all 14 strata through "
       "core order 6); the complete one-label quotient also eliminates "
       "all open-degree multisets")
  for c2 in range(3, 7):
    for s2 in range(2, c2 + 1):
      for sigma2, J2, sing2 in _ttd_fiber1q_top_tasks(c2, s2):
        m2 = 1 + sigma2 + sing2 + J2
        whole = _ttd_fiber1q_top_stratum(c2, s2, sigma2, J2, sing2)
        parts = sum(_ttd_fiber1q_top_stratum_c(
            c2, s2, sigma2, J2, sing2, child_count2)
            for child_count2 in range(m2))
        assert parts == whole, (c2, s2, sigma2, J2, sing2)
        signature_numerator = 0
        for child_count2 in range(m2):
          nsig2 = _ttd_fiber1q_top_signature_count(
              c2, s2, sigma2, J2, sing2, child_count2)
          signature_numerator += sum(
              _ttd_fiber1q_top_stratum_c_signature(
                  c2, s2, sigma2, J2, sing2, child_count2, ix2,
                  bounded=False)
              for ix2 in range(nsig2))
        assert signature_numerator == math.factorial(J2) * whole, \
            (c2, s2, sigma2, J2, sing2, signature_numerator, whole)
  _log("one-label top strata == sum of independently checkpointable "
       "root-child-count strata == the rational sum of root-signature "
       "numerators (all cases through core order 6)")
  for k2 in range(5):
    for ch2 in range(k2 + 1):
      for har2 in range(2):
        ordinary2 = k2 - ch2 - har2
        if ordinary2 < 0:
          continue
        fused2 = _ff_levelG_optional(k2, ch2, har2)
        fusedq2 = _ffd_levelG_f1q_optional(k2, ch2, har2)
        for p2 in range(ordinary2 + 1):
          choose2 = comb(ordinary2, p2)
          fixed2 = _ff_levelG(k2, p2, ch2, har2)
          fixedq2 = _ffd_levelG_f1q(k2, p2, ch2, har2)
          for key2 in set(fused2) | set(fixed2):
            poly2 = fused2.get(key2, ())
            got2 = poly2[p2] if p2 < len(poly2) else 0
            assert got2 == choose2 * fixed2.get(key2, 0)
          for key2 in set(fusedq2) | set(fixedq2):
            poly2 = fusedq2.get(key2, ())
            got2 = poly2[p2] if p2 < len(poly2) else 0
            assert got2 == choose2 * fixedq2.get(key2, 0)
  for c2 in range(2, 7):
    rootpoly2 = count_labeled_core_fiber1_optional(c2)
    signed2 = 0
    modular_evaluations2 = {}
    modulus2 = 536870909
    for p2 in range(1, c2):
      fixed2 = count_labeled_s_core_fiber1_quotient(c2, p2 + 1)
      got2 = rootpoly2[p2] if p2 < len(rootpoly2) else 0
      assert got2 == comb(c2 - 1, p2) * fixed2, (c2, p2)
      signed2 += (-1) ** p2 * comb(c2, p2 + 1) * fixed2
    assert count_labeled_core_fiber1_optional_signed(c2) == signed2, c2
    for node2 in _ttd_fiber1_optional_eval_nodes(c2 - 1):
      exact_eval2 = sum(coef2 * node2 ** degree2
                        for degree2, coef2 in enumerate(rootpoly2))
      modular_evaluations2[node2] = \
          count_labeled_core_fiber1_optional_eval(
              c2, node2, mod=modulus2)
      assert modular_evaluations2[node2] == exact_eval2 % modulus2, \
          (c2, node2, "modular optional evaluation")
    assert count_labeled_core_fiber1_optional_signed_eval_mod(
        c2, modulus2, evaluations=modular_evaluations2) == \
        signed2 % modulus2, (c2, "modular signed contraction")
  for c2 in range(2, 6):
    for e2 in range(3):
      rootpoly2 = count_labeled_core_fiber_optional(c2, e2)
      values2 = {}
      modvalues2 = {}
      for node2 in _ttd_fiber1_optional_eval_nodes(c2 - 1):
        want2 = sum(coef2 * node2 ** degree2
                    for degree2, coef2 in enumerate(rootpoly2))
        values2[node2] = count_labeled_core_fiber_optional_eval(
            c2, e2, node2)
        modvalues2[node2] = count_labeled_core_fiber_optional_eval(
            c2, e2, node2, modulus2)
        assert values2[node2] == want2, \
            (c2, e2, node2, "bivariate mark scalar")
        assert modvalues2[node2] == want2 % modulus2, \
            (c2, e2, node2, "bivariate mark scalar mod")
      signed2 = count_labeled_core_fiber_optional_signed(c2, e2)
      assert count_labeled_core_fiber_optional_signed_eval(
          c2, e2, evaluations=values2) == signed2
      assert count_labeled_core_fiber_optional_signed_eval(
          c2, e2, modulus2, modvalues2) == signed2 % modulus2
  _log("fused optional-mark focus, tower, root, and signed one-label "
       "statistics, including finite-field and bivariate mark-scalar "
       "evaluations, "
       "== binomial transforms of the fixed-mark grammar "
       "(focus width <= 4, core order <= 6)")
  assert count_labeled_s_cores(8, 8) == count_all_valid_flat_composition(8)
  assert (count_labeled_flat_p_marked_closed(8, 1) ==
          count_labeled_flat_marked(8))
  fn8 = flat_valid_header_distribution(8)
  assert fn8[0] == 0 and all(x >= 0 for x in fn8)
  dist8 = valid_header_distribution(8)         # asserts N_1 = 0 internally
  assert dist8[8] == count_all_valid_flat_composition(8)
  _log("n = 8 BY THEOREM: FL_1(8) == the chain master grammar "
       "(804006388319), SC_8(8) == V_all(8) (disjoint chains), FN_0(8) "
       "= 0, and N_1(8) = 0 / N_8(8) = V_all(8) emerge in the fully "
       "closed distribution; V_some(8) = %d" % sum(dist8[1:]))

  if verbose: print("All graph_enum checks passed.")
  return _npass[0]

# ── OEIS proposals ───────────────────────────────────────────────────────────
# The sequence catalogue was checked against OEIS by term search on
# 2026-07-13/14.  Assigned entries are marked with ``oeis_id`` and
# ``oeis_status`` below; the remaining entries were absent at that search.
# No paper is required to submit to OEIS: a submission needs a precise
# NAME/definition, OFFSET, enough correct DATA terms, and ideally
# FORMULA/COMMENTS/PROG lines -- print_oeis_proposals() emits all of that.
#
# OEIS COMMENT-CONTRIBUTION SUGGESTIONS (edits to EXISTING entries, separate
# from the new-sequence proposals below; both are quick wins for priority):
#   * A052873: add the comment "a(n) is the number of strongly connected
#     digraphs on n+1 labeled nodes such that for every node h, every
#     strongly connected component of D - h receives exactly one edge from
#     outside.  Such digraphs are reducible flow graphs with respect to
#     every choice of root."  Support: the closed form Sum_k (n+1)^(k-1) *
#     n!/k! * binomial(n-1,k-1) for this count equals a(n) as a formula
#     identity (the two explicit formulas agree to order 22, verified in
#     verify_graph_enum), and the e.g.f. A(x) = exp(x*A(x)/(1-x*A(x)))
#     mirrors the decomposition: a pointed such digraph is a set of chains
#     of single-edge-attached regions, each region a node plus a recursive
#     structure.
#   * A351052: add the comment "a(n) is also the number of control-flow
#     graphs on n unlabeled nodes -- digraphs with a distinguished entry
#     node from which every node is reachable, self-loops disallowed but
#     edges into the entry allowed, counted up to entry-preserving
#     isomorphism -- via the bijection replacing each edge x -> entry by a
#     self-loop at x, which turns the entry into the in-degree-0 global
#     source."  (This is the loop-encoding bijection used throughout below.)
#   * Coincidences requiring NO contribution, documented here so nobody
#     submits a wrong identification: A102599 (matches unlabeled reducible
#     source-and-sink flow graphs only through n = 5; a(6) = 12717 vs our
#     10310), A109283 (matches unlabeled everywhere-reducible strong
#     digraphs only through n = 5; 735 vs our 812), A002773 (matches
#     unlabeled unique-entry-edge digraphs through n = 6; n = 7 untested).
# Already-in-OEIS relatives (do not resubmit; consider adding a CFG-motivation
# comment instead):
#   A351052  = count_nonisomorphic_cfgs(n)
#            = count_nonisomorphic_single_source(n, loops=True)  (proof:
#              bijection replacing each edge x->entry by a self-loop at x,
#              which turns the pointed entry into the in-degree-0 global
#              source)
#   A350360  = count_nonisomorphic_single_source(n)
#   A350794  = count_nonisomorphic_single_source(n, single_sink=True)
#   A350792  = n * count_labeled_single_source(n)
#   A350790  = n*(n-1) * count_labeled_single_source(n, single_sink=True),
#              n >= 2; also = 2n(n-1)*A003030(n-1) (Robinson Eqn 22)
#   A350415  = count_nonisomorphic_cfgs(n, dag=True)  [= single_source: on
#              DAGs the notions coincide]
#   A345258  = count_nonisomorphic_cfgs(n, single_sink=True, dag=True)
#   A003025  = n * count_labeled_cfgs(n, dag=True); |A134531| is the same
#              fixed-entry sequence with signs
#   A165950  = n*(n-1) * count_labeled_cfgs(n, single_sink=True, dag=True)

# PARI programs for the pointed cycle-index proposals, built on Andrew
# Howroyd's digraph library (the PARI link of A350794, which implements
# Robinson 1995: GraphCIData/DigraphWithLoopEdges, InvGgfCIData = exp(-S),
# -LogCIData = S, PointCIData, MulCIData, MulGgfCIData = the arc-insertion
# product X, UnlabeledOgf, EulerMTS, InitFinallyV).  Every program below was
# run against that library verbatim (gp 2.17.4) and reproduces our b-files
# digit-exactly to n = 8; the loops=False instance of PointedInitially
# reproduces A351052, confirming the loop-encoding bijection independently.
_PARI_POINTED_INIT = [
  "(PARI) \\\\ See PARI link in A350794 for program code.",
  "PointedInitially(graphs, yf=e->2)={my(E=InvGgfCIData(graphs, yf)); "
  "UnlabeledOgf(MulGgfCIData(graphs, MulCIData(PointCIData(-LogCIData(E)), "
  "E), yf))}"]
_PARI_POINTED_IF = [
  "(PARI) \\\\ Uses the library in the PARI link of A350794.",
  "Point2CIData(S)={vector(#S, i, my(v=S[i], xi=0); forpart(p=i-1, xi++; "
  "my(k=#select(t->t==1, Vec(p))); v[xi]*=k*(k-1)); v)}",
  "PointedInitFinally(graphs, a1, yf=e->2)={my(E=InvGgfCIData(graphs, yf), "
  "S=-LogCIData(E), Pt=PointCIData(S), PtE=MulCIData(Pt, E), "
  "big=MulGgfCIData(graphs, MulGgfCIData(PtE, PtE, yf), yf)); a1*x + "
  "UnlabeledOgf(Point2CIData(S)) - UnlabeledOgf(Pt)^2 + "
  "EulerMTS(UnlabeledOgf(S))*UnlabeledOgf(big)}"]
OEIS_PROPOSALS = [
  dict(
    key="labeled_cfgs",
    oeis_id="A396110", oeis_status="approved",
    fn=lambda n: count_labeled_cfgs(n),
    offset=1, nterms=13, bterms=50,
    name="Number of digraphs on n labeled nodes such that every node is "
         "reachable from node 1.",
    comments=[
      "Number of control-flow graphs (single-entry digraphs) on n labeled "
      "basic blocks, self-loops disallowed; multiply by 2^n to allow them.",
      "Equivalently, initially connected digraphs with a fixed source: "
      "Robinson's I~(n) intermediate in the derivation of A003030/A003028.",
      "A003028(n) counts the same objects with an unspecified source."],
    formula=["a(n) = 2^(n*(n-1)) - Sum_{k=1..n-1} "
             "binomial(n-1,k-1) * a(k) * 2^((n-k)*(n-1)); the sum is empty "
             "at n = 1, giving a(1) = 1."],
    xrefs="Cf. A003028, A003030, A350360, A351052 (unlabeled analog)."),
  dict(
    key="labeled_cfgs_single_sink",
    oeis_id="A396136", oeis_status="approved",
    fn=lambda n: count_labeled_cfgs(n, single_sink=True),
    offset=1, nterms=13, bterms=50,
    name="Number of digraphs on n labeled nodes such that every node is "
         "reachable from node 1 and node n is reachable from every node "
         "(node 1 = node n when n = 1).",
    comments=[
      "Single-entry single-exit control-flow graphs on n labeled basic "
      "blocks (self-loops disallowed; multiply by 2^n to allow them), the "
      "virtual-entry/virtual-exit form used for simultaneous dominator and "
      "postdominator maintenance.",
      "The acyclic analog with unspecified endpoints is A165950; here "
      "A165950(n) = n*(n-1)*(acyclic version of a(n)) for n >= 2."],
    formula=[
      "a(n) = A396110(n) - Sum_{k=2..n-1} binomial(n-2,k-2) * a(k) * "
      "L_k(n-k) for n >= 2, a(1) = 1, where A396110(n) is the fixed-source "
      "initially connected count and L_m(n) = 2^(n*(n+m-1)) - "
      "Sum_{k=0..n-1} binomial(n,k) * 2^((n-k)*(n-1)) * L_m(k) is "
      "Robinson's lambda (every one of n vertices connected to a set of m "
      "externals)."],
    xrefs="Cf. A165950, A345258, A350794, A396110."),
  dict(
    key="unlabeled_cfgs_loops",
    oeis_id="A396854", oeis_status="approved",
    fn=lambda n: count_nonisomorphic_cfgs(n, loops=True),
    offset=1, nterms=13, bterms=30,
    name="Number of digraphs on n unlabeled nodes with self-loops allowed "
         "and a distinguished node from which every node is reachable, "
         "counted up to isomorphism fixing the distinguished node.",
    comments=[
      "Control-flow graphs with self-loops (a basic block may jump to "
      "itself) up to entry-preserving isomorphism.",
      "Let r be the distinguished node. Then r reaches every node if and "
      "only if the strongly connected component containing r is the unique "
      "strongly connected component of indegree 0 in the condensation "
      "digraph. Thus this is the vertex-pointed analog of Robinson's "
      "construction for initially connected digraphs.",
      "The corresponding count with self-loops forbidden equals A351052. A "
      "bijection is obtained by replacing every arc v->r by a loop v->v. "
      "The inverse replaces every loop v->v by the arc v->r. In the "
      "resulting digraph, r is the uniquely recoverable indegree-0 global "
      "source."],
    formula=["The o.g.f. Sum_{n>=1} a(n)*x^n is obtained by the unlabeled "
             "specialization of D X (Point(S)*exp(-S)) in Robinson's "
             "cycle-index algebra for digraphs with loops. Here D and S are "
             "the cycle-index series for all digraphs and strongly connected "
             "digraphs, respectively; Point denotes vertex-pointing; and X "
             "is Robinson's special product."],
    prog=_PARI_POINTED_INIT + [
      "A396854seq(n)={Vec(PointedInitially(GraphCIData(n, "
      "DigraphWithLoopEdges)))}",
      "A396854seq(14)"],
    xrefs="Cf. A351052, A350360, A049387."),
  dict(
    key="unlabeled_cfgs_single_sink",
    oeis_id="A398207", oeis_status="approved",
    fn=lambda n: count_nonisomorphic_cfgs(n, single_sink=True),
    offset=1, nterms=13, bterms=30,
    name="Number of digraphs on n unlabeled nodes with distinguished nodes "
         "r and t (r = t if n = 1, else r != t) such that every node is "
         "reachable from r and t is reachable from every node, counted up "
         "to isomorphism fixing r and t.",
    comments=[
      "Single-entry single-exit control-flow graphs up to isomorphism "
      "preserving entry and exit; self-loops disallowed.",
      "The acyclic analog is A345258; the version with unpointed global "
      "source and sink is A350794."],
    formula=["DPt(S) - Pt(S)^2 + Euler(S)*(Pt(S)exp(-S) X Pt(S)exp(-S) X D) "
             "in Robinson's cycle-index algebra: his Eqn 20 (the "
             "initially-finally connected identity of A049531) with each "
             "endpoint factor S replaced by its vertex-pointed version "
             "(Pt = one marked fixed point, DPt = ordered pair of distinct "
             "marked fixed points); a(1) = 1 separately."],
    prog=_PARI_POINTED_IF + [
      "A398207seq(n)={Vec(PointedInitFinally(GraphCIData(n, DigraphEdges), "
      "1))}",
      "A398207seq(14)"],
    xrefs="Cf. A350794, A345258, A165950, A049531."),
  dict(
    key="unlabeled_cfgs_single_sink_loops",
    oeis_id="A398256", oeis_status="approved",
    fn=lambda n: count_nonisomorphic_cfgs(n, single_sink=True, loops=True),
    offset=1, nterms=13, bterms=30,
    name="Number of digraphs on n unlabeled nodes with self-loops allowed "
         "and distinguished nodes r and t (r = t if n = 1, else r != t) "
         "such that every node is reachable from r and t is reachable from "
         "every node, counted up to isomorphism fixing r and t.",
    comments=[
      "Single-entry single-exit control-flow graphs with self-loops (a "
      "basic block may jump to itself) up to isomorphism preserving entry "
      "and exit."],
    formula=["Same cycle-index formula as the loopless version, over "
             "digraphs with self-loop edges; a(1) = 2."],
    prog=_PARI_POINTED_IF + [
      "A398256seq(n)={Vec(PointedInitFinally(GraphCIData(n, "
      "DigraphWithLoopEdges), 2))}",
      "A398256seq(13)"],
    xrefs="Cf. A350794."),
  dict(
    key="unlabeled_single_source_sink_loops",
    oeis_id="A398257", oeis_status="approved",
    fn=lambda n: count_nonisomorphic_single_source(n, single_sink=True,
                                                   loops=True),
    offset=1, nterms=14, bterms=30,
    name="Number of unlabeled digraphs with n nodes containing a global "
         "source and a global sink, self-loops allowed.",
    comments=[
      "Self-loops on the source or sink are impossible (a loop gives "
      "nonzero in-/out-degree), so loops occur on the other n-2 nodes only.",
      "Loops-allowed analog of A350794, as A351052 is of A350360."],
    formula=["R. W. Robinson's Eqn 21 applied to digraphs with self-loop "
             "edges: "
             "x - x^2 + Euler(S)*(x*exp(-S) X x*exp(-S) X D)."],
    prog=[
      "(PARI) \\\\ See PARI link in A350794 for program code.",
      "A398257seq(n)={Vec(InitFinallyV(GraphCIData(n, "
      "DigraphWithLoopEdges)))}",
      "A398257seq(14)"],
    xrefs="Cf. A350794, A351052, A350796."),
  # -- the reducibility axis (A398465 family plus future candidates) ---------
  dict(
    key="labeled_reducible_cfgs",
    oeis_id="A398465", oeis_status="approved",
    fn=lambda n: count_labeled_reducible_cfgs(n),
    offset=1, nterms=14, bterms=30,
    name="Number of reducible flow graphs on n labeled nodes with entry "
         "node 1: digraphs in which every node is reachable from node 1 and "
         "every cycle has a unique entry node (Hecht-Ullman reducibility).",
    comments=[
      "Reducible control-flow graphs on n labeled basic blocks, self-loops "
      "disallowed; multiply by 2^n to allow them (T1 ignores self-loops).",
      "a(n) = 2^(n-1) times the global-source version (edges into the entry "
      "are always back edges, hence a free factor).",
      "Computed by an exact recurrence system over the unique decomposition "
      "of a reducible flow graph into its strongly connected components: "
      "each SCC is a single-entry region (a strongly connected reducible "
      "flow graph), cross edges enter region headers only, and the region "
      "recursion counts single-source cores weighted by their sink SCCs."],
    formula=["a(n) = Sum_{a=1..n} binomial(n-1,a-1) * W(a) * (reachable "
             "acyclic assemblies of reducible regions on the other n-a "
             "nodes), where W(m) is the strongly-connected rooted reducible "
             "count.",
             "a(n) = 2^(n-1)*s(n), where s(n) counts the same reducible "
             "flow graphs with node 1 constrained to have indegree zero."],
    prog_file="labeled_reducible_cfgs.py",
    prog=["(Python) reducible_labeled_system(14)[0] # See link for "
          "program code."],
    program_family="labeled_reducible",
    xrefs="Cf. A396110 (all labeled entry-pointed digraphs), A351052 "
          "(all unlabeled entry-pointed digraphs)."),
  dict(
    key="labeled_reducible_single_source",
    oeis_id="A394955", oeis_status="approved",
    fn=lambda n: count_labeled_reducible_single_source(n),
    offset=1, nterms=14, bterms=30,
    name="Number of reducible flow graphs on n labeled nodes whose entry "
         "node 1 is a global source (in-degree 0, reaches every node).",
    comments=[
      "The distinguished-entry version is 2^(n-1)*a(n) for n >= 2 (edges "
      "into the entry are free); self-loops multiply by 2^(n-1) (none on "
      "the source).",
      "Computed by the same SCC-region recurrence as A398465."],
    formula=["a(n) = A398465(n)/2^(n-1)."],
    prog=[
      "(Python) reducible_labeled_system(14)[1] # See Python link in "
      "A398465 for program code."],
    program_family="labeled_reducible", program_ref="A398465",
    xrefs="Cf. A398465, A350792 (all single-source digraphs)."),
  dict(
    key="labeled_reducible_strong",
    oeis_id="A397470", oeis_status="approved",
    fn=lambda n: count_labeled_reducible_strong(n),
    offset=1, nterms=14, bterms=30,
    name="Number of strongly connected digraphs on n labeled nodes that "
         "are reducible as a flow graph with entry node 1.",
    comments=[
      "The 'loop regions' of reducible flow graphs: every reducible flow "
      "graph decomposes uniquely into such regions (its SCCs) joined by an "
      "acyclic header-entering superstructure.",
      "a(n) = Sum over single-source reducible cores D on n nodes rooted at "
      "node 1 of Product_{sink SCCs s of D}(2^|s|-1) * 2^(n-1-Sum|s|): the "
      "back-edge sets into the root that make D strongly connected."],
    formula=["a(n) = Sum_D 2^(n-1-s(D)) * "
             "Product_{C in sinkSCC(D)} (2^|C|-1), where D ranges over "
             "single-source reducible digraphs on n labeled nodes rooted at "
             "node 1 and s(D) is the total number of vertices in the sink "
             "SCCs of D."],
    prog=[
      "(Python) reducible_labeled_system(14)[2] # See Python link in "
      "A398465 for program code."],
    program_family="labeled_reducible", program_ref="A398465",
    xrefs="Cf. A398465, A003030 (all strongly connected digraphs, "
          "unrooted)."),
  dict(
    key="labeled_reducible_cfgs_single_sink",
    oeis_id="A397655", oeis_status="approved",
    fn=lambda n: count_labeled_reducible_cfgs(n, single_sink=True),
    offset=1, nterms=14, bterms=30,
    name="Number of reducible flow graphs on n labeled nodes with entry "
         "node 1 and exit node n reachable from every node (node 1 = node "
         "n when n = 1).",
    comments=[
      "Reducible single-entry single-exit control-flow graphs; self-loops "
      "disallowed (multiply by 2^n to allow them).",
      "Exact recurrence: the SCC-decomposition system of the entry-only "
      "version A398465 extended by a second, mirrored "
      "exact-subset inclusion-exclusion for co-reachability -- the set of "
      "blocks that reach the exit receives no cross edges from the rest, "
      "so it factors off, and the rest is reachable from the combined "
      "vertex pool.",
      "The SCC-region decomposition for A398465, with a second "
      "inclusion-exclusion imposing co-reachability of the exit: the set "
      "of SCC regions that reach the exit has no incoming cross edge from "
      "its complement, and the complementary regions must be reachable "
      "from the root region together with that set."],
    formula=[],
    prog=[
      "(Python) reducible_labeled_system(14)[4] # See Python link in "
      "A398465 for program code."],
    program_family="labeled_reducible", program_ref="A398465",
    xrefs="Cf. A398465, A396136 (all such digraphs)."),
  dict(
    key="labeled_reducible_ss_single_sink",
    oeis_id="A397967", oeis_status="approved",
    fn=lambda n: count_labeled_reducible_single_source(n, single_sink=True),
    offset=1, nterms=15, bterms=30,
    name="Number of reducible flow graphs on n labeled nodes whose entry "
         "node 1 is a global source and node n is a global sink (node 1 = "
         "node n when n = 1).",
    comments=[
      "For n >= 2 the source and sink are singleton SCCs. The remaining "
      "vertices form an acyclic assembly of reducible single-entry SCC "
      "regions: cross-region edges enter region headers, every region is "
      "reachable from the source, and every region reaches the sink.",
      "Self-loops multiply by 2^(n-2) for n >= 2 (none on source or sink)."],
    formula=[
      "Put c(m) = m*A397470(m). Let B(0,0) = D(0,0) = 1 and "
      "B(v,0) = D(v,0) = 0 for v > 0. For v,k > 0, "
      "B(v,k) = Sum_{m=1..v-k+1} binomial(v-1,m-1)*c(m)*"
      "B(v-m,k-1), and D(v,k) = Sum_{q=1..k} (-1)^(q+1)*"
      "Sum_{w=q..v} binomial(v,w)*B(w,q)*2^(w*(k-q))*"
      "D(v-w,k-q). Thus D(v,k) counts acyclic assemblies of k reducible "
      "SCC regions on v labeled vertices.",
      "Let A(0,0,r) = 1 and A(v,0,r) = 0 for v > 0. For v,k > 0, "
      "A(v,k,r) = 2^(r*k)*D(v,k) - Sum_{j=0..k-1} Sum_{u=0..v} "
      "binomial(v,u)*A(u,j,r)*D(v-u,k-j)*2^((v-u)*j). This counts the "
      "assemblies in which every region is reachable from a pool of r "
      "external vertices.",
      "Define G(0,0) = 1. For v,k > 0, G(v,k) = 2^v*A(v,k,1) - "
      "Sum_{u=0..v-1} binomial(v,u)*Sum_{j=0..k} "
      "G(u,j)*A(v-u,k-j,1+u), with G(v,0) = 0 for v > 0. Here G(v,k) "
      "counts the assemblies in which every one of the v vertices also "
      "reaches a separate global sink.",
      "a(1) = a(2) = 1; for n >= 3, "
      "a(n) = 2*Sum_{k=1..n-2} G(n-2,k). The factor 2 chooses whether the "
      "direct source-to-sink edge is present."],
    prog=[
      "(Python) reducible_labeled_system(14)[5] # See Python link in "
      "A398465 for program code."],
    program_family="labeled_reducible", program_ref="A398465",
    xrefs="Cf. A398465, A350790 (all such digraphs, unpointed)."),
  dict(
    key="unlabeled_reducible_cfgs",
    oeis_id="A397968", oeis_status="approved",
    fn=lambda n: count_nonisomorphic_reducible_cfgs(n),
    offset=1, nterms=15, bterms=20,
    name="Number of reducible flow graphs on n unlabeled nodes: digraphs "
         "with a distinguished entry from which every node is reachable "
         "and in which every cycle has a unique entry node, counted up to "
         "isomorphism fixing the entry.",
    comments=[
      "Reducible control-flow graphs up to entry-preserving isomorphism, "
      "self-loops disallowed.",
      "Also the number of reducible single-source digraphs with self-loops "
      "allowed: the loop-encoding bijection of A351052 (replace each edge "
      "x -> entry by a self-loop at x) preserves reducibility, since edges "
      "into the entry are always back edges.",
      "Computed exactly by Burnside summation over the cycle types of the "
      "entry-fixing permutations: the number of reducible flow graphs "
      "invariant under a given permutation satisfies an equivariant version "
      "of the labeled SCC-decomposition recurrence, with blocks generalized "
      "to block orbits (an orbit's return map is a header-fixing "
      "automorphism of its block) and edge counts to invariant-edge-orbit "
      "counts; see _reducible_unlabeled in the linked program."],
    formula=[],
    xrefs="Cf. A351052 (all such digraphs)."),
  dict(
    key="unlabeled_reducible_cfgs_loops",
    oeis_id="A398796", oeis_status="approved",
    fn=lambda n: count_nonisomorphic_reducible_cfgs(n, loops=True),
    offset=1, nterms=14, bterms=20,
    name="Number of reducible flow graphs on n unlabeled nodes with "
         "self-loops allowed, counted up to isomorphism fixing the entry.",
    comments=[
      "Reducible control-flow graphs with self-loops (a basic block may "
      "jump to itself) up to entry-preserving isomorphism.",
      "Computed exactly by the equivariant Burnside recurrence (see "
      "_reducible_unlabeled in the linked program of A397968); a "
      "permutation with c cycles contributes an extra invariant "
      "self-loop factor 2^(c+1)."],
    formula=["The same Burnside sum and equivariant SCC-region recurrence as "
             "the loopless entry-pointed version, with an additional factor "
             "2^(c(mu)+1) for the invariant self-loops, where c(mu) is the "
             "number of cycles of the entry-fixing permutation."],
    xrefs="Cf. A397968 (loopless version), A351052."),
  dict(
    key="unlabeled_reducible_cfgs_single_sink",
    oeis_id="A398798", oeis_status="approved",
    fn=lambda n: count_nonisomorphic_reducible_cfgs(n, single_sink=True),
    offset=1, nterms=15, bterms=20,
    name="Number of reducible flow graphs on n unlabeled nodes with "
         "distinguished entry r and exit t reachable from every node "
         "(r = t if n = 1, else r != t), counted up to isomorphism fixing "
         "r and t.",
    comments=[
      "Reducible single-entry single-exit control-flow graphs up to "
      "entry- and exit-preserving isomorphism, self-loops disallowed.",
      "Computed exactly by the equivariant Burnside recurrence over the "
      "permutations fixing entry and exit (see _reducible_unlabeled in "
      "the linked program of A397968)."],
    formula=["a(n) = (1/(n-2)!) * Sum over cycle types mu of n-2 elements "
             "of permcount(mu) * F_R2(mu) for n >= 2, with a(1)=1, where "
             "F_R2 is the equivariant SCC-region recurrence augmented by "
             "the co-reachability inclusion-exclusion for the fixed exit."],
    xrefs="Cf. A397968 (entry-only version), A345258 (acyclic analog, "
          "necessarily all reducible)."),
  dict(
    key="unlabeled_reducible_cfgs_single_sink_loops",
    oeis_id="A399674", oeis_status="approved",
    fn=lambda n: count_nonisomorphic_reducible_cfgs(n, single_sink=True,
                                                    loops=True),
    offset=1, nterms=14, bterms=20,
    name="Number of reducible flow graphs on n unlabeled nodes with "
         "self-loops allowed and distinguished entry r and exit t (r = t "
         "if n = 1, else r != t), counted up to isomorphism fixing r and t.",
    comments=[
      "Computed exactly by the equivariant Burnside recurrence (see "
      "_reducible_unlabeled in the linked program of A397968)."],
    formula=["The same Burnside sum and equivariant entry-exit recurrence as "
             "the loopless version, with an additional factor 2^(c(mu)+2) "
             "for invariant self-loops at the two fixed endpoints and on "
             "the cycles of the remaining permutation; a(1)=2 separately."],
    xrefs="Cf. A397968 (entry-only loopless version), A350794."),
  dict(
    key="unlabeled_reducible_single_source",
    oeis_id="A399036", oeis_status="approved",
    fn=lambda n: count_nonisomorphic_reducible_single_source(n),
    offset=1, nterms=16, bterms=20,
    name="Number of unlabeled reducible flow graphs with n nodes whose "
         "entry is a global source (in-degree 0, reaches every node), "
         "self-loops disallowed.",
    comments=[
      "The global source is unique, so plain isomorphism suffices.",
      "The self-loops-allowed version equals the unlabeled reducible "
      "distinguished-entry count (loop-encoding bijection preserves "
      "reducibility).",
      "Computed exactly by the equivariant Burnside recurrence (see "
      "_reducible_unlabeled in the linked program of A397968)."],
    formula=["a(n) = (1/(n-1)!) * Sum over cycle types mu of n-1 elements "
             "of permcount(mu) * F_S(mu), where F_S is the equivariant "
             "SCC-region recurrence specialized to a fixed global source."],
    xrefs="Cf. A397968 (equivalent loopy single-source version), A350360 "
          "(all single-source digraphs)."),
  dict(
    key="unlabeled_reducible_strong",
    oeis_id="A399037", oeis_status="approved",
    fn=lambda n: count_nonisomorphic_reducible_strong(n),
    offset=1, nterms=15, bterms=20,
    name="Number of strongly connected digraphs on n unlabeled nodes with "
         "a distinguished node at which they are reducible as a flow "
         "graph, counted up to isomorphism fixing that node.",
    comments=[
      "The pointed loop regions of reducible flow graphs: every reducible "
      "flow graph decomposes uniquely into such regions (its strongly "
      "connected components pointed at their headers) joined by an acyclic "
      "header-entering superstructure.",
      "Equivalently: strongly connected digraphs D with a node h such that "
      "deleting the edges into h leaves a single-source flow graph rooted "
      "at h that is reducible.",
      "Computed exactly by the equivariant Burnside recurrence (see "
      "_reducible_unlabeled in the linked program of A397968)."],
    formula=["a(n) = (1/(n-1)!) * Sum over cycle types mu of n-1 elements "
             "of permcount(mu) * F_W(mu), where F_W is the equivariant "
             "strong-region recurrence for a fixed header."],
    xrefs="Cf. A397968 (assembled entry-pointed family), A035512 (all "
          "strongly connected unlabeled digraphs)."),
  dict(
    key="unlabeled_reducible_ss_single_sink",
    oeis_id="A399875", oeis_status="approved",
    fn=lambda n: count_nonisomorphic_reducible_single_source(
      n, single_sink=True),
    offset=1, nterms=16, bterms=20,
    name="Number of unlabeled reducible flow graphs with n nodes "
         "containing a global source and a global sink, self-loops "
         "disallowed.",
    comments=[
      "The first five terms coincide with A102599, which counts unrelated "
      "objects (connected oriented mating graphs), but the sequences "
      "differ from n = 6 on: a(6) = 10310 while A102599(6) = 12717.",
      "Computed exactly by the equivariant Burnside recurrence (see "
      "_reducible_unlabeled in the linked program of A397968)."],
    formula=["a(n) = (1/(n-2)!) * Sum over cycle types mu of n-2 elements "
             "of permcount(mu) * F_S2(mu) for n >= 2, with a(1)=1, where "
             "F_S2 is the equivariant single-source region recurrence with "
             "the co-reachability inclusion-exclusion for the fixed sink."],
    xrefs="Cf. A397968 (entry-pointed family), A350794 (all such "
          "digraphs), A102599."),
  dict(
    key="unlabeled_reducible_ss_single_sink_loops",
    oeis_id="A400122", oeis_status="approved",
    fn=lambda n: count_nonisomorphic_reducible_single_source(
      n, single_sink=True, loops=True),
    offset=1, nterms=15, bterms=20,
    name="Number of unlabeled reducible flow graphs with n nodes "
         "containing a global source and a global sink, self-loops "
         "allowed.",
    comments=[
      "Self-loops on the source or sink are impossible; loops occur on the "
      "other n-2 nodes only.",
      "Computed exactly by the equivariant Burnside recurrence (see "
      "_reducible_unlabeled in the linked program of A397968)."],
    formula=["The same Burnside sum and equivariant source-sink recurrence as "
             "the loopless version, with an additional factor 2^c(mu) for "
             "the invariant self-loops on the cycles of the n-2 non-endpoint "
             "vertices."],
    xrefs="Cf. A397968 (entry-pointed loopless family), A350794, A351052."),
  # -- election-based reducibility of general digraphs (no root, no
  # connectivity requirement; absent in the 2026-07 search, with the
  # (digraph, election) pair sequence since accepted as A397965) --------------
  dict(
    key="labeled_reducible_elections",
    oeis_id="A397965", oeis_status="approved",
    fn=lambda n: count_labeled_reducible_digraphs(n, "elections"),
    offset=1, nterms=14, bterms=30,
    name="Number of pairs (D, h) where D is a digraph on n labeled nodes "
         "and h elects one node in each source SCC of D (an SCC receiving "
         "no external edge) such that attaching a virtual root joined to "
         "the elected nodes yields a reducible flow graph.",
    comments=[
      "Reducibility of a digraph is not root-free: a strongly connected "
      "digraph can be reducible from one choice of entry and irreducible "
      "from another (smallest example on 3 nodes: edges 12, 13, 23, 32, "
      "21 -- reducible rooted at node 2 or 3, irreducible at node 1), so "
      "general digraphs are classified by ELECTIONS of source-SCC headers.",
      "Equivalently: every non-source SCC of D has a unique entry node and "
      "is reducible from it, and every source SCC is reducible from its "
      "elected node; elections of distinct source SCCs are independent.",
      "Exact recurrence: the (digraph, election) pairs are the acyclic "
      "header-entering assemblies of pointed reducible regions without "
      "the root-reachability requirement; i.e., Sum_k D(n,k) over the assembly "
      "table of the reducible flow graph recurrence.",
      "Digraphs reducible for SOME election number 1, 4, 60, 3008, 449440; "
      "for EVERY election 1, 4, 54, 1916, 155840 (n <= 5).  Those graph "
      "counts reduce exactly to the number of strong digraphs with at "
      "least one / with all valid headers; both kernels and the pair count "
      "are finite closed computations."],
    formula=["a(n) = Sum_{k=1..n} D(n,k), where D(n,k) counts acyclic "
             "assemblies of k pointed reducible SCC regions on n labeled "
             "vertices, with every cross-region edge entering the header "
             "of its target region."],
    prog=[
      "(Python) reducible_labeled_system(14)[3] # See Python link in "
      "A398465 for program code."],
    program_family="labeled_reducible", program_ref="A398465",
    xrefs="Cf. A398465 (rooted family), A053763 (all labeled digraphs)."),
  dict(
    key="labeled_reducible_digraphs_some",
    oeis_id="A399554", oeis_status="approved",
    oeis_draft_status="approved",
    fn=lambda n: count_labeled_election_exact(n, "some"),
    offset=1, nterms=14, bterms=16,
    name="Number of digraphs on n labeled nodes that are reducible for "
         "some election of source-SCC headers: some choice of one node per "
         "source SCC makes the virtual-rooted flow graph reducible.",
    comments=[
      "An election chooses one node in each source strongly connected "
      "component (one receiving no edge from outside). Join a new root "
      "to the chosen nodes to obtain a flow graph.",
      "For the election framework see A397965; the "
      "choices of distinct source SCCs are independent, so a digraph "
      "qualifies iff every non-source SCC has a unique entry and is "
      "reducible from it and every source SCC is reducible from at least "
      "one node.",
      "All DAGs qualify (any election works on an acyclic digraph).",
      "Each qualifying digraph is counted once, not once for each "
      "successful election. All digraphs here have no self-loops.",
      "In the formula, W(m)=A397470(m), V(m)=A401321(m) counts strongly connected "
      "digraphs on m labeled nodes reducible from at least one node, "
      "and DAG(k) is the set of acyclic digraphs on nodes 1,...,k. "
      "src(H) denotes its sources."],
    formula=["a(n) = Sum_{k=1..n} (1/k!) * "
             "Sum_{m_1+...+m_k=n; m_i>=1} multinomial(n;m_1,...,m_k) * "
             "Sum_{H in DAG(k)} Product_{i in src(H)} V(m_i) * "
             "Product_{i not in src(H)} (m_i*W(m_i)) * "
             "Product_{(i,j) in E(H)} (2^m_i-1)."],
    xrefs="Cf. A053763, A003024 (DAGs, all of which qualify), A397965, A397470, A401321."),
  dict(
    key="labeled_reducible_digraphs_every",
    oeis_id="A401522", oeis_status="approved",
    oeis_draft_status="approved",
    fn=lambda n: count_labeled_election_exact(n, "every"),
    offset=1, nterms=14, bterms=20,
    name="Number of digraphs on n labeled nodes that are reducible for "
         "every election of source-SCC headers: each choice of one node "
         "per source SCC makes the virtual-rooted flow graph reducible.",
    comments=[
      "An election chooses one node in each source strongly connected "
      "component (one receiving no edge from outside). Join a new root "
      "to the chosen nodes to obtain a flow graph.",
      "Differs from the some-election count first at n = 3, precisely by "
      "the strong digraphs reducible from some but not every node "
      "(smallest: edges 12, 13, 23, 32, 21, reducible from nodes 2 and 3 "
      "but not node 1).",
      "A digraph "
      "qualifies iff every non-source SCC is a single-entry region "
      "(weight m*W(m), W = A397470) and every source SCC is reducible from "
      "every node (weight V(m)=A400123(m)).",
      "Each qualifying digraph is counted once, not once for each "
      "election. All digraphs here have no self-loops. In the formula, "
      "DAG(k) is the set of acyclic digraphs on nodes 1,...,k, src(H) "
      "denotes its sources, W(m)=A397470(m), and V(m)=A400123(m)."],
    formula=["a(n) = Sum_{k=1..n} (1/k!) * "
             "Sum_{m_1+...+m_k=n; m_i>=1} multinomial(n;m_1,...,m_k) * "
             "Sum_{H in DAG(k)} Product_{i in src(H)} V(m_i) * "
             "Product_{i not in src(H)} m_i*W(m_i) * "
             "Product_{(i,j) in E(H)} (2^m_i-1)."],
    xrefs="Cf. A053763, A003024, A397965, A397470, A400123, A401321."),
  dict(
    key="unlabeled_reducible_digraphs_some",
    oeis_id="A399885", oeis_status="approved", oeis_draft_status="approved",
    fn=lambda n: count_nonisomorphic_by_burnside(n, "some"),
    offset=1, nterms=15, bterms=16,
    name="Number of digraphs on n unlabeled nodes, self-loops disallowed, "
         "that are reducible for some election of source-SCC headers.",
    comments=[
      "The unlabeled counterpart of A399554. An election chooses one node "
      "in each source strongly connected component (one receiving no edge "
      "from outside). Join a new root to these nodes to obtain a flow graph.",
      "A digraph qualifies if some election makes this flow graph reducible "
      "in the sense of Hecht and Ullman. Each qualifying digraph is counted "
      "once up to isomorphism, not once for each successful election.",
      "Equivalently, every source strongly connected component is reducible "
      "from at least one of its nodes, and every non-source component has "
      "one node receiving all its incoming edges from other components and "
      "is reducible when rooted at that node. All digraphs have no self-loops."],
    formula=["a(n) = (1/n!) * Sum_{sigma in S_n} F_some(sigma), where "
             "F_some(sigma) is the number of loopless digraphs fixed by "
             "sigma that admit at least one reducible election of their "
             "source-SCC headers."],
    xrefs="Cf. A000273 (all unlabeled digraphs), A399554 (labeled version), A397965 (graph/election pairs)."),
  dict(
    key="unlabeled_reducible_digraphs_every",
    oeis_id="A401994", oeis_status="approved", oeis_draft_status="approved",
    fn=lambda n: count_nonisomorphic_by_burnside(n, "every"),
    offset=1, nterms=16, bterms=17,
    name="Number of digraphs on n unlabeled nodes, self-loops disallowed, "
         "that are reducible for every election of source-SCC headers.",
    comments=[
      "The unlabeled counterpart of A401522. An election chooses one node "
      "from each source strongly connected component and joins a new root "
      "to all chosen nodes. Every such election must give a reducible flow "
      "graph. Each qualifying digraph is counted once up to isomorphism.",
      "Equivalently, every source strongly connected component is reducible "
      "from each of its nodes, and every non-source component has one node "
      "receiving all incoming edges from other components and is reducible "
      "when rooted at that node. All digraphs have no self-loops."],
    formula=["a(n) = (1/n!) * Sum_{sigma in S_n} F_every(sigma), where "
             "F_every(sigma) is the number of loopless digraphs fixed by "
             "sigma for which every election of source-SCC headers is "
             "reducible."],
    xrefs="Cf. A000273, A401522 (labeled version), A399885 (some election)."),
  dict(
    key="unlabeled_reducible_digraphs_some_loops",
    oeis_id="A401995", oeis_status="approved", oeis_draft_status="approved",
    fn=lambda n: count_nonisomorphic_by_burnside(n, "some_loops"),
    offset=1, nterms=14, bterms=16,
    name="Number of digraphs on n unlabeled nodes, self-loops allowed, "
         "that are reducible for some election of source-SCC headers.",
    comments=[
      "An election chooses one node in each source strongly connected "
      "component and adds a new root with edges to those chosen nodes. "
      "At least one such election must yield a reducible flow graph.",
      "Self-loops never affect reducibility (transformation T1 deletes "
      "them), so the labeled loopy count is 2^n times the simple one; the "
      "unlabeled counts are genuinely distinct (Burnside classes gain a "
      "factor 2^(number of cycles) for the fixed loop sets)."],
    formula=["a(n) = (1/n!) * Sum_{sigma in S_n} 2^c(sigma) * "
             "F_some(sigma), where c(sigma) is the number of cycles of "
             "sigma and F_some(sigma) counts loopless digraphs fixed by "
             "sigma that admit at least one reducible election of "
             "source-SCC headers."],
    xrefs="Cf. A000595 (all unlabeled loopy digraphs)."),
  dict(
    key="unlabeled_reducible_digraphs_every_loops",
    oeis_id="A402354", oeis_status="approved", oeis_draft_status="approved",
    oeis_draft_reviewer="Sean A. Irvine",
    fn=lambda n: count_nonisomorphic_by_burnside(n, "every_loops"),
    offset=1, nterms=15, bterms=17,
    name="Number of digraphs on n unlabeled nodes, self-loops allowed, "
         "that are reducible for every election of source-SCC headers.",
    comments=[
      "An election chooses one node in each source strongly connected "
      "component and adds a new root with edges to those chosen nodes. "
      "Every such election must yield a reducible flow graph.",
      "Self-loops never affect the election property (transformation T1 "
      "deletes them), so in the Burnside computation each conjugacy class gains a "
      "factor 2^(number of cycles) for the fixed loop sets. Each qualifying "
      "digraph, including its self-loops, is counted once up to isomorphism; "
      "the election itself is not distinguished."],
    formula=["a(n) = (1/n!) * Sum_{sigma in S_n} 2^c(sigma) * "
             "F_every(sigma), where c(sigma) is the number of cycles of "
             "sigma and F_every(sigma) counts loopless digraphs fixed by "
             "sigma for which every election of source-SCC headers is "
             "reducible."],
    xrefs="Cf. A000595."),
  # -- the strong kernel of the some/every counts ---------------------------
  dict(
    key="labeled_strong_some_valid_header",
    oeis_id="A401321", oeis_status="approved",
    oeis_draft_status="approved",
    fn=lambda n: count_labeled_strong_valid_headers(n, "some"),
    offset=1, nterms=14, bterms=16,
    name="Number of strongly connected digraphs on n labeled nodes that "
         "are reducible as a flow graph rooted at some node.",
    comments=[
      "A node h of a strong digraph D is a valid header when the flow "
      "graph (D, h) is reducible in the sense of Hecht and Ullman "
      "(iterated T1/T2 transformations collapse it to a point); a(n) "
      "counts labeled strong digraphs with at least one valid header.",
      "All digraphs here have no self-loops.",
      "For n >= 2, a strongly connected digraph cannot have exactly one valid header.",
      "Let N_j(n) count strongly connected digraphs on n labeled nodes with "
      "exactly j valid headers. R_s(n) = number of strong digraphs "
      "reducible from every node of a "
      "fixed s-subset (independent of the subset by symmetry) satisfies "
      "binomial(n,s)*R_s(n) = Sum_j binomial(j,s)*N_j(n); "
      "R_1(n) = A397470(n), R_n(n) = A400123(n), "
      "and Sum_j N_j(n) = A003030(n)."],
    formula=[
      "a(n) = Sum_{s=1..n} (-1)^(s+1) * binomial(n,s) * R_s(n) "
      "(inclusion-exclusion over root subsets), with R_s as in the "
      "comments.",
      "a(n) = A003030(n) - b(n), where b(n) counts strong digraphs "
      "reducible from no root.",
      "N_j(n) = Sum_{s>=j} (-1)^(s-j) * binomial(s,j) * binomial(n,s) * "
      "R_s(n) (binomial inversion); a(n) = Sum_{j>=1} N_j(n)."],
    xrefs="Cf. A003030 (all strong digraphs), A397470, A398465, A400123."),
  dict(
    key="labeled_strong_all_valid_headers",
    oeis_id="A400123", oeis_status="approved",
    oeis_draft_status="approved", oeis_draft_reviewer="Sean A. Irvine",
    fn=lambda n: count_all_valid_flat_composition(n),
    offset=1, nterms=17, bterms=20,
    name="Number of strongly connected digraphs on n labeled nodes that "
         "are reducible as a flow graph rooted at every node.",
    comments=[
      "The smallest strong digraph "
      "reducible from some but not every node has 3 nodes and 5 edges, "
      "and the smallest reducible from no node is the complete digraph "
      "on 3 nodes.",
      "Everywhere-reducibility has a local certificate (the SEM theorem): "
      "D qualifies iff for every node x, every strongly connected component "
      "of D - x receives edges from x targeting at most one of its nodes; "
      "such digraphs have at most 2(n-1) edges and are closed under edge "
      "reversal.",
      "The certificate forces every block of the region decomposition to be "
      "single-entry and single-exit, so the exponential generating function "
      "closes as a species composition: Sum_n a(n) x^(n-1)/(n-1)! = "
      "Flat(C(x)) where Flat is the flat-skeleton e.g.f. (see "
      "A400560) and C(x) = Sum_k C_k x^k/k! counts "
      "single-entry-single-exit all-valid blocks (see "
      "A400559).",
      "The block series is closed to all orders: C = x*Phi(C) where Phi is "
      "the e.g.f. of the flat-plus-one-return counts 1, 2, 19, 310, 7297, "
      "225666, ... (see A400124), which the return-attachment "
      "theorem expresses through the tree function tau = x*(2*exp(tau)-1)*"
      "(2*exp(tau)-1-tau) as Phi = F + tau*F*(2F-1)/(2F-1-2*tau*F), "
      "F = exp(tau).  Terms through n = 6 match edge-bounded exhaustive "
      "enumeration; a(7) = 32615491 is confirmed independently as C_6-"
      "affine with unit slope."],
    formula=[
      "Let tau(z) be the formal power series satisfying "
      "tau(z) = z*(2*exp(tau(z))-1)*(2*exp(tau(z))-1-tau(z)). "
      "Set F(z) = exp(tau(z)) and Phi(z) = F(z) + "
      "tau(z)*F(z)*(2*F(z)-1)/(2*F(z)-1-2*tau(z)*F(z)).",
      "Let C(x) be the formal power series satisfying C(x) = x*Phi(C(x)). "
      "Then Sum_{n>=1} a(n)*x^(n-1)/(n-1)! = F(C(x)), or equivalently "
      "a(n) = (n-1)!*[x^(n-1)]F(C(x))."],
    xrefs="Cf. A003030, A052873."),
  dict(
    key="sese_all_valid_blocks",
    oeis_id="A400559", oeis_status="approved",
    fn=lambda n: sese_block_counts_closed(n)[n],
    offset=1, nterms=16, bterms=20,
    name="Number of triples (B, g, e) with B a strongly connected digraph "
         "on n labeled nodes, g and e nodes of B, such that adding a new "
         "node r with edges e -> r and r -> g yields a digraph reducible "
         "as a flow graph rooted at every node.",
    comments=[
      "The single-entry-single-exit (SESE) blocks of everywhere-reducible "
      "strong digraphs: every block of the region decomposition of such a "
      "digraph is one of these, and the everywhere-reducible count is the "
      "plain species composition Flat(C(x)) of this sequence's e.g.f. "
      "C(x) into the flat skeleton (see A400123).",
      "The closed form below follows from C = x*Phi(C), where Phi is the "
      "flat-plus-one-return e.g.f. (A400124). It extends the sequence "
      "to all orders; its first six terms agree with independent "
      "edge-bounded enumeration."],
    formula=[
      "Let C(x) = Sum_{n>=1} a(n)*x^n/n!. Then C(x) = x*Phi(C(x)), "
      "where Phi(z) = exp(tau(z)) + tau(z)*exp(tau(z))*"
      "(2*exp(tau(z))-1)/(2*exp(tau(z))-1-2*tau(z)*exp(tau(z))) and "
      "tau(z) = z*(2*exp(tau(z))-1)*(2*exp(tau(z))-1-tau(z)).",
      "Thus a(n) = n!*[x^n] C(x)."],
    xrefs="Cf. A003030, A052873."),
  dict(
    key="flat_plus_one_return",
    oeis_id="A400124", oeis_status="approved",
    oeis_draft_status="approved", oeis_draft_reviewer="Michel Marcus",
    fn=lambda n: flat_return_closed(n)[n],
    # Public OEIS JSON checked 2026-11-04 confirms the corrected NAME,
    # OFFSET 0,2 and all three clarified formal-series FORMULA lines.
    offset=0, nterms=18, bterms=20,
    # The unique incoming edge is in the augmented graph D, not in A:
    # its parent may be h.  In particular n=0 consists of h <-> r.
    name="Number of triples (A, S, R), where A is an acyclic digraph on n "
         "labeled nodes and a distinguished node r, S and R are subsets "
         "of V(A), r has no out-edge in A and belongs to R, such that "
         "adding a new node h with edges h -> S and R -> h gives a "
         "strongly connected digraph D reducible as a flow graph from "
         "every node, r has exactly one in-edge in D, and D - r is "
         "strongly connected.",
    comments=[
      "The 'flat-plus-one-return' core: Phi(x) = Sum a(n) x^n/n! is the "
      "substitution kernel of the everywhere-reducible block series, "
      "C = x*Phi(C) (see sese_all_valid_blocks in the linked program of "
      "A400123), so this sequence closes the everywhere-reducible family "
      "to all orders.",
      "Return-attachment Theorem: r hangs either from h (always "
      "admissible, giving the flat_everywhere_reducible count F(n)) or "
      "from a node u of A, which is admissible iff every dominance cone "
      "on u's dominator chain has all its exits pointing straight back "
      "at h ('focus UP')."],
    formula=[
      "Let tau = tau(x) be the unique formal power series with tau(0) = 0 "
      "satisfying tau = x*(2*exp(tau)-1)*(2*exp(tau)-1-tau).",
      "E.g.f.: Phi(x) = Sum_{n>=0} a(n)*x^n/n! = exp(tau) + "
      "tau*exp(tau)*(2*exp(tau)-1)/(2*exp(tau)-1-2*tau*exp(tau)); "
      "thus a(n) = n!*[x^n] Phi(x).",
      "To expand through degree N, iterate the defining equation N times "
      "starting from tau = 0, truncating modulo x^(N+1). Then substitute "
      "in Phi; its denominator has constant term 1."],
    xrefs="Cf. A003030, A052873."),
  dict(
    key="unlabeled_strong_all_valid",
    oeis_id="A402355", oeis_status="approved", oeis_draft_status="approved",
    oeis_draft_reviewer="Sean A. Irvine",
    fn=lambda n: count_nonisomorphic_by_burnside(n, "all_valid"),
    offset=1, nterms=22, bterms=24,
    name="Number of strongly connected digraphs on n unlabeled nodes that "
         "are reducible as a flow graph rooted at every node.",
    comments=[
      "The unlabeled counterpart of A400123. All digraphs have no self-loops; "
      "no root is distinguished in the isomorphism classes.",
      "Equivalently, after deleting any node x, each remaining strongly "
      "connected component has at most one node receiving edges from "
      "outside that component in the original digraph. Such digraphs on "
      "n>=1 nodes have at most 2*(n-1) "
      "edges and are closed under simultaneous reversal of all edges.",
      "For 1 <= n <= 5, a(n) = A109283(n-1), giving the common prefix "
      "1, 1, 3, 15, 96. However, a(6) = 812 while A109283(5) = 735; "
      "no identity with that sequence is asserted."],
    formula=["a(n) = (1/n!) * Sum_{sigma in S_n} F(sigma), where "
             "S_n is the group of permutations of the n nodes and F(sigma) "
             "counts strongly connected loopless labeled digraphs fixed by "
             "sigma that satisfy the single-deletion condition in the comments."],
    xrefs="Cf. A109283 (prefix coincidence), A035512."),
  dict(
    key="flat_everywhere_reducible",
    oeis_id="A400560", oeis_status="approved",
    oeis_draft_status="approved", oeis_draft_reviewer="Jason Yuen",
    fn=lambda n: count_flat_all_valid(n),
    offset=1, nterms=17, bterms=20,
    name="Number of acyclic digraphs A on n labeled nodes together with "
         "node sets S and R such that adding a new node h with edges from "
         "h to every node of S and from every node of R to h yields a "
         "strongly connected digraph that is reducible as a flow graph "
         "rooted at every node.",
    comments=[
      "The 'flat core' of everywhere-reducible strong digraphs: "
      "equivalently a(n) is the number of pairs (D, h) with D strongly "
      "connected on n+1 nodes, reducible from every node, and D - h "
      "acyclic, divided by n+1.",
      "The exact recurrence follows from the flat master theorem: such a D is "
      "reducible from every node iff for every node x != h the edges "
      "from the dominance cone of x (its dominator-tree subtree) into "
      "the SCC of h in D - x target at most one vertex (machine-verified "
      "on all 10,285 such pairs with n <= 4, both directions).  The "
      "resulting grammar -- a dominator forest of cones, one focus "
      "target per cone, acyclic sibling foci, each cone entered directly "
      "or by at least two sibling foci, full reachability -- yields the "
      "recurrence below, with the striking collapse that the cone content "
      "g(k) equals 2*a(k-1).",
      "a(5) = 59081 was confirmed independently by edge-bounded "
      "exhaustive enumeration of the 354,486 rooted pairs at n+1 = 6.",
      "The digraphs flat at every root are exactly the directed "
      "Hamiltonian cycles."],
    formula=[
      "Set a(0) = 1, g(1) = 1 and g(k) = 2*a(k-1) for k >= 2. Let "
      "H(x) = Sum_{k>=1} k*g(k)*x^k/k!, and let T(z) be the formal "
      "power series satisfying T(z) = z*(2*exp(T(z))-1-T(z)). Then "
      "A(x) = Sum_{n>=0} a(n)*x^n/n! = exp(T(H(x))); hence "
      "a(n) = n!*[x^n] exp(T(H(x))).",
      "Equivalently, a(n) = Sum_{j=0..n} B(n,j)*W(j), where "
      "B(n,j) = n!*[x^n] H(x)^j/j! and "
      "W(j) = j!*[z^j] exp(T(z))."],
    xrefs="Cf. A003030, A052873."),
  dict(
    key="unlabeled_strong_uee",
    oeis_id="A402357", oeis_status="approved", oeis_draft_status="approved",
    oeis_draft_reviewer="Sean A. Irvine",
    fn=lambda n: count_nonisomorphic_by_burnside(n, "uee"),
    offset=1, nterms=28, bterms=50,
    name="Number of strongly connected digraphs on n unlabeled nodes such "
         "that for every node h, every strongly connected component of "
         "D - h receives exactly one edge from outside.",
    comments=[
      "All digraphs have no self-loops. The one-node graph qualifies "
      "vacuously. Isomorphisms do not distinguish a root.",
      "The unique-entry-edge condition implies reducibility rooted at "
      "every node. It requires exactly one incoming edge per component, "
      "not merely one target node for those edges.",
      "The prefix 1, 1, 2, 4, 9, 26 coincides with A002773 (simple "
      "matroids), but a(7) = 78 while A002773(7) = 101, so the agreement "
      "is coincidence."],
    formula=["Let A(0)=1, B=x*A and A=MSET(SEQ_{>=1}(B)). Then the ordinary "
             "generating function U(x)=Sum_{n>=1} a(n)x^n is "
             "CYC(B)-B*SEQ_{>=1}(B), by block-tree dissymmetry.  In "
             "ordinary series, SEQ_{>=1}(F)=F/(1-F), "
             "MSET(F)=exp(Sum_{k>=1}F(x^k)/k) and "
             "CYC(F)=Sum_{k>=1}phi(k)/k*log(1/(1-F(x^k))), "
             "where phi is Euler's totient function."],
    xrefs="Cf. A052873 (labeled version, shifted), A002773 (prefix "
          "coincidence)."),
  # -- the distribution frame around V_some: deficit, second moment, kernel --
  dict(
    key="labeled_strong_no_valid_header",
    oeis_id="A398815", oeis_status="approved",
    oeis_draft_status="approved",
    fn=lambda n: _strong_labeled(n)
                 - count_labeled_strong_valid_headers(n, "some"),
    offset=1, nterms=13, bterms=16,
    name="Number of strongly connected digraphs on n labeled nodes that "
         "are reducible as a flow graph rooted at no node.",
    comments=[
      "The everywhere-irreducible strong digraphs: the deficit "
      "a(n) = A003030(n) - A401321(n) between all strong digraphs and "
      "those reducible from at least one root "
      "(the at-least-one-valid-header count), i.e. N_0 in the valid-header "
      "distribution N_j of that entry.",
      "The smallest example is the complete digraph on 3 nodes (the "
      "unique one at n = 3); irreducibility from every root needs every "
      "root to see some multiple-entry strongly connected subgraph.",
      "All digraphs here have no self-loops."],
    formula=["a(n) = A003030(n) - A401321(n).",
             "a(n) = A003030(n) - Sum_{s=1..n} (-1)^(s+1) * binomial(n,s) "
             "* R_s(n), where R_s(n) counts strong digraphs reducible from "
             "every root in one fixed s-subset of the vertices."],
    xrefs="Cf. A003030 (all strong digraphs), A401321, A397470, A400123."),
  dict(
    key="labeled_strong_two_valid_headers",
    oeis_id="A401993", oeis_status="approved", oeis_draft_status="approved",
    # Protected inverse-T2: computed integer-mass states, no frontier seeds.
    fn=lambda n: count_labeled_strong_s_valid(n, 2),
    offset=2, nterms=13, bterms=15,
    name="Number of strongly connected digraphs on n labeled nodes that "
         "are reducible as a flow graph rooted at node 1 and also rooted "
         "at node 2.",
    comments=[
      "By label symmetry the count is the same for any fixed pair of "
      "roots: a(n) = R_2(n) = (1/binomial(n,2)) * Sum_j binomial(j,2) "
      "N_j(n), the second binomial moment of the valid-header "
      "distribution defined in A401321. R_1(n) = A397470(n) and R_n(n) = "
      "A400123(n); R_2 is "
      "the first genuinely two-rooted moment.",
      "The roots are the fixed nodes 1 and 2; other nodes may also be "
      "valid headers. This does not count graphs with exactly two valid "
      "headers or graphs with a freely elected pair of roots. All "
      "digraphs here have no self-loops."],
    formula=["a(n) = R_2(n) = (1/binomial(n,2)) * "
             "Sum_{j=2..n} binomial(j,2)*N_j(n), where N_j(n) is the "
             "number of strongly connected digraphs on n labeled nodes "
             "with exactly j valid headers."],
    xrefs="Cf. A003030, A401321, A397470, A400123."),
  dict(
    key="labeled_reducible_selfcores",
    oeis_id="A399853", oeis_status="approved", oeis_draft_status="approved",
    oeis_draft_reviewer="Michel Marcus",
    fn=lambda n: count_labeled_selfcores(n),
    offset=2, nterms=14, bterms=14,
    # Michel Marcus included a(15) in DATA on draft A399853, 2026-11-04.
    # The 260-character target is guidance, not a reason to drop that term.
    oeis_data_min_terms=14,
    name="Number of strongly connected digraphs on n labeled nodes, "
         "reducible as a flow graph rooted at node 1 and also rooted at "
         "node 2, in which every proper region block "
         "of the decomposition rooted at node 1 avoiding node 2 is a single "
         "node.",
    comments=[
      "These self-cores are the kernels obtained by collapsing each "
      "region block that avoids node 2 to its entry. The roots are the "
      "fixed nodes 1 and 2, not an elected pair.",
      "The region decomposition rooted at node 1 is recursive: delete "
      "the entry, take the strongly connected components, and recurse "
      "within each non-singleton component from its unique entry. The "
      "whole graph is not a proper block. All digraphs here have no "
      "self-loops.",
      "In the formula, E ranges over subsets of {(i,j): 1<=i,j<=n, "
      "i!=j}, D_E is the corresponding digraph, B_1(D_E) is its set "
      "of proper region blocks rooted at node 1, and [P] is 1 when "
      "P holds and 0 otherwise. The summation is restricted to strongly "
      "connected D_E reducible from both nodes 1 and 2."],
    formula=["a(n) = Sum_{E: D_E strong and reducible from 1 and 2} "
             "Product_{B in B_1(D_E); 2 not in B} [|B|=1]."],
    xrefs="Cf. A003030, A003024 (labeled DAGs), A401321, A397470, A400123."),
  dict(
    key="labeled_flat_strong",
    oeis_id="A398335", oeis_status="approved",
    oeis_draft_status="approved",
    fn=lambda n: count_labeled_flat_strong(n),
    offset=1, nterms=14, bterms=20,
    name="Number of strongly connected digraphs on n labeled nodes that "
         "are acyclic after deleting node 1.",
    comments=[
      "All digraphs are loopless. Equivalently, choose an acyclic digraph "
      "A on nodes 2,...,n and subsets S and R of its nodes. Add node 1 "
      "and the edges 1 -> v for v in S and v -> 1 for v in R. The "
      "resulting digraph is strongly connected if and only if S contains "
      "every source of A and R contains every sink of A. A source has "
      "in-degree 0 and a sink has out-degree 0.",
      "Thus each A contributes 2^(n-1-sources(A)) * 2^(n-1-sinks(A)) "
      "choices. The empty A gives a(1) = 1. Node 1 is fixed, not "
      "chosen as an additional part of the structure."],
    formula=["a(n) = Sum_{DAGs A on n-1 labeled nodes} "
             "2^(n-1-sources(A)) * 2^(n-1-sinks(A)).",
             "a(n) = Sum_{k,l} T(n-1,k,l) * 2^(n-1-k) * 2^(n-1-l) with "
             "T the joint distribution of labeled DAGs by number of "
             "sources and sinks."],
    xrefs="Cf. A003024 (labeled DAGs), A003030 (strong digraphs), "
          "A350415."),
]

_PROGRAM_FAMILY_SPECS = {
  "labeled_reducible": {
    "anchor": "labeled_reducible_cfgs",
    "file": "labeled_reducible_cfgs.py",
    "dependencies": (),
    "calls": {
      "labeled_reducible_cfgs": "reducible_labeled_system(14)[0]",
      "labeled_reducible_single_source":
          "reducible_labeled_system(14)[1]",
      "labeled_reducible_strong": "reducible_labeled_system(14)[2]",
      "labeled_reducible_elections": "reducible_labeled_system(14)[3]",
      "labeled_reducible_cfgs_single_sink":
          "reducible_labeled_system(14)[4]",
      "labeled_reducible_ss_single_sink":
          "reducible_labeled_system(14)[5]",
    },
  },
  "unlabeled_reducible": {
    "anchor": "unlabeled_reducible_cfgs",
    "file": "unlabeled_reducible_cfgs.py",
    "dependencies": (),
    # Sixteen terms keep a fresh-interpreter PROG call practical; the
    # catalogue and b-files retain the independently verified deeper terms.
    "calls": {
      key: 'unlabeled_reducible_sequence("%s", 16)' % key
      for key in (
        "unlabeled_reducible_cfgs",
        "unlabeled_reducible_cfgs_loops",
        "unlabeled_reducible_cfgs_single_sink",
        "unlabeled_reducible_cfgs_single_sink_loops",
        "unlabeled_reducible_single_source",
        "unlabeled_reducible_strong",
        "unlabeled_reducible_ss_single_sink",
        "unlabeled_reducible_ss_single_sink_loops",
      )
    },
  },
  "everywhere_reducible": {
    "anchor": "labeled_strong_all_valid_headers",
    "file": "everywhere_reducible.py",
    "dependencies": (),
    "calls": {
      "labeled_strong_all_valid_headers":
          'everywhere_reducible_sequence("labeled_strong_all_valid_headers", 20)',
      "sese_all_valid_blocks":
          'everywhere_reducible_sequence("sese_all_valid_blocks", 20)',
      "flat_plus_one_return":
          'everywhere_reducible_sequence("flat_plus_one_return", 19)',
      "flat_everywhere_reducible":
          'everywhere_reducible_sequence("flat_everywhere_reducible", 20)',
      "labeled_flat_strong":
          'everywhere_reducible_sequence("labeled_flat_strong", 20)',
    },
  },
  "valid_header_elections": {
    "anchor": "labeled_strong_some_valid_header",
    "file": "valid_header_elections.py",
    "dependencies": ("labeled_reducible", "everywhere_reducible"),
    "calls": {
      "labeled_reducible_digraphs_some":
          'valid_header_sequence("labeled_reducible_digraphs_some", 16)',
      "labeled_reducible_digraphs_every":
          'valid_header_sequence("labeled_reducible_digraphs_every", 20)',
      "labeled_strong_some_valid_header":
          'valid_header_sequence("labeled_strong_some_valid_header", 16)',
      "labeled_strong_no_valid_header":
          'valid_header_sequence("labeled_strong_no_valid_header", 16)',
      "labeled_strong_two_valid_headers":
          'valid_header_sequence("labeled_strong_two_valid_headers", 16)',
      "labeled_reducible_selfcores":
          'valid_header_sequence("labeled_reducible_selfcores", 12)',
    },
  },
  "unlabeled_reducible_elections": {
    "anchor": "unlabeled_reducible_digraphs_some",
    "file": "unlabeled_reducible_elections.py",
    "dependencies": ("unlabeled_reducible", "everywhere_reducible",
                     "valid_header_elections"),
    "calls": {
      "unlabeled_reducible_digraphs_some":
          'unlabeled_election_sequence("unlabeled_reducible_digraphs_some", 16)',
      "unlabeled_reducible_digraphs_every":
          'unlabeled_election_sequence("unlabeled_reducible_digraphs_every", 17)',
      "unlabeled_reducible_digraphs_some_loops":
          'unlabeled_election_sequence("unlabeled_reducible_digraphs_some_loops", 16)',
      "unlabeled_reducible_digraphs_every_loops":
          'unlabeled_election_sequence("unlabeled_reducible_digraphs_every_loops", 17)',
      # The all-valid program now uses its exact block-species constructor;
      # the older permutation-class scan remains a low-order verifier.
      "unlabeled_strong_all_valid":
          'unlabeled_election_sequence("unlabeled_strong_all_valid", 24)',
      "unlabeled_strong_uee":
          'unlabeled_election_sequence("unlabeled_strong_uee", 30)',
    },
  },
}

_VALID_HEADER_SUBMISSION_BATCHES = (
  ("labeled_strong_no_valid_header", "labeled_reducible_digraphs_some",
   "labeled_reducible_digraphs_every"),
  ("labeled_strong_two_valid_headers", "labeled_reducible_selfcores"),
)

# Final six entries, in the author's submission order.
_FINAL_SUBMISSION_BATCHES = (
  ("labeled_strong_two_valid_headers", "unlabeled_reducible_digraphs_every",
   "unlabeled_reducible_digraphs_some_loops"),
  ("unlabeled_reducible_digraphs_every_loops", "unlabeled_strong_all_valid",
   "unlabeled_strong_uee"),
)

def _program_dependency_families(family):
  """List the complete dependency closure once, before each dependent file."""
  result, visiting = [], set()
  def visit(current):
    if current in visiting:
      raise ValueError("Cyclic OEIS program dependency: " + current)
    if current in result:
      return
    visiting.add(current)
    for dependency in _PROGRAM_FAMILY_SPECS[current]["dependencies"]:
      visit(dependency)
    visiting.remove(current)
    result.append(current)
  for dependency in _PROGRAM_FAMILY_SPECS[family]["dependencies"]:
    visit(dependency)
  return result


def _program_usage_lines(key, spec, anchor_id):
  """Give dependent Python programs an explicit local import recipe."""
  if spec["file"] in ("valid_header_elections.py", "unlabeled_reducible_elections.py"):
    family = spec["file"][:-3]
    count = len(_program_dependency_families(family)) + 1
    count_word = {3: "three", 5: "five"}.get(count, str(count))
    function = ("valid_header_sequence" if family == "valid_header_elections"
                else "unlabeled_election_sequence")
    return [
      "(Python)",
      "# Save the %s linked Python files in one directory using the filenames" % count_word,
      "# shown in their link captions, then run Python in that directory.",
      "from %s import %s" % (family, function),
      spec["calls"][key],
    ]
  return ["(Python) " + spec["calls"][key]
          + _program_reference_suffix(key, spec, anchor_id)]


def _configure_program_families():
  by_key = {p["key"]: p for p in OEIS_PROPOSALS}
  for family, spec in _PROGRAM_FAMILY_SPECS.items():
    anchor = by_key[spec["anchor"]]
    anchor_id = anchor.get("oeis_id")
    for key, call in spec["calls"].items():
      p = by_key[key]
      p["program_family"] = family
      p["program_anchor"] = spec["anchor"]
      p["prog_file"] = spec["file"]
      p["prog"] = _program_usage_lines(key, spec, anchor_id)

def _program_reference_suffix(key, spec, anchor_id):
  """Distinguish a live OEIS attachment from a not-yet-assigned anchor."""
  if key == spec["anchor"]:
    return (" # See link for program code." if anchor_id else
            " # Program attachment pending OEIS submission.")
  if anchor_id:
    return " # See Python link in %s for program code." % anchor_id
  return " # See Python link in A______ after anchor assignment."

_configure_program_families()

# Submission batch unlocked by acceptance of the unlabeled-family anchor
# A397968.  The dependent entries share its standalone program and therefore
# use short selector calls referring back to A397968 rather than duplicating
# the program link.  Keep only the members that remain unassigned, so accepted
# entries cannot accidentally be printed or written as new proposals.
OEIS_BATCH_A397968 = tuple(
  key for key in _PROGRAM_FAMILY_SPECS["unlabeled_reducible"]["calls"]
  if key != _PROGRAM_FAMILY_SPECS["unlabeled_reducible"]["anchor"]
  and not any(p["key"] == key and p.get("oeis_id")
              for p in OEIS_PROPOSALS))

_JOEIS_SOURCE_ROOT = (
  "https://github.com/archmageirvine/joeis/blob/master/src/irvine/oeis")
# Verified on upstream master after jOEIS PR #11 was merged (2026-11-18).
_JOEIS_IMPLEMENTED = frozenset("""
A394955 A396110 A396136 A396854 A397470 A397655 A397965 A397967
A397968 A398207 A398256 A398257 A398335 A398465 A398796 A398798
A398815 A399036 A399037 A399554 A399674 A399853 A399875 A399885
A400122 A400123 A400124 A400559 A400560 A401321 A401522 A401993
A401994 A401995 A402354 A402355 A402357
""".split())

def joeis_source_url(oeis_id):
  """Return the conventional jOEIS Java source URL for an A-number."""
  if (len(oeis_id) != 7 or not oeis_id.startswith("A")
      or not oeis_id[1:].isdigit()):
    raise ValueError("malformed OEIS id %r" % oeis_id)
  return "%s/a%s/%s.java" % (_JOEIS_SOURCE_ROOT, oeis_id[1:4], oeis_id)

def _configure_joeis_tracking():
  """Record the jOEIS master-branch implementation state of assigned IDs."""
  for p in OEIS_PROPOSALS:
    aid = p.get("oeis_id")
    if not aid:
      continue
    implemented = aid in _JOEIS_IMPLEMENTED
    p["joeis_status"] = ("implemented" if implemented
                         else "not_implemented")
    if implemented:
      p["joeis_url"] = joeis_source_url(aid)

_configure_joeis_tracking()

def oeis_catalogue_issues():
  """Return conservative OEIS metadata/program/formula audit failures."""
  issues = []
  keys = [p.get("key") for p in OEIS_PROPOSALS]
  if len(keys) != len(set(keys)):
    issues.append("duplicate catalogue key")

  expected_ids = {
    "labeled_strong_two_valid_headers":
      ("A401993", "approved", "implemented"),
    "unlabeled_reducible_digraphs_every":
      ("A401994", "approved", "implemented"),
    "unlabeled_reducible_digraphs_some_loops":
      ("A401995", "approved", "implemented"),
    "unlabeled_reducible_digraphs_every_loops":
      ("A402354", "approved", "implemented"),
    "unlabeled_strong_all_valid":
      ("A402355", "approved", "implemented"),
    "unlabeled_strong_uee":
      ("A402357", "approved", "implemented"),
    "unlabeled_reducible_digraphs_some":
      ("A399885", "approved", "implemented"),
    "labeled_reducible_selfcores":
      ("A399853", "approved", "implemented"),
    "labeled_strong_no_valid_header":
      ("A398815", "approved", "implemented"),
    "labeled_reducible_digraphs_some":
      ("A399554", "approved", "implemented"),
    "labeled_reducible_digraphs_every":
      ("A401522", "approved", "implemented"),
    "labeled_strong_some_valid_header":
      ("A401321", "approved", "implemented"),
    "labeled_reducible_single_source":
      ("A394955", "approved", "implemented"),
    "labeled_cfgs": ("A396110", "approved", "implemented"),
    "labeled_cfgs_single_sink":
      ("A396136", "approved", "implemented"),
    "unlabeled_cfgs_loops":
      ("A396854", "approved", "implemented"),
    "labeled_reducible_strong":
      ("A397470", "approved", "implemented"),
    "labeled_reducible_cfgs_single_sink":
      ("A397655", "approved", "implemented"),
    "labeled_reducible_elections":
      ("A397965", "approved", "implemented"),
    "labeled_reducible_ss_single_sink":
      ("A397967", "approved", "implemented"),
    "unlabeled_reducible_cfgs":
      ("A397968", "approved", "implemented"),
    "unlabeled_reducible_cfgs_loops":
      ("A398796", "approved", "implemented"),
    "unlabeled_reducible_cfgs_single_sink":
      ("A398798", "approved", "implemented"),
    "unlabeled_reducible_cfgs_single_sink_loops":
      ("A399674", "approved", "implemented"),
    "unlabeled_reducible_single_source":
      ("A399036", "approved", "implemented"),
    "unlabeled_reducible_strong":
      ("A399037", "approved", "implemented"),
    "unlabeled_reducible_ss_single_sink":
      ("A399875", "approved", "implemented"),
    "unlabeled_reducible_ss_single_sink_loops":
      ("A400122", "approved", "implemented"),
    "labeled_strong_all_valid_headers":
      ("A400123", "approved", "implemented"),
    "flat_plus_one_return":
      ("A400124", "approved", "implemented"),
    "sese_all_valid_blocks":
      ("A400559", "approved", "implemented"),
    "flat_everywhere_reducible":
      ("A400560", "approved", "implemented"),
    "labeled_flat_strong":
      ("A398335", "approved", "implemented"),
    "unlabeled_cfgs_single_sink":
      ("A398207", "approved", "implemented"),
    "unlabeled_cfgs_single_sink_loops":
      ("A398256", "approved", "implemented"),
    "unlabeled_single_source_sink_loops":
      ("A398257", "approved", "implemented"),
    "labeled_reducible_cfgs":
      ("A398465", "approved", "implemented"),
  }
  for p in OEIS_PROPOSALS:
    key = p["key"]
    for field in ("fn", "offset", "nterms", "bterms", "name", "comments", "formula",
                  "xrefs"):
      if field not in p:
        issues.append("%s missing %s" % (key, field))
    try:
      displayed, dataline = _oeis_data_terms(p)
      available = min(len(_oeis_cached_families()[key]["terms"]), p["bterms"])
    except (KeyError, OSError, ValueError) as exc:
      issues.append("%s cached DATA unavailable: %s" % (key, exc))
    else:
      if p.get("nterms") != len(displayed):
        issues.append("%s nterms %r != displayed %d" %
                      (key, p.get("nterms"), len(displayed)))
      if len(displayed) == available and len(dataline) < 240:
        issues.append("%s DATA window has only %d characters" %
                      (key, len(dataline)))
    if not p.get("formula") and p.get("oeis_status") != "approved":
      issues.append("%s has no mathematical FORMULA description" % key)
    if p.get("oeis_published_offset") is not None and key != "flat_plus_one_return":
      issues.append("%s has an unexpected OEIS offset exception" % key)
    if p.get("oeis_id"):
      aid = p["oeis_id"]
      if len(aid) != 7 or not aid.startswith("A") or not aid[1:].isdigit():
        issues.append("%s malformed OEIS id %r" % (key, aid))
      joeis_status = p.get("joeis_status")
      if joeis_status not in ("implemented", "not_implemented"):
        issues.append("%s has invalid jOEIS status %r" %
                      (key, joeis_status))
      expected_url = (joeis_source_url(aid)
                      if joeis_status == "implemented" else None)
      if p.get("joeis_url") != expected_url:
        issues.append("%s jOEIS URL %r != %r" %
                      (key, p.get("joeis_url"), expected_url))
    if key in expected_ids:
      got = (p.get("oeis_id"), p.get("oeis_status"),
             p.get("joeis_status"))
      if got != expected_ids[key]:
        issues.append("%s OEIS/jOEIS status %r != %r" %
                      (key, got, expected_ids[key]))

    # OEIS editors require mathematical content in FORMULA.  Implementation
    # identifiers and "see the program" belong in PROG, never here.
    formula_text = "\n".join(p.get("formula", ()))
    if any(token in formula_text for token in ("sum_{", "product_{")):
      issues.append("%s FORMULA uses lowercase sum/product; use Sum/Product" % key)
    lower = formula_text.lower()
    forbidden = ("linked program", "_reducible_labeled_system",
                 "initfinallyv", "see count_", "valid_header_distribution",
                 "count_labeled_")
    for marker in forbidden:
      if marker in lower:
        issues.append("%s FORMULA contains code marker %r" % (key, marker))
    for other_key in keys:
      if other_key and other_key in formula_text:
        issues.append("%s FORMULA contains catalogue key %r" %
                      (key, other_key))
    if p.get("oeis_status") in ("editing", "proposed"):
      if not oeis_program_text(key):
        issues.append("%s active draft has no copy-paste PROG" % key)

  import os
  import ast
  base = os.path.dirname(os.path.abspath(__file__))
  for p in OEIS_PROPOSALS[6:]:
    if not p.get("program_family"):
      issues.append("%s has no OEIS program family" % p["key"])
  for family, spec in _PROGRAM_FAMILY_SPECS.items():
    anchor = _proposal_by_key(spec["anchor"])
    if anchor.get("prog_file") != spec["file"]:
      issues.append("%s anchor does not register %s" %
                    (family, spec["file"]))
    if not os.path.exists(os.path.join(base, spec["file"])):
      issues.append("%s program file is missing" % spec["file"])
    anchor_id = anchor.get("oeis_id")
    for key, call in spec["calls"].items():
      p = _proposal_by_key(key)
      if p.get("program_family") != family:
        issues.append("%s has wrong program family" % key)
      if p.get("program_anchor") != spec["anchor"]:
        issues.append("%s has wrong program anchor" % key)
      if p.get("prog_file") != spec["file"]:
        issues.append("%s has wrong program file" % key)
      program = oeis_program_text(key).rstrip()
      if "print(" in program:
        issues.append("%s PROG uses print()" % key)
      expected_prog = "\n".join(_program_usage_lines(key, spec, anchor_id))
      if program != expected_prog:
        issues.append("%s PROG is %r, expected %r" %
                      (key, program, expected_prog))
  for filename in sorted({spec["file"]
                          for spec in _PROGRAM_FAMILY_SPECS.values()}):
    path = os.path.join(base, filename)
    if not os.path.exists(path):
      continue
    try:
      with open(path, encoding="utf-8") as program_file:
        tree = ast.parse(program_file.read(), filename=path)
    except (OSError, SyntaxError) as exc:
      issues.append("%s is not parseable: %s" % (filename, exc))
      continue
    for node in ast.walk(tree):
      if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
          and node.func.id == "print"):
        issues.append("%s contains print()" % filename)
      if isinstance(node, ast.Import):
        if any(alias.name == "core" or alias.name.endswith(".core")
               for alias in node.names):
          issues.append("%s imports core.py" % filename)
      if isinstance(node, ast.ImportFrom):
        module = node.module or ""
        if module == "core" or module.endswith(".core"):
          issues.append("%s imports core.py" % filename)
  for p in OEIS_PROPOSALS:
    references, _ = _proposal_refs(p)
    reference_keys = [_REFERENCE_SORT_KEYS[reference]
                      for reference in references]
    if reference_keys != sorted(reference_keys):
      issues.append("%s REFERENCE lines are not in author order" % p["key"])
  return issues

# Published references per proposal (OEIS REFERENCE lines; only where the
# work is genuinely relevant to the family).  _REF_* are the shared strings;
# _PROPOSAL_REFS maps proposal keys to reference lists, with family-wide
# defaults applied by _proposal_refs().
_REF_HU74 = ("M. S. Hecht and J. D. Ullman, Characterizations of reducible "
             "flow graphs, J. ACM 21 (1974), 367-375.")
_REF_HU72 = ("M. S. Hecht and J. D. Ullman, Flow graph reducibility, "
             "SIAM J. Comput. 1 (1972), 188-202.")
_REF_TAR74 = ("R. E. Tarjan, Testing flow graph reducibility, J. Comput. "
              "System Sci. 9 (1974), 355-365.")
_REF_ROB95 = ("R. W. Robinson, Counting digraphs with restrictions on the "
              "strong components, in T.-H. Ku (ed.), Combinatorics and "
              "Graph Theory '95, World Scientific, Singapore, 1995, "
              "pp. 343-354.")
_REF_HP73 = ("F. Harary and E. M. Palmer, Graphical Enumeration, Academic "
             "Press, NY, 1973.")
_REF_ASU = ("A. V. Aho, M. S. Lam, R. Sethi and J. D. Ullman, Compilers: "
            "Principles, Techniques, and Tools, 2nd ed., Addison-Wesley, "
            "2006, Section 9.7 (reducible flow graphs).")
_REFERENCE_SORT_KEYS = {
  _REF_ASU: ("Aho", 2006),
  _REF_HP73: ("Harary", 1973),
  _REF_HU72: ("Hecht", 1972),
  _REF_HU74: ("Hecht", 1974),
  _REF_ROB95: ("Robinson", 1995),
  _REF_TAR74: ("Tarjan", 1974),
}
_LINK_CODE = ("G. Morse, <a href=\"https://github.com/GregoryMorse/"
              "dyngraph/tree/main/rfg_enum\">Source code for Exact "
              "Enumeration of Reducible Flow Graphs and Root Elections"
              "</a>, 2026.")

def _program_file_link(family):
  filename = _PROGRAM_FAMILY_SPECS[family]["file"]
  if (family == "valid_header_elections" and _proposal_by_key(
      _PROGRAM_FAMILY_SPECS[family]["anchor"]).get("oeis_id") == "A401321"):
    return ('Gregory Morse, <a href="/A401321/a401321_1.py.txt">'
            'Python program (valid_header_elections.py)</a>, Oct 2026.')
  if (family == "unlabeled_reducible_elections" and _proposal_by_key(
      _PROGRAM_FAMILY_SPECS[family]["anchor"]).get("oeis_id") == "A399885"):
    return ('Gregory Morse, <a href="/A399885/a399885.py.txt">'
            'Python program (unlabeled_reducible_elections.py)</a>, Nov 2026.')
  label = family.replace("_", " ")
  return ("G. Morse, <a href=\"https://github.com/GregoryMorse/dyngraph/"
          "blob/main/rfg_enum/%s\">Python program for the %s family</a>, "
          "2026." % (filename, label))

# Accepted OEIS metadata can be edited or relocated independently of the
# catalogue's proposal-generation rules. Mirror those published fields here;
# unsubmitted proposals continue to use the generated bibliography and links.
_PUBLISHED_REFERENCE_OVERRIDES = {
  "A396110": (),
  "A396136": (),
  "A396854": (_REF_ROB95,),
  "A397965": (),
  "A398207": (_REF_ROB95,),
  "A398256": (_REF_ROB95,),
  "A398257": (_REF_ROB95,),
}
_PUBLISHED_LINK_OVERRIDES = {
  "A398465": (
    'Gregory Morse, <a href="/A398465/a398465.py.txt">Python Program</a>, Jul 2026.',
  ),
  "A397968": (
    'Gregory Morse, <a href="/A397968/a397968.py.txt">Python program</a>, Aug 2026.',
  ),
  "A397965": (
    'Matthew S. Hecht and Jeffrey D. Ullman, '
    '<a href="https://dl.acm.org/doi/pdf/10.1145/800152.804919">'
    'Flow graph reducibility</a>, SIAM J. Comput. 1 (1972), 188-202. '
    'Proc. 4th Ann. ACM Symp. Theory of Comput. '
    '<a href="https://doi.org/10.1145/800152.804919">(STOC \'72)</a>, 238-250.',
    'Matthew S. Hecht and Jeffrey D. Ullman, '
    '<a href="https://doi.org/10.1145/321832.32183">'
    'Characterizations of reducible flow graphs</a>, '
    'J. ACM 21(3) (1974), 367-375.',
    'R. W. Robinson, '
    '<a href="https://doi.org/10.1142/2822">'
    'Counting digraphs with restrictions on the strong components</a>, '
    "in T.-H. Ku (ed.), Combinatorics and Graph Theory '95, "
    'World Scientific, Singapore, 1995, pp. 343-354.',
    'Robert E. Tarjan, '
    '<a href="https://dl.acm.org/doi/pdf/10.1145/800125.804040">'
    'Testing flow graph reducibility</a>, '
    'J. Comput. System Sci. 9 (1974), 355-365. '
    'Proc. 5th Ann. ACM Symp. Theory of Comput. '
    '<a href="https://doi.org/10.1145/800125.804040">(STOC \'73)</a>, 96-107.',
  ),
}
_DRAFT_LINK_OVERRIDES = {
  "A400123": (
    'Gregory Morse, <a href="/A400123/a400123_1.py.txt">Python program</a>, Sep 2026.',
  ),
}

def _program_dependency_link(family):
  """Link to a live OEIS attachment, not an unshipped GitHub path."""
  anchor_id = _proposal_by_key(
    _PROGRAM_FAMILY_SPECS[family]["anchor"]).get("oeis_id")
  if anchor_id in _PUBLISHED_LINK_OVERRIDES:
    link = _PUBLISHED_LINK_OVERRIDES[anchor_id][0]
  elif anchor_id in _DRAFT_LINK_OVERRIDES:
    link = _DRAFT_LINK_OVERRIDES[anchor_id][0]
  else:
    link = _program_file_link(family)
  prefix, opening, rest = link.partition(">")
  _, closing, suffix = rest.partition("</a>")
  assert opening and closing, "Malformed program attachment link"
  return (prefix + ">Required Python module ("
          + _PROGRAM_FAMILY_SPECS[family]["file"] + ")</a>" + suffix)

def _proposal_refs(p):
  key = p["key"]
  refs, links = [], []
  reducible = ("reducible" in key or "valid_header" in key
               or "strong_uee" in key or "all_valid" in key
               or "one_return" in key)
  unlabeled = key.startswith("unlabeled")
  if reducible:
    #the defining notion and the T1/T2 test used by every oracle here
    refs += [_REF_HU72, _REF_HU74, _REF_TAR74]
    family = p.get("program_family")
    if family:
      spec = _PROGRAM_FAMILY_SPECS[family]
      anchor_id = _proposal_by_key(spec["anchor"]).get("oeis_id")
      if family in ("valid_header_elections", "unlabeled_reducible_elections") and anchor_id:
        # Every sibling entry must be runnable using its own complete LINKS,
        # without sending readers through another entry to find dependencies.
        links.extend(_program_dependency_link(dependency)
                     for dependency in _program_dependency_families(family))
        links.append(_program_file_link(family))
      elif key == spec["anchor"] and anchor_id:
        links.append(_program_file_link(family))
      if key == spec["anchor"] and family not in ("valid_header_elections", "unlabeled_reducible_elections"):
        links.extend(_program_dependency_link(dependency)
                     for dependency in spec["dependencies"]
                     if _proposal_by_key(
                       _PROGRAM_FAMILY_SPECS[dependency]["anchor"]
                     ).get("oeis_id"))
    else:
      links.append(_LINK_CODE)
  else:
    #general CFG families: the compiler notion motivating entry/exit
    refs.append(_REF_ASU)
  if unlabeled:
    #Burnside/cycle-index counting tradition
    refs.append(_REF_HP73)
  if not reducible or p["formula"] or p.get("oeis_status") == "approved":
    #families whose counting uses (or extends) Robinson's strong-component
    #and acyclic-digraph algebra (all our exact recurrences build on his
    #source-peeling; the pure-enumeration families do not)
    refs.append(_REF_ROB95)
  refs.sort(key=lambda reference: _REFERENCE_SORT_KEYS[reference])
  if p.get("oeis_status") == "approved":
    aid = p["oeis_id"]
    refs = list(_PUBLISHED_REFERENCE_OVERRIDES.get(aid, refs))
    links = list(_PUBLISHED_LINK_OVERRIDES.get(aid, links))
  elif p.get("oeis_id") in _DRAFT_LINK_OVERRIDES:
    links = list(_DRAFT_LINK_OVERRIDES[p["oeis_id"]])
  return refs, links

@lru_cache(maxsize=1)
def _oeis_cached_families():
  """Verified display data; standalone OEIS programs never import this file."""
  import json, os
  catalogue = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                           "sequence_data.json")
  with open(catalogue, encoding="utf-8") as fp:
    return json.load(fp)["families"]


def _oeis_data_terms(p, maxchars=260, recompute=False):
  """Fit complete leading terms in an OEIS DATA line.

  Proposal display uses the independently verified sequence catalogue so
  printing every family does not rerun the expensive generators.  Explicit
  ``recompute=True`` evaluates p['fn'] instead, stopping at the same window.
  The term cap is p['bterms']; p['nterms'] is the audited display length.
  An editor-approved oeis_data_min_terms may exceed the soft character target.
  """
  if recompute:
    values = (p["fn"](n) for n in
              range(p["offset"], p["offset"] + p["bterms"]))
  else:
    record = _oeis_cached_families().get(p["key"])
    if record is None:
      raise ValueError("missing verified OEIS terms for %s" % p["key"])
    if record.get("offset") != p["offset"]:
      raise ValueError("cached OEIS offset mismatch for %s" % p["key"])
    values = iter(record["terms"][:p["bterms"]])
  terms, line = [], ""
  for value in values:
    t = str(value)
    cand = t if not terms else line + ", " + t
    if len(cand) > maxchars and len(terms) >= p.get("oeis_data_min_terms", 1):
      break
    terms.append(t); line = cand
  return terms, line

def _proposal_by_key(key):
  """Resolve a canonical OEIS number or a backward-compatible internal key."""
  selector = key.strip() if isinstance(key, str) else key
  matches = [p for p in OEIS_PROPOSALS if p["key"] == selector or
             (p.get("oeis_id") and isinstance(selector, str) and
              p["oeis_id"] == selector.upper())]
  if len(matches) != 1:
    raise KeyError(key)
  return matches[0]


def _configure_oeis_term_limits():
  """Keep A-line and b-file depths synchronized with the computed catalogue.

  The original literal proposal records are also immutable proof-reference
  snapshots. Depth is presentation metadata, not part of a counting query:
  extend sequence_data.json, rather than altering an audited record or running
  an enumeration at import time. Standalone OEIS programs remain seed-free.
  """
  families = _oeis_cached_families()
  for proposal in OEIS_PROPOSALS:
    record = families[proposal["key"]]
    if record["offset"] != proposal["offset"]:
      raise ValueError("cached OEIS offset mismatch for %s" % proposal["key"])
    proposal["bterms"] = len(record["terms"])
    proposal["nterms"] = len(_oeis_data_terms(proposal)[0])


_configure_oeis_term_limits()

def oeis_program_text(key):
  """Return copy-paste program text for an OEIS number or internal key.

  The OEIS PROG field follows the accepted "call; see LINK for code" style.
  ``prog_file`` identifies the reusable family implementation but is not
  pasted into PROG.
  """
  p = _proposal_by_key(key)
  return "\n".join(p.get("prog", ()))

def print_oeis_program(key):
  """Print only the copy-paste PROG field for one catalogue entry."""
  text = oeis_program_text(key)
  if not text:
    raise ValueError("%s has no submission-ready PROG yet" % key)
  print(text, end="" if text.endswith("\n") else "\n")

def oeis_formal_status(key):
  """Report checkpoint-bound counting proofs, never Python certification.

  Regenerate the separate ledger with build_oeis_proof_ledger.py after a
  verified checkpoint is integrated. A stale/missing ledger cannot grant
  a verified status. This display helper never runs a counting algorithm.
  """
  import json
  import hashlib
  from pathlib import Path
  base = Path(__file__).resolve().parent
  try:
    key = _proposal_by_key(key)["key"]
    ledger = json.loads((base / "oeis_proof_ledger.json").read_text(encoding="utf-8"))
    marker = json.loads((base / "formal/REMOTE_CHECKPOINT.json")
                        .read_text(encoding="utf-8-sig"))
    inventory = base / "formal/STATEMENT_INVENTORY.json"
    if (ledger["verified_checkpoint"] != marker["commit"] or
        ledger["independent_report_sha256"] != marker["report_sha256"] or
        hashlib.sha256(Path(__file__).read_bytes()).hexdigest() != ledger["core_source_sha256"] or
        hashlib.sha256(inventory.read_bytes()).hexdigest() !=
        ledger["statement_inventory_sha256"]):
      return "proof ledger needs refresh; no current verified claim"
    row = ledger["families"][key]
    certificate = row.get("entry_certificate")
    if certificate:
      expected_source = certificate.get("standalone_program_source_sha256",
                                        certificate.get("program_source_sha256"))
      if (expected_source is None or
          hashlib.sha256((base / row["script"]).read_bytes()).hexdigest() != expected_source):
        return "proof ledger needs refresh; no current verified claim"
  except (OSError, ValueError, KeyError):
    return "not yet audited in the current proof ledger"
  if row.get("fully_lean_verified_native_entry"):
    return "exact entry/counting/native evaluator certificate independently Lean verified"
  if row["counting_proof_status"] == "lean_verified":
    return "counting theorem and Lean evaluator verified; exact OEIS/Python interface review separate"
  return "pending: " + row["remaining_summary"]


def print_oeis_proposals(keys=None, recompute=False):
  """Emit submission fields and the program-family audit for each entry.

  The DATA line is filled from verified cached terms to OEIS's ~260-character
  window (see _oeis_data_terms); attach the b-file for further terms.
  Pass recompute=True only when intentionally rerunning the generators.
  Every reducibility entry identifies its
  reusable ``prog_file`` and emits the short copy-paste selector expression.
  Any future entry without a registered program is explicitly marked NOT READY
  rather than receiving a generic or nonexistent code link.
  ``keys`` may be OEIS numbers, internal keys, or a mixture; one string or an
  iterable is accepted. The default prints all.
  """
  if isinstance(keys, str):
    proposals = [_proposal_by_key(keys)]
  elif keys is None:
    proposals = OEIS_PROPOSALS
  else:
    proposals = [_proposal_by_key(key) for key in keys]
  for p in proposals:
    terms, dataline = _oeis_data_terms(p, recompute=recompute)
    print("=" * 78)
    if p.get("oeis_id"):
      print("OEIS ID ", p["oeis_id"])
    print("KEY    ", p["key"])
    if p.get("oeis_status"):
      print("STATUS  ", p["oeis_status"])
    if p.get("oeis_draft_status"):
      print("DRAFT   ", p["oeis_draft_status"])
    print("LEAN    ", oeis_formal_status(p["key"]))
    if p.get("joeis_status") == "implemented":
      print("JOEIS  ", p["joeis_url"])
    elif p.get("joeis_status"):
      print("JOEIS  ", p["joeis_status"])
    if p.get("experimental"):
      print("STATUS  experimental -- open counting problem, terms by "
            "exhaustive classification only; kept for reference, not "
            "queued for OEIS submission")
    print("NAME   ", p["name"])
    second_offset = next((i+1 for i, value in enumerate(terms)
                          if abs(int(value)) > 1), 1)
    print("OFFSET ", "%d,%d" % (p["offset"], second_offset))
    print("DATA   ", dataline)
    # A shorter line is complete only when the next verified term exists but
    # does not fit; exhausting the cached prefix is genuinely SHORT.
    available = (p["bterms"] if recompute else
                 min(len(_oeis_cached_families()[p["key"]]["terms"]),
                     p["bterms"]))
    short = "" if len(terms) < available or len(dataline) >= 240 else \
        "  (SHORT: verified catalogue needs more terms)"
    print("NTERMS  %d terms, %d chars%s" % (len(terms), len(dataline), short))
    for c in p["comments"]: print("COMMENT", c)
    refs, links = _proposal_refs(p)
    for r in refs: print("REFERENCE", r)
    for l in links: print("LINK   ", l)
    for f in p["formula"]: print("FORMULA", f)
    print("XREF   ", p["xrefs"])
    if p.get("program_family"):
      print("PROG FAMILY", p["program_family"])
    program = oeis_program_text(p["key"])
    if program:
      for line in program.splitlines(): print("PROG   ", line)
    elif p.get("oeis_status") not in ("approved",):
      print("PROG STATUS NOT READY -- extract a standalone family program "
            "before submission")

def write_oeis_bfiles(dirpath=None, keys=None, recompute=False):
  """Write a b-file per proposal ('n a(n)' per line, the OEIS b-file format)
  into dirpath (default: repository oeis/). Assigned entries use OEIS's
  required b<digits>.txt name AND a b_<key>.txt alias; unassigned candidates
  use b_<key>.txt. Depth per sequence comes from its independent
  bterms field.  By default the writer copies digit-exact values from the
  tracked, verified ``sequence_data.json`` catalogue; this makes regeneration
  immediate and avoids accidentally repeating the heavy moment/Burnside
  campaigns.  Pass ``recompute=True`` to evaluate every generating function
  instead. ``keys`` accepts OEIS numbers or internal keys, individually or
  as an iterable; the default writes all. For example, keys="A399674"."""
  import json, os
  if dirpath is None:
    dirpath = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                           "oeis")
  os.makedirs(dirpath, exist_ok=True)
  if isinstance(keys, str):
    proposals = [_proposal_by_key(keys)]
  elif keys is None:
    proposals = OEIS_PROPOSALS
  else:
    proposals = [_proposal_by_key(key) for key in keys]
  cached = {}
  catalogue = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                           "sequence_data.json")
  if not recompute and os.path.exists(catalogue):
    with open(catalogue, encoding="utf-8") as fp:
      cached = json.load(fp).get("families", {})
  for p in proposals:
    filenames = ["b_%s.txt" % p["key"]]
    if p.get("oeis_id"):
      filenames.append("b%s.txt" % p["oeis_id"][1:])
    record = cached.get(p["key"], {})
    values = [int(v) for v in record.get("terms", ())]
    if record and record.get("offset") != p["offset"]:
      raise ValueError("cached offset mismatch for %s" % p["key"])
    if recompute:
      values = [int(p["fn"](n)) for n in
                range(p["offset"], p["offset"] + p["bterms"])]
    elif len(values) < p["bterms"]:
      raise ValueError("%s has only %d cached b-file terms, not %d; "
                       "run the bounded b-file campaign, not an implicit enumeration"
                       % (p["key"], len(values), p["bterms"]))
    values = values[:p["bterms"]]
    if any(len(str(value)) > 990 for value in values):
      raise ValueError("%s exceeds the conservative OEIS digit limit" % p["key"])
    payload = "".join("%d %d\n" % (p["offset"] + i, value)
                      for i, value in enumerate(values)) + "\n"
    if len(payload.encode("ascii")) > 8_000_000:
      raise ValueError("%s exceeds the conservative OEIS upload-size limit" % p["key"])
    # Validate every destination before replacing either alias. Never shorten
    # an existing file or erase a conflicting prefix silently.
    for filename in filenames:
      path = os.path.join(dirpath, filename)
      if os.path.exists(path):
        with open(path, encoding="ascii") as fp:
          existing = [tuple(map(int, line.split())) for line in fp
                      if line.strip() and not line.startswith("#")]
        expected = [(p["offset"] + i, value) for i, value in enumerate(values)]
        if len(existing) > len(expected) or existing != expected[:len(existing)]:
          raise ValueError("refusing to shorten or change existing b-file %s" % path)
    for filename in filenames:
      path = os.path.join(dirpath, filename)
      temporary = path + ".tmp"
      with open(temporary, "w", encoding="ascii", newline="\n") as fp:
        fp.write(payload)
      os.replace(temporary, path)
      print("wrote %s (%d terms)" % (path, len(values)))


def print_oeis_term_limits(keys=None):
  """Display actual A-line/b-file lengths, by OEIS number when assigned.

  Both depths come from sequence_data.json. This displays presentation
  metadata only and never calls a sequence generator.
  """
  if keys is None:
    proposals = OEIS_PROPOSALS
  else:
    proposals = [_proposal_by_key(key) for key in
                 ([keys] if isinstance(keys, str) else keys)]
  print("Sequence  A terms  B terms  B range   Upload filename / name")
  for proposal in proposals:
    aid = proposal.get("oeis_id")
    selector = aid or proposal["key"]
    filename = "b%s.txt" % aid[1:] if aid else "b_%s.txt" % proposal["key"]
    first = proposal["offset"]
    last = first + proposal["bterms"] - 1
    print("%-9s %7d %8d  %-9s %s / %s" % (
        selector, proposal["nterms"], proposal["bterms"],
        "%d..%d" % (first, last), filename, proposal["name"]))
    if proposal.get("oeis_published_offset") is not None:
      print("  Upload held until the accepted OEIS offset matches %d." % first)
    elif proposal['nterms'] == proposal['bterms']:
      print("  No b-file upload needed: every computed term is already in DATA.")

def print_new_sequences(nmax_labeled=8, nmax_unlabeled=7):
  """Summary table of every family; all values from exact formulas."""
  rl = range(1, nmax_labeled+1)
  ru = range(1, nmax_unlabeled+1)
  print("labeled CFGs (= A396110):")
  print(" ", [count_labeled_cfgs(n) for n in rl])
  print("labeled single-sink CFGs (= A396136):")
  print(" ", [count_labeled_cfgs(n, single_sink=True) for n in rl])
  print("labeled DAG CFGs (= |A134531|, = A003025(n)/n):")
  print(" ", [count_labeled_cfgs(n, dag=True) for n in rl])
  print("labeled single-sink DAG CFGs (= A165950(n)/(n(n-1))):")
  print(" ", [count_labeled_cfgs(n, single_sink=True, dag=True) for n in rl])
  print("unlabeled CFGs (= A351052):")
  print(" ", [count_nonisomorphic_cfgs(n) for n in ru])
  print("unlabeled CFGs with loops (= A396854):")
  print(" ", [count_nonisomorphic_cfgs(n, loops=True) for n in ru])
  print("unlabeled single-sink CFGs (= A398207):")
  print(" ", [count_nonisomorphic_cfgs(n, single_sink=True) for n in ru])
  print("unlabeled single-sink CFGs with loops (A398256):")
  print(" ", [count_nonisomorphic_cfgs(n, single_sink=True, loops=True)
              for n in ru])
  print("unlabeled DAG single-source/CFGs (= A350415) / +sink (= A345258):")
  print(" ", [count_nonisomorphic_cfgs(n, dag=True) for n in ru])
  print(" ", [count_nonisomorphic_cfgs(n, single_sink=True, dag=True)
              for n in ru])
  print("labeled single-source (= A350792/n) / +sink (= A350790/(n(n-1))):")
  print(" ", [count_labeled_single_source(n) for n in rl])
  print(" ", [count_labeled_single_source(n, single_sink=True) for n in rl])
  print("unlabeled single-source (= A350360) / +sink (= A350794):")
  print(" ", [count_nonisomorphic_single_source(n) for n in ru])
  print(" ", [count_nonisomorphic_single_source(n, single_sink=True)
              for n in ru])
  print("unlabeled single-source with loops (= A351052 = unlabeled CFGs!)"
        " / +sink with loops (A398257):")
  print(" ", [count_nonisomorphic_single_source(n, loops=True) for n in ru])
  print(" ", [count_nonisomorphic_single_source(n, single_sink=True,
                                                loops=True) for n in ru])
  print("unlabeled connected digraphs (A003085) / connected DAGs (A101228):")
  print(" ", [count_nonisomorphic_connected_digraphs(n) for n in ru])
  print(" ", [count_nonisomorphic_connected_dags(n) for n in ru])
  print("labeled REDUCIBLE CFGs / single-source / strongly connected "
        "(all new, exact recurrence):")
  print(" ", [count_labeled_reducible_cfgs(n) for n in rl])
  print(" ", [count_labeled_reducible_single_source(n) for n in rl])
  print(" ", [count_labeled_reducible_strong(n) for n in rl])
  rr = range(1, 5)  # enumeration-backed; n=5 terms in print_oeis_proposals
  print("labeled REDUCIBLE +sink CFG / single-source (new, exact):")
  print(" ", [count_labeled_reducible_cfgs(n, single_sink=True) for n in rl])
  print(" ", [count_labeled_reducible_single_source(n, single_sink=True)
              for n in rl])
  print("unlabeled REDUCIBLE CFGs simple (= ss loopy) / loopy / "
        "single-source / pointed regions (all new, EXACT equivariant):")
  print(" ", [count_nonisomorphic_reducible_cfgs(n) for n in ru])
  print(" ", [count_nonisomorphic_reducible_cfgs(n, loops=True) for n in ru])
  print(" ", [count_nonisomorphic_reducible_single_source(n) for n in ru])
  print(" ", [count_nonisomorphic_reducible_strong(n) for n in ru])
  print("unlabeled REDUCIBLE +sink: CFG / CFG loopy / single-source / "
        "ss loopy (new, EXACT equivariant):")
  print(" ", [count_nonisomorphic_reducible_cfgs(n, single_sink=True)
              for n in ru])
  print(" ", [count_nonisomorphic_reducible_cfgs(n, single_sink=True,
                                                  loops=True) for n in ru])
  print(" ", [count_nonisomorphic_reducible_single_source(n, single_sink=True)
              for n in ru])
  print(" ", [count_nonisomorphic_reducible_single_source(
    n, single_sink=True, loops=True) for n in ru])
  print("general digraphs, election-based (pairs new+exact; some/every "
        "new, enumeration):")
  print(" ", [count_labeled_reducible_digraphs(n, "elections") for n in rl])
  print(" ", [count_labeled_reducible_digraphs(n, "some") for n in rr])
  print(" ", [count_labeled_reducible_digraphs(n, "every") for n in rr])
  print(" ", [count_nonisomorphic_reducible_digraphs(n, "some") for n in rr])
  print(" ", [count_nonisomorphic_reducible_digraphs(n, "every") for n in rr])

def verify_tiers(level="standard", verbose=True):
  """Tiered verification entry point (referee-facing).

  quick    -- seconds: exact identities and seeded-value consistency,
              nothing brute-force.  Establishes that the shipped tables,
              seeds, and closed formulas agree with each other and with
              the manuscript's headline numbers.
  standard -- the full regression suite at its default scope
              (verify_graph_enum(); the reported check count is the
              measured number of PASS lines).  Runtime is dominated by
              the canonical-label enumerations: ~5 minutes on a fast
              desktop core, up to ~30 minutes on slower hardware.
  full     -- the suite at nmax=5 (brute enumerations one order deeper
              where they are parameterized; tens of minutes).
  seeded   -- prints every seeded heavy constant with its recorded
              provenance and re-verifies the identities that constrain
              it (see PROVENANCE.md); no recomputation.
  Each tier prints a final summary line: checks run, elapsed seconds,
  and which disk caches were consulted."""
  import os
  import time as _time
  t0 = _time.time()
  ran = [0]
  def chk(label, cond):
    assert cond, label
    ran[0] += 1
    if verbose: print("  PASS  " + label)
  caches = [p for p in ("ff_asm_tables.json", "s_core_degree_tables.json",
                        "ffd_asm_tables.json", "ffd_asm_tables.sqlite3")
            if os.path.exists(os.path.join(os.path.dirname(
                os.path.abspath(__file__)), p))]
  if level == "quick" or level == "seeded":
    try:
      from .labeled_reducible_cfgs import reducible_labeled_system
    except ImportError:
      from labeled_reducible_cfgs import reducible_labeled_system
    standalone = reducible_labeled_system(14)
    chk("standalone labeled OEIS program == core recurrence (n<=14)",
        standalone == tuple(tuple(s[:14])
                            for s in _reducible_labeled_system(14)))
    chk("standalone labeled OEIS program has exact requested lengths",
        all(len(s) == n for n in (1, 2, 8)
            for s in reducible_labeled_system(n)))
    try:
      from .unlabeled_reducible_cfgs import unlabeled_reducible_sequence
      from .everywhere_reducible import everywhere_reducible_sequence
      from .valid_header_elections import valid_header_sequence
      from .unlabeled_reducible_elections import \
          unlabeled_election_sequence
    except ImportError:
      from unlabeled_reducible_cfgs import unlabeled_reducible_sequence
      from everywhere_reducible import everywhere_reducible_sequence
      from valid_header_elections import valid_header_sequence
      from unlabeled_reducible_elections import unlabeled_election_sequence
    selectors = {
      "unlabeled_reducible": unlabeled_reducible_sequence,
      "everywhere_reducible": everywhere_reducible_sequence,
      "valid_header_elections": valid_header_sequence,
      "unlabeled_reducible_elections": unlabeled_election_sequence,
    }
    for family, selector in selectors.items():
      matched = True
      for key in _PROGRAM_FAMILY_SPECS[family]["calls"]:
        p = _proposal_by_key(key)
        top = max(p["offset"], 4)
        got = selector(key, top)
        expected = tuple(p["fn"](n)
                         for n in range(p["offset"], top + 1))
        matched = matched and got == expected
      chk("standalone %s OEIS program == core catalogue (n<=4)" % family,
          matched)
    catalogue_problems = oeis_catalogue_issues()
    chk("OEIS catalogue ids, formulas, and all family program metadata",
        not catalogue_problems)
    R, S, W = (_reducible_labeled_system(8)[i] for i in (0, 1, 2))
    chk("R(1..6) headline",
        R[:6] == (1, 2, 28, 1424, 203472, 72771392))
    chk("S(1..6) headline",
        S[:6] == (1, 1, 7, 178, 12717, 2274106))
    chk("W(1..7) headline",
        W[:7] == (1, 1, 15, 814, 119973, 43242106, 36640758987))
    chk("R = 2^(n-1) S identically (n<=8)",
        all(R[n - 1] == (1 << (n - 1)) * S[n - 1] for n in range(1, 9)))
    chk("V_all composition (m<=10)",
        [count_all_valid_flat_composition(m) for m in (6, 7, 10)]
        == [500916, 32615491, 25800274705420])
    chk("flat grammar F(1..5)",
        [count_flat_all_valid(b) for b in range(1, 6)]
        == [1, 7, 97, 2057, 59081])
    chk("Phi closed = extracted (6 terms)",
        flat_return_closed(5) == flat_return_counts(5))
    chk("flat strong closed FS(1..7)",
        [count_labeled_flat_strong(n) for n in range(1, 8)]
        == [1, 1, 9, 265, 21777, 4577041, 2335257369])
    for n in (7, 8):
      dist = valid_header_distribution(n)
      chk("N_j(%d): N_1 = 0, N_n = V_all, mass = A003030" % n,
          dist[1] == 0 and dist[n] == count_all_valid_flat_composition(n)
          and sum(dist) == _strong_labeled(n))
    chk("V_some(7..8) headline",
        [count_labeled_strong_valid_headers(n, "some") for n in (7, 8)]
        == [98072563749, 220385638395840])
    if level == "seeded":
      here = os.path.dirname(os.path.abspath(__file__))
      prov = os.path.join(here, "PROVENANCE.md")
      if os.path.exists(prov) and verbose:
        print(open(prov, encoding="utf-8").read())
      chk("seeded R_s(10) invert to N_1(10)=0 and N_10(10)=V_all(10)",
          (lambda d: d[1] == 0 and d[10] == 25800274705420)
          (valid_header_distribution(10)))
  elif level == "standard":
    ran[0] = verify_graph_enum()
  elif level == "full":
    ran[0] = verify_graph_enum(nmax=5)
  else:
    raise ValueError(level)
  print("SUMMARY level=%s checks=%d elapsed=%.1fs caches=%s"
        % (level, ran[0], _time.time() - t0, ",".join(caches) or "none"))

if __name__ == "__main__":
  import sys
  args = sys.argv[1:]
  if args in (["final-next"], ["final-last"], ["final-pending"]):
    batches = (_FINAL_SUBMISSION_BATCHES[:1] if args[0] == "final-next"
               else _FINAL_SUBMISSION_BATCHES[1:] if args[0] == "final-last"
               else _FINAL_SUBMISSION_BATCHES)
    print_oeis_proposals([key for batch in batches for key in batch
                          if _proposal_by_key(key).get("oeis_status") != "approved"])
  elif args in (["valid-header-next"], ["valid-header-last"],
              ["valid-header-pending"]):
    batches = (_VALID_HEADER_SUBMISSION_BATCHES[:1] if args[0] == "valid-header-next"
               else _VALID_HEADER_SUBMISSION_BATCHES[1:] if args[0] == "valid-header-last"
               else _VALID_HEADER_SUBMISSION_BATCHES)
    print_oeis_proposals([key for batch in batches for key in batch])
  elif any(a in ("limits", "term-limits", "--limits") for a in args):
    selectors = [a for a in args if a not in ("limits", "term-limits", "--limits")]
    print_oeis_term_limits(selectors or None)
  elif any(a in ("proposals", "a-list", "--proposals", "--a-list")
         for a in args):
    selectors = [a for a in args if a not in ("proposals", "a-list", "--proposals", "--a-list")]
    print_oeis_proposals(selectors or None)
  elif "bfiles" in args:
    write_oeis_bfiles(keys=[a for a in args if a != "bfiles"] or None)
  elif any(a in ("quick", "standard", "full", "seeded") for a in args):
    verify_tiers([a for a in args
                  if a in ("quick", "standard", "full", "seeded")][0])
  else:
    verify_graph_enum()
    print_new_sequences()
    print_oeis_proposals()
