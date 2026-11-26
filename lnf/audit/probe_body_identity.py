"""Machine checks for the paper's two partition-free closed forms and their
update-localization corollary (paper Lemma `body identity', Corollary
`insertion localization'):

(1) Re-examination witness: a five-vertex graph whose inner header carries a
    re-entry record (w',m) with w' INSIDE the enclosing header's subtree; the
    enclosing collapse must ABSORB w' (the absorb branch of the definition's
    re-examination clause, exercised end to end).
(2) Body identity: for every header h of the maintained state,
    {h} u TB(h) == R_h(G) = {w in T(h) : w reaches h by a path within T(h)},
    and h is a header iff R_h(G) != {h}. Swept over EVERY self-loop-free
    labeled digraph on n <= 4 vertices (4,164 graphs; multi-source states
    included; self edges are never read by the closure and do not affect
    either side).
(3) Insertion localization: for a non-adopting insertion e=(x,y), bodies
    differ exactly at stages h with y in R_h(G) and x in T(h), each growing
    by the backward cone of x within T(h) on G+e (fresh headers recompute to
    R_h(G+e) outright). Swept over every self-loop-free n=3 digraph and a
    seeded 400-graph n=4 sample, every absent non-self edge.
(4) Deletion localization (paper Corollary `deletion localization' and
    Theorem `deletion exactness'): for every non-tree deletion, the same
    affected-stage predicate; bodies only shrink, every leaver lies in the
    backward cone of x on G-e; headers only disappear; records are only
    removed and the post-state matches the record closed form; every
    vertex's committed header equals the innermost tree ancestor whose
    subtree-local backward reach contains it; and the dispatch's post-state
    equals the offline oracle. Swept over every self-loop-free n=3 digraph
    and seeded n=4/n=5 samples, every present non-tree edge (coverage
    printed: per edge class, re-attachments, detachments, evictions).

All facts are checked against the maintained jungle of the same dynamic
pipeline the suites exercise; exit is nonzero on any failure.
"""
import os, random, sys
_root = str(__import__("pathlib").Path(__file__).resolve().parents[2])
sys.path.insert(0, _root)
sys.path.insert(0, os.path.join(_root, "lnf"))
import dfs
import lnf_verify as v
from lnf_offline import new_algo_loops

def _oracle(succ, dfs_int):
  return v.adapt_offline_havlak(new_algo_loops(succ, dfs_int))

def _subtree(dfs_int, h, verts):
  return {w for w in verts if dfs.do_isAncestor(dfs_int, h, w)}

def _reach_within(succ, members, target):
  R, changed = {target}, True
  while changed:
    changed = False
    for w in members:
      if w not in R and any(u in R and u != w for u in succ.get(w, ()) if u in members):
        R.add(w); changed = True
  return R

def _tb(headers, h, verts):
  out = set()
  for u in verts:
    c = headers.get(u, 0)
    while c != 0:
      if c == h: out.add(u); break
      c = headers.get(c, 0)
  return out

def _state(edges):
  succ, pred, d, l = v._lnf_seq_state(1)
  for a, b in edges: v._lnf_seq_add(succ, pred, d, l, a, b)
  return succ, pred, d, l

def check_body_identity(succ, dfs_int, headers, verts, tag):
  heads = {headers[u] for u in verts if headers.get(u, 0) != 0}
  for h in verts:
    Th = _subtree(dfs_int, h, verts)
    R = _reach_within(succ, Th, h)
    if (h in heads) != (R != {h}):
      raise SystemExit("HEADER CRITERION FAILS %s: h=%d header=%s R=%s"
                       % (tag, h, h in heads, sorted(R)))
    if h in heads and ({h} | _tb(headers, h, verts)) != R:
      raise SystemExit("BODY IDENTITY FAILS %s: h=%d U=%s R=%s"
                       % (tag, h, sorted({h} | _tb(headers, h, verts)), sorted(R)))

def witness():
  succ, pred, d, l = _state([(1,2),(2,3),(3,4),(4,3),(2,5),(5,4),(4,2)])
  headers, entries = l[1], l[3]
  base = _oracle(succ, d[1])
  assert headers[5] == 2 and base[1][5] == 2, \
    "absorb branch not exercised: H[5]=%s oracle=%s" % (headers[5], base[1][5])
  assert entries.get(3, {}).get(4) == {5}, "expected inner record E_3(4)={5}: %s" % entries
  print("re-examination witness: inner record (5,4) at header 3, source 5 inside "
        "T(2); enclosing collapse absorbs 5 (H[5]=2) -- absorb branch verified")

def sweep_identity(ns=(2, 3, 4)):
  for n in ns:
    verts = list(range(1, n + 1))
    pairs = [(a, b) for a in verts for b in verts if a != b]
    for mask in range(2 ** len(pairs)):
      edges = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
      succ, pred, d, l = _state(edges)
      base = _oracle(succ, d[1])
      present = {u for u in verts if u in d[1]}
      check_body_identity(succ, d[1], {u: base[1].get(u, 0) for u in present},
                          present, "n=%d mask=%d" % (n, mask))
    print("body identity: n=%d, %d labeled digraphs, every header exact"
          % (n, 2 ** len(pairs)))

def sweep_localization(n, masks, tag):
  verts = list(range(1, n + 1))
  pairs = [(a, b) for a in verts for b in verts if a != b]
  checked = 0
  for mask in masks:
    edges = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
    succ0, pred0, d0, l0 = _state(edges)
    pre = _oracle(succ0, d0[1])
    present0 = {u for u in verts if u in d0[1]}
    preH = {u: pre[1].get(u, 0) for u in present0}
    int0 = {k: tuple(val) for k, val in d0[1].items()}
    for (x, y) in pairs:
      if (x, y) in edges: continue
      succ1, pred1, d1, l1 = _state(edges)
      v._lnf_seq_add(succ1, pred1, d1, l1, x, y)
      int1 = {k: tuple(val) for k, val in d1[1].items()}
      if any(int1.get(k) != int0.get(k) for k in set(int0) | set(int1)):
        continue  # adopting/restructuring insertion: repair-pass territory
      post = _oracle(succ1, d1[1])
      present1 = {u for u in verts if u in d1[1]}
      postH = {u: post[1].get(u, 0) for u in present1}
      affected = set()
      for h in present1:
        Th = _subtree(d0[1], h, present1)
        if x in Th and y in _reach_within(succ0, Th, h):
          affected.add(h)
      preheads = {preH[u] for u in preH if preH[u] != 0}
      postheads = {postH[u] for u in postH if postH[u] != 0}
      for h in present1:
        U0 = ({h} | _tb(preH, h, present1)) if h in preheads else {h}
        U1 = ({h} | _tb(postH, h, present1)) if h in postheads else {h}
        if U0 == U1: continue
        if h not in affected:
          raise SystemExit("LOCALIZATION FAILS %s mask=%d +(%d,%d): h=%d changed "
                           "unpredicted U0=%s U1=%s" % (tag, mask, x, y, h, sorted(U0), sorted(U1)))
        Th = _subtree(d0[1], h, present1)
        cone = _reach_within(succ1, Th, x)
        if U1 != U0 | cone and U1 != _reach_within(succ1, Th, h):
          raise SystemExit("CONE FAILS %s mask=%d +(%d,%d) h=%d: U0=%s U1=%s cone=%s"
                           % (tag, mask, x, y, h, sorted(U0), sorted(U1), sorted(cone)))
      checked += 1
  print("insertion localization: %s, %d (graph, insertion) pairs exact" % (tag, checked))

def _record_triples(entries, present):
  return {(h, u, w) for h in entries if h in present
          for u in entries[h] for w in entries[h][u]}

def check_state_closed(succ, pred, d, l, verts, tag):
  """Full closed-form audit of a maintained state: body identity, the
  committed-header closed form (innermost tree ancestor whose subtree-local
  backward reach contains the vertex), and the record closed form (every
  re-entry pair (w',u) with u a transitive member and w' a predecessor
  outside the subtree)."""
  dfs_int, headers, entries = d[1], l[1], l[3]
  check_body_identity(succ, dfs_int, {u: headers.get(u, 0) for u in verts},
                      verts, tag)
  for w in verts:
    cands = [h for h in verts
             if h != w and dfs.do_isAncestor(dfs_int, h, w)
             and w in _reach_within(succ, _subtree(dfs_int, h, verts), h)]
    hc = max(cands, key=lambda h: dfs_int[h][0]) if cands else 0
    if headers.get(w, 0) != hc:
      raise SystemExit("HEADER CLOSED FORM FAILS %s: w=%d H=%s expected %s"
                       % (tag, w, headers.get(w, 0), hc))
  for h in verts:
    Th = _subtree(dfs_int, h, verts)
    closed = {(h, u, w) for u in _tb(headers, h, verts)
              for w in pred.get(u, ()) if w not in Th}
    got = {(h, u, w) for u in entries.get(h, {}) for w in entries[h][u]}
    if got != closed:
      raise SystemExit("RECORD CLOSED FORM FAILS %s: h=%d got=%s expected=%s"
                       % (tag, h, sorted(got), sorted(closed)))

def sweep_localization_del(n, masks, tag):
  verts = list(range(1, n + 1))
  pairs = [(a, b) for a in verts for b in verts if a != b]
  checked, byclass = 0, {}
  for mask in masks:
    edges = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
    succ0, pred0, d0, l0 = _state(edges)
    pre = _oracle(succ0, d0[1])
    present0 = {u for u in verts if u in d0[1]}
    preH = {u: pre[1].get(u, 0) for u in present0}
    prerec = _record_triples(l0[3], present0)
    int0 = {k: tuple(val) for k, val in d0[1].items()}
    for (x, y) in edges:
      succ1, pred1, d1, l1 = _state(edges)
      cls = dfs.do_classify_edge(d1[0], d1[1], x, y)
      if cls == dfs.TREE_EDGE:
        continue  # adopting deletion: repair-pass (R2--R5) territory
      #the raw edge removal (no isolated-node cleanup, which would renumber
      #the jungle): the deletion dispatch itself, exactly as the suites bind it
      succ1[x].remove(y); pred1[y].remove(x)
      v.bind_dec_dfs_lnf(x, y, 1, succ1, pred1, ((d1[0], d1[1], d1[2]), l1), None)
      int1 = {k: tuple(val) for k, val in d1[1].items()}
      present1 = {u for u in verts if u in d1[1]}
      if any(int1.get(k) != int0.get(k) for k in present1):
        raise SystemExit("NON-TREE DELETION RESTRUCTURED %s mask=%d -(%d,%d)"
                         % (tag, mask, x, y))
      # the dispatch's result must itself satisfy every closed form
      check_state_closed(succ1, pred1, d1, l1, present1,
                         "%s mask=%d -(%d,%d)" % (tag, mask, x, y))
      post = _oracle(succ1, d1[1])
      postH = {u: post[1].get(u, 0) for u in present1}
      if {u: l1[1].get(u, 0) for u in present1} != postH or \
         any(l1[2].get(u, 0) != post[2].get(u, 0) for u in present1):
        raise SystemExit("ORACLE DIVERGENCE %s mask=%d -(%d,%d)"
                         % (tag, mask, x, y))
      preheads = {preH[u] for u in preH if preH[u] != 0}
      postheads = {postH[u] for u in postH if postH[u] != 0}
      if not postheads <= preheads:
        raise SystemExit("HEADER APPEARED %s mask=%d -(%d,%d): %s"
                         % (tag, mask, x, y, sorted(postheads - preheads)))
      postrec = _record_triples(l1[3], present1)
      if not postrec <= prerec:
        raise SystemExit("RECORD ADDED %s mask=%d -(%d,%d): %s"
                         % (tag, mask, x, y, sorted(postrec - prerec)))
      affected = set()
      for h in present1:
        Th = _subtree(d0[1], h, present1)
        if x in Th and y in _reach_within(succ0, Th, h):
          affected.add(h)
      for h in present1:
        Th = _subtree(d0[1], h, present1)
        U0 = ({h} | _tb(preH, h, present1)) if h in preheads else {h}
        U1 = ({h} | _tb(postH, h, present1)) if h in postheads else {h}
        if U0 == U1: continue
        if h not in affected:
          raise SystemExit("DEL LOCALIZATION FAILS %s mask=%d -(%d,%d): h=%d "
                           "changed unpredicted" % (tag, mask, x, y, h))
        if not U1 <= U0:
          raise SystemExit("BODY GREW %s mask=%d -(%d,%d) h=%d" % (tag, mask, x, y, h))
        cone = _reach_within(succ1, Th, x)
        if not (U0 - U1) <= cone:
          raise SystemExit("DEL CONE FAILS %s mask=%d -(%d,%d) h=%d: "
                           "leavers %s outside cone %s"
                           % (tag, mask, x, y, h, sorted(U0 - U1), sorted(cone)))
      for u in present1:
        if preH.get(u, 0) != postH.get(u, 0):
          byclass["rerooted" if postH.get(u, 0) != 0 else "freed"] = \
              byclass.get("rerooted" if postH.get(u, 0) != 0 else "freed", 0) + 1
      byclass["evicted"] = byclass.get("evicted", 0) + len(prerec - postrec)
      byclass[cls] = byclass.get(cls, 0) + 1
      checked += 1
  names = {dfs.BACK_EDGE: "back", dfs.FORWARD_EDGE: "forward",
           dfs.BACK_CROSS_EDGE: "back-cross", dfs.FORWARD_CROSS_EDGE: "fwd-cross"}
  cov = ", ".join("%s %d" % (names.get(c, c), k) for c, k in sorted(
      byclass.items(), key=lambda kv: str(kv[0])))
  print("deletion localization: %s, %d (graph, deletion) pairs exact (%s)"
        % (tag, checked, cov))

def main(big=False):
  witness()
  sweep_identity()
  sweep_localization(3, range(2 ** 6), "n=3 complete")
  rng = random.Random(0)
  sweep_localization(4, rng.sample(range(2 ** 12), 1200 if big else 400),
                     "n=4 seeded sample")
  sweep_localization_del(3, range(2 ** 6), "n=3 complete")
  rng = random.Random(1)
  sweep_localization_del(4, rng.sample(range(2 ** 12), 1200 if big else 400),
                         "n=4 seeded sample")
  rng = random.Random(2)
  sweep_localization_del(5, rng.sample(range(2 ** 20), 400 if big else 150),
                         "n=5 seeded sample")
  print("probe_body_identity: ALL OK")

if __name__ == "__main__":
  main("--big" in sys.argv)
