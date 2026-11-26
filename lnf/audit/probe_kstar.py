"""Targeted machine checks for the thm:r4 identification-clause corner (the
repair pass's single validated, non-derived step).

The clause: the closure walk of a rebuilt stage never claims, through the
findLoopHeadPartial break, a dangling vertex whose innermost surviving stage
is a VALUE-UNCHANGED stage k strictly inside the rebuild.  This probe attacks
the exact corner a structural analysis (SPECLNF.md 14.35) could not close:

  - a three-level stage tower w > k > h with a popper v that leaves the
    changed inner stage h yet keeps membership in k (so v's innermost stage
    switches INTO the unchanged k, which is never a rebuild candidate);
  - bridge/tail/retention edges toggled over all subsets (the re-glue and
    anchor mechanisms that the analysis shows repair most instances);
  - a "silent" limb of the deleted subtree with a high anchor predecessor,
    so a piece can land far above k and inflate the reparent scan window --
    the one sub-corner in which a value-unchanged record-holding stage above
    k still gets a (no-op) rebuild whose walk could conceivably reach v.

Every tree-edge deletion in every variant is replayed and hard-checked:
  (a) full pointer canonicity: every vertex's maintained loopHeaders entry
      equals its innermost containing stage recomputed from the closed forms
      (paper I2), plus the body-identity and header-criterion checks;
  (b) claim-target exactness for switchers: whenever a vertex whose innermost
      stage switched to a value-unchanged stage was claimed during Phase 3,
      the claim target must BE that stage (the census shows such stages are
      then always syntactic candidates rebuilt on their own).
A census of how each realized k*-switch was handled (claimed by k's own
rebuild / lifted by Phase 4 / no reparent needed) is printed; the dangerous
handling -- claimed during Phase 3 at an enclosing stage while k stayed
uncorrected -- fails the run.  Exit is nonzero on any failure.
"""
import itertools, os, random, sys
_root = str(__import__("pathlib").Path(__file__).resolve().parents[2])
sys.path.insert(0, _root)
sys.path.insert(0, os.path.join(_root, "lnf"))
import dfs
import lnf_irred
import lnf_verify as v
from probe_body_identity import _state, check_body_identity
from probe_repair_pass import stage_values, committed

#w=2 (source 3), k=4 (source 9), mid=12, h=5 (source 10 inside the piece
#T(7)); e=(6,7) is the canonical deleted tree edge; popper v=8 (h-witness
#8->10, k-witness 8->9, exit 8->3 to a direct member of w); outer witness
#limb 11 (11->6 through e); 12->7 is the re-hang parent edge.
MANDATORY = [(1,2),(2,3),(3,2),(2,4),(4,9),(9,4),(4,12),(12,5),(5,6),(6,7),
             (7,10),(10,5),(5,8),(8,10),(8,9),(12,7),(2,11),(11,6),(8,3)]
OPTIONAL = [(6,9),(10,3),(7,3),(10,9),(10,12),(8,12),(6,12),(11,9)]
#silent-limb decorations: 13 hangs under y=7 with a high anchor (2->13 or
#1->13 forward edges) and out-edges that only matter once it lands high.
SILENT_BASE = [(7,13),(2,13)]
SILENT_POOL = [(1,13),(13,14),(13,3),(14,13),(13,11),(14,3)]


def _canonicity(succ1, pred1, d1, l1, present1, tag):
  vals1 = stage_values(succ1, pred1, d1[1], present1)
  H1 = committed(vals1, d1[1], present1)
  check_body_identity(succ1, d1[1], l1[1], present1, tag)
  for u in present1:
    if l1[1].get(u, 0) != H1[u]:
      raise SystemExit("POINTER CANONICITY FAILS %s: v=%d got=%d want=%d"
                       % (tag, u, l1[1].get(u, 0), H1[u]))
  return vals1, H1


def _replay(edges, x, y, st, tag):
  succ1, pred1, d1, l1 = _state(edges)
  succ0, pred0, d0, l0 = _state(edges)
  present0 = {u for u in d0[1]}
  vals0 = stage_values(succ0, pred0, d0[1], present0)
  H0 = committed(vals0, d0[1], present0)
  succ1[x].remove(y); pred1[y].remove(x)
  lnf_irred.reparent_debug = {}
  try:
    v.bind_dec_dfs_lnf(x, y, 1, succ1, pred1, ((d1[0], d1[1], d1[2]), l1), None)
  finally:
    dbg = lnf_irred.reparent_debug; lnf_irred.reparent_debug = None
  present1 = {u for u in d1[1]}
  if present1 != present0:
    return
  st["ops"] += 1
  vals1, H1 = _canonicity(succ1, pred1, d1, l1, present1, tag)
  ph3 = dbg.get("dec_phase3")
  loopbody = ph3[1] if ph3 else set()
  corrected = ph3[2] if ph3 else set()
  for u in present1:
    h0, k = H0[u], H1[u]
    if k == 0 or k == h0:
      continue
    st["switch"] += 1
    if vals0.get(k) != vals1.get(k):
      continue
    st["kstar"] += 1
    how = ("claimed-ph3" if u in loopbody else
           "lifted-ph4" if ph3 else "no-reparent")
    key = (how, k in corrected)
    st["how"][key] = st["how"].get(key, 0) + 1
    if u in loopbody and l1[1].get(u, 0) != k:
      raise SystemExit("IDENTIFICATION CLAUSE FAILS %s -(%d,%d): v=%d "
                       "claimed at %d, innermost value-unchanged stage %d"
                       % (tag, x, y, u, l1[1].get(u, 0), k))


def _sweep(name, variants, st, cap=None):
  for i, edges in enumerate(variants):
    try:
      succ0, pred0, d0, l0 = _state(edges)
    except Exception:
      st["build_fail"] += 1
      continue
    tree = [(a, b) for (a, b) in edges
            if dfs.do_classify_edge(d0[0], d0[1], a, b) == dfs.TREE_EDGE]
    if cap is not None:
      tree = tree[:cap]
    for (x, y) in tree:
      _replay(edges, x, y, st, "%s#%d" % (name, i))


def main(big):
  st = {"ops": 0, "build_fail": 0, "switch": 0, "kstar": 0, "how": {}}
  _sweep("tpl", (MANDATORY + [e for e, b in zip(OPTIONAL, bits) if b]
                 for bits in itertools.product([0, 1], repeat=len(OPTIONAL))),
         st)
  pool = SILENT_POOL + OPTIONAL
  lim = 8 if big else 4
  _sweep("sil", (MANDATORY + SILENT_BASE + [e for e, b in zip(pool, bits) if b]
                 for bits in itertools.product([0, 1], repeat=len(pool))
                 if sum(bits) <= lim),
         st)
  rng = random.Random(4711)
  def randomized():
    verts = list(range(1, 15))
    for _ in range(6000 if big else 2000):
      edges = list(MANDATORY) + rng.sample(SILENT_BASE + SILENT_POOL,
                                           rng.randint(0, 4))
      for _e in range(rng.randint(1, 6)):
        a, b = rng.choice(verts), rng.choice(verts)
        if a != b and (a, b) not in edges:
          edges.append((a, b))
      yield edges
  _sweep("rnd", randomized(), st, cap=4)
  print("kstar probe: %d deletions replayed (%d skipped builds), "
        "%d innermost switches, %d into value-unchanged stages" %
        (st["ops"], st["build_fail"], st["switch"], st["kstar"]))
  for key in sorted(st["how"]):
    print("  handled by %s (stage %s a rebuild candidate): %d"
          % (key[0], "itself" if key[1] else "NOT", st["how"][key]))
  bad = [k for k in st["how"] if k[0] == "claimed-ph3" and not k[1]]
  if bad:
    raise SystemExit("DANGEROUS HANDLING PRESENT: %s" % bad)
  print("identification-clause corner: ALL OK")


if __name__ == "__main__":
  main("--big" in sys.argv[1:])
