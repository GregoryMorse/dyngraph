"""Machine checks for the repair-pass (R-round) closed forms -- the
foundations for discharging R1 and R3--R5:

(1) SET-ONLY LOCALITY: a stage's value (header-ness, body, records) is a
    function of the subtree SET T(h) and the edge set alone -- the interior
    tree shape is irrelevant (immediate from the body and record
    identities).  Checked: across every replayed restructuring update, any
    stage whose subtree set and incident edges are unchanged keeps its
    exact value.
(2) RESTRUCTURING LOCALIZATION: for a tree-adopting insertion (x,y), every
    stage whose value differs lies in the post-repair T(y) or among y's
    J'-ancestors; the DFS layer's re-hung set M is inside the post-repair
    T(y) (D3'); for a tree-edge deletion, every changed stage lies in the
    moved set (the pre-deletion T(y)) or among the ancestors-or-self of
    the deletion source x (paper thm:rlocdel -- provable from jungle
    validity plus D3), and every re-hung vertex lands inside the
    post-state T(nca(x,y)) unless y roots at the virtual root (contract
    clause D6, checked parents-only).
(3) CANDIDATE COMPLETENESS (the R1/R2 shape): whenever the irreducible
    repair pass runs (ops fully delegated to the reducible fast path are
    the red companion's proved territory and are skipped), every changed
    stage inside the repair subtree lies in the Phase-1 candidate set
    (captured via lnf_irred.reparent_debug), up to the stages the
    dispatch's root-path phases correct (y resp. the nca and its
    ancestors); and every vertex whose committed header changed is covered
    by the new bodies of candidate/ancestor stages.
(4) CONTRACT CLAUSE D5 (leaver subtree-locality of adoption): for a
    tree-adopting insertion and every stage h that keeps its tree parent
    and lies outside T'(y), {y}, and y's J'-ancestors: no vertex enters
    T(h), and every vertex leaving T(h) neither reaches h within the
    pre-state T(h) in G nor is a G-predecessor of a vertex that does.
    Checked LNF-independently (parents + subtree-local reachability).
(5) PER-PHASE CLOSED FORMS (R3--R5): at the captured phase boundaries,
    R3: the Phase-2 detachment assigns each candidate w the first
        non-candidate element of w's pre-state committed chain that is a
        J'-ancestor of nca_{J'}(w, H_pre[w]) -- the static form, checked
        against the dynamic single-skip assignment;
    R4: at every corrected stage, the direct children collected by the
        Phase-3 rebuild equal the final direct children;
    R5: (deletion) the Phase-4 output equals the Phase-3 state with every
        visited stale pointer (header in corrected, holder not in the
        rebuilt bodies) lifted past corrected, no stale pointer escapes
        the Phase-4 cone, and every stale vertex reaches the deletion
        source or a departed mover within its stage's pre-state subtree
        under the post edge set -- the two witness classes that make the
        mover-seeded cone provably complete (paper thm:r5(iii)).
(6) PHASE-1 STRUCTURE BACKING THE R3 PROOF (paper lem:candint):
    (B)-fire completeness: every candidate whose pre-header link lost
        tree ancestry has its full (B)-collection -- the pre-header and
        both tree paths up to (exclusive of) their nca -- inside the
        candidate set (the scan-completeness consequence);
    candidate-interval: every pre-chain element strictly before a
        candidate's static target is itself a candidate.
(7) SINK THEOREM (paper thm:sink, formerly conjecture obl:r1): on BOTH
    sides, every changed stage h that gains body members entering from
    outside its pre-state subtree, with no Phase-1 symptom firing at h
    itself, has an element of its own pre-state committed chain that
    BECOMES A MEMBER of the grown stage -- hence lies in T'(h) minus h, the
    chain sink the straddle lemma proves is collected.  (The proof: the
    witness cycles live inside T'(h) and pre-exist; the minimum
    pre-discovery vertex of their union is a pre-state stage of h by the
    jungle white-path lemma.)  The insertion sweep additionally reports
    the R-a/R-b trichotomy as before.

Values are computed from the paper's closed forms (reach within the
subtree set; predecessors outside the subtree), not from the maintained
state, so the checks are oracle-independent; the maintained end state is
separately compared against the offline oracle by every replay suite.
Exit is nonzero on any failure.
"""
import os, random, sys
_root = str(__import__("pathlib").Path(__file__).resolve().parents[2])
sys.path.insert(0, _root)
sys.path.insert(0, os.path.join(_root, "lnf"))
import dfs
import lnf_irred
import lnf_verify as v
from probe_body_identity import _state, _subtree, _reach_within

def stage_values(succ, pred, dfs_int, verts):
  out = {}
  for h in verts:
    Th = _subtree(dfs_int, h, verts)
    R = _reach_within(succ, Th, h)
    hdr = R != {h}
    recs = {(u, w) for u in R - {h} for w in pred.get(u, ()) if w not in Th} \
           if hdr else frozenset()
    out[h] = (hdr, frozenset(R), frozenset(recs))
  return out

def committed(vals, dfs_int, verts):
  H = {}
  for w in verts:
    cands = [h for h in verts if h != w and dfs.do_isAncestor(dfs_int, h, w)
             and w in vals[h][1]]
    H[w] = max(cands, key=lambda h: dfs_int[h][0]) if cands else 0
  return H

def _prechain(H, w):
  out, c = [], H.get(w, 0)
  while c != 0:
    out.append(c); c = H.get(c, 0)
  return out

def _r3_static(w, Hpre, cand, d1):
  h0 = Hpre.get(w, 0)
  if h0 == 0: return 0
  lca = d1[0].lca(w, h0)
  if lca is None: lca = 0
  for c in _prechain(Hpre, w):
    if lca != 0 and not dfs.do_isAncestor(d1[1], c, lca): continue
    if c in cand: continue
    return c
  return 0

def _ancpath(d1, w, lca):
  out, c = [], w
  while c is not None and c != 0:
    out.append(c)
    if c == lca: break
    c = d1[0].pred.get(c)
  return out

def _check_cand_lemmas(cand, Hpre, d1, tag2, counts):
  isanc = lambda a, b: a in d1[1] and b in d1[1] and dfs.do_isAncestor(d1[1], a, b)
  for u in cand:
    h0 = Hpre.get(u, 0)
    if h0 == 0 or u not in d1[1] or h0 not in d1[1]: continue
    if not isanc(h0, u):
      lca = d1[0].lca(u, h0)
      coll = ({u, h0} | set(_ancpath(d1, u, lca)) | set(_ancpath(d1, h0, lca))) - {lca}
      if coll - cand:
        raise SystemExit("B-FIRE COMPLETENESS FAILS %s u=%d: %s uncollected"
                         % (tag2, u, sorted(coll - cand)))
      counts["bc"] += 1
    static = _r3_static(u, Hpre, cand, d1)
    for z in _prechain(Hpre, u):
      if z == static: break
      if z not in cand:
        raise SystemExit("CANDIDATE-INTERVAL FAILS %s u=%d z=%d static=%d"
                         % (tag2, u, z, static))
    counts["cc"] += 1

def _check_phases(dbg, keys, Hpre, Hfin, d1, present, tag2, counts):
  cand = dbg[keys[0]]
  _check_cand_lemmas(cand, Hpre, d1, tag2, counts)
  if keys[1] in dbg:
    H2, _wl = dbg[keys[1]]
    for w in cand:
      want = _r3_static(w, Hpre, cand, d1)
      if H2.get(w, 0) != want:
        raise SystemExit("R3 STATIC FORM FAILS %s w=%d: got=%s want=%s"
                         % (tag2, w, H2.get(w, 0), want))
      counts["r3"] += 1
  if keys[2] not in dbg: return
  H3, loopbody, corrected = dbg[keys[2]]
  for w in corrected:
    got = {u for u in present if H3.get(u, 0) == w and u in loopbody}
    fin = {u for u in present if Hfin.get(u, 0) == w}
    if got != fin:
      raise SystemExit("R4 CHILD SET FAILS %s w=%d: phase3=%s final=%s"
                       % (tag2, w, sorted(got), sorted(fin)))
    counts["r4"] += 1
  if "inc_phase4" in dbg:
    # insertion-side normalization sweep (paper thm:r5ins): the post-sweep map
    # is the Phase-3 map with exactly the stale pointers lifted past corrected;
    # a stale vertex outside the swept subtree would show up here as unlifted
    # (the containment claim is machine-checked, not assumed)
    H4 = dbg["inc_phase4"]
    for u in present:
      if u not in loopbody and H3.get(u, 0) in corrected:
        o = H3.get(u, 0)
        while o in corrected: o = H3.get(o, 0)
        want = o
        counts["r5"] += 1
      else:
        want = H3.get(u, 0)
      if H4.get(u, 0) != want:
        raise SystemExit("R5-INS LIFT FAILS %s u=%d: H3=%s H4=%s want=%s"
                         % (tag2, u, H3.get(u, 0), H4.get(u, 0), want))
  if "dec_phase4" not in dbg: return
  H4, visited = dbg["dec_phase4"]
  for u in present:
    stale = u not in loopbody and H3.get(u, 0) in corrected
    if stale and u not in visited:
      raise SystemExit("R5 STALE POINTER ESCAPES CONE %s u=%d" % (tag2, u))
    if stale:
      o = H3.get(u, 0)
      while o in corrected: o = H3.get(o, 0)
      want = o
      counts["r5"] += 1
    else:
      want = H3.get(u, 0)
    if H4.get(u, 0) != want:
      raise SystemExit("R5 LIFT FAILS %s u=%d: H3=%s H4=%s want=%s"
                       % (tag2, u, H3.get(u, 0), H4.get(u, 0), want))

def _check_climb_fires(dbg, d1, vals1, H1, present, tag2, counts):
  # normalized partial climb (paper lem:normclimb): every break-clause fire is
  # validated against the offline construction.  Read-through case: the lift
  # target o must be the vertex's post-state innermost stage (the value-
  # unchanged stage the construction reads through).  Bare case: no surviving
  # stage strictly inside the rebuilt stage's subtree may contain the vertex.
  for side, xs, o, head in dbg.get("climb_fires", ()):
    if xs not in present or head not in d1[1]: continue
    inside = o != 0 and o != head and o in d1[1] \
             and dfs.do_isAncestor(d1[1], head, o)
    if inside:
      if H1.get(xs, 0) != o:
        raise SystemExit("NORMALIZED READ-THROUGH FAILS %s side=%s xs=%d "
                         "o=%d oracle=%s" % (tag2, side, xs, o, H1.get(xs, 0)))
      counts["nr"] += 1
    else:
      bad = [h for h in present
             if h != xs and h != head and h in d1[1] and vals1[h][0]
             and dfs.do_isAncestor(d1[1], head, h) and xs in vals1[h][1]]
      if bad:
        raise SystemExit("BARE-REPRESENTATIVE READ FAILS %s side=%s xs=%d "
                         "head=%d inner stages=%s"
                         % (tag2, side, xs, head, sorted(bad)))
      counts["nb"] += 1

def _check_set_locality(sub0, sub1, pred0, pred1, vals0, vals1, verts, tag):
  for h in verts:
    if sub0[h] != sub1[h]: continue
    ins0 = {(w, u) for u in sub0[h] for w in pred0.get(u, ())}
    ins1 = {(w, u) for u in sub1[h] for w in pred1.get(u, ())}
    if ins0 == ins1 and vals0[h] != vals1[h]:
      raise SystemExit("SET LOCALITY FAILS %s h=%d" % (tag, h))

def sweep_insert(n, masks, tag):
  verts = list(range(1, n + 1))
  pairs = [(a, b) for a in verts for b in verts if a != b]
  checked, delegated, moved_many = 0, 0, 0
  counts = {"r3": 0, "r4": 0, "r5": 0, "bc": 0, "cc": 0, "nr": 0, "nb": 0}
  d5, ns = [0], [0, 0]
  for mask in masks:
    edges = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
    succ0, pred0, d0, l0 = _state(edges)
    present0 = {u for u in verts if u in d0[1]}
    pre_parent = dict(d0[0].pred)
    int0 = {k: tuple(val) for k, val in d0[1].items()}
    sub0 = {h: frozenset(_subtree(d0[1], h, present0)) for h in present0}
    vals0 = stage_values(succ0, pred0, d0[1], present0)
    H0 = committed(vals0, d0[1], present0)
    for (x, y) in pairs:
      if (x, y) in edges: continue
      succ1, pred1, d1, l1 = _state(edges)
      Hpre = dict(l1[1])
      Epre = {k: {vv: set(ws) for vv, ws in l1[3][k].items()} for k in l1[3]}
      lnf_irred.reparent_debug = {}
      try:
        v._lnf_seq_add(succ1, pred1, d1, l1, x, y)
      finally:
        dbg = lnf_irred.reparent_debug; lnf_irred.reparent_debug = None
      present1 = {u for u in verts if u in d1[1]}
      if present1 != present0: continue
      int1 = {k: tuple(val) for k, val in d1[1].items()}
      if all(int1.get(k) == int0.get(k) for k in present1): continue
      if d1[0].pred.get(y) != x: continue
      tag2 = "%s mask=%d +(%d,%d)" % (tag, mask, x, y)
      sub1 = {h: frozenset(_subtree(d1[1], h, present1)) for h in present1}
      vals1 = stage_values(succ1, pred1, d1[1], present1)
      _check_set_locality(sub0, sub1, pred0, pred1, vals0, vals1, present1, tag2)
      Ty = sub1[y]
      anc_y = {h for h in present1 if h != y and dfs.do_isAncestor(d1[1], h, y)}
      moved = {w for w in present1 if d1[0].pred.get(w) != pre_parent.get(w)}
      if not moved <= (set(Ty) | {y}):
        raise SystemExit("D3' FAILS %s: moved=%s" % (tag2, sorted(moved)))
      if len(moved) > 1: moved_many += 1
      claim = set(Ty) | {y} | anc_y
      for h in present1:
        if h in moved or h in claim or sub0[h] == sub1[h]: continue
        if sub1[h] - sub0[h]:
          raise SystemExit("D5 GAIN FAILS %s h=%d: %s entered"
                           % (tag2, h, sorted(sub1[h] - sub0[h])))
        lost = sub0[h] - sub1[h]
        R = set(vals0[h][1])
        if lost & R:
          raise SystemExit("D5 LEAVER-MEMBER FAILS %s h=%d: %s"
                           % (tag2, h, sorted(lost & R)))
        if any(w in lost for u in R - {h} for w in pred0.get(u, ())):
          raise SystemExit("D5 LEAVER-PRED FAILS %s h=%d" % (tag2, h))
        d5[0] += 1
      diff = {h for h in present1 if vals0[h] != vals1[h]}
      if diff - (set(Ty) | anc_y):
        raise SystemExit("INS LOCALIZATION FAILS %s: %s outside T'(y)+anc"
                         % (tag2, sorted(diff - (set(Ty) | anc_y))))
      if "inc_allentries" not in dbg:
        delegated += 1  # reducible fast path handled it (red companion)
        continue
      cand = dbg["inc_allentries"]
      if (diff & set(Ty)) - cand - {y}:
        raise SystemExit("R1 CANDIDATES INCOMPLETE %s: %s not collected"
                         % (tag2, sorted((diff & set(Ty)) - cand - {y})))
      H1 = committed(vals1, d1[1], present1)
      claimed = set(cand) | anc_y | {y}
      for h in (set(cand) | anc_y | {y}): claimed |= vals1[h][1]
      badh = {w for w in present1 if H0[w] != H1[w]} - claimed
      if badh:
        raise SystemExit("R1 H-COVERAGE FAILS %s: %s" % (tag2, sorted(badh)))
      isanc1 = lambda a, b: a in d1[1] and b in d1[1] and dfs.do_isAncestor(d1[1], a, b)
      for h in (diff & set(Ty)) - {y}:
        newmem = {m for m in vals1[h][1] if m not in vals0[h][1]
                  and m not in sub0.get(h, frozenset())}
        if not newmem: continue
        hk = Hpre.get(h, 0)
        at_h = hk != 0 and not isanc1(hk, h)
        for ventry, ws in Epre.get(h, {}).items():
          if any(isanc1(h, w2) for w2 in ws) or not isanc1(h, ventry): at_h = True
        if at_h: continue
        # sink theorem (paper thm:sink): some element of h's pre-chain becomes
        # a member of the grown stage -- hence lies in T'(h)\{h}, a chain sink
        sunk = set(_prechain(Hpre, h)) & (set(vals1[h][1]) - set(vals0[h][1]))
        if not sunk:
          raise SystemExit("SINK THEOREM FAILS %s h=%d (no chain element "
                           "became a member)" % (tag2, h))
        Th = set(sub1[h])
        inside = lambda z: z in Th and z != h
        ra = any(inside(z) for z in _prechain(Hpre, h))
        rb = False
        for m in newmem:
          chain = [m] + _prechain(Hpre, m)
          for i in range(len(chain) - 1):
            z, k2 = chain[i], chain[i + 1]
            if inside(z) and not inside(k2) and k2 != h and not isanc1(k2, z):
              rb = True
            elif not inside(z) and z != h and inside(k2):
              rb = True
        if not (ra or rb):
          raise SystemExit("R1 NEW-SEED TRICHOTOMY FAILS %s h=%d" % (tag2, h))
        ns[0] += 1
        if ra: ns[1] += 1
      _check_phases(dbg, ("inc_allentries", "inc_phase2", "inc_phase3"),
                    Hpre, l1[1], d1, present1, tag2, counts)
      _check_climb_fires(dbg, d1, vals1, H1, present1, tag2, counts)
      for u in present1:
        if l1[1].get(u, 0) != H1.get(u, 0):
          raise SystemExit("FINAL POINTER FAILS %s u=%d: maintained=%s "
                           "oracle=%s" % (tag2, u, l1[1].get(u, 0),
                                          H1.get(u, 0)))
      checked += 1
  print("repair-pass insertion: %s, %d adopting ops exact (%d with |M|>1; "
        "%d delegated to the reducible path; R3/R4 forms %d/%d exact; "
        "B-fire/candidate-interval %d/%d exact; D5 leaver-locality %d "
        "outside shrink events clean; new-seed trichotomy %d cases, "
        "%d chain-sink; %d stale pointers normalized; climb fires "
        "%d read-through/%d bare, all construction-exact; final pointers "
        "oracle-equal)"
        % (tag, checked, moved_many, delegated, counts["r3"], counts["r4"],
           counts["bc"], counts["cc"], d5[0], ns[0], ns[1], counts["r5"],
           counts["nr"], counts["nb"]))

def _reaches(src, dst, succ, allowed):
  if src in dst: return True
  seen, stack = {src}, [src]
  while stack:
    u = stack.pop()
    for t in succ.get(u, ()):
      if t in dst: return True
      if t in allowed and t not in seen:
        seen.add(t); stack.append(t)
  return False

def sweep_delete(n, masks, tag):
  verts = list(range(1, n + 1))
  pairs = [(a, b) for a in verts for b in verts if a != b]
  checked, delegated = 0, 0
  counts = {"r3": 0, "r4": 0, "r5": 0, "bc": 0, "cc": 0, "nr": 0, "nb": 0}
  ns, wc = [0, 0], [0, 0]
  for mask in masks:
    edges = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
    succ0, pred0, d0, l0 = _state(edges)
    present0 = {u for u in verts if u in d0[1]}
    sub0 = {h: frozenset(_subtree(d0[1], h, present0)) for h in present0}
    vals0 = stage_values(succ0, pred0, d0[1], present0)
    for (x, y) in edges:
      succ1, pred1, d1, l1 = _state(edges)
      if dfs.do_classify_edge(d1[0], d1[1], x, y) != dfs.TREE_EDGE: continue
      moved_pre = set(d1[0].subTree(y))
      pre_parent = dict(d1[0].pred)
      succ1[x].remove(y); pred1[y].remove(x)
      Hpre = dict(l1[1])
      Epre = {k: {vv: set(ws) for vv, ws in l1[3][k].items()} for k in l1[3]}
      lnf_irred.reparent_debug = {}
      try:
        v.bind_dec_dfs_lnf(x, y, 1, succ1, pred1, ((d1[0], d1[1], d1[2]), l1), None)
      finally:
        dbg = lnf_irred.reparent_debug; lnf_irred.reparent_debug = None
      present1 = {u for u in verts if u in d1[1]}
      if present1 != present0: continue
      tag2 = "%s mask=%d -(%d,%d)" % (tag, mask, x, y)
      sub1 = {h: frozenset(_subtree(d1[1], h, present1)) for h in present1}
      vals1 = stage_values(succ1, pred1, d1[1], present1)
      _check_set_locality(sub0, sub1, pred0, pred1, vals0, vals1, present1, tag2)
      diff = {h for h in present1 if vals0[h] != vals1[h]}
      isanc1 = lambda a, b: a in d1[1] and b in d1[1] and dfs.do_isAncestor(d1[1], a, b)
      # sharp localization (paper thm:rlocdel): changed stages are movers or
      # ancestors-or-self of the deletion source x -- from jungle validity
      # (no forward-cross) and D3 alone
      ancx = {h for h in present1 if isanc1(h, x)}
      if diff - moved_pre - ancx:
        raise SystemExit("DEL SHARP LOCALIZATION FAILS %s: %s"
                         % (tag2, sorted(diff - moved_pre - ancx)))
      # contract clause D6 (parents-only): every re-hung vertex lands inside
      # the post-state T(nca(x,y)), or y roots at the virtual root and the
      # repair locus is the whole jungle
      movers = {u for u in present1 if d1[0].pred.get(u) != pre_parent.get(u)}
      top = d1[0].lca(x, y)
      if top not in (None, 0):
        Ttop = set(sub1.get(top, frozenset()))
        if movers - Ttop:
          raise SystemExit("D6 FAILS %s: movers %s outside T'(top=%d)"
                           % (tag2, sorted(movers - Ttop), top))
      if "dec_allentries" not in dbg:
        delegated += 1
        continue
      cand = dbg["dec_allentries"]
      if diff - cand - ancx:
        raise SystemExit("R2 CANDIDATES INCOMPLETE %s: %s not collected"
                         % (tag2, sorted(diff - cand - ancx)))
      # deletion-side new-seed cases: sink theorem + trichotomy (mirror of
      # the insertion side; the theorem's proof is side-agnostic)
      for h in diff:
        newmem = {m for m in vals1[h][1] if m not in vals0[h][1]
                  and m not in sub0.get(h, frozenset())}
        if not newmem: continue
        hk = Hpre.get(h, 0)
        at_h = hk != 0 and not isanc1(hk, h)
        for ventry, ws in Epre.get(h, {}).items():
          if any(isanc1(h, w2) for w2 in ws) or not isanc1(h, ventry): at_h = True
        if at_h: continue
        sunk = set(_prechain(Hpre, h)) & (set(vals1[h][1]) - set(vals0[h][1]))
        if not sunk:
          raise SystemExit("DEL SINK THEOREM FAILS %s h=%d" % (tag2, h))
        Th = set(sub1[h])
        if not any(z in Th and z != h for z in _prechain(Hpre, h)):
          raise SystemExit("DEL NEW-SEED CHAIN-SINK FAILS %s h=%d" % (tag2, h))
        ns[0] += 1
        ns[1] += 1
      _check_phases(dbg, ("dec_allentries", "dec_phase2", "dec_phase3"),
                    Hpre, l1[1], d1, present1, tag2, counts)
      # stale witness classes (paper thm:r5(iii)): every stale vertex reaches
      # the deletion source x or a departed mover within the pre-state T(w)
      # under the post edge set -- the two cone seeds
      if "dec_phase3" in dbg:
        H3, loopbody, corrected = dbg["dec_phase3"]
        for u in present1:
          if u in loopbody or H3.get(u, 0) not in corrected: continue
          w = H3.get(u, 0)
          Tw = set(sub0.get(w, frozenset()))
          if _reaches(u, {x} | (movers & Tw), succ1, Tw): wc[0] += 1
          else:
            raise SystemExit("STALE WITNESS CLASS FAILS %s u=%d w=%d"
                             % (tag2, u, w))
      H1 = committed(vals1, d1[1], present1)
      _check_climb_fires(dbg, d1, vals1, H1, present1, tag2, counts)
      for u in present1:
        if l1[1].get(u, 0) != H1.get(u, 0):
          raise SystemExit("FINAL POINTER FAILS %s u=%d: maintained=%s "
                           "oracle=%s" % (tag2, u, l1[1].get(u, 0),
                                          H1.get(u, 0)))
      checked += 1
  print("repair-pass deletion: %s, %d tree deletions exact (%d delegated to "
        "the reducible path; R3/R4 forms %d/%d exact, B-fire/candidate-"
        "interval %d/%d exact, %d stale pointers lifted in-cone, %d in "
        "witness classes; new-seed sink theorem %d cases, %d chain-sink; "
        "climb fires %d read-through/%d bare, all construction-exact; "
        "final pointers oracle-equal)"
        % (tag, checked, delegated, counts["r3"], counts["r4"],
           counts["bc"], counts["cc"], counts["r5"], wc[0], ns[0], ns[1],
           counts["nr"], counts["nb"]))

def main(big=False):
  sweep_insert(3, range(2 ** 6), "n=3 complete")
  rng = random.Random(10)
  sweep_insert(4, rng.sample(range(2 ** 12), 1200 if big else 600), "n=4 seeded sample")
  rng = random.Random(20)
  sweep_insert(5, rng.sample(range(2 ** 20), 500 if big else 200), "n=5 seeded sample")
  sweep_delete(3, range(2 ** 6), "n=3 complete")
  rng = random.Random(11)
  sweep_delete(4, rng.sample(range(2 ** 12), 1200 if big else 600), "n=4 seeded sample")
  rng = random.Random(21)
  sweep_delete(5, rng.sample(range(2 ** 20), 500 if big else 200), "n=5 seeded sample")
  print("probe_repair_pass: ALL OK")

if __name__ == "__main__":
  main("--big" in sys.argv)
