module

public import SccReach.Proof.DecImpl
public import SccReach.Proof.MemoDFS
public import SccReach.Proof.Worklist

/-! X08: the released deletion `do_dec_reach_scc` with its three loops as machines.

`DecImpl.lean` modelled `check_reach`, `visited` and `reachFrom` by their specifications (`G.Reaches x y`, `VisIn`, `RFSpec`).
Here they are the worklist machines of `Worklist.lean` and `MemoDFS.lean`, run on the successor-list functions that the code
computes from `pred`, `sccs` and `djs_scc`:

* `check_reach` walks `pred[v]` inside `sccs[xcomp]`;
* the `visited` loop uses `{find z : w in sccs[v], z in pred[w], z not in sccs[v]}`;
* `reachFrom` uses `{find z : u in sccs[r], z in pred[u]}`.

A Python set is iterated in some order; the models take lists with the right members (`SccL`, `PredOK`). A key that is not
in `sccs` raises `KeyError` in the code; the models return `[]` there (this case is never reached: all vertices that the
loops visit are roots, see `nbOf_closed`). `DecRunM.correct` and `DecRunM.exists` show that the code restores the invariant
and that a run exists. -/

namespace SccReach

public section

open Classical

variable {n : Nat}

/-- `pred[v]` lists the predecessors of `v` in `G`. -/
@[expose] def PredOK (G : Digraph n) (pr : Fin n → List (Fin n)) : Prop := ∀ z v, z ∈ pr v ↔ G.Edge z v

/-- `sl[v]` lists the members of `sccs[v]` for every key `v`. -/
@[expose] def SccL (s : State n) (sl : Fin n → List (Fin n)) : Prop := ∀ v, v ∈ s.dom → ∀ u, u ∈ sl v ↔ u ∈ s.scc v

/-- `{djs_scc.find(z) for u in sccs[r] for z in pred[u]}`. -/
@[expose] noncomputable def nbOf (s : State n) (pr sl : Fin n → List (Fin n)) (r : Fin n) : List (Fin n) :=
  if r ∈ s.dom then (sl r).flatMap fun u => (pr u).map s.find else []

/-- `(djs_scc.find(z) for w in sccs[v] for z in pred[w] if z not in sccs[v])`. -/
@[expose] noncomputable def upOf (s : State n) (pr sl : Fin n → List (Fin n)) (v : Fin n) : List (Fin n) :=
  if v ∈ s.dom then (sl v).flatMap fun w => ((pr w).filter fun z => decide (z ∉ s.scc v)).map s.find else []

theorem mem_nbOf {s : State n} {pr sl : Fin n → List (Fin n)} {r u : Fin n} :
    u ∈ nbOf s pr sl r ↔ r ∈ s.dom ∧ ∃ w, w ∈ sl r ∧ ∃ z, z ∈ pr w ∧ s.find z = u := by
  unfold nbOf
  by_cases h : r ∈ s.dom
  · rw [if_pos h]
    simp only [List.mem_flatMap, List.mem_map, h, true_and]
  · rw [if_neg h]
    simp only [List.not_mem_nil, false_iff]
    exact fun hh => h hh.1

theorem mem_upOf {s : State n} {pr sl : Fin n → List (Fin n)} {v u : Fin n} :
    u ∈ upOf s pr sl v ↔ v ∈ s.dom ∧ ∃ w, w ∈ sl v ∧ ∃ z, z ∈ pr w ∧ z ∉ s.scc v ∧ s.find z = u := by
  unfold upOf
  by_cases h : v ∈ s.dom
  · rw [if_pos h]
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, h, true_and, and_assoc]
  · rw [if_neg h]
    simp only [List.not_mem_nil, false_iff]
    exact fun hh => h hh.1

section bridge

variable {G : Digraph n} {s : State n} {pr sl : Fin n → List (Fin n)}

theorem mem_nbOf' (fo : FindOK G s) (hp : PredOK G pr) (hs : SccL s sl) {r : Fin n} (hr : r ∈ s.dom) {u : Fin n} :
    u ∈ nbOf s pr sl r ↔ ∃ w z, s.find w = r ∧ G.Edge z w ∧ s.find z = u := by
  rw [mem_nbOf]
  constructor
  · rintro ⟨_, w, hw, z, hz, rfl⟩
    exact ⟨w, z, (fo.scc_eq r hr w).1 ((hs r hr w).1 hw), (hp z w).1 hz, rfl⟩
  · rintro ⟨w, z, hw, hz, rfl⟩
    exact ⟨hr, w, (hs r hr w).2 ((fo.scc_eq r hr w).2 hw), z, (hp z w).2 hz, rfl⟩

theorem mem_upOf' (fo : FindOK G s) (hp : PredOK G pr) (hs : SccL s sl) {v : Fin n} (hv : v ∈ s.dom) {u : Fin n} :
    u ∈ upOf s pr sl v ↔ ∃ w z, w ∈ s.scc v ∧ G.Edge z w ∧ z ∉ s.scc v ∧ s.find z = u := by
  rw [mem_upOf]
  constructor
  · rintro ⟨_, w, hw, z, hz, hn, rfl⟩
    exact ⟨w, z, (hs v hv w).1 hw, (hp z w).1 hz, hn, rfl⟩
  · rintro ⟨w, z, hw, hz, hn, rfl⟩
    exact ⟨hv, w, (hs v hv w).2 hw, z, (hp z w).2 hz, hn, rfl⟩

theorem find_dom (fo : FindOK G s) (a : Fin n) : s.find a ∈ s.dom := (fo.dom_iff _).2 (fo.root_idem a)

/-- Components reaching `r` through the neighbour lists are exactly the components of ancestors. -/
theorem cg_reaches_imp (fo : FindOK G s) (hp : PredOK G pr) (hs : SccL s sl) {r : Fin n} (hr : r ∈ s.dom) {v : Fin n}
    (p : (MemoDFS.cg (nbOf s pr sl)).Reaches r v) : ∃ a b, s.find a = v ∧ s.find b = r ∧ G.Reaches a b := by
  induction p with
  | edge e =>
    obtain ⟨w, z, hw, hz, hzv⟩ := (mem_nbOf' fo hp hs hr).1 ((MemoDFS.cg_edge _ _ _).1 e)
    exact ⟨z, w, hzv, hw, Digraph.Reaches.edge hz⟩
  | @tail m v' pm e ih =>
    obtain ⟨a, b, ha, hb, hab⟩ := ih
    have hm : m ∈ s.dom := (fo.dom_iff m).2 (by rw [← ha]; exact fo.root_idem a)
    obtain ⟨w, z, hw, hz, hzv⟩ := (mem_nbOf' fo hp hs hm).1 ((MemoDFS.cg_edge _ _ _).1 e)
    have hwa : G.ReachesRefl w a := fo.refl_of_find (hw.trans ha.symm)
    exact ⟨z, b, hzv, hb, Digraph.ReachesRefl.head hz (hwa.trans (Or.inr hab))⟩

theorem cg_reaches_conv (fo : FindOK G s) (hp : PredOK G pr) (hs : SccL s sl) {a b : Fin n} (p : G.Reaches a b) :
    (MemoDFS.cg (nbOf s pr sl)).Reaches (s.find b) (s.find a) := by
  induction p with
  | @edge b e =>
    refine Digraph.Reaches.edge ((MemoDFS.cg_edge _ _ _).2 ?_)
    exact (mem_nbOf' fo hp hs (find_dom fo b)).2 ⟨b, a, rfl, e, rfl⟩
  | @tail m b pm e ih =>
    have h1 : (MemoDFS.cg (nbOf s pr sl)).Reaches (s.find b) (s.find m) :=
      Digraph.Reaches.edge ((MemoDFS.cg_edge _ _ _).2
        ((mem_nbOf' fo hp hs (find_dom fo b)).2 ⟨b, m, rfl, e, rfl⟩))
    exact h1.trans ih

theorem cg_reaches_iff (fo : FindOK G s) (hp : PredOK G pr) (hs : SccL s sl) {r : Fin n} (hr : r ∈ s.dom) (v : Fin n) :
    (MemoDFS.cg (nbOf s pr sl)).Reaches r v ↔ ∃ a b, s.find a = v ∧ s.find b = r ∧ G.Reaches a b := by
  constructor
  · exact cg_reaches_imp fo hp hs hr
  · rintro ⟨a, b, rfl, rfl, p⟩
    exact cg_reaches_conv fo hp hs p

/-- The neighbour function of `reachFrom` has no cycle through two distinct components. -/
theorem noCycle (fo : FindOK G s) (hp : PredOK G pr) (hs : SccL s sl) : MemoDFS.NoCycle (nbOf s pr sl) := by
  intro x u hu hru
  have hx : x ∈ s.dom := (mem_nbOf.1 hu).1
  obtain ⟨w, z, hw, hz, hzu⟩ := (mem_nbOf' fo hp hs hx).1 hu
  rcases hru with rfl | p
  · rfl
  · have hud : u ∈ s.dom := (fo.dom_iff u).2 (by rw [← hzu]; exact fo.root_idem z)
    obtain ⟨a, b, ha, hb, hab⟩ := cg_reaches_imp fo hp hs hud p
    have h1 : G.ReachesRefl w a := fo.refl_of_find (hw.trans ha.symm)
    have h2 : G.ReachesRefl b z := fo.refl_of_find (hb.trans hzu.symm)
    have hwz : G.ReachesRefl w z := (h1.trans (Or.inr hab)).trans h2
    have hzw : G.ReachesRefl z w := Or.inr (Digraph.Reaches.edge hz)
    have hsame : G.SameSCC z w := (Digraph.sameSCC_iff_mutualRefl _ _ _).2 ⟨hzw, hwz⟩
    exact hzu.symm.trans (((fo.find_same z w).2 hsame).trans hw)

/-- `reachFrom` read through its specification (at the keys that are roots). -/
theorem rfSpecOn (fo : FindOK G s) (hp : PredOK G pr) (hs : SccL s sl) {Vis Rs : VSet n} {lr : List (Fin n)}
    (hmr : ∀ z, z ∈ lr ↔ z ∈ Rs) (hroot : ∀ z, z ∈ Rs → s.find z = z) {rf' : MemoDFS.RF n}
    (h : MemoDFS.Run (nbOf s pr sl) Vis lr (fun _ => none) rf') : RFSpecOn G s Vis Rs (MemoDFS.Sx rf') := by
  intro z hz v
  have hzd : z ∈ s.dom := (fo.dom_iff z).2 (hroot z hz)
  rw [(MemoDFS.run_spec (noCycle fo hp hs) h z ((hmr z).2 hz)).2 v, cg_reaches_iff fo hp hs hzd]

theorem visIn_root (fo : FindOK G s) {seeds : VSet n} (hseed : ∀ q, q ∈ seeds → s.find q = q) {v : Fin n}
    (h : VisIn G s seeds v) : s.find v = v := by
  induction h with
  | seed hq => exact hseed _ hq
  | up _ _ _ _ _ => exact fo.root_idem _

/-- The `visited` loop computes `VisIn`. -/
theorem clo_iff_visIn (fo : FindOK G s) (hp : PredOK G pr) (hs : SccL s sl) {seeds : VSet n}
    (hseed : ∀ q, q ∈ seeds → s.find q = q) (v : Fin n) : WL.Clo (upOf s pr sl) seeds v ↔ VisIn G s seeds v := by
  constructor
  · intro h
    induction h with
    | seed hq => exact VisIn.seed hq
    | @up v z _ hz ih =>
      obtain ⟨hvd, _⟩ := mem_upOf.1 hz
      obtain ⟨w, z', hw, he, hn, rfl⟩ := (mem_upOf' fo hp hs hvd).1 hz
      exact VisIn.up ih hw he hn
  · intro h
    induction h with
    | seed hq => exact WL.Clo.seed hq
    | @up v z w hv hw he hn ih =>
      have hvd : v ∈ s.dom := (fo.dom_iff v).2 (visIn_root fo hseed hv)
      exact WL.Clo.up ih ((mem_upOf' fo hp hs hvd).2 ⟨w, z, hw, he, hn, rfl⟩)

/-- `check_reach(y)` answers whether `x` reaches `y`. -/
theorem checkReach_iff {G0 : Digraph n} (hp : PredOK G pr) {R : VSet n} (hle : G.Le G0) (hconv : G0.Convex R)
    {x y : Fin n} (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≠ y) {b : Bool} (h : WL.CR pr R x {y} ∅ b) :
    b = true ↔ G.Reaches x y := by
  rw [WL.checkReach_spec h]
  have step1 : ∀ a c, G.Edge a c → a ∈ R → WL.Exp pr R y c → WL.Exp pr R y a := by
    intro a c e ha hc
    by_cases hac : a = c
    · rw [hac]; exact hc
    · exact WL.Exp.step hc ((hp a c).2 e) hac ha
  have back : ∀ a c, (G.subGraph R).Reaches a c → WL.Exp pr R y c → WL.Exp pr R y a := by
    intro a c p
    induction p with
    | @edge c e =>
      intro hc
      obtain ⟨e', ha, _⟩ := (Digraph.edge_subGraph G R a c).1 e
      exact step1 a c e' ha hc
    | @tail m c pm e ih =>
      intro hc
      obtain ⟨e', hm, _⟩ := (Digraph.edge_subGraph G R m c).1 e
      exact ih (step1 m c e' hm hc)
  have fwd : ∀ t, WL.Exp pr R y t → G.ReachesRefl t y := by
    intro t ht
    induction ht with
    | start => exact Digraph.ReachesRefl.refl _ y
    | step _ hw _ _ ih => exact Or.inr (Digraph.ReachesRefl.head ((hp _ _).1 hw) ih)
  constructor
  · intro he
    rcases fwd x he with e | p
    · exact absurd e hxy
    · exact p
  · intro p
    exact back x y (Digraph.reaches_subGraph_of_convex hle hconv hx hy p) WL.Exp.start

end bridge

/-- `rs`-state after the rebuild loop (the state that the three loops read after a split). -/
@[expose] noncomputable abbrev rebuiltSt (O : Oracle n) (G : Digraph n) (st st1 : State n) (x : Fin n) : State n :=
  pyRebuilt st1 (subRes O G st x) (pyRs st x)

/-- `do_dec_reach_scc(x, y, ...)` of the released code with `check_reach`, `visited` and `reachFrom` run as machines.
`pr` is `pred` (after the removal of the edge); the lists `sl`, `lr`, `lv` are the iteration orders of Python sets. -/
inductive DecRunM {n : Nat} (G : Digraph n) (O : Oracle n) (pr : Fin n → List (Fin n)) (x y : Fin n) :
    State n → State n → Prop
  | loopTrivial {st : State n} :
      x = y → x ∈ st.dom → st.scc x = {x} → DecRunM G O pr x y st (st.setReach x (st.reach x \ {y}))
  | loopOther {st : State n} : x = y → ¬ (x ∈ st.dom ∧ st.scc x = {x}) → DecRunM G O pr x y st st
  | intact {st : State n} : x ≠ y → st.find x = st.find y → WL.CR pr (st.scc (st.find x)) x {y} ∅ true →
      DecRunM G O pr x y st st
  | split {st st1 : State n} {c : Cost} {sl : Fin n → List (Fin n)} {Vis : VSet n} {rf : MemoDFS.RF n}
      {lr lv : List (Fin n)} :
      x ≠ y → st.find x = st.find y → WL.CR pr (st.scc (st.find x)) x {y} ∅ false →
      RebuildRun RVariant.fixed G (subRes O G st x) (unmerged st x) (sccOfX st x) (subRes O G st x).roots st1 c →
      SccL (rebuiltSt O G st st1 x) sl →
      WL.Star (upOf (rebuiltSt O G st st1 x) pr sl) ⟨(subRes O G st x).roots, ∅⟩ ⟨∅, Vis⟩ →
      lr.Nodup → lv.Nodup → (∀ z, z ∈ lr ↔ z ∈ splitReachset st x (subRes O G st x)) → (∀ v, v ∈ lv ↔ v ∈ Vis) →
      MemoDFS.Run (nbOf (rebuiltSt O G st st1 x) pr sl) Vis lr (fun _ => none) rf →
      DecRunM G O pr x y st (finalPass (MemoDFS.Sx rf) lr lv (rebuiltSt O G st st1 x))
  | nosplit {st : State n} {sl : Fin n → List (Fin n)} {Vis : VSet n} {rf : MemoDFS.RF n} {lr lv : List (Fin n)} :
      x ≠ y → st.find x ≠ st.find y → SccL st sl →
      WL.Star (upOf st pr sl) ⟨{st.find x}, ∅⟩ ⟨∅, Vis⟩ →
      lr.Nodup → lv.Nodup → (∀ z, z ∈ lr ↔ z ∈ nosplitReachset st y) → (∀ v, v ∈ lv ↔ v ∈ Vis) →
      MemoDFS.Run (nbOf st pr sl) Vis lr (fun _ => none) rf →
      DecRunM G O pr x y st (finalPass (MemoDFS.Sx rf) lr lv st)

section correct

variable {G0 G : Digraph n} {pr : Fin n → List (Fin n)}

theorem Inv.region {st : State n} (hI : Inv G0 st) (x y : Fin n) (hf : st.find x = st.find y) :
    x ∈ st.scc (st.find x) ∧ y ∈ st.scc (st.find x) ∧ G0.Convex (st.scc (st.find x)) := by
  refine ⟨(hI.scc_eq _ (hI.find_mem_dom x) x).2 rfl, (hI.scc_eq _ (hI.find_mem_dom x) y).2 hf.symm, ?_⟩
  rw [hI.scc_correct x]
  exact Digraph.convex_sccOf G0 x

theorem DecCtx.visited_run {x y : Fin n} {s : State n} {seeds Rs : VSet n} {isOld : Fin n → Prop}
    (C : DecCtx G0 G x y s seeds Rs isOld) (hp : PredOK G pr) {sl : Fin n → List (Fin n)} (hs : SccL s sl) {Vis : VSet n}
    {lr lv : List (Fin n)} (hlr : lr.Nodup) (hlv : lv.Nodup) (hmr : ∀ z, z ∈ lr ↔ z ∈ Rs) (hmv : ∀ v, v ∈ lv ↔ v ∈ Vis)
    (hstar : WL.Star (upOf s pr sl) ⟨seeds, ∅⟩ ⟨∅, Vis⟩) {rf : MemoDFS.RF n}
    (hrun : MemoDFS.Run (nbOf s pr sl) Vis lr (fun _ => none) rf) : Inv G (finalPass (MemoDFS.Sx rf) lr lv s) := by
  have hV : ∀ v, v ∈ Vis ↔ VisIn G s seeds v := fun v =>
    (WL.visited_spec hstar v).trans (clo_iff_visIn C.fo hp hs C.seed_root v)
  exact C.final_inv_on hV (rfSpecOn C.fo hp hs hmr C.Rroot hrun) hlr hlv hmr hmv

/-- **Correctness of the released deletion with all loops as machines.** -/
theorem DecRunM.correct {O : Oracle n} (hO : O.Good) (hp : PredOK G pr) {st st2 : State n} {x y : Fin n}
    (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y) (h : DecRunM G O pr x y st st2) : Inv G st2 := by
  have hle : G.Le G0 := by
    intro a b e
    rw [hG] at e
    exact Digraph.le_deleteEdge G0 x y a b e
  cases h with
  | loopTrivial hxy hd hs =>
    subst hxy
    exact loopTrivial_inv hI hG hd hs
  | loopOther hxy hn =>
    subst hxy
    exact loopOther_inv hI hG hn
  | intact hne hf hcr =>
    obtain ⟨hx, hy, hc⟩ := Inv.region hI x y hf
    have hreach := (checkReach_iff hp hle hc hx hy hne hcr).1 rfl
    subst hG
    exact hI.of_reaches_iff fun u v => Digraph.reaches_delete_of_reaches G0 hE hreach u v
  | split hne hf hcr hreb hsl hstar hlr hlv hmr hmv hrun =>
    have E := RebuildEnv.of_split hO hI hG hE
    have hR := RebuildRun.correct RVariant.fixed_ne_literal E hreb (RI.init E)
    exact (splitCtx E hG hE hf hR).visited_run hp hsl hlr hlv hmr hmv hstar hrun
  | nosplit hne hf hsl hstar hlr hlv hmr hmv hrun =>
    exact (nosplitCtx hI hG hE hf).visited_run hp hsl hlr hlv hmr hmv hstar hrun

theorem exists_sccL (s : State n) : ∃ sl : Fin n → List (Fin n), SccL s sl := by
  have h : ∀ v, ∃ l : List (Fin n), l.Nodup ∧ ∀ u, u ∈ l ↔ u ∈ s.scc v := fun v => exists_list (s.scc v)
  exact ⟨fun v => Classical.choose (h v), fun v _ u => (Classical.choose_spec (h v)).2 u⟩

/-- The three loops of a context run to completion, for every iteration order. -/
theorem DecCtx.loops_exist {x y : Fin n} {s : State n} {seeds Rs : VSet n} {isOld : Fin n → Prop}
    (C : DecCtx G0 G x y s seeds Rs isOld) (hp : PredOK G pr) :
    ∃ (sl : Fin n → List (Fin n)) (Vis : VSet n) (rf : MemoDFS.RF n) (lr lv : List (Fin n)),
      SccL s sl ∧ WL.Star (upOf s pr sl) ⟨seeds, ∅⟩ ⟨∅, Vis⟩ ∧ lr.Nodup ∧ lv.Nodup ∧ (∀ z, z ∈ lr ↔ z ∈ Rs) ∧
      (∀ v, v ∈ lv ↔ v ∈ Vis) ∧ MemoDFS.Run (nbOf s pr sl) Vis lr (fun _ => none) rf := by
  obtain ⟨sl, hs⟩ := exists_sccL s
  obtain ⟨Vis, hstar⟩ := WL.visited_halts (upOf s pr sl) seeds _ ⟨seeds, ∅⟩ rfl (WL.VInv.init _ _)
  obtain ⟨lr, hlr, hmr⟩ := exists_list Rs
  obtain ⟨lv, hlv, hmv⟩ := exists_list Vis
  obtain ⟨rf, hrun⟩ := MemoDFS.run_exists (V := Vis) (noCycle C.fo hp hs) lr (fun _ => none) MemoDFS.Inv.init
  exact ⟨sl, Vis, rf, lr, lv, hs, hstar, hlr, hlv, hmr, hmv, hrun⟩

/-- `check_reach(y)` has a run, and its answer is determined. -/
theorem checkReach_exists (hp : PredOK G pr) {st : State n} {x y : Fin n} (hI : Inv G0 st) (hle : G.Le G0)
    (hf : st.find x = st.find y) (hne : x ≠ y) :
    ∃ b, WL.CR pr (st.scc (st.find x)) x {y} ∅ b ∧ (b = true ↔ G.Reaches x y) := by
  obtain ⟨hx, hy, hc⟩ := Inv.region hI x y hf
  obtain ⟨b, hb⟩ := WL.checkReach_halts pr (st.scc (st.find x)) x _ _ {y} ∅ rfl rfl
  exact ⟨b, hb, checkReach_iff hp hle hc hx hy hne hb⟩

/-- **Totality**: a run of the released deletion exists for every valid call. -/
theorem DecRunM.exists {O : Oracle n} (hO : O.Good) (hp : PredOK G pr) {st : State n} {x y : Fin n}
    (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y) : ∃ st2, DecRunM G O pr x y st st2 := by
  have hle : G.Le G0 := by
    intro a b e
    rw [hG] at e
    exact Digraph.le_deleteEdge G0 x y a b e
  by_cases hxy : x = y
  · by_cases hcond : x ∈ st.dom ∧ st.scc x = {x}
    · exact ⟨_, DecRunM.loopTrivial hxy hcond.1 hcond.2⟩
    · exact ⟨_, DecRunM.loopOther hxy hcond⟩
  · by_cases hf : st.find x = st.find y
    · obtain ⟨b, hb, hbiff⟩ := checkReach_exists hp hI hle hf hxy
      cases b with
      | true => exact ⟨st, DecRunM.intact hxy hf hb⟩
      | false =>
        have E := RebuildEnv.of_split hO hI hG hE
        obtain ⟨st1, c1, hreb⟩ := RebuildRun.exists RVariant.fixed_ne_literal E _ _ _ _ (Nat.le_refl _) (RI.init E)
        have hR := RebuildRun.correct RVariant.fixed_ne_literal E hreb (RI.init E)
        obtain ⟨sl, Vis, rf, lr, lv, hs, hstar, hlr, hlv, hmr, hmv, hrun⟩ := (splitCtx E hG hE hf hR).loops_exist hp
        exact ⟨_, DecRunM.split hxy hf hb hreb hs hstar hlr hlv hmr hmv hrun⟩
    · obtain ⟨sl, Vis, rf, lr, lv, hs, hstar, hlr, hlv, hmr, hmv, hrun⟩ := (nosplitCtx hI hG hE hf).loops_exist hp
      exact ⟨_, DecRunM.nosplit hxy hf hs hstar hlr hlv hmr hmv hrun⟩

end correct

end

end SccReach
