module

public import SccReach.Proof.DecPass

/-! X02: the released deletion `do_dec_reach_scc` of `sccreach.py` (identical to the ICAI2026 tag) is correct.

Differences from Algorithm 2 as formalized in `RemoveRun` (divergences of `audit/IMPLEMENTATION_DIVERGENCE.md`):
* the test of lines 4-8 is `check_reach(y)`, a backward search from `y` inside the old component, modelled by its
  specification `G.Reaches x y` (inside a convex component this is the same, `Digraph.reaches_subGraph_of_convex`);
* after a split the new components get `reach = rs ∪ subreach` with `rs = reach[x_c] \ scc[x_c]`, an over-approximation (the
  rebuild loop of `RebuildRun` fixes the union-find, `scc` and `dom`; its `reach` values at the new roots are overwritten);
* instead of the propagation of lines 21-25 the code computes `visited` (ancestor closure, `VisIn`), `reachFrom` (`RFSpec`) and
  runs the subtraction loop of `DecPass.lean` (`finalPass`), whose iteration orders are arbitrary.
`DecRun` is the relation of the released code (costs are not tracked). `DecRun.correct` shows that it restores `Inv`;
`DecRun.exists` shows that it is total. -/

namespace SccReach

public section

open Classical

variable {n : Nat}

theorem Inv.reach_find {G : Digraph n} {st : State n} (hI : Inv G st) {r : Fin n} (hr : st.find r = r) {t : Fin n}
    (ht : t ∈ st.reach r) : st.find t ∈ st.reach r := by
  obtain ⟨u, hu, p⟩ := (hI.reach_eq r ((hI.dom_iff r).2 hr) t).1 ht
  have h1 : G.ReachesRefl t (st.find t) :=
    ((Digraph.sameSCC_iff_mutualRefl _ _ _).1 (hI.find_sameSCC t)).1
  exact (hI.reach_eq r ((hI.dom_iff r).2 hr) _).2 ⟨u, hu, Digraph.Reaches.trans_refl p h1⟩

theorem reaches_subGraph_target {H : Digraph n} {S : VSet n} {a b : Fin n} (p : (H.subGraph S).Reaches a b) : b ∈ S := by
  induction p with
  | edge e => exact ((Digraph.edge_subGraph H S _ _).1 e).2.2
  | tail _ e _ => exact ((Digraph.edge_subGraph H S _ _).1 e).2.2

/-- Lists without repetition listing the members of a set. -/
theorem exists_list (A : VSet n) : ∃ l : List (Fin n), l.Nodup ∧ ∀ v, v ∈ l ↔ v ∈ A := by
  refine ⟨(List.finRange n).filter fun v => decide (v ∈ A), (List.nodup_finRange n).filter _, ?_⟩
  intro v
  simp

/-! ### The context of the final loop -/

/-- What `do_dec_reach_scc` has established when it reaches the final loop. `seeds` is `allpreds`, `Rs` is `reachset`,
`isOld r` says that the root `r` is an old component whose `reach` is the old one. -/
structure DecCtx (G0 G : Digraph n) (x y : Fin n) (s : State n) (seeds Rs : VSet n) (isOld : Fin n → Prop) : Prop where
  hG : G = G0.deleteEdge x y
  hE : G0.Edge x y
  fo : FindOK G s
  seed_root : ∀ q, q ∈ seeds → s.find q = q
  seed_x : s.find x ∈ seeds
  Rroot : ∀ z, z ∈ Rs → s.find z = z
  cover : ∀ t, G.ReachesRefl y t → s.find t ∈ Rs
  old : ∀ r, s.find r = r → isOld r → ∀ t, t ∈ s.reach r ↔ ∃ u, s.find u = r ∧ G0.Reaches u t
  new_seed : ∀ r, s.find r = r → ¬ isOld r → r ∈ seeds
  newH2 : ∀ r, s.find r = r → ¬ isOld r → ∀ t, (∃ u, s.find u = r ∧ G.Reaches u t) → t ∈ s.reach r
  newH3 : ∀ r, s.find r = r → ¬ isOld r → ∀ t, t ∈ s.reach r → ¬ (∃ u, s.find u = r ∧ G.Reaches u t) →
    s.find t ∈ Rs
  newH4 : ∀ r, s.find r = r → ¬ isOld r → ∀ t, t ∈ s.reach r → s.find t ∈ s.reach r

theorem DecCtx.passHyp {G0 G : Digraph n} {x y : Fin n} {s : State n} {seeds Rs : VSet n} {isOld : Fin n → Prop}
    (C : DecCtx G0 G x y s seeds Rs isOld) : PassHyp G s (VSet.ofPred (VisIn G s seeds)) Rs := by
  have hG := C.hG
  have hE := C.hE
  have hlost : ∀ u t, G0.Reaches u t → ¬ G.Reaches u t → G.ReachesRefl u x ∧ G.ReachesRefl y t := by
    intro u t p hl
    have hl' : ¬ (G0.deleteEdge x y).Reaches u t := by rw [← hG]; exact hl
    have := Digraph.lost_pair G0 hE p hl'
    rw [← hG] at this
    exact this
  have hle : ∀ a b, G.Edge a b → G0.Edge a b := by
    intro a b e
    rw [hG] at e
    exact (Digraph.le_deleteEdge G0 x y) a b e
  have hmono : ∀ u t, G.Reaches u t → G0.Reaches u t := fun u t p => p.mono hle
  refine ⟨C.fo, C.Rroot, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr hrV t
    have hold : isOld r := Classical.byContradiction fun h => hrV (VisIn.seed (C.new_seed r hr h))
    rw [C.old r hr hold t]
    constructor
    · rintro ⟨u, hu, p⟩
      refine ⟨u, hu, Classical.byContradiction fun hn => hrV ?_⟩
      have h1 := (hlost u t p hn).1
      exact (C.fo.visIn_iff C.seed_root r).2 ⟨s.find x, C.seed_x, u, x, hu, rfl, h1⟩
    · rintro ⟨u, hu, p⟩
      exact ⟨u, hu, hmono u t p⟩
  · intro r hr _ t ⟨u, hu, p⟩
    by_cases hold : isOld r
    · exact (C.old r hr hold t).2 ⟨u, hu, hmono u t p⟩
    · exact C.newH2 r hr hold t ⟨u, hu, p⟩
  · intro r hr _ t ht hnT
    by_cases hold : isOld r
    · obtain ⟨u, hu, p⟩ := (C.old r hr hold t).1 ht
      exact C.cover t (hlost u t p fun q => hnT ⟨u, hu, q⟩).2
    · exact C.newH3 r hr hold t ht hnT
  · intro r hr t ht
    by_cases hold : isOld r
    · obtain ⟨u, hu, p⟩ := (C.old r hr hold t).1 ht
      have h1 : G.ReachesRefl t (s.find t) :=
        ((Digraph.sameSCC_iff_mutualRefl _ _ _).1 ((C.fo.find_same _ _).1 (C.fo.root_idem t).symm)).1
      exact (C.old r hr hold (s.find t)).2 ⟨u, hu, Digraph.Reaches.trans_refl p (h1.mono hle)⟩
    · exact C.newH4 r hr hold t ht
  · intro v hv
    have : VisIn G s seeds v := hv
    induction this with
    | seed h => exact C.seed_root _ h
    | up _ _ _ _ _ => exact C.fo.root_idem _

theorem DecCtx.final_inv {G0 G : Digraph n} {x y : Fin n} {s : State n} {seeds Rs : VSet n} {isOld : Fin n → Prop}
    (C : DecCtx G0 G x y s seeds Rs isOld) {rf : Fin n → VSet n}
    (hrf : RFSpec G s (VSet.ofPred (VisIn G s seeds)) rf) {lr lv : List (Fin n)} (hlr : lr.Nodup) (hlv : lv.Nodup)
    (hmr : ∀ z, z ∈ lr ↔ z ∈ Rs) (hmv : ∀ v, v ∈ lv ↔ VisIn G s seeds v) : Inv G (finalPass rf lr lv s) :=
  finalPass_inv C.passHyp (hrf.on Rs) hlr hlv hmr hmv

/-- The variant with the specification of `reachFrom` required only at the keys that are read. -/
theorem DecCtx.final_inv_on {G0 G : Digraph n} {x y : Fin n} {s : State n} {seeds Rs : VSet n} {isOld : Fin n → Prop}
    (C : DecCtx G0 G x y s seeds Rs isOld) {V : VSet n} (hV : ∀ v, v ∈ V ↔ VisIn G s seeds v) {rf : Fin n → VSet n}
    (hrf : RFSpecOn G s V Rs rf) {lr lv : List (Fin n)} (hlr : lr.Nodup) (hlv : lv.Nodup)
    (hmr : ∀ z, z ∈ lr ↔ z ∈ Rs) (hmv : ∀ v, v ∈ lv ↔ v ∈ V) : Inv G (finalPass rf lr lv s) := by
  have hVe : V = VSet.ofPred (VisIn G s seeds) := VSet.ext fun v => (hV v).trans VSet.mem_ofPred.symm
  subst hVe
  exact finalPass_inv C.passHyp hrf hlr hlv hmr (fun v => (hmv v).trans VSet.mem_ofPred)

/-- The specification of the memoised search has a solution (the set it describes). -/
theorem RFSpec.exists (G : Digraph n) (s : State n) (V : VSet n) : ∃ rf, RFSpec G s V rf :=
  ⟨fun z => VSet.ofPred fun v => v ∈ V ∧ ∃ a b, s.find a = v ∧ s.find b = z ∧ G.Reaches a b, fun _ _ => Iff.rfl⟩

/-! ### The algorithm -/

/-- `rs = reach[x_c] - sccs[x_c]`. -/
abbrev pyRs (st : State n) (x : Fin n) : VSet n := st.reach (st.find x) \ st.scc (st.find x)

/-- The state after the rebuild loop of the released code: union-find, `scc` and `dom` as in `RebuildRun`, and
`reach[v] = rs | subreach[v]` for every new root `v`. -/
@[expose] noncomputable def pyRebuilt (st1 : State n) (sub : SubResult n) (rs : VSet n) : State n :=
  { st1 with reach := fun r => if r ∈ sub.roots then rs ∪ sub.subreach r else st1.reach r }

/-- `reachset` after a split: the old roots among `rs`, and the new roots. -/
@[expose] def splitReachset (st : State n) (x : Fin n) (sub : SubResult n) : VSet n :=
  VSet.ofPred fun z => (z ∈ pyRs st x ∧ st.find z = z) ∨ z ∈ sub.roots

/-- `reachset` without a split: `ycomp` and the roots in `reach[ycomp]`. -/
@[expose] def nosplitReachset (st : State n) (y : Fin n) : VSet n :=
  VSet.ofPred fun z => z = st.find y ∨ (z ∈ st.reach (st.find y) ∧ st.find z = z)

/-- `do_dec_reach_scc(x, y, ...)` of the released code, after the edge `(x, y)` has been removed (`G` is the graph
without it); `O` is the oracle for `nuutila_reach_scc`. -/
inductive DecRun {n : Nat} (G : Digraph n) (O : Oracle n) (x y : Fin n) : State n → State n → Prop
  | loopTrivial {st : State n} :
      x = y → x ∈ st.dom → st.scc x = {x} → DecRun G O x y st (st.setReach x (st.reach x \ {y}))
  | loopOther {st : State n} : x = y → ¬ (x ∈ st.dom ∧ st.scc x = {x}) → DecRun G O x y st st
  | intact {st : State n} : x ≠ y → st.find x = st.find y → G.Reaches x y → DecRun G O x y st st
  | split {st st1 : State n} {c : Cost} {rf : Fin n → VSet n} {lr lv : List (Fin n)} :
      x ≠ y → st.find x = st.find y → ¬ G.Reaches x y →
      RebuildRun RVariant.fixed G (subRes O G st x) (unmerged st x) (sccOfX st x) (subRes O G st x).roots st1 c →
      RFSpec G (pyRebuilt st1 (subRes O G st x) (pyRs st x))
        (VSet.ofPred (VisIn G (pyRebuilt st1 (subRes O G st x) (pyRs st x)) (subRes O G st x).roots)) rf →
      lr.Nodup → lv.Nodup → (∀ z, z ∈ lr ↔ z ∈ splitReachset st x (subRes O G st x)) →
      (∀ v, v ∈ lv ↔ VisIn G (pyRebuilt st1 (subRes O G st x) (pyRs st x)) (subRes O G st x).roots v) →
      DecRun G O x y st (finalPass rf lr lv (pyRebuilt st1 (subRes O G st x) (pyRs st x)))
  | nosplit {st : State n} {rf : Fin n → VSet n} {lr lv : List (Fin n)} :
      x ≠ y → st.find x ≠ st.find y →
      RFSpec G st (VSet.ofPred (VisIn G st {st.find x})) rf →
      lr.Nodup → lv.Nodup → (∀ z, z ∈ lr ↔ z ∈ nosplitReachset st y) → (∀ v, v ∈ lv ↔ VisIn G st {st.find x} v) →
      DecRun G O x y st (finalPass rf lr lv st)

/-! ### The context after a split -/

theorem splitCtx {G0 G : Digraph n} {st st1 : State n} {x y : Fin n} {sub : SubResult n}
    (E : RebuildEnv G0 G st (st.find x) sub) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y)
    (hf : st.find x = st.find y) (R : Rebuilt G st (st.find x) sub st1) :
    DecCtx G0 G x y (pyRebuilt st1 sub (pyRs st x)) sub.roots (splitReachset st x sub) (fun r => r ∉ sub.roots) := by
  have PE := PropEnv.split E hG hE hf R
  have hI : Inv G0 st := E.inv
  have hcr : st.find (st.find x) = st.find x := E.hc
  have hmem : ∀ u, u ∈ st.scc (st.find x) ↔ st.find u = st.find x := E.mem_iff
  have hle : ∀ a b, G.Edge a b → G0.Edge a b := E.le
  have hrootsS : ∀ r, r ∈ sub.roots → r ∈ st.scc (st.find x) := fun r hr => E.ok.comp_sub hr (E.ok.self_mem hr)
  have hxS : x ∈ st.scc (st.find x) := (hmem x).2 rfl
  have hyS : y ∈ st.scc (st.find x) := (hmem y).2 hf.symm
  have hsreach_new : ∀ r, r ∈ sub.roots → ∀ t,
      t ∈ (pyRebuilt st1 sub (pyRs st x)).reach r ↔ t ∈ pyRs st x ∨ t ∈ sub.subreach r := by
    intro r hr t
    show t ∈ (if r ∈ sub.roots then pyRs st x ∪ sub.subreach r else st1.reach r) ↔ _
    rw [if_pos hr]
    exact Iff.rfl
  have hsreach_old : ∀ r, r ∉ sub.roots → (pyRebuilt st1 sub (pyRs st x)).reach r = st1.reach r := by
    intro r hr
    show (if r ∈ sub.roots then pyRs st x ∪ sub.subreach r else st1.reach r) = _
    rw [if_neg hr]
  have hrs : ∀ t, t ∈ pyRs st x → st.find t ∈ pyRs st x ∧ st.find (st.find t) = st.find t := by
    intro t ht
    obtain ⟨h1, h2⟩ := ht
    refine ⟨⟨hI.reach_find hcr h1, fun hin => h2 ?_⟩, hI.root_idem t⟩
    exact (hmem t).2 ((hI.root_idem t).symm.trans ((hmem _).1 hin))
  have hroot_cls : ∀ r, st1.find r = r → r ∈ sub.roots ∨ (st.find r = r ∧ r ∉ st.scc (st.find x)) := by
    intro r hr
    rcases (R.dom_iff r).1 ((PE.dom_iff r).2 hr) with ⟨hd, hn⟩ | h
    · exact Or.inr ⟨(hI.dom_iff r).1 hd, hn⟩
    · exact Or.inl h
  have hfind_iff : ∀ r, r ∉ st.scc (st.find x) → ∀ v, st.find v = r ↔ st1.find v = r := by
    intro r hr v
    by_cases hv : v ∈ st.scc (st.find x)
    · constructor
      · intro h
        exact (hr (by rw [← h, (hmem v).1 hv]; exact (hmem _).2 hcr)).elim
      · intro h
        obtain ⟨r', hr', _, hfr'⟩ := R.find_in v hv
        exact (hr (by rw [← h, hfr']; exact hrootsS r' hr')).elim
    · rw [R.find_out v hv]
  have hfS : ∀ w, w ∈ st.scc (st.find x) → st1.find w ∈ sub.roots ∧ w ∈ sub.comp (st1.find w) := by
    intro w hw
    obtain ⟨r, hr, hwr, hfr⟩ := R.find_in w hw
    rw [hfr]
    exact ⟨hr, hwr⟩
  refine ⟨hG, hE, ⟨PE.root_idem, PE.dom_iff, PE.find_same, PE.scc_eq⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    exact (PE.dom_iff q).1 ((R.dom_iff q).2 (Or.inr hq))
  · exact (hfS x hxS).1
  · rintro z (⟨hz1, hz2⟩ | hz)
    · exact (R.find_out z hz1.2).trans hz2
    · exact (PE.dom_iff z).1 ((R.dom_iff z).2 (Or.inr hz))
  · intro t hyt
    by_cases htS : t ∈ st.scc (st.find x)
    · exact Or.inr (hfS t htS).1
    · left
      rcases hyt with rfl | p
      · exact absurd hyS htS
      · have h1 : t ∈ st.reach (st.find x) := by
          rw [hf]
          exact (hI.reach_correct y t).2 (p.mono hle)
        have := hrs t ⟨h1, htS⟩
        show st1.find t ∈ pyRs st x ∧ st.find (st1.find t) = st1.find t
        rw [R.find_out t htS]
        exact this
  · intro r hr hrn t
    rcases hroot_cls r hr with h | ⟨hfr, hrS⟩
    · exact absurd h hrn
    · have hrd : st.find r = r := hfr
      show t ∈ (pyRebuilt st1 sub (pyRs st x)).reach r ↔ _
      rw [hsreach_old r hrn, R.reach_out r hrS, hI.reach_eq r ((hI.dom_iff r).2 hrd) t]
      exact exists_congr fun v => and_congr_left fun _ => hfind_iff r hrS v
  · intro r _ hn
    exact Classical.byContradiction fun h => hn h
  · intro r hr hn t ⟨u, hu, p⟩
    have hrR : r ∈ sub.roots := Classical.byContradiction fun h => hn h
    have huS : u ∈ st.scc (st.find x) := by
      refine Classical.byContradiction fun hno => ?_
      have h1 : st1.find u = st.find u := R.find_out u hno
      have h2 := E.find_out_scc hno
      apply h2
      rw [← h1]
      have hu' : st1.find u = r := hu
      rw [hu']
      exact hrootsS r hrR
    obtain ⟨hs1, hs2⟩ := hfS u huS
    have hur : u ∈ sub.comp r := by
      have hu' : st1.find u = r := hu
      rw [hu'] at hs2
      exact hs2
    have hru : G.ReachesRefl r u := (E.ok.mutual_G hrR hur).1
    have hrt : G.Reaches r t := Digraph.ReachesRefl.trans_reaches hru p
    refine (hsreach_new r hrR t).2 ?_
    by_cases htS : t ∈ st.scc (st.find x)
    · right
      exact (E.ok.subreach_eq r hrR t).2
        (Digraph.reaches_subGraph_of_convex E.le E.convex (hrootsS r hrR) htS hrt)
    · left
      refine ⟨?_, htS⟩
      have : st.find u = st.find x := (hmem u).1 huS
      rw [← this]
      exact (hI.reach_correct u t).2 (p.mono hle)
  · intro r hr hn t ht hnT
    have hrR : r ∈ sub.roots := Classical.byContradiction fun h => hn h
    rcases (hsreach_new r hrR t).1 ht with h | h
    · have htS : t ∉ st.scc (st.find x) := h.2
      show st1.find t ∈ pyRs st x ∧ st.find (st1.find t) = st1.find t ∨ st1.find t ∈ sub.roots
      left
      rw [R.find_out t htS]
      exact hrs t h
    · exfalso
      exact hnT ⟨r, hr, ((E.ok.subreach_eq r hrR t).1 h).mono (Digraph.le_subGraph G _)⟩
  · intro r hr hn t ht
    have hrR : r ∈ sub.roots := Classical.byContradiction fun h => hn h
    show st1.find t ∈ (pyRebuilt st1 sub (pyRs st x)).reach r
    rcases (hsreach_new r hrR t).1 ht with h | h
    · have htS : t ∉ st.scc (st.find x) := h.2
      rw [R.find_out t htS]
      exact (hsreach_new r hrR _).2 (Or.inl (hrs t h).1)
    · have hp := (E.ok.subreach_eq r hrR t).1 h
      have htS : t ∈ st.scc (st.find x) := reaches_subGraph_target hp
      obtain ⟨hr', hc⟩ := hfS t htS
      refine (hsreach_new r hrR _).2 (Or.inr ((E.ok.subreach_eq r hrR _).2 ?_))
      have hs := ((E.ok.comp_eq _ hr' t).1 hc).2
      exact Digraph.Reaches.trans_refl hp ((Digraph.sameSCC_iff_mutualRefl _ _ _).1 hs).2

/-! ### The context without a split -/

theorem nosplitCtx {G0 G : Digraph n} {st : State n} {x y : Fin n} (hI : Inv G0 st) (hG : G = G0.deleteEdge x y)
    (hE : G0.Edge x y) (hf : st.find x ≠ st.find y) :
    DecCtx G0 G x y st {st.find x} (nosplitReachset st y) (fun _ => True) := by
  have PE := PropEnv.nosplit hI hG hE hf
  have hle : ∀ a b, G.Edge a b → G0.Edge a b := by
    intro a b e
    rw [hG] at e
    exact (Digraph.le_deleteEdge G0 x y) a b e
  refine ⟨hG, hE, ⟨PE.root_idem, PE.dom_iff, PE.find_same, PE.scc_eq⟩, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have : q = st.find x := hq
    rw [this]
    exact hI.root_idem x
  · rintro z (rfl | ⟨_, hz⟩)
    · exact hI.root_idem y
    · exact hz
  · intro t hyt
    rcases hyt with rfl | p
    · exact Or.inl rfl
    · have h1 : t ∈ st.reach (st.find y) := (hI.reach_correct y t).2 (p.mono hle)
      exact Or.inr ⟨hI.reach_find (hI.root_idem y) h1, hI.root_idem t⟩
  · intro r hr _ t
    exact hI.reach_eq r ((hI.dom_iff r).2 hr) t
  · intro r _ hn
    exact absurd trivial hn
  · intro r _ hn
    exact absurd trivial hn
  · intro r _ hn
    exact absurd trivial hn
  · intro r _ hn
    exact absurd trivial hn

/-! ### Correctness and totality -/

/-- **Correctness of the released deletion** (X02): for every oracle meeting the contract and every run (every iteration
order of the loops), `do_dec_reach_scc` restores the invariant after the removal of an edge. -/
theorem DecRun.correct {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {st st2 : State n} {x y : Fin n}
    (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y) (h : DecRun G O x y st st2) : Inv G st2 := by
  cases h with
  | loopTrivial hxy hd hs =>
    subst hxy
    exact loopTrivial_inv hI hG hd hs
  | loopOther hxy hn =>
    subst hxy
    exact loopOther_inv hI hG hn
  | intact hne hf hreach =>
    subst hG
    exact hI.of_reaches_iff fun u v => Digraph.reaches_delete_of_reaches G0 hE hreach u v
  | split hne hf hnr hreb hrf hlr hlv hmr hmv =>
    have E := RebuildEnv.of_split hO hI hG hE
    have hR := RebuildRun.correct RVariant.fixed_ne_literal E hreb (RI.init E)
    exact (splitCtx E hG hE hf hR).final_inv hrf hlr hlv hmr hmv
  | nosplit hne hf hrf hlr hlv hmr hmv =>
    exact (nosplitCtx hI hG hE hf).final_inv hrf hlr hlv hmr hmv

/-- **Totality**: a run of the released deletion exists for every valid call. -/
theorem DecRun.exists {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {st : State n} {x y : Fin n}
    (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y) : ∃ st2, DecRun G O x y st st2 := by
  by_cases hxy : x = y
  · by_cases hcond : x ∈ st.dom ∧ st.scc x = {x}
    · exact ⟨_, DecRun.loopTrivial hxy hcond.1 hcond.2⟩
    · exact ⟨_, DecRun.loopOther hxy hcond⟩
  · by_cases hf : st.find x = st.find y
    · by_cases hr : G.Reaches x y
      · exact ⟨st, DecRun.intact hxy hf hr⟩
      · have E := RebuildEnv.of_split hO hI hG hE
        obtain ⟨st1, c1, hreb⟩ := RebuildRun.exists RVariant.fixed_ne_literal E _ _ _ _ (Nat.le_refl _) (RI.init E)
        obtain ⟨rf, hrf⟩ := RFSpec.exists G (pyRebuilt st1 (subRes O G st x) (pyRs st x))
          (VSet.ofPred (VisIn G (pyRebuilt st1 (subRes O G st x) (pyRs st x)) (subRes O G st x).roots))
        obtain ⟨lr, hlr, hmr⟩ := exists_list (splitReachset st x (subRes O G st x))
        obtain ⟨lv, hlv, hmv⟩ := exists_list
          (VSet.ofPred (VisIn G (pyRebuilt st1 (subRes O G st x) (pyRs st x)) (subRes O G st x).roots))
        exact ⟨_, DecRun.split hxy hf hr hreb hrf hlr hlv hmr hmv⟩
    · obtain ⟨rf, hrf⟩ := RFSpec.exists G st (VSet.ofPred (VisIn G st {st.find x}))
      obtain ⟨lr, hlr, hmr⟩ := exists_list (nosplitReachset st y)
      obtain ⟨lv, hlv, hmv⟩ := exists_list (VSet.ofPred (VisIn G st {st.find x}))
      exact ⟨_, DecRun.nosplit hxy hf hrf hlr hlv hmr hmv⟩

end

end SccReach
