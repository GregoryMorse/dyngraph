module

public import SccReach.Defs
public import SccReach.Update.Delete
public import SccReach.Proof.AddMerge
public import SccReach.Proof.RemoveRefute
public import SccReach.Proof.RemoveRebuild
public import SccReach.Proof.RemovePropagate
public import SccReach.Proof.Oracle

/-! Corrected Algorithm 2, split case and the main theorem (R29).

`PropEnv.split` shows that the state left by the rebuild loop is a valid start for the propagation, with the frozen set
`Z` the old SCC and the seed the external predecessor components (E02). `removeEdgeFix_correct` assembles the five
branches of `RemoveRun`; `removeEdgeFix_exists` shows that a run always exists (the algorithm is never stuck). -/

namespace SccReach

public section

open Classical

/-! ### Graph lemmas -/

namespace Digraph

variable {n : Nat}

/-- Deleting an edge leaves the SCC of any vertex outside the SCC of its endpoint unchanged. -/
theorem sameSCC_delete_outside (G0 : Digraph n) {x y u w : Fin n} (hE : G0.Edge x y) (hu : ¬ G0.SameSCC x u) :
    (G0.deleteEdge x y).SameSCC u w ↔ G0.SameSCC u w := by
  have keep : ∀ a b, G0.Reaches a b → G0.Reaches b a → ¬ G0.SameSCC x a → (G0.deleteEdge x y).Reaches a b := by
    intro a b p q hax
    by_cases h : (G0.deleteEdge x y).Reaches a b
    · exact h
    · obtain ⟨h1, h2⟩ := lost_pair G0 hE p h
      have hxa : G0.ReachesRefl x a :=
        (ReachesRefl.of_reaches (Reaches.edge hE)).trans
          ((h2.mono (le_deleteEdge G0 x y)).trans (ReachesRefl.of_reaches q))
      exact absurd ((sameSCC_iff_mutualRefl _ _ _).2 ⟨hxa, h1.mono (le_deleteEdge G0 x y)⟩) hax
  constructor
  · rintro (rfl | ⟨p, q⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨reaches_deleteEdge_mono G0 x y p, reaches_deleteEdge_mono G0 x y q⟩
  · rintro (rfl | ⟨p, q⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨keep u w p q hu, keep w u q p fun h => hu ?_⟩
      exact sameSCC_trans h (sameSCC_symm (Or.inr ⟨p, q⟩))

/-- Reaching the deleted edge's source is not affected by the deletion. -/
theorem reachesRefl_source_keep (G0 : Digraph n) {x y u : Fin n} (hE : G0.Edge x y)
    (h : G0.ReachesRefl u x) : (G0.deleteEdge x y).ReachesRefl u x := by
  rcases h with rfl | p
  · exact Or.inl rfl
  · by_cases hp : (G0.deleteEdge x y).Reaches u x
    · exact Or.inr hp
    · exact (lost_pair G0 hE p hp).1

end Digraph

/-- A path from a vertex of `C` that ends outside... leaves `C` through an edge, and the prefix up to the exit is kept. -/
theorem reaches_exit' {n : Nat} (G : Digraph n) (C : VSet n) {r : Fin n} (hr : r ∈ C) {t : Fin n}
    (p : G.Reaches r t) :
    t ∈ C ∨ ∃ w z, w ∈ C ∧ z ∉ C ∧ G.Edge w z ∧ G.ReachesRefl r w ∧ G.ReachesRefl z t := by
  induction p with
  | @edge t' e =>
    by_cases ht : t' ∈ C
    · exact Or.inl ht
    · exact Or.inr ⟨r, t', hr, ht, e, Digraph.ReachesRefl.refl G _, Digraph.ReachesRefl.refl G _⟩
  | @tail m t' pr e ih =>
    rcases ih with hm | ⟨w, z, hw, hz, hwz, hrw, hzm⟩
    · by_cases ht : t' ∈ C
      · exact Or.inl ht
      · exact Or.inr ⟨m, t', hm, ht, e, Digraph.ReachesRefl.of_reaches pr, Digraph.ReachesRefl.refl G _⟩
    · exact Or.inr ⟨w, z, hw, hz, hwz, hrw, hzm.trans (Or.inr (Digraph.Reaches.edge e))⟩

/-! ### Lines 1-3: the self-loop -/

/-- Self-loop on a vertex that lies on another cycle: nothing changes (ALG-7 for removal). -/
theorem loopOther_inv {n : Nat} {G0 G : Digraph n} {st : State n} {x : Fin n} (hI : Inv G0 st)
    (hG : G = G0.deleteEdge x x) (h : ¬ (x ∈ st.dom ∧ st.scc x = {x})) : Inv G st := by
  have hex : ∃ w, w ≠ x ∧ w ∈ G0.sccOf x := by
    by_cases hxd : x ∈ st.dom
    · refine Classical.byContradiction fun hno => h ⟨hxd, VSet.ext fun w => ?_⟩
      have hfx : st.find x = x := (hI.dom_iff x).1 hxd
      constructor
      · intro hw
        refine Classical.byContradiction fun hwx => hno ⟨w, hwx, ?_⟩
        have : st.find w = x := (hI.scc_eq x hxd w).1 hw
        exact Digraph.sameSCC_symm ((hI.find_same w x).1 (this.trans hfx.symm))
      · intro hw
        have : w = x := hw
        rw [this]
        exact (hI.scc_eq x hxd x).2 hfx
    · exact ⟨st.find x, fun e => hxd ((hI.dom_iff x).2 e), hI.find_sameSCC x⟩
  have hloop : G.Reaches x x := by
    rw [hG]
    exact (Digraph.reaches_self_delete_loop_iff G0 x).2 hex
  subst hG
  exact hI.of_reaches_iff fun u v =>
    (Digraph.reaches_delete_loop G0 x u v).trans
      ⟨fun hh => hh.1, fun hh => ⟨hh, fun _ _ => hloop⟩⟩

/-- Self-loop on a trivial singleton component: the loop vertex leaves its own reach set. -/
theorem loopTrivial_inv {n : Nat} {G0 G : Digraph n} {st : State n} {x : Fin n} (hI : Inv G0 st)
    (hG : G = G0.deleteEdge x x) (hxd : x ∈ st.dom) (hs : st.scc x = {x}) :
    Inv G (st.setReach x (st.reach x \ {x})) := by
  have hfx : st.find x = x := (hI.dom_iff x).1 hxd
  have hnoloop : ¬ G.Reaches x x := by
    rw [hG, Digraph.reaches_self_delete_loop_iff]
    rintro ⟨w, hw, hmem⟩
    apply hw
    have h1 : st.find w = x := by
      have : st.find w = st.find x := (hI.find_same w x).2 (Digraph.sameSCC_symm hmem)
      rw [this, hfx]
    have : w ∈ st.scc x := (hI.scc_eq x hxd w).2 h1
    rw [hs] at this
    exact this
  have hr : ∀ u v, G.Reaches u v ↔ G0.Reaches u v ∧ ¬ (u = x ∧ v = x) := by
    intro u v
    rw [hG, Digraph.reaches_delete_loop]
    rw [← hG]
    constructor
    · rintro ⟨p, hh⟩
      exact ⟨p, fun ⟨e1, e2⟩ => hnoloop (hh e1 e2)⟩
    · rintro ⟨p, hh⟩
      exact ⟨p, fun e1 e2 => absurd ⟨e1, e2⟩ hh⟩
  have hsc : ∀ u v, G.SameSCC u v ↔ G0.SameSCC u v := by
    intro u v; rw [hG]; exact Digraph.sameSCC_delete_loop G0 x u v
  refine ⟨hI.root_idem, hI.dom_iff, fun v w => (hI.find_same v w).trans (hsc v w).symm, hI.scc_eq, ?_⟩
  intro r hr0 w
  by_cases hrx : r = x
  · subst hrx
    show w ∈ (if r = r then st.reach r \ {r} else st.reach r) ↔ _
    rw [if_pos rfl]
    constructor
    · rintro ⟨hw1, hw⟩
      obtain ⟨v, hv, p⟩ := (hI.reach_eq r hr0 w).1 hw1
      have hvx : v = r := by
        have : v ∈ st.scc r := (hI.scc_eq r hr0 v).2 hv
        rw [hs] at this
        exact this
      subst hvx
      exact ⟨v, hv, (hr v w).2 ⟨p, fun ⟨_, e2⟩ => hw e2⟩⟩
    · rintro ⟨v, hv, p⟩
      have p' := (hr v w).1 p
      have hvx : v = r := by
        have : v ∈ st.scc r := (hI.scc_eq r hr0 v).2 hv
        rw [hs] at this
        exact this
      subst hvx
      exact ⟨(hI.reach_eq v hr0 w).2 ⟨v, hv, p'.1⟩, fun e => p'.2 ⟨rfl, e⟩⟩
  · show w ∈ (if r = x then st.reach x \ {x} else st.reach r) ↔ _
    rw [if_neg hrx, hI.reach_eq r hr0 w]
    constructor
    · rintro ⟨v, hv, p⟩
      have hvx : v ≠ x := fun e => hrx (by rw [← hv, e]; exact hfx)
      exact ⟨v, hv, (hr v w).2 ⟨p, fun ⟨e1, _⟩ => hvx e1⟩⟩
    · rintro ⟨v, hv, p⟩
      exact ⟨v, hv, ((hr v w).1 p).1⟩


/-! ### The state after the rebuild loop is a valid start for the propagation -/

/-- After the rebuild loop of a split, the propagation environment holds with `Z` the old SCC and the external predecessor
components as seed (E02). -/
theorem PropEnv.split {n : Nat} {G0 G : Digraph n} {st st1 : State n} {x y : Fin n} {sub : SubResult n}
    (E : RebuildEnv G0 G st (st.find x) sub) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y)
    (hf : st.find x = st.find y) (R : Rebuilt G st (st.find x) sub st1) :
    PropEnv G0 G x y st1 (st.reach (st.find x) ∪ {st.find x}) (st.scc (st.find x))
      (VSet.ofPred fun r => ∃ w z, w ∈ st.scc (st.find x) ∧ G.Edge z w ∧ z ∉ st.scc (st.find x) ∧
        st1.find z = r) := by
  have hmem : ∀ u, u ∈ st.scc (st.find x) ↔ st.find u = st.find x := E.mem_iff
  have hxS : x ∈ st.scc (st.find x) := (hmem x).2 rfl
  have hyS : y ∈ st.scc (st.find x) := (hmem y).2 hf.symm
  have hle : ∀ a b, G.Edge a b → G0.Edge a b := by
    intro a b e
    rw [hG] at e
    exact (Digraph.le_deleteEdge G0 x y) a b e
  have hG0 : ∀ u v, G.SameSCC u v → G0.SameSCC u v := by
    rintro u v (rfl | ⟨p, q⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨p.mono hle, q.mono hle⟩
  have hlost : ∀ u t, G0.Reaches u t → ¬ G.Reaches u t → G.ReachesRefl u x := by
    intro u t p hl
    have hl' : ¬ (G0.deleteEdge x y).Reaches u t := by rw [← hG]; exact hl
    have := (Digraph.lost_pair G0 hE p hl').1
    rw [← hG] at this
    exact this
  have hsrc : ∀ u, G0.ReachesRefl u x → G.ReachesRefl u x := by
    intro u h
    have := Digraph.reachesRefl_source_keep G0 hE h
    rw [← hG] at this
    exact this
  have hok := E.ok
  have hout : ∀ u, u ∉ st.scc (st.find x) → st1.find u = st.find u := R.find_out
  have hfin := R.find_in
  have hroot_fix : ∀ r, r ∈ sub.roots → st1.find r = r := by
    intro r hr
    obtain ⟨r', hr', hrc, hf'⟩ := hfin r (hok.comp_sub hr (hok.self_mem hr))
    rw [hf']
    exact hok.comp_unique hr' hr hrc (hok.self_mem hr)
  have hS0find : ∀ w, w ∈ st.scc (st.find x) → st1.find w ∈ st.scc (st.find x) := by
    intro w hw
    obtain ⟨r, hr, _, hf'⟩ := hfin w hw
    rw [hf']
    exact hok.roots_sub r hr
  have hnotS0find : ∀ u, u ∉ st.scc (st.find x) → st1.find u ∉ st.scc (st.find x) := by
    intro u hu
    rw [hout u hu]
    exact E.find_out_scc hu
  have hcomp_find : ∀ r, r ∈ sub.roots → ∀ u, u ∈ sub.comp r ↔ st1.find u = r := by
    intro r hr u
    by_cases hu : u ∈ st.scc (st.find x)
    · obtain ⟨r', hr', hur, hf'⟩ := hfin u hu
      constructor
      · intro h
        rw [hf']
        exact hok.comp_unique hr hr' h hur |>.symm
      · intro h
        have : r' = r := hf'.symm.trans h
        rw [← this]
        exact hur
    · constructor
      · intro h
        exact absurd (hok.comp_sub hr h) hu
      · intro h
        exfalso
        apply hnotS0find u hu
        rw [h]
        exact hok.roots_sub r hr
  have hrid : ∀ v, st1.find (st1.find v) = st1.find v := by
    intro v
    by_cases hv : v ∈ st.scc (st.find x)
    · obtain ⟨r, hr, _, hfr⟩ := hfin v hv
      rw [hfr]
      exact hroot_fix r hr
    · rw [hout v hv, hout _ (E.find_out_scc hv)]
      exact E.inv.root_idem v
  have hroots_of_fix : ∀ r, r ∈ st.scc (st.find x) → st1.find r = r → r ∈ sub.roots := by
    intro r hr hfr
    obtain ⟨r', hr', _, hf'⟩ := hfin r hr
    have : r' = r := hf'.symm.trans hfr
    rw [← this]
    exact hr'
  have hfs : ∀ u v, st1.find u = st1.find v ↔ G.SameSCC u v := by
    intro u v
    by_cases hu : u ∈ st.scc (st.find x) <;> by_cases hv : v ∈ st.scc (st.find x)
    · obtain ⟨ru, hru, huc, hfu⟩ := hfin u hu
      obtain ⟨rv, hrv, hvc, hfv⟩ := hfin v hv
      rw [hfu, hfv]
      constructor
      · intro e
        subst e
        have h1 := (hok.mutual_G hru huc)
        have h2 := (hok.mutual_G hru hvc)
        exact (Digraph.sameSCC_iff_mutualRefl _ _ _).2 ⟨h1.2.trans h2.1, h2.2.trans h1.1⟩
      · intro hs
        have hc : st.scc (st.find x) = G0.sccOf (st.find x) := by
          have := E.inv.scc_correct (st.find x)
          rw [E.hc] at this
          exact this
        have hu' : u ∈ G0.sccOf (st.find x) := by rw [← hc]; exact hu
        have hv' : v ∈ G0.sccOf (st.find x) := by rw [← hc]; exact hv
        have hsub := (Digraph.sameSCC_subGraph_iff (fun a b e => hle a b e) (st.find x) hu' hv').1 hs
        rw [← hc] at hsub
        have s1 := ((hok.comp_eq ru hru u).1 huc).2
        have s2 := ((hok.comp_eq rv hrv v).1 hvc).2
        exact hok.roots_unique ru rv hru hrv
          (Digraph.sameSCC_trans s1 (Digraph.sameSCC_trans hsub (Digraph.sameSCC_symm s2)))
    · constructor
      · intro e
        exact absurd (e ▸ hS0find u hu) (hnotS0find v hv)
      · intro hs
        exfalso
        apply hv
        have h0 := hG0 _ _ hs
        have : st.find u = st.find v := (E.inv.find_same u v).2 h0
        exact (hmem v).2 ((this.symm.trans ((hmem u).1 hu)))
    · constructor
      · intro e
        exact absurd (e ▸ hS0find v hv) (hnotS0find u hu)
      · intro hs
        exfalso
        apply hu
        have h0 := hG0 _ _ hs
        have : st.find u = st.find v := (E.inv.find_same u v).2 h0
        exact (hmem u).2 (this.trans ((hmem v).1 hv))
    · rw [hout u hu, hout v hv, E.inv.find_same u v]
      have hxu : ¬ G0.SameSCC x u := fun h => hu ((hmem u).2 (((E.inv.find_same x u).2 h).symm))
      rw [hG, Digraph.sameSCC_delete_outside G0 hE hxu]
  have hdom : ∀ r, r ∈ st1.dom ↔ st1.find r = r := by
    intro r
    refine (R.dom_iff r).trans ⟨?_, ?_⟩
    · rintro (⟨hd, hr0⟩ | hr)
      · rw [hout r hr0]; exact (E.inv.dom_iff r).1 hd
      · exact hroot_fix r hr
    · intro hfr
      by_cases hr0 : r ∈ st.scc (st.find x)
      · exact Or.inr (hroots_of_fix r hr0 hfr)
      · exact Or.inl ⟨(E.inv.dom_iff r).2 (by rw [← hout r hr0]; exact hfr), hr0⟩
  have hfind_iff : ∀ r, r ∉ st.scc (st.find x) → ∀ v, st.find v = r ↔ st1.find v = r := by
    intro r hr v
    by_cases hv : v ∈ st.scc (st.find x)
    · constructor
      · intro h
        exact (hr (by rw [← h, (hmem v).1 hv]; exact E.c_mem)).elim
      · intro h
        exact (hr (by rw [← h]; exact hS0find v hv)).elim
    · rw [hout v hv]
  refine ⟨hG, hE, hrid, hdom, hfs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- scc_eq
    intro r hr w
    rcases (R.dom_iff r).1 hr with ⟨hd, hr0⟩ | hr'
    · rw [R.scc_out r hr0, E.inv.scc_eq r hd w]
      exact hfind_iff r hr0 w
    · rw [R.scc_in r hr']
      exact hcomp_find r hr' w
  · -- R_sub
    intro t ht
    have hyf : G0.ReachesRefl y (st.find x) := by
      have := ((Digraph.sameSCC_iff_mutualRefl _ _ _).1 (E.inv.find_sameSCC y)).1
      rw [← hf] at this
      exact this
    rcases ht with ht | ht
    · rw [hf] at ht
      exact Or.inr ((E.inv.reach_correct y t).1 ht)
    · have h : t = st.find x := ht
      rw [h]
      exact hyf
  · -- R_sup
    intro t ht
    have := E.inv.refl_mem_seed (ht.mono hle)
    rw [← hf] at this
    exact this
  · -- Zconv
    intro t h1 h2
    have hxt : G0.ReachesRefl x t := (Digraph.ReachesRefl.of_reaches (Digraph.Reaches.edge hE)).trans h1
    have hs : G0.SameSCC x t := (Digraph.sameSCC_iff_mutualRefl _ _ _).2 ⟨hxt, h2.mono hle⟩
    exact (hmem t).2 (((E.inv.find_same x t).2 hs).symm)
  · -- Z1
    intro z w hzw hz hwx
    have hxz : G0.SameSCC x z := Digraph.sameSCC_symm ((E.inv.find_same z x).1 ((hmem z).1 hz))
    obtain ⟨m1, _⟩ := (Digraph.sameSCC_iff_mutualRefl _ _ _).1 hxz
    have hxw : G0.ReachesRefl x w :=
      Digraph.ReachesRefl.of_reaches (Digraph.ReachesRefl.tail m1 (hle _ _ hzw))
    have hs : G0.SameSCC x w := (Digraph.sameSCC_iff_mutualRefl _ _ _).2 ⟨hxw, hwx.mono hle⟩
    exact (hmem w).2 (((E.inv.find_same x w).2 hs).symm)
  · -- Z2
    intro z z' hz hs
    have h0 := hG0 _ _ hs
    have : st.find z = st.find z' := (E.inv.find_same z z').2 h0
    exact (hmem z').2 (this.symm.trans ((hmem z).1 hz))
  · -- seedCover
    intro r hr haff
    obtain ⟨hrx, hr0⟩ := haff
    have hp : G.Reaches r x := by
      rcases hrx with e | p
      · exact absurd (e ▸ hxS) hr0
      · exact p
    rcases reaches_exit' G (VSet.ofPred fun u => u ∉ st.scc (st.find x)) hr0 hp with hxC | ⟨w, z, hw, hz, hwz, hrw, _⟩
    · exact absurd hxS hxC
    · have hz' : z ∈ st.scc (st.find x) := Classical.byContradiction fun h => hz h
      refine ⟨st1.find w, ⟨z, w, hz', hwz, hw, rfl⟩, ?_⟩
      exact hrw.trans ((Digraph.sameSCC_iff_mutualRefl _ _ _).1 ((hfs _ _).1 (hrid w).symm)).1
  · -- P0_ok
    rintro q ⟨w, z, hw, hzw, hz, rfl⟩
    refine ⟨hrid z, ?_, hnotS0find z hz⟩
    have hwx : G0.ReachesRefl w x :=
      ((Digraph.sameSCC_iff_mutualRefl _ _ _).1
        (E.inv.find_same w x |>.1 (((hmem w).1 hw).trans ((hmem x).1 hxS).symm))).1
    have h1 : G.ReachesRefl (st1.find z) z :=
      ((Digraph.sameSCC_iff_mutualRefl _ _ _).1 ((hfs _ _).1 (hrid z))).1
    exact h1.trans (Or.inr (Digraph.ReachesRefl.head hzw (hsrc w hwx)))
  · -- O1
    intro r hr haff t
    have hr0 := haff.2
    have hfr : st.find r = r := (hout r hr0).symm.trans hr
    rw [R.reach_out r hr0, E.inv.reach_eq r ((E.inv.dom_iff r).2 hfr) t]
    exact exists_congr fun v => and_congr_left fun _ => hfind_iff r hr0 v
  · -- O2
    intro r hr hnaff t
    by_cases hr0 : r ∈ st.scc (st.find x)
    · have hroots := hroots_of_fix r hr0 hr
      rw [R.reach_in r hroots t]
      exact exists_congr fun v => and_congr_left fun _ => hcomp_find r hroots v
    · have hfr : st.find r = r := (hout r hr0).symm.trans hr
      rw [R.reach_out r hr0, E.inv.reach_eq r ((E.inv.dom_iff r).2 hfr) t]
      constructor
      · rintro ⟨v, hv, p⟩
        have hv' : st1.find v = r := (hfind_iff r hr0 v).1 hv
        refine ⟨v, hv', Classical.byContradiction fun hnot => hnaff ⟨?_, hr0⟩⟩
        have hvx := hlost v t p hnot
        have h1 : G.ReachesRefl r v := by
          rw [← hv']
          exact ((Digraph.sameSCC_iff_mutualRefl _ _ _).1 ((hfs _ _).1 (hrid v))).1
        exact h1.trans hvx
      · rintro ⟨v, hv, p⟩
        exact ⟨v, (hfind_iff r hr0 v).2 hv, p.mono hle⟩


/-! ### The main theorem -/

theorem RVariant.fixed_ne_literal : RVariant.fixed ≠ RVariant.literal := fun h => nomatch h

theorem RebuildEnv.of_split {n : Nat} {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {st : State n} {x y : Fin n}
    (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y) :
    RebuildEnv G0 G st (st.find x) (subRes O G st x) := by
  subst hG
  refine ⟨hI, hI.root_idem x, Digraph.le_deleteEdge G0 x y, ?_, hO.subOK _ _⟩
  intro w z hw hwz hz t p
  have hmem : ∀ u, u ∈ st.scc (st.find x) ↔ st.find u = st.find x :=
    hI.scc_eq _ (hI.find_mem_dom x)
  refine Classical.byContradiction fun h => hz ?_
  obtain ⟨h1, _⟩ := Digraph.lost_pair G0 hE p h
  have hws : G0.SameSCC w x := (hI.find_same w x).1 ((hmem w).1 hw)
  have hxw : G0.ReachesRefl x w := ((Digraph.sameSCC_iff_mutualRefl _ _ _).1 hws).2
  have hxz : G0.ReachesRefl x z :=
    Digraph.ReachesRefl.of_reaches (Digraph.ReachesRefl.tail hxw (Digraph.le_deleteEdge G0 x y _ _ hwz))
  have hs : G0.SameSCC x z :=
    (Digraph.sameSCC_iff_mutualRefl _ _ _).2 ⟨hxz, h1.mono (Digraph.le_deleteEdge G0 x y)⟩
  exact (hmem z).2 (((hI.find_same x z).2 hs).symm)

/-- **Main theorem** (A2-5, COR-5): the corrected Algorithm 2 restores the invariant after the removal of an edge, for
every oracle meeting the contract and every run (every choice at lines 13 and 22). -/
theorem removeEdgeFix_correct {n : Nat} {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {st st2 : State n}
    {x y : Fin n} {c : Cost} (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y)
    (h : RemoveRunFix G O x y st st2 c) : Inv G st2 := by
  cases h with
  | loopTrivial hxy hd hs =>
    subst hxy
    exact loopTrivial_inv hI hG hd hs
  | loopOther hxy hn =>
    subst hxy
    exact loopOther_inv hI hG hn
  | intact hne hf hcard => exact intact_inv hO hI hG hE hne hf hcard
  | split hne hf hcard hreb hsub =>
    have E := RebuildEnv.of_split hO hI hG hE
    have hR := RebuildRun.correct RVariant.fixed_ne_literal E hreb (RI.init E)
    have E2 := PropEnv.split E hG hE hf hR
    obtain ⟨P', V', hP, I⟩ := SubRun.correct E2 hsub (SI.init E2)
    exact SubRun.inv_of_final E2 I hP
  | nosplit hne hf hsub => exact nosplit_inv hI hG hE hf hsub

/-- **Totality**: the corrected Algorithm 2 is never stuck; a run exists for every valid call (A2-7). -/
theorem removeEdgeFix_exists {n : Nat} {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {st : State n}
    {x y : Fin n} (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y) :
    ∃ st2 c, RemoveRunFix G O x y st st2 c := by
  by_cases hxy : x = y
  · by_cases hcond : x ∈ st.dom ∧ st.scc x = {x}
    · exact ⟨_, _, RemoveRun.loopTrivial hxy hcond.1 hcond.2⟩
    · exact ⟨_, _, RemoveRun.loopOther hxy hcond⟩
  · by_cases hf : st.find x = st.find y
    · by_cases hc1 : (subRes O G st x).roots.card = 1
      · exact ⟨st, _, RemoveRun.intact hxy hf hc1⟩
      · have E := RebuildEnv.of_split hO hI hG hE
        obtain ⟨st1, c1, hreb⟩ := RebuildRun.exists RVariant.fixed_ne_literal E _ _ _ _ (Nat.le_refl _) (RI.init E)
        have hR := RebuildRun.correct RVariant.fixed_ne_literal E hreb (RI.init E)
        have E2 := PropEnv.split E hG hE hf hR
        obtain ⟨st2, c2, hsub⟩ := SubRun.exists E2 _ _ _ _ (Nat.le_refl _) (SI.init E2)
        exact ⟨st2, _, RemoveRun.split hxy hf hc1 hreb hsub⟩
    · obtain ⟨st2, c, hsub⟩ := nosplit_exists hI hG hE hf
      exact ⟨st2, _, RemoveRun.nosplit hxy hf hsub⟩

/-- The statement for the verified oracle `simpleOracle` (closing the R25 contract with R29). -/
theorem removeEdgeFix_correct_simple {n : Nat} {G0 G : Digraph n} {st st2 : State n} {x y : Fin n} {c : Cost}
    (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y)
    (h : RemoveRunFix G (simpleOracle : Oracle n) x y st st2 c) : Inv G st2 :=
  removeEdgeFix_correct simpleOracle_good hI hG hE h

theorem removeEdgeFix_exists_simple {n : Nat} {G0 G : Digraph n} {st : State n} {x y : Fin n}
    (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y) :
    ∃ st2 c, RemoveRunFix G (simpleOracle : Oracle n) x y st st2 c :=
  removeEdgeFix_exists simpleOracle_good hI hG hE


/-- The refutation of E02 is not vacuous: with only line 13 repaired, a run of the split branch exists, so the algorithm
terminates with a state for which `removeEdgeMin_not_inv` applies. -/
theorem removeEdgeMin_exists_split {n : Nat} {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {st : State n}
    {x y : Fin n} (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y) (hxy : x ≠ y)
    (hf : st.find x = st.find y) (hc1 : (subRes O G st x).roots.card ≠ 1) :
    ∃ st2 c, RemoveRun RVariant.min G O x y st st2 c := by
  have E := RebuildEnv.of_split hO hI hG hE
  obtain ⟨st1, c1, hreb⟩ := RebuildRun.exists (rv := RVariant.min) (fun h => nomatch h) E _ _ _ _ (Nat.le_refl _) (RI.init E)
  exact ⟨st1, _, RemoveRun.split hxy hf hc1 hreb (SubRun.done (fun v hv => VSet.mem_empty.1 hv))⟩

end

end SccReach
