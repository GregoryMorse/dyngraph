module

public import SccReach.Proof.IncBatch2

/-! X19, part 3: the merge loop of the repaired `do_inc_batch_reach_scc` is correct for every order of the roots.

`IM.step` shows that one iteration (`incStep`) preserves the invariant `IM`: the new reach set of the processed root `v` is
exactly the set of vertices reachable in `G` from the vertices of its group (`IM.reach_new`). Soundness uses the invariant for the
alive `z` read by the loop; completeness needs only `subreach[v]` and the `sccs` of the alive components, because the node set of
the Nuutila call is closed under the successors in `G` (`Stage.closed`). -/

namespace SccReach

public section

open Classical

variable {n : Nat}

namespace Stage

variable {G1 G Gin : Digraph n} {st1 : State n} {S0 : VSet n} {sub : SubResult n}

/-- A root `z` of the answer reaches (reflexively) every vertex whose root is in its group. -/
theorem refl_via (c : Stage G1 G st1 S0 (Gin.subGraph S0)) (hok : SubOK Gin S0 sub) {z : Fin n} (hz : z ∈ sub.roots)
    {y : Fin n} (hy : st1.find y ∈ sub.comp z) : G.ReachesRefl z y := by
  have hyS : st1.find y ∈ S0 := hok.comp_sub hz hy
  have h1 := ((hok.comp_eq z hz _).1 hy).2
  have h2 := (c.gs_sameSCC_iff (hok.roots_sub z hz) hyS).1 h1
  have h3 := ((Digraph.sameSCC_iff_mutualRefl _ _ _).1 h2).1
  have h4 := ((Digraph.sameSCC_iff_mutualRefl _ _ _).1 (c.sameSCC_find y)).2
  exact h3.trans h4

end Stage

section step

variable {G1 G Gin : Digraph n} {st1 : State n} {S0 : VSet n} {sub : SubResult n} {lw : Fin n → List (Fin n)}

theorem IM.reach_new (c : Stage G1 G st1 S0 (Gin.subGraph S0)) (hok : SubOK Gin S0 sub)
    {done : List (Fin n)} {s : State n} (h : IM G st1 sub done s) (hdone : ∀ v, v ∈ done → v ∈ sub.roots)
    {v : Fin n} (hv : v ∈ sub.roots) (hvd : v ∉ done) (t : Fin n) :
    (t ∈ s.reach v ∪ sub.subreach v ∪
      VSet.ofPred (fun t => ∃ z, z ∈ sub.subreach v ∧ z ∈ s.dom ∧ t ∈ s.scc z)) ↔
      ∃ u, st1.find u ∈ sub.comp v ∧ G.Reaches u t := by
  have hvS : v ∈ S0 := hok.roots_sub v hv
  have hfv : st1.find v = v := c.root_of_S0 hvS
  have hmemS : ∀ z, z ∈ sub.subreach v → z ∈ S0 := fun z hz =>
    Digraph.subGraph_reaches_mem Gin S0 ((hok.subreach_eq v hv z).1 hz)
  constructor
  · intro ht
    rcases VSet.mem_union.1 ht with ht | ht
    · rcases VSet.mem_union.1 ht with ht | ht
      · rw [h.reach_rest v hvd] at ht
        obtain ⟨u, hu, p⟩ := (c.inv1.reach_eq v (c.S0dom v hvS) t).1 ht
        exact ⟨u, by rw [hu]; exact hok.self_mem hv, p.mono c.le⟩
      · have htS := hmemS t ht
        obtain ⟨a, b, ha, hb, p⟩ := (c.gs_reaches_iff hvS htS).1 ((hok.subreach_eq v hv t).1 ht)
        have hr : G.ReachesRefl b t := c.refl_of_find (hb.trans (c.root_of_S0 htS).symm)
        exact ⟨a, by rw [ha]; exact hok.self_mem hv, p.trans_refl hr⟩
    · obtain ⟨z, hz, hzd, hzt⟩ := VSet.mem_ofPred.1 ht
      have hzS := hmemS z hz
      obtain ⟨a, b, ha, hb, p⟩ := (c.gs_reaches_iff hvS hzS).1 ((hok.subreach_eq v hv z).1 hz)
      refine ⟨a, by rw [ha]; exact hok.self_mem hv, ?_⟩
      by_cases hzdone : z ∈ done
      · have h1 := (h.scc_done z hzdone t).1 hzt
        have h2 := c.refl_via hok (hdone z hzdone) (y := t) h1
        have h3 : G.ReachesRefl b z := c.refl_of_find (hb.trans (c.root_of_S0 hzS).symm)
        exact p.trans_refl (h3.trans h2)
      · rw [h.scc_rest z hzdone] at hzt
        have := (c.inv1.scc_eq z (c.S0dom z hzS) t).1 hzt
        exact p.trans_refl (c.refl_of_find (hb.trans this.symm))
  · rintro ⟨u, hu, p⟩
    have hT : st1.find t ∈ S0 := c.closed_reaches (hok.comp_sub hv hu) p
    have hg1 : Gin.subGraph S0 |>.Reaches (st1.find u) (st1.find t) :=
      (c.gs_reaches_iff (hok.comp_sub hv hu) hT).2 ⟨u, t, rfl, rfl, p⟩
    have hsame := ((hok.comp_eq v hv _).1 hu).2
    have hmr := ((Digraph.sameSCC_iff_mutualRefl _ _ _).1 hsame).1
    have hg2 : (Gin.subGraph S0).Reaches v (st1.find t) := hmr.trans_reaches hg1
    have hT' : st1.find t ∈ sub.subreach v := (hok.subreach_eq v hv _).2 hg2
    refine VSet.mem_union.2 (Or.inr (VSet.mem_ofPred.2 ?_))
    by_cases hal : st1.find t ∈ s.dom
    · refine ⟨st1.find t, hT', hal, ?_⟩
      by_cases hTd : st1.find t ∈ done
      · exact (h.scc_done _ hTd t).2 (hok.self_mem (hdone _ hTd))
      · rw [h.scc_rest _ hTd]
        exact (c.inv1.scc_eq _ (c.S0dom _ hT) t).2 rfl
    · have hdm := (h.dom (st1.find t))
      have hex : ∃ v0, v0 ∈ done ∧ st1.find t ∈ sub.comp v0 ∧ st1.find t ≠ v0 := by
        apply Classical.byContradiction
        intro hn
        apply hal
        refine hdm.2 ⟨c.S0dom _ hT, fun v0 hv0 hc => ?_⟩
        exact Classical.byContradiction fun hne => hn ⟨v0, hv0, hc, hne⟩
      obtain ⟨v0, hv0, hc, _⟩ := hex
      have hv0r := hdone v0 hv0
      have h1 := ((Digraph.sameSCC_iff_mutualRefl _ _ _).1 ((hok.comp_eq v0 hv0r _).1 hc).2).2
      have hg3 : (Gin.subGraph S0).Reaches v v0 := hg2.trans_refl h1
      have hv0d : v0 ∈ s.dom := by
        refine (h.dom v0).2 ⟨c.S0dom _ (hok.roots_sub v0 hv0r), fun v1 hv1 hc1 => ?_⟩
        exact hok.comp_unique hv0r (hdone v1 hv1) (hok.self_mem hv0r) hc1
      exact ⟨v0, (hok.subreach_eq v hv v0).2 hg3, hv0d, (h.scc_done v0 hv0 t).2 hc⟩

theorem IM.step (c : Stage G1 G st1 S0 (Gin.subGraph S0)) (hok : SubOK Gin S0 sub)
    (hlw : ∀ v, v ∈ sub.roots → (lw v).Nodup ∧ ∀ w, w ∈ lw v ↔ w ∈ sub.comp v ∧ w ≠ v)
    {done : List (Fin n)} {s : State n} (h : IM G st1 sub done s) (hdone : ∀ v, v ∈ done → v ∈ sub.roots)
    {v : Fin n} (hv : v ∈ sub.roots) (hvd : v ∉ done) : IM G st1 sub (done ++ [v]) (incStep sub lw s v) := by
  obtain ⟨hnd, hmem⟩ := hlw v hv
  have hvl : v ∉ lw v := fun hh => ((hmem v).1 hh).2 rfl
  have hdisj : ∀ v0, v0 ∈ done → ∀ u, u ∈ sub.comp v0 → u ∈ sub.comp v → False := by
    intro v0 hv0 u hu0 hu
    exact hvd (hok.comp_unique (hdone v0 hv0) hv hu0 hu ▸ hv0)
  have hnotdone : ∀ u, u ∈ sub.comp v → u ∉ done := by
    intro u hu hud
    have hur := hdone u hud
    exact hdisj u hud u (hok.self_mem hur) hu
  have hfind_s : ∀ u, st1.find u ∈ sub.comp v → s.find u = st1.find u := fun u hu =>
    h.find_rest u (fun v0 hv0 hu0 => hdisj v0 hv0 _ hu0 hu)
  have hroot_s : ∀ u, u ∈ sub.comp v → s.find u = u := by
    intro u hu
    have hS := hok.comp_sub hv hu
    have := hfind_s u (by rw [c.root_of_S0 hS]; exact hu)
    rw [this, c.root_of_S0 hS]
  have hfv : s.find v = v := hroot_s v (hok.self_mem hv)
  have hfields := fold_incUnion_fields v (lw v) s
  have hfind : ∀ u, (incStep sub lw s v).find u = if s.find u ∈ lw v then v else s.find u := fun u =>
    fold_incUnion_find v (lw v) hnd hvl s hfv (fun w hw => hroot_s w ((hmem w).1 hw).1) u
  have hdomS : ∀ u, u ∈ sub.comp v → u ∈ s.dom := fun u hu =>
    (h.dom u).2 ⟨c.S0dom _ (hok.comp_sub hv hu), fun v0 hv0 hc => absurd (hdisj v0 hv0 u hc hu) id⟩
  have hdomNew : ∀ r, r ∈ (incStep sub lw s v).dom ↔ (r ∈ s.dom ∧ r ∉ lw v) ∨ r = v := by
    intro r
    show r ∈ (((lw v).foldl (fun a w => (a.union v w).deleteRoot w) s).dom ∪ {v}) ↔ _
    rw [VSet.mem_union, VSet.mem_singleton, hfields.2.2 r]
  have hsccNew : ∀ q, (incStep sub lw s v).scc q =
      if q = v then s.scc v ∪ VSet.ofPred (fun t => ∃ w, w ∈ lw v ∧ t ∈ s.scc w) else s.scc q := by
    intro q
    show (if q = v then _ else ((lw v).foldl (fun a w => (a.union v w).deleteRoot w) s).scc q) = _
    rw [hfields.1]
  have hreachNew : ∀ q, (incStep sub lw s v).reach q =
      if q = v then s.reach v ∪ sub.subreach v ∪
        VSet.ofPred (fun t => ∃ z, z ∈ sub.subreach v ∧ z ∈ s.dom ∧ t ∈ s.scc z) else s.reach q := by
    intro q
    show (if q = v then _ else ((lw v).foldl (fun a w => (a.union v w).deleteRoot w) s).reach q) = _
    rw [hfields.2.1]
  refine
  { find_done := fun v1 hv1 u hu => ?_
    find_rest := fun u hu => ?_
    dom := fun r => ?_
    scc_done := fun v1 hv1 u => ?_
    scc_rest := fun r hr => ?_
    reach_done := fun v1 hv1 t => ?_
    reach_rest := fun r hr => ?_ }
  · rw [hfind u]
    rcases List.mem_append.1 hv1 with hv1 | hv1
    · rw [if_neg, h.find_done v1 hv1 u hu]
      intro hl
      rw [h.find_done v1 hv1 u hu] at hl
      exact hdisj v1 hv1 v1 (hok.self_mem (hdone v1 hv1)) ((hmem v1).1 hl).1
    · have : v1 = v := List.mem_singleton.1 hv1
      subst this
      rw [hfind_s u hu]
      by_cases hl : st1.find u ∈ lw v1
      · rw [if_pos hl]
      · rw [if_neg hl]
        exact Classical.byContradiction fun hne => hl ((hmem _).2 ⟨hu, hne⟩)
  · rw [hfind u]
    have hnot : st1.find u ∉ sub.comp v := fun hh => hu v (List.mem_append_right _ (List.mem_singleton.2 rfl)) hh
    have h1 := h.find_rest u (fun v0 hv0 => hu v0 (List.mem_append_left _ hv0))
    rw [h1, if_neg (fun hl => hnot ((hmem _).1 hl).1)]
  · rw [hdomNew r]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨hr, hrl⟩ | rfl)
      · obtain ⟨hr1, hr2⟩ := (h.dom r).1 hr
        refine ⟨hr1, fun v0 hv0 hc => ?_⟩
        rcases hv0 with hv0 | rfl
        · exact hr2 v0 hv0 hc
        · exact Classical.byContradiction fun hne => hrl ((hmem r).2 ⟨hc, hne⟩)
      · refine ⟨c.S0dom _ (hok.roots_sub r hv), fun v0 hv0 hc => ?_⟩
        rcases hv0 with hv0 | rfl
        · exact absurd (hdisj v0 hv0 r hc (hok.self_mem hv)) id
        · rfl
    · rintro ⟨hr1, hr2⟩
      by_cases hrv : r = v
      · exact Or.inr hrv
      · refine Or.inl ⟨(h.dom r).2 ⟨hr1, fun v0 hv0 hc => hr2 v0 (Or.inl hv0) hc⟩, fun hl => hrv ?_⟩
        exact hr2 v (Or.inr rfl) ((hmem r).1 hl).1
  · rcases List.mem_append.1 hv1 with hv1 | hv1
    · have hne : v1 ≠ v := fun e => hvd (e ▸ hv1)
      rw [hsccNew, if_neg hne]
      exact h.scc_done v1 hv1 u
    · have : v1 = v := List.mem_singleton.1 hv1
      subst this
      rw [hsccNew, if_pos rfl]
      show (u ∈ s.scc v1 ∨ ∃ w, w ∈ lw v1 ∧ u ∈ s.scc w) ↔ _
      rw [h.scc_rest v1 hvd]
      have hv1dom := c.S0dom _ (hok.roots_sub v1 hv)
      rw [c.inv1.scc_eq v1 hv1dom]
      constructor
      · rintro (e | ⟨w, hw, hu⟩)
        · rw [e]; exact hok.self_mem hv
        · rw [h.scc_rest w (hnotdone w ((hmem w).1 hw).1), c.inv1.scc_eq w (c.S0dom _ (hok.comp_sub hv ((hmem w).1 hw).1))] at hu
          rw [hu]; exact ((hmem w).1 hw).1
      · intro hu
        by_cases e : st1.find u = v1
        · exact Or.inl e
        · refine Or.inr ⟨st1.find u, (hmem _).2 ⟨hu, e⟩, ?_⟩
          rw [h.scc_rest _ (hnotdone _ hu), c.inv1.scc_eq _ (c.S0dom _ (hok.comp_sub hv hu))]
  · have hne : r ≠ v := fun e => hr (List.mem_append_right _ (List.mem_singleton.2 e))
    rw [hsccNew, if_neg hne]
    exact h.scc_rest r (fun hh => hr (List.mem_append_left _ hh))
  · rcases List.mem_append.1 hv1 with hv1 | hv1
    · have hne : v1 ≠ v := fun e => hvd (e ▸ hv1)
      rw [hreachNew, if_neg hne]
      exact h.reach_done v1 hv1 t
    · have : v1 = v := List.mem_singleton.1 hv1
      subst this
      rw [hreachNew, if_pos rfl]
      exact IM.reach_new c hok h hdone hv hvd t
  · have hne : r ≠ v := fun e => hr (List.mem_append_right _ (List.mem_singleton.2 e))
    rw [hreachNew, if_neg hne]
    exact h.reach_rest r (fun hh => hr (List.mem_append_left _ hh))

end step

end

end SccReach
