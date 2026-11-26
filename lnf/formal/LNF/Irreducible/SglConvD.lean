module

public import LNF.Irreducible.SglConvC

public section

/-! The Steensgaard-to-SGL converter (round M04, part 4): the cluster lists.

`cl_iff` (P2d): the specification cluster list `SpecCl h u` holds exactly when `u` is flattened to the anchor
`h` and no touched vertex re-adopts it as a body element.  The proof goes through

* `specCl_nospec`: a listed vertex has no specification parent;
* `specCl_flAnc`: a listed vertex is flattened to its header;
* `flAnc_specCl`: a flattened vertex without specification parent is listed;
* `flAnc_spec_touched`: a flattened vertex's specification parent, if any, is touched. -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

namespace SglCtx

variable {g : SglCtx}
variable {S0 : Nat → Prop} {A S : Nat → Prop}

/-- A listed vertex has no specification parent. -/
theorem specCl_nospec {h u : Nat} (hs : g.SpecCl h u) : ∀ x, ¬ g.SpecPar x u := by
  obtain ⟨hm, hmin, hne, hcu, p1, a, am, la, ha, ca⟩ := hs
  intro x sp
  have um : u ∈ g.verts := g.cmp_mem hm hcu
  have xm : x ∈ g.verts := specPar_mem um sp
  have lt : g.lv x < g.lv u := nl_lv xm sp.1
  by_cases c1 : g.lv x < g.lv h
  · have c : g.Cmp (g.lv x + 1) u h :=
      sccJ_symm (sccJ_mono (by omega) hcu)
    have h1 := sp.2.2 h c
    have h2 := hmin.2 u hcu
    exact hne (Option.some.inj (g.C.jungle.pre_injective _ _ (Nat.le_antisymm h2 h1))).symm
  · rcases p1 with lu | ⟨jlt, imin, noNL⟩
    · omega
    · by_cases c2 : g.lv x = g.lv h
      · exact noNL x xm c2 sp.1
      · have gt : g.lv h < g.lv x := by omega
        have cx : g.Cmp (g.lv h + 1) u x := sccJ_symm (sccJ_mono gt (g.nl_cmp xm um sp.1))
        have h1 := imin.2 x cx
        have h2 := g.anc_pre_le (dom_anc (g.anc u um) (nl_dom sp.1))
        have xu : x ≠ u := fun e => sp.1.1 e.symm
        have := prn_lt_of_le_ne h2 xu
        omega

theorem specCl_flAnc (hT0 : 0 ∉ g.verts) (par : Nat → Option Nat)
    (hP : ∀ z p, g.SteenPar z p → par z = p) {h u : Nat} (hs : g.SpecCl h u) : g.FlAnc par u h := by
  obtain ⟨hm, hmin, hne, hcu, p1, a, am, la, ha, ca⟩ := hs
  have um : u ∈ g.verts := g.cmp_mem hm hcu
  obtain ⟨A, S, ⟨S0, hT, hs⟩, hext⟩ := levelscc_is_region hm
    ⟨h, a, sccJ_refl (Nat.le_refl _), ca, fun e => ha e.symm⟩ ⟨h, rfl, sccJ_refl (Nat.le_refl _)⟩
  obtain ⟨ph, D⟩ := steen_regH hT hs
  have hI := steen_inv hT hs
  have hS : S h := (hext h).2 (sccJ_refl (Nat.le_refl _))
  have hSmin : g.IsMin S h := ⟨hS, fun s hs' => hmin.2 s ((hext s).1 hs')⟩
  have uS : S u := (hext u).2 hcu
  obtain ⟨c, hst, hpc, Sc⟩ := par_in_region hT par hP D uS
    (fun q hq => by
      have := g.isMin_unique hq hSmin
      rw [this]; exact hne)
  have cc : g.Cmp (g.lv h) h c := (hext c).1 Sc
  have ge : g.lv h ≤ g.lv c := cc.2.1
  have le : g.lv c ≤ g.lv h := by
    rcases p1 with lu | ⟨jlt, imin, noNL⟩
    · have := hst.le
      omega
    · refine Classical.byContradiction fun nle => ?_
      have gt : g.lv h < g.lv c := by omega
      have cu : g.Cmp (g.lv h + 1) u c := sccJ_symm (sccJ_mono gt hst.cmp)
      have h1 := imin.2 c cu
      have h2 := hst.pre_lt
      omega
  have lc : g.lv c = g.lv h := by omega
  rw [flAnc_iff hT0 par hP]
  refine ⟨c, hpc, ?_, ?_⟩
  · rw [lc]
    exact (topLv_congr cc).1 ⟨h, a, sccJ_refl (Nat.le_refl _), ca, fun e => ha e.symm, rfl, la⟩
  · rw [lc]
    have set_eq : ∀ w, g.Cmp (g.lv h) h w ↔ g.Cmp (g.lv h) c w :=
      fun w => ⟨fun c' => sccJ_trans (sccJ_symm cc) c', fun c' => sccJ_trans cc c'⟩
    exact ⟨(set_eq h).1 (sccJ_refl (Nat.le_refl _)),
      fun s' hs' => hmin.2 s' ((set_eq s').2 hs')⟩

/-- The data of a flattening: the parent, its level component and the anchor. -/
theorem flAnc_data (hT0 : 0 ∉ g.verts) (par : Nat → Option Nat)
    (hP : ∀ z p, g.SteenPar z p → par z = p) {u h : Nat} (hf : g.FlAnc par u h) :
    ∃ c, g.SteenPar u (some c) ∧ par u = some c ∧ g.TopLv (g.lv c) c ∧
      g.IsMin (g.Cmp (g.lv c) c) h ∧ g.lv h = g.lv c ∧ h ∈ g.verts ∧ u ≠ h := by
  obtain ⟨c, hpc, top, hmin⟩ := (flAnc_iff hT0 par hP).1 hf
  obtain ⟨p0, hp0⟩ := steenPar_exists (g := g) u
  have e0 : par u = p0 := hP u p0 hp0
  rw [hpc] at e0
  subst e0
  have cm : c ∈ g.verts := hp0.mem
  obtain ⟨a, b, ca, cb, ne, la, lb⟩ := top
  have hm : h ∈ g.verts := g.cmp_mem cm hmin.1
  have lh : g.lv h = g.lv c := g.min_level (g.cmp_mem cm ca) ca la hm hmin
  refine ⟨c, hp0, hpc, ⟨a, b, ca, cb, ne, la, lb⟩, hmin, lh, hm, fun e => ?_⟩
  have h1 := hmin.2 c (sccJ_refl (Nat.le_refl _))
  have h2 := hp0.pre_lt
  rw [e] at h2
  omega

theorem flAnc_specCl (hT0 : 0 ∉ g.verts) (par : Nat → Option Nat)
    (hP : ∀ z p, g.SteenPar z p → par z = p) {u h : Nat} (hf : g.FlAnc par u h)
    (nsp : ∀ x, ¬ g.SpecPar x u) : g.SpecCl h u := by
  obtain ⟨c, hst, hpc, top, hmin, lh, hm, ne⟩ := flAnc_data hT0 par hP hf
  have cm : c ∈ g.verts := hst.mem
  have hcu : g.Cmp (g.lv c) c u := hst.cmp
  have hch : g.Cmp (g.lv c) c h := hmin.1
  have set_eq : ∀ w, g.Cmp (g.lv c) c w ↔ g.Cmp (g.lv c) h w :=
    fun w => ⟨fun c' => sccJ_trans (sccJ_symm hch) c', fun c' => sccJ_trans hch c'⟩
  have hmin' : g.IsMin (g.Cmp (g.lv h) h) h := by
    rw [lh]
    exact ⟨sccJ_refl (by show g.lv c ≤ g.lv h; omega), fun s' hs' => hmin.2 s' ((set_eq s').2 hs')⟩
  have hcu' : g.Cmp (g.lv h) h u := by rw [lh]; exact (set_eq u).1 hcu
  obtain ⟨a, b, ca, cb, neab, la, lb⟩ := top
  have p1 : g.Post1Rep (g.lv h) u := by
    by_cases lu : g.lv u = g.lv h
    · exact Or.inl lu
    · right
      have le := hst.le
      have lt : g.lv c < g.lv u := by omega
      refine ⟨by omega, ?_, ?_⟩
      · rw [lh]; exact hst.rep lt
      · intro a' am la' nl
        apply nsp a'
        refine ⟨nl, ?_⟩
        rw [la', lh]
        exact hst.rep lt
  have ex : ∃ a', a' ∈ g.verts ∧ g.lv a' = g.lv h ∧ a' ≠ h ∧ g.Cmp (g.lv h) h a' := by
    by_cases ah : a = h
    · refine ⟨b, g.cmp_mem cm cb, by rw [lh]; exact lb, fun e => neab (ah.trans e.symm), ?_⟩
      rw [lh]; exact (set_eq b).1 cb
    · refine ⟨a, g.cmp_mem cm ca, by rw [lh]; exact la, ah, ?_⟩
      rw [lh]; exact (set_eq a).1 ca
  obtain ⟨a', am', la', ha', ca'⟩ := ex
  exact ⟨hm, hmin', ne, hcu', p1, a', am', la', ha', ca'⟩

/-- **A flattened vertex's specification parent is touched.** -/
theorem flAnc_spec_touched (hT0 : 0 ∉ g.verts) (par : Nat → Option Nat)
    (hP : ∀ z p, g.SteenPar z p → par z = p) {u h x : Nat} (hf : g.FlAnc par u h)
    (sp : g.SpecPar x u) : g.Touched par x := by
  obtain ⟨c, hst, hpc, top, hmin, lh, hm, ne⟩ := flAnc_data hT0 par hP hf
  have cm : c ∈ g.verts := hst.mem
  have hcu : g.Cmp (g.lv c) c u := hst.cmp
  have hch : g.Cmp (g.lv c) c h := hmin.1
  have um : u ∈ g.verts := g.cmp_mem cm hcu
  have xm : x ∈ g.verts := specPar_mem um sp
  have lt : g.lv x < g.lv u := nl_lv xm sp.1
  have xu : x ≠ u := fun e => sp.1.1 e.symm
  have preu : g.prn h < g.prn u := by
    have h1 := hmin.2 u hcu
    exact prn_lt_of_le_ne h1 (fun e => ne e.symm)
  -- the specification parent is at least as deep as the component
  have ge : g.lv c ≤ g.lv x := by
    refine Classical.byContradiction fun nge => ?_
    have chu : g.Cmp (g.lv c) h u := sccJ_trans (sccJ_symm hch) hcu
    have c' : g.Cmp (g.lv x + 1) u h := sccJ_symm (sccJ_mono (by omega) chu)
    have h1 := sp.2.2 h c'
    omega
  have eq : g.lv x = g.lv c := by
    refine Classical.byContradiction fun nq => ?_
    have gt : g.lv c < g.lv x := by omega
    have cx : g.Cmp (g.lv c + 1) u x := sccJ_symm (sccJ_mono gt (g.nl_cmp xm um sp.1))
    have h1 := (hst.rep (by omega)).2 x cx
    have h2 := g.anc_pre_le (dom_anc (g.anc u um) (nl_dom sp.1))
    have := prn_lt_of_le_ne h2 xu
    omega
  have cxx : g.Cmp (g.lv x) x u := g.nl_cmp xm um sp.1
  have cxc : g.Cmp (g.lv c) c x := by
    rw [← eq]
    have : g.Cmp (g.lv x) c u := by rw [eq]; exact hcu
    exact sccJ_trans this (sccJ_symm cxx)
  apply touched_of_topLv hT0 par hP xm
  rw [eq]
  obtain ⟨a, b, ca, cb, neab, la, lb⟩ := top
  exact (topLv_congr cxc).1 ⟨a, b, ca, cb, neab, la, lb⟩

/-- **P2d.** The cluster lists of the specification: flattened vertices that no touched vertex re-adopts. -/
theorem cl_iff (hT0 : 0 ∉ g.verts) (par : Nat → Option Nat)
    (hP : ∀ z p, g.SteenPar z p → par z = p) (h u : Nat) :
    (g.FlAnc par u h ∧ ¬ ∃ x, g.Touched par x ∧ g.SpecPar x u) ↔ g.SpecCl h u := by
  constructor
  · rintro ⟨hf, nt⟩
    refine flAnc_specCl hT0 par hP hf (fun x sp => nt ⟨x, ?_, sp⟩)
    exact flAnc_spec_touched hT0 par hP hf sp
  · intro hs
    exact ⟨specCl_flAnc hT0 par hP hs, fun ⟨x, _, sp⟩ => specCl_nospec hs x sp⟩

end SglCtx

end LNF.Irreducible
