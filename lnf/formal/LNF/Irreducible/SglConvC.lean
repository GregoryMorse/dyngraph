module

public import LNF.Irreducible.SglConvB
public import LNF.Irreducible.SglProgram

public section

/-! The Steensgaard-to-SGL converter (round M04, part 3): static analysis of touched vertices and clusters.

With `par` a parent array agreeing with the Steensgaard parent relation:

* `touched_of_topLv`: a vertex at the level of a level component with two level vertices is touched;
* `spec_untouched` (P2c): if `x` is untouched and `z` has specification parent `x`, then `z` already has
  Steensgaard parent `x` and is not flattened;
* `steenPar_cases`: a vertex with Steensgaard parent `c` either has `c` in a cluster component or has
  specification parent `c`;
* `specCl_flAnc`, `flAnc_specCl` (P2d): the specification cluster lists are exactly the flattened vertices that
  no specification parent re-adopts. -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

namespace SglCtx
variable (g : SglCtx)

/-- The converter touches `x`: an `IRREDUCIBLE` header, or a vertex flattened to an anchor. -/
@[expose] def Touched (par : Nat → Option Nat) (x : Nat) : Prop := g.IrrH x ∨ ∃ r, g.FlAnc par x r

variable {g}
variable {S0 : Nat → Prop} {A S : Nat → Prop}

theorem prn_lt_of_le_ne {a b : Nat} (h : g.prn a ≤ g.prn b) (ne : a ≠ b) : g.prn a < g.prn b := by
  refine Nat.lt_of_le_of_ne h (fun e => ne ?_)
  have := g.C.jungle.pre_injective _ _ e
  exact Option.some.inj this

/-! ### The Steensgaard parent -/

theorem SteenPar.cmp {z c : Nat} (h : g.SteenPar z (some c)) : g.Cmp (g.lv c) c z := by
  obtain ⟨S0, A, S, ph, q, hT, D, hq, ho, c1⟩ := h.some_data
  have hI := steen_inv hT D.steen
  rcases c1 with ⟨_, hcq⟩ | ⟨hzq, hph⟩
  · subst hcq
    exact sccJ_symm (hI.cmp_hdr hq ho.1 (Nat.le_refl _))
  · subst hph
    obtain ⟨A0, P, ph0, D0, hpP, hch, rfl⟩ := D.parent_data
    obtain ⟨c0, hc0, hS', nt⟩ := hch
    have hIP := steen_inv hT D0.steen
    have sub := hIP.child_sub hc0 (fun _ => Iff.rfl) hS'
    exact sccJ_symm (hIP.cmp_hdr hpP (sub z ho.1) (Nat.le_refl _))

theorem SteenPar.pre_lt {z c : Nat} (h : g.SteenPar z (some c)) : g.prn c < g.prn z := by
  obtain ⟨S0, A, S, ph, q, hT, D, hq, ho, c1⟩ := h.some_data
  have hI := steen_inv hT D.steen
  rcases c1 with ⟨ne, hcq⟩ | ⟨hzq, hph⟩
  · subst hcq
    exact prn_lt_of_le_ne (hq.2 z ho.1) (fun e => ne e.symm)
  · subst hph
    obtain ⟨A0, P, ph0, D0, hpP, hch, rfl⟩ := D.parent_data
    obtain ⟨c0, hc0, hS', nt⟩ := hch
    have hIP := steen_inv hT D0.steen
    have sub := hIP.child_sub hc0 (fun _ => Iff.rfl) hS'
    refine prn_lt_of_le_ne (hpP.2 z (sub z ho.1)) (fun e => ?_)
    have en : Entries (cutE g.C.edge A0) g.r P z := by rw [← e]; exact hIP.hdr_entry hpP
    exact hI.disj z ho.1 (Or.inr en)

/-- A vertex that is not a header of its region has a Steensgaard parent inside the region. -/
theorem par_in_region (hT : g.TopReg S0) (par : Nat → Option Nat)
    (hP : ∀ z p, g.SteenPar z p → par z = p) {ph : Option Nat} (D : g.RegH S0 A S ph) {x : Nat}
    (hx : S x) (hne : ∀ q, g.IsMin S q → x ≠ q) :
    ∃ c, g.SteenPar x (some c) ∧ par x = some c ∧ S c := by
  obtain ⟨A2, S2, ph2, q2, D2, hq2, ho, sub, hc⟩ := own_desc hT _ D rfl x hx
  by_cases e : x = q2
  · rcases hc with ⟨_, eq⟩ | ⟨p, hp, sp⟩
    · exfalso
      refine hne q2 ⟨(eq q2).1 hq2.1, fun s hs => hq2.2 s ((eq s).2 hs)⟩ e
    · have st : g.SteenPar x (some p) :=
        Or.inl ⟨S0, A2, S2, ph2, q2, hT, D2, hq2, ho, Or.inr ⟨e, hp.symm⟩⟩
      exact ⟨p, st, hP x _ st, sp⟩
  · have st : g.SteenPar x (some q2) :=
      Or.inl ⟨S0, A2, S2, ph2, q2, hT, D2, hq2, ho, Or.inl ⟨e, rfl⟩⟩
    exact ⟨q2, st, hP x _ st, sub q2 hq2.1⟩

theorem sccJ_top' {n v : Nat} (hn : n ∈ g.verts) (hvn : g.Cmp (g.lv n) v n)
    (uniq : ∀ w, g.Cmp (g.lv n) v w → g.lv w = g.lv n → w = n) :
    ∀ u ∈ g.verts, g.Cmp (g.lv n) v u ↔ (u = n ∨ NL g.C.edge g.r n u) :=
  sccJ_top g.C g.r g.verts g.nodup g.anc g.mem hn hvn uniq

/-- A vertex with Steensgaard parent `c`: either `c` lies in a cluster component, or `c` is its specification
parent. -/
theorem steenPar_cases {z c : Nat} (h : g.SteenPar z (some c)) :
    g.TopLv (g.lv c) c ∨ g.SpecPar c z := by
  by_cases top : g.TopLv (g.lv c) c
  · exact Or.inl top
  · right
    have cm : c ∈ g.verts := h.mem
    have zc := h.cmp
    have zm : z ∈ g.verts := g.cmp_mem cm zc
    have uniq : ∀ w, g.Cmp (g.lv c) c w → g.lv w = g.lv c → w = c := by
      intro w cw lw
      refine Classical.byContradiction fun ne => top ⟨c, w, sccJ_refl (Nat.le_refl _), cw, fun e => ne e.symm, rfl, lw⟩
    have eq := sccJ_top' cm (sccJ_refl (Nat.le_refl _)) uniq z zm
    have zne : z ≠ c := fun e => by
      have := h.pre_lt
      rw [e] at this
      omega
    rcases eq.1 zc with e | nl
    · exact absurd e zne
    · have lt := nl_lv cm nl
      exact ⟨nl, h.rep lt⟩

/-! ### Level components with two level vertices -/

/-- The preorder minimum of a level component exists. -/
theorem exists_cmp_min {j u : Nat} (hu : u ∈ g.verts) (hj : j ≤ g.lv u) :
    ∃ m, g.IsMin (g.Cmp j u) m := by
  obtain ⟨m, mS, mm⟩ := LNF.Irreducible.exists_min g.prn (g.Cmp j u) (g.prn u) u (sccJ_refl hj) rfl
  exact ⟨m, mS, mm⟩

theorem cmp_trans' {j a b c : Nat} (x : g.Cmp j a b) (y : g.Cmp j b c) : g.Cmp j a c := sccJ_trans x y

/-- A vertex of a cluster component at its own level is touched. -/
theorem touched_of_topLv (hT0 : 0 ∉ g.verts) (par : Nat → Option Nat)
    (hP : ∀ z p, g.SteenPar z p → par z = p) {x : Nat} (hx : x ∈ g.verts) (top : g.TopLv (g.lv x) x) :
    g.Touched par x := by
  obtain ⟨a, b, ca, cb, ne, la, lb⟩ := top
  obtain ⟨A, S, ⟨S0, hT, hs⟩, hext⟩ := levelscc_is_region hx ⟨a, b, ca, cb, ne⟩
    ⟨x, rfl, sccJ_refl (Nat.le_refl _)⟩
  obtain ⟨ph, D⟩ := steen_regH hT hs
  have hI := steen_inv hT hs
  obtain ⟨h, hh⟩ := hI.hdr_exists
  have hxS : S x := (hext x).2 (sccJ_refl (Nat.le_refl _))
  by_cases e : x = h
  · subst e
    left
    have mn : g.IsMin (g.Cmp (g.lv x) x) x :=
      ⟨sccJ_refl (Nat.le_refl _), fun s hs' => hh.2 s ((hext s).2 hs')⟩
    have nf := (anchor_iff_top par hP hx).2
      ⟨g.Cmp (g.lv x) x, ⟨x, hx, fun _ => Iff.rfl, a, b, ca, cb, ne, la, lb⟩, mn⟩
    exact NeedFlatten.irrH par hP nf
  · right
    obtain ⟨c, hpar, hpc, Sc⟩ := par_in_region hT par hP D hxS
      (fun q hq => by
        have := g.isMin_unique hq hh
        rw [this]; exact e)
    have cc : g.Cmp (g.lv x) x c := (hext c).1 Sc
    have le1 : g.lv c ≤ g.lv x := by
      have := hpar
      exact SteenPar.le hpar
    have le2 : g.lv x ≤ g.lv c := cc.2.1
    have lc : g.lv c = g.lv x := by omega
    refine ⟨h, ?_⟩
    rw [flAnc_iff hT0 par hP]
    refine ⟨c, hpc, ?_, ?_⟩
    · rw [lc]
      exact (topLv_congr cc).1 ⟨a, b, ca, cb, ne, la, lb⟩
    · rw [lc]
      have set_eq : ∀ w, g.Cmp (g.lv x) x w ↔ g.Cmp (g.lv x) c w :=
        fun w => ⟨fun c' => sccJ_trans (sccJ_symm cc) c', fun c' => sccJ_trans cc c'⟩
      exact ⟨(set_eq h).1 ((hext h).1 hh.1),
        fun s' hs' => hh.2 s' ((hext s').2 ((set_eq s').2 hs'))⟩

/-- **P2c.** If `x` is untouched, every `z` with specification parent `x` already has Steensgaard parent
`x` and is not flattened. -/
theorem spec_untouched (hT0 : 0 ∉ g.verts) (par : Nat → Option Nat)
    (hP : ∀ z p, g.SteenPar z p → par z = p) {x z : Nat} (hzv : z ∈ g.verts) (sp : g.SpecPar x z)
    (nt : ¬ g.Touched par x) : par z = some x ∧ ¬ ∃ r, g.FlAnc par z r := by
  have hxm : x ∈ g.verts := specPar_mem hzv sp
  have ntop : ¬ g.TopLv (g.lv x) x := fun t => nt (touched_of_topLv hT0 par hP hxm t)
  have uniq : ∀ w, g.Cmp (g.lv x) x w → g.lv w = g.lv x → w = x := by
    intro w cw lw
    refine Classical.byContradiction fun ne =>
      ntop ⟨x, w, sccJ_refl (Nat.le_refl _), cw, fun e => ne e.symm, rfl, lw⟩
  have top := sccJ_top' hxm (sccJ_refl (Nat.le_refl _)) uniq
  have zx : z ≠ x := sp.1.1
  have zL : g.Cmp (g.lv x) x z := g.nl_cmp hxm hzv sp.1
  have hst : g.SteenPar z (some x) := by
    obtain ⟨A, S, ⟨S0, hT, hs⟩, hext⟩ := levelscc_is_region hxm
      ⟨x, z, sccJ_refl (Nat.le_refl _), zL, fun e => zx e.symm⟩ ⟨x, rfl, sccJ_refl (Nat.le_refl _)⟩
    obtain ⟨ph, D⟩ := steen_regH hT hs
    have hI := steen_inv hT hs
    have xS : S x := (hext x).2 (sccJ_refl (Nat.le_refl _))
    have xmin : g.IsMin S x := by
      refine ⟨xS, fun s hs' => ?_⟩
      have cs := (hext s).1 hs'
      have sm : s ∈ g.verts := hI.vs s hs'
      have dm : g.Dm x s := by
        rcases (top s sm).1 cs with e | nl
        · rw [e]; exact dom_refl _ _ _
        · exact nl_dom nl
      exact g.anc_pre_le (dom_anc (g.anc s sm) dm)
    have zS : S z := (hext z).2 zL
    by_cases hch : ∃ S', g.ChildOf A S S' ∧ S' z
    · obtain ⟨S', hS'c, hz'⟩ := hch
      obtain ⟨c0, hc0, hS'def, nt'⟩ := hS'c
      have hI' := hI.child hc0 (fun _ => Iff.rfl) hS'def nt'
      obtain ⟨hh, hhh⟩ := hI'.hdr_exists
      have sub := hI.child_sub hc0 (fun _ => Iff.rfl) hS'def
      have xent := hI.hdr_entry xmin
      have xS' : ¬ S' x := fun s' => hI'.disj x s' (Or.inr xent)
      have hhS := sub hh hhh.1
      have hhm : hh ∈ g.verts := hI.vs hh hhS
      have hhx : hh ≠ x := fun e => xS' (e ▸ hhh.1)
      have hnl : NL g.C.edge g.r x hh := by
        rcases (top hh hhm).1 ((hext hh).1 hhS) with e | nl
        · exact absurd e hhx
        · exact nl
      have lt := nl_lv hxm hnl
      have comp := hI.comp_in_child hc0 (fun _ => Iff.rfl) hS'def xmin (j := g.lv x + 1) (by omega) hz'
      have hcmp : g.Cmp (g.lv x + 1) z hh := hI'.cmp_hdr hhh hz' (by omega)
      have zmin : g.IsMin S' z :=
        ⟨hz', fun s' hs' => Nat.le_trans (sp.2.2 hh hcmp) (hhh.2 s' hs')⟩
      have D2 : g.RegH S0 _ S' (some x) := RegH.child S' D xmin ⟨c0, hc0, hS'def, nt'⟩
      exact Or.inl ⟨S0, _, S', some x, z, hT, D2, zmin, hI'.entry_owned (hI'.hdr_entry zmin),
        Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨S0, A, S, ph, x, hT, D, xmin, ⟨zS, hch⟩, Or.inl ⟨zx, rfl⟩⟩
  have pz : par z = some x := hP z _ hst
  refine ⟨pz, ?_⟩
  rintro ⟨r, hr⟩
  obtain ⟨c, hc, tp, _⟩ := (flAnc_iff hT0 par hP).1 hr
  rw [pz] at hc
  have := Option.some.inj hc
  rw [← this] at tp
  exact ntop tp

end SglCtx

end LNF.Irreducible
