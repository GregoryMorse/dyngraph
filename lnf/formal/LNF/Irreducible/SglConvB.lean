module

public import LNF.Irreducible.SglConvA
public import LNF.Irreducible.SglConversion

public section

/-! The Steensgaard-to-SGL converter (round M04, part 2): the `checkx` climb over the real Steensgaard forest.

`ConvIn` (SglConversion.lean) models the guard of the climb.  Here it is instantiated on the closed-form
Steensgaard forest (`cI`: parent `getD 0`, type `IrrH`, dominator level) and the climb is evaluated:

* `conv_climb`: the climb from a region header `q` ends at the header of the level component of `q` when that
  component has two vertices of its own level (an anchor), and at `0` or at a non-anchor otherwise;
* `flAnc_iff`: `x` is flattened to the anchor `r` exactly when its parent `c` is in a level component with two
  vertices of its own level and `r` is the preorder minimum of that component. -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

namespace SglCtx
variable (g : SglCtx)

/-- The data the converter reads (parent `0` = none, `IRREDUCIBLE` = header of a multi-entry region). -/
@[expose] noncomputable def cI (par : Nat → Option Nat) : ConvIn := ⟨fun v => (par v).getD 0, g.IrrH, g.lv⟩

/-- `r` is the flattening anchor of `x`: the `checkx` climb from the parent of `x` ends at `r`, a nonzero anchor. -/
@[expose] def FlAnc (par : Nat → Option Nat) (x r : Nat) : Prop :=
  ∃ s, ClimbTo (g.cI par) ((par x).getD 0) r s ∧ r ≠ 0 ∧ (g.cI par).needFlatten r

/-- A level component with two vertices of its own level. -/
@[expose] def TopLv (j q : Nat) : Prop :=
  ∃ a b, g.Cmp j q a ∧ g.Cmp j q b ∧ a ≠ b ∧ g.lv a = j ∧ g.lv b = j

variable {g}
variable {S0 : Nat → Prop} {A S : Nat → Prop}

theorem par_hdr (hT : g.TopReg S0) (par : Nat → Option Nat) (hP : ∀ z p, g.SteenPar z p → par z = p)
    {ph : Option Nat} (D : g.RegH S0 A S ph) {q : Nat} (hq : g.IsMin S q) : par q = ph := by
  have hI := steen_inv hT D.steen
  exact hP q ph (Or.inl ⟨S0, A, S, ph, q, hT, D, hq, hI.entry_owned (hI.hdr_entry hq), Or.inr ⟨rfl, rfl⟩⟩)

theorem topLv_congr {j u v : Nat} (c : g.Cmp j u v) : g.TopLv j u ↔ g.TopLv j v := by
  constructor
  · rintro ⟨a, b, ca, cb, ne, la, lb⟩
    exact ⟨a, b, sccJ_trans (sccJ_symm c) ca, sccJ_trans (sccJ_symm c) cb, ne, la, lb⟩
  · rintro ⟨a, b, ca, cb, ne, la, lb⟩
    exact ⟨a, b, sccJ_trans c ca, sccJ_trans c cb, ne, la, lb⟩

/-- A region whose parent header is absent or shallower is a level component. -/
theorem RegH.region_level (hT : g.TopReg S0) {ph : Option Nat} (D : g.RegH S0 A S ph) {q : Nat}
    (hq : g.IsMin S q) (hlow : ph = none ∨ ∃ p, ph = some p ∧ g.lv p < g.lv q) :
    ∀ w, S w ↔ g.Cmp (g.lv q) q w := by
  cases ph with
  | none =>
    obtain ⟨hA, hS⟩ := D.eq_top
    subst hS
    have tl := RegInv.top_level hT hq
    exact fun w => ⟨tl.1 w, tl.2 w⟩
  | some p =>
    rcases hlow with e0 | ⟨p', hp', hlt⟩
    · cases e0
    · have pp : p' = p := (Option.some.inj hp').symm
      rw [pp] at hlt
      obtain ⟨A0, P, ph0, D0, hpP, hch, rfl⟩ := D.parent_data
      obtain ⟨c, hc, hS', nt⟩ := hch
      have hIP := steen_inv hT D0.steen
      have hcl := hIP.child_level hc (fun _ => Iff.rfl) hS' nt hpP hq
      exact fun w => ⟨fun sw => hcl.2.1 w sw, fun cw => hcl.2.2.1 hlt w cw⟩

theorem cmp_isMin_of_region {q : Nat} (hq : g.IsMin S q) (rl : ∀ w, S w ↔ g.Cmp (g.lv q) q w) :
    g.IsMin (g.Cmp (g.lv q) q) q :=
  ⟨sccJ_refl (Nat.le_refl _), fun s hs => hq.2 s ((rl s).2 hs)⟩

/-- For a region header whose parent is absent or shallower: anchor iff its level component has two level vertices. -/
theorem needFlatten_iff_topLv (hT : g.TopReg S0) (par : Nat → Option Nat)
    (hP : ∀ z p, g.SteenPar z p → par z = p) {ph : Option Nat} (D : g.RegH S0 A S ph) {q : Nat}
    (hq : g.IsMin S q) (hlow : ph = none ∨ ∃ p, ph = some p ∧ g.lv p < g.lv q) :
    g.NeedFlatten par q ↔ g.TopLv (g.lv q) q := by
  have hI := steen_inv hT D.steen
  have qm : q ∈ g.verts := hI.vs q hq.1
  have rl := D.region_level hT hq hlow
  rw [anchor_iff_top par hP qm]
  constructor
  · rintro ⟨S', ⟨v, hv, hiff, a, b, ra, rb, ne, la, lb⟩, hmin⟩
    have cvq : g.Cmp (g.lv q) v q := (hiff q).1 hmin.1
    exact ⟨a, b, sccJ_trans (sccJ_symm cvq) ((hiff a).1 ra), sccJ_trans (sccJ_symm cvq) ((hiff b).1 rb),
      ne, la, lb⟩
  · rintro ⟨a, b, ca, cb, ne, la, lb⟩
    exact ⟨g.Cmp (g.lv q) q, ⟨q, qm, fun _ => Iff.rfl, a, b, ca, cb, ne, la, lb⟩,
      cmp_isMin_of_region hq rl⟩

theorem par_some_ne (h0 : 0 ∉ g.verts) {p : Nat} (hp : p ∈ g.verts) : p ≠ 0 :=
  fun e => h0 (e ▸ hp)

/-- **The converter's climb from a region header.** -/
theorem conv_climb (hT : g.TopReg S0) (h0 : 0 ∉ g.verts) (par : Nat → Option Nat)
    (hP : ∀ z p, g.SteenPar z p → par z = p) {A S : Nat → Prop} {ph : Option Nat}
    (D : g.RegH S0 A S ph) : ∀ q, g.IsMin S q →
    ∃ r s, ClimbTo (g.cI par) q r s ∧
      ((r ≠ 0 ∧ (g.cI par).needFlatten r) ↔ g.TopLv (g.lv q) q) ∧
      ((r ≠ 0 ∧ (g.cI par).needFlatten r) → g.IsMin (g.Cmp (g.lv q) q) r) := by
  induction D with
  | top =>
    intro q hq
    have hI := RegInv.top hT
    have qm : q ∈ g.verts := hI.vs q hq.1
    have q0 : q ≠ 0 := par_some_ne h0 qm
    have pq : par q = none := par_hdr hT par hP RegH.top hq
    have e : (g.cI par).par q = 0 := by show (par q).getD 0 = 0; rw [pq]; rfl
    have nfi := needFlatten_iff_topLv hT par hP RegH.top hq (Or.inl rfl)
    by_cases hirr : g.IrrH q
    · have nf : (g.cI par).needFlatten q := ⟨hirr, Or.inl e⟩
      have rl := RegH.region_level hT RegH.top hq (Or.inl rfl)
      refine ⟨q, 0, ClimbTo.stop (fun ⟨_, nn, _⟩ => nn nf), ⟨fun _ => ?_, fun _ => ⟨q0, nf⟩⟩, fun _ => ?_⟩
      · exact nfi.1 (NeedFlatten.of_irrH par hirr (Or.inl pq))
      · exact cmp_isMin_of_region hq rl
    · have ok : (g.cI par).climbOk q := ⟨q0, fun nf => hirr nf.1, Or.inl e⟩
      refine ⟨0, 1, ClimbTo.step ok (by rw [e]; exact ClimbTo.stop (fun ⟨h, _⟩ => h rfl)), ⟨?_, ?_⟩, ?_⟩
      · rintro ⟨h, _⟩; exact absurd rfl h
      · intro t
        exact absurd ((NeedFlatten.irrH par hP ((nfi.2 t))) ) hirr
      · rintro ⟨h, _⟩; exact absurd rfl h
  | @child A P ph' p S' D' hp hch ih =>
    intro q' hq'
    obtain ⟨c, hc, hS', nt⟩ := hch
    have hIP := steen_inv hT D'.steen
    have hI := hIP.child hc (fun _ => Iff.rfl) hS' nt
    have sub := hIP.child_sub hc (fun _ => Iff.rfl) hS'
    have D2 : g.RegH S0 _ S' (some p) := RegH.child S' D' hp ⟨c, hc, hS', nt⟩
    have qm : q' ∈ g.verts := hI.vs q' hq'.1
    have q0 : q' ≠ 0 := par_some_ne h0 qm
    have pm : p ∈ g.verts := hIP.vs p hp.1
    have p0 : p ≠ 0 := par_some_ne h0 pm
    have pq : par q' = some p := par_hdr hT par hP D2 hq'
    have e : (g.cI par).par q' = p := by show (par q').getD 0 = p; rw [pq]; rfl
    have hle : g.lv p ≤ g.lv q' := hIP.entry_le (hIP.hdr_entry hp) (sub q' hq'.1)
    by_cases eq : g.lv p = g.lv q'
    · have nn : ¬ (g.cI par).needFlatten q' := by
        rintro ⟨_, c1 | c1⟩
        · exact p0 (e.symm.trans c1)
        · have c3 : g.lv p < g.lv q' := by rw [e] at c1; exact c1
          omega
      have ok : (g.cI par).climbOk q' :=
        ⟨q0, nn, Or.inr (by show g.lv q' ≤ g.lv ((par q').getD 0); rw [pq]; exact Nat.le_of_eq eq.symm)⟩
      obtain ⟨r, s, cl, hiff, hmin⟩ := ih p hp
      have cmp : g.Cmp (g.lv p) q' p := hIP.cmp_hdr hp (sub q' hq'.1) (Nat.le_refl _)
      have this' : ∀ w, g.Cmp (g.lv p) p w ↔ g.Cmp (g.lv p) q' w :=
        fun w => ⟨fun c' => sccJ_trans cmp c', fun c' => sccJ_trans (sccJ_symm cmp) c'⟩
      refine ⟨r, s + 1, ClimbTo.step ok (by rw [e]; exact cl), ?_, ?_⟩
      · rw [← eq]
        exact hiff.trans (topLv_congr (sccJ_symm cmp))
      · rw [← eq]
        intro t
        exact ⟨(this' r).1 (hmin t).1, fun s' hs' => (hmin t).2 s' ((this' s').2 hs')⟩
    · have lt : g.lv p < g.lv q' := by omega
      have rl := RegH.region_level hT D2 hq' (Or.inr ⟨p, rfl, lt⟩)
      have nfi := needFlatten_iff_topLv hT par hP D2 hq' (Or.inr ⟨p, rfl, lt⟩)
      by_cases hirr : g.IrrH q'
      · have nf : (g.cI par).needFlatten q' :=
          ⟨hirr, Or.inr (by show g.lv ((par q').getD 0) < g.lv q'; rw [pq]; exact lt)⟩
        refine ⟨q', 0, ClimbTo.stop (fun ⟨_, nn, _⟩ => nn nf), ⟨fun _ => ?_, fun _ => ⟨q0, nf⟩⟩, fun _ => ?_⟩
        · exact nfi.1 (NeedFlatten.of_irrH par hirr (Or.inr ⟨p, pq, lt⟩))
        · exact cmp_isMin_of_region hq' rl
      · have nok : ¬ (g.cI par).climbOk q' := by
          rintro ⟨_, _, c1 | c1⟩
          · exact p0 (e.symm.trans c1)
          · have c3 : g.lv q' ≤ g.lv p := by rw [e] at c1; exact c1
            omega
        refine ⟨q', 0, ClimbTo.stop nok, ⟨?_, ?_⟩, ?_⟩
        · rintro ⟨_, nf⟩; exact absurd nf.1 hirr
        · intro t
          exact absurd (NeedFlatten.irrH par hP (nfi.2 t)) hirr
        · rintro ⟨_, nf⟩; exact absurd nf.1 hirr

theorem SteenPar.hdr_data {z c : Nat} (h : g.SteenPar z (some c)) :
    ∃ S0 A S ph, g.TopReg S0 ∧ g.RegH S0 A S ph ∧ g.IsMin S c := by
  obtain ⟨S0, A, S, ph, q, hT, D, hq, ho, c1⟩ := h.some_data
  rcases c1 with ⟨_, hcq⟩ | ⟨_, hph⟩
  · subst hcq
    exact ⟨S0, A, S, ph, hT, D, hq⟩
  · subst hph
    obtain ⟨A0, P, ph0, D0, hpP, _, _⟩ := D.parent_data
    exact ⟨S0, A0, P, ph0, hT, D0, hpP⟩

theorem SteenPar.mem {z c : Nat} (h : g.SteenPar z (some c)) : c ∈ g.verts := by
  obtain ⟨S0, A, S, ph, hT, D, hq⟩ := h.hdr_data
  exact (steen_inv hT D.steen).vs c hq.1

theorem par_mem (par : Nat → Option Nat) (hP : ∀ z p, g.SteenPar z p → par z = p) {z c : Nat}
    (h : par z = some c) : c ∈ g.verts := by
  obtain ⟨p, hp⟩ := steenPar_exists (g := g) z
  have := hP z p hp
  rw [h] at this
  rw [← this] at hp
  exact hp.mem

/-- **Flattening anchors.** `x` is flattened to `r` iff its parent `c` lies in a level component with two
vertices of its own level, and `r` is the preorder minimum of that component. -/
theorem flAnc_iff (h0 : 0 ∉ g.verts) (par : Nat → Option Nat)
    (hP : ∀ z p, g.SteenPar z p → par z = p) {x r : Nat} :
    g.FlAnc par x r ↔ ∃ c, par x = some c ∧ g.TopLv (g.lv c) c ∧ g.IsMin (g.Cmp (g.lv c) c) r := by
  constructor
  · rintro ⟨s, cl, r0, nf⟩
    obtain ⟨p0, hp0⟩ := steenPar_exists (g := g) x
    have e0 : par x = p0 := hP x p0 hp0
    cases p0 with
    | none =>
      rw [e0] at cl
      have := (climb_stop_iff (I := g.cI par) (c := 0) (fun ⟨h, _⟩ => h rfl)).1 cl
      exact absurd this.1 r0
    | some c =>
      obtain ⟨S0, A, S, ph, hT, D, hq⟩ := hp0.hdr_data
      obtain ⟨r', s', cl', hiff, hmin⟩ := conv_climb hT h0 par hP D c hq
      rw [e0] at cl
      have cl2 : ClimbTo (g.cI par) c r s := cl
      obtain ⟨er, _⟩ := climbTo_unique cl2 cl'
      subst er
      exact ⟨c, e0, hiff.1 ⟨r0, nf⟩, hmin ⟨r0, nf⟩⟩
  · rintro ⟨c, e0, top, hmin⟩
    obtain ⟨p0, hp0⟩ := steenPar_exists (g := g) x
    have e1 : par x = p0 := hP x p0 hp0
    rw [e0] at e1
    subst e1
    obtain ⟨S0, A, S, ph, hT, D, hq⟩ := hp0.hdr_data
    obtain ⟨r', s', cl', hiff, hmin'⟩ := conv_climb hT h0 par hP D c hq
    obtain ⟨r0, nf⟩ := hiff.2 top
    have er : r = r' := g.isMin_unique hmin (hmin' ⟨r0, nf⟩)
    subst er
    refine ⟨s', ?_, r0, nf⟩
    rw [e0]
    exact cl'

end SglCtx

end LNF.Irreducible
