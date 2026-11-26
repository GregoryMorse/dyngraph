module

public import LNF.Irreducible.SglConvI

public section

/-! The Steensgaard-to-SGL converter (round M04, part 7): one step of the sweep preserves the invariant. -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

namespace SglCtx
variable {g : SglCtx} {par0 : Nat → Option Nat} {styp : Nat → Nat}

/-- **Phase A rewrites exactly the vertices adopted by `x`** (P2a: the reach-under body is the set of
`z` with specification parent `x`; the guard fails exactly when no vertex has specification parent `x`). -/
theorem stepA_eq (hP : ∀ z p, g.SteenPar z p → par0 z = p) (hT : ∀ v t, g.StTyp v t → styp v = t)
    {x : Nat} (hx : x ∈ g.verts) {c c1 : CS} (h : g.StepA par0 styp x c c1) :
    (∀ z, c1.par z = if (g.Touched par0 x ∧ g.SpecPar x z) then some x else c.par z) ∧
    (∀ z, c1.typ z = if (g.Touched par0 x ∧ g.SpecPar x z) then g.rule c z else c.typ z) ∧
    (∀ P w, c1.cl P w ↔ c.cl P w ∧ ¬ ((g.Touched par0 x ∧ g.SpecPar x w) ∧ ConvWalk par0 c w w P)) ∧
    c1.key = c.key := by
  by_cases G : g.TouchedP par0 styp x ∧ ∃ m, g.cSeeds par0 x m
  · obtain ⟨B, run, hpar, htyp, hcl, hkey⟩ := h.1 G
    have hB : ∀ z, B z ↔ g.SpecPar x z := fun z =>
      (ru_run_final _ _ run z).trans (conv_body_iff par0 hP hx z)
    have tch : g.Touched par0 x := (touchedP_iff hT).1 G.1
    have hnew : ∀ z, (g.Touched par0 x ∧ g.SpecPar x z) ↔ B z :=
      fun z => ⟨fun a => (hB z).2 a.2, fun b => ⟨tch, (hB z).1 b⟩⟩
    refine ⟨fun z => ?_, fun z => ?_, fun P w => ?_, hkey⟩
    · rw [hpar z]
      by_cases b : B z
      · rw [if_pos b, if_pos ((hnew z).2 b)]
      · rw [if_neg b, if_neg (fun a => b ((hnew z).1 a))]
    · rw [htyp z]
      by_cases b : B z
      · rw [if_pos b, if_pos ((hnew z).2 b)]
      · rw [if_neg b, if_neg (fun a => b ((hnew z).1 a))]
    · rw [hcl P w, hnew w]
  · have e : c1 = c := h.2 G
    have nn : ∀ z, ¬ (g.Touched par0 x ∧ g.SpecPar x z) := by
      rintro z ⟨tch, sp⟩
      exact G ⟨(touchedP_iff hT).2 tch, (conv_seeds_iff par0 hP hx).2 ⟨z, sp⟩⟩
    subst e
    refine ⟨fun z => ?_, fun z => ?_, fun P w => ?_, rfl⟩
    · rw [if_neg (nn z)]
    · rw [if_neg (nn z)]
    · constructor
      · intro h; exact ⟨h, fun ⟨a, _⟩ => nn w a⟩
      · intro h; exact h.1

/-- Phase B writes the flatten of `x` only. -/
theorem stepB_eq (hT : ∀ v t, g.StTyp v t → styp v = t) {x : Nat} {c c' : CS}
    (h : g.StepB par0 styp x c c') :
    (∀ z, c'.par z = if (g.Fl par0 x ∧ z = x) then none else c.par z) ∧
    (∀ z, c'.typ z = if (g.Fl par0 x ∧ z = x) then 3 else c.typ z) ∧
    (∀ P w, c'.cl P w ↔ c.cl P w ∨ (g.FlAnc par0 x P ∧ w = x)) ∧
    (∀ P, c'.key P ↔ c.key P ∨ g.FlAnc par0 x P) := by
  by_cases F : ∃ r, g.ChkX par0 styp x r
  · obtain ⟨r, chk, hpar, htyp, hcl, hkey⟩ := h.1 F
    have flr : g.FlAnc par0 x r := (chkX_iff hT).1 chk
    have fl : g.Fl par0 x := ⟨r, flr⟩
    have unq : ∀ P, g.FlAnc par0 x P ↔ P = r := fun P =>
      ⟨fun a => (flAnc_unique flr a).symm, fun e => e ▸ flr⟩
    refine ⟨fun z => ?_, fun z => ?_, fun P w => ?_, fun P => ?_⟩
    · rw [hpar z]
      by_cases hz : z = x
      · rw [if_pos hz, if_pos ⟨fl, hz⟩]
      · rw [if_neg hz, if_neg (fun a => hz a.2)]
    · rw [htyp z]
      by_cases hz : z = x
      · rw [if_pos hz, if_pos ⟨fl, hz⟩]
      · rw [if_neg hz, if_neg (fun a => hz a.2)]
    · rw [hcl P w, unq P]
    · rw [hkey P, unq P]
  · have e : c' = c := h.2 F
    have nf : ∀ P, ¬ g.FlAnc par0 x P := fun P a => F ⟨P, (chkX_iff hT).2 a⟩
    have nfl : ¬ g.Fl par0 x := fun ⟨r, a⟩ => nf r a
    subst e
    refine ⟨fun z => ?_, fun z => ?_, fun P w => ?_, fun P => ?_⟩
    · rw [if_neg (fun a => nfl a.1)]
    · rw [if_neg (fun a => nfl a.1)]
    · exact ⟨fun h => Or.inl h, fun h => h.elim id (fun a => (nf P a.1).elim)⟩
    · exact ⟨fun h => Or.inl h, fun h => h.elim id (fun a => (nf P a).elim)⟩

/-- **The type rule agrees with the specification type** for a vertex adopted by `x`. -/
theorem rule_eq (h0 : 0 ∉ g.verts) (hP : ∀ z p, g.SteenPar z p → par0 z = p)
    (hT : ∀ v t, g.StTyp v t → styp v = t) {p : List Nat} {x : Nat} {c : CS} (hx : x ∈ g.verts)
    (closed : ∀ y ∈ g.verts, g.lv x < g.lv y → y ∈ p) (I : g.ConvInv par0 styp p c)
    {z : Nat} (hz : z ∈ g.verts) (sp : g.SpecPar x z) (nad : ¬ g.Ad par0 p z) :
    g.rule c z = g.ttyp z := by
  by_cases im : g.IrrMem 0 z
  · have e3 : g.ttyp z = 3 := by unfold ttyp; rw [if_pos im]
    rw [e3]
    obtain ⟨h, u, _, scl, hz'⟩ := im
    have zh : z = h := by
      rcases hz' with e | e
      · exact e
      · exfalso
        rw [e] at sp
        exact specCl_nospec scl x sp
    subst zh
    have fl : g.FlAnc par0 u z := specCl_flAnc h0 par0 hP scl
    have bp := bp_of_specCl scl
    have um : u ∈ g.verts := g.cmp_mem hz scl.2.2.2.1
    have lt1 : g.lv x < g.lv z := nl_lv hx sp.1
    have lt2 : g.lv z ≤ g.lv u := scl.2.2.2.1.2.1
    have up : u ∈ p := closed u um (by omega)
    have key : c.key z := (I.key z).2 ⟨u, up, fl⟩
    have t3 : c.typ z = 3 := by
      rcases I.typ z hz with ⟨a, _⟩ | ⟨_, ⟨_, t⟩ | ⟨_, t⟩⟩
      · exact absurd a nad
      · exact t
      · rw [t]; exact (styp_irr_iff styp hT z).2 (flAnc_irrH par0 fl)
    unfold rule
    rw [if_pos bp, if_pos key]
    exact t3
  · have e : g.ttyp z = g.BaseT z := by unfold ttyp; rw [if_neg im]
    rw [e]
    have nokey : ¬ c.key z := fun k => by
      obtain ⟨w, _, fl⟩ := (I.key z).1 k
      exact im (flAnc_irrMem par0 fl)
    have bpiff : g.Bp z ↔ ∃ z', bj g.C.edge g.r z z' :=
      ⟨fun b => (bp_cases hz b).resolve_left im, fun ⟨z', b⟩ => bp_of_bj hz b⟩
    unfold rule BaseT
    by_cases bb : g.Bp z
    · rw [if_pos bb, if_neg nokey, if_pos (bpiff.1 bb)]
    · rw [if_neg bb, if_neg (fun e => bb (bpiff.2 e))]

/-- **One step of the sweep preserves the invariant.** -/
theorem conv_step_inv (h0 : 0 ∉ g.verts) (hP : ∀ z p, g.SteenPar z p → par0 z = p)
    (hT : ∀ v t, g.StTyp v t → styp v = t) {p : List Nat} {x : Nat} {c c' : CS}
    (hx : x ∈ g.verts) (xp : x ∉ p) (lowp : ∀ y ∈ p, g.lv x ≤ g.lv y)
    (closed : ∀ y ∈ g.verts, g.lv x < g.lv y → y ∈ p)
    (I : g.ConvInv par0 styp p c) (st : g.ConvStep par0 styp x c c') :
    g.ConvInv par0 styp (p ++ [x]) c' := by
  obtain ⟨c1, hA, hB⟩ := st
  obtain ⟨Apar, Atyp, Acl, Akey⟩ := stepA_eq hP hT hx hA
  obtain ⟨Bpar, Btyp, Bcl, Bkey⟩ := stepB_eq hT hB
  have memx : ∀ y, y ∈ p ++ [x] ↔ y ∈ p ∨ y = x := fun y => by simp
  have ne_x : ∀ z, g.SpecPar x z → z ≠ x := fun z sp e => sp.1.1 e
  have nadx : ¬ g.Ad par0 p x := by
    rintro ⟨y, hy, _, sp⟩
    have ym := specPar_mem hx sp
    have := nl_lv ym sp.1
    have := lowp y hy
    omega
  have ad_iff : ∀ z, g.Ad par0 (p ++ [x]) z ↔ g.Ad par0 p z ∨ (g.Touched par0 x ∧ g.SpecPar x z) := by
    intro z
    constructor
    · rintro ⟨y, hy, t, s⟩
      rcases (memx y).1 hy with h | h
      · exact Or.inl ⟨y, h, t, s⟩
      · rw [h] at t s
        exact Or.inr ⟨t, s⟩
    · rintro (⟨y, hy, t, s⟩ | ⟨t, s⟩)
      · exact ⟨y, (memx y).2 (Or.inl hy), t, s⟩
      · exact ⟨x, (memx x).2 (Or.inr rfl), t, s⟩
  have noboth : ∀ z ∈ g.verts, g.Ad par0 p z → (g.Touched par0 x ∧ g.SpecPar x z) → False := by
    rintro z hz ⟨y, hy, _, sp⟩ ⟨_, sp'⟩
    have e : y = x := specPar_unique hz sp sp'
    rw [e] at hy
    exact xp hy
  -- the removal walk
  have walkOf : ∀ P w, c.cl P w → ConvWalk par0 c w w P := by
    intro P w hc
    obtain ⟨wp, fl, _⟩ := (I.cl P w).1 hc
    have key : c.key P := (I.key P).2 ⟨w, wp, fl⟩
    obtain ⟨c0, hc0, _⟩ := flAnc_par fl
    obtain ⟨s, cl, r0, nf⟩ := fl
    have hanchor : ∀ P', c.cl P' w → (g.cI par0).needFlatten P' := by
      intro P' h'
      obtain ⟨_, ⟨_, _, _, nf'⟩, _⟩ := (I.cl P' w).1 h'
      exact nf'
    have cl' : ClimbTo (g.cI par0) c0 P s := by
      rw [hc0] at cl
      exact cl
    exact walk_of_climb hanchor cl' r0 hc key w hc0
  -- parents
  have parInv : ∀ z ∈ g.verts, g.ParT par0 (p ++ [x]) z (c'.par z) := by
    intro z hz
    rw [Bpar z, Apar z]
    by_cases na : g.Touched par0 x ∧ g.SpecPar x z
    · have zx := ne_x z na.2
      have : ¬ (g.Fl par0 x ∧ z = x) := fun a => zx a.2
      rw [if_neg this, if_pos na]
      exact Or.inl ⟨x, (memx x).2 (Or.inr rfl), na.1, na.2, rfl⟩
    · rw [if_neg na]
      by_cases ad : g.Ad par0 p z
      · have zx : z ≠ x := fun e => nadx (e ▸ ad)
        have : ¬ (g.Fl par0 x ∧ z = x) := fun a => zx a.2
        rw [if_neg this]
        rcases I.par z hz with ⟨y, hy, t, sp, e⟩ | ⟨nad, _⟩
        · exact Or.inl ⟨y, (memx y).2 (Or.inl hy), t, sp, e⟩
        · exact absurd ad nad
      · rcases I.par z hz with ⟨y, hy, t, sp, e⟩ | ⟨_, hh⟩
        · exact absurd ⟨y, hy, t, sp⟩ ad
        · refine Or.inr ⟨fun a => ?_, ?_⟩
          · rcases (ad_iff z).1 a with a1 | a2
            · exact ad a1
            · exact na a2
          · by_cases zx : z = x
            · rw [zx] at hh ⊢
              rcases hh with ⟨⟨hxp, _⟩, _⟩ | ⟨_, e⟩
              · exact absurd hxp xp
              · by_cases fx : g.Fl par0 x
                · exact Or.inl ⟨⟨(memx x).2 (Or.inr rfl), fx⟩, by rw [if_pos ⟨fx, rfl⟩]⟩
                · exact Or.inr ⟨fun a => fx a.2, by rw [if_neg (fun a => fx a.1)]; exact e⟩
            · have mz : z ∈ p ++ [x] ↔ z ∈ p := by
                rw [memx]
                exact ⟨fun h => h.elim id (fun e => absurd e zx), Or.inl⟩
              rw [if_neg (fun a => zx a.2)]
              rcases hh with ⟨⟨hzp, fl⟩, e⟩ | ⟨nf, e⟩
              · exact Or.inl ⟨⟨mz.2 hzp, fl⟩, e⟩
              · exact Or.inr ⟨fun a => nf ⟨mz.1 a.1, a.2⟩, e⟩
  -- types
  have typInv : ∀ z ∈ g.verts, g.TypT par0 styp (p ++ [x]) z (c'.typ z) := by
    intro z hz
    rw [Btyp z, Atyp z]
    by_cases na : g.Touched par0 x ∧ g.SpecPar x z
    · have zx := ne_x z na.2
      have : ¬ (g.Fl par0 x ∧ z = x) := fun a => zx a.2
      rw [if_neg this, if_pos na]
      have nad : ¬ g.Ad par0 p z := fun a => noboth z hz a na
      rw [rule_eq h0 hP hT hx closed I hz na.2 nad]
      exact Or.inl ⟨(ad_iff z).2 (Or.inr na), rfl⟩
    · rw [if_neg na]
      by_cases ad : g.Ad par0 p z
      · have zx : z ≠ x := fun e => nadx (e ▸ ad)
        have : ¬ (g.Fl par0 x ∧ z = x) := fun a => zx a.2
        rw [if_neg this]
        rcases I.typ z hz with ⟨_, e⟩ | ⟨nad, _⟩
        · exact Or.inl ⟨(ad_iff z).2 (Or.inl ad), e⟩
        · exact absurd ad nad
      · rcases I.typ z hz with ⟨a, _⟩ | ⟨_, hh⟩
        · exact absurd a ad
        · refine Or.inr ⟨fun a => ?_, ?_⟩
          · rcases (ad_iff z).1 a with a1 | a2
            · exact ad a1
            · exact na a2
          · by_cases zx : z = x
            · rw [zx] at hh ⊢
              rcases hh with ⟨⟨hxp, _⟩, _⟩ | ⟨_, e⟩
              · exact absurd hxp xp
              · by_cases fx : g.Fl par0 x
                · exact Or.inl ⟨⟨(memx x).2 (Or.inr rfl), fx⟩, by rw [if_pos ⟨fx, rfl⟩]⟩
                · exact Or.inr ⟨fun a => fx a.2, by rw [if_neg (fun a => fx a.1)]; exact e⟩
            · have mz : z ∈ p ++ [x] ↔ z ∈ p := by
                rw [memx]
                exact ⟨fun h => h.elim id (fun e => absurd e zx), Or.inl⟩
              rw [if_neg (fun a => zx a.2)]
              rcases hh with ⟨⟨hzp, fl⟩, e⟩ | ⟨nf, e⟩
              · exact Or.inl ⟨⟨mz.2 hzp, fl⟩, e⟩
              · exact Or.inr ⟨fun a => nf ⟨mz.1 a.1, a.2⟩, e⟩
  -- cluster lists
  have clInv : ∀ P w, c'.cl P w ↔ (w ∈ p ++ [x] ∧ g.FlAnc par0 w P ∧ ¬ g.Ad par0 (p ++ [x]) w) := by
    intro P w
    rw [Bcl P w, Acl P w, I.cl P w]
    by_cases wx : w = x
    · rw [wx]
      constructor
      · rintro (⟨⟨hxp, _⟩, _⟩ | ⟨fl, _⟩)
        · exact absurd hxp xp
        · refine ⟨(memx x).2 (Or.inr rfl), fl, fun a => ?_⟩
          rcases (ad_iff x).1 a with a1 | a2
          · exact nadx a1
          · exact a2.2.1.1 rfl
      · rintro ⟨_, fl, _⟩
        exact Or.inr ⟨fl, rfl⟩
    · constructor
      · rintro (⟨⟨wp, fl, nad⟩, nw⟩ | ⟨_, e⟩)
        · refine ⟨(memx w).2 (Or.inl wp), fl, fun a => ?_⟩
          rcases (ad_iff w).1 a with a1 | a2
          · exact nad a1
          · exact nw ⟨a2, walkOf P w ((I.cl P w).2 ⟨wp, fl, nad⟩)⟩
        · exact absurd e wx
      · rintro ⟨wm, fl, nad'⟩
        have wp : w ∈ p := ((memx w).1 wm).resolve_right wx
        have nad : ¬ g.Ad par0 p w := fun a => nad' ((ad_iff w).2 (Or.inl a))
        have nna : ¬ (g.Touched par0 x ∧ g.SpecPar x w) := fun a => nad' ((ad_iff w).2 (Or.inr a))
        exact Or.inl ⟨⟨wp, fl, nad⟩, fun a => nna a.1⟩
  -- keys
  have keyInv : ∀ P, c'.key P ↔ ∃ w, w ∈ p ++ [x] ∧ g.FlAnc par0 w P := by
    intro P
    rw [Bkey P, Akey, I.key P]
    constructor
    · rintro (⟨w, wp, fl⟩ | fl)
      · exact ⟨w, (memx w).2 (Or.inl wp), fl⟩
      · exact ⟨x, (memx x).2 (Or.inr rfl), fl⟩
    · rintro ⟨w, wm, fl⟩
      rcases (memx w).1 wm with wp | e
      · exact Or.inl ⟨w, wp, fl⟩
      · rw [e] at fl
        exact Or.inr fl
  exact ⟨parInv, typInv, clInv, keyInv⟩

end SglCtx

end LNF.Irreducible
