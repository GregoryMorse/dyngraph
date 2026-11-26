module

public import LNF.Irreducible.SteenClimb

public section

/-! The Steensgaard-to-SGL converter (round M04, part 1): structure of the Steensgaard forest.

Closed forms for what the converter reads from the Steensgaard output (`steensgaard_to_sgl` in
`lnf_offline.py`), derived from the region recursion `RegH`:

* `IrrH z`: `z` is the header of a region with at least two entries (Steensgaard type `IRREDUCIBLE`);
* `StEnt y u`: `u` is an entry of the multi-entry region headed by `y` (`steensgaard[2][y]`);
* `own_desc`: every vertex of a region is owned by a region inside it;
* `SteenPar.rep`: a vertex whose Steensgaard parent is strictly shallower is the preorder minimum of its
  class one level above the parent;
* `cmp_minlevel`: every level component equals the component at the least level of its members. -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

namespace SglCtx
variable (g : SglCtx)

/-- `z` is the header of a region with at least two entries: the Steensgaard type `IRREDUCIBLE`. -/
@[expose] def IrrH (z : Nat) : Prop :=
  ∃ S0 A S ph, g.TopReg S0 ∧ g.RegH S0 A S ph ∧ g.IsMin S z ∧
    ∃ e, Entries (cutE g.C.edge A) g.r S e ∧ e ≠ z

/-- `u` is an entry of the multi-entry region headed by `y`: the entry list `steensgaard[2][y]`. -/
@[expose] def StEnt (y u : Nat) : Prop :=
  ∃ S0 A S ph, g.TopReg S0 ∧ g.RegH S0 A S ph ∧ g.IsMin S y ∧ Entries (cutE g.C.edge A) g.r S u ∧
    ∃ e, Entries (cutE g.C.edge A) g.r S e ∧ e ≠ y

variable {g}
variable {S0 : Nat → Prop}

theorem IrrH.steenIrr {z : Nat} (h : g.IrrH z) : g.SteenIrr z := by
  obtain ⟨S0, A, S, ph, hT, D, hq, e, he, hne⟩ := h
  exact ⟨S0, A, S, ph, hT, D, (steen_inv hT D.steen).hdr_entry hq, e, he, hne⟩

theorem NeedFlatten.irrH (par : Nat → Option Nat) (hP : ∀ z p, g.SteenPar z p → par z = p) {z : Nat}
    (h : g.NeedFlatten par z) : g.IrrH z := by
  obtain ⟨⟨S0, A, S, ph, hT, D, hzE, e, he, hne⟩, hfl⟩ := h
  have hI := steen_inv hT D.steen
  obtain ⟨q, hq⟩ := hI.hdr_exists
  have ho := hI.entry_owned hzE
  have hqE := hI.hdr_entry hq
  have lvq : g.lv z = g.lv q := hI.entry_lev_eq hzE hqE
  have zq : z = q := by
    refine Classical.byContradiction fun ne => ?_
    have pz : par z = some q :=
      hP z (some q) (Or.inl ⟨S0, A, S, ph, q, hT, D, hq, ho, Or.inl ⟨ne, rfl⟩⟩)
    rcases hfl with e0 | ⟨p, hp, hlt⟩
    · rw [pz] at e0; exact absurd e0 (by simp)
    · rw [pz] at hp
      have := Option.some.inj hp
      rw [← this] at hlt
      omega
  rw [← zq] at hq
  exact ⟨S0, A, S, ph, hT, D, hq, e, he, hne⟩

theorem NeedFlatten.of_irrH (par : Nat → Option Nat) {z : Nat} (h : g.IrrH z)
    (hfl : par z = none ∨ ∃ p, par z = some p ∧ g.lv p < g.lv z) : g.NeedFlatten par z :=
  ⟨h.steenIrr, hfl⟩

/-! ### Level components and their least level -/

theorem cmp_minlevel : ∀ k, ∀ {j u : Nat}, g.lv u - j = k → j ≤ g.lv u →
    ∃ m, j ≤ m ∧ (∀ w, g.Cmp j u w ↔ g.Cmp m u w) ∧ ∃ a, g.Cmp m u a ∧ g.lv a = m := by
  intro k
  induction k with
  | zero =>
    intro j u hk hj
    have e : g.lv u = j := by omega
    exact ⟨j, Nat.le_refl _, fun _ => Iff.rfl, u, sccJ_refl hj, e⟩
  | succ k ih =>
    intro j u hk hj
    by_cases ex : ∃ a, g.Cmp j u a ∧ g.lv a = j
    · exact ⟨j, Nat.le_refl _, fun _ => Iff.rfl, ex⟩
    · have ge : ∀ a, g.Cmp j u a → j + 1 ≤ g.lv a := by
        intro a ca
        have h1 : j ≤ g.lv a := ca.2.1
        have h2 : g.lv a ≠ j := fun e => ex ⟨a, ca, e⟩
        omega
      have cuu : g.Cmp j u u := sccJ_refl hj
      have hu1 : j + 1 ≤ g.lv u := ge u cuu
      have eq : ∀ w, g.Cmp j u w ↔ g.Cmp (j + 1) u w := by
        intro w
        constructor
        · intro cw
          have mono : ∀ a b, inside g.C.edge (g.Cmp j u) a b →
              inside g.C.edge (GE g.C.edge g.r g.verts (j + 1)) a b :=
            fun a b t => ⟨ge a t.1, ge b t.2.1, t.2.2⟩
          exact ⟨ge u cuu, ge w cw, reach_mono mono (cmp_path cuu cw), reach_mono mono (cmp_path cw cuu)⟩
        · intro cw
          exact sccJ_mono (Nat.le_succ j) cw
      obtain ⟨m, hm, e2, a, ha, hl⟩ := ih (j := j + 1) (u := u) (by omega) hu1
      exact ⟨m, by omega, fun w => (eq w).trans (e2 w), a, ha, hl⟩

/-! ### Ownership inside a region -/

theorem own_desc (hT : g.TopReg S0) : ∀ n, ∀ {A S : Nat → Prop} {ph : Option Nat},
    g.RegH S0 A S ph → countP S g.verts = n → ∀ z, S z →
    ∃ A2 S2 ph2 q2, g.RegH S0 A2 S2 ph2 ∧ g.IsMin S2 q2 ∧ g.Owned A2 S2 z ∧ (∀ w, S2 w → S w) ∧
      ((ph2 = ph ∧ ∀ w, S2 w ↔ S w) ∨ ∃ p, ph2 = some p ∧ S p) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro A S ph D hcnt z hz
    have hI := steen_inv hT D.steen
    obtain ⟨q, hq⟩ := hI.hdr_exists
    by_cases hch : ∃ S', g.ChildOf A S S' ∧ S' z
    · obtain ⟨S', hS'c, hz'⟩ := hch
      have lt := hI.child_count_lt hS'c
      have D' := RegH.child S' D hq hS'c
      obtain ⟨c, hc, hS', nt⟩ := hS'c
      have sub := hI.child_sub hc (fun _ => Iff.rfl) hS'
      obtain ⟨A2, S2, ph2, q2, D2, hq2, ho, sub2, c2⟩ :=
        ih (countP S' g.verts) (by omega) D' rfl z hz'
      refine ⟨A2, S2, ph2, q2, D2, hq2, ho, fun w h => sub w (sub2 w h), Or.inr ?_⟩
      rcases c2 with ⟨e, _⟩ | ⟨p, e, sp⟩
      · exact ⟨q, e, hq.1⟩
      · exact ⟨p, e, sub p sp⟩
    · exact ⟨A, S, ph, q, D, hq, ⟨hz, hch⟩, fun _ h => h, Or.inl ⟨rfl, fun _ => Iff.rfl⟩⟩

/-! ### The Steensgaard parent and the classes above it -/

theorem SteenPar.some_data {z c : Nat} (h : g.SteenPar z (some c)) :
    ∃ S0 A S ph q, g.TopReg S0 ∧ g.RegH S0 A S ph ∧ g.IsMin S q ∧ g.Owned A S z ∧
      ((z ≠ q ∧ c = q) ∨ (z = q ∧ ph = some c)) := by
  rcases h with ⟨S0, A, S, ph, q, hT, D, hq, ho, c1⟩ | ⟨_, e⟩
  · refine ⟨S0, A, S, ph, q, hT, D, hq, ho, ?_⟩
    rcases c1 with ⟨ne, e⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨ne, Option.some.inj e⟩
    · exact Or.inr ⟨e1, e2.symm⟩
  · exact absurd e (by simp)

/-- **A vertex below its parent is the preorder minimum of its class one level above the parent.** -/
theorem SteenPar.rep {z c : Nat} (h : g.SteenPar z (some c)) (hz : g.lv c < g.lv z) :
    g.IsMin (g.Cmp (g.lv c + 1) z) z := by
  obtain ⟨S0, A, S, ph, q, hT, D, hq, ho, c1⟩ := h.some_data
  have hI := steen_inv hT D.steen
  rcases c1 with ⟨ne, hcq⟩ | ⟨hzq, hph⟩
  · subst hcq
    have low : ∀ x, (A x ∨ Entries (cutE g.C.edge A) g.r S x) → g.lv x < g.lv c + 1 := by
      intro x hx
      have : g.lv x ≤ g.lv c := by
        rcases hx with ha | he
        · exact hI.levA x c ha hq.1
        · exact hI.entry_le he hq.1
      omega
    have single := hI.owned_single ho low
    exact ⟨sccJ_refl (by show g.lv c + 1 ≤ g.lv z; omega), fun s hs => by rw [single s hs]; exact Nat.le_refl _⟩
  · subst hph
    obtain ⟨A0, P, ph0, D0, hpP, hch, rfl⟩ := D.parent_data
    obtain ⟨c0, hc0, hS', nt⟩ := hch
    have hIP := steen_inv hT D0.steen
    have comp := hIP.comp_in_child hc0 (fun _ => Iff.rfl) hS' hpP (j := g.lv c + 1) (by omega) ho.1
    subst hzq
    exact ⟨sccJ_refl (by show g.lv c + 1 ≤ g.lv _; omega), fun s hs => hq.2 s (comp s hs)⟩

end SglCtx

end LNF.Irreducible
