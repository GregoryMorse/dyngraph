module

public import LNF.Irreducible.SteenLevels

public section

/-! Steensgaard parents, the converter's climb, and flattening anchors (round M03, part 2).

`steensgaard_loops` assigns parents as follows (`lnf_offline.py`): the header of a region gets the header of the
enclosing region as parent; every other vertex that is not in a child region (a secondary entry, or a vertex
that is a singleton component of the cut graph) gets the header of the region as parent; a vertex in no
region gets none.  `RegH` is the region recursion carrying the parent header, `Owned` says a vertex is in a
region but in none of its children, and `SteenPar` is the resulting parent relation.

* C1 `climb_rep`: the converter's `findLoopParent` climb from `z` (follow parents while the parent's dominator
  level exceeds `i`) ends at `minpre (SCC_{i+1}(z))`, for every `par` agreeing with `SteenPar`;
* C2 `anchor_iff_top`: `needFlatten z` (an `IRREDUCIBLE` vertex with absent or strictly higher parent) holds iff `z` is
  the preorder minimum of a level component with at least two vertices of its own level;
* `steenPar_exists`: every vertex has a parent value. -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

namespace SglCtx
variable (g : SglCtx)

/-- `S'` is a child region of `S` (cut set `A`): a non-trivial component of the cut graph in which the entries
of `S` are cut as well. -/
@[expose] def ChildOf (A S S' : Nat → Prop) : Prop :=
  ∃ c, S c ∧
    (∀ v, S' v ↔ SccIn (cutE g.C.edge (fun x => A x ∨ Entries (cutE g.C.edge A) g.r S x)) c v) ∧
    Nontriv (cutE g.C.edge (fun x => A x ∨ Entries (cutE g.C.edge A) g.r S x)) S'

/-- The region recursion carrying the header of the parent region (`none` for a top region). -/
inductive RegH (S0 : Nat → Prop) : (Nat → Prop) → (Nat → Prop) → Option Nat → Prop
  | top : RegH S0 (fun _ => False) S0 none
  | child {A S : Nat → Prop} {ph : Option Nat} {q : Nat} (S' : Nat → Prop) :
      RegH S0 A S ph → g.IsMin S q → g.ChildOf A S S' →
      RegH S0 (fun x => A x ∨ Entries (cutE g.C.edge A) g.r S x) S' (some q)

/-- A vertex of `S` that lies in none of the children of `S`. -/
@[expose] def Owned (A S : Nat → Prop) (z : Nat) : Prop := S z ∧ ¬ ∃ S', g.ChildOf A S S' ∧ S' z

/-- The Steensgaard parent relation (`none` is the parent value `0`). -/
@[expose] def SteenPar (z : Nat) (p : Option Nat) : Prop :=
  (∃ S0 A S ph q, g.TopReg S0 ∧ g.RegH S0 A S ph ∧ g.IsMin S q ∧ g.Owned A S z ∧
      ((z ≠ q ∧ p = some q) ∨ (z = q ∧ p = ph))) ∨
  ((¬ ∃ S0 A S ph, g.TopReg S0 ∧ g.RegH S0 A S ph ∧ S z) ∧ p = none)

/-- The converter's `findLoopParent` climb: follow parents while the parent's level exceeds `i`. -/
inductive Climb (par : Nat → Option Nat) (i : Nat) : Nat → Nat → Prop
  | stop {z : Nat} : (¬ ∃ p, par z = some p ∧ i < g.lv p) → Climb par i z z
  | step {z p r : Nat} : par z = some p → i < g.lv p → Climb par i p r → Climb par i z r

variable {g}
variable {S0 : Nat → Prop} {A S : Nat → Prop}

theorem RegH.steen {ph : Option Nat} (D : g.RegH S0 A S ph) : SteenReg g.C.edge g.r S0 A S := by
  induction D with
  | top => exact SteenReg.top
  | @child A S ph q S' _ _ hch ih =>
    obtain ⟨c, hc, hS', nt⟩ := hch
    exact SteenReg.child S' ih hc hS' nt

theorem steen_regH (hT : g.TopReg S0) (h : SteenReg g.C.edge g.r S0 A S) :
    ∃ ph, g.RegH S0 A S ph := by
  induction h with
  | top => exact ⟨none, RegH.top⟩
  | @child A S c S' hreg hc hS' nt ih =>
    obtain ⟨ph, D⟩ := ih
    obtain ⟨q, hq⟩ := (steen_inv hT hreg).hdr_exists
    exact ⟨some q, RegH.child S' D hq ⟨c, hc, hS', nt⟩⟩

theorem RegH.inv (hT : g.TopReg S0) {ph : Option Nat} (D : g.RegH S0 A S ph) : g.RegInv A S :=
  steen_inv hT D.steen

theorem RegH.eq_top (D : g.RegH S0 A S none) : A = (fun _ => False) ∧ S = S0 := by
  cases D with
  | top => exact ⟨rfl, rfl⟩

theorem RegH.parent_data {p : Nat} (D : g.RegH S0 A S (some p)) :
    ∃ A0 P ph0, g.RegH S0 A0 P ph0 ∧ g.IsMin P p ∧ g.ChildOf A0 P S ∧
      A = (fun x => A0 x ∨ Entries (cutE g.C.edge A0) g.r P x) := by
  cases D with
  | @child A0 P ph0 q S' D' hq hch => exact ⟨A0, P, ph0, D', hq, hch, rfl⟩

/-- The parent header is no deeper than any vertex of the region. -/
theorem RegH.par_le (hT : g.TopReg S0) {ph : Option Nat} (D : g.RegH S0 A S ph) {p : Nat}
    (hp : ph = some p) : ∀ z, S z → g.lv p ≤ g.lv z := by
  cases D with
  | top => cases hp
  | @child A P ph' q S' D' hq hch =>
    obtain ⟨c, hc, hS', nt⟩ := hch
    have hI := steen_inv hT D'.steen
    have sub := hI.child_sub hc (fun _ => Iff.rfl) hS'
    have hpq : q = p := Option.some.inj hp
    intro z hz
    rw [← hpq]
    exact hI.entry_le (hI.hdr_entry hq) (sub z hz)

/-! ### Ownership -/

theorem RegInv.entry_owned (h : g.RegInv A S) {e : Nat} (he : Entries (cutE g.C.edge A) g.r S e) :
    g.Owned A S e := by
  refine ⟨he.1, ?_⟩
  rintro ⟨S', ⟨c, hc, hS', nt⟩, hz⟩
  exact (h.child hc (fun _ => Iff.rfl) hS' nt).disj e hz (Or.inr he)

theorem RegInv.child_count_lt (h : g.RegInv A S) {S' : Nat → Prop} (hch : g.ChildOf A S S') :
    countP S' g.verts < countP S g.verts := by
  obtain ⟨c, hc, hS', nt⟩ := hch
  have h' := h.child hc (fun _ => Iff.rfl) hS' nt
  have sub := h.child_sub hc (fun _ => Iff.rfl) hS'
  obtain ⟨x, hx⟩ := h.exists_entry
  exact countP_lt (fun y hy => sub y hy) (fun sx => h'.disj x sx (Or.inr hx)) hx.1 g.verts
    (h.vs x hx.1)

/-- Every vertex of a region is owned by some region (the innermost one containing it). -/
theorem owner_exists (hT : g.TopReg S0) : ∀ n, ∀ {A S : Nat → Prop} {ph : Option Nat},
    g.RegH S0 A S ph → countP S g.verts = n → ∀ z, S z →
      ∃ A2 S2 ph2, g.RegH S0 A2 S2 ph2 ∧ g.Owned A2 S2 z := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro A S ph D hcnt z hz
    by_cases hch : ∃ S', g.ChildOf A S S' ∧ S' z
    · obtain ⟨S', hS'c, hz'⟩ := hch
      have hI := steen_inv hT D.steen
      obtain ⟨q, hq⟩ := hI.hdr_exists
      have lt := hI.child_count_lt hS'c
      exact ih _ (by omega) (RegH.child S' D hq hS'c) rfl z hz'
    · exact ⟨A, S, ph, D, hz, hch⟩

theorem steenPar_exists (z : Nat) : ∃ p, g.SteenPar z p := by
  by_cases hreg : ∃ S0 A S ph, g.TopReg S0 ∧ g.RegH S0 A S ph ∧ S z
  · obtain ⟨S0, A, S, ph, hT, D, hz⟩ := hreg
    obtain ⟨A2, S2, ph2, D2, ho⟩ := owner_exists hT _ D rfl z hz
    obtain ⟨q, hq⟩ := (steen_inv hT D2.steen).hdr_exists
    by_cases e : z = q
    · exact ⟨ph2, Or.inl ⟨S0, A2, S2, ph2, q, hT, D2, hq, ho, Or.inr ⟨e, rfl⟩⟩⟩
    · exact ⟨some q, Or.inl ⟨S0, A2, S2, ph2, q, hT, D2, hq, ho, Or.inl ⟨e, rfl⟩⟩⟩
  · exact ⟨none, Or.inr ⟨hreg, rfl⟩⟩

/-- A parent is never deeper than its child. -/
theorem SteenPar.le {z p : Nat} (h : g.SteenPar z (some p)) : g.lv p ≤ g.lv z := by
  rcases h with ⟨S0, A, S, ph, q, hT, D, hq, ho, c⟩ | ⟨_, e⟩
  · have hI := steen_inv hT D.steen
    rcases c with ⟨_, e⟩ | ⟨_, e⟩
    · have pq : p = q := Option.some.inj e
      rw [pq]
      exact hI.entry_le (hI.hdr_entry hq) ho.1
    · exact D.par_le hT e.symm z ho.1
  · exact absurd e (by simp)

/-! ### Level components inside regions -/

theorem TopReg.cmp_sub (hT : g.TopReg S0) {q : Nat} (hq : S0 q) {j v : Nat} (c : g.Cmp j q v) :
    S0 v := by
  obtain ⟨c0, _, _, hscc, _⟩ := hT
  have s := (hscc q).1 hq
  exact (hscc v).2 ⟨reach_trans s.1 (reach_of_inside c.2.2.1),
    reach_trans (reach_of_inside c.2.2.2) s.2⟩

/-- Members of a region are in the level component (at any level up to the header's) of its header. -/
theorem RegInv.cmp_hdr (h : g.RegInv A S) {q z k : Nat} (hq : g.IsMin S q) (hz : S z)
    (hk : k ≤ g.lv q) : g.Cmp k z q := by
  have he := h.hdr_entry hq
  have hl : ∀ w, S w → k ≤ g.lv w := fun w hw => Nat.le_trans hk (h.entry_le he hw)
  exact ⟨hl z hz, hl q hq.1, reach_mono (fun a b t => ⟨hl a t.1, hl b t.2.1, t.2.2⟩) (h.path hz hq.1),
    reach_mono (fun a b t => ⟨hl a t.1, hl b t.2.1, t.2.2⟩) (h.path hq.1 hz)⟩

theorem isMin_cmp_congr {j u w r : Nat} (c : g.Cmp j u w) (h : g.IsMin (g.Cmp j w) r) :
    g.IsMin (g.Cmp j u) r :=
  ⟨sccJ_trans c h.1, fun s hs => h.2 s (sccJ_trans (sccJ_symm c) hs)⟩

/-- An owned vertex whose component at a level above the cut set is just itself. -/
theorem RegInv.owned_single (h : g.RegInv A S) {z j : Nat} (hz : g.Owned A S z)
    (low : ∀ x, (A x ∨ Entries (cutE g.C.edge A) g.r S x) → g.lv x < j) :
    ∀ w, g.Cmp j z w → w = z := by
  intro w cw
  refine Classical.byContradiction fun ne => hz.2 ?_
  have cvv : g.Cmp j z z := sccJ_refl cw.1
  have inC : ∀ x y, inside g.C.edge (g.Cmp j z) x y →
      cutE g.C.edge (fun x => A x ∨ Entries (cutE g.C.edge A) g.r S x) x y := by
    intro x y t
    refine ⟨t.2.2, fun ay => ?_⟩
    have h1 : j ≤ g.lv y := t.2.1.2.1
    have h2 := low y ay
    omega
  have hCC : ∀ u, g.Cmp j z u → SccIn
      (cutE g.C.edge (fun x => A x ∨ Entries (cutE g.C.edge A) g.r S x)) z u :=
    fun u cu => ⟨reach_mono inC (cmp_path cvv cu), reach_mono inC (cmp_path cu cvv)⟩
  refine ⟨fun u => SccIn (cutE g.C.edge
    (fun x => A x ∨ Entries (cutE g.C.edge A) g.r S x)) z u,
    ⟨z, hz.1, fun _ => Iff.rfl, ?_⟩, scc_refl _ z⟩
  exact Or.inl ⟨w, z, hCC w cw, scc_refl _ z, ne⟩

/-- Below a child region's parent header, a level component through a vertex of the child lies in the child. -/
theorem RegInv.comp_in_child (h : g.RegInv A S) {A' S' : Nat → Prop} {c : Nat} (hc : S c)
    (hA' : ∀ x, A' x ↔ (A x ∨ Entries (cutE g.C.edge A) g.r S x))
    (hS' : ∀ v, S' v ↔ SccIn (cutE g.C.edge A') c v)
    {p : Nat} (hp : g.IsMin S p) {j : Nat} (hj : g.lv p < j) {z : Nat} (zS : S' z) :
    ∀ v, g.Cmp j z v → S' v := by
  intro v cv
  have hlow : ∀ a, A' a → g.lv a ≤ g.lv p := by
    intro a ha
    rcases (hA' a).1 ha with ha | ha
    · exact h.levA a p ha hp.1
    · exact h.entry_le ha hp.1
  have inC : ∀ a b, inside g.C.edge (GE g.C.edge g.r g.verts j) a b → cutE g.C.edge A' a b := by
    intro a b t
    refine ⟨t.2.2, fun ab => ?_⟩
    have h1 : j ≤ g.lv b := t.2.1
    have h2 := hlow b ab
    omega
  exact (hS' v).2 (scc_trans ((hS' z).1 zS) ⟨reach_mono inC cv.2.2.1, reach_mono inC cv.2.2.2⟩)

/-! ### C1: the climb ends at the representative -/

theorem climb_generic (par : Nat → Option Nat) (h : g.RegInv A S) {q : Nat} (hq : g.IsMin S q)
    {ph : Option Nat}
    (hpar : ∀ z, g.Owned A S z → z ≠ q → par z = some q)
    (hphq : par q = ph)
    (hall : ph = none → ∀ j v, g.Cmp j q v → S v)
    (hsome : ∀ p, ph = some p →
      (∀ j, g.lv p < j → ∀ v, g.Cmp j q v → S v) ∧
      (∀ i, i < g.lv p → ∃ r, g.IsMin (g.Cmp (i + 1) p) r ∧ g.Climb par i p r) ∧
      (∀ i, i < g.lv p → g.Cmp (i + 1) q p)) :
    ∀ i z, g.Owned A S z → i < g.lv z →
      ∃ r, g.IsMin (g.Cmp (i + 1) z) r ∧ g.Climb par i z r := by
  have hE := h.hdr_entry hq
  have hqO := h.entry_owned hE
  have header : ∀ i, i < g.lv q → ∃ r, g.IsMin (g.Cmp (i + 1) q) r ∧ g.Climb par i q r := by
    intro i hi
    have cq : g.Cmp (i + 1) q q := sccJ_refl hi
    cases ph with
    | none =>
      refine ⟨q, ⟨cq, fun s hs => hq.2 s (hall rfl _ _ hs)⟩, Climb.stop ?_⟩
      rintro ⟨p, hp, _⟩
      rw [hphq] at hp
      exact absurd hp (by simp)
    | some p =>
      obtain ⟨hcomp, hup, hcmp⟩ := hsome p rfl
      by_cases lp : i < g.lv p
      · obtain ⟨r, rmin, cl⟩ := hup i lp
        exact ⟨r, isMin_cmp_congr (hcmp i lp) rmin, Climb.step hphq lp cl⟩
      · refine ⟨q, ⟨cq, fun s hs => hq.2 s (hcomp (i + 1) (by omega) s hs)⟩, Climb.stop ?_⟩
        rintro ⟨p', hp', hlt⟩
        rw [hphq] at hp'
        have e := Option.some.inj hp'
        rw [← e] at hlt
        exact lp hlt
  intro i z hz hi
  by_cases zq : z = q
  · rw [zq] at hi ⊢
    exact header i hi
  · have pz := hpar z hz zq
    by_cases lq : i < g.lv q
    · obtain ⟨r, rmin, cl⟩ := header i lq
      have c : g.Cmp (i + 1) z q := h.cmp_hdr hq hz.1 lq
      exact ⟨r, isMin_cmp_congr c rmin, Climb.step pz lq cl⟩
    · have low : ∀ x, (A x ∨ Entries (cutE g.C.edge A) g.r S x) → g.lv x < i + 1 := by
        intro x hx
        have : g.lv x ≤ g.lv q := by
          rcases hx with ha | he
          · exact h.levA x q ha hq.1
          · exact h.entry_le he hq.1
        omega
      have single := h.owned_single hz low
      refine ⟨z, ⟨sccJ_refl hi, fun s hs => ?_⟩, Climb.stop ?_⟩
      · rw [single s hs]; exact Nat.le_refl _
      · rintro ⟨p, hp, hlt⟩
        rw [pz] at hp
        have e := Option.some.inj hp
        rw [← e] at hlt
        exact lq hlt

theorem climb_region (hT : g.TopReg S0) (par : Nat → Option Nat)
    (hP : ∀ z p, g.SteenPar z p → par z = p) {ph : Option Nat} (D : g.RegH S0 A S ph) :
    ∀ i z, g.Owned A S z → i < g.lv z →
      ∃ r, g.IsMin (g.Cmp (i + 1) z) r ∧ g.Climb par i z r := by
  induction D with
  | top =>
    have hI := RegInv.top hT
    obtain ⟨q, hq⟩ := hI.hdr_exists
    refine climb_generic (ph := none) par hI hq ?_ ?_ ?_ ?_
    · intro z hz ne
      exact hP z (some q) (Or.inl ⟨S0, _, S0, none, q, hT, RegH.top, hq, hz, Or.inl ⟨ne, rfl⟩⟩)
    · exact hP q none (Or.inl ⟨S0, _, S0, none, q, hT, RegH.top, hq,
        hI.entry_owned (hI.hdr_entry hq), Or.inr ⟨rfl, rfl⟩⟩)
    · intro _ j v c
      exact hT.cmp_sub hq.1 c
    · intro p hp
      cases hp
  | @child A P ph' q S' D' hq hch ih =>
    obtain ⟨c, hc, hS', nt⟩ := hch
    have hIP := steen_inv hT D'.steen
    have hI := hIP.child hc (fun _ => Iff.rfl) hS' nt
    obtain ⟨q', hq'⟩ := hI.hdr_exists
    have D2 : g.RegH S0 _ S' (some q) := RegH.child S' D' hq ⟨c, hc, hS', nt⟩
    have sub := hIP.child_sub hc (fun _ => Iff.rfl) hS'
    refine climb_generic (ph := some q) par hI hq' ?_ ?_ ?_ ?_
    · intro z hz ne
      exact hP z (some q') (Or.inl ⟨S0, _, S', some q, q', hT, D2, hq', hz, Or.inl ⟨ne, rfl⟩⟩)
    · exact hP q' (some q) (Or.inl ⟨S0, _, S', some q, q', hT, D2, hq',
        hI.entry_owned (hI.hdr_entry hq'), Or.inr ⟨rfl, rfl⟩⟩)
    · intro e
      cases e
    · intro p hp
      have pq : q = p := Option.some.inj hp
      rw [← pq]
      refine ⟨?_, ?_, ?_⟩
      · intro j hj v cv
        exact hIP.comp_in_child hc (fun _ => Iff.rfl) hS' hq hj hq'.1 v cv
      · intro i hi
        exact ih i q (hIP.entry_owned (hIP.hdr_entry hq)) hi
      · intro i hi
        exact hIP.cmp_hdr hq (sub q' hq'.1) hi

/-- **C1.**  For every parent array agreeing with the Steensgaard parent relation, the converter's climb from `z`
(while the parent's level exceeds `i`) ends at the preorder minimum of the level-`(i+1)` component of `z`, and
at `z` itself when `z` is no deeper than `i`. -/
theorem climb_rep (par : Nat → Option Nat) (hP : ∀ z p, g.SteenPar z p → par z = p)
    {z : Nat} (hz : z ∈ g.verts) (i : Nat) :
    (g.lv z ≤ i → g.Climb par i z z) ∧
    (i < g.lv z → ∃ r, g.IsMin (g.Cmp (i + 1) z) r ∧ g.Climb par i z r) := by
  constructor
  · intro hle
    obtain ⟨p0, hp0⟩ := steenPar_exists (g := g) z
    have e0 : par z = p0 := hP z p0 hp0
    refine Climb.stop ?_
    rintro ⟨p, hp, hlt⟩
    rw [e0] at hp
    rw [hp] at hp0
    have := hp0.le
    omega
  · intro hi
    by_cases hreg : ∃ S0 A S ph, g.TopReg S0 ∧ g.RegH S0 A S ph ∧ S z
    · obtain ⟨S0, A, S, ph, hT, D, hzS⟩ := hreg
      obtain ⟨A2, S2, ph2, D2, ho⟩ := owner_exists hT _ D rfl z hzS
      exact climb_region hT par hP D2 i z ho hi
    · have pz : par z = none := hP z none (Or.inr ⟨hreg, rfl⟩)
      refine ⟨z, ⟨sccJ_refl hi, fun s hs => ?_⟩, Climb.stop ?_⟩
      · refine Classical.byContradiction fun nle => hreg ?_
        have ne : s ≠ z := fun e => nle (by rw [e]; exact Nat.le_refl _)
        have hT : g.TopReg (fun w => SccIn g.C.edge z w) := by
          refine ⟨z, hz, scc_refl _ z, fun w => Iff.rfl, Or.inl ⟨s, z, ?_, scc_refl _ z, ne⟩⟩
          exact ⟨reach_of_inside hs.2.2.1, reach_of_inside hs.2.2.2⟩
        exact ⟨_, _, _, none, hT, RegH.top, scc_refl _ z⟩
      · rintro ⟨p, hp, _⟩
        rw [pz] at hp
        exact absurd hp (by simp)

/-! ### C2: flattening anchors -/

/-- `IRREDUCIBLE` vertices: the entries of a region with at least two entries. -/
@[expose] def SteenIrr (z : Nat) : Prop :=
  ∃ S0 A S ph, g.TopReg S0 ∧ g.RegH S0 A S ph ∧ Entries (cutE g.C.edge A) g.r S z ∧
    ∃ e, Entries (cutE g.C.edge A) g.r S e ∧ e ≠ z

/-- A flattening anchor: an `IRREDUCIBLE` vertex whose parent is absent or strictly higher in the dominator tree. -/
@[expose] def NeedFlatten (par : Nat → Option Nat) (z : Nat) : Prop :=
  g.SteenIrr z ∧ (par z = none ∨ ∃ p, par z = some p ∧ g.lv p < g.lv z)

/-- A cluster level component: a level component with at least two vertices of its own level. -/
@[expose] def TopC (j : Nat) (S : Nat → Prop) : Prop :=
  ∃ v, v ∈ g.verts ∧ (∀ w, S w ↔ g.Cmp j v w) ∧
    ∃ a b, S a ∧ S b ∧ a ≠ b ∧ g.lv a = j ∧ g.lv b = j

/-- A single entry dominates the whole region. -/
theorem RegInv.dom_of_single_entry (h : g.RegInv A S) {e : Nat}
    (only : ∀ e', Entries (cutE g.C.edge A) g.r S e' → e' = e) : ∀ w, S w → g.Dm e w := by
  intro w sw av
  have key : ∀ y, AvoidFrom g.r g.C.edge e y → S y → False := by
    intro y ay
    induction ay with
    | root hne =>
      intro sy
      exact hne (only _ (h.entry_iff.2 ⟨sy, Or.inl rfl⟩)).symm
    | @step x y' ax ey ne ih =>
      intro sy'
      by_cases sx : S x
      · exact ih sx
      · exact ne (only y' (h.entry_iff.2 ⟨sy', Or.inr ⟨x, sx, ey⟩⟩))
  exact key w av sw

theorem anchor_iff_top (par : Nat → Option Nat) (hP : ∀ z p, g.SteenPar z p → par z = p)
    {z : Nat} (hz : z ∈ g.verts) :
    g.NeedFlatten par z ↔ ∃ S, g.TopC (g.lv z) S ∧ g.IsMin S z := by
  constructor
  · rintro ⟨⟨S0, A, S, ph, hT, D, hzE, e, he, hne⟩, hfl⟩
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
    rw [← zq] at hq hqE
    have pz : par z = ph :=
      hP z ph (Or.inl ⟨S0, A, S, ph, z, hT, D, hq, ho, Or.inr ⟨rfl, rfl⟩⟩)
    have lvl : ∀ w, S w ↔ g.Cmp (g.lv z) z w := by
      cases ph with
      | none =>
        obtain ⟨hA, hS⟩ := D.eq_top
        subst hS
        have tl := RegInv.top_level hT hq
        exact fun w => ⟨tl.1 w, tl.2 w⟩
      | some p =>
        rcases hfl with e0 | ⟨p', hp', hlt⟩
        · rw [pz] at e0; exact absurd e0 (by simp)
        · rw [pz] at hp'
          have pp : p' = p := (Option.some.inj hp').symm
          rw [pp] at hlt
          obtain ⟨A0, P, ph0, D0, hpP, hch, rfl⟩ := D.parent_data
          obtain ⟨c, hc, hS', nt⟩ := hch
          have hIP := steen_inv hT D0.steen
          have hcl := hIP.child_level hc (fun _ => Iff.rfl) hS' nt hpP hq
          exact fun w => ⟨fun sw => hcl.2.1 w sw, fun cw => hcl.2.2.1 hlt w cw⟩
    refine ⟨S, ⟨z, hz, lvl, z, e, hq.1, he.1, fun e' => hne e'.symm, rfl, ?_⟩, hq⟩
    exact (hI.entry_lev_eq he hqE)
  · rintro ⟨R, ⟨v, hv, hiff, a, b, ra, rb, ne, la, lb⟩, hmin⟩
    have cza : g.Cmp (g.lv z) v z := (hiff z).1 hmin.1
    obtain ⟨A, S, ⟨S0, hT, hs⟩, hext⟩ := levelscc_is_region hv ⟨a, b, (hiff a).1 ra, (hiff b).1 rb, ne⟩
      ⟨a, la, (hiff a).1 ra⟩
    obtain ⟨ph, D⟩ := steen_regH hT hs
    have hI := steen_inv hT hs
    have ext : ∀ w, S w ↔ R w := fun w => (hext w).trans (hiff w).symm
    have hqS : g.IsMin S z :=
      ⟨(ext z).2 hmin.1, fun s hs' => hmin.2 s ((ext s).1 hs')⟩
    have hqE := hI.hdr_entry hqS
    have ho := hI.entry_owned hqE
    -- at least two entries
    have two : ∃ e', Entries (cutE g.C.edge A) g.r S e' ∧ e' ≠ z := by
      refine Classical.byContradiction fun none' => ?_
      have only : ∀ e', Entries (cutE g.C.edge A) g.r S e' → e' = z :=
        fun e' he' => Classical.byContradiction fun n => none' ⟨e', he', n⟩
      have domS := hI.dom_of_single_entry only
      have zm := hz
      have strict : ∀ w, S w → w ≠ z → g.lv z < g.lv w := by
        intro w sw wz
        exact lev_lt g.C g.r g.verts (g.anc z zm) (g.anc w (hI.vs w sw)) (fun e => wz e.symm)
          (domS w sw) zm
      by_cases az : a = z
      · have bz : b ≠ z := fun e => ne (az.trans e.symm)
        have := strict b ((ext b).2 rb) bz
        omega
      · have := strict a ((ext a).2 ra) az
        omega
    have pz : par z = ph := hP z ph (Or.inl ⟨S0, A, S, ph, z, hT, D, hqS, ho, Or.inr ⟨rfl, rfl⟩⟩)
    refine ⟨⟨S0, A, S, ph, hT, D, hqE, two⟩, ?_⟩
    cases ph with
    | none => exact Or.inl pz
    | some p =>
      right
      refine ⟨p, pz, ?_⟩
      obtain ⟨A0, P, ph0, D0, hpP, hch, rfl⟩ := D.parent_data
      obtain ⟨c, hc, hS', nt⟩ := hch
      have hIP := steen_inv hT D0.steen
      have hcl := hIP.child_level hc (fun _ => Iff.rfl) hS' nt hpP hqS
      have le := hcl.1
      refine Classical.byContradiction fun nlt => ?_
      have eq : g.lv p = g.lv z := by omega
      obtain ⟨cpz, nS⟩ := hcl.2.2.2 eq
      apply nS
      refine (ext p).2 ((hiff p).2 ?_)
      exact sccJ_trans cza cpz

end SglCtx

end LNF.Irreducible
