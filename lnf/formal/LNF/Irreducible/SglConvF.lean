module

public import LNF.Irreducible.SglConvE

public section

/-! The Steensgaard-to-SGL converter (round M04, part 3): the Steensgaard types.

`StTyp v t` reads the types that `steensgaard_loops` assigns off the region recursion `RegH`
(pseudo-code `scc_loops`):

* the header of a region with at least two entries is `IRREDUCIBLE` (3);
* the header of a single-entry region with at least two vertices is `REDUCIBLE` (2);
* a one-vertex region (a self loop) is `SELF` (1): `scc_loops` treats `len(scc) == 1` as a leaf;
* every other vertex is a leaf of the cut graph of its owning region: `NONHEADER` (0) if it is an entry of
  the region (the entries lose their in-edges before the recursion), else `SELF` iff it has a self loop;
* a vertex outside every region is a leaf of the whole graph.

Facts: totality (`stTyp_total`), `StTyp v 3 ↔ IrrH v`, and `stTyp_base`: a Steensgaard type of a vertex that
is not the header or a listed member of a cluster equals the SGL base type `BaseT`. -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

namespace SglCtx
variable (g : SglCtx)

/-- The type `steensgaard_loops` assigns to `v` (`IRREDUCIBLE = 3`, `REDUCIBLE = 2`, `SELF = 1`,
`NONHEADER = 0`). -/
@[expose] def StTyp (v t : Nat) : Prop :=
  (∃ S0 A S ph, g.TopReg S0 ∧ g.RegH S0 A S ph ∧ g.IsMin S v ∧
    ((∃ e, Entries (cutE g.C.edge A) g.r S e ∧ e ≠ v) ∧ t = 3 ∨
     (∀ e, Entries (cutE g.C.edge A) g.r S e → e = v) ∧ (∃ w, S w ∧ w ≠ v) ∧ t = 2 ∨
     (∀ w, S w → w = v) ∧ t = 1)) ∨
  (∃ S0 A S ph q, g.TopReg S0 ∧ g.RegH S0 A S ph ∧ g.IsMin S q ∧ g.Owned A S v ∧ v ≠ q ∧
    (Entries (cutE g.C.edge A) g.r S v ∧ t = 0 ∨
     ¬ Entries (cutE g.C.edge A) g.r S v ∧ t = if g.C.edge v v then 1 else 0)) ∨
  ((¬ ∃ S0 A S ph, g.TopReg S0 ∧ g.RegH S0 A S ph ∧ S v) ∧ t = if g.C.edge v v then 1 else 0)

variable {g}

theorem stTyp_total (v : Nat) : ∃ t, g.StTyp v t := by
  by_cases hreg : ∃ S0 A S ph, g.TopReg S0 ∧ g.RegH S0 A S ph ∧ S v
  · obtain ⟨S0, A, S, ph, hT, D, hv⟩ := hreg
    obtain ⟨A2, S2, ph2, q2, D2, hq2, ho, _, _⟩ := own_desc hT _ D rfl v hv
    by_cases e : v = q2
    · rw [e] at ho ⊢
      by_cases multi : ∃ e', Entries (cutE g.C.edge A2) g.r S2 e' ∧ e' ≠ q2
      · exact ⟨3, Or.inl ⟨S0, A2, S2, ph2, hT, D2, hq2, Or.inl ⟨multi, rfl⟩⟩⟩
      · have only : ∀ e', Entries (cutE g.C.edge A2) g.r S2 e' → e' = q2 :=
          fun e' he' => Classical.byContradiction fun ne => multi ⟨e', he', ne⟩
        by_cases big : ∃ w, S2 w ∧ w ≠ q2
        · exact ⟨2, Or.inl ⟨S0, A2, S2, ph2, hT, D2, hq2, Or.inr (Or.inl ⟨only, big, rfl⟩)⟩⟩
        · have single : ∀ w, S2 w → w = q2 :=
            fun w hw => Classical.byContradiction fun ne => big ⟨w, hw, ne⟩
          exact ⟨1, Or.inl ⟨S0, A2, S2, ph2, hT, D2, hq2, Or.inr (Or.inr ⟨single, rfl⟩)⟩⟩
    · by_cases en : Entries (cutE g.C.edge A2) g.r S2 v
      · exact ⟨0, Or.inr (Or.inl ⟨S0, A2, S2, ph2, q2, hT, D2, hq2, ho, e, Or.inl ⟨en, rfl⟩⟩)⟩
      · exact ⟨_, Or.inr (Or.inl ⟨S0, A2, S2, ph2, q2, hT, D2, hq2, ho, e, Or.inr ⟨en, rfl⟩⟩)⟩
  · exact ⟨_, Or.inr (Or.inr ⟨hreg, rfl⟩)⟩

theorem stTyp_three {v : Nat} (h : g.StTyp v 3) : g.IrrH v := by
  rcases h with ⟨S0, A, S, ph, hT, D, hq, c⟩ | ⟨S0, A, S, ph, q, hT, D, hq, ho, ne, c⟩ | ⟨nreg, t⟩
  · rcases c with ⟨⟨e, he, hne⟩, _⟩ | ⟨_, _, t⟩ | ⟨_, t⟩
    · exact ⟨S0, A, S, ph, hT, D, hq, e, he, hne⟩
    · omega
    · omega
  · rcases c with ⟨_, t⟩ | ⟨_, t⟩
    · omega
    · split at t <;> omega
  · split at t <;> omega

theorem irrH_stTyp {v : Nat} (h : g.IrrH v) : g.StTyp v 3 := by
  obtain ⟨S0, A, S, ph, hT, D, hq, e, he, hne⟩ := h
  exact Or.inl ⟨S0, A, S, ph, hT, D, hq, Or.inl ⟨⟨e, he, hne⟩, rfl⟩⟩

/-- The program reads the type `IRREDUCIBLE`; that is exactly the header of a multi-entry region. -/
theorem styp_irr_iff (styp : Nat → Nat) (hT : ∀ v t, g.StTyp v t → styp v = t) (v : Nat) :
    styp v = 3 ↔ g.IrrH v := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := stTyp_total (g := g) v
    have := hT v t ht
    rw [h] at this
    exact stTyp_three (this ▸ ht)
  · intro h
    exact hT v 3 (irrH_stTyp h)

/-! ### Cluster headers and members -/

theorem irrMem_of_irrH {v : Nat} (h : g.IrrH v) : g.IrrMem 0 v := by
  obtain ⟨S0, A, S, ph, hT, D, hq, e, he, hne⟩ := h
  have hI := steen_inv hT D.steen
  have vm := hI.vs v hq.1
  have hqE := hI.hdr_entry hq
  have lve : g.lv e = g.lv v := hI.entry_lev_eq he hqE
  have ce : g.Cmp (g.lv v) e v := hI.cmp_hdr hq he.1 (Nat.le_refl _)
  exact irrMem_of_topLv vm ⟨v, e, sccJ_refl (Nat.le_refl _), sccJ_symm ce, fun x => hne x.symm, rfl, lve⟩

theorem irrMem_of_nonhdr_entry {A S : Nat → Prop} (hI : g.RegInv A S) {q v : Nat} (hq : g.IsMin S q)
    (hv : S v) (ne : v ≠ q) (he : Entries (cutE g.C.edge A) g.r S v) : g.IrrMem 0 v := by
  have vm := hI.vs v hv
  have lvq : g.lv v = g.lv q := hI.entry_lev_eq he (hI.hdr_entry hq)
  have cv : g.Cmp (g.lv q) v q := hI.cmp_hdr hq hv (Nat.le_refl _)
  have cv' : g.Cmp (g.lv v) v q := by rw [lvq]; exact cv
  exact irrMem_of_topLv vm ⟨v, q, sccJ_refl (Nat.le_refl _), cv', ne, rfl, lvq.symm⟩

theorem flAnc_irrH (par : Nat → Option Nat) {x r : Nat} (h : g.FlAnc par x r) : g.IrrH r := by
  obtain ⟨s, _, _, nf⟩ := h
  exact nf.1

theorem flAnc_irrMem (par : Nat → Option Nat) {x r : Nat} (h : g.FlAnc par x r) : g.IrrMem 0 r :=
  irrMem_of_irrH (flAnc_irrH par h)

/-! ### Back-J edges stay in the cut graph -/

theorem bj_cut {A : Nat → Prop} {v z : Nat} (hv : v ∈ g.verts) (low : ∀ a, A a → g.lv a ≤ g.lv v)
    (nv : ¬ A v) (b : bj g.C.edge g.r v z) :
    Reach (cutE g.C.edge A) v z ∧ Reach (cutE g.C.edge A) z v := by
  obtain ⟨e, ne, d⟩ := b
  have zm : z ∈ g.verts := g.predc z v e hv
  have rz : Reach g.C.edge g.r z := (g.mem z).1 zm
  have path := reach_inside_dom (E := g.C.edge) rz d
  have notA : ∀ w, (g.Dm v w ∧ Reach g.C.edge g.r w) → ¬ A w := by
    intro w hw aw
    by_cases ew : w = v
    · apply nv
      rw [← ew]; exact aw
    · have wm : w ∈ g.verts := (g.mem w).2 hw.2
      have lt : g.lv v < g.lv w :=
        lev_lt g.C g.r g.verts (g.anc v hv) (g.anc w wm) (fun e' => ew e'.symm) hw.1 hv
      have := low w aw
      omega
  exact ⟨reach_mono (fun a b t => ⟨t.2.2, notA b t.2.1⟩) path, Reach.tail Reach.refl ⟨e, nv⟩⟩

theorem bj_in_region {A S : Nat → Prop} (h : g.RegInv A S) {v z : Nat} (hv : S v)
    (b : bj g.C.edge g.r v z) : S z := by
  obtain ⟨c, cS, hS⟩ := h.scc
  have vm := h.vs v hv
  have cut := bj_cut vm (fun a ha => h.levA a v ha hv) (h.disj v hv) b
  have sv := (hS v).1 hv
  exact (hS z).2 ⟨reach_trans sv.1 cut.1, reach_trans cut.2 sv.2⟩

/-- A vertex owned by a region and not an entry of it is not a loop header. -/
theorem owned_nobj {A S : Nat → Prop} (h : g.RegInv A S) {v : Nat} (ho : g.Owned A S v)
    (ne : ¬ Entries (cutE g.C.edge A) g.r S v) : ∀ z, ¬ bj g.C.edge g.r v z := by
  intro z b
  obtain ⟨hvS, nch⟩ := ho
  have low : ∀ a, (A a ∨ Entries (cutE g.C.edge A) g.r S a) → g.lv a ≤ g.lv v := by
    rintro a (ha | he)
    · exact h.levA a v ha hvS
    · exact h.entry_le he hvS
  have nv : ¬ (A v ∨ Entries (cutE g.C.edge A) g.r S v) := by
    rintro (ha | he)
    · exact h.disj v hvS ha
    · exact ne he
  have cut := bj_cut (h.vs v hvS) low nv b
  apply nch
  refine ⟨fun w => SccIn (cutE g.C.edge (fun x => A x ∨ Entries (cutE g.C.edge A) g.r S x)) v w,
    ⟨v, hvS, fun _ => Iff.rfl, Or.inl ⟨v, z, ⟨Reach.refl, Reach.refl⟩, ⟨cut.1, cut.2⟩, fun e => b.2.1 e.symm⟩⟩,
    ⟨Reach.refl, Reach.refl⟩⟩

/-- The header of a single-entry region with a second vertex is a loop header. -/
theorem hdr_single_bj {A S : Nat → Prop} (h : g.RegInv A S) {v : Nat} (hq : g.IsMin S v)
    (only : ∀ e, Entries (cutE g.C.edge A) g.r S e → e = v) {w : Nat} (hw : S w) (ne : w ≠ v) :
    ∃ z, bj g.C.edge g.r v z := by
  have p := h.path hw hq.1
  rcases reach_first_hit (E := g.C.edge) (P := S) hw ne p with p' | ⟨m, _, em, sm, mv⟩
  · exfalso
    cases p' with
    | refl => exact ne rfl
    | tail _ e => exact e.2.1.2 rfl
  · exact ⟨m, em, mv, h.dom_of_single_entry only m sm⟩

/-- **A Steensgaard type of a vertex outside every cluster is its SGL base type.** -/
theorem stTyp_base {v t : Nat} (hv : v ∈ g.verts) (ht : g.StTyp v t) (nm : ¬ g.IrrMem 0 v) :
    t = g.BaseT v := by
  rcases ht with ⟨S0, A, S, ph, hT, D, hq, c⟩ | ⟨S0, A, S, ph, q, hT, D, hq, ho, ne, c⟩ | ⟨nreg, ht⟩
  · have hI := steen_inv hT D.steen
    rcases c with ⟨⟨e, he, hne⟩, _⟩ | ⟨only, ⟨w, hw, hwne⟩, ht⟩ | ⟨single, ht⟩
    · exact absurd (irrMem_of_irrH ⟨S0, A, S, ph, hT, D, hq, e, he, hne⟩) nm
    · obtain ⟨z, b⟩ := hdr_single_bj hI hq only hw hwne
      rw [ht]
      unfold BaseT
      rw [if_pos ⟨z, b⟩]
    · have nb : ¬ ∃ z, bj g.C.edge g.r v z := by
        rintro ⟨z, b⟩
        exact b.2.1 (single z (bj_in_region hI hq.1 b))
      have sl : g.C.edge v v := by
        rcases hI.nt with ⟨a, b, sa, sb, ne⟩ | ⟨a, sa, e⟩
        · exact absurd ((single a sa).trans (single b sb).symm) ne
        · rw [← single a sa]; exact e.1
      rw [ht]
      unfold BaseT
      rw [if_neg nb, if_pos sl]
  · have hI := steen_inv hT D.steen
    rcases c with ⟨en, _⟩ | ⟨nen, ht⟩
    · exact absurd (irrMem_of_nonhdr_entry hI hq ho.1 ne en) nm
    · have nb := owned_nobj hI ho nen
      have nb' : ¬ ∃ z, bj g.C.edge g.r v z := fun h => by
        obtain ⟨z, b⟩ := h
        exact nb z b
      rw [ht]
      unfold BaseT
      rw [if_neg nb']
  · have nb : ¬ ∃ z, bj g.C.edge g.r v z := by
      rintro ⟨z, b⟩
      obtain ⟨e, ne, d⟩ := b
      have zm : z ∈ g.verts := g.predc z v e hv
      have p := reach_inside_dom (E := g.C.edge) ((g.mem z).1 zm) d
      have hT : g.TopReg (fun w => SccIn g.C.edge v w) :=
        ⟨v, hv, ⟨Reach.refl, Reach.refl⟩, fun _ => Iff.rfl,
          Or.inl ⟨v, z, ⟨Reach.refl, Reach.refl⟩, ⟨reach_of_inside p, Reach.tail Reach.refl e⟩,
            fun x => ne x.symm⟩⟩
      exact nreg ⟨_, _, _, _, hT, RegH.top, Reach.refl, Reach.refl⟩
    rw [ht]
    unfold BaseT
    rw [if_neg nb]

end SglCtx

end LNF.Irreducible
