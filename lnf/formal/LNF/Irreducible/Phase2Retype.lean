module

import LNF.Irreducible.DetachExact
public import LNF.Irreducible.Phase3Run
public import LNF.Irreducible.Phase1Collect
import LNF.Irreducible.PrefixFacts

public section

/-! The seed reset of Phase 2 (`irred:thm:r3`, second clause).

Phase 2 of Algorithm `alg:reparent` retypes each candidate `w` from its worklist
`wl_w = {z ∈ pred(w) : (z, w) back, z ≠ w}`: `REDUCIBLE` when `wl_w ≠ ∅`, otherwise `SELF` when `w`
has a self edge and `NONHEADER` when it has none.  This is exactly the type the construction's stage
`w` assigns before any re-entry record promotes it. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The worklist `wl_w` of Phase 2: back-edge sources into `w`. -/
@[expose] def wlOf (G : Flow) (w : Nat) : List Nat := G.verts.filter (fun z => G.back z w)

/-- The type Phase 2 assigns from `wl_w`. -/
@[expose] def retype (G : Flow) (w : Nat) : LoopType :=
  if wlOf G w = [] then (if G.edge w w then .self else .nonheader) else .reducible

theorem seeds_eq_nil_iff (G : Flow) (st : CState) (h : Nat) :
    seeds G st h = [] ↔ wlOf G h = [] := by
  unfold seeds wlOf
  rw [List.map_eq_nil_iff]

/-- **Seed reset exactness.**  The stage's assigned type is `IRREDUCIBLE` exactly when records
exist, and otherwise it is the type Phase 2 assigns from the surviving back-edge seeds. -/
theorem step_typ_retype (G : Flow) (st : CState) (h : Nat) :
    (step G st h).typ h =
      if recordsOf (closure G st h) ≠ [] then .irreducible else retype G h := by
  have bex := body_exists_iff G st h
  have sne : seeds G st h = [] ↔ wlOf G h = [] := seeds_eq_nil_iff G st h
  unfold retype
  simp only [step, beq_self_eq_true, if_true]
  by_cases hr : recordsOf (closure G st h) = []
  · by_cases hw : wlOf G h = []
    · have hb : bodyOf (closure G st h) = [] := by
        apply Classical.byContradiction
        intro nb
        obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ nb
        have : seeds G st h ≠ [] := bex.mp ⟨g, hg⟩
        exact this (sne.mpr hw)
      simp [hr, hb, hw]
    · have hb : bodyOf (closure G st h) ≠ [] := by
        intro e
        have : seeds G st h ≠ [] := fun s => hw (sne.mp s)
        obtain ⟨g, hg⟩ := bex.mpr this
        rw [e] at hg; cases hg
      simp [hr, hw, hb]
  · simp [hr]


section
variable {C C' : NConf Nat} {verts Op : List Nat} {All : Nat → Prop}

/-- Unchanged stages (the non-candidates) have the same return set on both configurations. -/
theorem lb_iff_of_cov {t : Nat} (nd : ¬ BDiffers C C' t) (v : Nat) :
    LocalBody C.edge (C.jungle.Anc t) t v ↔ LocalBody C'.edge (C'.jungle.Anc t) t v := by
  have no1 : ¬ ∃ v, ¬ (LocalBody C.edge (C.jungle.Anc t) t v ↔
      LocalBody C'.edge (C'.jungle.Anc t) t v) := fun h1 => nd h1
  exact Classical.byContradiction fun nv => no1 ⟨v, nv⟩

/-- **R3, first clause: the static target is the header of the construction with the candidate
stages excised.**  When Phase 2 assigns `w` the target `t`, `t` is the innermost surviving
(non-candidate) stage of `(G', J')` whose body contains `w`: it is a non-candidate containing `w`, and
every other non-candidate stage containing `w` is a tree ancestor of it. -/
theorem sigma_innermost_post
    (edgeInC : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentInC : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memOp : ∀ v, v ∈ Op ↔ v ∈ verts)
    (sortC : Op.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (hcov : ∀ p ∈ Op, ¬ All p → ¬ BDiffers C C' p)
    (hB : ∀ k p, (collapse (Flow.ofConfiguration C verts) Op).hdr k = some p →
      ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q)
    {w h1 : Nat} {lam : Option Nat}
    (e0 : (collapse (Flow.ofConfiguration C verts) Op).hdr w = some h1) (nl : NcaO C'.jungle lam w h1)
    {t : Nat} (hs : SigmaIs (collapse (Flow.ofConfiguration C verts) Op) C'.jungle All lam h1 (some t)) :
    t ∈ verts ∧ ¬ All t ∧ t ≠ w ∧ LocalBody C'.edge (C'.jungle.Anc t) t w ∧
      ∀ s, s ∈ verts → ¬ All s → s ≠ w → LocalBody C'.edge (C'.jungle.Anc s) s w →
        C'.jungle.Anc s t := by
  have acyc := collapse_acyclic C verts edgeInC parentInC memOp sortC
  have lamC := laminarity C verts edgeInC parentInC memOp sortC
  have first := sigma_first_some (K := collapse (Flow.ofConfiguration C verts) Op)
    (J := C'.jungle) (All := All) hB acyc e0 nl hs
  have ct : Chain (collapse (Flow.ofConfiguration C verts) Op) h1 t := hs.1.1
  have wt : Chain (collapse (Flow.ofConfiguration C verts) Op) w t := Chain.step e0 ct
  have h1O : h1 ∈ Op := (lamC.1 w h1 e0).2.2
  have tO : t ∈ Op :=
    chain_mem_O (fun v q e => (lamC.1 v q e).2.2) ct h1O
  have tv : t ∈ verts := (memOp t).mp tO
  have wO : w ∈ Op := by
    have := collapse_hdr_mem (ofConfiguration_good C verts edgeInC parentInC) memOp sortC e0
    exact this
  have tw : t ≠ w := by
    intro e
    rw [e] at ct
    exact acyc w h1 e0 ct
  have lbt := (transitive_body_configuration C verts edgeInC parentInC memOp sortC tO wO).mp wt
  refine ⟨tv, first.2, tw, (lb_iff_of_cov (hcov t tO first.2) w).mp lbt, ?_⟩
  intro s sv ns sw lbs
  have sO : s ∈ Op := (memOp s).mpr sv
  have lbs0 := (lb_iff_of_cov (hcov s sO ns) w).mpr lbs
  have cws := (transitive_body_configuration C verts edgeInC parentInC memOp sortC sO wO).mpr lbs0
  have chs : Chain (collapse (Flow.ofConfiguration C verts) Op) h1 s := by
    cases cws with
    | refl _ => exact absurd rfl sw
    | step e' rest => rw [e0] at e'; cases e'; exact rest
  rcases chain_lin chs ct with st | ts
  · -- `s` is before (or equal to) `t`
    by_cases eq : s = t
    · subst eq; exact ancestor_refl' C'.jungle s
    · exact absurd (first.1 s chs st eq) ns
  · -- `t` lies inside `s`
    have lbts := (transitive_body_configuration C verts edgeInC parentInC memOp sortC sO tO).mp ts
    exact ((lb_iff_of_cov (hcov s sO ns) t).mp lbts).1

/-- **R3, first clause, exhaustion case.**  When Phase 2 assigns `NONE`, no surviving (non-candidate)
stage of `(G', J')` contains `w`. -/
theorem sigma_none_post
    (edgeInC : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentInC : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memOp : ∀ v, v ∈ Op ↔ v ∈ verts)
    (sortC : Op.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (hcov : ∀ p ∈ Op, ¬ All p → ¬ BDiffers C C' p)
    (hB : ∀ k p, (collapse (Flow.ofConfiguration C verts) Op).hdr k = some p →
      ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q)
    {w h1 : Nat} {lam : Option Nat}
    (e0 : (collapse (Flow.ofConfiguration C verts) Op).hdr w = some h1) (nl : NcaO C'.jungle lam w h1)
    (hs : SigmaIs (collapse (Flow.ofConfiguration C verts) Op) C'.jungle All lam h1 none) :
    ∀ s, s ∈ verts → ¬ All s → s ≠ w → ¬ LocalBody C'.edge (C'.jungle.Anc s) s w := by
  intro s sv ns sw lbs
  have wO : w ∈ Op := by
    exact collapse_hdr_mem (ofConfiguration_good C verts edgeInC parentInC) memOp sortC e0
  have sO : s ∈ Op := (memOp s).mpr sv
  have lbs0 := (lb_iff_of_cov (hcov s sO ns) w).mpr lbs
  have cws := (transitive_body_configuration C verts edgeInC parentInC memOp sortC sO wO).mpr lbs0
  have chs : Chain (collapse (Flow.ofConfiguration C verts) Op) h1 s := by
    cases cws with
    | refl _ => exact absurd rfl sw
    | step e' rest => rw [e0] at e'; cases e'; exact rest
  exact ns (sigma_first_none (K := collapse (Flow.ofConfiguration C verts) Op) (J := C'.jungle)
    (All := All) hB e0 nl hs s chs)

end

section
variable {C C' : NConf Nat} {verts O : List Nat} {x y : Nat} {top : Option Nat}

/-- **R3 for a tree-edge deletion, hypotheses discharged.**  With the candidate set the Phase-1
collection plus the ancestors-or-self of the repair locus, coverage and the (B)-fire closure are
theorems, so the static target Phase 2 assigns is the innermost surviving stage of `(G', J')`
containing the vertex. -/
theorem r3_tree_del
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (R : DelCtx C C' (collapse (Flow.ofConfiguration C verts) O) O x y top)
    {w h1 : Nat} {lam : Option Nat}
    (e0 : (collapse (Flow.ofConfiguration C verts) O).hdr w = some h1)
    (nl : NcaO C'.jungle lam w h1) {t : Nat}
    (hs : SigmaIs (collapse (Flow.ofConfiguration C verts) O) C'.jungle
      (CandSet (collapse (Flow.ofConfiguration C verts) O) C'.jungle top
        (fun k => C.jungle.Anc y k)) lam h1 (some t)) :
    t ∈ verts ∧ ¬ CandSet (collapse (Flow.ofConfiguration C verts) O) C'.jungle top
        (fun k => C.jungle.Anc y k) t ∧ t ≠ w ∧
      LocalBody C'.edge (C'.jungle.Anc t) t w ∧
      ∀ s, s ∈ verts → ¬ CandSet (collapse (Flow.ofConfiguration C verts) O) C'.jungle top
          (fun k => C.jungle.Anc y k) s → s ≠ w →
        LocalBody C'.edge (C'.jungle.Anc s) s w → C'.jungle.Anc s t :=
  sigma_innermost_post edgeIn parentIn memO sort
    (fun p pO np => not_bdiffers (candset_covers C C' verts edgeIn parentIn memO sort R p pO np))
    (candset_hB R) e0 nl hs

end

section
variable {C C' : NConf Nat} {verts O : List Nat} {x y : Nat}

/-- **R3 for a tree-adopting insertion, hypotheses discharged.**  With the candidate set the
Phase-1 collection over `T'(y)` plus `y` and its ancestors, coverage and the (B)-fire closure are
theorems (`candset_ins_covers`, `candset_ins_hB`), so the static target Phase 2 assigns is the
innermost surviving stage of `(G', J')` containing the vertex. -/
theorem r3_ins_adopt
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (R : R1Ctx C C' (collapse (Flow.ofConfiguration C verts) O) O x y)
    {w h1 : Nat} {lam : Option Nat}
    (e0 : (collapse (Flow.ofConfiguration C verts) O).hdr w = some h1)
    (nl : NcaO C'.jungle lam w h1) {t : Nat}
    (hs : SigmaIs (collapse (Flow.ofConfiguration C verts) O) C'.jungle
      (CandSetIns (collapse (Flow.ofConfiguration C verts) O) C'.jungle y) lam h1 (some t)) :
    t ∈ verts ∧ ¬ CandSetIns (collapse (Flow.ofConfiguration C verts) O) C'.jungle y t ∧ t ≠ w ∧
      LocalBody C'.edge (C'.jungle.Anc t) t w ∧
      ∀ s, s ∈ verts → ¬ CandSetIns (collapse (Flow.ofConfiguration C verts) O) C'.jungle y s →
        s ≠ w → LocalBody C'.edge (C'.jungle.Anc s) s w → C'.jungle.Anc s t :=
  sigma_innermost_post edgeIn parentIn memO sort
    (fun p pO np => not_bdiffers (candset_ins_covers verts edgeIn parentIn memO sort R p pO np))
    (candset_ins_hB R.upd (fun v p e => (R.hdrAnc v p e).1)) e0 nl hs

end

section
variable {K : CState} {J : NJungle Nat} {All : Nat → Prop}

/-- The maintained state after Phase 2 has processed the candidate list `l`, the header map being
`M` (as produced by `DetachRun`): each processed candidate `w` has its header set to the static target
(`M`), its type reset from `wl_w` (`retype`) and its record dictionary dropped; everything else is
untouched.  (`loopCounts` is the `countP` of `typ`, so it follows the type slot.) -/
@[expose] noncomputable def p2State (G : Flow) (K : CState) (l : List Nat) (M : Nat → Option Nat) : CState :=
  open Classical in
  { rho := K.rho
    hdr := M
    typ := fun v => if v ∈ l then retype G v else K.typ v
    ent := fun v => if v ∈ l then [] else K.ent v }

/-- One iteration of Phase 2 writes only the entries of the processed candidate `w`. -/
theorem p2State_snoc (G : Flow) (K : CState) (l : List Nat) (M M' : Nat → Option Nat) (w : Nat)
    (hM : ∀ v, v ≠ w → M' v = M v) :
    (p2State G K (l ++ [w]) M').hdr = (fun v => if v = w then M' w else (p2State G K l M).hdr v) ∧
    (∀ v, (p2State G K (l ++ [w]) M').typ v =
      if v = w then retype G w else (p2State G K l M).typ v) ∧
    (∀ v, (p2State G K (l ++ [w]) M').ent v =
      if v = w then [] else (p2State G K l M).ent v) := by
  classical
  refine ⟨?_, fun v => ?_, fun v => ?_⟩
  · funext v
    by_cases e : v = w
    · simp [p2State, e]
    · simp [p2State, e, hM v e]
  · by_cases e : v = w
    · simp [p2State, e]
    · simp [p2State, e]
  · by_cases e : v = w
    · simp [p2State, e]
    · simp [p2State, e]

/-- **Phase 2 exactness.**  After the whole preorder detach: unprocessed vertices keep their
pre-state header, type and records; every processed candidate holds its static target as header,
the type the construction's stage assigns before any re-entry promotes it (`step_typ_retype`), and no
records. -/
theorem p2_exact
    (hB : ∀ k p, K.hdr k = some p → ¬ J.Anc p k →
      All p ∧ ∀ c, NcaO J c k p → ∀ q, (J.Anc q k ∨ J.Anc q p) → AncO J c (some q) →
        c ≠ some q → All q)
    (acyc : ∀ v p, K.hdr v = some p → ¬ Chain K p v)
    (G : Flow) {l : List Nat} {M : Nat → Option Nat} (run : DetachRun K J All l M) :
    (∀ v, v ∉ l → (p2State G K l M).hdr v = K.hdr v ∧ (p2State G K l M).typ v = K.typ v ∧
      (p2State G K l M).ent v = K.ent v) ∧
    ∀ v ∈ l, ((K.hdr v = none → (p2State G K l M).hdr v = none) ∧
        ∀ h1v lamv, K.hdr v = some h1v → NcaO J lamv v h1v →
          SigmaIs K J All lamv h1v ((p2State G K l M).hdr v)) ∧
      (p2State G K l M).typ v = retype G v ∧ (p2State G K l M).ent v = [] := by
  classical
  have dr := detach_run hB acyc run
  refine ⟨fun v hv => ⟨?_, ?_, ?_⟩, fun v hv => ⟨?_, ?_, ?_⟩⟩
  · exact dr.1 v hv
  · simp [p2State, hv]
  · simp [p2State, hv]
  · exact dr.2 v hv
  · simp [p2State, hv]
  · simp [p2State, hv]

end

end LNF.Irreducible
