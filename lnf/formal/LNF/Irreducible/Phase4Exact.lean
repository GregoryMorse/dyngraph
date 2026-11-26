module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.Phase4Sweep
import LNF.Irreducible.PrefixFacts

public section

/-! The lift target of the Phase-4 sweep (`irred:thm:r5`, `irred:thm:r5ins`), final-state version.

After Phase 3 every stage has been processed (`done = O`): the maintained map is
`mixMap … O …`, the rebuilt bodies are `bodyOf' … O …`, the corrected stages `corrOf O …`.  A stale
vertex `u` (unclaimed, header entry `c0` a corrected stage) is lifted by the normalization climb
from `c0`; this module shows that the landing point is exactly the construction's committed header
of `u` in the post-state, `(KK C' verts O).hdr u` (the innermost surviving stage containing `u`, or
`none`). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable {C C' : NConf Nat} {verts O Oc : List Nat}

/-- Final-state `before_cand`: every chain element strictly between `u` and its non-candidate
post-state header `p` is a candidate. -/
theorem normLand_none (M : Nat → Option Nat) (corr : Nat → Bool) (k : Nat) :
    normLand M corr k none = none := by
  cases k <;> rfl

theorem before_cand_fin (D : P3Set C C' verts O Oc) (All : Nat → Prop)
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p) {u p z : Nat}
    (hd : (KK C' verts O).hdr u = some p) (np : ¬ All p)
    (cz : Chain (KK C verts Oc) u z) (zp : Chain (KK C verts Oc) z p) (zu : z ≠ u)
    (zpne : z ≠ p) : All z := by
  have lamC := laminarity C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have lamC' := laminarity C' verts D.edgeIn D.parentIn D.memO D.sort
  have uO : u ∈ O := collapse_hdr_mem (ofConfiguration_good C' verts D.edgeIn D.parentIn)
    D.memO D.sort hd
  have uOc : u ∈ Oc := (D.mem_eq u).mpr uO
  have pO : p ∈ O := (lamC'.1 u p hd).2.2
  have zOc : z ∈ Oc := chain_mem_O (fun v q e => (lamC.1 v q e).2.2) cz uOc
  have zO : z ∈ O := (D.mem_eq z).mp zOc
  have nd := hcov p pO np
  have zp' : Chain (KK C' verts O) z p :=
    (D.chain_same nd ((D.memO p).mp pO) ((D.memO z).mp zO)).mp zp
  have a2 : C'.jungle.Anc p z := (lamC'.2.1 z p zO zp').1
  refine Classical.byContradiction fun naz => ?_
  have nd' := hcov z zO naz
  have lbC := (D.chainPre zOc uOc).mp cz
  have lbC' := (lb_same nd').mp lbC
  obtain ⟨_, some_case⟩ := hdr_innermost C' verts D.edgeIn D.parentIn D.memO D.sort uO
  have inner := (some_case p hd).2.2 z zO (fun e => zu e.symm) lbC'
  exact zpne (ancestor_antisymm' inner a2)

section
variable (D : P3Set C C' verts O Oc) (All : Nat → Prop) (sig : Nat → Option Nat)
  (hsig : ∀ u h1 lam, All u → (KK C verts Oc).hdr u = some h1 → NcaO C'.jungle lam u h1 →
    SigmaIs (KK C verts Oc) C'.jungle All lam h1 (sig u))
  (hsig0 : ∀ u, (KK C verts Oc).hdr u = none → sig u = none)

include D hsig hsig0 in
/-- Final-state `walk_to_p`: the normalization climb from a corrected stage `c0` of the pre-chain
below the non-candidate post-state header `p` lands exactly on `p`. -/
theorem walk_to_p_fin
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (hB : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q)
    {p : Nat} (np : ¬ All p) (pO : p ∈ O) :
    ∀ k c0, prk C'.jungle verts c0 < k → corrOf O All c0 = true →
      Chain (KK C verts Oc) c0 p → c0 ≠ p →
      (∀ z, Chain (KK C verts Oc) c0 z → Chain (KK C verts Oc) z p → z ≠ p → All z) →
      normLand (mixMap C C' verts Oc O All sig) (corrOf O All) k (some c0) = some p := by
  classical
  have lamC := laminarity C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have lamC' := laminarity C' verts D.edgeIn D.parentIn D.memO D.sort
  have ncp : corrOf O All p = false := by
    unfold corrOf; simp [np]
  have nd := hcov p pO np
  intro k
  induction k with
  | zero => intro c0 lt; exact absurd lt (Nat.not_lt_zero _)
  | succ k ih =>
    intro c0 lt corr0 cp c0p inv
    have cc' : c0 ∈ O ∧ All c0 := by unfold corrOf at corr0; simpa using corr0
    have c0O : c0 ∈ O := cc'.1
    have c0v : c0 ∈ verts := (D.memO c0).mp c0O
    have pv : p ∈ verts := (D.memO p).mp pO
    by_cases bt : bodyOf' C' verts O All c0 = true
    · obtain ⟨w, hdw0, aw⟩ := bodyOf'_true.mp bt
      have hdw : (KK C' verts O).hdr c0 = some w := hdw0
      have wO : w ∈ O := (lamC'.1 c0 w hdw).2.2
      have wv : w ∈ verts := (D.memO w).mp wO
      have mw : mixMap C C' verts Oc O All sig c0 = some w := mix_claim (Oc := Oc) hdw aw
      have cp' : Chain (KK C' verts O) c0 p := (D.chain_same nd pv c0v).mp cp
      have wp' : Chain (KK C' verts O) w p := by
        cases cp' with
        | refl _ => exact absurd rfl c0p
        | step e' rest => rw [hdw] at e'; cases e'; exact rest
      have wp : Chain (KK C verts Oc) w p := (D.chain_same nd pv wv).mpr wp'
      have wpne : w ≠ p := fun e => np (e ▸ aw)
      have corrw : corrOf O All w = true := by
        unfold corrOf; simp [aw, wO]
      have ltw : prk C'.jungle verts w < prk C'.jungle verts c0 :=
        prk_lt C'.jungle verts wv (proper_ancestor_pre_lt' (lamC'.1 c0 w hdw).1 (lamC'.1 c0 w hdw).2.1)
      have step1 : normLand (mixMap C C' verts Oc O All sig) (corrOf O All) (k + 1) (some c0) =
          normLand (mixMap C C' verts Oc O All sig) (corrOf O All) k (some w) := by
        simp [normLand, corr0, mw]
      rw [step1]
      refine ih w (by omega) corrw wp wpne (fun z wz zp zne => ?_)
      refine Classical.byContradiction fun naz => ?_
      have zOc : z ∈ Oc := chain_mem_O (fun v q e => (lamC.1 v q e).2.2) wz
        ((D.mem_eq w).mpr wO)
      have zO : z ∈ O := (D.mem_eq z).mp zOc
      have zv : z ∈ verts := (D.memO z).mp zO
      have ndz := hcov z zO naz
      have wz' : Chain (KK C' verts O) w z := (D.chain_same ndz zv wv).mp wz
      have c0z' : Chain (KK C' verts O) c0 z := (Chain.step hdw (Chain.refl w)).trans wz'
      exact naz (inv z ((D.chain_same ndz zv c0v).mpr c0z') zp zne)
    · have bf : bodyOf' C' verts O All c0 = false := by simpa using bt
      have mb := mix_base (C := C) (Oc := Oc) (sig := sig) bf
      unfold baseMap at mb
      rw [if_pos cc'.2] at mb
      cases e0 : (KK C verts Oc).hdr c0 with
      | none =>
        exfalso
        cases cp with
        | refl _ => exact c0p rfl
        | step e' _ => rw [e0] at e'; cases e'
      | some h1 =>
        obtain ⟨lam, nl⟩ := nca_existsO C'.jungle c0 h1
        have hs := hsig c0 h1 lam cc'.2 e0 nl
        have hp : Chain (KK C verts Oc) h1 p := by
          cases cp with
          | refl _ => exact absurd rfl c0p
          | step e' rest => rw [e0] at e'; cases e'; exact rest
        cases hsg : sig c0 with
        | none =>
          exfalso
          rw [hsg] at hs
          have := sigma_first_none (K := KK C verts Oc) (J := C'.jungle) (All := All) hB e0 nl hs
          exact np (this p hp)
        | some t =>
          rw [hsg] at hs
          have tp := sigma_eq_p D All hB np cp c0p inv e0 nl hs
          have mp : mixMap C C' verts Oc O All sig c0 = some p := by rw [mb, hsg, tp]
          have step1 : normLand (mixMap C C' verts Oc O All sig) (corrOf O All) (k + 1)
              (some c0) = normLand (mixMap C C' verts Oc O All sig) (corrOf O All) k (some p) := by
            simp [normLand, corr0, mp]
          rw [step1]
          exact normLand_noncorr _ _ ncp k

include D hsig hsig0 in
/-- Final-state `walk_to_none`: if every element of the pre-chain of a corrected stage `c0` is a
candidate, the normalization climb from `c0` exhausts the chain. -/
theorem walk_to_none_fin
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p) :
    ∀ k c0, prk C'.jungle verts c0 < k → corrOf O All c0 = true →
      (∀ z, Chain (KK C verts Oc) c0 z → All z) →
      normLand (mixMap C C' verts Oc O All sig) (corrOf O All) k (some c0) = none := by
  classical
  have lamC := laminarity C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have lamC' := laminarity C' verts D.edgeIn D.parentIn D.memO D.sort
  intro k
  induction k with
  | zero => intro c0 lt; exact absurd lt (Nat.not_lt_zero _)
  | succ k ih =>
    intro c0 lt corr0 inv
    have cc' : c0 ∈ O ∧ All c0 := by unfold corrOf at corr0; simpa using corr0
    have c0v : c0 ∈ verts := (D.memO c0).mp cc'.1
    by_cases bt : bodyOf' C' verts O All c0 = true
    · obtain ⟨w, hdw0, aw⟩ := bodyOf'_true.mp bt
      have hdw : (KK C' verts O).hdr c0 = some w := hdw0
      have wO : w ∈ O := (lamC'.1 c0 w hdw).2.2
      have wv : w ∈ verts := (D.memO w).mp wO
      have mw : mixMap C C' verts Oc O All sig c0 = some w := mix_claim (Oc := Oc) hdw aw
      have corrw : corrOf O All w = true := by
        unfold corrOf; simp [aw, wO]
      have ltw : prk C'.jungle verts w < prk C'.jungle verts c0 :=
        prk_lt C'.jungle verts wv (proper_ancestor_pre_lt' (lamC'.1 c0 w hdw).1 (lamC'.1 c0 w hdw).2.1)
      have step1 : normLand (mixMap C C' verts Oc O All sig) (corrOf O All) (k + 1) (some c0) =
          normLand (mixMap C C' verts Oc O All sig) (corrOf O All) k (some w) := by
        simp [normLand, corr0, mw]
      rw [step1]
      refine ih w (by omega) corrw (fun z wz => ?_)
      refine Classical.byContradiction fun naz => ?_
      have zOc : z ∈ Oc := chain_mem_O (fun v q e => (lamC.1 v q e).2.2) wz
        ((D.mem_eq w).mpr wO)
      have zO : z ∈ O := (D.mem_eq z).mp zOc
      have zv : z ∈ verts := (D.memO z).mp zO
      have ndz := hcov z zO naz
      have wz' : Chain (KK C' verts O) w z := (D.chain_same ndz zv wv).mp wz
      have c0z' : Chain (KK C' verts O) c0 z := (Chain.step hdw (Chain.refl w)).trans wz'
      exact naz (inv z ((D.chain_same ndz zv c0v).mpr c0z'))
    · have bf : bodyOf' C' verts O All c0 = false := by simpa using bt
      have mb := mix_base (C := C) (Oc := Oc) (sig := sig) bf
      unfold baseMap at mb
      rw [if_pos cc'.2] at mb
      cases e0 : (KK C verts Oc).hdr c0 with
      | none =>
        have : mixMap C C' verts Oc O All sig c0 = none := by rw [mb, hsig0 c0 e0]
        simp only [normLand, corr0, this, ite_true]; exact normLand_none _ _ k
      | some h1 =>
        obtain ⟨lam, nl⟩ := nca_existsO C'.jungle c0 h1
        have hs := hsig c0 h1 lam cc'.2 e0 nl
        cases hsg : sig c0 with
        | none =>
          have : mixMap C C' verts Oc O All sig c0 = none := by rw [mb, hsg]
          simp only [normLand, corr0, this, ite_true]; exact normLand_none _ _ k
        | some t =>
          rw [hsg] at hs
          exfalso
          exact (hs.2 t rfl).2 (inv t (Chain.step e0 hs.1.1))

include D hsig hsig0 in
/-- **The lift target of the sweep.**  A stale vertex (not claimed by any rebuilt body, header
entry a corrected stage) is lifted by the normalization climb to exactly its post-state committed
header: the innermost surviving stage containing it, or `none`. -/
theorem stale_lift
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (hB : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q)
    (F : Nat) (hF : ∀ w ∈ verts, prk C'.jungle verts w < F)
    {u c0 : Nat} (uv : u ∈ verts) (bf : bodyOf' C' verts O All u = false)
    (e : mixMap C C' verts Oc O All sig u = some c0) (cc : corrOf O All c0 = true) :
    normLand (mixMap C C' verts Oc O All sig) (corrOf O All) F (some c0) =
      (KK C' verts O).hdr u := by
  classical
  have lamC := laminarity C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have lamC' := laminarity C' verts D.edgeIn D.parentIn D.memO D.sort
  have acyc := collapse_acyclic C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have uO : u ∈ O := (D.memO u).mpr uv
  have uOc : u ∈ Oc := (D.mem_eq u).mpr uO
  have cc' : c0 ∈ O ∧ All c0 := by unfold corrOf at cc; simpa using cc
  have c0v : c0 ∈ verts := (D.memO c0).mp cc'.1
  have mb := mix_base (C := C) (Oc := Oc) (sig := sig) bf
  have mb' := mb
  unfold baseMap at mb'
  by_cases au : All u
  · -- the entry is the static target, a non-candidate: not corrected
    exfalso
    have := mix_hsigma D All sig hsig hsig0 (done := O) (by unfold corrOf; simp [uO, au]) bf e
    exact this cc'.2
  · rw [if_neg au] at mb'
    have e1 : (KK C verts Oc).hdr u = some c0 := by rw [← mb']; exact e
    have c0u : c0 ≠ u := (lamC.1 u c0 e1).2.1
    cases hd : (KK C' verts O).hdr u with
    | none =>
      have hs0 := (hdr_innermost C' verts D.edgeIn D.parentIn D.memO D.sort uO).1.mp hd
      refine walk_to_none_fin D All sig hsig hsig0 hcov F c0
        (Nat.lt_of_lt_of_le (hF c0 c0v) (Nat.le_refl _)) cc (fun z cz => ?_)
      refine Classical.byContradiction fun naz => ?_
      have zOc : z ∈ Oc := chain_mem_O (fun v q e => (lamC.1 v q e).2.2) cz ((D.mem_eq c0).mpr cc'.1)
      have zO : z ∈ O := (D.mem_eq z).mp zOc
      have cz' : Chain (KK C verts Oc) u z := (Chain.step e1 (Chain.refl c0)).trans cz
      have lb := (D.chainPre zOc uOc).mp cz'
      have lb' := (lb_same (hcov z zO naz)).mp lb
      have zu : z ≠ u := fun h => by
        rw [h] at cz
        exact c0u (chain_antisymm acyc (Chain.step e1 (Chain.refl c0)) cz).symm
      exact hs0 z zO ⟨fun h => zu h.symm, lb'⟩
    | some p =>
      have ap : ¬ All p := fun ap => by
        have : bodyOf' C' verts O All u = true := bodyOf'_true.mpr ⟨p, hd, ap⟩
        rw [bf] at this; cases this
      have pO : p ∈ O := (lamC'.1 u p hd).2.2
      obtain ⟨_, some_case⟩ := hdr_innermost C' verts D.edgeIn D.parentIn D.memO D.sort uO
      obtain ⟨upne, lbp', _⟩ := some_case p hd
      have lbp := (lb_same (hcov p pO ap)).mpr lbp'
      have cp : Chain (KK C verts Oc) u p :=
        (D.chainPre ((D.mem_eq p).mpr pO) uOc).mpr lbp
      cases cp with
      | refl _ => exact absurd rfl upne
      | @step _ p1 _ e' rest =>
        rw [e1] at e'; cases e'
        by_cases p1p : c0 = p
        · subst p1p; exact absurd cc' (fun h => ap h.2)
        · exact walk_to_p_fin D All sig hsig hsig0 hcov hB ap pO F c0
            (hF c0 c0v) cc rest p1p (fun z c1 c2 zne => by
              have zu : z ≠ u := fun h => by
                rw [h] at c1
                exact c0u (chain_antisymm acyc (Chain.step e1 (Chain.refl c0)) c1).symm
              exact before_cand_fin D All hcov hd ap (Chain.step e1 c1) c2 zu zne)

end

end

end LNF.Irreducible
