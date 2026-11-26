module

public import LNF.Irreducible.RescanDispatchCost

public section

/-! L06 fourth pass: the real dispatch cost on the family, part 4 -- the whole `insCostI`.

`rf_cl0`: the claim list of stage `0` is `1 :: R` with every other claim a vertex other than `0` and `1`
(`realCl_spec`: the claims are the vertices whose post-state header is `0`; `1` is one, `0` is not).
`rf_dispCostI`: the dispatch over `rO` costs one unit per unaffected stage and the claims of stage `0`.
`rf_insCostI`: `insCostI = (4 + p + q) + (group-scan charge) + p · q`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable (P Q : Nat) (hP : 1 ≤ P) (hQ : 1 ≤ Q)

open Classical in
include hP hQ in
theorem rf_cl0 (n : Nat) (hn : ∀ w ∈ rverts P Q, prk (rConf P Q hP hQ true).jungle (rverts P Q) w < n) :
    ∃ R, realCl (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0 = 1 :: R ∧
      ∀ v ∈ R, v ∈ rverts P Q ∧ v ≠ 0 ∧ v ≠ 1 := by
  have g0 : 0 ∈ rO P Q := (rf_memO P Q 0).mpr (by simp [rverts]; omega)
  have spec := realCl_spec (rfInsSet P Q hP hQ) n hn (g := 0) ((rf_aff P Q hP hQ 0).mpr rfl)
  have one : 1 ∈ realCl (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0 :=
    spec.2 1 (rf_hdr1_post P Q hP hQ) (Or.inl (rf_hdr1_pre P Q hP hQ))
  have zero : 0 ∉ realCl (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0 := by
    intro h
    have := spec.1 0 h
    rw [rf_hdr_top_ins P Q hP hQ true] at this
    cases this
  obtain ⟨p, hp⟩ : ∃ p : Nat → Bool,
      realCl (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0 =
        (rverts P Q).filter p := ⟨_, by unfold realCl; rw [if_pos g0]⟩
  rw [hp] at one zero
  have p1 : p 1 = true := (List.mem_filter.mp one).2
  have p0 : p 0 = false := by
    cases h : p 0
    · rfl
    · exact absurd (List.mem_filter.mpr ⟨by simp [rverts]; omega, h⟩) zero
  obtain ⟨a, ha⟩ : ∃ a, 4 + P + Q = a + 1 + 1 := ⟨2 + P + Q, by omega⟩
  have hv : rverts P Q = 0 :: 1 :: ((List.range a).map Nat.succ |>.map Nat.succ) := by
    unfold rverts
    rw [ha, List.range_succ_eq_map, List.range_succ_eq_map]
    rfl
  refine ⟨((List.range a).map Nat.succ |>.map Nat.succ).filter p, ?_, ?_⟩
  · rw [hp, hv, List.filter_cons_of_neg (by simp [p0]), List.filter_cons_of_pos (by simp [p1])]
  · intro v hvm
    have hT := (List.mem_filter.mp hvm).1
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hT
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    have := List.mem_range.mp hk
    refine ⟨?_, by omega, by omega⟩
    simp only [rverts, List.mem_range]
    omega

open Classical in
theorem dispCostI_nonaff (verts : List Nat) (anc : Nat → Nat → Bool) (K : CState) (fuel lift : Nat)
    (env : Nat → Nat → MState → CollEnv) (A : Nat → Prop) (cl : Nat → List Nat) :
    ∀ (L rest : List Nat) (ms : MState), (∀ g ∈ L, ¬ A g) →
      dispCostI verts anc K fuel lift env A cl (L ++ rest) ms =
        L.length + dispCostI verts anc K fuel lift env A cl rest ms := by
  intro L
  induction L with
  | nil => intro rest ms _; simp
  | cons g L ih =>
    intro rest ms h
    simp only [List.cons_append, dispCostI, if_neg (h g (List.mem_cons_self ..)),
      ih rest ms (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')), List.length_cons]
    omega

include hP hQ in
theorem rO_eq : rO P Q = ((List.range (3 + P + Q)).map Nat.succ).reverse ++ [0] := by
  unfold rO rverts
  have : 4 + P + Q = (3 + P + Q) + 1 := by omega
  rw [this, List.range_succ_eq_map, List.reverse_cons]

open Classical in
include hP hQ in
/-- **The real dispatch on the family.** -/
theorem rf_dispCostI (anc : Nat → Nat → Bool) (K : CState) (fuel lift : Nat)
    (env : Nat → Nat → MState → CollEnv) (cl : Nat → List Nat) (ms : MState) :
    dispCostI (rverts P Q) anc K fuel lift env (Aff (rConf P Q hP hQ false) 3 0) cl (rO P Q) ms =
      (3 + P + Q) + (1 + claimsCostI (rverts P Q) anc K fuel lift env 0 (cl 0) (markHdr ms 0)) := by
  rw [rO_eq P Q hP hQ, dispCostI_nonaff _ _ _ _ _ _ _ _ _ _ _ (fun g hg => by
    intro a
    have := (rf_aff P Q hP hQ g).mp a
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
    omega)]
  simp only [List.length_reverse, List.length_map, List.length_range]
  have a0 : Aff (rConf P Q hP hQ false) 3 0 0 := (rf_aff P Q hP hQ 0).mpr rfl
  simp only [dispCostI, if_pos a0]
  omega

open Classical in
include hP hQ in
/-- **The real back/cross dispatch on the rescan family, exactly.**  From a pre-state whose records are
the pre-state collapse, the instrumented cost of inserting `3 → 0` is one unit per stage of the order,
plus the group-scan charge of the claims of stage `0`, plus exactly `p · q` record examinations. -/
theorem rf_insCostI (anc : Nat → Nat → Bool)
    (hanc : ∀ a b, anc a b = true ↔ (rJungle P Q hP hQ).Anc a b) (nu fuel n : Nat)
    (hn : ∀ w ∈ rverts P Q, prk (rConf P Q hP hQ true).jungle (rverts P Q) w < n) (ms0 : MState)
    (hent : ∀ k ∈ rverts P Q, ∀ e f, ms0.ent k e f ↔
      (e, f) ∈ (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).ent k) :
    insCostI (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) anc 3 0 nu fuel n ms0 =
      (4 + P + Q) +
        grpPart anc (KK (rConf P Q hP hQ true) (rverts P Q) (rO P Q)) fuel n
          (envReal (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n) 0
          (realCl (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0)
          (markHdr ms0 0) + P * Q := by
  have h0 := rf_hdr_top_ins P Q hP hQ false
  have pre : propCostI (rverts P Q) anc (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).hdr 0 3 nu
      ((KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).hdr 0) ms0 = 0 := by
    rw [h0]; cases nu <;> simp [propCostI]
  have eq : insPre (rConf P Q hP hQ false) (rverts P Q) (rO P Q) anc 3 0 nu ms0 = ms0 := by
    show (propagate anc (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).hdr 0 3 nu
      ((KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).hdr 0) ms0).2 = ms0
    rw [h0]; cases nu <;> simp [propagate]
  unfold insCostI
  rw [pre, eq, rf_dispCostI P Q hP hQ]
  obtain ⟨R, hcl, hR⟩ := rf_cl0 P Q hP hQ n hn
  have rc := rf_recPart P Q hP hQ n hn anc hanc fuel ms0 (markHdr ms0 0) hent
    (fun _ _ _ => Iff.rfl) R hR
  rw [hcl, claimsCostI_split, rc]
  omega

end

end LNF.Irreducible
