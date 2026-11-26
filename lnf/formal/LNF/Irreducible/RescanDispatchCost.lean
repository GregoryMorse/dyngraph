module

public import LNF.Irreducible.RescanDispatchRun
public import LNF.Irreducible.DispatchCost
public import LNF.Irreducible.DispatchCostI

public section

/-! L06 fourth pass (paper claims `prop:rescan`, `rescan_family`): the real dispatch cost on the family.

`rf_insCostI`: on the rescan family's insertion of `3 → 0` the instrumented cost `insCostI` of the real
back/cross dispatch (pre-pass walk, one unit per stage of the order, and the claims of the only affected
stage `0`, whose claim list is the literal `realCl`) equals
`(4 + p + q) + (group-scan charge) + p · q`, the last term being the record examinations
(`rf_xrec`: `X_rec = p · q` exactly).  The `p` calls come from the actual claim at vertex `1` (`calls_one`),
not from a read list; every other claimed vertex issues none (`calls_other`). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-! ### The instrumented pop on the family, for any ancestor test and post-state header map -/

section
variable (P Q : Nat) (hP : 1 ≤ P) (hQ : 1 ≤ Q)

open Classical in
include hP hQ in
theorem rf_pop_exact_gen (anc : Nat → Nat → Bool)
    (hanc : ∀ a b, anc a b = true ↔ (rJungle P Q hP hQ).Anc a b) (hdr : Nat → Option Nat)
    (hdr0 : hdr 0 = none) (ms : MState) (hms : ∀ u, ¬ ms.ent 0 1 u)
    (h1 : ∀ e f, ms.ent 1 e f ↔ (e, f) ∈ (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).ent 1)
    (fuel : Nat) :
    popCostI (rverts P Q) anc hdr 0 fuel (rfCalls P Q hP hQ) ms = P * Q := by
  have hq := rf_cntAt_pre P Q hP hQ ms h1
  have run := popCostI_exact (rverts P Q) anc hdr 0 fuel 1 Q hdr0
    (by omega) (rfCalls P Q hP hQ) ms 0
    (by
      intro c hc
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
      have hu' := (List.mem_filter.mp hu).2
      simp only [decide_eq_true_eq] at hu'
      refine ⟨rfl, ?_⟩
      rw [Bool.eq_false_iff]
      intro h
      exact hu'.2 ((hanc 0 u).mp h))
    (by
      unfold rfCalls
      rw [List.map_map]
      have e : (Prod.snd ∘ fun u : Nat => ((1, u) : Nat × Nat)) = id := rfl
      rw [e, List.map_id]
      exact (List.nodup_range).filter _)
    (by
      intro w hw
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
      exact hms u)
    (by
      intro e f h
      have hm := (h1 e f).mp h
      have := (rf_ent P Q hP hQ false 1 (by simp [rverts]; omega) (e, f)).mp hm
      simp only at this
      omega)
    hq
  unfold popCostI
  rw [run]
  have len : (rfCalls P Q hP hQ).length = P := by
    unfold rfCalls
    rw [List.length_map, ← List.countP_eq_length_filter, rf_reads P Q hP hQ]
  rw [len]; omega

end

/-! ### The record-examination part of a claim list -/

section
variable (verts : List Nat) (anc : Nat → Nat → Bool) (K : CState) (fuel lift : Nat)
  (env : Nat → Nat → MState → CollEnv)

/-- The pop charges (records examined) of a claim list, the state threaded through the calls. -/
@[expose] noncomputable def recPart (g : Nat) : List Nat → MState → Nat
  | [], _ => 0
  | v :: L, ms => popCostI verts anc K.hdr g fuel (callsOf (env g v ms) g v) ms +
      recPart g L (runCalls anc K g fuel (callsOf (env g v ms) g v) ms)

/-- The group-scan charges of a claim list. -/
@[expose] noncomputable def grpPart (g : Nat) : List Nat → MState → Nat
  | [], _ => 0
  | v :: L, ms => lift * grpSize (env g v ms) v +
      grpPart g L (runCalls anc K g fuel (callsOf (env g v ms) g v) ms)

theorem claimsCostI_split (g : Nat) : ∀ (L : List Nat) (ms : MState),
    claimsCostI verts anc K fuel lift env g L ms =
      grpPart anc K fuel lift env g L ms + recPart verts anc K fuel env g L ms
  | [], _ => by simp [claimsCostI, grpPart, recPart]
  | v :: L, ms => by
    have ih := claimsCostI_split g L (runCalls anc K g fuel (callsOf (env g v ms) g v) ms)
    simp only [claimsCostI, grpPart, recPart]
    omega

end

section
variable (P Q : Nat) (hP : 1 ≤ P) (hQ : 1 ≤ Q)

include hP hQ in
/-- The record examinations of a claim list `1 :: R` whose other claims are call-free:
exactly `p · q`. -/
theorem rf_recPart (n : Nat) (hn : ∀ w ∈ rverts P Q, prk (rConf P Q hP hQ true).jungle (rverts P Q) w < n)
    (anc : Nat → Nat → Bool) (hanc : ∀ a b, anc a b = true ↔ (rJungle P Q hP hQ).Anc a b) (fuel : Nat)
    (ms0 m : MState)
    (hent : ∀ k ∈ rverts P Q, ∀ e f, ms0.ent k e f ↔
      (e, f) ∈ (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).ent k)
    (same : ∀ u e f, m.ent u e f ↔ ms0.ent u e f) (R : List Nat)
    (hR : ∀ v ∈ R, v ∈ rverts P Q ∧ v ≠ 0 ∧ v ≠ 1) :
    recPart (rverts P Q) anc (KK (rConf P Q hP hQ true) (rverts P Q) (rO P Q)) fuel
      (envReal (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n) 0 (1 :: R) m =
      P * Q := by
  have hK := rf_hdr_top_ins P Q hP hQ true
  have inv : RInv ms0 m := fun u e f _ => same u e f
  simp only [recPart]
  rw [calls_one P Q hP hQ n hn ms0 m hent inv]
  have first : popCostI (rverts P Q) anc (KK (rConf P Q hP hQ true) (rverts P Q) (rO P Q)).hdr 0 fuel
      (rfCalls P Q hP hQ) m = P * Q := by
    refine rf_pop_exact_gen P Q hP hQ anc hanc _ hK m ?_ ?_ fuel
    · intro u hu
      have a := (same 0 1 u).mp hu
      have b := (hent 0 (by simp [rverts]; omega) 1 u).mp a
      have c := (rf_ent P Q hP hQ false 0 (by simp [rverts]; omega) (1, u)).mp b
      simp only [Bool.false_eq_true, false_and, or_false] at c
      omega
    · intro e f
      exact ((same 1 e f).trans (hent 1 (by simp [rverts]; omega) e f))
  rw [first]
  have rest : ∀ (R' : List Nat), (∀ v ∈ R', v ∈ rverts P Q ∧ v ≠ 0 ∧ v ≠ 1) →
      ∀ m' : MState, RInv ms0 m' →
      recPart (rverts P Q) anc (KK (rConf P Q hP hQ true) (rverts P Q) (rO P Q)) fuel
        (envReal (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n) 0 R' m' = 0 := by
    intro R'
    induction R' with
    | nil => intro _ m' _; rfl
    | cons v R'' ih =>
      intro hv m' inv'
      obtain ⟨vv, v0, v1⟩ := hv v (List.mem_cons_self ..)
      simp only [recPart]
      rw [calls_other P Q hP hQ n hn ms0 m' hent inv' v vv v0 v1]
      have e : popCostI (rverts P Q) anc (KK (rConf P Q hP hQ true) (rverts P Q) (rO P Q)).hdr 0 fuel
          [] m' = 0 := rfl
      rw [e]
      have e2 : runCalls anc (KK (rConf P Q hP hQ true) (rverts P Q) (rO P Q)) 0 fuel [] m' = m' := rfl
      rw [e2]
      have := ih (fun w hw => hv w (List.mem_cons_of_mem _ hw)) m' inv'
      omega
  have := rest R hR (runCalls anc (KK (rConf P Q hP hQ true) (rverts P Q) (rO P Q)) 0 fuel
    (rfCalls P Q hP hQ) m) (runCalls_agree anc _ hK fuel ms0 (rfCalls P Q hP hQ) m inv)
  omega

end

end LNF.Irreducible
