module

public import LNF.Irreducible.PopExactI
public import LNF.Irreducible.PopCostI

public section

/-! L06 third pass (paper claims: `prop:rescan`, `rescan_family`): the real pop loop on the family.

`popCostI_exact` threads the state through the calls (each call writes at the top header `0` and
nothing at `1`); here its hypotheses are discharged on the rescan family: header `0` is top-level, the
`p` external sources are not in `T(0)`, are distinct, the pairs are not yet at `0`, and vertex `1` stores
the `q` pre-state records, none with entry `1`.  The instrumented pop over the closure's `p` reads
(`popCostI`, state threaded, no filtered fixed state) examines exactly `p · q` records. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable (P Q : Nat) (hP : 1 ≤ P) (hQ : 1 ≤ Q)

open Classical in
include hP hQ in
theorem rf_hdr_top :
    (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).hdr 0 = none := by
  apply Classical.byContradiction
  intro c
  cases hk : (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).hdr 0 with
  | none => exact c hk
  | some p =>
    have lam := (laminarity (rConf P Q hP hQ false) (rverts P Q) (rf_edgeIn P Q hP hQ false)
      (rf_parentIn P Q hP hQ false) (rf_memO P Q) (rf_sort P Q hP hQ false)).1 0 p hk
    have := (rf_anc_char P Q hP hQ p 0).mp lam.1
    have := lam.2.1
    omega

open Classical in
include hP hQ in
/-- The closure's `p` calls `(1, u_j)`: one per external read of vertex `1`. -/
@[expose] noncomputable def rfCalls : List (Nat × Nat) :=
  (((rverts P Q).filter (fun u => decide (rE P Q true u 1 ∧ ¬ (rJungle P Q hP hQ).Anc 0 u))).map
    (fun u => (1, u)))

open Classical in
include hP hQ in
/-- **`X_rec = p · q` on the real pop loop.** -/
theorem rf_pop_exact (ms : MState) (hms : ∀ u, ¬ ms.ent 0 1 u)
    (h1 : ∀ e f, ms.ent 1 e f ↔ (e, f) ∈ (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).ent 1)
    (fuel : Nat) :
    popCostI (rverts P Q) (fun a b => decide ((rJungle P Q hP hQ).Anc a b))
      (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).hdr 0 fuel (rfCalls P Q hP hQ) ms = P * Q := by
  have hq := rf_cntAt_pre P Q hP hQ ms h1
  have run := popCostI_exact (rverts P Q) (fun a b => decide ((rJungle P Q hP hQ).Anc a b))
    (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).hdr 0 fuel 1 Q (rf_hdr_top P Q hP hQ)
    (by omega) (rfCalls P Q hP hQ) ms 0
    (by
      intro c hc
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
      have hu' := (List.mem_filter.mp hu).2
      simp only [decide_eq_true_eq] at hu'
      exact ⟨rfl, by simpa using hu'.2⟩)
    (by
      unfold rfCalls
      rw [List.map_map]
      have : (fun u : Nat => ((1, u) : Nat × Nat)).comp id = fun u => (1, u) := rfl
      exact (by
        have e : (Prod.snd ∘ fun u : Nat => ((1, u) : Nat × Nat)) = id := rfl
        rw [e, List.map_id]
        exact (List.nodup_range).filter _))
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

end LNF.Irreducible
