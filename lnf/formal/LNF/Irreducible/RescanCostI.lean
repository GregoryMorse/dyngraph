module

public import LNF.Irreducible.PropCostI
import LNF.Irreducible.RescanCost

public section

/-! L06 (paper claims: `prop:rescan`, the rescan family; record examinations `X_rec = p·q`).

The instrumented walk `propCostI` (L04 step 0) charges the records stored at `v` in the current
state.  On the rescan family the `p` external reads `(u_j, 1)` each call `propagate` at the top
header `0`; with the state holding the `q` pre-state records of `1` (`hq`, an invariant of the run,
since the walk writes only at header `0`), each call examines exactly `q` records.  Total `p·q`,
with no free `scan` parameter. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

open Classical in
theorem propCostI_top (verts : List Nat) (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat)
    (v w h n : Nat) (ms : MState) (hn : hdr h = none) (na : anc h w = false)
    (ne : ¬ ms.ent h v w) :
    propCostI verts anc hdr v w (n + 1) (some h) ms = cntAt verts ms v := by
  rw [propCostI, if_neg (by rw [na]; simp), if_neg ne]
  cases n <;> simp [propCostI, hn]

section
variable (P Q : Nat) (hP : 1 ≤ P) (hQ : 1 ≤ Q)

open Classical in
include hP hQ in
/-- **`X_rec = p·q`**, instrumented: in any maintained state in which header `0` holds none of the
pairs and vertex `1` stores its `q` pre-state records, the closure's `p` propagation calls examine
`p·q` records in total. -/
theorem rf_xrec_progI (ms : MState) (hms : ∀ u, ¬ ms.ent 0 1 u)
    (hq : cntAt (rverts P Q) ms 1 = Q) (fuel : Nat) :
    (((rverts P Q).filter (fun u => decide (rE P Q true u 1 ∧ ¬ (rJungle P Q hP hQ).Anc 0 u))).map
      (fun u => propCostI (rverts P Q) (fun a b => decide ((rJungle P Q hP hQ).Anc a b))
        (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).hdr 1 u
        (fuel + 1) (some 0) ms)).sum = P * Q := by
  have hdr0 : (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).hdr 0 = none := by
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
  have each : ∀ u ∈ (rverts P Q).filter
      (fun u => decide (rE P Q true u 1 ∧ ¬ (rJungle P Q hP hQ).Anc 0 u)),
      propCostI (rverts P Q) (fun a b => decide ((rJungle P Q hP hQ).Anc a b))
        (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).hdr 1 u
        (fuel + 1) (some 0) ms = Q := by
    intro u hu
    have hu' := (List.mem_filter.mp hu).2
    simp only [decide_eq_true_eq] at hu'
    rw [propCostI_top _ _ _ _ _ 0 fuel ms hdr0 (by simpa using hu'.2) (hms u), hq]
  rw [List.map_congr_left each, sum_map_const_nat, ← List.countP_eq_length_filter,
    rf_reads P Q hP hQ]

open Classical in
include hP hQ in
/-- The state hypothesis `hq` holds whenever `ms` stores at vertex `1` exactly the pre-state
records of the family. -/
theorem rf_cntAt_pre (ms : MState)
    (h1 : ∀ e f, ms.ent 1 e f ↔ (e, f) ∈ (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).ent 1) :
    cntAt (rverts P Q) ms 1 = Q := by
  have := rf_recCount P Q hP hQ false 1 (by simp [rverts]; omega)
  have e : cntAt (rverts P Q) ms 1 =
      recCount (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)) (rverts P Q) 1 := by
    unfold cntAt recCount
    congr 1
    funext p
    simp [h1 p.1 p.2]
  rw [e, this]
  simp

end

end LNF.Irreducible
