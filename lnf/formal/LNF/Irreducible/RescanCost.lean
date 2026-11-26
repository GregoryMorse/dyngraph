module

public import LNF.Irreducible.RescanRecords
public import LNF.Irreducible.Propagate

public section

/-! Record examinations of `propagateIrreducible` on the rescan family (`irred:prop:rescan`).

`propCost` is `propagate` instrumented with the one cost the proposition counts: the inheritance
step scans every record stored at `v` (`scan` of them) at each stage where it writes; the early
return and the stop at a stage containing `w` examine nothing.  On the rescan family each of the `p`
external reads `(u_j, v)` at the top-level header `h` writes once (`h` has no header above it) and so
examines `q` records; the closure's `p` reads total `p·q`. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

open Classical in
/-- `propagate`, charging `scan` record examinations at every stage that writes. -/
@[expose] noncomputable def propCost (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat) (v w scan : Nat) :
    Nat → Option Nat → MState → Nat
  | 0, _, _ => 0
  | _ + 1, none, _ => 0
  | n + 1, some h, ms =>
    if anc h w = true then 0
    else if ms.ent h v w then 0
    else scan + propCost anc hdr v w scan n (hdr h) (addRecs anc ms (markIrr ms h) h v w)

/-- A call at a top-level header that does not yet hold the pair examines exactly `scan` records. -/
theorem propCost_top (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat) (v w scan h n : Nat)
    (ms : MState) (hn : hdr h = none) (na : anc h w = false) (ne : ¬ ms.ent h v w) :
    propCost anc hdr v w scan (n + 1) (some h) ms = scan := by
  rw [propCost, if_neg (by rw [na]; simp), if_neg ne, hn]
  cases n <;> simp [propCost]

theorem sum_map_const_nat {α : Type} (L : List α) (c : Nat) :
    (L.map fun _ => c).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, Nat.succ_mul, Nat.add_comm]

section
variable (P Q : Nat) (hP : 1 ≤ P) (hQ : 1 ≤ Q)

open Classical in
include hP hQ in
/-- **`X_rec = p·q`** for the instrumented propagation program: summing `propCost` over the closure's
`p` external reads `(u_j, v)` at `h`, in any maintained state not yet holding those pairs. -/
theorem rf_xrec_prog (ms : MState) (hms : ∀ u, ¬ ms.ent 0 1 u) (fuel : Nat) :
    (((rverts P Q).filter (fun u => decide (rE P Q true u 1 ∧ ¬ (rJungle P Q hP hQ).Anc 0 u))).map
      (fun u => propCost (fun a b => decide ((rJungle P Q hP hQ).Anc a b))
        (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).hdr 1 u
        (recCount (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)) (rverts P Q) 1)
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
      propCost (fun a b => decide ((rJungle P Q hP hQ).Anc a b))
        (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).hdr 1 u
        (recCount (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)) (rverts P Q) 1)
        (fuel + 1) (some 0) ms = Q := by
    intro u hu
    have hu' := (List.mem_filter.mp hu).2
    simp only [decide_eq_true_eq] at hu'
    rw [propCost_top _ _ _ _ _ 0 fuel ms hdr0 (by simpa using hu'.2) (hms u)]
    rw [rf_recCount P Q hP hQ false 1 (by simp [rverts]; omega)]
    simp
  rw [List.map_congr_left each, sum_map_const_nat, ← List.countP_eq_length_filter,
    rf_reads P Q hP hQ]

end

end LNF.Irreducible
