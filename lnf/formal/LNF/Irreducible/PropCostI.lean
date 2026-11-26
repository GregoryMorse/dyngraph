module

public import LNF.Irreducible.ClosureCost
import LNF.Irreducible.RecordSize

public section

/-! L04 step 0 (paper claims: `prop:worst`, `alg:propagate`, the record-examination cost `X_rec`).

`propCostI` is `propagate` charged the records it actually examines: at every stage that writes, the
inheritance copy scans the records stored at `v` in the *current* state (`cntAt`), not a free
per-level constant `scan`.  Computational model: unit cost per record examined; the early return and
the stop at a stage containing `w` examine nothing.

`propCostI_le`: if the walk never passes through `v` itself (the headers visited are proper
ancestors of `v`, which is where `propagate` is called), the stored records at `v` do not change
along the walk, so the total is at most `n · cntAt ms v`; with `cntAt ms v ≤ R_max` (the number of
record incidences stored at `v`, bounded by the paper's `R`) this is `n · R_max`: no free `scan`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

open Classical in
/-- Number of records `(e,f)` stored at `v` over `verts`. -/
@[expose] noncomputable def cntAt (verts : List Nat) (ms : MState) (v : Nat) : Nat :=
  (pairs verts).countP (fun p => decide (ms.ent v p.1 p.2))

open Classical in
/-- `propagate`, charging the records stored at `v` in the current state at every writing stage. -/
@[expose] noncomputable def propCostI (verts : List Nat) (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat)
    (v w : Nat) : Nat → Option Nat → MState → Nat
  | 0, _, _ => 0
  | _ + 1, none, _ => 0
  | n + 1, some h, ms =>
    if anc h w = true then 0
    else if ms.ent h v w then 0
    else cntAt verts ms v + propCostI verts anc hdr v w n (hdr h) (addRecs anc ms (markIrr ms h) h v w)

theorem cntAt_step (verts : List Nat) (anc : Nat → Nat → Bool) (ms : MState) (h v w : Nat)
    (ne : h ≠ v) : cntAt verts (addRecs anc ms (markIrr ms h) h v w) v = cntAt verts ms v := by
  classical
  unfold cntAt
  congr 1
  funext p
  simp [addRecs, markIrr, ne.symm]

/-- The walk's cost is at most `n` times the records stored at `v`, provided the walk never visits
`v` itself (`hv`: no header on the chain is `v`). -/
theorem propCostI_le (verts : List Nat) (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat) (v w : Nat)
    (hv : ∀ k, hdr k ≠ some v) :
    ∀ (n : Nat) (hh : Option Nat) (ms : MState), hh ≠ some v →
      propCostI verts anc hdr v w n hh ms ≤ n * cntAt verts ms v := by
  intro n
  induction n with
  | zero => intro hh ms _; simp [propCostI]
  | succ n ih =>
    intro hh ms hne
    cases hh with
    | none => simp [propCostI]
    | some h =>
      have hh : h ≠ v := fun e => hne (by rw [e])
      unfold propCostI
      by_cases a : anc h w = true
      · simp [a]
      · by_cases pr : ms.ent h v w
        · simp [a, pr]
        · have := ih (hdr h) (addRecs anc ms (markIrr ms h) h v w) (hv h)
          rw [cntAt_step verts anc ms h v w hh] at this
          have e : (n + 1) * cntAt verts ms v = n * cntAt verts ms v + cntAt verts ms v :=
            Nat.succ_mul n _
          simp [a, pr]
          omega

/-- With `R_max` bounding the records stored at `v`, a walk of `n` stages examines at most
`n · R_max` records. -/
theorem propCostI_Rmax (verts : List Nat) (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat)
    (v w : Nat) (hv : ∀ k, hdr k ≠ some v) (n : Nat) (hh : Option Nat) (ms : MState)
    (hne : hh ≠ some v) (Rmax : Nat) (hR : cntAt verts ms v ≤ Rmax) :
    propCostI verts anc hdr v w n hh ms ≤ n * Rmax :=
  Nat.le_trans (propCostI_le verts anc hdr v w hv n hh ms hne) (Nat.mul_le_mul_left n hR)

end LNF.Irreducible
