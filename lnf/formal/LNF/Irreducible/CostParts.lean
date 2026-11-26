module

public import LNF.Irreducible.PopCostI

public section

/-! L05 second pass (paper claim: the per-term decomposition `X_rec + X_chain + X_path + X_pred +
X_scan` of the update cost).

`CostParts` is the five-field record of the paper.  For the propagation walk, the two terms it
produces are `X_rec` (`propCostI`: records examined) and `X_chain` (`chainSteps`: header-chain
stages the walk climbs, one unit each, uncompressed).  `propParts` packages them; `propParts_total`
and `propParts_le` give the walk's total and its bound `n · (1 + R_max)` in the unit-cost model.
The remaining fields (`X_path`, `X_pred`, `X_scan`) are zero for a propagation walk and belong to
Phase 1 and the collectors; their per-run split of the drivers is not done here. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The five cost terms of an update. -/
structure CostParts where
  xrec : Nat
  xchain : Nat
  xpath : Nat
  xpred : Nat
  xscan : Nat

@[expose] def CostParts.total (c : CostParts) : Nat := c.xrec + c.xchain + c.xpath + c.xpred + c.xscan

@[expose] def CostParts.add (a b : CostParts) : CostParts :=
  ⟨a.xrec + b.xrec, a.xchain + b.xchain, a.xpath + b.xpath, a.xpred + b.xpred, a.xscan + b.xscan⟩

theorem CostParts.total_add (a b : CostParts) : (a.add b).total = a.total + b.total := by
  unfold CostParts.add CostParts.total; simp only; omega

open Classical in
/-- Header-chain stages a propagation walk climbs (writing stages), one unit each. -/
@[expose] noncomputable def chainSteps (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat) (v w : Nat) :
    Nat → Option Nat → MState → Nat
  | 0, _, _ => 0
  | _ + 1, none, _ => 0
  | n + 1, some h, ms =>
    if anc h w = true then 0
    else if ms.ent h v w then 0
    else 1 + chainSteps anc hdr v w n (hdr h) (addRecs anc ms (markIrr ms h) h v w)

theorem chainSteps_le (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat) (v w : Nat) :
    ∀ (n : Nat) (hh : Option Nat) (ms : MState), chainSteps anc hdr v w n hh ms ≤ n := by
  intro n
  induction n with
  | zero => intro hh ms; simp [chainSteps]
  | succ n ih =>
    intro hh ms
    cases hh with
    | none => simp [chainSteps]
    | some h =>
      unfold chainSteps
      by_cases a : anc h w = true
      · simp [a]
      · by_cases pr : ms.ent h v w
        · simp [a, pr]
        · have := ih (hdr h) (addRecs anc ms (markIrr ms h) h v w)
          simp [a, pr]
          omega

/-- The propagation walk's two cost terms as a `CostParts`. -/
noncomputable def propParts (verts : List Nat) (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat)
    (v w : Nat) (n : Nat) (hh : Option Nat) (ms : MState) : CostParts :=
  ⟨propCostI verts anc hdr v w n hh ms, chainSteps anc hdr v w n hh ms, 0, 0, 0⟩

theorem propParts_total (verts : List Nat) (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat)
    (v w n : Nat) (hh : Option Nat) (ms : MState) :
    (propParts verts anc hdr v w n hh ms).total =
      propCostI verts anc hdr v w n hh ms + chainSteps anc hdr v w n hh ms := by
  unfold propParts CostParts.total; simp

theorem propParts_le (verts : List Nat) (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat)
    (v w : Nat) (hv : ∀ k, hdr k ≠ some v) (n : Nat) (hh : Option Nat) (ms : MState)
    (hne : hh ≠ some v) (Rmax : Nat) (hR : cntAt verts ms v ≤ Rmax) :
    (propParts verts anc hdr v w n hh ms).total ≤ n * (1 + Rmax) := by
  rw [propParts_total]
  have a := propCostI_Rmax verts anc hdr v w hv n hh ms hne Rmax hR
  have b := chainSteps_le anc hdr v w n hh ms
  have : n * (1 + Rmax) = n + n * Rmax := by rw [Nat.mul_add, Nat.mul_one]
  omega

end LNF.Irreducible
