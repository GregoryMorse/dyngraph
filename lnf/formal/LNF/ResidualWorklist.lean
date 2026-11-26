module

import LNF.ResidualClosure
public import LNF.Worklist

public section

/-! Executable residual worklists: exact difference after suppressing a
predecessor-closed set, with the same finite registered universe. -/

set_option autoImplicit false

namespace LNF

universe u
variable {V : Type u} [DecidableEq V]

@[expose] def residualEdge (edge : V → V → Bool) (absorbed : V → Bool) (w v : V) : Bool :=
  edge w v && decide (absorbed w = false)

@[expose] def residualSeeds (seeds absorbed : V → Bool) (v : V) : Bool :=
  seeds v && decide (absorbed v = false)

theorem residual_worklist_exact (edge : V → V → Bool) (seeds absorbed : V → Bool)
    (vertices : List V) (registered : ∀ v, v ∈ vertices)
    (closed : ∀ w v, absorbed v = true → edge w v = true → absorbed w = true) (v : V) :
    v ∈ worklist (residualEdge edge absorbed) vertices (residualSeeds seeds absorbed) ↔
      v ∈ worklist edge vertices seeds ∧ absorbed v = false := by
  rw [worklist_exact_registered _ _ registered, worklist_exact_registered _ _ registered]
  simpa only [residualEdge, residualSeeds, Bool.and_eq_true, decide_eq_true_eq, Bool.eq_false_iff] using
    closure_residual_iff (fun w p => edge w p = true) (fun w => seeds w = true)
      (fun w => absorbed w = true) closed v

end LNF
