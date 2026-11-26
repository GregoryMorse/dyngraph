module

import LNF.PythonSetIterator

public section

/-! CPython 3.9.25 set_table_resize's literal newsize loop:
start at eight, double while newsize <= minused. No requested capacity or
desired bound is supplied. Allocation success and rehashing/heap costs
are separate from this derived integer loop and metadata size. -/

set_option autoImplicit false
namespace LNF

@[expose] def pythonSetSizeLoop (minimum candidate : Nat) (positive : 0 < candidate) : Nat × Nat :=
  if candidate ≤ minimum then
    let tail := pythonSetSizeLoop minimum (2 * candidate) (by omega)
    (tail.1, tail.2 + 1)
  else (candidate, 0)
termination_by minimum + 1 - candidate
decreasing_by omega

theorem pythonSetSizeLoop_bounds (minimum candidate : Nat) (positive : 0 < candidate) :
    minimum < (pythonSetSizeLoop minimum candidate positive).1 ∧
    candidate ≤ (pythonSetSizeLoop minimum candidate positive).1 ∧
    (pythonSetSizeLoop minimum candidate positive).1 ≤ max candidate (2 * minimum) := by
  by_cases grow : candidate ≤ minimum
  · have tail := pythonSetSizeLoop_bounds minimum (2 * candidate) (by omega)
    rw [pythonSetSizeLoop, ite_eq_left grow]
    refine ⟨tail.1, Nat.le_trans (by omega) tail.2.1, Nat.le_trans tail.2.2 ?_⟩
    exact Nat.max_le.mpr ⟨Nat.le_trans (show 2 * candidate ≤ 2 * minimum from by omega)
      (Nat.le_max_right _ _), Nat.le_max_right _ _⟩
  · rw [pythonSetSizeLoop, ite_eq_right grow]
    exact ⟨by omega, Nat.le_refl _, Nat.le_max_left _ _⟩
termination_by minimum + 1 - candidate
decreasing_by omega

theorem pythonSetSizeLoop_power (minimum candidate : Nat) (positive : 0 < candidate) :
    (pythonSetSizeLoop minimum candidate positive).1 =
      candidate * 2 ^ (pythonSetSizeLoop minimum candidate positive).2 := by
  by_cases grow : candidate ≤ minimum
  · have tail := pythonSetSizeLoop_power minimum (2 * candidate) (by omega)
    rw [pythonSetSizeLoop, ite_eq_left grow]
    simpa only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using tail
  · rw [pythonSetSizeLoop, ite_eq_right grow]
    simp only [Nat.pow_zero, Nat.mul_one]
termination_by minimum + 1 - candidate
decreasing_by omega

theorem pythonSetSizeLoop_steps (minimum candidate : Nat) (positive : 0 < candidate) :
    (pythonSetSizeLoop minimum candidate positive).2 ≤ minimum + 1 - candidate := by
  by_cases grow : candidate ≤ minimum
  · have tail := pythonSetSizeLoop_steps minimum (2 * candidate) (by omega)
    rw [pythonSetSizeLoop, ite_eq_left grow]
    change (pythonSetSizeLoop minimum (2 * candidate) _).2 + 1 ≤ minimum + 1 - candidate
    omega
  · rw [pythonSetSizeLoop, ite_eq_right grow]
    exact Nat.zero_le _
termination_by minimum + 1 - candidate
decreasing_by omega

@[expose] def pythonSetAllocationSize (minimum : Nat) : Nat × Nat :=
  pythonSetSizeLoop minimum 8 (by decide)

theorem pythonSetAllocationSize_bounds (minimum : Nat) :
    minimum < (pythonSetAllocationSize minimum).1 ∧
    8 ≤ (pythonSetAllocationSize minimum).1 ∧
    (pythonSetAllocationSize minimum).1 ≤ 8 + 2 * minimum := by
  have derived := pythonSetSizeLoop_bounds minimum 8 (by decide)
  exact ⟨derived.1, derived.2.1, Nat.le_trans derived.2.2
    (Nat.max_le.mpr ⟨by omega, by omega⟩)⟩

theorem pythonSetAllocationSize_power (minimum : Nat) :
    (pythonSetAllocationSize minimum).1 = 2 ^ (3 + (pythonSetAllocationSize minimum).2) := by
  have derived := pythonSetSizeLoop_power minimum 8 (by decide)
  simpa only [pythonSetAllocationSize, Nat.pow_add, Nat.reducePow] using derived

@[expose] def pythonSetAddMinimum (used : Nat) : Nat :=
  if 50000 < used then 2 * used else 4 * used

theorem pythonSetAddMinimum_bounds (used : Nat) :
    used ≤ pythonSetAddMinimum used ∧ pythonSetAddMinimum used ≤ 4 * used := by
  unfold pythonSetAddMinimum
  split <;> omega

theorem pythonSetAddAllocation_bound (used : Nat) :
    (pythonSetAllocationSize (pythonSetAddMinimum used)).1 ≤ 8 + 8 * used := by
  have size := (pythonSetAllocationSize_bounds (pythonSetAddMinimum used)).2.2
  have minimum := (pythonSetAddMinimum_bounds used).2
  omega

end LNF
