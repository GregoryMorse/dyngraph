module

public import Init.Data.Nat.Lemmas
public import Init.Omega

public section

/-! The pinned PyMem_NEW macro's actual pre-multiplication guard for a
64-bit size_t/Py_ssize_t. malloc is an explicit primitive response function;
both rejected requests and allocator failure are retained. No successful
allocation, heap/output or wanted capacity/cost is assumed. Concrete malloc,
ownership/aliasing and machine cost still require physical realization. -/

set_option autoImplicit false
namespace LNF

@[expose] def PythonMemoryNewGuard (elementBytes count : Nat) : Prop :=
  count ≤ (2 ^ 63 - 1) / elementBytes

@[expose] def pythonMemoryNew64 (malloc : Nat → Option Nat) (elementBytes count : Nat) : Option Nat :=
  if count > (2 ^ 63 - 1) / elementBytes then none else malloc ((count * elementBytes) % 2 ^ 64)

theorem pythonMemoryNew64_rejected (malloc : Nat → Option Nat) (elementBytes count : Nat)
    (rejected : ¬ PythonMemoryNewGuard elementBytes count) : pythonMemoryNew64 malloc elementBytes count = none := by
  have large : count > (2 ^ 63 - 1) / elementBytes := by change ¬ count ≤ _ at rejected; omega
  rw [pythonMemoryNew64, ite_eq_left large]

theorem pythonMemoryNewGuard_product (elementBytes count : Nat) (positive : 0 < elementBytes)
    (guard : PythonMemoryNewGuard elementBytes count) : count * elementBytes < 2 ^ 63 := by
  have product : count * elementBytes ≤ 2 ^ 63 - 1 := (Nat.le_div_iff_mul_le positive).mp guard
  omega

theorem pythonMemoryNewGuard_count (elementBytes count : Nat) (pointerBytes : 8 ≤ elementBytes)
    (guard : PythonMemoryNewGuard elementBytes count) : count < 2 ^ 60 := by
  have product := pythonMemoryNewGuard_product elementBytes count (by omega) guard
  have lower := Nat.mul_le_mul_left count pointerBytes
  have exactWord : 2 ^ 60 * 8 = 2 ^ 63 := by decide
  omega

theorem pythonMemoryNew64_normal (malloc : Nat → Option Nat) (elementBytes count : Nat)
    (positive : 0 < elementBytes) (guard : PythonMemoryNewGuard elementBytes count) :
    pythonMemoryNew64 malloc elementBytes count = malloc (count * elementBytes) := by
  have small := pythonMemoryNewGuard_product elementBytes count positive guard
  have word : count * elementBytes < 2 ^ 64 := Nat.lt_trans small (by decide)
  have notLarge : ¬ count > (2 ^ 63 - 1) / elementBytes := by change count ≤ _ at guard; omega
  rw [pythonMemoryNew64, ite_eq_right notLarge, Nat.mod_eq_of_lt word]

theorem pythonMemoryNew64_success (malloc : Nat → Option Nat) (elementBytes count address : Nat)
    (positive : 0 < elementBytes) (returned : pythonMemoryNew64 malloc elementBytes count = some address) :
    PythonMemoryNewGuard elementBytes count ∧ count * elementBytes < 2 ^ 63 ∧ malloc (count * elementBytes) = some address := by
  by_cases guard : PythonMemoryNewGuard elementBytes count
  · exact ⟨guard, pythonMemoryNewGuard_product elementBytes count positive guard,
      by rwa [pythonMemoryNew64_normal malloc elementBytes count positive guard] at returned⟩
  · rw [pythonMemoryNew64_rejected malloc elementBytes count guard] at returned
    cases returned

theorem pythonMemoryNew64_failure (malloc : Nat → Option Nat) (elementBytes count : Nat) (positive : 0 < elementBytes) :
    pythonMemoryNew64 malloc elementBytes count = none ↔
      ¬ PythonMemoryNewGuard elementBytes count ∨ malloc (count * elementBytes) = none := by
  by_cases guard : PythonMemoryNewGuard elementBytes count
  · rw [pythonMemoryNew64_normal malloc elementBytes count positive guard]
    simp only [guard, not_true_eq_false, false_or]
  · simp only [pythonMemoryNew64_rejected malloc elementBytes count guard, guard, not_false_eq_true, true_or]

end LNF
