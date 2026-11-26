module
public import StandaloneValidHeaderAssemblyAssertions
public import StandaloneValidHeaderTerminalFlat

@[expose] public section

/-! Actual `_t2m_some` cycle and ordered scalar += loop. The full-size
assertion is accounted for separately by the checked execution below.
The child-model premise here is explicit and will be discharged by descent. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderSomeSign (n : Nat) : Int := if n % 2 = 0 then -1 else 1

theorem standalone_valid_header_some_sign_exact (n : Nat) :
    standaloneValidHeaderSomeSign n = AlternatingSign (n + 1) := by
  rw [alternating_sign_succ, ← standalone_valid_header_sign_exact]
  unfold standaloneValidHeaderSomeSign standaloneValidHeaderSign
  split <;> rfl

def standaloneValidHeaderSomeCycle (weights : List Nat) : Int :=
  let cycle := standaloneValidHeaderFanProduct (Factorial (weights.length - 1)) weights
  if weights.length % 2 = 0 then -(cycle : Int) else (cycle : Int)

theorem standalone_valid_header_some_cycle_exact (weights : List Nat) :
    standaloneValidHeaderSomeCycle weights = executableMassCycleTerm weights := by
  have capacities : standaloneValidHeaderCapacity = (fun w => 2 ^ w - 1) := by
    funext w
    exact congrArg (fun shifted : Nat => shifted - 1) (Nat.one_shiftLeft w)
  unfold standaloneValidHeaderSomeCycle executableMassCycleTerm
  rw [standalone_valid_header_fan_product, capacities,
    ← standalone_valid_header_some_sign_exact]
  unfold standaloneValidHeaderSomeSign
  split <;> simp only [Int.neg_one_mul, Int.one_mul]

def standaloneValidHeaderSomeRows (weights : List Nat) (child : List Nat → Int) :
    FiniteWeightedTable (List Nat) → Int → Int
  | [], total => total
  | entry :: rows, total =>
    if entry.fst.length = weights.length then standaloneValidHeaderSomeRows weights child rows total
    else standaloneValidHeaderSomeRows weights child rows
      (total + standaloneValidHeaderSomeSign (weights.length - entry.fst.length) * entry.snd * child entry.fst)

theorem standalone_valid_header_some_rows_whole (weights : List Nat) (child : List Nat → Int)
    (rows : FiniteWeightedTable (List Nat)) (total : Int) :
    standaloneValidHeaderSomeRows weights child rows total = total +
      weightedTableObservation rows (fun word => if word.length = weights.length then 0
        else standaloneValidHeaderSomeSign (weights.length - word.length) * child word) := by
  induction rows generalizing total with
  | nil => simp only [standaloneValidHeaderSomeRows, weightedTableObservation, List.map_nil,
      List.sum_nil, Int.add_zero]
  | cons entry rows ih =>
    by_cases full : entry.fst.length = weights.length
    · simp only [standaloneValidHeaderSomeRows, full, ite_true, ih, weightedTableObservation,
        List.map_cons, List.sum_cons, Int.mul_zero, Int.zero_add]
    · simp only [standaloneValidHeaderSomeRows, full, ite_false, ih, weightedTableObservation,
        List.map_cons, List.sum_cons, Int.mul_assoc, Int.mul_left_comm, Int.add_assoc]

def standaloneValidHeaderSomeStep (weights : List Nat) (child : List Nat → Int) : Int :=
  standaloneValidHeaderSomeRows weights child (standaloneValidHeaderAssemblies weights)
    (standaloneValidHeaderSomeCycle weights)

theorem standalone_valid_header_some_step_count (weights : List Nat) (size : 2 ≤ weights.length)
    (child : List Nat → Int)
    (models : ∀ entry ∈ standaloneValidHeaderAssemblies weights,
      entry.fst.length ≠ weights.length → child entry.fst = (listHeaderMass entry.fst : Int)) :
    standaloneValidHeaderSomeStep weights child = (listHeaderMass weights : Int) := by
  rw [standaloneValidHeaderSomeStep, standalone_valid_header_some_rows_whole,
    standalone_valid_header_some_cycle_exact]
  have values : weightedTableObservation (standaloneValidHeaderAssemblies weights)
      (fun word => if word.length = weights.length then 0
        else standaloneValidHeaderSomeSign (weights.length - word.length) * child word) =
      weightedTableObservation (standaloneValidHeaderAssemblies weights) (inverseAssemblyValue weights.length) := by
    unfold weightedTableObservation
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry member
    dsimp only
    unfold inverseAssemblyValue
    by_cases full : entry.fst.length = weights.length
    · simp only [full, ite_true]
    · rw [ite_eq_right full, ite_eq_right full, models entry member full,
        standalone_valid_header_some_sign_exact]
  rw [values, standalone_valid_header_assemblies_whole_count]
  exact (list_header_mass_assembly_recurrence weights size).symm

end ReducibleFlow.Formal

