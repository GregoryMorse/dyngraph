module
public import StandaloneValidHeaderSomeCheckedLoop

@[expose] public section

/-! Complete actual some scalar count on its sorted nonempty source
domain. Fuel bounds implement proved strict source-child descent. Empty
source is undefined because factorial(-1) is not a natural factorial. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderSomeFuel : Nat → List Nat → Option Int
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, [_] => some 1
  | fuel + 1, head :: next :: tail =>
      standaloneValidHeaderSomeCheckedStep (head :: next :: tail) (standaloneValidHeaderSomeFuel fuel)

theorem standalone_valid_header_some_fuel_empty (fuel : Nat) :
    standaloneValidHeaderSomeFuel fuel [] = none := by cases fuel <;> rfl

theorem standalone_valid_header_some_fuel_count (fuel : Nat) (weights : List Nat)
    (enough : weights.length ≤ fuel) (nonempty : 0 < weights.length)
    (ordered : sortedMassList weights = weights) :
    standaloneValidHeaderSomeFuel fuel weights = some (listHeaderMass weights : Int) := by
  induction fuel generalizing weights with
  | zero => omega
  | succ fuel ih =>
    cases weights with
    | nil => simp only [List.length_nil] at nonempty; omega
    | cons head tail =>
      cases tail with
      | nil => rw [standaloneValidHeaderSomeFuel, list_header_mass_singleton]; rfl
      | cons next tail =>
        change standaloneValidHeaderSomeCheckedStep (head :: next :: tail)
          (standaloneValidHeaderSomeFuel fuel) = _
        apply standalone_valid_header_some_checked_step_count _ ordered (by simp)
        intro entry member proper
        have strict := standalone_valid_header_some_proper_child_strict (head :: next :: tail) entry member proper
        exact ih entry.fst (by omega)
          (standalone_valid_header_some_child_nonempty _ nonempty entry member)
          (standalone_valid_header_some_child_sorted _ entry member)

theorem standalone_valid_header_some_fuel_stable (first second : Nat) (weights : List Nat)
    (firstEnough : weights.length ≤ first) (secondEnough : weights.length ≤ second)
    (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights) :
    standaloneValidHeaderSomeFuel first weights = standaloneValidHeaderSomeFuel second weights := by
  rw [standalone_valid_header_some_fuel_count first weights firstEnough nonempty ordered,
    standalone_valid_header_some_fuel_count second weights secondEnough nonempty ordered]

def standaloneValidHeaderSomeSource (weights : List Nat) : Option Int :=
  standaloneValidHeaderSomeFuel weights.length weights

theorem standalone_valid_header_some_source_count (weights : List Nat)
    (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights) :
    standaloneValidHeaderSomeSource weights = some (listHeaderMass weights : Int) :=
  standalone_valid_header_some_fuel_count _ weights (Nat.le_refl _) nonempty ordered

theorem standalone_valid_header_some_source_actual_recursion (weights : List Nat)
    (size : 2 ≤ weights.length) (ordered : sortedMassList weights = weights) :
    standaloneValidHeaderSomeSource weights =
      standaloneValidHeaderSomeCheckedStep weights standaloneValidHeaderSomeSource := by
  rw [standalone_valid_header_some_source_count weights (by omega) ordered]
  symm
  apply standalone_valid_header_some_checked_step_count weights ordered size
  intro entry member _
  exact standalone_valid_header_some_source_count entry.fst
    (standalone_valid_header_some_child_nonempty weights (by omega) entry member)
    (standalone_valid_header_some_child_sorted weights entry member)

theorem standalone_valid_header_some_source_nonnegative (weights : List Nat)
    (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights) :
    ∃ value, standaloneValidHeaderSomeSource weights = some value ∧ 0 ≤ value := by
  exact ⟨_, standalone_valid_header_some_source_count weights nonempty ordered, Int.natCast_nonneg _⟩

theorem standalone_valid_header_some_source_empty : standaloneValidHeaderSomeSource [] = none := rfl

theorem standalone_valid_header_some_source_singleton (mass : Nat) :
    standaloneValidHeaderSomeSource [mass] = some 1 := rfl

theorem standalone_valid_header_some_source_native (weights : List Nat)
    (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights) :
    standaloneValidHeaderSomeSource weights = some (compactHeaderMass weights : Int) := by
  rw [executable_header_mass_exact]
  exact standalone_valid_header_some_source_count weights nonempty ordered

def standaloneValidHeaderSomeNativeQuery (weights : List Nat) : Option Nat :=
  (standaloneValidHeaderSomeSource weights).map Int.toNat

theorem standalone_valid_header_some_native_query_count (weights : List Nat)
    (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights) :
    standaloneValidHeaderSomeNativeQuery weights = some (listHeaderMass weights) := by
  rw [standaloneValidHeaderSomeNativeQuery, standalone_valid_header_some_source_count weights nonempty ordered]
  simp only [Option.map_some, Int.toNat_natCast]

end ReducibleFlow.Formal

