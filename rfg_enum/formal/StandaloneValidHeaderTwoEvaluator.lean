module
public import StandaloneValidHeaderTwoCheckedLoop
public import TwoHeaderMassEvaluator

@[expose] public section

/-! ENTIRE actual protected scalar count: input and recursive child
domain assertions derive from actual signed assembly support. Fuel is
a strict ordinary-position bound, including the empty ordinary tuple. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderTwoFuel : Nat → Nat → Nat → List Nat → Option Int
  | 0, _, _, _ => none
  | fuel + 1, a, b, ordinary => standaloneValidHeaderTwoCheckedStep a b ordinary (standaloneValidHeaderTwoFuel fuel)

theorem standalone_valid_header_two_fuel_count (fuel a b : Nat) (ordinary : List Nat)
    (enough : ordinary.length < fuel) (positive : 0 < a) (orderedRoots : a ≤ b)
    (ordered : sortedMassList ordinary = ordinary) :
    standaloneValidHeaderTwoFuel fuel a b ordinary = some (listTwoHeaderMass a b ordinary : Int) := by
  induction fuel generalizing a b ordinary with
  | zero => omega
  | succ fuel ih =>
    rw [standaloneValidHeaderTwoFuel]
    apply standalone_valid_header_two_checked_step_count a b ordinary positive orderedRoots ordered
    intro entry member proper
    have strict := standalone_valid_header_two_proper_child_strict a b ordinary entry member proper
    have roots := standalone_valid_header_two_child_positive_ordered a b ordinary positive (by omega) entry member
    exact ih entry.fst.fst entry.fst.snd.fst entry.fst.snd.snd (by omega) roots.1 roots.2
      (standalone_valid_header_two_child_sorted a b ordinary entry member)

theorem standalone_valid_header_two_fuel_stable (fuel other a b : Nat) (ordinary : List Nat)
    (enough : ordinary.length < fuel) (otherEnough : ordinary.length < other)
    (positive : 0 < a) (orderedRoots : a ≤ b) (ordered : sortedMassList ordinary = ordinary) :
    standaloneValidHeaderTwoFuel fuel a b ordinary = standaloneValidHeaderTwoFuel other a b ordinary := by
  rw [standalone_valid_header_two_fuel_count fuel a b ordinary enough positive orderedRoots ordered,
    standalone_valid_header_two_fuel_count other a b ordinary otherEnough positive orderedRoots ordered]

def standaloneValidHeaderTwoSource (a b : Nat) (ordinary : List Nat) : Option Int :=
  standaloneValidHeaderTwoFuel (ordinary.length + 1) a b ordinary

theorem standalone_valid_header_two_source_count (a b : Nat) (ordinary : List Nat)
    (positive : 0 < a) (orderedRoots : a ≤ b) (ordered : sortedMassList ordinary = ordinary) :
    standaloneValidHeaderTwoSource a b ordinary = some (listTwoHeaderMass a b ordinary : Int) :=
  standalone_valid_header_two_fuel_count _ a b ordinary (by omega) positive orderedRoots ordered

theorem standalone_valid_header_two_source_actual_recursion (a b : Nat) (ordinary : List Nat)
    (positive : 0 < a) (orderedRoots : a ≤ b) (ordered : sortedMassList ordinary = ordinary) :
    standaloneValidHeaderTwoSource a b ordinary = standaloneValidHeaderTwoCheckedStep a b ordinary standaloneValidHeaderTwoSource := by
  rw [standalone_valid_header_two_source_count a b ordinary positive orderedRoots ordered]
  symm
  apply standalone_valid_header_two_checked_step_count a b ordinary positive orderedRoots ordered
  intro entry member _
  have roots := standalone_valid_header_two_child_positive_ordered a b ordinary positive (by omega) entry member
  exact standalone_valid_header_two_source_count entry.fst.fst entry.fst.snd.fst entry.fst.snd.snd roots.1 roots.2
    (standalone_valid_header_two_child_sorted a b ordinary entry member)

theorem standalone_valid_header_two_source_nonnegative (a b : Nat) (ordinary : List Nat)
    (positive : 0 < a) (orderedRoots : a ≤ b) (ordered : sortedMassList ordinary = ordinary) :
    ∃ value, standaloneValidHeaderTwoSource a b ordinary = some value ∧ 0 ≤ value :=
  ⟨_, standalone_valid_header_two_source_count a b ordinary positive orderedRoots ordered, Int.natCast_nonneg _⟩

theorem standalone_valid_header_two_source_native (a b : Nat) (ordinary : List Nat)
    (positive : 0 < a) (orderedRoots : a ≤ b) (ordered : sortedMassList ordinary = ordinary) :
    standaloneValidHeaderTwoSource a b ordinary = some (compactTwoHeaderMass a b ordinary : Int) := by
  rw [compact_two_header_mass_exact]
  exact standalone_valid_header_two_source_count a b ordinary positive orderedRoots ordered

def standaloneValidHeaderTwoNativeQuery (a b : Nat) (ordinary : List Nat) : Option Nat :=
  (standaloneValidHeaderTwoSource a b ordinary).map Int.toNat

theorem standalone_valid_header_two_native_query_count (a b : Nat) (ordinary : List Nat)
    (positive : 0 < a) (orderedRoots : a ≤ b) (ordered : sortedMassList ordinary = ordinary) :
    standaloneValidHeaderTwoNativeQuery a b ordinary = some (listTwoHeaderMass a b ordinary) := by
  rw [standaloneValidHeaderTwoNativeQuery, standalone_valid_header_two_source_count a b ordinary positive orderedRoots ordered]
  simp only [Option.map_some, Int.toNat_natCast]

end ReducibleFlow.Formal

