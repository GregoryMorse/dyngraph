module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Init.GrindInstances.Ring.Fin

/-! Independent mathematical interface under development; not a whole-paper release. -/
@[expose] public section
noncomputable section
section NativeArithmeticInstances
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat
namespace ReducibleFlow.Formal
open Classical
section
universe u
structure NumericCycleProfile where
  bound : Nat
  multiplicity : Nat → Nat
  zero : multiplicity 0 = 0
  outside : ∀ length, bound < length → multiplicity length = 0

end

section
universe u
variable {V : Type u}
def Factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * Factorial n


end

section

def numericCycleCentralizerFactor (profile : NumericCycleProfile) : Nat :=
  ((List.finRange (profile.bound + 1)).map
    (fun length => Factorial (profile.multiplicity length.val))).prod *
  ((List.finRange (profile.bound + 1)).map
    (fun length => length.val ^ profile.multiplicity length.val)).prod

abbrev ElectionRationalCycleTable := List (List Nat × Rat)

def electionRationalCycleClean (bound : Nat) (table : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  table.filter (fun entry => decide (entry.snd ≠ 0 ∧ entry.fst.sum ≤ bound))

def pythonPartitionsSource (n maxpart : Nat) : List (List Nat) :=
  if n = 0 then [[]] else
    (List.finRange (min n maxpart)).reverse.flatMap (fun index =>
      let first := index.val + 1
      (pythonPartitionsSource (n - first) first).map (fun rest => first :: rest))
termination_by n
decreasing_by
  have bounded := index.isLt
  have within := Nat.min_le_left n maxpart
  omega

def pythonPartsSource (n : Nat) : List (List Nat) := (pythonPartitionsSource n n).map List.reverse

end

section
universe u
def electionRationalCycleCompleteKeys (bound : Nat) : List (List Nat) :=
  (List.range (bound+1)).flatMap pythonPartsSource

end

section
universe u v
def electionRationalCycleObservation (table : ElectionRationalCycleTable)
    (observe : List Nat → Rat) : Rat :=
  (table.map (fun entry => entry.snd*observe entry.fst)).sum

end

section
universe u
variable {V : Type u}
theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by sorry

end

section
universe u w
variable {A : Type u} {B : Type w}
structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

end

section
universe u
variable {V : Type u}
def finListing (n : Nat) : FiniteListing (Fin n) :=
  ⟨List.finRange n, finRange_nodup n, fun _ => by simp⟩

def cyclePartitionWeight (size : Nat) (multiplicity : Nat → Nat) : Nat :=
  ((finListing (size + 1)).elements.map (fun length => length.val * multiplicity length.val)).sum

abbrev CyclePartition (size : Nat) :=
  {multiplicity : Nat → Nat //
    multiplicity 0 = 0 ∧
      (∀ length, size < length → multiplicity length = 0) ∧
        cyclePartitionWeight size multiplicity = size}

def cyclePartitionNumericProfile (size : Nat) (partition : CyclePartition size) : NumericCycleProfile where
  bound := size
  multiplicity := partition.val
  zero := partition.property.1
  outside := partition.property.2.1

end

section
universe u
abbrev NumericCycleProfileIndex (profile : NumericCycleProfile) :=
  Sigma (fun length : Fin (profile.bound + 1) => Fin (profile.multiplicity length.val))

def numericCycleProfileIndexLength (profile : NumericCycleProfile) : NumericCycleProfileIndex profile → Nat :=
  fun index => index.fst.val

end

section
universe u w
variable {A : Type u} {B : A → Type w}
def listSigma (xs : List A) (values : ∀ a, List (B a)) : List (Sigma B) :=
  xs.flatMap (fun a => (values a).map (fun b => ⟨a, b⟩))

end

section
universe u
variable {V : Type u}
theorem nat_member_le_list_sum {n : Nat} {values : List Nat} (member : n ∈ values) : n ≤ values.sum := by sorry

end

section

def standaloneUnlabeledWordProfile (word : List Nat)
    (positive : ∀ length, length ∈ word → 0 < length) : NumericCycleProfile where
  bound := word.sum
  multiplicity := word.count
  zero := List.count_eq_zero_of_not_mem (fun present => Nat.lt_irrefl 0 (positive 0 present))
  outside _length beyond := List.count_eq_zero_of_not_mem
    (fun present => Nat.not_le_of_gt beyond (nat_member_le_list_sum present))

noncomputable def electionRMTNativeIndexWordValue (evaluate : NumericCycleProfile→Nat) (word : List Nat) : Rat :=
  if positive : ∀ length,length∈word→0<length then
    mkRat (evaluate (standaloneUnlabeledWordProfile word positive) : Int)
      (numericCycleCentralizerFactor (standaloneUnlabeledWordProfile word positive)) else 0


noncomputable def electionRMTNativeIndexComponent (bound : Nat) (evaluate : NumericCycleProfile→Nat) : ElectionRationalCycleTable :=
  electionRationalCycleClean bound ((electionRationalCycleCompleteKeys bound).map
    (fun word => (word,electionRMTNativeIndexWordValue evaluate word)))

end

section
universe u w
variable {A : Type u} {B : A → Type w}
theorem listSigma_nodup {xs : List A} {values : ∀ a, List (B a)}
    (nodup : xs.Nodup) (rows : ∀ a, (values a).Nodup) : (listSigma xs values).Nodup := by sorry

theorem mem_listSigma {xs : List A} {values : ∀ a, List (B a)} {a : A} {b : B a} :
    Sigma.mk a b ∈ listSigma xs values ↔ a ∈ xs ∧ b ∈ values a := by sorry

def sigmaListing (first : FiniteListing A) (second : ∀ a, FiniteListing (B a)) :
    FiniteListing (Sigma B) where
  elements := listSigma first.elements (fun a => (second a).elements)
  nodup := listSigma_nodup first.nodup (fun a => (second a).nodup)
  complete := fun value => mem_listSigma.mpr
    ⟨first.complete value.fst, (second value.fst).complete value.snd⟩

end

section
variable {V : Type}
def unrestrictedCycleProfileWord (profile : NumericCycleProfile) : List Nat :=
  ((sigmaListing (finListing (profile.bound + 1))
    (fun length => finListing (profile.multiplicity length.val))).elements.map
      (numericCycleProfileIndexLength profile))

end

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
section

abbrev CycleFunctional := (List Nat → Rat) → Rat

end

section
universe u v
def populationSum {A : Type u} [Finite A] {R : Type v} [AddCommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∑ a, weight a

end

section

theorem cycle_partition_finite (n : Nat) : Finite (CyclePartition n) := by sorry

end

attribute [local instance] cycle_partition_finite

section

def cCountIndex (bound : Nat) (count : NumericCycleProfile → Nat) : CycleFunctional :=
  fun observe => ((List.range (bound+1)).map (fun size => populationSum
    (fun parts : CyclePartition size =>
      let profile := cyclePartitionNumericProfile size parts
      mkRat (count profile : Int) (numericCycleCentralizerFactor profile) *
        observe (unrestrictedCycleProfileWord profile)))).sum

theorem c_count_index_bridge (bound : Nat) (count : NumericCycleProfile → Nat) :
    cCountIndex bound count = electionRationalCycleObservation (electionRMTNativeIndexComponent bound count) := by sorry

end

end ReducibleFlow.Statement
