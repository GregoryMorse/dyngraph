module
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Data.PNat.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum

/-! Supporting multiset compaction interface. Not the combined whole-paper statement. -/
@[expose] public section
noncomputable section
section NativeArithmeticInstances
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat
namespace ReducibleFlow.Formal
universe u v w
variable {V : Type u}
open Classical
/-- A finite numeric cycle inventory. Zero-length cycles are excluded. -/
structure NumericCycleProfile where
  bound : Nat
  multiplicity : Nat → Nat
  zero : multiplicity 0 = 0
  outside : ∀ length, bound < length → multiplicity length = 0

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by sorry

structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

def finListing (n : Nat) : FiniteListing (Fin n) :=
  ⟨List.finRange n, finRange_nodup n, fun _ => by simp⟩

def numericCycleProfileWeight (profile : NumericCycleProfile) : Nat :=
  ((finListing (profile.bound + 1)).elements.map (fun length => length.val * profile.multiplicity length.val)).sum

def numericCycleProfileSum (first second : NumericCycleProfile) : NumericCycleProfile where
  bound := max first.bound second.bound
  multiplicity := fun length => first.multiplicity length + second.multiplicity length
  zero := by rw [first.zero, second.zero]
  outside := by
    intro length beyond
    have firstBeyond : first.bound < length := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) beyond
    have secondBeyond : second.bound < length := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) beyond
    rw [first.outside length firstBeyond, second.outside length secondBeyond]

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

def NatPrefixSum (n : Nat) (weight : Nat → Nat) : Nat :=
  ((finListing n).elements.map (fun i => weight i.val)).sum

def numericCycleProfileCycleCount (profile : NumericCycleProfile) : Nat :=
  NatPrefixSum (numericCycleProfileWeight profile + 1) profile.multiplicity

def OrbitInventoryEdgeKernel (leftBound rightBound : Nat) (leftInventory rightInventory : Nat → Nat) : Nat :=
  NatPrefixSum (leftBound + 1) (fun length => NatPrefixSum (rightBound + 1) (fun other =>
    leftInventory length * (rightInventory other * Nat.gcd length other)))


end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
universe u v w
open ReducibleFlow.Formal
open scoped BigOperators
/-- A permutation cycle inventory is a multiset of positive cycle lengths. -/
abbrev CycleInventory := Multiset ℕ+


/-- Finite multiplicity support of a numeric profile, with zero lengths absent. -/
def numericCycleFinsupp (p : NumericCycleProfile) : ℕ+ →₀ Nat := by sorry

/-- Forget the arbitrary numeric support bound, preserving every multiplicity. -/
def numericCycleMultiset (p : NumericCycleProfile) : CycleInventory :=
  (numericCycleFinsupp p).toMultiset

/-- Number of permuted vertices, as opposed to the number of cycles `p.card`. -/
def cycleInventoryMass (p : CycleInventory) : Nat := (p.map PNat.val).sum


/-- Encode an ordinary inventory, using its mass only as a finite support bound. -/
def multisetNumericProfile (p : CycleInventory) : NumericCycleProfile := by sorry

/-- An ordinary inventory round-trips as an actual multiset, not just its mass. -/
@[simp] theorem multiset_numeric_roundtrip (p : CycleInventory) :
    numericCycleMultiset (multisetNumericProfile p) = p := by sorry

/-- Re-encoding preserves the entire multiplicity function, including length zero. -/
theorem numeric_multiset_roundtrip (p : NumericCycleProfile) :
    (multisetNumericProfile (numericCycleMultiset p)).multiplicity = p.multiplicity := by sorry

/-- The numeric support sum equals the ordinary multiset sum of cycle lengths. -/
theorem multiset_numeric_mass (p : CycleInventory) :
    numericCycleProfileWeight (multisetNumericProfile p) = cycleInventoryMass p := by sorry

@[simp] theorem numeric_multiset_mass (p : NumericCycleProfile) :
    cycleInventoryMass (numericCycleMultiset p) = numericCycleProfileWeight p := by sorry

/-- Addition of inventories agrees with addition in every implementation coordinate. -/
theorem multiset_numeric_add (p q : CycleInventory) :
    (multisetNumericProfile (p + q)).multiplicity =
      (numericCycleProfileSum (multisetNumericProfile p) (multisetNumericProfile q)).multiplicity := by sorry

/-- Both data fields of the profile constructor; the remaining fields are proofs. -/
theorem multiset_numeric_profile_fields (p : CycleInventory) :
    (multisetNumericProfile p).bound = cycleInventoryMass p ∧
      (multisetNumericProfile p).multiplicity =
        (fun n => if positive : 0 < n then p.count ⟨n, positive⟩ else 0) := by sorry

/-- Every coordinate of the finitely supported constructor is specified. -/
theorem numeric_cycle_finsupp_values (p : NumericCycleProfile) (n : ℕ+) :
    numericCycleFinsupp p n = p.multiplicity n.val := by sorry

/-- The coordinate equations determine the whole finitely supported function. -/
theorem numeric_cycle_finsupp_unique (p : NumericCycleProfile) (f : ℕ+ →₀ Nat)
    (values : ∀ n, f n = p.multiplicity n.val) : f = numericCycleFinsupp p := by sorry

/-- Finiteness is a theorem about ordinary integer partitions, not a table oracle. -/
theorem cycle_inventory_finite (n : Nat) :
    Finite {p : CycleInventory // cycleInventoryMass p = n} := by sorry

attribute [local instance] cycle_inventory_finite

/-- Integer partitions of a fixed mass form a finite mathematical population. -/
theorem cycle_partition_finite (n : Nat) : Finite (CyclePartition n) := by sorry

attribute [local instance] cycle_partition_finite

/-- A finite sum depends on the population, not a chosen enumeration order. -/
def populationSum {A : Type u} [Finite A] {R : Type v} [AddCommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∑ a, weight a

/-- Sum once over each cycle inventory of the specified mass. -/
def cycleInventorySum (n : Nat) (weight : CycleInventory → Int) : Int :=
  populationSum (fun p : {p : CycleInventory // cycleInventoryMass p = n} => weight p.val)


/-- Exact transport of the finite sum along both inverse partition maps. -/
theorem cycle_inventory_sum_partition (n : Nat) (weight : CycleInventory → Int) :
    cycleInventorySum n weight = populationSum (fun parts : CyclePartition n =>
      weight (numericCycleMultiset (cyclePartitionNumericProfile n parts))) := by sorry

/-- Sum once over each integer partition of every mass at most the bound.
The weight's input has that mass as its canonical support bound. -/
def partitionInventorySum (bound : Nat) (weight : NumericCycleProfile → Int) : Int :=
  ((List.range (bound+1)).map (fun size => populationSum
    (fun parts : CyclePartition size => weight (cyclePartitionNumericProfile size parts)))).sum

/-- Sum over all output inventories of mass at most the specified input bound. -/
def cycleInventoryBoundedSum (bound : Nat) (weight : CycleInventory → Int) : Int :=
  ((List.range (bound + 1)).map (fun n => cycleInventorySum n weight)).sum


/-- Every bounded sum agrees with the old canonical profile enumeration.
The new weight is a function of the mathematical inventory, not its support bound. -/
theorem cycle_inventory_bounded_sum_partition (bound : Nat) (weight : CycleInventory → Int) :
    cycleInventoryBoundedSum bound weight = partitionInventorySum bound (fun p =>
      weight (numericCycleMultiset p)) := by sorry

/-- All finite weighted coordinate sums are ordinary sums over the actual cycles. -/
theorem cycle_inventory_weight_sum (p : CycleInventory) (weight : Nat → Nat) :
    NatPrefixSum (cycleInventoryMass p + 1)
      (fun n => (multisetNumericProfile p).multiplicity n * weight n) =
        (p.map fun n => weight n.val).sum := by sorry

/-- The old numeric cycle count is exactly multiset cardinality, including empty. -/
theorem multiset_numeric_cycle_count (p : CycleInventory) :
    numericCycleProfileCycleCount (multisetNumericProfile p) = p.card := by sorry

/-- Number of invariant directed cross-edge orbits between disjoint inventories. -/
def cycleEdgeOrbits (p q : CycleInventory) : Nat :=
  (p.map fun a => (q.map fun b => Nat.gcd a.val b.val).sum).sum


/-- The cross-edge exponent is the usual pairwise gcd sum, with no profile bounds. -/
theorem multiset_numeric_edge_orbits (p q : CycleInventory) :
    OrbitInventoryEdgeKernel (cycleInventoryMass p) (cycleInventoryMass q)
      (multisetNumericProfile p).multiplicity (multisetNumericProfile q).multiplicity =
        cycleEdgeOrbits p q := by sorry

end ReducibleFlow.Statement
