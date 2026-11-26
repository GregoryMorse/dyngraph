module
public import CycleMultisetModels
public import Mathlib.Data.Finsupp.Multiset
public import InventoryAlgebraPackages
public import PythonPartitionProfiles

/-! Proof-side translation between ordinary multisets and the verified finite
numeric profile implementation. The bounds below are representation details;
they are not part of the independent mathematical statement.
-/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Encode an ordinary inventory, using its mass only as a finite support bound. -/
def multisetNumericProfile (p : CycleInventory) : NumericCycleProfile where
  bound := cycleInventoryMass p
  multiplicity n := if positive : 0 < n then p.count ⟨n, positive⟩ else 0
  zero := by simp
  outside := by
    intro n beyond
    split
    next positive =>
      by_contra nonzero
      have member : (⟨n, positive⟩ : ℕ+) ∈ p :=
        Multiset.count_pos.mp (Nat.pos_of_ne_zero nonzero)
      have mapped : n ∈ p.map PNat.val :=
        Multiset.mem_map.mpr ⟨(⟨n, positive⟩ : ℕ+), member, rfl⟩
      have bound : n ≤ cycleInventoryMass p := Multiset.le_sum_of_mem mapped
      omega
    next => rfl

/-- Both data fields of the profile constructor; the remaining fields are proofs. -/
theorem multiset_numeric_profile_fields (p : CycleInventory) :
    (multisetNumericProfile p).bound = cycleInventoryMass p ∧
      (multisetNumericProfile p).multiplicity =
        (fun n => if positive : 0 < n then p.count ⟨n, positive⟩ else 0) := ⟨rfl, rfl⟩

@[simp] theorem multiset_numeric_count (p : CycleInventory) (n : ℕ+) :
    (multisetNumericProfile p).multiplicity n.val = p.count n :=
  dite_eq_left n.property

/-- Finite multiplicity support of a numeric profile, with zero lengths absent. -/
def numericCycleFinsupp (p : NumericCycleProfile) : ℕ+ →₀ Nat :=
  Finsupp.onFinset ((Finset.range p.bound).image Nat.succPNat)
    (fun n => p.multiplicity n.val) (by
      intro n nonzero
      have within : n.val ≤ p.bound := by
        by_contra beyond
        exact nonzero (p.outside n.val (by omega))
      apply Finset.mem_image.mpr
      refine ⟨n.val - 1, Finset.mem_range.mpr
        (Nat.lt_of_lt_of_le (Nat.sub_lt n.property (by decide)) within), ?_⟩
      apply Subtype.ext
      change n.val - 1 + 1 = n.val
      exact Nat.sub_add_cancel n.property)

/-- Every coordinate of the finitely supported constructor is specified. -/
theorem numeric_cycle_finsupp_values (p : NumericCycleProfile) (n : ℕ+) :
    numericCycleFinsupp p n = p.multiplicity n.val := rfl

/-- The coordinate equations determine the whole finitely supported function. -/
theorem numeric_cycle_finsupp_unique (p : NumericCycleProfile) (f : ℕ+ →₀ Nat)
    (values : ∀ n, f n = p.multiplicity n.val) : f = numericCycleFinsupp p := by
  exact Finsupp.ext (fun n => (values n).trans (numeric_cycle_finsupp_values p n).symm)

/-- Forget the arbitrary numeric support bound, preserving every multiplicity. -/
def numericCycleMultiset (p : NumericCycleProfile) : CycleInventory :=
  (numericCycleFinsupp p).toMultiset

@[simp] theorem numeric_multiset_count (p : NumericCycleProfile) (n : ℕ+) :
    (numericCycleMultiset p).count n = p.multiplicity n.val := by
  simp [numericCycleMultiset, numericCycleFinsupp]

/-- Re-encoding preserves the entire multiplicity function, including length zero. -/
theorem numeric_multiset_roundtrip (p : NumericCycleProfile) :
    (multisetNumericProfile (numericCycleMultiset p)).multiplicity = p.multiplicity := by
  funext n
  by_cases positive : 0 < n
  · change (if positive : 0 < n then (numericCycleMultiset p).count ⟨n, positive⟩ else 0) = _
    rw [dite_eq_left positive]
    exact numeric_multiset_count p ⟨n, positive⟩
  · have zero : n = 0 := by omega
    subst n
    simp [multisetNumericProfile, p.zero]

/-- An ordinary inventory round-trips as an actual multiset, not just its mass. -/
@[simp] theorem multiset_numeric_roundtrip (p : CycleInventory) :
    numericCycleMultiset (multisetNumericProfile p) = p := by
  apply Multiset.ext.mpr
  intro n
  simp

/-- Addition of inventories agrees with addition in every implementation coordinate. -/
theorem multiset_numeric_add (p q : CycleInventory) :
    (multisetNumericProfile (p + q)).multiplicity =
      (numericCycleProfileSum (multisetNumericProfile p) (multisetNumericProfile q)).multiplicity := by
  funext n
  by_cases positive : 0 < n
  · simp only [multisetNumericProfile, dite_eq_left positive, numericCycleProfileSum]
    exact Multiset.count_add _ _ _
  · have zero : n = 0 := by omega
    subst n
    simp [multisetNumericProfile, numericCycleProfileSum]

/-- The numeric support sum equals the ordinary multiset sum of cycle lengths. -/
theorem multiset_numeric_mass (p : CycleInventory) :
    numericCycleProfileWeight (multisetNumericProfile p) = cycleInventoryMass p := by
  let word := (p.map PNat.val).toList
  have counts (n : Nat) : word.count n = (multisetNumericProfile p).multiplicity n := by
    rw [← Multiset.coe_count n word]
    change ((p.map PNat.val).toList : Multiset Nat).count n = _
    rw [Multiset.coe_toList]
    by_cases positive : 0 < n
    · exact (Multiset.count_map_eq_count' PNat.val p Subtype.val_injective
        (⟨n, positive⟩ : ℕ+)).trans (multiset_numeric_count p ⟨n, positive⟩).symm
    · have absent : n ∉ p.map PNat.val := by
        intro member
        obtain ⟨a, _, same⟩ := Multiset.mem_map.mp member
        exact positive (same ▸ a.property)
      rw [Multiset.count_eq_zero_of_notMem absent]
      simp only [multisetNumericProfile, dite_eq_right positive]
  have summed : word.sum = cycleInventoryMass p := by
    change ((p.map PNat.val).toList : Multiset Nat).sum = (p.map PNat.val).sum
    rw [Multiset.coe_toList]
  have counted := python_partition_word_count_weight (cycleInventoryMass p) word (by
    intro n member
    have present : n ∈ p.map PNat.val := Multiset.mem_toList.mp member
    exact Multiset.le_sum_of_mem present)
  unfold numericCycleProfileWeight
  exact (congrArg List.sum (List.map_congr_left (fun i _ =>
    congrArg (fun count => i.val * count) (counts i.val).symm))).trans (counted.trans summed)

@[simp] theorem numeric_multiset_mass (p : NumericCycleProfile) :
    cycleInventoryMass (numericCycleMultiset p) = numericCycleProfileWeight p :=
  (multiset_numeric_mass (numericCycleMultiset p)).symm.trans
    (numeric_cycle_profile_weight_invariant _ _ (numeric_multiset_roundtrip p))

/-- An inventory of mass `n` is an ordinary integer partition of `n`. -/
def cycleInventoryPartition (n : Nat) (p : {p : CycleInventory // cycleInventoryMass p = n}) :
    CyclePartition n := by
  rcases p with ⟨p, mass⟩
  subst n
  let profile := multisetNumericProfile p
  exact ⟨profile.multiplicity, profile.zero, profile.outside, multiset_numeric_mass p⟩

theorem cycle_inventory_partition_values (n : Nat)
    (p : {p : CycleInventory // cycleInventoryMass p = n}) :
    (cycleInventoryPartition n p).val = (multisetNumericProfile p.val).multiplicity := by
  rcases p with ⟨p, mass⟩
  subst n
  rfl

/-- Decode an integer partition into its multiset of positive parts. -/
def partitionCycleInventory (n : Nat) (p : CyclePartition n) :
    {p : CycleInventory // cycleInventoryMass p = n} :=
  ⟨numericCycleMultiset (cyclePartitionNumericProfile n p),
    (numeric_multiset_mass _).trans (cycle_partition_numeric_profile_weight n p)⟩

/-- Both inverse maps; enumeration order and redundant support bounds are irrelevant. -/
def cycleInventoryPartitionEquiv (n : Nat) :
    {p : CycleInventory // cycleInventoryMass p = n} ≃ CyclePartition n where
  toFun := cycleInventoryPartition n
  invFun := partitionCycleInventory n
  left_inv := by
    rintro ⟨p, mass⟩
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro length
    change (numericCycleMultiset
      (cyclePartitionNumericProfile n (cycleInventoryPartition n ⟨p, mass⟩))).count length = p.count length
    rw [numeric_multiset_count]
    change (cycleInventoryPartition n ⟨p, mass⟩).val length.val = _
    rw [cycle_inventory_partition_values]
    exact multiset_numeric_count p length
  right_inv := by
    intro p
    apply Subtype.ext
    rw [cycle_inventory_partition_values]
    exact numeric_multiset_roundtrip (cyclePartitionNumericProfile n p)

/-- Finiteness is a theorem about ordinary integer partitions, not a table oracle. -/
theorem cycle_inventory_finite (n : Nat) :
    Finite {p : CycleInventory // cycleInventoryMass p = n} := by
  letI := cycle_partition_finite n
  exact Finite.of_injective (cycleInventoryPartitionEquiv n) (cycleInventoryPartitionEquiv n).injective

end ReducibleFlow.Statement
