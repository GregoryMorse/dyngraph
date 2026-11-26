module
public import CycleMultisetSums

/-! Exact translation of the bounded coordinate arithmetic into ordinary
multiset arithmetic. These are proof-side reindexings, not new counting oracles.
-/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem cycle_word_count (p : CycleInventory) (n : Nat) :
    (p.map PNat.val).toList.count n = (multisetNumericProfile p).multiplicity n := by
  rw [← Multiset.coe_count n (p.map PNat.val).toList, Multiset.coe_toList]
  by_cases positive : 0 < n
  · exact (Multiset.count_map_eq_count' PNat.val p Subtype.val_injective
      (⟨n, positive⟩ : ℕ+)).trans (multiset_numeric_count p ⟨n, positive⟩).symm
  · have absent : n ∉ p.map PNat.val := by
      intro member
      obtain ⟨a, _, same⟩ := Multiset.mem_map.mp member
      exact positive (same ▸ a.property)
    rw [Multiset.count_eq_zero_of_notMem absent]
    simp only [multisetNumericProfile, dite_eq_right positive]

/-- A weighted sum over a word equals the coordinate sum of its multiplicities. -/
theorem bounded_word_weight_sum (bound : Nat) (word : List Nat)
    (bounded : ∀ n, n ∈ word → n ≤ bound) (weight : Nat → Nat) :
    NatPrefixSum (bound + 1) (fun n => word.count n * weight n) = (word.map weight).sum := by
  induction word with
  | nil =>
    unfold NatPrefixSum
    simp only [List.count_nil, Nat.zero_mul, List.map_nil, List.sum_nil]
    exact sum_map_zero_weights _
  | cons head word ih =>
    let key : Fin (bound + 1) := ⟨head, Nat.lt_succ_of_le (bounded head List.mem_cons_self)⟩
    have rows (index : Fin (bound + 1)) :
        (head :: word).count index.val * weight index.val =
          word.count index.val * weight index.val + (if index = key then weight head else 0) := by
      by_cases same : index = key
      · subst index
        change (head :: word).count head * weight head =
          word.count head * weight head + (if key = key then weight head else 0)
        rw [List.count_cons_self, Nat.add_mul, Nat.one_mul, ite_eq_left rfl]
      · have different : head ≠ index.val := fun eq => same (Fin.ext eq.symm)
        simp only [List.count_cons_of_ne different, ite_eq_right same, Nat.add_zero]
    change ((finListing (bound + 1)).elements.map _).sum = _
    have previous := ih (fun n member => bounded n (List.mem_cons_of_mem head member))
    unfold NatPrefixSum at previous
    rw [congrArg List.sum (List.map_congr_left (fun index _ => rows index)),
      sum_map_add_weights, previous,
      sum_map_single_weight (finListing (bound + 1)).nodup key
        ((finListing (bound + 1)).complete key) (weight head)]
    exact Nat.add_comm _ _

/-- All finite weighted coordinate sums are ordinary sums over the actual cycles. -/
theorem cycle_inventory_weight_sum (p : CycleInventory) (weight : Nat → Nat) :
    NatPrefixSum (cycleInventoryMass p + 1)
      (fun n => (multisetNumericProfile p).multiplicity n * weight n) =
        (p.map fun n => weight n.val).sum := by
  have count := bounded_word_weight_sum (cycleInventoryMass p) (p.map PNat.val).toList (by
    intro n member
    exact Multiset.le_sum_of_mem (Multiset.mem_toList.mp member)) weight
  have same : ((p.map PNat.val).toList.map weight).sum = (p.map fun n => weight n.val).sum := by
    change (((p.map PNat.val).toList : Multiset Nat).map weight).sum = _
    rw [Multiset.coe_toList, Multiset.map_map]
    rfl
  simpa only [cycle_word_count] using count.trans same

/-- The old numeric cycle count is exactly multiset cardinality, including empty. -/
theorem multiset_numeric_cycle_count (p : CycleInventory) :
    numericCycleProfileCycleCount (multisetNumericProfile p) = p.card := by
  have ones : (p.map fun _ => (1 : Nat)).sum = p.card := by
    induction p using Multiset.induction_on with
    | empty => rfl
    | cons a p ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      exact (congrArg (fun total => 1 + total) ih).trans (Nat.add_comm 1 p.card)
  have count := cycle_inventory_weight_sum p (fun _ => 1)
  unfold numericCycleProfileCycleCount
  rw [multiset_numeric_mass]
  simpa only [Nat.mul_one, ones] using count

/-- The cross-edge exponent is the usual pairwise gcd sum, with no profile bounds. -/
theorem multiset_numeric_edge_orbits (p q : CycleInventory) :
    OrbitInventoryEdgeKernel (cycleInventoryMass p) (cycleInventoryMass q)
      (multisetNumericProfile p).multiplicity (multisetNumericProfile q).multiplicity =
        cycleEdgeOrbits p q := by
  unfold OrbitInventoryEdgeKernel cycleEdgeOrbits
  have inner (n : Nat) :
      NatPrefixSum (cycleInventoryMass q + 1) (fun k =>
        (multisetNumericProfile p).multiplicity n *
          ((multisetNumericProfile q).multiplicity k * Nat.gcd n k)) =
        (multisetNumericProfile p).multiplicity n * (q.map fun k => Nat.gcd n k.val).sum := by
    change ((finListing (cycleInventoryMass q + 1)).elements.map _).sum = _
    rw [sum_map_mul_left]
    exact congrArg ((multisetNumericProfile p).multiplicity n * ·)
      (cycle_inventory_weight_sum q (fun k => Nat.gcd n k))
  simp only [inner]
  exact cycle_inventory_weight_sum p (fun n => (q.map fun k => Nat.gcd n k.val).sum)

#print axioms multiset_numeric_cycle_count
#print axioms multiset_numeric_edge_orbits
end ReducibleFlow.Statement
