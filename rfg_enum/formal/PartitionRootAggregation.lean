module
public import PartitionRetainedRoots
public import HamiltonianFactorial

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def partitionSieveSign (vertices : FiniteListing V) (partition : Setoid V) : Int :=
  if (quotientListing vertices partition).elements.length = vertices.elements.length then 0 else
    AlternatingSign (vertices.elements.length - (quotientListing vertices partition).elements.length + 1)

theorem chosen_partition_sieve_sign (vertices : FiniteListing V) (partition : Setoid V)
    (roots : UnrootedPartitionRoots partition) :
    predecessorSieveSign vertices (fun v => v ≠ roots.val v) = partitionSieveSign vertices partition := by
  have counts := forest_root_count_split vertices (fun v => v ≠ roots.val v)
  rw [chosen_partition_root_count vertices partition roots,
    selection_size_listing vertices (fun v => v ≠ roots.val v)] at counts
  unfold predecessorSieveSign partitionSieveSign
  rw [chosen_partition_selection_size vertices partition roots]
  have zero : vertices.elements.length - (quotientListing vertices partition).elements.length = 0 ↔
      (quotientListing vertices partition).elements.length = vertices.elements.length := by omega
  by_cases full : (quotientListing vertices partition).elements.length = vertices.elements.length
  · rw [if_pos (zero.mpr full), if_pos full]
  · rw [if_neg (fun same => full (zero.mp same)), if_neg full]

noncomputable def partitionUnsignedBlockFactor (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) (block : Quotient partition) : Nat :=
  if (partitionBlockListing vertices partition block).elements.length = 1 then
    (subtypeListing (partitionBlockListing vertices partition block) (fun v => allowed v.val)).elements.length
  else partitionRetainedCapacity vertices partition mass allowed block ^
      ((partitionBlockListing vertices partition block).elements.length - 2) *
    ((subtypeListing (partitionBlockListing vertices partition block) (fun v => allowed v.val)).elements.map
      (fun r => (2 ^ mass r.val.val - 1) *
        2 ^ (partitionRetainedMass vertices partition mass allowed block - mass r.val.val))).sum

theorem partition_root_factor_sum (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) (block : Quotient partition) :
    ((subtypeListing (partitionBlockListing vertices partition block) (fun v => allowed v.val)).elements.map
      (fun r => partitionRootFactor vertices partition mass allowed block r.val)).sum =
      partitionUnsignedBlockFactor vertices partition mass allowed block := by
  unfold partitionRootFactor partitionUnsignedBlockFactor
  by_cases single : (partitionBlockListing vertices partition block).elements.length = 1
  · simp only [if_pos single]
    simpa only [Nat.mul_one] using sum_map_constant
      (subtypeListing (partitionBlockListing vertices partition block) (fun v => allowed v.val)).elements 1
  · simp only [if_neg single]
    have rearrange : ∀ r : {v : PartitionBlock partition block // allowed v.val},
        (2 ^ mass r.val.val - 1) *
          partitionRetainedCapacity vertices partition mass allowed block ^
            ((partitionBlockListing vertices partition block).elements.length - 2) *
          2 ^ (partitionRetainedMass vertices partition mass allowed block - mass r.val.val) =
        partitionRetainedCapacity vertices partition mass allowed block ^
            ((partitionBlockListing vertices partition block).elements.length - 2) *
          ((2 ^ mass r.val.val - 1) *
            2 ^ (partitionRetainedMass vertices partition mass allowed block - mass r.val.val)) := by
      intro r
      rw [Nat.mul_assoc, Nat.mul_left_comm]
    rw [show ((subtypeListing (partitionBlockListing vertices partition block) (fun v => allowed v.val)).elements.map
        (fun r => (2 ^ mass r.val.val - 1) *
          partitionRetainedCapacity vertices partition mass allowed block ^
            ((partitionBlockListing vertices partition block).elements.length - 2) *
          2 ^ (partitionRetainedMass vertices partition mass allowed block - mass r.val.val))).sum =
      ((subtypeListing (partitionBlockListing vertices partition block) (fun v => allowed v.val)).elements.map
        (fun r => partitionRetainedCapacity vertices partition mass allowed block ^
            ((partitionBlockListing vertices partition block).elements.length - 2) *
          ((2 ^ mass r.val.val - 1) *
            2 ^ (partitionRetainedMass vertices partition mass allowed block - mass r.val.val)))).sum
        from congrArg List.sum (List.map_congr_left (fun r _ => rearrange r))]
    exact sum_map_mul_left_nat _ _ _

theorem retained_partition_mass_root_sum (vertices : FiniteListing V) (base : V)
    (partition : Setoid V) (mass : V → Nat) (allowed : V → Prop) :
    ((retainedPartitionRootsListing vertices base partition allowed).elements.map (fun roots =>
      retainedAssignmentClosedMassTerm vertices mass
        (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots.val⟩)).snd allowed)).sum =
      (((quotientListing vertices partition).elements.map
        (partitionUnsignedBlockFactor vertices partition mass allowed)).prod) *
          partitionQuotientMass vertices partition mass allowed := by
  have terms := congrArg List.sum (List.map_congr_left
    (l := (retainedPartitionRootsListing vertices base partition allowed).elements)
    (fun roots _ => chosen_assignment_closed_mass vertices partition roots.val mass allowed))
  have independent := retained_root_sum_independent vertices base partition allowed
    (partitionRootFactor vertices partition mass allowed)
  have blocks := congrArg List.prod (List.map_congr_left
    (l := (quotientListing vertices partition).elements)
    (fun block _ => partition_root_factor_sum vertices partition mass allowed block))
  exact terms.trans ((sum_map_mul_right_nat _ _ _).trans
    (congrArg (fun n => n * partitionQuotientMass vertices partition mass allowed)
      (independent.trans blocks)))

theorem partition_assignment_sieve_aggregation (vertices : FiniteListing V) (base : V)
    (partition : Setoid V) (mass : V → Nat) :
    ((unrootedPartitionRootsListing vertices base partition).elements.map (fun roots =>
      assignmentSieveTerm vertices mass
        (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)))).sum =
      partitionSieveSign vertices partition *
        ((predicateListing vertices.elements vertices.complete).elements.map (fun allowed =>
          AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
            (((((quotientListing vertices partition).elements.map
              (partitionUnsignedBlockFactor vertices partition mass allowed)).prod) *
                partitionQuotientMass vertices partition mass allowed : Nat) : Int))).sum := by
  let weight : RootRetainedPartitionChoices partition → Int := fun choices =>
    AlternatingSign (vertices.elements.length - selectionSize vertices.elements choices.snd.val) *
      (retainedAssignmentClosedMassTerm vertices mass
        (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, choices.fst⟩)).snd choices.snd.val : Int)
  have terms : ((unrootedPartitionRootsListing vertices base partition).elements.map (fun roots =>
      assignmentSieveTerm vertices mass
        (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)))).sum =
      partitionSieveSign vertices partition *
        ((unrootedPartitionRootsListing vertices base partition).elements.map (fun roots =>
          ((rootRetainedSetListing vertices (fun v => v ≠ roots.val v)).elements.map
            (fun allowed => weight ⟨roots, allowed⟩)).sum)).sum := by
    rw [← sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro roots _
    unfold assignmentSieveTerm
    change predecessorSieveSign vertices (fun v => v ≠ roots.val v) * _ = _
    rw [chosen_partition_sieve_sign vertices partition roots]
    rfl
  refine terms.trans ?_
  rw [partition_retained_sum_swap vertices base partition weight]
  apply congrArg (fun n => partitionSieveSign vertices partition * n)
  apply congrArg List.sum
  apply List.map_congr_left
  intro allowed _
  change ((retainedPartitionRootsListing vertices base partition allowed).elements.map (fun roots =>
    AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
      (retainedAssignmentClosedMassTerm vertices mass
        (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots.val⟩)).snd allowed : Int))).sum = _
  rw [sum_map_mul_left_integer, sum_map_nat_cast,
    retained_partition_mass_root_sum vertices base partition mass allowed]

/-- Cycle mass plus an unordered-partition recurrence in which every
root choice has been summed explicitly. Only grouping retained sets
by their block masses remains before the K_B formulation. -/
theorem unpointed_mass_unsigned_block_expansion (vertices : FiniteListing V)
    (base : V) (mass : V → Nat) (size : 2 ≤ vertices.elements.length) :
    (unpointedHeaderMass vertices (fun v => 2 ^ mass v - 1) : Int) =
      AlternatingSign (vertices.elements.length + 1) *
        ((Factorial (vertices.elements.length - 1) *
          (vertices.elements.map (fun v => 2 ^ mass v - 1)).prod : Nat) : Int) +
      ((unrootedPartitionListing vertices).elements.map (fun partition =>
        partitionSieveSign vertices partition *
          ((predicateListing vertices.elements vertices.complete).elements.map (fun allowed =>
            AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
              (((((quotientListing vertices partition).elements.map
                (partitionUnsignedBlockFactor vertices partition mass allowed)).prod) *
                  partitionQuotientMass vertices partition mass allowed : Nat) : Int))).sum)).sum := by
  rw [unpointed_mass_factorial_partition_expansion vertices base mass size]
  exact congrArg (fun n => AlternatingSign (vertices.elements.length + 1) *
      ((Factorial (vertices.elements.length - 1) *
        (vertices.elements.map (fun v => 2 ^ mass v - 1)).prod : Nat) : Int) + n)
    (congrArg List.sum (List.map_congr_left (fun partition _ =>
      partition_assignment_sieve_aggregation vertices base partition mass)))

end ReducibleFlow.Formal

