module
public import ProtectedPartitionRetainedRoots
public import PartitionRootAggregation
public import EmptyMassAssembly

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def protectedPartitionUnsignedBlockFactor (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) (a b : V) (block : Quotient partition) : Nat :=
  ((allowedProtectedPartitionRootListing vertices partition allowed a b block).elements.map
    (fun r => partitionRootFactor vertices partition mass allowed block r.val)).sum

theorem protected_block_first_factor (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) (a b : V)
    (different : Quotient.mk partition a ≠ Quotient.mk partition b) (retained : allowed a) :
    protectedPartitionUnsignedBlockFactor vertices partition mass allowed a b (Quotient.mk partition a) =
      partitionRootFactor vertices partition mass allowed (Quotient.mk partition a) ⟨a, rfl⟩ := by
  let point : AllowedProtectedPartitionRoot partition allowed a b (Quotient.mk partition a) :=
    ⟨⟨a, rfl⟩, retained, fun _ => rfl, fun same => False.elim (different same)⟩
  have unique : ∀ v : AllowedProtectedPartitionRoot partition allowed a b (Quotient.mk partition a), v = point := by
    intro v
    exact Subtype.ext (Subtype.ext (v.property.2.1 rfl))
  unfold protectedPartitionUnsignedBlockFactor
  rw [finite_listing_unique _ point unique]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rfl

theorem protected_block_second_factor (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) (a b : V)
    (different : Quotient.mk partition a ≠ Quotient.mk partition b) (retained : allowed b) :
    protectedPartitionUnsignedBlockFactor vertices partition mass allowed a b (Quotient.mk partition b) =
      partitionRootFactor vertices partition mass allowed (Quotient.mk partition b) ⟨b, rfl⟩ := by
  let point : AllowedProtectedPartitionRoot partition allowed a b (Quotient.mk partition b) :=
    ⟨⟨b, rfl⟩, retained, fun same => False.elim (different same.symm), fun _ => rfl⟩
  have unique : ∀ v : AllowedProtectedPartitionRoot partition allowed a b (Quotient.mk partition b), v = point := by
    intro v
    exact Subtype.ext (Subtype.ext (v.property.2.2 rfl))
  unfold protectedPartitionUnsignedBlockFactor
  rw [finite_listing_unique _ point unique]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rfl

theorem protected_block_first_unretained (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) (a b : V) (absent : ¬ allowed a) :
    protectedPartitionUnsignedBlockFactor vertices partition mass allowed a b (Quotient.mk partition a) = 0 := by
  unfold protectedPartitionUnsignedBlockFactor
  rw [finite_listing_empty
    (allowedProtectedPartitionRootListing vertices partition allowed a b (Quotient.mk partition a))
    (fun v => absent (v.property.2.1 rfl ▸ v.property.1))]
  rfl

theorem protected_block_second_unretained (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) (a b : V) (absent : ¬ allowed b) :
    protectedPartitionUnsignedBlockFactor vertices partition mass allowed a b (Quotient.mk partition b) = 0 := by
  unfold protectedPartitionUnsignedBlockFactor
  rw [finite_listing_empty
    (allowedProtectedPartitionRootListing vertices partition allowed a b (Quotient.mk partition b))
    (fun v => absent (v.property.2.2 rfl ▸ v.property.1))]
  rfl

theorem protected_block_conflicting_marks (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) (a b : V) (different : a ≠ b)
    (same : Quotient.mk partition a = Quotient.mk partition b) :
    protectedPartitionUnsignedBlockFactor vertices partition mass allowed a b (Quotient.mk partition a) = 0 := by
  unfold protectedPartitionUnsignedBlockFactor
  rw [finite_listing_empty _ (fun v => different ((v.property.2.1 rfl).symm.trans (v.property.2.2 same)))]
  rfl

def protectedOrdinaryRootLabels (partition : Setoid V) (allowed : V → Prop) (a b : V)
    (block : Quotient partition) (first : block ≠ Quotient.mk partition a) (second : block ≠ Quotient.mk partition b) :
    LabelIso (AllowedProtectedPartitionRoot partition allowed a b block)
      {v : PartitionBlock partition block // allowed v.val} where
  forward v := ⟨v.val, v.property.1⟩
  backward v := ⟨v.val, v.property, fun same => False.elim (first same), fun same => False.elim (second same)⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

theorem protected_block_ordinary_factor (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) (a b : V) (block : Quotient partition)
    (first : block ≠ Quotient.mk partition a) (second : block ≠ Quotient.mk partition b) :
    protectedPartitionUnsignedBlockFactor vertices partition mass allowed a b block =
      partitionUnsignedBlockFactor vertices partition mass allowed block := by
  have transported := weighted_sum_relabel
    (allowedProtectedPartitionRootListing vertices partition allowed a b block)
    (subtypeListing (partitionBlockListing vertices partition block) (fun v => allowed v.val))
    (protectedOrdinaryRootLabels partition allowed a b block first second)
    (fun r => partitionRootFactor vertices partition mass allowed block r.val)
    (fun r => partitionRootFactor vertices partition mass allowed block r.val) (fun _ => rfl)
  exact transported.trans (partition_root_factor_sum vertices partition mass allowed block)

/-- Summing the actual marked assignment mass over its retained roots
gives the product of fixed-root and ordinary-root block factors. -/
theorem protected_retained_partition_mass_root_sum (vertices : FiniteListing V) (base : V)
    (partition : Setoid V) (mass : V → Nat) (allowed : V → Prop) (a b : V) :
    ((protectedRetainedPartitionRootsListing vertices base partition allowed a b).elements.map
      (fun roots : ProtectedRetainedPartitionRoots partition allowed a b =>
      markedRetainedAssignmentClosedMassTerm vertices mass
        (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots.val.val⟩)).snd allowed
        (protectedPartitionFirst partition roots.val) (protectedPartitionSecond partition roots.val))).sum =
      (((quotientListing vertices partition).elements.map
        (protectedPartitionUnsignedBlockFactor vertices partition mass allowed a b)).prod) *
          protectedPartitionQuotientMass vertices partition mass allowed a b := by
  have terms := congrArg List.sum (List.map_congr_left
    (l := (protectedRetainedPartitionRootsListing vertices base partition allowed a b).elements)
    (fun roots _ => protected_assignment_closed_mass vertices partition mass allowed roots.val))
  have independent := protected_retained_root_sum_independent vertices base partition allowed a b
    (partitionRootFactor vertices partition mass allowed)
  exact terms.trans ((sum_map_mul_right_nat _ _ _).trans
    (congrArg (fun n => n * protectedPartitionQuotientMass vertices partition mass allowed a b) independent))

noncomputable def protectedPartitionAssignmentSieve (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) {a b : V} (roots : ProtectedPartitionRoots partition a b) : Int :=
  predecessorSieveSign vertices (fun v => v ≠ roots.val.val v) *
    ((rootRetainedSetListing vertices (fun v => v ≠ roots.val.val v)).elements.map (fun allowed =>
      AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed.val) *
        (markedRetainedAssignmentClosedMassTerm vertices mass
          (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots.val⟩)).snd allowed.val
          (protectedPartitionFirst partition roots) (protectedPartitionSecond partition roots) : Int))).sum

theorem protected_partition_assignment_sieve_aggregation (vertices : FiniteListing V) (base : V)
    (partition : Setoid V) (mass : V → Nat) (a b : V) :
    ((protectedPartitionRootsListing vertices base partition a b).elements.map
      (protectedPartitionAssignmentSieve vertices partition mass)).sum =
      partitionSieveSign vertices partition *
        ((predicateListing vertices.elements vertices.complete).elements.map (fun allowed =>
          AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
            (((((quotientListing vertices partition).elements.map
              (protectedPartitionUnsignedBlockFactor vertices partition mass allowed a b)).prod) *
                protectedPartitionQuotientMass vertices partition mass allowed a b : Nat) : Int))).sum := by
  let weight : ProtectedRootRetainedChoices partition a b → Int := fun choices =>
    AlternatingSign (vertices.elements.length - selectionSize vertices.elements choices.snd.val) *
      (markedRetainedAssignmentClosedMassTerm vertices mass
        (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, choices.fst.val⟩)).snd choices.snd.val
        (protectedPartitionFirst partition choices.fst) (protectedPartitionSecond partition choices.fst) : Int)
  have terms : ((protectedPartitionRootsListing vertices base partition a b).elements.map
      (protectedPartitionAssignmentSieve vertices partition mass)).sum =
      partitionSieveSign vertices partition *
        ((protectedPartitionRootsListing vertices base partition a b).elements.map (fun roots =>
          ((rootRetainedSetListing vertices (fun v => v ≠ roots.val.val v)).elements.map
            (fun allowed => weight ⟨roots, allowed⟩)).sum)).sum := by
    rw [← sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro roots _
    unfold protectedPartitionAssignmentSieve
    rw [chosen_partition_sieve_sign vertices partition roots.val]
  refine terms.trans ?_
  rw [protected_partition_retained_sum_swap vertices base partition a b weight]
  apply congrArg (fun n => partitionSieveSign vertices partition * n)
  apply congrArg List.sum
  apply List.map_congr_left
  intro allowed _
  change ((protectedRetainedPartitionRootsListing vertices base partition allowed a b).elements.map
    (fun roots : ProtectedRetainedPartitionRoots partition allowed a b =>
    AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
      (markedRetainedAssignmentClosedMassTerm vertices mass
        (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots.val.val⟩)).snd allowed
        (protectedPartitionFirst partition roots.val) (protectedPartitionSecond partition roots.val) : Int))).sum = _
  rw [sum_map_mul_left_integer, sum_map_nat_cast,
    protected_retained_partition_mass_root_sum vertices base partition mass allowed a b]

end ReducibleFlow.Formal

