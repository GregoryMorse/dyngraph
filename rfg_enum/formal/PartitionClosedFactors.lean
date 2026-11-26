module
public import PartitionBlockChoices

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def nestedSubtypeLabels (P Q : V → Prop) :
    LabelIso {v : {v : V // P v} // Q v.val} {v : V // Q v ∧ P v} where
  forward v := ⟨v.val.val, v.property, v.val.property⟩
  backward v := ⟨⟨v.val, v.property.2⟩, v.property.1⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

noncomputable def partitionRetainedCapacity (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) (block : Quotient partition) : Nat :=
  ((subtypeListing vertices (fun v => allowed v ∧ Quotient.mk partition v = block)).elements.map
    (fun v => 2 ^ mass v.val - 1)).sum

theorem chosen_assignment_retained_capacity (vertices : FiniteListing V) (partition : Setoid V)
    (roots : UnrootedPartitionRoots partition) (mass : V → Nat) (allowed : V → Prop)
    (r : ChosenPartitionRoot partition roots) :
    (((subtypeListing
      (assignmentBlockListing vertices
        (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)).snd r)
      (fun v => allowed v.val)).elements.map (fun v => 2 ^ mass v.val.val - 1)).sum) =
      partitionRetainedCapacity vertices partition mass allowed (Quotient.mk partition r.val) := by
  have nested := weighted_sum_relabel
    (subtypeListing (subtypeListing vertices (fun v => roots.val v = r.val)) (fun v => allowed v.val))
    (subtypeListing vertices (fun v => allowed v ∧ roots.val v = r.val))
    (nestedSubtypeLabels (fun v => roots.val v = r.val) allowed)
    (fun v => 2 ^ mass v.val.val - 1) (fun v => 2 ^ mass v.val - 1) (fun _ => rfl)
  have predicates : (fun v => allowed v ∧ roots.val v = r.val) =
      (fun v => allowed v ∧ Quotient.mk partition v = Quotient.mk partition r.val) := by
    funext v
    exact propext (and_congr Iff.rfl (chosen_root_fiber partition roots r v))
  change (((subtypeListing (subtypeListing vertices (fun v => roots.val v = r.val))
    (fun v => allowed v.val)).elements.map (fun v => 2 ^ mass v.val.val - 1)).sum) = _
  rw [nested, predicates]
  rfl

noncomputable def partitionRootFactor (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) (block : Quotient partition)
    (r : PartitionBlock partition block) : Nat :=
  if (partitionBlockListing vertices partition block).elements.length = 1 then 1 else
    (2 ^ mass r.val - 1) *
      partitionRetainedCapacity vertices partition mass allowed block ^
        ((partitionBlockListing vertices partition block).elements.length - 2) *
          2 ^ (partitionRetainedMass vertices partition mass allowed block - mass r.val)

theorem chosen_assignment_closed_factor (vertices : FiniteListing V) (partition : Setoid V)
    (roots : UnrootedPartitionRoots partition) (mass : V → Nat) (allowed : V → Prop)
    (r : ChosenPartitionRoot partition roots) :
    assignmentClosedTreeFactor vertices mass
      (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)).snd allowed r =
      partitionRootFactor vertices partition mass allowed (Quotient.mk partition r.val)
        ((chosenAssignmentBlockLabels partition roots r).forward (assignmentBlockRoot
          (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)).snd r)) := by
  unfold assignmentClosedTreeFactor partitionRootFactor
  rw [chosen_assignment_block_size vertices partition roots r,
    chosen_assignment_retained_capacity vertices partition roots mass allowed r,
    chosen_assignment_retained_mass vertices partition roots mass allowed r]
  rfl

theorem chosen_assignment_factor_product (vertices : FiniteListing V) (partition : Setoid V)
    (roots : UnrootedPartitionRoots partition) (mass : V → Nat) (allowed : V → Prop) :
    (((subtypeListing vertices (fun v => ¬ v ≠ roots.val v)).elements.map
      (assignmentClosedTreeFactor vertices mass
        (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)).snd allowed)).prod) =
      (((quotientListing vertices partition).elements.map (fun block =>
        partitionRootFactor vertices partition mass allowed block
          (rootsToBlockSystem partition roots block))).prod) := by
  apply weighted_product_relabel
    (subtypeListing vertices (fun v => ¬ v ≠ roots.val v))
    (quotientListing vertices partition) (chosenPartitionRootLabels partition roots)
  intro r
  have factor := chosen_assignment_closed_factor vertices partition roots mass allowed r
  have same :
      (chosenAssignmentBlockLabels partition roots r).forward (assignmentBlockRoot
        (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)).snd r) =
      rootsToBlockSystem partition roots (Quotient.mk partition r.val) := by
    apply Subtype.ext
    exact Classical.byContradiction r.property
  rw [same] at factor
  exact factor

theorem chosen_assignment_closed_mass (vertices : FiniteListing V) (partition : Setoid V)
    (roots : UnrootedPartitionRoots partition) (mass : V → Nat) (allowed : V → Prop) :
    retainedAssignmentClosedMassTerm vertices mass
      (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)).snd allowed =
      (((quotientListing vertices partition).elements.map (fun block =>
        partitionRootFactor vertices partition mass allowed block
          (rootsToBlockSystem partition roots block))).prod) *
            partitionQuotientMass vertices partition mass allowed := by
  exact (congrArg (fun n => n * assignmentQuotientMass vertices mass
      (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)).snd allowed)
    (chosen_assignment_factor_product vertices partition roots mass allowed)).trans
      (congrArg (fun n => (((quotientListing vertices partition).elements.map (fun block =>
        partitionRootFactor vertices partition mass allowed block
          (rootsToBlockSystem partition roots block))).prod) * n)
        (chosen_assignment_quotient_mass vertices partition roots mass allowed))

end ReducibleFlow.Formal

