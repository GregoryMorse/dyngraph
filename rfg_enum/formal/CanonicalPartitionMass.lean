module
public import UnrootedPartitionListings
public import MassGraphRelabeling

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

abbrev ChosenPartitionRoot (partition : Setoid V) (roots : UnrootedPartitionRoots partition) :=
  {r : V // ¬ r ≠ roots.val r}

def chosenRootOfBlock (partition : Setoid V) (roots : UnrootedPartitionRoots partition) :
    Quotient partition → ChosenPartitionRoot partition roots :=
  Quotient.lift (fun v => ⟨roots.val v, fun different =>
    different (roots.property.2 (roots.val v) v (roots.property.1 v)).symm⟩)
    (fun a b same => Subtype.ext (roots.property.2 a b same))

def chosenPartitionRootLabels (partition : Setoid V) (roots : UnrootedPartitionRoots partition) :
    LabelIso (ChosenPartitionRoot partition roots) (Quotient partition) where
  forward r := Quotient.mk partition r.val
  backward := chosenRootOfBlock partition roots
  left_inverse r := Subtype.ext (Classical.byContradiction r.property).symm
  right_inverse block := by
    induction block using Quotient.inductionOn with
    | h v => exact Quotient.sound (roots.property.1 v)

theorem chosen_root_fiber (partition : Setoid V) (roots : UnrootedPartitionRoots partition)
    (r : ChosenPartitionRoot partition roots) (v : V) :
    roots.val v = r.val ↔ Quotient.mk partition v = Quotient.mk partition r.val := by
  have fixed : roots.val r.val = r.val := (Classical.byContradiction r.property).symm
  constructor
  · intro same
    apply Quotient.sound
    exact (unrooted_chosen_roots_same_class partition roots v r.val).mp (same.trans fixed.symm)
  · intro same
    exact (roots.property.2 v r.val (Quotient.exact same)).trans fixed

noncomputable def partitionRetainedMass (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) (block : Quotient partition) : Nat :=
  ((subtypeListing vertices (fun v => allowed v ∧ Quotient.mk partition v = block)).elements.map
    (fun v => mass v.val)).sum

noncomputable def partitionQuotientMass (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) : Nat :=
  unpointedHeaderMass (quotientListing vertices partition)
    (fun block => 2 ^ partitionRetainedMass vertices partition mass allowed block - 1)

theorem chosen_assignment_retained_mass (vertices : FiniteListing V) (partition : Setoid V)
    (roots : UnrootedPartitionRoots partition) (mass : V → Nat) (allowed : V → Prop)
    (r : ChosenPartitionRoot partition roots) :
    assignmentRetainedMass vertices mass
      (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)).snd allowed r =
      partitionRetainedMass vertices partition mass allowed (Quotient.mk partition r.val) := by
  have predicates : (fun v => allowed v ∧ roots.val v = r.val) =
      (fun v => allowed v ∧ Quotient.mk partition v = Quotient.mk partition r.val) := by
    funext v
    exact propext (and_congr Iff.rfl (chosen_root_fiber partition roots r v))
  change ((subtypeListing vertices (fun v => allowed v ∧ roots.val v = r.val)).elements.map
    (fun v => mass v.val)).sum = _
  rw [predicates]
  rfl

/-- The recursive graph mass is on the unordered blocks themselves.
It does not depend on which vertex was chosen to name each block. -/
theorem chosen_assignment_quotient_mass (vertices : FiniteListing V) (partition : Setoid V)
    (roots : UnrootedPartitionRoots partition) (mass : V → Nat) (allowed : V → Prop) :
    assignmentQuotientMass vertices mass
      (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)).snd allowed =
      partitionQuotientMass vertices partition mass allowed := by
  apply integer_mass_state_relabel
    (subtypeListing vertices (fun v => ¬ v ≠ roots.val v))
    (quotientListing vertices partition) (chosenPartitionRootLabels partition roots)
  intro r
  exact chosen_assignment_retained_mass vertices partition roots mass allowed r

theorem chosen_partition_root_count (vertices : FiniteListing V) (partition : Setoid V)
    (roots : UnrootedPartitionRoots partition) :
    (subtypeListing vertices (fun v => ¬ v ≠ roots.val v)).elements.length =
      (quotientListing vertices partition).elements.length :=
  bijection_listing_length _ _ (chosenPartitionRootLabels partition roots).forward
    (chosenPartitionRootLabels partition roots).backward
    (chosenPartitionRootLabels partition roots).left_inverse
    (chosenPartitionRootLabels partition roots).right_inverse

theorem chosen_partition_selection_size (vertices : FiniteListing V) (partition : Setoid V)
    (roots : UnrootedPartitionRoots partition) :
    selectionSize vertices.elements (fun v => v ≠ roots.val v) =
      vertices.elements.length - (quotientListing vertices partition).elements.length := by
  have counts := forest_root_count_split vertices (fun v => v ≠ roots.val v)
  rw [chosen_partition_root_count vertices partition roots,
    selection_size_listing vertices (fun v => v ≠ roots.val v)] at counts
  omega

end ReducibleFlow.Formal

