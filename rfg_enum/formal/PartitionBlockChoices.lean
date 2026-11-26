module
public import CanonicalPartitionMass

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

abbrev PartitionBlock (partition : Setoid V) (block : Quotient partition) :=
  {v : V // Quotient.mk partition v = block}

abbrev PartitionRootSystem (partition : Setoid V) :=
  ∀ block : Quotient partition, PartitionBlock partition block

def rootsToBlockSystem (partition : Setoid V) (roots : UnrootedPartitionRoots partition) :
    PartitionRootSystem partition := fun block =>
  ⟨(chosenRootOfBlock partition roots block).val,
    (chosenPartitionRootLabels partition roots).right_inverse block⟩

def blockSystemToRoots (partition : Setoid V) (system : PartitionRootSystem partition) :
    UnrootedPartitionRoots partition :=
  ⟨fun v => (system (Quotient.mk partition v)).val,
    fun v => Quotient.exact (system (Quotient.mk partition v)).property,
    fun _a _b same => congrArg (fun block => (system block).val) (Quotient.sound same)⟩

theorem block_system_roots_inverse (partition : Setoid V) (roots : UnrootedPartitionRoots partition) :
    blockSystemToRoots partition (rootsToBlockSystem partition roots) = roots := by
  apply Subtype.ext
  rfl

theorem roots_block_system_inverse (partition : Setoid V) (system : PartitionRootSystem partition) :
    rootsToBlockSystem partition (blockSystemToRoots partition system) = system := by
  funext block
  induction block using Quotient.inductionOn with
  | h v => exact Subtype.ext rfl

def partitionRootSystemLabels (partition : Setoid V) :
    LabelIso (UnrootedPartitionRoots partition) (PartitionRootSystem partition) :=
  ⟨rootsToBlockSystem partition, blockSystemToRoots partition,
    block_system_roots_inverse partition, roots_block_system_inverse partition⟩

noncomputable def partitionBlockListing (vertices : FiniteListing V) (partition : Setoid V)
    (block : Quotient partition) : FiniteListing (PartitionBlock partition block) :=
  subtypeListing vertices _

noncomputable def partitionRootSystemListing (vertices : FiniteListing V) (partition : Setoid V) :
    FiniteListing (PartitionRootSystem partition) :=
  generalPiListing (quotientListing vertices partition) (partitionBlockListing vertices partition)

/-- Selecting a root in each actual block is a product family, not a
free assignment of roots with extra global constraints. -/
theorem unrooted_root_sum_independent (vertices : FiniteListing V) (base : V)
    (partition : Setoid V) (weight : ∀ block, PartitionBlock partition block → Nat) :
    ((unrootedPartitionRootsListing vertices base partition).elements.map (fun roots =>
      ((quotientListing vertices partition).elements.map (fun block =>
        weight block (rootsToBlockSystem partition roots block))).prod)).sum =
      ((quotientListing vertices partition).elements.map (fun block =>
        ((partitionBlockListing vertices partition block).elements.map (weight block)).sum)).prod := by
  have transported := weighted_sum_relabel
    (unrootedPartitionRootsListing vertices base partition) (partitionRootSystemListing vertices partition)
    (partitionRootSystemLabels partition)
    (fun roots => ((quotientListing vertices partition).elements.map (fun block =>
      weight block (rootsToBlockSystem partition roots block))).prod)
    (fun system => ((quotientListing vertices partition).elements.map (fun block =>
      weight block (system block))).prod) (fun _ => rfl)
  exact transported.trans (weighted_pi_sum_general (quotientListing vertices partition)
    (partitionBlockListing vertices partition) weight)

def chosenAssignmentBlockLabels (partition : Setoid V) (roots : UnrootedPartitionRoots partition)
    (r : ChosenPartitionRoot partition roots) :
    LabelIso
      (AssignmentBlock (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)).snd r)
      (PartitionBlock partition (Quotient.mk partition r.val)) where
  forward v := ⟨v.val, (chosen_root_fiber partition roots r v.val).mp v.property⟩
  backward v := ⟨v.val, (chosen_root_fiber partition roots r v.val).mpr v.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

theorem chosen_assignment_block_size (vertices : FiniteListing V) (partition : Setoid V)
    (roots : UnrootedPartitionRoots partition) (r : ChosenPartitionRoot partition roots) :
    (assignmentBlockListing vertices
      (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)).snd r).elements.length =
      (partitionBlockListing vertices partition (Quotient.mk partition r.val)).elements.length :=
  bijection_listing_length _ _ (chosenAssignmentBlockLabels partition roots r).forward
    (chosenAssignmentBlockLabels partition roots r).backward
    (chosenAssignmentBlockLabels partition roots r).left_inverse
    (chosenAssignmentBlockLabels partition roots r).right_inverse

end ReducibleFlow.Formal

