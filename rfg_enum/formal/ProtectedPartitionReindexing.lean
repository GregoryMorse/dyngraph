module
public import ProtectedPartitionMass
public import AnchoredSubsetCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem assignment_unselected_iff_fixed (data : AllRootAssignments V) (v : V) :
    ¬ data.fst v ↔ data.snd.owner v = v := by
  constructor
  · exact data.snd.fixed v
  · intro same selected
    exact data.snd.root v (Eq.mp (congrArg data.fst same.symm) selected)

abbrev ProtectedAssignments (V : Type u) (a b : V) :=
  {data : AllRootAssignments V // ¬ data.fst a ∧ ¬ data.fst b}

abbrev ProtectedRootedChoices (V : Type u) (a b : V) :=
  {data : UnrootedRootedChoices V // data.snd.val a = a ∧ data.snd.val b = b}

def protectedAssignmentPartitionLabels (a b : V) :
    LabelIso (ProtectedAssignments V a b) (ProtectedRootedChoices V a b) :=
  restrictedLabelIso (allAssignmentsUnrootedLabels V)
    (fun data => ¬ data.fst a ∧ ¬ data.fst b)
    (fun data => data.snd.val a = a ∧ data.snd.val b = b) (fun data => by
      change (¬ data.fst a ∧ ¬ data.fst b) ↔ (data.snd.owner a = a ∧ data.snd.owner b = b)
      exact and_congr (assignment_unselected_iff_fixed data a) (assignment_unselected_iff_fixed data b))

abbrev ProtectedPartitionChoices (V : Type u) (a b : V) :=
  Σ partition : Setoid V, ProtectedPartitionRoots partition a b

def protectedPartitionFiberLabels (a b : V) :
    LabelIso (ProtectedRootedChoices V a b) (ProtectedPartitionChoices V a b) where
  forward := fun data => ⟨data.val.fst, ⟨data.val.snd, data.property⟩⟩
  backward := fun data => ⟨⟨data.fst, data.snd.val⟩, data.snd.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

def protectedAllPartitionLabels (a b : V) :
    LabelIso (ProtectedAssignments V a b) (ProtectedPartitionChoices V a b) :=
  (protectedAssignmentPartitionLabels a b).trans (protectedPartitionFiberLabels a b)

noncomputable def protectedAssignmentsListing (vertices : FiniteListing V) (a b : V) :
    FiniteListing (ProtectedAssignments V a b) :=
  subtypeListing (allRootAssignmentListing vertices a) _

noncomputable def protectedPartitionRootsListing (vertices : FiniteListing V) (base : V)
    (partition : Setoid V) (a b : V) : FiniteListing (ProtectedPartitionRoots partition a b) :=
  subtypeListing (unrootedPartitionRootsListing vertices base partition) _

noncomputable def protectedPartitionChoicesListing (vertices : FiniteListing V) (a b : V) :
    FiniteListing (ProtectedPartitionChoices V a b) :=
  sigmaListing (unrootedPartitionListing vertices) (fun partition =>
    protectedPartitionRootsListing vertices a partition a b)

theorem protected_assignment_partition_sum (vertices : FiniteListing V) (a b : V)
    (weight : ProtectedAssignments V a b → Int) :
    ((protectedAssignmentsListing vertices a b).elements.map weight).sum =
      ((unrootedPartitionListing vertices).elements.map (fun partition =>
        ((protectedPartitionRootsListing vertices a partition a b).elements.map (fun roots =>
          weight ((protectedAllPartitionLabels a b).backward ⟨partition, roots⟩))).sum)).sum := by
  have transported := weighted_sum_relabel_integer (protectedAssignmentsListing vertices a b)
    (protectedPartitionChoicesListing vertices a b) (protectedAllPartitionLabels a b)
    weight (fun data => weight ((protectedAllPartitionLabels a b).backward data))
    (fun data => congrArg weight ((protectedAllPartitionLabels a b).left_inverse data).symm)
  exact transported.trans (weighted_sigma_sum_integer _ _ _)

theorem protected_reindexed_first_root (a b : V) (data : ProtectedPartitionChoices V a b) :
    ¬ ((protectedAllPartitionLabels a b).backward data).val.fst a :=
  ((protectedAllPartitionLabels a b).backward data).property.1

theorem protected_reindexed_second_root (a b : V) (data : ProtectedPartitionChoices V a b) :
    ¬ ((protectedAllPartitionLabels a b).backward data).val.fst b :=
  ((protectedAllPartitionLabels a b).backward data).property.2

theorem protected_reindexed_distinct_blocks {a b : V} (different : a ≠ b)
    (data : ProtectedPartitionChoices V a b) :
    Quotient.mk data.fst a ≠ Quotient.mk data.fst b :=
  protected_partition_marks_distinct data.fst different data.snd

end ReducibleFlow.Formal

