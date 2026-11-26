module
public import UnrootedForestPartitions
public import RetainedAssignmentEvaluation

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev SetoidCode (V : Type u) := {relation : V → V → Prop // Equivalence relation}

def setoidToCode (partition : Setoid V) : SetoidCode V := ⟨partition.r, partition.iseqv⟩

def codeToSetoid (code : SetoidCode V) : Setoid V := ⟨code.val, code.property⟩

theorem setoid_code_setoid (partition : Setoid V) : codeToSetoid (setoidToCode partition) = partition := by
  cases partition
  rfl

noncomputable def unrootedPartitionListing (vertices : FiniteListing V) : FiniteListing (Setoid V) :=
  let codes : FiniteListing (SetoidCode V) :=
    subtypeListing (relationListing vertices.elements vertices.complete) _
  listingFromCover (codes.elements.map codeToSetoid) (fun partition =>
    List.mem_map.mpr ⟨setoidToCode partition, codes.complete _, setoid_code_setoid partition⟩)

noncomputable def unrootedPartitionRootsListing (vertices : FiniteListing V) (base : V)
    (partition : Setoid V) : FiniteListing (UnrootedPartitionRoots partition) :=
  subtypeListing (functionListing vertices vertices base) _

noncomputable def unrootedRootedChoicesListing (vertices : FiniteListing V) (base : V) :
    FiniteListing (UnrootedRootedChoices V) :=
  sigmaListing (unrootedPartitionListing vertices) (unrootedPartitionRootsListing vertices base)

noncomputable def globalRootAssignmentListing (vertices : FiniteListing V) (base : V) (selected : V → Prop) :
    FiniteListing (RootAssignment V selected) :=
  let codes : FiniteListing (RootAssignmentCode V selected) :=
    subtypeListing (functionListing vertices vertices base) _
  listingFromCover (codes.elements.map codeToAssignment) (fun assignment =>
    List.mem_map.mpr ⟨assignmentToCode assignment, codes.complete _, assignment_code_assignment assignment⟩)

noncomputable def allRootAssignmentListing (vertices : FiniteListing V) (base : V) :
    FiniteListing (AllRootAssignments V) :=
  sigmaListing (predicateListing vertices.elements vertices.complete) (globalRootAssignmentListing vertices base)

def allAssignmentsUnrootedLabels (V : Type u) :
    LabelIso (AllRootAssignments V) (UnrootedRootedChoices V) :=
  (allAssignmentPartitionLabels V).trans (unrootedRootedMapLabels V)

/-- Reindex all selected sets and their rooted assignments into actual
unordered set partitions and a choice of one root per block. -/
theorem all_assignment_unrooted_sum (vertices : FiniteListing V) (base : V)
    (weight : AllRootAssignments V → Int) :
    ((predicateListing vertices.elements vertices.complete).elements.map (fun selected =>
      ((globalRootAssignmentListing vertices base selected).elements.map (fun assignment =>
        weight ⟨selected, assignment⟩)).sum)).sum =
      ((unrootedPartitionListing vertices).elements.map (fun partition =>
        ((unrootedPartitionRootsListing vertices base partition).elements.map (fun roots =>
          weight (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)))).sum)).sum := by
  have source := weighted_sigma_sum_integer (predicateListing vertices.elements vertices.complete)
    (globalRootAssignmentListing vertices base) weight
  have target := weighted_sigma_sum_integer (unrootedPartitionListing vertices)
    (unrootedPartitionRootsListing vertices base) (fun choices : UnrootedRootedChoices V =>
      weight (partitionMapAssignment (partitionChoicesRootedMap choices)))
  have transported := weighted_sum_relabel_integer (allRootAssignmentListing vertices base)
    (unrootedRootedChoicesListing vertices base) (allAssignmentsUnrootedLabels V) weight
    (fun choices => weight (partitionMapAssignment (partitionChoicesRootedMap choices)))
    (fun choices => congrArg weight ((allAssignmentsUnrootedLabels V).left_inverse choices).symm)
  exact source.symm.trans (transported.trans target)

abbrev RootedMapRoot (partition : RootedPartitionMap V) := {r : V // partition.owner r = r}

def rootedMapQuotientRoot (partition : RootedPartitionMap V) :
    Quotient (rootedMapSetoid partition) → RootedMapRoot partition :=
  Quotient.lift (fun v => ⟨partition.owner v, partition.idempotent v⟩)
    (fun _ _ same => Subtype.ext same)

def rootedMapRootLabels (partition : RootedPartitionMap V) :
    LabelIso (RootedMapRoot partition) (Quotient (rootedMapSetoid partition)) where
  forward := fun root => Quotient.mk _ root.val
  backward := rootedMapQuotientRoot partition
  left_inverse := fun root => Subtype.ext root.property
  right_inverse := fun block => by
    induction block using Quotient.inductionOn with
    | h v => exact Quotient.sound (partition.idempotent v)

theorem rooted_map_block_count (vertices : FiniteListing V) (partition : RootedPartitionMap V) :
    (quotientListing vertices (rootedMapSetoid partition)).elements.length =
      (subtypeListing vertices (fun v => partition.owner v = v)).elements.length :=
  (bijection_listing_length (subtypeListing vertices (fun v => partition.owner v = v))
    (quotientListing vertices (rootedMapSetoid partition)) (rootedMapRootLabels partition).forward
    (rootedMapRootLabels partition).backward (rootedMapRootLabels partition).left_inverse
    (rootedMapRootLabels partition).right_inverse).symm

theorem rooted_map_proper_partition (vertices : FiniteListing V) (partition : RootedPartitionMap V)
    (nontrivial : ∃ v, partition.owner v ≠ v) :
    (quotientListing vertices (rootedMapSetoid partition)).elements.length < vertices.elements.length := by
  rw [rooted_map_block_count]
  have bound := forest_quotient_fewer_vertices vertices (fun v => partition.owner v ≠ v) nontrivial
  have predicateEq : (fun v => ¬ partition.owner v ≠ v) = (fun v => partition.owner v = v) := by
    funext v
    apply propext
    exact ⟨Classical.byContradiction, fun same different => different same⟩
  rw [predicateEq] at bound
  exact bound

theorem assignment_has_root (base : V) {selected : V → Prop} (assignment : RootAssignment V selected) :
    ∃ root, ¬ selected root := ⟨assignment.owner base, assignment.root base⟩

/-- The global listing does not change a fixed proper selected-set sum:
it removes only the need to supply a different default vertex per row. -/
theorem global_assignment_listing_sum (vertices : FiniteListing V) (base : V) (selected : V → Prop)
    (proper : ∃ root, ¬ selected root) (weight : RootAssignment V selected → Int) :
    ((globalRootAssignmentListing vertices base selected).elements.map weight).sum =
      ((rootAssignmentListing vertices selected proper).elements.map weight).sum :=
  weighted_sum_relabel_integer _ _ ⟨id, id, fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => rfl)

end ReducibleFlow.Formal

