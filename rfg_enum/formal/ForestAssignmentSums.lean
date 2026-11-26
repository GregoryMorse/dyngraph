module
public import RootedForestAssignments
public import WeightedTagBits

@[expose] public section

namespace ReducibleFlow.Formal

open Classical

universe u
variable {V : Type u}

abbrev RootAssignmentCode (V : Type u) (selected : V → Prop) :=
  {owner : V → V // (∀ v, ¬ selected (owner v)) ∧ (∀ v, ¬ selected v → owner v = v)}

def assignmentToCode {selected : V → Prop} (assignment : RootAssignment V selected) :
    RootAssignmentCode V selected := ⟨assignment.owner, assignment.root, assignment.fixed⟩

def codeToAssignment {selected : V → Prop} (code : RootAssignmentCode V selected) :
    RootAssignment V selected := ⟨code.val, code.property.1, code.property.2⟩

theorem assignment_code_assignment {selected : V → Prop} (assignment : RootAssignment V selected) :
    codeToAssignment (assignmentToCode assignment) = assignment := by cases assignment; rfl

noncomputable def rootAssignmentListing (vertices : FiniteListing V) (selected : V → Prop)
    (proper : ∃ root, ¬ selected root) : FiniteListing (RootAssignment V selected) :=
  let codes : FiniteListing (RootAssignmentCode V selected) :=
    subtypeListing (functionListing vertices vertices (Classical.choose proper)) _
  listingFromCover (codes.elements.map codeToAssignment) (fun assignment =>
    List.mem_map.mpr ⟨assignmentToCode assignment, codes.complete _, assignment_code_assignment assignment⟩)

noncomputable def assignmentBlockListing (vertices : FiniteListing V) {selected : V → Prop}
    (assignment : RootAssignment V selected) (r : AssignmentRoot V selected) :
    FiniteListing (AssignmentBlock assignment r) := subtypeListing vertices _

noncomputable def assignmentTreesListing (vertices : FiniteListing V) {selected : V → Prop}
    (assignment : RootAssignment V selected) : FiniteListing (AssignmentTrees assignment) :=
  generalPiListing (subtypeListing vertices (fun v => ¬ selected v))
    (fun r => rootedParentTreeListing (assignmentBlockListing vertices assignment r)
      (assignmentBlockRoot assignment r))

noncomputable def rootedForestChoicesListing (vertices : FiniteListing V) (selected : V → Prop)
    (proper : ∃ root, ¬ selected root) : FiniteListing (RootedForestChoices V selected) :=
  sigmaListing (rootAssignmentListing vertices selected proper) (assignmentTreesListing vertices)

def assignmentTagBlockLabels {selected : V → Prop} (assignment : RootAssignment V selected)
    (r : AssignmentRoot V selected) :
    LabelIso (TagFiber (assignmentVertexRoot assignment) r) (AssignmentBlock assignment r) where
  forward := fun v => ⟨v.val, congrArg Subtype.val v.property⟩
  backward := fun v => ⟨v.val, Subtype.ext v.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem assignment_tree_block_weight (vertices : FiniteListing V) (capacity : V → Nat)
    {selected : V → Prop} (assignment : RootAssignment V selected) (trees : AssignmentTrees assignment)
    (r : AssignmentRoot V selected) :
    treeParentWeight (assignmentBlockListing vertices assignment r) (fun v => capacity v.val) (trees r) =
      ((assignmentBlockListing vertices assignment r).elements.map (fun v =>
        if selected v.val then capacity (assignmentParent assignment trees v.val) else 1)).prod := by
  classical
  unfold treeParentWeight
  rw [weighted_subtype_product (assignmentBlockListing vertices assignment r)
    (fun v => v ≠ assignmentBlockRoot assignment r) (fun v => capacity ((trees r).parent v).val)]
  apply congrArg List.prod
  apply List.map_congr_left
  intro v _
  by_cases chosen : selected v.val
  · have different := (assignment_block_selected assignment r v).mp chosen
    simp only [if_pos chosen, if_pos different, assignment_parent_in_block]
  · have same : ¬ v ≠ assignmentBlockRoot assignment r :=
      fun different => chosen ((assignment_block_selected assignment r v).mpr different)
    simp only [if_neg chosen, if_neg same]

theorem assignment_forest_parent_weight (vertices : FiniteListing V) (capacity : V → Nat)
    {selected : V → Prop} (assignment : RootAssignment V selected) (trees : AssignmentTrees assignment) :
    forcedParentWeight vertices capacity (assignmentForest assignment trees) =
      ((subtypeListing vertices (fun v => ¬ selected v)).elements.map (fun r =>
        treeParentWeight (assignmentBlockListing vertices assignment r) (fun v => capacity v.val) (trees r))).prod := by
  classical
  unfold forcedParentWeight
  change ((subtypeListing vertices selected).elements.map
    (fun v => capacity (assignmentParent assignment trees v.val))).prod = _
  rw [weighted_subtype_product vertices selected (fun v => capacity (assignmentParent assignment trees v))]
  have grouped := product_group_by_fibers vertices (subtypeListing vertices (fun v => ¬ selected v))
    (assignmentVertexRoot assignment) (fun v => if selected v then capacity (assignmentParent assignment trees v) else 1)
  refine grouped.trans ?_
  apply congrArg List.prod
  apply List.map_congr_left
  intro r _
  have transported := weighted_product_relabel
    (tagFiberListing vertices (assignmentVertexRoot assignment) r) (assignmentBlockListing vertices assignment r)
    (assignmentTagBlockLabels assignment r)
    (fun v => if selected v.val then capacity (assignmentParent assignment trees v.val) else 1)
    (fun v => if selected v.val then capacity (assignmentParent assignment trees v.val) else 1) (fun _ => rfl)
  exact transported.trans (assignment_tree_block_weight vertices capacity assignment trees r).symm

theorem forest_sum_rooted_assignments (vertices : FiniteListing V) (selected : V → Prop)
    (proper : ∃ root, ¬ selected root) (weight : ParentForest V selected → Nat) :
    ((parentForestListing vertices selected proper).elements.map weight).sum =
      ((rootAssignmentListing vertices selected proper).elements.map (fun assignment =>
        ((assignmentTreesListing vertices assignment).elements.map (fun trees =>
          weight (assignmentForest assignment trees))).sum)).sum := by
  have transported := weighted_sum_relabel (parentForestListing vertices selected proper)
    (rootedForestChoicesListing vertices selected proper) (rootedForestChoiceLabels vertices selected)
    weight (fun choices => weight (rootedChoicesForest choices))
    (fun forest => congrArg weight (rooted_choices_forest_inverse vertices forest).symm)
  have split := weighted_sigma_sum (rootAssignmentListing vertices selected proper)
    (assignmentTreesListing vertices) (fun choices : RootedForestChoices V selected =>
      weight (rootedChoicesForest choices))
  exact transported.trans split

theorem weighted_assignment_tree_sum (vertices : FiniteListing V) (capacity : V → Nat)
    {selected : V → Prop} (assignment : RootAssignment V selected) :
    ((assignmentTreesListing vertices assignment).elements.map (fun trees =>
      forcedParentWeight vertices capacity (assignmentForest assignment trees))).sum =
      ((subtypeListing vertices (fun v => ¬ selected v)).elements.map (fun r =>
        ((rootedParentTreeListing (assignmentBlockListing vertices assignment r)
          (assignmentBlockRoot assignment r)).elements.map (fun tree =>
            treeParentWeight (assignmentBlockListing vertices assignment r) (fun v => capacity v.val) tree)).sum)).prod := by
  have terms : ((assignmentTreesListing vertices assignment).elements.map (fun trees =>
      forcedParentWeight vertices capacity (assignmentForest assignment trees))).sum =
      ((assignmentTreesListing vertices assignment).elements.map (fun trees =>
        ((subtypeListing vertices (fun v => ¬ selected v)).elements.map (fun r =>
          treeParentWeight (assignmentBlockListing vertices assignment r) (fun v => capacity v.val) (trees r))).prod)).sum :=
    congrArg List.sum (List.map_congr_left (fun trees _ =>
      assignment_forest_parent_weight vertices capacity assignment trees))
  exact terms.trans (weighted_pi_sum_general (subtypeListing vertices (fun v => ¬ selected v))
    (fun r => rootedParentTreeListing (assignmentBlockListing vertices assignment r) (assignmentBlockRoot assignment r))
    (fun r tree => treeParentWeight (assignmentBlockListing vertices assignment r) (fun v => capacity v.val) tree))

end ReducibleFlow.Formal

