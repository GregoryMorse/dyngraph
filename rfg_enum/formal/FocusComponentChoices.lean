module
public import FocusParentForests
public import ForestAssignmentSums

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def TreeBranch {h : V} (tree : RootedParentTree V h) (v : V) : Prop :=
  ∃ d e, d ≠ e ∧ TreeArc tree v d ∧ TreeArc tree v e

def TreeDirectSet {h : V} (tree : RootedParentTree V h) :=
  {direct : V → Prop // ∀ v, direct v ∨ TreeBranch tree v}

def ParentForestDirectSet {selected : V → Prop} (forest : ParentForest V selected) :=
  {direct : V → Prop // ∀ v, direct v ∨ ParentForestBranch forest v}

theorem assignment_component_branch_iff {selected : V → Prop}
    (assignment : RootAssignment V selected) (trees : AssignmentTrees assignment)
    (r : AssignmentRoot V selected) (v : AssignmentBlock assignment r) :
    ParentForestBranch (assignmentForest assignment trees) v.val ↔ TreeBranch (trees r) v := by
  constructor
  · rintro ⟨d, e, different, first, second⟩
    have dMember : assignment.owner d = r.val :=
      (assignment_arc_preserves_owner assignment trees first).symm.trans v.property
    have eMember : assignment.owner e = r.val :=
      (assignment_arc_preserves_owner assignment trees second).symm.trans v.property
    let dLabel : AssignmentBlock assignment r := ⟨d, dMember⟩
    let eLabel : AssignmentBlock assignment r := ⟨e, eMember⟩
    exact ⟨dLabel, eLabel, fun same => different (congrArg Subtype.val same),
      (assignment_block_arc assignment trees r v dLabel).mp first,
      (assignment_block_arc assignment trees r v eLabel).mp second⟩
  · rintro ⟨d, e, different, first, second⟩
    exact ⟨d.val, e.val, fun same => different (Subtype.ext same),
      (assignment_block_arc assignment trees r v d).mpr first,
      (assignment_block_arc assignment trees r v e).mpr second⟩

abbrev AssignmentDirectChoices {selected : V → Prop}
    (assignment : RootAssignment V selected) (trees : AssignmentTrees assignment) :=
  ∀ r : AssignmentRoot V selected, TreeDirectSet (trees r)

def forestDirectComponents {selected : V → Prop} (assignment : RootAssignment V selected)
    (trees : AssignmentTrees assignment)
    (direct : ParentForestDirectSet (assignmentForest assignment trees)) :
    AssignmentDirectChoices assignment trees := fun r =>
  ⟨fun v => direct.val v.val, fun v => (direct.property v.val).imp id
    ((assignment_component_branch_iff assignment trees r v).mp)⟩

def componentDirectValue {selected : V → Prop} (assignment : RootAssignment V selected)
    (trees : AssignmentTrees assignment) (choices : AssignmentDirectChoices assignment trees)
    (v : V) : Prop :=
  (choices (assignmentVertexRoot assignment v)).val ⟨v, rfl⟩

theorem component_direct_value_in_block {selected : V → Prop}
    (assignment : RootAssignment V selected) (trees : AssignmentTrees assignment)
    (choices : AssignmentDirectChoices assignment trees) (r : AssignmentRoot V selected)
    (v : AssignmentBlock assignment r) :
    componentDirectValue assignment trees choices v.val = (choices r).val v := by
  rcases r with ⟨r, root⟩
  rcases v with ⟨v, same⟩
  cases same
  rfl

def componentsForestDirect {selected : V → Prop} (assignment : RootAssignment V selected)
    (trees : AssignmentTrees assignment) (choices : AssignmentDirectChoices assignment trees) :
    ParentForestDirectSet (assignmentForest assignment trees) :=
  ⟨componentDirectValue assignment trees choices, fun v =>
    ((choices (assignmentVertexRoot assignment v)).property ⟨v, rfl⟩).imp id
      ((assignment_component_branch_iff assignment trees (assignmentVertexRoot assignment v)
        ⟨v, rfl⟩).mpr)⟩

theorem direct_components_direct_inverse {selected : V → Prop}
    (assignment : RootAssignment V selected) (trees : AssignmentTrees assignment)
    (direct : ParentForestDirectSet (assignmentForest assignment trees)) :
    componentsForestDirect assignment trees (forestDirectComponents assignment trees direct) = direct := by
  apply Subtype.ext
  rfl

theorem components_direct_components_inverse {selected : V → Prop}
    (assignment : RootAssignment V selected) (trees : AssignmentTrees assignment)
    (choices : AssignmentDirectChoices assignment trees) :
    forestDirectComponents assignment trees (componentsForestDirect assignment trees choices) = choices := by
  funext r
  apply Subtype.ext
  funext v
  exact component_direct_value_in_block assignment trees choices r v

def assignmentDirectLabels {selected : V → Prop} (assignment : RootAssignment V selected)
    (trees : AssignmentTrees assignment) :
    LabelIso (ParentForestDirectSet (assignmentForest assignment trees))
      (AssignmentDirectChoices assignment trees) :=
  ⟨forestDirectComponents assignment trees, componentsForestDirect assignment trees,
    direct_components_direct_inverse assignment trees, components_direct_components_inverse assignment trees⟩

noncomputable def treeDirectListing {h : V} (vertices : FiniteListing V)
    (tree : RootedParentTree V h) : FiniteListing (TreeDirectSet tree) :=
  subtypeListing (predicateListing vertices.elements vertices.complete) _

noncomputable def parentForestDirectListing {selected : V → Prop} (vertices : FiniteListing V)
    (forest : ParentForest V selected) : FiniteListing (ParentForestDirectSet forest) :=
  subtypeListing (predicateListing vertices.elements vertices.complete) _

def allTreeDirect {h : V} (tree : RootedParentTree V h) : TreeDirectSet tree :=
  ⟨fun _ => True, fun _ => Or.inl True.intro⟩

noncomputable def assignmentDirectListing {selected : V → Prop} (vertices : FiniteListing V)
    (assignment : RootAssignment V selected) (trees : AssignmentTrees assignment) :
    FiniteListing (AssignmentDirectChoices assignment trees) :=
  piListing (subtypeListing vertices (fun v => ¬ selected v))
    (fun r => treeDirectListing (assignmentBlockListing vertices assignment r) (trees r))
    (fun r => allTreeDirect (trees r))

/-- Direct choices are independent between the actual rooted-tree components,
including every local branching choice and no additional component-root bit. -/
theorem assignment_direct_choices_count {selected : V → Prop} (vertices : FiniteListing V)
    (assignment : RootAssignment V selected) (trees : AssignmentTrees assignment) :
    finiteCardinality ⟨parentForestDirectListing vertices (assignmentForest assignment trees)⟩ =
      ((subtypeListing vertices (fun v => ¬ selected v)).elements.map (fun r =>
        finiteCardinality ⟨treeDirectListing (assignmentBlockListing vertices assignment r) (trees r)⟩)).prod := by
  rw [cardinality_bijection _ ⟨assignmentDirectListing vertices assignment trees⟩
    (forestDirectComponents assignment trees) (componentsForestDirect assignment trees)
    (direct_components_direct_inverse assignment trees) (components_direct_components_inverse assignment trees)]
  exact cardinality_pi (subtypeListing vertices (fun v => ¬ selected v))
    (fun r => ⟨treeDirectListing (assignmentBlockListing vertices assignment r) (trees r)⟩)
    (fun r => allTreeDirect (trees r)) ⟨assignmentDirectListing vertices assignment trees⟩

end ReducibleFlow.Formal

