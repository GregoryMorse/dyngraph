module
public import IndependentForestListing
public import ForestBlocks

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- A rooted partition independent of any parent edges. Each block has
exactly one vertex outside the selected set. -/
structure RootAssignment (V : Type u) (selected : V → Prop) where
  owner : V → V
  root : ∀ v, ¬ selected (owner v)
  fixed : ∀ v, ¬ selected v → owner v = v

abbrev AssignmentRoot (V : Type u) (selected : V → Prop) := {r : V // ¬ selected r}

abbrev AssignmentBlock {selected : V → Prop} (assignment : RootAssignment V selected)
    (r : AssignmentRoot V selected) := {v : V // assignment.owner v = r.val}

def assignmentBlockRoot {selected : V → Prop} (assignment : RootAssignment V selected)
    (r : AssignmentRoot V selected) : AssignmentBlock assignment r :=
  ⟨r.val, assignment.fixed r.val r.property⟩

abbrev AssignmentTrees {selected : V → Prop} (assignment : RootAssignment V selected) :=
  ∀ r : AssignmentRoot V selected,
    RootedParentTree (AssignmentBlock assignment r) (assignmentBlockRoot assignment r)

def assignmentVertexRoot {selected : V → Prop} (assignment : RootAssignment V selected)
    (v : V) : AssignmentRoot V selected := ⟨assignment.owner v, assignment.root v⟩

def assignmentParent {selected : V → Prop} (assignment : RootAssignment V selected)
    (trees : AssignmentTrees assignment) (v : V) : V :=
  ((trees (assignmentVertexRoot assignment v)).parent ⟨v, rfl⟩).val

theorem assignment_parent_in_block {selected : V → Prop} (assignment : RootAssignment V selected)
    (trees : AssignmentTrees assignment) (r : AssignmentRoot V selected)
    (v : AssignmentBlock assignment r) :
    assignmentParent assignment trees v.val = ((trees r).parent v).val := by
  rcases r with ⟨r, root⟩
  rcases v with ⟨v, same⟩
  cases same
  rfl

theorem assignment_parent_owner {selected : V → Prop} (assignment : RootAssignment V selected)
    (trees : AssignmentTrees assignment) (v : V) :
    assignment.owner (assignmentParent assignment trees v) = assignment.owner v :=
  ((trees (assignmentVertexRoot assignment v)).parent ⟨v, rfl⟩).property

theorem assignment_parent_fixed {selected : V → Prop} (assignment : RootAssignment V selected)
    (trees : AssignmentTrees assignment) (v : V) (root : ¬ selected v) :
    assignmentParent assignment trees v = v := by
  let r : AssignmentRoot V selected := ⟨v, root⟩
  have internal := assignment_parent_in_block assignment trees r (assignmentBlockRoot assignment r)
  exact internal.trans (congrArg Subtype.val (trees r).root)

theorem assignment_block_selected {selected : V → Prop} (assignment : RootAssignment V selected)
    (r : AssignmentRoot V selected) (v : AssignmentBlock assignment r) :
    selected v.val ↔ v ≠ assignmentBlockRoot assignment r := by
  constructor
  · intro chosen same
    exact r.property ((congrArg Subtype.val same) ▸ chosen)
  · intro different
    apply Classical.byContradiction
    intro root
    exact different (Subtype.ext ((assignment.fixed v.val root).symm.trans v.property))

def AssignmentArc {selected : V → Prop} (assignment : RootAssignment V selected)
    (trees : AssignmentTrees assignment) (a b : V) : Prop :=
  selected b ∧ a = assignmentParent assignment trees b

theorem assignment_block_arc {selected : V → Prop} (assignment : RootAssignment V selected)
    (trees : AssignmentTrees assignment) (r : AssignmentRoot V selected)
    (a b : AssignmentBlock assignment r) :
    AssignmentArc assignment trees a.val b.val ↔ TreeArc (trees r) a b := by
  constructor
  · intro edge
    exact ⟨(assignment_block_selected assignment r b).mp edge.1,
      Subtype.ext (edge.2.trans (assignment_parent_in_block assignment trees r b))⟩
  · intro edge
    exact ⟨(assignment_block_selected assignment r b).mpr edge.1,
      (congrArg Subtype.val edge.2).trans (assignment_parent_in_block assignment trees r b).symm⟩

theorem assignment_arc_preserves_owner {selected : V → Prop}
    (assignment : RootAssignment V selected) (trees : AssignmentTrees assignment)
    {a b : V} (edge : AssignmentArc assignment trees a b) :
    assignment.owner a = assignment.owner b :=
  edge.2 ▸ assignment_parent_owner assignment trees b

theorem assignment_path_preserves_owner {selected : V → Prop}
    (assignment : RootAssignment V selected) (trees : AssignmentTrees assignment)
    {a b : V} (path : Reach (AssignmentArc assignment trees) a b) :
    assignment.owner a = assignment.owner b := by
  induction path with
  | refl => rfl
  | tail _ edge ih => exact ih.trans (assignment_arc_preserves_owner assignment trees edge)

theorem assignment_block_path {selected : V → Prop} (assignment : RootAssignment V selected)
    (trees : AssignmentTrees assignment) (r : AssignmentRoot V selected)
    (a b : AssignmentBlock assignment r)
    (path : Reach (AssignmentArc assignment trees) a.val b.val) : Reach (TreeArc (trees r)) a b := by
  have confined : Reach (inside (AssignmentArc assignment trees)
      (fun v => assignment.owner v = r.val)) a.val b.val := by
    have general : ∀ {x y : V}, assignment.owner x = r.val →
        Reach (AssignmentArc assignment trees) x y →
        Reach (inside (AssignmentArc assignment trees)
          (fun v => assignment.owner v = r.val)) x y := by
      intro x y member route
      induction route with
      | refl => exact .refl
      | @tail p q before edge ih =>
        have pMember := (assignment_path_preserves_owner assignment trees before).symm.trans member
        have qMember := (assignment_arc_preserves_owner assignment trees edge).symm.trans pMember
        exact .tail ih ⟨pMember, qMember, edge⟩
    exact general a.property path
  have lifted := reach_subtype_lift (E := AssignmentArc assignment trees)
    (S := fun v => assignment.owner v = r.val) a.property b.property confined
  exact reach_mono (fun x y arc => (assignment_block_arc assignment trees r x y).mp arc) lifted

theorem assignment_arcs_acyclic {selected : V → Prop} (assignment : RootAssignment V selected)
    (trees : AssignmentTrees assignment) : Acyclic (AssignmentArc assignment trees) := by
  intro a b edge back
  let r := assignmentVertexRoot assignment a
  let aLabel : AssignmentBlock assignment r := ⟨a, rfl⟩
  let bLabel : AssignmentBlock assignment r :=
    ⟨b, (assignment_arc_preserves_owner assignment trees edge).symm⟩
  exact (trees r).acyclic aLabel bLabel
    ((assignment_block_arc assignment trees r aLabel bLabel).mp edge)
    (assignment_block_path assignment trees r bLabel aLabel back)

def assignmentForest {selected : V → Prop} (assignment : RootAssignment V selected)
    (trees : AssignmentTrees assignment) : ParentForest V selected :=
  ⟨assignmentParent assignment trees, assignment_parent_fixed assignment trees,
    assignment_arcs_acyclic assignment trees⟩

def assignmentForestOwners {selected : V → Prop} (assignment : RootAssignment V selected)
    (trees : AssignmentTrees assignment) : ForestOwners (assignmentForest assignment trees) :=
  ⟨assignment.owner, assignment.root, assignment.fixed,
    fun v _ => (assignment_parent_owner assignment trees v).symm⟩

theorem forest_owners_unique {selected : V → Prop} (forest : ParentForest V selected)
    (vertices : FiniteListing V) (first second : ForestOwners forest) : first.owner = second.owner := by
  funext v
  exact (second.fixed (first.owner v) (first.root v)).symm.trans
    (forest_owner_path_constant forest second (forest_owner_path forest vertices first v))

theorem forest_owners_ext {selected : V → Prop} {forest : ParentForest V selected}
    (first second : ForestOwners forest) (same : first.owner = second.owner) : first = second := by
  cases first
  cases second
  cases same
  rfl

theorem resolved_assignment_owners {selected : V → Prop} (vertices : FiniteListing V)
    (assignment : RootAssignment V selected) (trees : AssignmentTrees assignment) :
    resolveForestOwners (assignmentForest assignment trees) vertices =
      assignmentForestOwners assignment trees :=
  forest_owners_ext _ _ (forest_owners_unique _ vertices _ _)

def forestRootAssignment {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) : RootAssignment V selected :=
  ⟨owners.owner, owners.root, owners.fixed⟩

noncomputable def forestAssignmentTrees {selected : V → Prop} (vertices : FiniteListing V)
    (forest : ParentForest V selected) (owners : ForestOwners forest) :
    AssignmentTrees (forestRootAssignment owners) :=
  forestBlockTree forest vertices owners

theorem forest_assignment_graft {selected : V → Prop} (vertices : FiniteListing V)
    (forest : ParentForest V selected) (owners : ForestOwners forest) :
    assignmentForest (forestRootAssignment owners) (forestAssignmentTrees vertices forest owners) = forest := by
  have parents : assignmentParent (forestRootAssignment owners)
      (forestAssignmentTrees vertices forest owners) = forest.parent := rfl
  cases forest
  cases parents
  rfl

theorem assignment_extract_root {selected : V → Prop} (assignment : RootAssignment V selected)
    (trees : AssignmentTrees assignment) :
    forestRootAssignment (assignmentForestOwners assignment trees) = assignment := by
  cases assignment
  rfl

theorem assignment_extract_trees {selected : V → Prop} (vertices : FiniteListing V)
    (assignment : RootAssignment V selected) (trees : AssignmentTrees assignment)
    (r : AssignmentRoot V selected) :
    forestBlockTree (assignmentForest assignment trees) vertices
      (assignmentForestOwners assignment trees) r = trees r := by
  apply rooted_parent_tree_ext
  funext v
  apply Subtype.ext
  exact assignment_parent_in_block assignment trees r v

abbrev RootedForestChoices (V : Type u) (selected : V → Prop) :=
  Sigma (fun assignment : RootAssignment V selected => AssignmentTrees assignment)

def rootedChoicesForest {selected : V → Prop} (choices : RootedForestChoices V selected) :
    ParentForest V selected := assignmentForest choices.fst choices.snd

noncomputable def forestRootedChoices (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) : RootedForestChoices V selected :=
  let owners := resolveForestOwners forest vertices
  ⟨forestRootAssignment owners, forestAssignmentTrees vertices forest owners⟩

theorem rooted_choices_forest_inverse (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) :
    rootedChoicesForest (forestRootedChoices vertices forest) = forest :=
  forest_assignment_graft vertices forest _

theorem forest_rooted_choices_inverse (vertices : FiniteListing V) {selected : V → Prop}
    (choices : RootedForestChoices V selected) :
    forestRootedChoices vertices (rootedChoicesForest choices) = choices := by
  rcases choices with ⟨assignment, trees⟩
  unfold forestRootedChoices rootedChoicesForest
  rw [resolved_assignment_owners]
  cases assignment
  apply congrArg (Sigma.mk _)
  funext r
  exact assignment_extract_trees vertices _ trees r

noncomputable def rootedForestChoiceLabels (vertices : FiniteListing V) (selected : V → Prop) :
    LabelIso (ParentForest V selected) (RootedForestChoices V selected) :=
  ⟨forestRootedChoices vertices, rootedChoicesForest,
    rooted_choices_forest_inverse vertices, forest_rooted_choices_inverse vertices⟩

end ReducibleFlow.Formal

