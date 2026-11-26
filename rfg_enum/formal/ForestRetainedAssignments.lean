module
public import ForestAssignmentSums
public import ForestMassExpansion
public import WeightedPrueferTrees

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev ForestRetainedSet {selected : V → Prop} (forest : ParentForest V selected) :=
  {allowed : V → Prop // ∀ v, ¬ allowed v → SelectedForestLeaf forest v}

theorem excluded_vertices_leaves_iff {selected allowed : V → Prop}
    (forest : ParentForest V selected) :
    (∀ v, ¬ allowed v → SelectedForestLeaf forest v) ↔
      (∀ v, ¬ selected v → allowed v) ∧
        (∀ a b, ParentForestArc forest a b → allowed a) := by
  constructor
  · intro leaves
    constructor
    · intro v root
      exact Classical.byContradiction (fun absent => root (leaves v absent).1)
    · intro a b edge
      exact Classical.byContradiction (fun absent => (leaves a absent).2 b edge)
  · rintro ⟨roots, sources⟩ v absent
    exact ⟨Classical.byContradiction (fun root => absent (roots v root)),
      fun b edge => absent (sources v b edge)⟩

def leafRowsRetainedSet {selected : V → Prop} (forest : ParentForest V selected)
    (allowed : {v // SelectedForestLeaf forest v} → Prop) : ForestRetainedSet forest :=
  ⟨forestRowSources forest allowed, fun _v absent => Classical.byContradiction (fun notLeaf =>
    absent (fun leaf same => False.elim (notLeaf (same ▸ leaf.property))))⟩

def retainedSetLeafRows {selected : V → Prop} {forest : ParentForest V selected}
    (allowed : ForestRetainedSet forest) : {v // SelectedForestLeaf forest v} → Prop :=
  fun leaf => allowed.val leaf.val

theorem leaf_rows_retained_inverse {selected : V → Prop} (forest : ParentForest V selected)
    (allowed : {v // SelectedForestLeaf forest v} → Prop) :
    retainedSetLeafRows (leafRowsRetainedSet forest allowed) = allowed := by
  funext leaf
  apply propext
  constructor
  · intro retained
    exact retained leaf rfl
  · intro retained other same
    exact (Subtype.ext same : other = leaf) ▸ retained

theorem retained_leaf_rows_inverse {selected : V → Prop} {forest : ParentForest V selected}
    (allowed : ForestRetainedSet forest) :
    leafRowsRetainedSet forest (retainedSetLeafRows allowed) = allowed := by
  apply Subtype.ext
  funext v
  apply propext
  constructor
  · intro retained
    apply Classical.byContradiction
    intro absent
    exact absent (retained ⟨v, allowed.property v absent⟩ rfl)
  · intro retained leaf same
    change allowed.val leaf.val
    exact same.symm ▸ retained

def forestRetainedSetLabels {selected : V → Prop} (forest : ParentForest V selected) :
    LabelIso ({v // SelectedForestLeaf forest v} → Prop) (ForestRetainedSet forest) :=
  ⟨leafRowsRetainedSet forest, retainedSetLeafRows,
    leaf_rows_retained_inverse forest, retained_leaf_rows_inverse⟩

abbrev RetainedParentForest (V : Type u) (selected allowed : V → Prop) :=
  {forest : ParentForest V selected // ∀ a b, ParentForestArc forest a b → allowed a}

abbrev RetainedAssignmentTrees {selected : V → Prop}
    (assignment : RootAssignment V selected) (allowed : V → Prop) :=
  ∀ r : AssignmentRoot V selected,
    AllowedParentTree (AssignmentBlock assignment r) (assignmentBlockRoot assignment r)
      (fun v => allowed v.val)

def retainedTreesForget {selected allowed : V → Prop} {assignment : RootAssignment V selected}
    (trees : RetainedAssignmentTrees assignment allowed) : AssignmentTrees assignment :=
  fun r => (trees r).val

theorem assignment_sources_retained_iff {selected allowed : V → Prop}
    (assignment : RootAssignment V selected) (trees : AssignmentTrees assignment) :
    (∀ a b, ParentForestArc (assignmentForest assignment trees) a b → allowed a) ↔
      ∀ r, TreeSourcesAllowed (fun v => allowed v.val) (trees r) := by
  constructor
  · intro sources r a b edge
    exact sources a.val b.val ((assignment_block_arc assignment trees r a b).mpr edge)
  · intro sources a b edge
    let r := assignmentVertexRoot assignment b
    let bLabel : AssignmentBlock assignment r := ⟨b, rfl⟩
    let aLabel : AssignmentBlock assignment r :=
      ⟨a, assignment_arc_preserves_owner assignment trees edge⟩
    exact sources r aLabel bLabel ((assignment_block_arc assignment trees r aLabel bLabel).mp edge)

abbrev RetainedRootedForestChoices (V : Type u) (selected allowed : V → Prop) :=
  Sigma (fun assignment : RootAssignment V selected => RetainedAssignmentTrees assignment allowed)

def retainedChoicesForest {selected allowed : V → Prop}
    (choices : RetainedRootedForestChoices V selected allowed) : RetainedParentForest V selected allowed :=
  ⟨assignmentForest choices.fst (retainedTreesForget choices.snd),
    (assignment_sources_retained_iff choices.fst (retainedTreesForget choices.snd)).mpr
      (fun r => (choices.snd r).property)⟩

noncomputable def forestBlockRetainedTree (vertices : FiniteListing V) {selected allowed : V → Prop}
    (forest : RetainedParentForest V selected allowed) (owners : ForestOwners forest.val)
    (r : AssignmentRoot V selected) :
    AllowedParentTree (ForestBlock owners r) (forestBlockRoot owners r) (fun v => allowed v.val) :=
  ⟨forestBlockTree forest.val vertices owners r, fun a b edge =>
    forest.property a.val b.val ((forest_block_arc_iff owners r a b).mp edge)⟩

noncomputable def retainedForestChoices (vertices : FiniteListing V) {selected allowed : V → Prop}
    (forest : RetainedParentForest V selected allowed) : RetainedRootedForestChoices V selected allowed :=
  let owners := resolveForestOwners forest.val vertices
  ⟨forestRootAssignment owners, forestBlockRetainedTree vertices forest owners⟩

theorem retained_choices_forest_inverse (vertices : FiniteListing V) {selected allowed : V → Prop}
    (forest : RetainedParentForest V selected allowed) :
    retainedChoicesForest (retainedForestChoices vertices forest) = forest :=
  Subtype.ext (rooted_choices_forest_inverse vertices forest.val)

theorem retained_forest_choices_inverse (vertices : FiniteListing V) {selected allowed : V → Prop}
    (choices : RetainedRootedForestChoices V selected allowed) :
    retainedForestChoices vertices (retainedChoicesForest choices) = choices := by
  rcases choices with ⟨assignment, trees⟩
  unfold retainedForestChoices retainedChoicesForest
  rw [resolved_assignment_owners]
  cases assignment
  apply congrArg (Sigma.mk _)
  funext r
  apply Subtype.ext
  exact assignment_extract_trees vertices _ (retainedTreesForget trees) r

noncomputable def retainedForestChoiceLabels (vertices : FiniteListing V) (selected allowed : V → Prop) :
    LabelIso (RetainedParentForest V selected allowed) (RetainedRootedForestChoices V selected allowed) :=
  ⟨retainedForestChoices vertices, retainedChoicesForest,
    retained_choices_forest_inverse vertices, retained_forest_choices_inverse vertices⟩

noncomputable def retainedParentForestListing (vertices : FiniteListing V) (selected allowed : V → Prop)
    (proper : ∃ root, ¬ selected root) : FiniteListing (RetainedParentForest V selected allowed) :=
  subtypeListing (parentForestListing vertices selected proper) _

noncomputable def retainedAssignmentTreesListing (vertices : FiniteListing V) {selected : V → Prop}
    (assignment : RootAssignment V selected) (allowed : V → Prop) :
    FiniteListing (RetainedAssignmentTrees assignment allowed) :=
  generalPiListing (subtypeListing vertices (fun v => ¬ selected v)) (fun r =>
    allowedParentTreeListing (assignmentBlockListing vertices assignment r)
      (assignmentBlockRoot assignment r) (fun v => allowed v.val))

noncomputable def retainedRootedForestChoicesListing (vertices : FiniteListing V)
    (selected allowed : V → Prop) (proper : ∃ root, ¬ selected root) :
    FiniteListing (RetainedRootedForestChoices V selected allowed) :=
  sigmaListing (rootAssignmentListing vertices selected proper)
    (fun assignment => retainedAssignmentTreesListing vertices assignment allowed)

theorem retained_forest_sum_assignments (vertices : FiniteListing V) (selected allowed : V → Prop)
    (proper : ∃ root, ¬ selected root) (weight : ParentForest V selected → Nat) :
    ((retainedParentForestListing vertices selected allowed proper).elements.map (fun forest => weight forest.val)).sum =
      ((rootAssignmentListing vertices selected proper).elements.map (fun assignment =>
        ((retainedAssignmentTreesListing vertices assignment allowed).elements.map (fun trees =>
          weight (assignmentForest assignment (retainedTreesForget trees)))).sum)).sum := by
  have transported := weighted_sum_relabel (retainedParentForestListing vertices selected allowed proper)
    (retainedRootedForestChoicesListing vertices selected allowed proper)
    (retainedForestChoiceLabels vertices selected allowed) (fun forest => weight forest.val)
    (fun choices => weight (retainedChoicesForest choices).val)
    (fun forest => congrArg (fun forest => weight forest.val) (retained_choices_forest_inverse vertices forest).symm)
  have split := weighted_sigma_sum (rootAssignmentListing vertices selected proper)
    (fun assignment => retainedAssignmentTreesListing vertices assignment allowed)
    (fun choices : RetainedRootedForestChoices V selected allowed => weight (retainedChoicesForest choices).val)
  exact transported.trans split

end ReducibleFlow.Formal

