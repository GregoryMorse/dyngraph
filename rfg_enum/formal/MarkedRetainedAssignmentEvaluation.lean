module
public import MarkedForestMassExpansion
public import RetainedAssignmentEvaluation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def markedRetainedForestMassTerm (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (forest : ParentForest V selected) (a b : AssignmentRoot V selected)
    (allowed : V → Prop) : Nat :=
  let owners := resolveForestOwners forest vertices
  let roots := subtypeListing vertices (fun v => ¬ selected v)
  forcedParentWeight vertices (fun v => 2 ^ mass v - 1) forest *
    ((roots.elements.map (fun root =>
      2 ^ (retainedForestBlockMass vertices mass owners allowed root - mass root.val))).prod *
      twoHeaderGraphMass roots (fun root => 2 ^ retainedForestBlockMass vertices mass owners allowed root - 1) a b)

theorem marked_leaf_retained_mass_term (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (forest : ParentForest V selected) (a b : ForestRoot forest)
    (allowed : {v // SelectedForestLeaf forest v} → Prop) :
    markedForestLeafMassTerm vertices mass forest a b allowed =
      markedRetainedForestMassTerm vertices mass forest a b (forestRowSources forest allowed) := rfl

theorem selected_two_header_mass_retained_forest_sieve (vertices : FiniteListing V) (mass : V → Nat)
    (selected : V → Prop) (a b : AssignmentRoot V selected) :
    (((selectedTwoHeaderGraphListing vertices selected a.val b.val).elements.map
      (fun graph => graphMassWeight vertices (fun v => 2 ^ mass v - 1) graph.val.val)).sum : Int) =
      ((rootRetainedSetListing vertices selected).elements.map (fun allowed =>
        ((retainedParentForestListing vertices selected allowed.val ⟨a.val, a.property⟩).elements.map (fun forest =>
          AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed.val) *
            (markedRetainedForestMassTerm vertices mass forest.val a b allowed.val : Int))).sum)).sum := by
  rw [selected_two_header_mass_forest_leaf_expansion vertices mass selected a.val b.val a.property b.property]
  have rows : ∀ forest : ParentForest V selected,
      ((predicateCandidates (forestLeafListing vertices forest).elements).map (fun allowed =>
        AlternatingSign ((forestLeafListing vertices forest).elements.length -
          selectionSize (forestLeafListing vertices forest).elements allowed) *
          (markedForestLeafMassTerm vertices mass forest a b allowed : Int))).sum =
      ((forestRetainedSetListing vertices forest).elements.map (fun allowed =>
        AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed.val) *
          (markedRetainedForestMassTerm vertices mass forest a b allowed.val : Int))).sum := by
    intro forest
    exact leaf_rows_retained_signed_sum vertices forest
      (fun allowed => (markedRetainedForestMassTerm vertices mass forest a b allowed : Int))
  rw [congrArg List.sum (List.map_congr_left (fun forest _ => rows forest))]
  exact forest_retained_sum_swap vertices selected ⟨a.val, a.property⟩ (fun forest allowed =>
    AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
      (markedRetainedForestMassTerm vertices mass forest a b allowed : Int))

noncomputable def markedAssignmentQuotientMass (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (assignment : RootAssignment V selected) (allowed : V → Prop)
    (a b : AssignmentRoot V selected) : Nat :=
  twoHeaderGraphMass (subtypeListing vertices (fun v => ¬ selected v))
    (fun r => 2 ^ assignmentRetainedMass vertices mass assignment allowed r - 1) a b

noncomputable def markedRetainedAssignmentMassTerm (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (assignment : RootAssignment V selected) (allowed : V → Prop)
    (a b : AssignmentRoot V selected) : Nat :=
  (((subtypeListing vertices (fun v => ¬ selected v)).elements.map
    (assignmentRetainedTreeFactor vertices mass assignment allowed)).prod) *
      markedAssignmentQuotientMass vertices mass assignment allowed a b

theorem marked_retained_forest_graft_mass (vertices : FiniteListing V) (mass : V → Nat)
    {selected allowed : V → Prop} (assignment : RootAssignment V selected)
    (trees : RetainedAssignmentTrees assignment allowed) (a b : AssignmentRoot V selected) :
    markedRetainedForestMassTerm vertices mass (assignmentForest assignment (retainedTreesForget trees)) a b allowed =
      (((subtypeListing vertices (fun v => ¬ selected v)).elements.map (fun r =>
        assignmentTreeReturnWeight vertices mass assignment allowed r (trees r))).prod) *
          markedAssignmentQuotientMass vertices mass assignment allowed a b := by
  unfold markedRetainedForestMassTerm
  rw [resolved_assignment_owners, assignment_forest_parent_weight]
  change ((subtypeListing vertices (fun v => ¬ selected v)).elements.map (fun r =>
      treeParentWeight (assignmentBlockListing vertices assignment r) (fun v => 2 ^ mass v.val - 1) (trees r).val)).prod *
    (((subtypeListing vertices (fun v => ¬ selected v)).elements.map (fun r =>
      2 ^ (assignmentRetainedMass vertices mass assignment allowed r - mass r.val))).prod *
      markedAssignmentQuotientMass vertices mass assignment allowed a b) = _
  rw [← Nat.mul_assoc, ← product_map_mul]
  rfl

theorem marked_retained_assignment_tree_mass_sum (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (assignment : RootAssignment V selected) (allowed : V → Prop)
    (a b : AssignmentRoot V selected) :
    ((retainedAssignmentTreesListing vertices assignment allowed).elements.map (fun trees =>
      markedRetainedForestMassTerm vertices mass (assignmentForest assignment (retainedTreesForget trees)) a b allowed)).sum =
        markedRetainedAssignmentMassTerm vertices mass assignment allowed a b := by
  rw [congrArg List.sum (List.map_congr_left
    (fun trees _ => marked_retained_forest_graft_mass vertices mass assignment trees a b)), sum_map_mul_right_nat]
  have independent := weighted_pi_sum_general (subtypeListing vertices (fun v => ¬ selected v))
    (fun r => allowedParentTreeListing (assignmentBlockListing vertices assignment r)
      (assignmentBlockRoot assignment r) (fun v => allowed v.val))
    (assignmentTreeReturnWeight vertices mass assignment allowed)
  exact congrArg (fun n => n * markedAssignmentQuotientMass vertices mass assignment allowed a b) independent

theorem marked_retained_forest_mass_assignment_sum (vertices : FiniteListing V) (mass : V → Nat)
    (selected allowed : V → Prop) (a b : AssignmentRoot V selected) :
    ((retainedParentForestListing vertices selected allowed ⟨a.val, a.property⟩).elements.map (fun forest =>
      markedRetainedForestMassTerm vertices mass forest.val a b allowed)).sum =
      ((rootAssignmentListing vertices selected ⟨a.val, a.property⟩).elements.map (fun assignment =>
        markedRetainedAssignmentMassTerm vertices mass assignment allowed a b)).sum := by
  rw [retained_forest_sum_assignments vertices selected allowed ⟨a.val, a.property⟩
    (fun forest => markedRetainedForestMassTerm vertices mass forest a b allowed)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro assignment _
  exact marked_retained_assignment_tree_mass_sum vertices mass assignment allowed a b

theorem selected_two_header_mass_retained_assignments (vertices : FiniteListing V) (mass : V → Nat)
    (selected : V → Prop) (a b : AssignmentRoot V selected) :
    (((selectedTwoHeaderGraphListing vertices selected a.val b.val).elements.map
      (fun graph => graphMassWeight vertices (fun v => 2 ^ mass v - 1) graph.val.val)).sum : Int) =
      ((rootRetainedSetListing vertices selected).elements.map (fun allowed =>
        AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed.val) *
          (((rootAssignmentListing vertices selected ⟨a.val, a.property⟩).elements.map (fun assignment =>
            markedRetainedAssignmentMassTerm vertices mass assignment allowed.val a b)).sum : Int))).sum := by
  rw [selected_two_header_mass_retained_forest_sieve vertices mass selected a b]
  apply congrArg List.sum
  apply List.map_congr_left
  intro allowed _
  rw [sum_map_mul_left_integer, sum_map_nat_cast, marked_retained_forest_mass_assignment_sum]

noncomputable def markedRetainedAssignmentClosedMassTerm (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (assignment : RootAssignment V selected) (allowed : V → Prop)
    (a b : AssignmentRoot V selected) : Nat :=
  (((subtypeListing vertices (fun v => ¬ selected v)).elements.map
    (assignmentClosedTreeFactor vertices mass assignment allowed)).prod) *
      markedAssignmentQuotientMass vertices mass assignment allowed a b

theorem marked_retained_assignment_mass_closed (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (assignment : RootAssignment V selected) (allowed : RootRetainedSet V selected)
    (a b : AssignmentRoot V selected) :
    markedRetainedAssignmentMassTerm vertices mass assignment allowed.val a b =
      markedRetainedAssignmentClosedMassTerm vertices mass assignment allowed.val a b := by
  apply congrArg (fun n => n * markedAssignmentQuotientMass vertices mass assignment allowed.val a b)
  apply congrArg List.prod
  apply List.map_congr_left
  intro r _
  exact assignment_retained_tree_factor_closed vertices mass assignment allowed r

theorem selected_two_header_mass_retained_assignments_closed (vertices : FiniteListing V) (mass : V → Nat)
    (selected : V → Prop) (a b : AssignmentRoot V selected) :
    (((selectedTwoHeaderGraphListing vertices selected a.val b.val).elements.map
      (fun graph => graphMassWeight vertices (fun v => 2 ^ mass v - 1) graph.val.val)).sum : Int) =
      ((rootRetainedSetListing vertices selected).elements.map (fun allowed =>
        AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed.val) *
          (((rootAssignmentListing vertices selected ⟨a.val, a.property⟩).elements.map (fun assignment =>
            markedRetainedAssignmentClosedMassTerm vertices mass assignment allowed.val a b)).sum : Int))).sum := by
  rw [selected_two_header_mass_retained_assignments vertices mass selected a b]
  apply congrArg List.sum
  apply List.map_congr_left
  intro allowed _
  apply congrArg (fun value : Nat => AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed.val) *
    (value : Int))
  apply congrArg List.sum
  apply List.map_congr_left
  intro assignment _
  exact marked_retained_assignment_mass_closed vertices mass assignment allowed a b

end ReducibleFlow.Formal

