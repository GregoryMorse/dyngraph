module
public import RetainedForestSieve
public import RetainedBlockTreeSums

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def assignmentRetainedMass (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (assignment : RootAssignment V selected) (allowed : V → Prop)
    (r : AssignmentRoot V selected) : Nat :=
  ((subtypeListing vertices (fun v => allowed v ∧ assignment.owner v = r.val)).elements.map
    (fun v => mass v.val)).sum

noncomputable def assignmentQuotientMass (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (assignment : RootAssignment V selected) (allowed : V → Prop) : Nat :=
  unpointedHeaderMass (subtypeListing vertices (fun v => ¬ selected v))
    (fun r => 2 ^ assignmentRetainedMass vertices mass assignment allowed r - 1)

noncomputable def assignmentTreeReturnWeight (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (assignment : RootAssignment V selected) (allowed : V → Prop)
    (r : AssignmentRoot V selected)
    (tree : AllowedParentTree (AssignmentBlock assignment r) (assignmentBlockRoot assignment r)
      (fun v => allowed v.val)) : Nat :=
  treeParentWeight (assignmentBlockListing vertices assignment r) (fun v => 2 ^ mass v.val - 1) tree.val *
    2 ^ (assignmentRetainedMass vertices mass assignment allowed r - mass r.val)

noncomputable def assignmentRetainedTreeFactor (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (assignment : RootAssignment V selected) (allowed : V → Prop)
    (r : AssignmentRoot V selected) : Nat :=
  ((allowedParentTreeListing (assignmentBlockListing vertices assignment r) (assignmentBlockRoot assignment r)
    (fun v => allowed v.val)).elements.map (assignmentTreeReturnWeight vertices mass assignment allowed r)).sum

noncomputable def retainedAssignmentMassTerm (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (assignment : RootAssignment V selected) (allowed : V → Prop) : Nat :=
  (((subtypeListing vertices (fun v => ¬ selected v)).elements.map
    (assignmentRetainedTreeFactor vertices mass assignment allowed)).prod) *
      assignmentQuotientMass vertices mass assignment allowed

theorem retained_forest_graft_mass (vertices : FiniteListing V) (mass : V → Nat)
    {selected allowed : V → Prop} (assignment : RootAssignment V selected)
    (trees : RetainedAssignmentTrees assignment allowed) :
    retainedForestMassTerm vertices mass (assignmentForest assignment (retainedTreesForget trees)) allowed =
      (((subtypeListing vertices (fun v => ¬ selected v)).elements.map (fun r =>
        assignmentTreeReturnWeight vertices mass assignment allowed r (trees r))).prod) *
          assignmentQuotientMass vertices mass assignment allowed := by
  unfold retainedForestMassTerm
  rw [resolved_assignment_owners, assignment_forest_parent_weight]
  change ((subtypeListing vertices (fun v => ¬ selected v)).elements.map (fun r =>
      treeParentWeight (assignmentBlockListing vertices assignment r) (fun v => 2 ^ mass v.val - 1) (trees r).val)).prod *
    (((subtypeListing vertices (fun v => ¬ selected v)).elements.map (fun r =>
      2 ^ (assignmentRetainedMass vertices mass assignment allowed r - mass r.val))).prod *
      assignmentQuotientMass vertices mass assignment allowed) = _
  rw [← Nat.mul_assoc, ← product_map_mul]
  rfl

theorem retained_assignment_tree_mass_sum (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (assignment : RootAssignment V selected) (allowed : V → Prop) :
    ((retainedAssignmentTreesListing vertices assignment allowed).elements.map (fun trees =>
      retainedForestMassTerm vertices mass (assignmentForest assignment (retainedTreesForget trees)) allowed)).sum =
        retainedAssignmentMassTerm vertices mass assignment allowed := by
  have terms : ((retainedAssignmentTreesListing vertices assignment allowed).elements.map (fun trees =>
      retainedForestMassTerm vertices mass (assignmentForest assignment (retainedTreesForget trees)) allowed)).sum =
      ((retainedAssignmentTreesListing vertices assignment allowed).elements.map (fun trees =>
        (((subtypeListing vertices (fun v => ¬ selected v)).elements.map (fun r =>
          assignmentTreeReturnWeight vertices mass assignment allowed r (trees r))).prod) *
            assignmentQuotientMass vertices mass assignment allowed)).sum :=
    congrArg List.sum (List.map_congr_left (fun trees _ => retained_forest_graft_mass vertices mass assignment trees))
  have factors := sum_map_mul_right_nat (retainedAssignmentTreesListing vertices assignment allowed).elements
    (assignmentQuotientMass vertices mass assignment allowed) (fun trees =>
      ((subtypeListing vertices (fun v => ¬ selected v)).elements.map (fun r =>
        assignmentTreeReturnWeight vertices mass assignment allowed r (trees r))).prod)
  have independent := weighted_pi_sum_general (subtypeListing vertices (fun v => ¬ selected v))
    (fun r => allowedParentTreeListing (assignmentBlockListing vertices assignment r)
      (assignmentBlockRoot assignment r) (fun v => allowed v.val))
    (assignmentTreeReturnWeight vertices mass assignment allowed)
  exact terms.trans (factors.trans (congrArg (fun n => n * assignmentQuotientMass vertices mass assignment allowed) independent))

theorem retained_forest_mass_assignment_sum (vertices : FiniteListing V) (mass : V → Nat)
    (selected allowed : V → Prop) (proper : ∃ root, ¬ selected root) :
    ((retainedParentForestListing vertices selected allowed proper).elements.map (fun forest =>
      retainedForestMassTerm vertices mass forest.val allowed)).sum =
      ((rootAssignmentListing vertices selected proper).elements.map (fun assignment =>
        retainedAssignmentMassTerm vertices mass assignment allowed)).sum := by
  have partitioned := retained_forest_sum_assignments vertices selected allowed proper
    (fun forest => retainedForestMassTerm vertices mass forest allowed)
  exact partitioned.trans (congrArg List.sum (List.map_congr_left
    (fun assignment _ => retained_assignment_tree_mass_sum vertices mass assignment allowed)))

/-- The actual selected graph mass is now a sum over rooted partitions
and retained sets, with independent tree sums already factored by block. -/
theorem selected_mass_retained_assignments (vertices : FiniteListing V) (mass : V → Nat)
    (selected : V → Prop) (proper : ∃ root, ¬ selected root) :
    (selectedPredecessorMass vertices (fun v => 2 ^ mass v - 1) selected : Int) =
      ((rootRetainedSetListing vertices selected).elements.map (fun allowed =>
        AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed.val) *
          (((rootAssignmentListing vertices selected proper).elements.map (fun assignment =>
            retainedAssignmentMassTerm vertices mass assignment allowed.val)).sum : Int))).sum := by
  rw [selected_mass_retained_forest_sieve vertices mass selected proper]
  apply congrArg List.sum
  apply List.map_congr_left
  intro allowed _
  rw [sum_map_mul_left_integer, sum_map_nat_cast,
    retained_forest_mass_assignment_sum vertices mass selected allowed.val proper]

theorem singleton_parent_tree_weight {h : V} (vertices : FiniteListing V)
    (size : vertices.elements.length = 1) (capacity : V → Nat) (tree : RootedParentTree V h) :
    treeParentWeight vertices capacity tree = 1 := by
  have empty : (subtypeListing vertices (fun v => v ≠ h)).elements = [] := by
    cases same : (subtypeListing vertices (fun v => v ≠ h)).elements with
    | nil => rfl
    | cons v rest => exact False.elim (v.property (one_vertex_listing_equal vertices size h v.val))
  unfold treeParentWeight
  rw [empty]
  rfl

theorem singleton_parent_tree_unique {h : V} (vertices : FiniteListing V)
    (size : vertices.elements.length = 1) (first second : RootedParentTree V h) : first = second := by
  apply rooted_parent_tree_ext
  funext v
  rw [one_vertex_listing_equal vertices size h v, first.root, second.root]

theorem singleton_allowed_tree_sum {h : V} (vertices : FiniteListing V)
    (size : vertices.elements.length = 1) (capacity : V → Nat) (allowed : V → Prop) :
    ((allowedParentTreeListing vertices h allowed).elements.map
      (fun tree => treeParentWeight vertices capacity tree.val)).sum = 1 := by
  let base : AllowedParentTree V h allowed :=
    ⟨starParentTree h, fun _ b edge => False.elim (edge.1 (one_vertex_listing_equal vertices size h b))⟩
  have unique : ∀ tree : AllowedParentTree V h allowed, tree = base :=
    fun tree => Subtype.ext (singleton_parent_tree_unique vertices size tree.val base.val)
  let listing := allowedParentTreeListing vertices h allowed
  have upper : listing.elements.length ≤ 1 := by
    have bounded := listing.nodup.length_le_of_subset (fun tree _ =>
      List.mem_singleton.mpr (unique tree))
    exact bounded
  have positive : 0 < listing.elements.length := by
    have member := listing.complete base
    cases same : listing.elements with
    | nil => rw [same] at member; cases member
    | cons x rest => simp only [List.length_cons]; omega
  have exactly : listing.elements.length = 1 := by omega
  have weights : (listing.elements.map (fun tree => treeParentWeight vertices capacity tree.val)).sum =
      (listing.elements.map (fun _ => 1)).sum :=
    congrArg List.sum (List.map_congr_left (fun tree _ => singleton_parent_tree_weight vertices size capacity tree.val))
  have one : (listing.elements.map (fun _ => 1)).sum = 1 := by rw [sum_map_constant, exactly]
  exact weights.trans one

/-- Evaluate a fixed-root block of at least two vertices, including
its return factor. Summing this expression over retained roots gives
the unsigned K_B term already checked in RetainedBlockTreeSums. -/
theorem assignment_retained_tree_factor_large (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (assignment : RootAssignment V selected) (allowed : RootRetainedSet V selected)
    (r : AssignmentRoot V selected)
    (size : 2 ≤ (assignmentBlockListing vertices assignment r).elements.length) :
    assignmentRetainedTreeFactor vertices mass assignment allowed.val r =
      (2 ^ mass r.val - 1) *
        (((subtypeListing (assignmentBlockListing vertices assignment r) (fun v => allowed.val v.val)).elements.map
          (fun v => 2 ^ mass v.val.val - 1)).sum ^
            ((assignmentBlockListing vertices assignment r).elements.length - 2)) *
              2 ^ (assignmentRetainedMass vertices mass assignment allowed.val r - mass r.val) := by
  unfold assignmentRetainedTreeFactor assignmentTreeReturnWeight
  rw [sum_map_mul_right_nat]
  rw [weighted_pruefer_forbidden_parents (assignmentBlockListing vertices assignment r) size
    (fun v => 2 ^ mass v.val - 1) (fun v => allowed.val v.val) (allowed.property r.val r.property)]
  rfl

theorem assignment_retained_singleton_mass (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (assignment : RootAssignment V selected) (allowed : RootRetainedSet V selected)
    (r : AssignmentRoot V selected)
    (size : (assignmentBlockListing vertices assignment r).elements.length = 1) :
    assignmentRetainedMass vertices mass assignment allowed.val r = mass r.val := by
  let retained := subtypeListing vertices (fun v => allowed.val v ∧ assignment.owner v = r.val)
  let only : {v : V // allowed.val v ∧ assignment.owner v = r.val} :=
    ⟨r.val, allowed.property r.val r.property, assignment.fixed r.val r.property⟩
  have same : ∀ v : {v : V // allowed.val v ∧ assignment.owner v = r.val}, v.val = r.val :=
    fun v => congrArg Subtype.val (one_vertex_listing_equal (assignmentBlockListing vertices assignment r)
      size (assignmentBlockRoot assignment r) ⟨v.val, v.property.2⟩)
  let labels : LabelIso {v : V // allowed.val v ∧ assignment.owner v = r.val} Unit :=
    ⟨fun _ => (), fun _ => only, fun v => Subtype.ext (same v).symm, fun x => by cases x; rfl⟩
  have transported := weighted_sum_relabel retained unitListing labels (fun v => mass v.val)
    (fun _ => mass r.val) (fun v => congrArg mass (same v))
  exact transported.trans (Nat.add_zero _)

theorem assignment_retained_tree_factor_singleton (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (assignment : RootAssignment V selected) (allowed : RootRetainedSet V selected)
    (r : AssignmentRoot V selected)
    (size : (assignmentBlockListing vertices assignment r).elements.length = 1) :
    assignmentRetainedTreeFactor vertices mass assignment allowed.val r = 1 := by
  unfold assignmentRetainedTreeFactor assignmentTreeReturnWeight
  rw [sum_map_mul_right_nat,
    singleton_allowed_tree_sum (assignmentBlockListing vertices assignment r) size,
    assignment_retained_singleton_mass vertices mass assignment allowed r size,
    Nat.sub_self, Nat.pow_zero, Nat.mul_one]

noncomputable def assignmentClosedTreeFactor (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (assignment : RootAssignment V selected) (allowed : V → Prop)
    (r : AssignmentRoot V selected) : Nat := by
  classical
  exact if (assignmentBlockListing vertices assignment r).elements.length = 1 then 1 else
    (2 ^ mass r.val - 1) *
      (((subtypeListing (assignmentBlockListing vertices assignment r) (fun v => allowed v.val)).elements.map
        (fun v => 2 ^ mass v.val.val - 1)).sum ^
          ((assignmentBlockListing vertices assignment r).elements.length - 2)) *
            2 ^ (assignmentRetainedMass vertices mass assignment allowed r - mass r.val)

theorem assignment_retained_tree_factor_closed (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (assignment : RootAssignment V selected) (allowed : RootRetainedSet V selected)
    (r : AssignmentRoot V selected) :
    assignmentRetainedTreeFactor vertices mass assignment allowed.val r =
      assignmentClosedTreeFactor vertices mass assignment allowed.val r := by
  classical
  by_cases single : (assignmentBlockListing vertices assignment r).elements.length = 1
  · rw [assignmentClosedTreeFactor, if_pos single]
    exact assignment_retained_tree_factor_singleton vertices mass assignment allowed r single
  · have positive : 0 < (assignmentBlockListing vertices assignment r).elements.length := by
      have member := (assignmentBlockListing vertices assignment r).complete (assignmentBlockRoot assignment r)
      cases same : (assignmentBlockListing vertices assignment r).elements with
      | nil => rw [same] at member; cases member
      | cons v rest => simp only [List.length_cons]; omega
    rw [assignmentClosedTreeFactor, if_neg single]
    exact assignment_retained_tree_factor_large vertices mass assignment allowed r (by omega)

noncomputable def retainedAssignmentClosedMassTerm (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (assignment : RootAssignment V selected) (allowed : V → Prop) : Nat :=
  (((subtypeListing vertices (fun v => ¬ selected v)).elements.map
    (assignmentClosedTreeFactor vertices mass assignment allowed)).prod) *
      assignmentQuotientMass vertices mass assignment allowed

theorem retained_assignment_mass_closed (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (assignment : RootAssignment V selected) (allowed : RootRetainedSet V selected) :
    retainedAssignmentMassTerm vertices mass assignment allowed.val =
      retainedAssignmentClosedMassTerm vertices mass assignment allowed.val := by
  apply congrArg (fun n => n * assignmentQuotientMass vertices mass assignment allowed.val)
  apply congrArg List.prod
  apply List.map_congr_left
  intro r _
  exact assignment_retained_tree_factor_closed vertices mass assignment allowed r

theorem selected_mass_retained_assignments_closed (vertices : FiniteListing V) (mass : V → Nat)
    (selected : V → Prop) (proper : ∃ root, ¬ selected root) :
    (selectedPredecessorMass vertices (fun v => 2 ^ mass v - 1) selected : Int) =
      ((rootRetainedSetListing vertices selected).elements.map (fun allowed =>
        AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed.val) *
          (((rootAssignmentListing vertices selected proper).elements.map (fun assignment =>
            retainedAssignmentClosedMassTerm vertices mass assignment allowed.val)).sum : Int))).sum := by
  rw [selected_mass_retained_assignments vertices mass selected proper]
  apply congrArg List.sum
  apply List.map_congr_left
  intro allowed _
  apply congrArg (fun n : Nat => AlternatingSign
    (vertices.elements.length - selectionSize vertices.elements allowed.val) * (n : Int))
  apply congrArg List.sum
  apply List.map_congr_left
  intro assignment _
  exact retained_assignment_mass_closed vertices mass assignment allowed

end ReducibleFlow.Formal

