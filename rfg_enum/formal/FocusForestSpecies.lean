module
public import FocusTreeRelabeling
public import PartitionBlockChoices

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem all_assignment_unrooted_sum_nat (vertices : FiniteListing V) (base : V)
    (weight : AllRootAssignments V → Nat) :
    ((predicateListing vertices.elements vertices.complete).elements.map (fun selected =>
      ((globalRootAssignmentListing vertices base selected).elements.map (fun assignment =>
        weight ⟨selected, assignment⟩)).sum)).sum =
      ((unrootedPartitionListing vertices).elements.map (fun partition =>
        ((unrootedPartitionRootsListing vertices base partition).elements.map (fun roots =>
          weight (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)))).sum)).sum := by
  have source := weighted_sigma_sum (predicateListing vertices.elements vertices.complete)
    (globalRootAssignmentListing vertices base) weight
  have target := weighted_sigma_sum (unrootedPartitionListing vertices)
    (unrootedPartitionRootsListing vertices base) (fun choices : UnrootedRootedChoices V =>
      weight (partitionMapAssignment (partitionChoicesRootedMap choices)))
  have moved := weighted_sum_relabel (allRootAssignmentListing vertices base)
    (unrootedRootedChoicesListing vertices base) (allAssignmentsUnrootedLabels V) weight
    (fun choices => weight (partitionMapAssignment (partitionChoicesRootedMap choices)))
    (fun choices => congrArg weight ((allAssignmentsUnrootedLabels V).left_inverse choices).symm)
  exact source.symm.trans (moved.trans target)

theorem chosen_assignment_weighted_tree (vertices : FiniteListing V) (partition : Setoid V)
    (roots : UnrootedPartitionRoots partition) (r : ChosenPartitionRoot partition roots) :
    weightedFocusTreeCount (assignmentBlockListing vertices
      (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)).snd r)
      (assignmentBlockRoot (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)).snd r) =
      weightedFocusTreeCount (partitionBlockListing vertices partition (Quotient.mk partition r.val))
        (rootsToBlockSystem partition roots (Quotient.mk partition r.val)) := by
  apply weighted_focus_tree_count_relabel _ _ (chosenAssignmentBlockLabels partition roots r)
  apply Subtype.ext
  exact (congrArg Subtype.val ((chosenPartitionRootLabels partition roots).left_inverse r)).symm

theorem chosen_assignment_tree_product (vertices : FiniteListing V) (partition : Setoid V)
    (roots : UnrootedPartitionRoots partition) :
    ((subtypeListing vertices (fun v => ¬ v ≠ roots.val v)).elements.map (fun r =>
      weightedFocusTreeCount (assignmentBlockListing vertices
        (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)).snd r)
        (assignmentBlockRoot (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)).snd r))).prod =
      ((quotientListing vertices partition).elements.map (fun block =>
        weightedFocusTreeCount (partitionBlockListing vertices partition block)
          (rootsToBlockSystem partition roots block))).prod :=
  weighted_product_relabel (subtypeListing vertices (fun v => ¬ v ≠ roots.val v))
    (quotientListing vertices partition) (chosenPartitionRootLabels partition roots)
    (fun r => weightedFocusTreeCount (assignmentBlockListing vertices
      (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)).snd r)
      (assignmentBlockRoot (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)).snd r))
    (fun block => weightedFocusTreeCount (partitionBlockListing vertices partition block)
      (rootsToBlockSystem partition roots block)) (chosen_assignment_weighted_tree vertices partition roots)

theorem weighted_focus_tree_root_sum (vertices : FiniteListing V) :
    (vertices.elements.map (fun root => weightedFocusTreeCount vertices root)).sum =
      FocusTreeNumber vertices.elements.length := by
  cases values : vertices.elements with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, FocusTreeNumber]
  | cons h rest =>
    have constant : (vertices.elements.map (fun root => weightedFocusTreeCount vertices root)).sum =
        (vertices.elements.map (fun _ => weightedFocusTreeCount vertices h)).sum :=
      congrArg List.sum (List.map_congr_left (fun root _ => weighted_focus_tree_root_independent vertices root h))
    simpa only [values] using constant.trans
      ((sum_map_constant vertices.elements (weightedFocusTreeCount vertices h)).trans
        (weighted_focus_pointed_tree_by_size vertices h))

theorem partition_rooted_tree_sum (vertices : FiniteListing V) (base : V) (partition : Setoid V) :
    ((unrootedPartitionRootsListing vertices base partition).elements.map (fun roots : UnrootedPartitionRoots partition =>
      ((subtypeListing vertices (fun v => ¬ v ≠ roots.val v)).elements.map (fun r =>
        weightedFocusTreeCount (assignmentBlockListing vertices
          (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)).snd r)
          (assignmentBlockRoot (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)).snd r))).prod)).sum =
      ((quotientListing vertices partition).elements.map (fun block =>
        FocusTreeNumber (partitionBlockListing vertices partition block).elements.length)).prod := by
  have changed := congrArg List.sum (List.map_congr_left
    (l := (unrootedPartitionRootsListing vertices base partition).elements)
    (fun roots _ => chosen_assignment_tree_product vertices partition roots))
  have independent := unrooted_root_sum_independent vertices base partition
    (fun block root => weightedFocusTreeCount (partitionBlockListing vertices partition block) root)
  refine changed.trans (independent.trans ?_)
  exact congrArg List.prod (List.map_congr_left (fun block _ =>
    weighted_focus_tree_root_sum (partitionBlockListing vertices partition block)))

/-- The exponential assembly rule on actual focus forests: sum over unordered
partitions, with one independently rooted, branch-decorated tree in each block. -/
theorem focus_assembly_unrooted_tree_sum (vertices : FiniteListing V) (base : V) :
    finiteCardinality ⟨focusAssemblyListing vertices⟩ =
      ((unrootedPartitionListing vertices).elements.map (fun partition =>
        ((quotientListing vertices partition).elements.map (fun block =>
          FocusTreeNumber (partitionBlockListing vertices partition block).elements.length)).prod)).sum := by
  rw [focus_assembly_component_product vertices base]
  have moved := all_assignment_unrooted_sum_nat vertices base (fun choices : AllRootAssignments V =>
    ((subtypeListing vertices (fun v => ¬ choices.fst v)).elements.map (fun r =>
      weightedFocusTreeCount (assignmentBlockListing vertices choices.snd r)
        (assignmentBlockRoot choices.snd r))).prod)
  refine moved.trans ?_
  exact congrArg List.sum (List.map_congr_left (fun partition _ =>
    partition_rooted_tree_sum vertices base partition))

end ReducibleFlow.Formal

