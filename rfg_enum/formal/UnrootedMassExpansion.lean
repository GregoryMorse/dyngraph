module
public import UnrootedPartitionListings
public import HamiltonianStructure

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def predecessorSieveSign (vertices : FiniteListing V) (selected : V → Prop) : Int :=
  if selectionSize vertices.elements selected = 0 then 0 else
    AlternatingSign (selectionSize vertices.elements selected + 1)

noncomputable def assignmentInnerSieve (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (assignment : RootAssignment V selected) : Int :=
  ((rootRetainedSetListing vertices selected).elements.map (fun allowed =>
    AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed.val) *
      (retainedAssignmentClosedMassTerm vertices mass assignment allowed.val : Int))).sum

noncomputable def assignmentSieveTerm (vertices : FiniteListing V) (mass : V → Nat)
    (choices : AllRootAssignments V) : Int :=
  predecessorSieveSign vertices choices.fst * assignmentInnerSieve vertices mass choices.snd

theorem selected_mass_global_assignment_sieve (vertices : FiniteListing V) (base : V) (mass : V → Nat)
    (selected : V → Prop) (proper : ∃ root, ¬ selected root) :
    (selectedPredecessorMass vertices (fun v => 2 ^ mass v - 1) selected : Int) =
      ((globalRootAssignmentListing vertices base selected).elements.map
        (assignmentInnerSieve vertices mass)).sum := by
  rw [selected_mass_retained_assignments_closed vertices mass selected proper]
  have rows : ∀ allowed : RootRetainedSet V selected,
      AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed.val) *
        (((rootAssignmentListing vertices selected proper).elements.map (fun assignment =>
          retainedAssignmentClosedMassTerm vertices mass assignment allowed.val)).sum : Int) =
      ((rootAssignmentListing vertices selected proper).elements.map (fun assignment =>
        AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed.val) *
          (retainedAssignmentClosedMassTerm vertices mass assignment allowed.val : Int))).sum := by
    intro allowed
    rw [← sum_map_nat_cast, sum_map_mul_left_integer]
  have changed := congrArg List.sum (List.map_congr_left
    (l := (rootRetainedSetListing vertices selected).elements) (fun allowed _ => rows allowed))
  have exchanged := sum_map_exchange_integer (rootRetainedSetListing vertices selected).elements
    (rootAssignmentListing vertices selected proper).elements (fun allowed assignment =>
      AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed.val) *
        (retainedAssignmentClosedMassTerm vertices mass assignment allowed.val : Int))
  exact changed.trans (exchanged.trans (global_assignment_listing_sum vertices base selected proper _).symm)

theorem nonproper_assignment_listing_empty (vertices : FiniteListing V) (base : V)
    (selected : V → Prop) (nonproper : ¬ ∃ root, ¬ selected root) :
    (globalRootAssignmentListing vertices base selected).elements = [] := by
  cases same : (globalRootAssignmentListing vertices base selected).elements with
  | nil => rfl
  | cons assignment rest => exact False.elim (nonproper (assignment_has_root base assignment))

theorem nonproper_selected_all (selected : V → Prop) (nonproper : ¬ ∃ root, ¬ selected root) :
    selected = fun _ => True := by
  funext v
  apply propext
  exact ⟨fun _ => True.intro, fun _ => Classical.byContradiction (fun root => nonproper ⟨v, root⟩)⟩

theorem full_selected_sieve_sign (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length) :
    predecessorSieveSign vertices (fun _ => True) = AlternatingSign (vertices.elements.length + 1) := by
  have count : selectionSize vertices.elements (fun _ => True) = vertices.elements.length := by
    simp [selectionSize]
  unfold predecessorSieveSign
  rw [count, if_neg (by omega)]

theorem selected_assignment_sieve_split (vertices : FiniteListing V) (base : V) (mass : V → Nat)
    (size : 2 ≤ vertices.elements.length) (selected : V → Prop) :
    predecessorSieveSign vertices selected *
      (selectedPredecessorMass vertices (fun v => 2 ^ mass v - 1) selected : Int) =
      (if selected = (fun _ => True) then
        AlternatingSign (vertices.elements.length + 1) *
          (selectedPredecessorMass vertices (fun v => 2 ^ mass v - 1) (fun _ => True) : Int) else 0) +
        ((globalRootAssignmentListing vertices base selected).elements.map (fun assignment =>
          assignmentSieveTerm vertices mass ⟨selected, assignment⟩)).sum := by
  by_cases proper : ∃ root, ¬ selected root
  · have notFull : selected ≠ (fun _ => True) := by
      intro full
      obtain ⟨root, absent⟩ := proper
      exact absent (full.symm ▸ True.intro)
    rw [if_neg notFull, Int.zero_add, selected_mass_global_assignment_sieve vertices base mass selected proper]
    exact (sum_map_mul_left_integer _ _ _).symm
  · have full := nonproper_selected_all selected proper
    rw [nonproper_assignment_listing_empty vertices base selected proper, List.map_nil, List.sum_nil, Int.add_zero]
    rw [full, if_pos rfl, full_selected_sieve_sign vertices size]

/-- Full actual graph mass as a cycle contribution plus a recursion over
unordered partitions with retained roots. All block tree factors in the
partition sum are explicit closed expressions. The further K_B mass
grouping and factorial evaluation are separate remaining steps. -/
theorem unpointed_mass_unrooted_expansion (vertices : FiniteListing V) (base : V) (mass : V → Nat)
    (size : 2 ≤ vertices.elements.length) :
    (unpointedHeaderMass vertices (fun v => 2 ^ mass v - 1) : Int) =
      AlternatingSign (vertices.elements.length + 1) *
        ((finiteCardinality ⟨selectedHeaderGraphListing vertices (fun _ => True)⟩ *
          (vertices.elements.map (fun v => 2 ^ mass v - 1)).prod : Nat) : Int) +
      ((unrootedPartitionListing vertices).elements.map (fun partition =>
        ((unrootedPartitionRootsListing vertices base partition).elements.map (fun roots =>
          assignmentSieveTerm vertices mass
            (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)))).sum)).sum := by
  rw [unpointed_header_mass_outer_sieve vertices (fun v => 2 ^ mass v - 1) size]
  let predicates := predicateListing vertices.elements vertices.complete
  have predicateElements : predicates.elements = predicateCandidates vertices.elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup vertices.nodup)
  have split : ((predicateCandidates vertices.elements).map (fun selected =>
      predecessorSieveSign vertices selected *
        (selectedPredecessorMass vertices (fun v => 2 ^ mass v - 1) selected : Int))).sum =
      (predicates.elements.map (fun selected =>
        (if selected = (fun _ => True) then AlternatingSign (vertices.elements.length + 1) *
          (selectedPredecessorMass vertices (fun v => 2 ^ mass v - 1) (fun _ => True) : Int) else 0) +
        ((globalRootAssignmentListing vertices base selected).elements.map (fun assignment =>
          assignmentSieveTerm vertices mass ⟨selected, assignment⟩)).sum)).sum := by
    rw [predicateElements]
    exact congrArg List.sum (List.map_congr_left (fun selected _ => selected_assignment_sieve_split vertices base mass size selected))
  refine split.trans ?_
  rw [sum_map_add_integer,
    sum_map_single_integer predicates.nodup (fun _ => True) (predicates.complete _) _,
    all_selected_mass_count vertices size, all_assignment_unrooted_sum vertices base]

end ReducibleFlow.Formal

