module
public import StandaloneValidHeaderSubsets
public import StandaloneUnlabeledCfgSubsetLoops
public import FiberSelectionVectorRealization

@[expose] public section

/-! Every actually emitted Cartesian choice has an original position
subset and its exact complement. In particular every assembly child is
strictly smaller than the input, even when no mass is selected. -/
namespace ReducibleFlow.Formal

theorem standalone_valid_header_subs_rows_positions (rows : List (Nat × Nat))
    (choice : List Nat × Nat) (member : choice ∈ standaloneValidHeaderSubsRows rows) :
    choice.fst ∈ standaloneUnlabeledCounterSubsets rows := by
  induction rows generalizing choice with
  | nil =>
    have same := List.mem_singleton.mp member
    subst choice
    exact List.mem_singleton.mpr rfl
  | cons head rows ih =>
    obtain ⟨selected, bounded, emitted⟩ := List.mem_flatMap.mp member
    obtain ⟨rest, retained, same⟩ := List.mem_map.mp emitted
    subst choice
    apply List.mem_flatMap.mpr
    refine ⟨rest.fst, ih rest retained, ?_⟩
    exact List.mem_map.mpr ⟨⟨selected, List.mem_range.mp bounded⟩,
      List.mem_finRange _, rfl⟩

theorem standalone_valid_header_choice_original_positions (weights : List Nat)
    (choice : List Nat × Nat) (member : choice ∈ standaloneValidHeaderSubs weights) :
    ∃ selected : Fin weights.length → Prop,
      choice.fst = sortedMassList
        ((subtypeListing (finListing weights.length) selected).elements.map
          (fun i => weights[i.val.val]'i.val.isLt)) ∧
      standaloneValidHeaderSubtract weights choice.fst = sortedMassList
        ((subtypeListing (finListing weights.length) (fun i => ¬ selected i)).elements.map
          (fun i => weights[i.val.val]'i.val.isLt)) := by
  have old : choice.fst ∈ standaloneUnlabeledMsSubs weights := by
    exact List.mem_map.mpr ⟨choice.fst,
      standalone_valid_header_subs_rows_positions _ choice member,
      standalone_valid_header_subs_emitted_sorted weights choice member⟩
  obtain ⟨counts, same⟩ := (standalone_unlabeled_ms_subs_support weights choice.fst).mp old
  obtain ⟨selected, realization⟩ := fiber_selection_vector_surjective
    (finListing weights.length) (massValueTag weights) counts
  have retained := retained_mass_histogram_sorted (finListing weights.length)
    (massValueClassListing weights) (massValueTag weights) Subtype.val selected
  rw [realization] at retained
  have actual : choice.fst = sortedMassList
      ((subtypeListing (finListing weights.length) selected).elements.map
        (fun i => weights[i.val.val]'i.val.isLt)) := same.symm.trans retained.symm
  refine ⟨selected, actual, ?_⟩
  rw [standalone_valid_header_subtract_exact, actual]
  exact (compact_counter_remainder_actual weights selected).symm

theorem standalone_valid_header_choice_length_split (weights : List Nat)
    (choice : List Nat × Nat) (member : choice ∈ standaloneValidHeaderSubs weights) :
    choice.fst.length + (standaloneValidHeaderSubtract weights choice.fst).length = weights.length := by
  obtain ⟨selected, retained, remainder⟩ :=
    standalone_valid_header_choice_original_positions weights choice member
  rw [remainder, retained, sorted_mass_list_length, sorted_mass_list_length,
    List.length_map, List.length_map]
  exact (subset_and_complement_size (finListing weights.length) selected).trans
    (fin_listing_length _)

theorem standalone_valid_header_assembly_child_strict (head : Nat) (tail : List Nat)
    (choice : List Nat × List Nat × Nat)
    (member : choice ∈ standaloneValidHeaderSubsetPairs tail) :
    choice.snd.fst.length < (head :: tail).length := by
  obtain ⟨selected, emitted, same⟩ := List.mem_map.mp member
  subst choice
  have split := standalone_valid_header_choice_length_split tail selected emitted
  simp only [List.length_cons]
  omega

theorem standalone_valid_header_choice_mass_bound (weights : List Nat)
    (choice : List Nat × Nat) (member : choice ∈ standaloneValidHeaderSubs weights) :
    choice.fst.sum ≤ weights.sum := by
  classical
  obtain ⟨selected, retained, _⟩ :=
    standalone_valid_header_choice_original_positions weights choice member
  rw [retained, sorted_mass_list_total, weighted_subtype_sum (finListing weights.length) selected
    (fun i => weights[i.val]'i.isLt)]
  have bounded := sum_map_weight_le (finListing weights.length).elements
    (fun i => if selected i then weights[i.val]'i.isLt else 0)
    (fun i => weights[i.val]'i.isLt) (fun i _ => by split <;> omega)
  rw [indexed_mass_values] at bounded
  exact bounded

end ReducibleFlow.Formal

