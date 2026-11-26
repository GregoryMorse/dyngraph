module
public import StandaloneUnlabeledCfgMultisets

@[expose] public section

/-! Exact selected-key Counter product in `_ms_choice`, and complete
standalone subset/remainder loops with their actual binomial factors. -/
namespace ReducibleFlow.Formal

def standaloneUnlabeledMsChoice (word selected : List Nat) : Nat :=
  ((uniqueTermKeys selected).map (fun length =>
    Binomial (word.count length) (selected.count length))).prod

def standaloneUnlabeledMsSub (word selected : List Nat) : List Nat :=
  compactMassRemainder word selected

theorem standalone_unlabeled_ms_sub_count (word selected : List Nat) (length : Nat) :
    (standaloneUnlabeledMsSub word selected).count length = word.count length - selected.count length := by
  unfold standaloneUnlabeledMsSub compactMassRemainder
  rw [(sorted_mass_list_permutation _).count_eq, expand_mass_histogram_count]
  by_cases present : length ∈ word
  · have masks :
        ((sortedMassValues word).map (fun c =>
          if id c = length then word.count c - selected.count c else 0)) =
        (sortedMassValues word).map (fun c =>
          if c = length then word.count length - selected.count length else 0) := by
      apply List.map_congr_left
      intro c _
      by_cases same : c = length
      · subst c; rfl
      · simp only [id_eq, same, ite_false]
    rw [masks]
    exact sum_map_single_weight (sorted_mass_values_nodup word) length
      ((mem_sorted_mass_values word).mpr present) _
  · have masks :
        ((sortedMassValues word).map (fun c =>
          if id c = length then word.count c - selected.count c else 0)) =
        (sortedMassValues word).map (fun _ => 0) := by
      apply List.map_congr_left
      intro c member
      exact ite_eq_right (fun same : id c = length =>
        present (same ▸ (mem_sorted_mass_values word).mp member))
    rw [masks, sum_map_zero_weights, List.count_eq_zero_of_not_mem present, Nat.zero_sub]

theorem standalone_unlabeled_ms_selected_support (word : List Nat)
    (counts : FiberSelectionVector (finListing word.length) (massValueTag word))
    (length : Nat) (member : length ∈
      histogramSelectedTuple (finListing word.length) (massValueClassListing word)
        (massValueTag word) Subtype.val counts) : length ∈ word := by
  apply Classical.byContradiction
  intro absent
  have zero :
      (histogramSelectedTuple (finListing word.length) (massValueClassListing word)
        (massValueTag word) Subtype.val counts).count length = 0 := by
    unfold histogramSelectedTuple
    rw [(sorted_mass_list_permutation _).count_eq, expand_mass_histogram_count]
    have masks :
        ((massValueClassListing word).elements.map (fun c =>
          if c.val = length then (counts c).val else 0)) =
        (massValueClassListing word).elements.map (fun _ => 0) := by
      apply List.map_congr_left
      intro c _
      exact ite_eq_right (fun same : c.val = length => absent (same ▸ c.property))
    rw [masks, sum_map_zero_weights]
  exact (Nat.ne_of_gt (List.count_pos_iff.mpr member)) zero

theorem standalone_unlabeled_ms_choice_keys (word selected keys : List Nat)
    (unique : keys.Nodup) (supported : ∀ length, length ∈ selected → length ∈ keys) :
    standaloneUnlabeledMsChoice word selected =
      (keys.map (fun length =>
        Binomial (word.count length) (selected.count length))).prod := by
  let selectedKeys := keys.filter (fun length => decide (selected.count length ≠ 0))
  have selectedUnique : selectedKeys.Nodup := List.Pairwise.filter _ unique
  have permutation : (uniqueTermKeys selected).Perm selectedKeys := by
    apply (List.perm_ext_iff_of_nodup (unique_term_keys_nodup selected) selectedUnique).mpr
    intro length
    rw [mem_unique_term_keys]
    constructor
    · intro present
      exact List.mem_filter.mpr ⟨supported length present,
        decide_eq_true_iff.mpr (Nat.ne_of_gt (List.count_pos_iff.mpr present))⟩
    · intro present
      exact List.count_pos_iff.mp (Nat.pos_of_ne_zero (decide_eq_true_iff.mp (List.mem_filter.mp present).2))
  have moved := permutation_product_nat
    (permutation.map (fun length => Binomial (word.count length) (selected.count length)))
  have completed : ∀ labels : List Nat,
      ((labels.filter (fun length => decide (selected.count length ≠ 0))).map
        (fun length => Binomial (word.count length) (selected.count length))).prod =
      (labels.map (fun length => Binomial (word.count length) (selected.count length))).prod := by
    intro labels
    induction labels with
    | nil => rfl
    | cons length labels ih =>
      by_cases zero : selected.count length = 0
      · simp only [List.filter_cons, zero, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ite_false, List.map_cons, List.prod_cons,
          binomial_zero_column, Nat.one_mul, ih]
      · simp only [List.filter_cons, zero, ne_eq, not_false_eq_true, decide_true,
          ite_true, List.map_cons, List.prod_cons, ih]
  exact moved.trans (completed _)

theorem standalone_unlabeled_ms_choice_available (word selected : List Nat)
    (supported : ∀ length, length ∈ selected → length ∈ word) :
    standaloneUnlabeledMsChoice word selected =
      ((sortedMassValues word).map (fun length =>
        Binomial (word.count length) (selected.count length))).prod :=
  standalone_unlabeled_ms_choice_keys word selected _ (sorted_mass_values_nodup word)
    (fun length member => (mem_sorted_mass_values word).mpr (supported length member))

theorem standalone_unlabeled_ms_subs_count_bound (word selected : List Nat)
    (member : selected ∈ standaloneUnlabeledMsSubs word) (length : Nat) :
    selected.count length ≤ word.count length := by
  obtain ⟨counts, same⟩ := (standalone_unlabeled_ms_subs_support word selected).mp member
  subst selected
  by_cases present : length ∈ word
  · let c : MassValueClass word := ⟨length, present⟩
    have actual := mass_histogram_selected_tuple_count word counts c
    have bounded := Nat.le_of_lt_succ (counts c).isLt
    exact Nat.le_trans (Nat.le_of_eq actual)
      (Nat.le_trans bounded (Nat.le_of_eq (mass_value_tag_fiber_size word c)))
  · have absent : length ∉ histogramSelectedTuple (finListing word.length)
        (massValueClassListing word) (massValueTag word) Subtype.val counts :=
      fun selected => present (standalone_unlabeled_ms_selected_support word counts length selected)
    rw [List.count_eq_zero_of_not_mem absent]
    exact Nat.zero_le _

theorem standalone_unlabeled_ms_choice_vector (word : List Nat)
    (counts : FiberSelectionVector (finListing word.length) (massValueTag word)) :
    (standaloneUnlabeledMsChoice word
      (histogramSelectedTuple (finListing word.length) (massValueClassListing word)
        (massValueTag word) Subtype.val counts) : Int) =
      ((massValueClassListing word).elements.map (fun c =>
        (Binomial (tagFiberListing (finListing word.length) (massValueTag word) c).elements.length
          (counts c).val : Int))).prod := by
  rw [standalone_unlabeled_ms_choice_available _ _
    (standalone_unlabeled_ms_selected_support word counts), ← mass_value_class_values word,
    List.map_map, product_map_nat_cast]
  apply congrArg (fun rows : List Nat => (rows.prod : Int))
  apply List.map_congr_left
  intro c _
  dsimp only [Function.comp_apply]
  rw [mass_histogram_selected_tuple_count]
  exact congrArg (fun available => Binomial available (counts c).val)
    (mass_value_tag_fiber_size word c).symm

theorem standalone_unlabeled_ms_sub_vector (word : List Nat)
    (counts : FiberSelectionVector (finListing word.length) (massValueTag word)) :
    standaloneUnlabeledMsSub word
      (histogramSelectedTuple (finListing word.length) (massValueClassListing word)
        (massValueTag word) Subtype.val counts) =
      histogramRemainderTuple (finListing word.length) (massValueClassListing word)
        (massValueTag word) Subtype.val counts :=
  (mass_histogram_counter_remainder word counts).symm

theorem standalone_unlabeled_ms_sub_actual (word : List Nat) (allowed : Fin word.length → Prop) :
    standaloneUnlabeledMsSub word
      (sortedMassList ((subtypeListing (finListing word.length) allowed).elements.map
        (fun i => word[i.val.val]'i.val.isLt))) =
      sortedMassList ((subtypeListing (finListing word.length) (fun i => ¬ allowed i)).elements.map
        (fun i => word[i.val.val]'i.val.isLt)) :=
  (compact_counter_remainder_actual word allowed).symm

/-- Every actual standalone selected tuple is visited once. Its selected-
key Counter factor counts every original position subset, with the exact
complement tuple, for arbitrary signed observations of BOTH states. -/
theorem standalone_unlabeled_whole_subset_loop (word : List Nat)
    (value : List Nat → List Nat → Int) :
    ((standaloneUnlabeledMsSubs word).map (fun selected =>
      (standaloneUnlabeledMsChoice word selected : Int) *
        value selected (standaloneUnlabeledMsSub word selected))).sum =
      ((predicateListing (finListing word.length).elements (finListing word.length).complete).elements.map
        (fun allowed => value
          (sortedMassList ((subtypeListing (finListing word.length) allowed).elements.map
            (fun i => word[i.val.val]'i.val.isLt)))
          (sortedMassList ((subtypeListing (finListing word.length) (fun i => ¬ allowed i)).elements.map
            (fun i => word[i.val.val]'i.val.isLt))))).sum := by
  classical
  rw [standalone_unlabeled_ms_subs_whole_vectors, List.map_map]
  let actual := histogramChoiceVectorListing
    (fun c : MassValueClass word =>
      (tagFiberListing (finListing word.length) (massValueTag word) c).elements.length)
    (massValueClassListing word)
  let original := fiberSelectionVectorListing (finListing word.length)
    (massValueClassListing word) (massValueTag word)
  let observation := fun counts : FiberSelectionVector (finListing word.length) (massValueTag word) =>
    ((massValueClassListing word).elements.map (fun c =>
      (Binomial (tagFiberListing (finListing word.length) (massValueTag word) c).elements.length
        (counts c).val : Int))).prod *
      value (histogramSelectedTuple (finListing word.length) (massValueClassListing word)
        (massValueTag word) Subtype.val counts)
        (histogramRemainderTuple (finListing word.length) (massValueClassListing word)
          (massValueTag word) Subtype.val counts)
  have normalized :
      (actual.elements.map (fun counts =>
        (standaloneUnlabeledMsChoice word
          (histogramSelectedTuple (finListing word.length) (massValueClassListing word)
            (massValueTag word) Subtype.val counts) : Int) *
        value (histogramSelectedTuple (finListing word.length) (massValueClassListing word)
          (massValueTag word) Subtype.val counts)
          (standaloneUnlabeledMsSub word
            (histogramSelectedTuple (finListing word.length) (massValueClassListing word)
              (massValueTag word) Subtype.val counts)))).sum =
        (actual.elements.map observation).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro counts _
    rw [standalone_unlabeled_ms_choice_vector, standalone_unlabeled_ms_sub_vector]
  have moved := weighted_sum_relabel_integer actual original
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩
    observation observation (fun _ => rfl)
  exact normalized.trans (moved.trans
    (selected_remainder_binomial_sum (finListing word.length) (massValueClassListing word)
      (massValueTag word) Subtype.val value).symm)

end ReducibleFlow.Formal

