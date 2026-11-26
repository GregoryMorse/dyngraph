module
public import CoefficientSupport

@[expose] public section

namespace ReducibleFlow.Formal

open Classical

def compactMassRemainder (weights selected : List Nat) : List Nat :=
  sortedMassList (expandMassHistogram (sortedMassValues weights) id
    (fun w => weights.count w - selected.count w))

theorem mass_histogram_selected_tuple_count (weights : List Nat)
    (counts : FiberSelectionVector (finListing weights.length) (massValueTag weights))
    (w : MassValueClass weights) :
    (histogramSelectedTuple (finListing weights.length) (massValueClassListing weights)
      (massValueTag weights) Subtype.val counts).count w.val = (counts w).val := by
  unfold histogramSelectedTuple
  rw [(sorted_mass_list_permutation _).count_eq, expand_mass_histogram_count]
  have masks : (fun c : MassValueClass weights => if c.val = w.val then (counts c).val else 0) =
      (fun c => if c = w then (counts w).val else 0) := by
    funext c
    by_cases same : c = w
    · subst c; rw [if_pos rfl, if_pos rfl]
    · have different : c.val ≠ w.val := fun equal => same (Subtype.ext equal)
      rw [if_neg different, if_neg same]
  rw [masks]
  exact sum_map_single_weight (massValueClassListing weights).nodup w
    ((massValueClassListing weights).complete w) _

theorem mass_histogram_counter_remainder (weights : List Nat)
    (counts : FiberSelectionVector (finListing weights.length) (massValueTag weights)) :
    histogramRemainderTuple (finListing weights.length) (massValueClassListing weights)
      (massValueTag weights) Subtype.val counts =
      compactMassRemainder weights (histogramSelectedTuple (finListing weights.length)
        (massValueClassListing weights) (massValueTag weights) Subtype.val counts) := by
  unfold histogramRemainderTuple compactMassRemainder
  apply congrArg sortedMassList
  rw [← mass_value_class_values weights]
  unfold expandMassHistogram
  rw [List.flatMap_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro w _
  dsimp only
  apply congrArg (fun n => List.replicate n w.val)
  have available := congrArg (fun n => n - (counts w).val) (mass_value_tag_fiber_size weights w)
  have selected := congrArg (fun n => weights.count w.val - n)
    (mass_histogram_selected_tuple_count weights counts w).symm
  exact available.trans selected

/-- Counter subtraction returns exactly the unselected input positions,
not merely a tuple with the correct total mass. -/
theorem compact_counter_remainder_actual (weights : List Nat) (allowed : Fin weights.length → Prop) :
    sortedMassList ((subtypeListing (finListing weights.length) (fun i => ¬ allowed i)).elements.map
        (fun i => weights[i.val.val]'i.val.isLt)) =
      compactMassRemainder weights (sortedMassList
        ((subtypeListing (finListing weights.length) allowed).elements.map
          (fun i => weights[i.val.val]'i.val.isLt))) := by
  have remainder := complement_mass_histogram_sorted (finListing weights.length)
    (massValueClassListing weights) (massValueTag weights) Subtype.val allowed
  have counter := mass_histogram_counter_remainder weights
    (fiberSelectionVector (finListing weights.length) (massValueTag weights) allowed)
  have selected := retained_mass_histogram_sorted (finListing weights.length)
    (massValueClassListing weights) (massValueTag weights) Subtype.val allowed
  exact remainder.trans (counter.trans (congrArg (compactMassRemainder weights) selected.symm))

def compactMassSubsetPairs (weights : List Nat) : List (List Nat × List Nat × Nat) :=
  (compactMassSubsetChoices weights).map (fun choice =>
    (sortedMassList choice.fst, compactMassRemainder weights (sortedMassList choice.fst), choice.snd))

/-- The concrete multiset subset-and-remainder loop preserves every
weighted evaluation of the two states with its binomial multiplicity. -/
theorem compact_mass_subset_pairs_sum (weights : List Nat) (value : List Nat → List Nat → Int) :
    ((predicateListing (finListing weights.length).elements (finListing weights.length).complete).elements.map
      (fun allowed => value
        (sortedMassList ((subtypeListing (finListing weights.length) allowed).elements.map
          (fun i => weights[i.val.val]'i.val.isLt)))
        (sortedMassList ((subtypeListing (finListing weights.length) (fun i => ¬ allowed i)).elements.map
          (fun i => weights[i.val.val]'i.val.isLt))))).sum =
      ((compactMassSubsetPairs weights).map (fun choice =>
        (choice.snd.snd : Int) * value choice.fst choice.snd.fst)).sum := by
  have enumeration := compact_mass_subset_choices_sum weights
    (fun selected => value selected (compactMassRemainder weights selected))
  refine Eq.trans ?_ (enumeration.trans ?_)
  · apply congrArg List.sum
    apply List.map_congr_left
    intro allowed _
    rw [compact_counter_remainder_actual weights allowed]
  · unfold compactMassSubsetPairs
    rw [List.map_map]
    rfl

end ReducibleFlow.Formal

