module
public import CounterRemainders

@[expose] public section

/-! Literal tail-before-multiplicity recursion in the supplied standalone
`_ms_subs`. The final sort and every zero/full multiplicity are retained.
The whole source list is identified with the existing complete selection
vector listing; its order is proved directly, without replacing the loop. -/
namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

def standaloneUnlabeledCounterSubsets : List (Nat × Nat) → List (List Nat)
  | [] => [[]]
  | (length, available) :: rows =>
      (standaloneUnlabeledCounterSubsets rows).flatMap (fun rest =>
        (List.finRange (available + 1)).map (fun selected =>
          List.replicate selected.val length ++ rest))

def standaloneUnlabeledMsSubs (word : List Nat) : List (List Nat) :=
  (standaloneUnlabeledCounterSubsets (massCounterRows word)).map sortedMassList

theorem standalone_unlabeled_counter_subsets_vectors [DecidableEq C]
    (available mass : C → Nat) (labels : List C) (unique : labels.Nodup) :
    standaloneUnlabeledCounterSubsets (labels.map (fun c => (mass c, available c))) =
      (histogramChoiceVectors available labels).map (fun counts =>
        expandMassHistogram labels mass (fun c => (counts c).val)) := by
  induction labels with
  | nil => rfl
  | cons c labels ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    simp only [List.map_cons, standaloneUnlabeledCounterSubsets, ih tail,
      histogramChoiceVectors, piCandidates, List.flatMap_map, List.map_flatMap,
      List.map_map]
    rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro counts _
    apply List.map_congr_left
    intro selected _
    exact (expand_histogram_pi_set available mass counts c selected labels fresh).symm

theorem standalone_unlabeled_ms_subs_whole_vectors (word : List Nat) :
    standaloneUnlabeledMsSubs word =
      (histogramChoiceVectorListing
        (fun c : MassValueClass word =>
          (tagFiberListing (finListing word.length) (massValueTag word) c).elements.length)
        (massValueClassListing word)).elements.map (fun counts =>
          histogramSelectedTuple (finListing word.length) (massValueClassListing word)
            (massValueTag word) Subtype.val counts) := by
  classical
  unfold standaloneUnlabeledMsSubs
  rw [← mass_counter_class_rows word,
    standalone_unlabeled_counter_subsets_vectors _ _ _ (massValueClassListing word).nodup,
    List.map_map]
  rfl

theorem standalone_unlabeled_ms_selected_injective (word : List Nat)
    (first second : FiberSelectionVector (finListing word.length) (massValueTag word))
    (same : histogramSelectedTuple (finListing word.length) (massValueClassListing word)
        (massValueTag word) Subtype.val first =
      histogramSelectedTuple (finListing word.length) (massValueClassListing word)
        (massValueTag word) Subtype.val second) : first = second := by
  funext c
  apply Fin.ext
  have counts := congrArg (fun selected => selected.count c.val) same
  rw [mass_histogram_selected_tuple_count, mass_histogram_selected_tuple_count] at counts
  exact counts

theorem standalone_unlabeled_ms_subs_nodup (word : List Nat) :
    (standaloneUnlabeledMsSubs word).Nodup := by
  classical
  rw [standalone_unlabeled_ms_subs_whole_vectors]
  apply nodup_map_on (histogramChoiceVectorListing _ _).nodup
  intro first _ second _ same
  exact standalone_unlabeled_ms_selected_injective word first second same

theorem standalone_unlabeled_ms_subs_support (word selected : List Nat) :
    selected ∈ standaloneUnlabeledMsSubs word ↔
      ∃ counts : FiberSelectionVector (finListing word.length) (massValueTag word),
        histogramSelectedTuple (finListing word.length) (massValueClassListing word)
          (massValueTag word) Subtype.val counts = selected := by
  classical
  rw [standalone_unlabeled_ms_subs_whole_vectors]
  constructor
  · intro member
    obtain ⟨counts, _, same⟩ := List.mem_map.mp member
    exact ⟨counts, same⟩
  · rintro ⟨counts, same⟩
    exact List.mem_map.mpr ⟨counts, (histogramChoiceVectorListing _ _).complete counts, same⟩

theorem standalone_unlabeled_ms_subs_zero : standaloneUnlabeledMsSubs [] = [[]] := by
  simp [standaloneUnlabeledMsSubs, massCounterRows, sortedMassValues, uniqueMassValues,
    sortedMassList, standaloneUnlabeledCounterSubsets]

end ReducibleFlow.Formal

