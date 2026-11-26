module
public import LevelChildDegreeWords

@[expose] public section

/-! Every ORIGINAL canonical graph has its complete named child word.
BOTH tag-selected child maps preserve the literal FULL degrees and shots. -/
namespace ReducibleFlow.Formal

abbrev LevelCanonicalChildWordGraph (parentSize mu chi : Nat) (parentReturn : Bool) :=
  LevelMarkedFlatGraph (LevelNumericInputVertex parentSize mu chi parentReturn)
    (levelNumericInputEntry parentSize mu chi parentReturn)
    (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
    (levelNumericInputReturn parentSize mu chi parentReturn)

def levelNumericChildVertex (parentSize mu chi : Nat) (parentReturn : Bool) (child : Fin chi) :
    LevelNumericInputVertex parentSize mu chi parentReturn := ⟨.inr (some true), child⟩

noncomputable def levelCanonicalChildDegreeWord (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize)
    (graph : LevelCanonicalChildWordGraph parentSize mu chi parentReturn) : LevelChildDegreeWord parentSize chi :=
  fun child =>
    (⟨bipartiteOutDegree (levelNumericInputListing parentSize mu chi parentReturn) graph.val
      (levelNumericChildVertex parentSize mu chi parentReturn child), by
        have bound := level_loopless_full_degree_bound (levelNumericInputListing parentSize mu chi parentReturn)
          graph.val graph.property.loopless (levelNumericChildVertex parentSize mu chi parentReturn child)
        rw [level_numeric_input_parent_size parentSize mu chi parentReturn guard] at bound
        exact Nat.lt_succ_of_le bound⟩,
      levelActualReturnShot graph.val (levelNumericInputReturn parentSize mu chi parentReturn)
        (levelNumericChildVertex parentSize mu chi parentReturn child))

noncomputable def levelCanonicalChildTagLabels (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize)
    (graph : LevelCanonicalChildWordGraph parentSize mu chi parentReturn) (tag : LevelBoundedDegreeShot parentSize) :
    LabelIso {child : Fin chi // levelCanonicalChildDegreeWord parentSize mu chi parentReturn guard graph child = tag}
      {vertex : LevelNumericInputVertex parentSize mu chi parentReturn // LevelNumericInputChild vertex ∧
        (bipartiteOutDegree (levelNumericInputListing parentSize mu chi parentReturn) graph.val vertex,
          levelActualReturnShot graph.val (levelNumericInputReturn parentSize mu chi parentReturn) vertex) = (tag.1.val, tag.2)} where
  forward := fun child => ⟨levelNumericChildVertex parentSize mu chi parentReturn child.val, rfl,
    congrArg (fun key : LevelBoundedDegreeShot parentSize => (key.1.val, key.2)) child.property⟩
  backward := by
    rintro ⟨⟨color, coordinate⟩, child, key⟩
    change color = .inr (some true) at child
    cases child
    refine ⟨coordinate, ?_⟩
    apply Prod.ext
    · apply Fin.ext
      exact congrArg (fun value : Nat × Bool => value.1) key
    · exact congrArg (fun value : Nat × Bool => value.2) key
  left_inverse := fun _ => rfl
  right_inverse := by
    rintro ⟨⟨color, coordinate⟩, child, key⟩
    change color = .inr (some true) at child
    cases child
    rfl

theorem level_canonical_child_degree_word_histogram (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize)
    (graph : LevelCanonicalChildWordGraph parentSize mu chi parentReturn) (tag : LevelBoundedDegreeShot parentSize) :
    levelActualFullChildKeyHistogram (levelNumericInputListing parentSize mu chi parentReturn) graph.val
      (levelNumericInputReturn parentSize mu chi parentReturn) LevelNumericInputChild (tag.1.val, tag.2) =
        levelChildDegreeWordHistogram (levelCanonicalChildDegreeWord parentSize mu chi parentReturn guard graph) tag := by
  let labels := levelCanonicalChildTagLabels parentSize mu chi parentReturn guard graph tag
  have counted := bijection_listing_length
    (subtypeListing (finListing chi) (fun child => levelCanonicalChildDegreeWord parentSize mu chi parentReturn guard graph child = tag))
    (subtypeListing (levelNumericInputListing parentSize mu chi parentReturn) (fun vertex => LevelNumericInputChild vertex ∧
      (bipartiteOutDegree (levelNumericInputListing parentSize mu chi parentReturn) graph.val vertex,
        levelActualReturnShot graph.val (levelNumericInputReturn parentSize mu chi parentReturn) vertex) = (tag.1.val, tag.2)))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have indices := selection_size_listing (finListing chi)
    (fun child => levelCanonicalChildDegreeWord parentSize mu chi parentReturn guard graph child = tag)
  have vertices := selection_size_listing (levelNumericInputListing parentSize mu chi parentReturn)
    (fun vertex => LevelNumericInputChild vertex ∧
      (bipartiteOutDegree (levelNumericInputListing parentSize mu chi parentReturn) graph.val vertex,
        levelActualReturnShot graph.val (levelNumericInputReturn parentSize mu chi parentReturn) vertex) = (tag.1.val, tag.2))
  exact vertices.symm.trans (counted.symm.trans (indices.trans
    (level_child_degree_word_histogram_selection _ tag)))

theorem level_canonical_child_degree_word_histogram_lift (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize)
    (graph : LevelCanonicalChildWordGraph parentSize mu chi parentReturn) (tag : Nat × Bool) :
    levelActualFullChildKeyHistogram (levelNumericInputListing parentSize mu chi parentReturn) graph.val
      (levelNumericInputReturn parentSize mu chi parentReturn) LevelNumericInputChild tag =
        levelLiftFiniteChildHistogram parentSize
          (levelChildDegreeWordHistogram (levelCanonicalChildDegreeWord parentSize mu chi parentReturn guard graph)) tag := by
  by_cases inside : tag.1 ≤ parentSize
  · rw [levelLiftFiniteChildHistogram, dite_eq_left inside]
    exact level_canonical_child_degree_word_histogram parentSize mu chi parentReturn guard graph
      (⟨tag.1, Nat.lt_succ_of_le inside⟩, tag.2)
  · rw [levelLiftFiniteChildHistogram, dite_eq_right inside]
    apply level_loopless_full_child_histogram_support _ _ graph.property.loopless
    rw [level_numeric_input_parent_size parentSize mu chi parentReturn guard]
    omega

end ReducibleFlow.Formal

