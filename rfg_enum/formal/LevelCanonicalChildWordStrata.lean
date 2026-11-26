module
public import LevelCanonicalChildDegreeWords

@[expose] public section

/-! BOTH full ORIGINAL histogram-selected-source/named-word-fiber maps.
The genuine native full marginal is the COMPLETE sum of these source fibers. -/
namespace ReducibleFlow.Formal

theorem level_lift_finite_child_histogram_eq (parentSize : Nat)
    (first second : LevelBoundedDegreeShot parentSize → Nat) :
    (∀ tag, levelLiftFiniteChildHistogram parentSize first tag = levelLiftFiniteChildHistogram parentSize second tag) ↔
      ∀ tag, first tag = second tag := by
  constructor
  · intro same tag
    have atTag := same (tag.1.val, tag.2)
    rw [levelLiftFiniteChildHistogram, levelLiftFiniteChildHistogram,
      dite_eq_left (Nat.le_of_lt_succ tag.1.isLt), dite_eq_left (Nat.le_of_lt_succ tag.1.isLt)] at atTag
    exact atTag
  · intro same tag
    by_cases inside : tag.1 ≤ parentSize
    · rw [levelLiftFiniteChildHistogram, levelLiftFiniteChildHistogram, dite_eq_left inside, dite_eq_left inside]
      exact same _
    · rw [levelLiftFiniteChildHistogram, levelLiftFiniteChildHistogram, dite_eq_right inside, dite_eq_right inside]

theorem level_canonical_child_word_selection (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize) (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat)
    (graph : LevelCanonicalChildWordGraph parentSize mu chi parentReturn) :
    LevelMarkedFullChildReturnSelection (levelNumericInputListing parentSize mu chi parentReturn) LevelNumericInputChild
      (levelNumericInputReturn parentSize mu chi parentReturn)
      (levelLiftFiniteChildHistogram parentSize (levelChildDegreeWordHistogram word)) returnIn graph ↔
        levelChildDegreeWordHistogramCheck (levelCanonicalChildDegreeWord parentSize mu chi parentReturn guard graph) word = true ∧
          levelActualReturnInDegree (levelNumericInputListing parentSize mu chi parentReturn) graph.val
            (levelNumericInputReturn parentSize mu chi parentReturn) = returnIn := by
  unfold LevelMarkedFullChildReturnSelection
  simp only [level_canonical_child_degree_word_histogram_lift parentSize mu chi parentReturn guard graph,
    level_lift_finite_child_histogram_eq, level_child_degree_word_histogram_check]

abbrev LevelCanonicalChildWordFiber (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize) (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat) :=
  {graph : LevelCanonicalChildWordGraph parentSize mu chi parentReturn //
    levelCanonicalChildDegreeWord parentSize mu chi parentReturn guard graph = word ∧
      levelActualReturnInDegree (levelNumericInputListing parentSize mu chi parentReturn) graph.val
        (levelNumericInputReturn parentSize mu chi parentReturn) = returnIn}

noncomputable def levelCanonicalChildWordFiberListing (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize) (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat) :
    FiniteListing (LevelCanonicalChildWordFiber parentSize mu chi parentReturn guard word returnIn) :=
  subtypeListing (levelMarkedFlatGraphListing (levelNumericInputListing parentSize mu chi parentReturn)
    (levelNumericInputEntry parentSize mu chi parentReturn)
    (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex) (levelNumericInputReturn parentSize mu chi parentReturn)) _

noncomputable def levelCanonicalChildWordCoefficient (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize) (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat) : Nat :=
  finiteCardinality ⟨levelCanonicalChildWordFiberListing parentSize mu chi parentReturn guard word returnIn⟩

noncomputable def levelCanonicalChildWordStratumListing (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize) (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat) :
    FiniteListing (Sigma (fun candidate : {candidate : LevelChildDegreeWord parentSize chi //
      levelChildDegreeWordHistogramCheck candidate word = true} =>
        LevelCanonicalChildWordFiber parentSize mu chi parentReturn guard candidate.val returnIn)) :=
  sigmaListing (subtypeListing (levelChildDegreeWordListing parentSize chi)
    (fun candidate => levelChildDegreeWordHistogramCheck candidate word = true))
    (fun candidate => levelCanonicalChildWordFiberListing parentSize mu chi parentReturn guard candidate.val returnIn)

noncomputable def levelCanonicalChildWordStratumLabels (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize) (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat) :
    LabelIso
      {graph : LevelCanonicalChildWordGraph parentSize mu chi parentReturn //
        LevelMarkedFullChildReturnSelection (levelNumericInputListing parentSize mu chi parentReturn) LevelNumericInputChild
          (levelNumericInputReturn parentSize mu chi parentReturn)
          (levelLiftFiniteChildHistogram parentSize (levelChildDegreeWordHistogram word)) returnIn graph}
      (Sigma (fun candidate : {candidate : LevelChildDegreeWord parentSize chi //
        levelChildDegreeWordHistogramCheck candidate word = true} =>
          LevelCanonicalChildWordFiber parentSize mu chi parentReturn guard candidate.val returnIn)) where
  forward := fun graph =>
    ⟨⟨levelCanonicalChildDegreeWord parentSize mu chi parentReturn guard graph.val,
      ((level_canonical_child_word_selection parentSize mu chi parentReturn guard word returnIn graph.val).mp graph.property).1⟩,
      ⟨graph.val, rfl, ((level_canonical_child_word_selection parentSize mu chi parentReturn guard word returnIn graph.val).mp graph.property).2⟩⟩
  backward := fun indexed => ⟨indexed.snd.val,
    (level_canonical_child_word_selection parentSize mu chi parentReturn guard word returnIn indexed.snd.val).mpr
      ⟨(congrArg (fun candidate => levelChildDegreeWordHistogramCheck candidate word) indexed.snd.property.1).trans indexed.fst.property,
        indexed.snd.property.2⟩⟩
  left_inverse := fun _ => rfl
  right_inverse := by
    rintro ⟨⟨candidate, chosen⟩, graph, same, returned⟩
    cases same
    rfl

theorem level_canonical_native_child_word_sum (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize) (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat) :
    levelRefinedNativeFullChildReturnMarginal parentSize mu chi parentReturn (levelChildDegreeWordHistogram word) returnIn =
      ((subtypeListing (levelChildDegreeWordListing parentSize chi)
        (fun candidate => levelChildDegreeWordHistogramCheck candidate word = true)).elements.map
          (fun candidate => levelCanonicalChildWordCoefficient parentSize mu chi parentReturn guard candidate.val returnIn)).sum := by
  let labels := levelCanonicalChildWordStratumLabels parentSize mu chi parentReturn guard word returnIn
  have families := cardinality_bijection
    ⟨subtypeListing (levelMarkedFlatGraphListing (levelNumericInputListing parentSize mu chi parentReturn)
      (levelNumericInputEntry parentSize mu chi parentReturn)
      (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex) (levelNumericInputReturn parentSize mu chi parentReturn))
      (LevelMarkedFullChildReturnSelection (levelNumericInputListing parentSize mu chi parentReturn) LevelNumericInputChild
        (levelNumericInputReturn parentSize mu chi parentReturn)
        (levelLiftFiniteChildHistogram parentSize (levelChildDegreeWordHistogram word)) returnIn)⟩
    ⟨levelCanonicalChildWordStratumListing parentSize mu chi parentReturn guard word returnIn⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have counted := cardinality_sigma
    (subtypeListing (levelChildDegreeWordListing parentSize chi)
      (fun candidate => levelChildDegreeWordHistogramCheck candidate word = true))
    (fun candidate => ⟨levelCanonicalChildWordFiberListing parentSize mu chi parentReturn guard candidate.val returnIn⟩)
    ⟨levelCanonicalChildWordStratumListing parentSize mu chi parentReturn guard word returnIn⟩
  exact (level_numeric_native_full_child_return_count parentSize mu chi parentReturn
    (levelChildDegreeWordHistogram word) returnIn guard).symm.trans (families.trans counted)

end ReducibleFlow.Formal

