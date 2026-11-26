module
public import LevelCanonicalChildWordFiberPermutations

@[expose] public section

/-! Proved EXACT multiplicity and divisibility precede native division.
The actual named-child evaluator counts every ORIGINAL full-word/q fiber. -/
namespace ReducibleFlow.Formal

theorem level_child_degree_word_multiplicity_count {parentSize chi : Nat} (word : LevelChildDegreeWord parentSize chi) :
    (subtypeListing (levelChildDegreeWordListing parentSize chi)
      (fun candidate => levelChildDegreeWordHistogramCheck candidate word = true)).elements.length =
        levelChildDegreeWordMultiplicity word := by
  rw [subtypeListing_length]
  unfold levelChildDegreeWordMultiplicity
  apply congrArg List.length
  apply List.filter_congr
  intro candidate _
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq])

theorem level_canonical_native_named_child_multiplicity (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize) (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat) :
    levelRefinedNativeFullChildReturnMarginal parentSize mu chi parentReturn (levelChildDegreeWordHistogram word) returnIn =
      levelChildDegreeWordMultiplicity word * levelCanonicalChildWordCoefficient parentSize mu chi parentReturn guard word returnIn := by
  rw [level_canonical_native_child_word_sum parentSize mu chi parentReturn guard word returnIn]
  let words := subtypeListing (levelChildDegreeWordListing parentSize chi)
    (fun candidate => levelChildDegreeWordHistogramCheck candidate word = true)
  have constant : ∀ candidate : {candidate : LevelChildDegreeWord parentSize chi //
      levelChildDegreeWordHistogramCheck candidate word = true},
      levelCanonicalChildWordCoefficient parentSize mu chi parentReturn guard candidate.val returnIn =
        levelCanonicalChildWordCoefficient parentSize mu chi parentReturn guard word returnIn := by
    intro candidate
    exact level_canonical_child_word_coefficient_histogram_invariant parentSize mu chi parentReturn guard candidate.val word
      ((level_child_degree_word_histogram_check candidate.val word).mp candidate.property) returnIn
  exact (congrArg List.sum (List.map_congr_left (fun candidate _ => constant candidate))).trans
    ((sum_map_constant words.elements (levelCanonicalChildWordCoefficient parentSize mu chi parentReturn guard word returnIn)).trans
      (congrArg (fun size => size * levelCanonicalChildWordCoefficient parentSize mu chi parentReturn guard word returnIn)
        (level_child_degree_word_multiplicity_count word)))

theorem level_canonical_native_named_child_divisible (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize) (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat) :
    levelChildDegreeWordMultiplicity word ∣
      levelRefinedNativeFullChildReturnMarginal parentSize mu chi parentReturn (levelChildDegreeWordHistogram word) returnIn :=
  ⟨levelCanonicalChildWordCoefficient parentSize mu chi parentReturn guard word returnIn,
    level_canonical_native_named_child_multiplicity parentSize mu chi parentReturn guard word returnIn⟩

def levelRefinedNativeNamedChildCoefficient (parentSize mu chi : Nat) (parentReturn : Bool)
    (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat) : Nat :=
  levelRefinedNativeFullChildReturnMarginal parentSize mu chi parentReturn (levelChildDegreeWordHistogram word) returnIn /
    levelChildDegreeWordMultiplicity word

theorem level_refined_native_named_child_correct (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize) (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat) :
    levelRefinedNativeNamedChildCoefficient parentSize mu chi parentReturn word returnIn =
      levelCanonicalChildWordCoefficient parentSize mu chi parentReturn guard word returnIn := by
  rw [levelRefinedNativeNamedChildCoefficient, level_canonical_native_named_child_multiplicity parentSize mu chi parentReturn guard word returnIn]
  exact Nat.mul_div_cancel_left _ (level_child_degree_word_multiplicity_positive word)

theorem level_refined_native_named_child_invalid (parentSize mu chi : Nat) (parentReturn : Bool)
    (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat)
    (invalid : ¬ mu + chi + bitValue parentReturn ≤ parentSize) :
    levelRefinedNativeNamedChildCoefficient parentSize mu chi parentReturn word returnIn = 0 := by
  rw [levelRefinedNativeNamedChildCoefficient, levelRefinedNativeFullChildReturnMarginal,
    level_refined_native_marginal_invalid parentSize mu chi parentReturn _ invalid, Nat.zero_div]

end ReducibleFlow.Formal

