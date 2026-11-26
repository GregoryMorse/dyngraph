module
public import LevelNativeRootReturnMarginals
public import FiberHistogramRelabeling

@[expose] public section

/-! Complete genuine executable named-child degree/shot words, their
histograms, and the exact positive same-histogram word multiplicity. -/
namespace ReducibleFlow.Formal

abbrev LevelChildDegreeWord (parentSize chi : Nat) := Fin chi → LevelBoundedDegreeShot parentSize

def levelChildDegreeWordListing (parentSize chi : Nat) : FiniteListing (LevelChildDegreeWord parentSize chi) :=
  computablePiListing (finListing chi) (fun _ => levelBoundedDegreeShotListing parentSize)
    (fun _ => (⟨0, Nat.zero_lt_succ parentSize⟩, false))

def levelChildDegreeWordHistogram {parentSize chi : Nat} (word : LevelChildDegreeWord parentSize chi)
    (tag : LevelBoundedDegreeShot parentSize) : Nat :=
  ((finListing chi).elements.filter (fun child => decide (word child = tag))).length

def levelChildDegreeWordHistogramCheck {parentSize chi : Nat} (first second : LevelChildDegreeWord parentSize chi) : Bool :=
  (levelBoundedDegreeShotListing parentSize).elements.all
    (fun tag => decide (levelChildDegreeWordHistogram first tag = levelChildDegreeWordHistogram second tag))

theorem level_child_degree_word_histogram_check {parentSize chi : Nat} (first second : LevelChildDegreeWord parentSize chi) :
    levelChildDegreeWordHistogramCheck first second = true ↔
      ∀ tag, levelChildDegreeWordHistogram first tag = levelChildDegreeWordHistogram second tag := by
  simp only [levelChildDegreeWordHistogramCheck, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro checked tag
    exact checked tag ((levelBoundedDegreeShotListing parentSize).complete tag)
  · intro same tag _
    exact same tag

def levelChildDegreeWordMultiplicity {parentSize chi : Nat} (word : LevelChildDegreeWord parentSize chi) : Nat :=
  ((levelChildDegreeWordListing parentSize chi).elements.filter
    (fun candidate => levelChildDegreeWordHistogramCheck candidate word)).length

theorem level_child_degree_word_multiplicity_positive {parentSize chi : Nat} (word : LevelChildDegreeWord parentSize chi) :
    0 < levelChildDegreeWordMultiplicity word := by
  apply List.length_pos_of_mem (a := word)
  exact List.mem_filter.mpr ⟨(levelChildDegreeWordListing parentSize chi).complete word,
    (level_child_degree_word_histogram_check word word).mpr (fun _ => rfl)⟩

theorem level_child_degree_word_histogram_selection {parentSize chi : Nat} (word : LevelChildDegreeWord parentSize chi)
    (tag : LevelBoundedDegreeShot parentSize) :
    selectionSize (finListing chi).elements (fun child => word child = tag) = levelChildDegreeWordHistogram word tag := by
  unfold selectionSize levelChildDegreeWordHistogram
  apply congrArg List.length
  apply List.filter_congr
  intro child _
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq])

theorem level_child_degree_word_tag_fiber_size {parentSize chi : Nat} (word : LevelChildDegreeWord parentSize chi)
    (tag : LevelBoundedDegreeShot parentSize) :
    (tagFiberListing (finListing chi) word tag).elements.length = levelChildDegreeWordHistogram word tag := by
  exact (selection_size_listing (finListing chi) (fun child => word child = tag)).trans
    (level_child_degree_word_histogram_selection word tag)

end ReducibleFlow.Formal

