module
public import RecursiveLevelPackages

/-! Complete named-child coefficient extraction from the closed recursive G
table. Histogram orbit size is an ordinary finite word population; exact
divisibility is proved before quotienting. No key or named word is sampled. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
set_option maxHeartbeats 0

/-- Histogram of the actual named degree/return-shot word. -/
def recursiveChildHistogram {dimension children : Nat} (word : LevelChildDegreeWord dimension children)
    (tag : LevelBoundedDegreeShot dimension) : Nat := Nat.card {child : Fin children // word child=tag}

theorem recursive_child_histogram_native {dimension children : Nat}
    (word : LevelChildDegreeWord dimension children) tag :
    recursiveChildHistogram word tag=levelChildDegreeWordHistogram word tag :=
  (listing_nat_card (tagFiberListing (finListing children) word tag)).trans
    (level_child_degree_word_tag_fiber_size word tag)

/-- Number of distinct named words with exactly the same full histogram. -/
def recursiveWordMultiplicity {dimension children : Nat} (word : LevelChildDegreeWord dimension children) : Nat :=
  Nat.card {candidate : LevelChildDegreeWord dimension children //
    ∀ tag, recursiveChildHistogram candidate tag=recursiveChildHistogram word tag}

theorem recursive_word_multiplicity_native {dimension children : Nat}
    (word : LevelChildDegreeWord dimension children) :
    recursiveWordMultiplicity word=levelChildDegreeWordMultiplicity word := by
  unfold recursiveWordMultiplicity
  simp only [recursive_child_histogram_native]
  have predicates : (fun candidate : LevelChildDegreeWord dimension children =>
      ∀ tag, levelChildDegreeWordHistogram candidate tag=levelChildDegreeWordHistogram word tag)=
      (fun candidate => levelChildDegreeWordHistogramCheck candidate word=true) := by
    funext candidate
    exact propext (level_child_degree_word_histogram_check candidate word).symm
  rw [predicates]
  exact (listing_nat_card (subtypeListing (levelChildDegreeWordListing dimension children)
    (fun candidate => levelChildDegreeWordHistogramCheck candidate word=true))).trans
      (level_child_degree_word_multiplicity_count word)

/-- All entry coordinates and all supported full histogram keys, once each. -/
def recursiveLevelMarginal (dimension marks children : Nat) (returned : Bool)
    (selected : LevelFiniteRefinedKey dimension children → Bool) : Nat :=
  populationSum (fun key : LevelFiniteRefinedKey dimension children =>
    if selected key then recursiveLevelValue dimension marks children returned key else 0)

theorem recursive_level_marginal_native dimension marks children returned selected :
    recursiveLevelMarginal dimension marks children returned selected=
      levelRefinedNativeMarginal dimension marks children returned selected := by
  unfold recursiveLevelMarginal levelRefinedNativeMarginal
  rw [listing_sum (levelFiniteRefinedKeyExecutableListing dimension children)]
  simp only [recursive_level_value_native]

/-- Retain every child degree/shot tag and the literal full return indegree. -/
def recursiveChildReturnCheck {dimension children : Nat} (word : LevelChildDegreeWord dimension children)
    (returnIn : Nat) (key : LevelFiniteRefinedKey dimension children) : Bool :=
  decide ((∀ tag, levelFiniteFullChildHistogram key tag=recursiveChildHistogram word tag) ∧ key.2.2.val=returnIn)

theorem recursive_child_return_check_native {dimension children : Nat}
    (word : LevelChildDegreeWord dimension children) returnIn key :
    recursiveChildReturnCheck word returnIn key=
      levelNativeFullChildReturnCheck dimension children (levelChildDegreeWordHistogram word) returnIn key := by
  apply Bool.eq_iff_iff.mpr
  simp only [recursiveChildReturnCheck,decide_eq_true_eq,recursive_child_histogram_native,
    level_native_full_child_return_check]

/-- Canonical named-word fiber, after the exact full-key marginal and exact
histogram-orbit division. Zero/invalid color budgets remain zero. -/
def recursiveNamedCoefficient (dimension marks children : Nat) (returned : Bool)
    (word : LevelChildDegreeWord dimension children) (returnIn : Nat) : Nat :=
  recursiveLevelMarginal dimension marks children returned (recursiveChildReturnCheck word returnIn) /
    recursiveWordMultiplicity word

theorem recursive_named_coefficient_native dimension marks children returned word returnIn :
    recursiveNamedCoefficient dimension marks children returned word returnIn=
      levelRefinedNativeNamedChildCoefficient dimension marks children returned word returnIn := by
  unfold recursiveNamedCoefficient levelRefinedNativeNamedChildCoefficient levelRefinedNativeFullChildReturnMarginal
  simp only [recursive_level_marginal_native,recursive_word_multiplicity_native]
  rw [funext (recursive_child_return_check_native word returnIn)]

theorem recursive_word_multiplicity_positive {dimension children : Nat}
    (word : LevelChildDegreeWord dimension children) : 0<recursiveWordMultiplicity word := by
  rw [recursive_word_multiplicity_native]
  exact level_child_degree_word_multiplicity_positive word

theorem recursive_named_divisible dimension marks children returned word returnIn
    (guard : marks+children+bitValue returned≤dimension) :
    recursiveWordMultiplicity word ∣
      recursiveLevelMarginal dimension marks children returned (recursiveChildReturnCheck word returnIn) := by
  simp only [recursive_word_multiplicity_native,recursive_level_marginal_native]
  rw [funext (recursive_child_return_check_native word returnIn)]
  exact level_canonical_native_named_child_divisible dimension marks children returned guard word returnIn

theorem recursive_named_graph_count dimension marks children returned word returnIn :
    recursiveNamedCoefficient dimension marks children returned word returnIn=
      towerLevelCoefficient dimension marks children returned word returnIn :=
  (recursive_named_coefficient_native _ _ _ _ _ _).trans
    (tower_level_coefficient_native _ _ _ _ _ _).symm

/-- Root levels have no return. The zero-vertex input is explicitly zero. -/
def recursiveRootCoefficient (vertices children marks : Nat)
    (degrees : Fin children → Fin (vertices-1+1)) : Nat :=
  if vertices=0 then 0 else recursiveNamedCoefficient (vertices-1) marks children false
    (fun child => (degrees child,false)) 0

theorem recursive_root_graph_count vertices children marks degrees :
    recursiveRootCoefficient vertices children marks degrees=towerRootCoefficient vertices children marks degrees := by
  unfold recursiveRootCoefficient towerRootCoefficient
  simp only [recursive_named_graph_count]

end ReducibleFlow.Statement
