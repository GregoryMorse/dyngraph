module
public import LevelClosedTablesOriginalStatementBridges

@[expose] public section

/-! The complete relative/FULL histogram coordinate maps are inverse
on their exact degree supports, including zero cells at impossible tags. -/
namespace ReducibleFlow.Formal

abbrev LevelRelativeChildFullDegreeSupport {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi) : Prop :=
  ∀ tag : LevelBoundedDegreeShot parentSize, parentSize < tag.1.val + bitValue tag.2 → (key.2.1 tag).val = 0

abbrev LevelFullChildShotDegreeSupport {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi) : Prop :=
  ∀ tag : LevelBoundedDegreeShot parentSize, tag.1.val < bitValue tag.2 → (key.2.1 tag).val = 0

def levelFiniteRelativeReturnCoordinateKey {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi) :
    LevelFiniteRefinedKey parentSize chi :=
  (key.1, (fun tag => if inside : tag.1.val + bitValue tag.2 ≤ parentSize then
    key.2.1 (⟨tag.1.val + bitValue tag.2, Nat.lt_succ_of_le inside⟩, tag.2)
    else ⟨0, Nat.zero_lt_succ chi⟩), key.2.2)

def levelRelativeChildFullDegreeSupportCheck {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi) : Bool :=
  (levelBoundedDegreeShotListing parentSize).elements.all
    (fun tag => decide (tag.1.val + bitValue tag.2 ≤ parentSize) || decide ((key.2.1 tag).val = 0))

theorem level_relative_child_full_degree_support_check {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi) :
    levelRelativeChildFullDegreeSupportCheck key = true ↔ LevelRelativeChildFullDegreeSupport key := by
  simp only [levelRelativeChildFullDegreeSupportCheck, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro checked tag outside
    rcases checked tag ((levelBoundedDegreeShotListing parentSize).complete tag) with inside | zero
    · omega
    · exact zero
  · intro supported tag _
    by_cases inside : tag.1.val + bitValue tag.2 ≤ parentSize
    · exact Or.inl inside
    · exact Or.inr (supported tag (by omega))

theorem level_full_histogram_coordinate_supported {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi) :
    LevelFullChildShotDegreeSupport (levelFiniteFullReturnCoordinateKey key) := by
  intro tag outside
  change levelFiniteFullChildHistogram key tag = 0
  rw [levelFiniteFullChildHistogram, dite_eq_right (by omega)]

theorem level_relative_histogram_coordinate_supported {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi) :
    LevelRelativeChildFullDegreeSupport (levelFiniteRelativeReturnCoordinateKey key) := by
  intro tag outside
  have absent : ¬ tag.1.val + bitValue tag.2 ≤ parentSize := by omega
  simp only [levelFiniteRelativeReturnCoordinateKey, dite_eq_right absent]

theorem level_relative_full_histogram_roundtrip {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi)
    (supported : LevelRelativeChildFullDegreeSupport key) :
    levelFiniteRelativeReturnCoordinateKey (levelFiniteFullReturnCoordinateKey key) = key := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext tag
      apply Fin.ext
      by_cases inside : tag.1.val + bitValue tag.2 ≤ parentSize
      · simp only [levelFiniteRelativeReturnCoordinateKey, dite_eq_left inside]
        change levelFiniteFullChildHistogram key (⟨tag.1.val + bitValue tag.2, Nat.lt_succ_of_le inside⟩, tag.2) = _
        rw [levelFiniteFullChildHistogram, dite_eq_left (by
          change bitValue tag.2 ≤ tag.1.val + bitValue tag.2
          omega)]
        have same : (⟨tag.1.val + bitValue tag.2 - bitValue tag.2, by omega⟩ : Fin (parentSize + 1)) = tag.1 :=
          Fin.ext (Nat.add_sub_cancel_right _ _)
        rw [same]
      · simp only [levelFiniteRelativeReturnCoordinateKey, dite_eq_right inside, supported tag (by omega)]

    · rfl

theorem level_full_relative_histogram_roundtrip {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi)
    (supported : LevelFullChildShotDegreeSupport key) :
    levelFiniteFullReturnCoordinateKey (levelFiniteRelativeReturnCoordinateKey key) = key := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext tag
      apply Fin.ext
      change levelFiniteFullChildHistogram (levelFiniteRelativeReturnCoordinateKey key) tag = _
      by_cases feasible : bitValue tag.2 ≤ tag.1.val
      · rw [levelFiniteFullChildHistogram, dite_eq_left feasible]
        have inside : tag.1.val - bitValue tag.2 + bitValue tag.2 ≤ parentSize := by
          rw [Nat.sub_add_cancel feasible]
          exact Nat.le_of_lt_succ tag.1.isLt
        simp only [levelFiniteRelativeReturnCoordinateKey, dite_eq_left inside]
        have same : (⟨tag.1.val - bitValue tag.2 + bitValue tag.2, Nat.lt_succ_of_le inside⟩ : Fin (parentSize + 1)) = tag.1 :=
          Fin.ext (Nat.sub_add_cancel feasible)
        rw [same]
      · rw [levelFiniteFullChildHistogram, dite_eq_right feasible, supported tag (by omega)]
    · rfl

def levelFiniteFullRelativeHistogramLabels (parentSize chi : Nat) :
    LabelIso {key : LevelFiniteRefinedKey parentSize chi // LevelRelativeChildFullDegreeSupport key}
      {key : LevelFiniteRefinedKey parentSize chi // LevelFullChildShotDegreeSupport key} where
  forward := fun key => ⟨levelFiniteFullReturnCoordinateKey key.val, level_full_histogram_coordinate_supported key.val⟩
  backward := fun key => ⟨levelFiniteRelativeReturnCoordinateKey key.val, level_relative_histogram_coordinate_supported key.val⟩
  left_inverse := fun key => Subtype.ext (level_relative_full_histogram_roundtrip key.val key.property)
  right_inverse := fun key => Subtype.ext (level_full_relative_histogram_roundtrip key.val key.property)

universe u
variable {V : Type u}

theorem level_actual_finite_relative_child_full_degree_support (listing : FiniteListing V) (h : V) (children : V → Prop)
    (ret : Option V) (E : V → V → Prop) (loopless : Loopless E) :
    LevelRelativeChildFullDegreeSupport (levelActualFiniteRefinedKey listing h children ret E loopless) := by
  intro tag outside
  change levelActualChildKeyHistogram listing E ret children (tag.1.val, tag.2) = 0
  have full := level_loopless_full_child_histogram_support listing E loopless ret children
    (tag.1.val + bitValue tag.2, tag.2) outside
  rw [level_actual_full_child_histogram_relative listing E ret children _ (by
    change bitValue tag.2 ≤ tag.1.val + bitValue tag.2
    omega)] at full
  simpa only [Nat.add_sub_cancel_right] using full

end ReducibleFlow.Formal

