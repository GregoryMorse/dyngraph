module
public import LevelFiniteRefinedKeyFamilies

@[expose] public section

/-! BOTH complete compression/lift inverse laws for numeric keys with
proved full support. Bounds are arbitrary input sizes, not a parent prefix. -/
namespace ReducibleFlow.Formal

def levelCompressRefinedKey (k childBudget : Nat) (entryKey : Nat × Bool)
    (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat)
    (entryBound : entryKey.1 ≤ k) (histogramBound : ∀ tag, childHistogram tag ≤ childBudget)
    (returnBound : returnIn ≤ k) : LevelFiniteRefinedKey k childBudget :=
  ((⟨entryKey.1, Nat.lt_succ_of_le entryBound⟩, entryKey.2),
    (fun tag => ⟨childHistogram (tag.1.val, tag.2), Nat.lt_succ_of_le (histogramBound (tag.1.val, tag.2))⟩,
      ⟨returnIn, Nat.lt_succ_of_le returnBound⟩))

theorem level_compress_refined_entry (k childBudget : Nat) (entryKey : Nat × Bool)
    (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat)
    (entryBound : entryKey.1 ≤ k) (histogramBound : ∀ tag, childHistogram tag ≤ childBudget) (returnBound : returnIn ≤ k) :
    levelFiniteRefinedEntry (levelCompressRefinedKey k childBudget entryKey childHistogram returnIn entryBound histogramBound returnBound) = entryKey := rfl

theorem level_compress_refined_return (k childBudget : Nat) (entryKey : Nat × Bool)
    (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat)
    (entryBound : entryKey.1 ≤ k) (histogramBound : ∀ tag, childHistogram tag ≤ childBudget) (returnBound : returnIn ≤ k) :
    levelFiniteRefinedReturn (levelCompressRefinedKey k childBudget entryKey childHistogram returnIn entryBound histogramBound returnBound) = returnIn := rfl

theorem level_compress_refined_histogram (k childBudget : Nat) (entryKey : Nat × Bool)
    (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat)
    (entryBound : entryKey.1 ≤ k) (histogramBound : ∀ tag, childHistogram tag ≤ childBudget) (returnBound : returnIn ≤ k)
    (support : ∀ tag, k < tag.1 → childHistogram tag = 0) (tag : Nat × Bool) :
    levelFiniteRefinedHistogram (levelCompressRefinedKey k childBudget entryKey childHistogram returnIn entryBound histogramBound returnBound) tag =
      childHistogram tag := by
  by_cases inside : tag.1 ≤ k
  · rw [levelFiniteRefinedHistogram, dite_eq_left inside]
    rfl
  · rw [levelFiniteRefinedHistogram, dite_eq_right inside]
    exact (support tag (by omega)).symm

theorem level_finite_refined_histogram_bound {k childBudget : Nat} (key : LevelFiniteRefinedKey k childBudget) (tag : Nat × Bool) :
    levelFiniteRefinedHistogram key tag ≤ childBudget := by
  unfold levelFiniteRefinedHistogram
  split
  · exact Nat.le_of_lt_succ (key.2.1 _).isLt
  · exact Nat.zero_le _

theorem level_finite_refined_compression_roundtrip {k childBudget : Nat} (key : LevelFiniteRefinedKey k childBudget)
    (entryBound : (levelFiniteRefinedEntry key).1 ≤ k)
    (histogramBound : ∀ tag, levelFiniteRefinedHistogram key tag ≤ childBudget)
    (returnBound : levelFiniteRefinedReturn key ≤ k) :
    levelCompressRefinedKey k childBudget (levelFiniteRefinedEntry key) (levelFiniteRefinedHistogram key) (levelFiniteRefinedReturn key)
      entryBound histogramBound returnBound = key := by
  apply Prod.ext
  · apply Prod.ext
    · exact Fin.ext rfl
    · rfl
  · apply Prod.ext
    · funext tag
      apply Fin.ext
      exact level_finite_refined_histogram_at key tag
    · exact Fin.ext rfl

theorem level_finite_refined_key_lift_injective {k childBudget : Nat} (first second : LevelFiniteRefinedKey k childBudget)
    (entry : levelFiniteRefinedEntry first = levelFiniteRefinedEntry second)
    (histogram : ∀ tag, levelFiniteRefinedHistogram first tag = levelFiniteRefinedHistogram second tag)
    (returned : levelFiniteRefinedReturn first = levelFiniteRefinedReturn second) : first = second := by
  apply Prod.ext
  · apply Prod.ext
    · exact Fin.ext (congrArg Prod.fst entry)
    · exact congrArg (fun coordinate : Nat × Bool => coordinate.2) entry
  · apply Prod.ext
    · funext tag
      apply Fin.ext
      have equal := histogram (tag.1.val, tag.2)
      rw [level_finite_refined_histogram_at, level_finite_refined_histogram_at] at equal
      exact equal
    · exact Fin.ext returned

end ReducibleFlow.Formal

