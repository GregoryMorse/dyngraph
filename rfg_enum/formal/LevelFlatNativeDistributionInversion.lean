module
public import LevelFlatNativeMomentDistribution

@[expose] public section

/-! Genuine native signed binomial inversion counts the complete ORIGINAL
nonentry valid-set distribution, at every order and every requested count. -/
namespace ReducibleFlow.Formal

def levelRefinedNativeNonentryDistributionQuery (vertices valid : Nat) : Int :=
  if vertices = 0 then 0 else
    IntPrefixSum vertices (fun marks => AlternatingSign (marks - valid) * (Binomial marks valid : Int) *
      (Binomial (vertices - 1) marks : Int) * (levelRefinedNativeFixedMarkCount vertices marks : Int))

def levelRefinedNativeNonentryDistribution (vertices valid : Nat) : Nat :=
  (levelRefinedNativeNonentryDistributionQuery vertices valid).toNat

theorem level_refined_native_nonentry_distribution_empty (valid : Nat) :
    levelRefinedNativeNonentryDistributionQuery 0 valid = 0 := by
  rw [levelRefinedNativeNonentryDistributionQuery, ite_eq_left rfl]

theorem level_refined_native_nonentry_distribution_outside (vertices valid : Nat)
    (outside : vertices - 1 < valid) :
    levelRefinedNativeNonentryDistributionQuery vertices valid = 0 := by
  unfold levelRefinedNativeNonentryDistributionQuery
  by_cases empty : vertices = 0
  · exact ite_eq_left empty
  · rw [ite_eq_right empty]
    apply Eq.trans _ (sum_map_zero_integer (finListing vertices).elements)
    apply congrArg List.sum
    apply List.map_congr_left
    intro marks _
    simp only [binomial_above marks.val valid (by have bound := marks.isLt; omega),
      Int.natCast_zero, Int.mul_zero, Int.zero_mul]

universe u
variable {V : Type u}

theorem level_flat_nonentry_distribution_outside (listing : FiniteListing V) (h : V) (valid : Nat)
    (outside : listing.elements.length - 1 < valid) :
    levelFlatNonentryDistribution listing h valid = 0 := by
  apply cardinality_empty
  intro graph
  have bound := level_flat_nonentry_valid_bound listing h graph.val
  rw [graph.property] at bound
  omega

theorem level_flat_native_distribution_query (listing : FiniteListing V) (h : V) (valid : Nat) :
    levelRefinedNativeNonentryDistributionQuery listing.elements.length valid =
      (levelFlatNonentryDistribution listing h valid : Int) := by
  by_cases bounded : valid ≤ listing.elements.length - 1
  · have inverse := finite_binomial_inversion (listing.elements.length - 1) valid bounded
      (fun count => (levelFlatNonentryDistribution listing h count : Int))
    have positive := finite_listing_positive listing h
    have horizon : listing.elements.length - 1 + 1 = listing.elements.length := by omega
    rw [horizon] at inverse
    rw [levelRefinedNativeNonentryDistributionQuery, ite_eq_right (by omega)]
    apply Eq.trans _ inverse
    apply int_prefix_sum_congr
    intro marks _
    rw [level_flat_native_integer_moment]
    exact Int.mul_assoc _ _ _
  · have outside : listing.elements.length - 1 < valid := by omega
    rw [level_refined_native_nonentry_distribution_outside _ _ outside,
      level_flat_nonentry_distribution_outside listing h valid outside, Int.natCast_zero]

theorem level_flat_native_distribution_count (listing : FiniteListing V) (h : V) (valid : Nat) :
    levelRefinedNativeNonentryDistribution listing.elements.length valid =
      levelFlatNonentryDistribution listing h valid := by
  rw [levelRefinedNativeNonentryDistribution, level_flat_native_distribution_query]
  exact Int.toNat_natCast _

theorem level_refined_native_nonentry_distribution_nonnegative (vertices valid : Nat) :
    0 ≤ levelRefinedNativeNonentryDistributionQuery vertices valid := by
  by_cases empty : vertices = 0
  · rw [empty, level_refined_native_nonentry_distribution_empty]
    exact Int.le_refl 0
  · let listing := levelNumericInputListing (vertices - 1) 0 0 false
    let h := levelNumericInputEntry (vertices - 1) 0 0 false
    have parent := level_numeric_input_parent_size (vertices - 1) 0 0 false (by simp [bitValue])
    have positive := finite_listing_positive listing h
    have size : listing.elements.length = vertices := by
      change listing.elements.length - 1 = vertices - 1 at parent
      omega
    have query := level_flat_native_distribution_query listing h valid
    rw [size] at query
    rw [query]
    exact Int.natCast_nonneg _

end ReducibleFlow.Formal

