module
public import LevelFlatNativeDistributionInversion
public import MomentCounts

@[expose] public section

/-! The entry is automatically valid in every ORIGINAL flat-strong graph.
Exact inverse stratum maps supply the all-root distribution and native count. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem level_flat_valid_entry_count (listing : FiniteListing V) (h : V) (graph : FlatStrongGraph V h) :
    ValidHeaderNumber listing graph.val = levelFlatNonentryValidCount listing h graph + 1 := by
  rw [valid_header_number_selection_size]
  have valid := flat_root_reducible listing.elements listing.complete (graph.property.1 h) graph.property.2.1
  have split := selection_size_test_partition listing.elements (T1T2Collapse graph.val) (fun vertex => vertex = h)
  rw [selection_size_at_point listing h (T1T2Collapse graph.val),
    @decide_eq_true _ (Classical.propDecidable _) valid] at split
  exact split

def LevelFlatAllValidStratum (listing : FiniteListing V) (h : V) (valid : Nat) :=
  {graph : FlatStrongGraph V h // ValidHeaderNumber listing graph.val = valid}

noncomputable def levelFlatAllValidStratumListing (listing : FiniteListing V) (h : V) (valid : Nat) :
    FiniteListing (LevelFlatAllValidStratum listing h valid) :=
  subtypeListing (flatStrongGraphListing listing h) _

noncomputable def levelFlatAllValidDistribution (listing : FiniteListing V) (h : V) (valid : Nat) : Nat :=
  finiteCardinality ⟨levelFlatAllValidStratumListing listing h valid⟩

def levelFlatValidSetShiftLabels (listing : FiniteListing V) (h : V) (valid : Nat) :
    LabelIso (LevelFlatNonentryStratum listing h valid) (LevelFlatAllValidStratum listing h (valid + 1)) where
  forward := fun graph => ⟨graph.val,
    (level_flat_valid_entry_count listing h graph.val).trans (congrArg (fun count => count + 1) graph.property)⟩
  backward := fun graph => ⟨graph.val,
    Nat.add_right_cancel ((level_flat_valid_entry_count listing h graph.val).symm.trans graph.property)⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem level_flat_valid_set_shift_count (listing : FiniteListing V) (h : V) (valid : Nat) :
    levelFlatNonentryDistribution listing h valid = levelFlatAllValidDistribution listing h (valid + 1) := by
  let labels := levelFlatValidSetShiftLabels listing h valid
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem level_flat_all_valid_zero (listing : FiniteListing V) (h : V) :
    levelFlatAllValidDistribution listing h 0 = 0 := by
  apply cardinality_empty
  intro graph
  have counted := level_flat_valid_entry_count listing h graph.val
  rw [graph.property] at counted
  omega

def levelRefinedNativeAllValidDistributionQuery (vertices valid : Nat) : Int :=
  if valid = 0 then 0 else levelRefinedNativeNonentryDistributionQuery vertices (valid - 1)

def levelRefinedNativeAllValidDistribution (vertices valid : Nat) : Nat :=
  (levelRefinedNativeAllValidDistributionQuery vertices valid).toNat

theorem level_flat_native_all_valid_query (listing : FiniteListing V) (h : V) (valid : Nat) :
    levelRefinedNativeAllValidDistributionQuery listing.elements.length valid =
      (levelFlatAllValidDistribution listing h valid : Int) := by
  by_cases zero : valid = 0
  · rw [zero, levelRefinedNativeAllValidDistributionQuery, ite_eq_left rfl,
      level_flat_all_valid_zero, Int.natCast_zero]
  · have successor : valid - 1 + 1 = valid := by omega
    have shifted := level_flat_valid_set_shift_count listing h (valid - 1)
    rw [successor] at shifted
    rw [levelRefinedNativeAllValidDistributionQuery, ite_eq_right zero,
      level_flat_native_distribution_query, shifted]

theorem level_flat_native_all_valid_count (listing : FiniteListing V) (h : V) (valid : Nat) :
    levelRefinedNativeAllValidDistribution listing.elements.length valid = levelFlatAllValidDistribution listing h valid := by
  rw [levelRefinedNativeAllValidDistribution, level_flat_native_all_valid_query]
  exact Int.toNat_natCast _

theorem level_refined_native_all_valid_nonnegative (vertices valid : Nat) :
    0 ≤ levelRefinedNativeAllValidDistributionQuery vertices valid := by
  unfold levelRefinedNativeAllValidDistributionQuery
  by_cases zero : valid = 0
  · rw [ite_eq_left zero]
    exact Int.le_refl 0
  · rw [ite_eq_right zero]
    exact level_refined_native_nonentry_distribution_nonnegative vertices (valid - 1)

end ReducibleFlow.Formal

