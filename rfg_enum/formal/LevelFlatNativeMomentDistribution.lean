module
public import LevelFlatNativeMomentPairs
public import BinomialInversion

@[expose] public section

/-! The ORIGINAL flat-strong valid-set distribution, with the entry
excluded explicitly, and its full moment bridge to genuine native FL_p. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def levelFlatNonentryValidCount (listing : FiniteListing V) (h : V) (graph : FlatStrongGraph V h) : Nat :=
  selectionSize listing.elements (fun vertex => vertex ≠ h ∧ T1T2Collapse graph.val vertex)

theorem level_flat_nonentry_valid_bound (listing : FiniteListing V) (h : V) (graph : FlatStrongGraph V h) :
    levelFlatNonentryValidCount listing h graph ≤ listing.elements.length - 1 :=
  level_selection_excludes_point_bound listing h _ (fun _ selected => selected.1)

def LevelFlatNonentryStratum (listing : FiniteListing V) (h : V) (valid : Nat) :=
  {graph : FlatStrongGraph V h // levelFlatNonentryValidCount listing h graph = valid}

noncomputable def levelFlatNonentryStratumListing (listing : FiniteListing V) (h : V) (valid : Nat) :
    FiniteListing (LevelFlatNonentryStratum listing h valid) :=
  subtypeListing (flatStrongGraphListing listing h) _

noncomputable def levelFlatNonentryDistribution (listing : FiniteListing V) (h : V) (valid : Nat) : Nat :=
  finiteCardinality ⟨levelFlatNonentryStratumListing listing h valid⟩

noncomputable def levelFlatNonentryValidTag (listing : FiniteListing V) (h : V) (graph : FlatStrongGraph V h) :
    Fin listing.elements.length :=
  ⟨levelFlatNonentryValidCount listing h graph, by
    have bound := level_flat_nonentry_valid_bound listing h graph
    have positive := finite_listing_positive listing h
    omega⟩

theorem level_flat_nonentry_tag_iff (listing : FiniteListing V) (h : V) (graph : FlatStrongGraph V h)
    (valid : Fin listing.elements.length) :
    levelFlatNonentryValidTag listing h graph = valid ↔ levelFlatNonentryValidCount listing h graph = valid.val :=
  ⟨fun same => congrArg Fin.val same, fun same => Fin.ext same⟩

theorem level_flat_nonentry_tag_count (listing : FiniteListing V) (h : V) (valid : Fin listing.elements.length) :
    ((flatStrongGraphListing listing h).elements.filter
      (fun graph => decide (levelFlatNonentryValidTag listing h graph = valid))).length =
        levelFlatNonentryDistribution listing h valid.val := by
  classical
  rw [levelFlatNonentryDistribution, cardinality_from_listing _ (levelFlatNonentryStratumListing listing h valid.val)]
  change _ = (subtypeListing (flatStrongGraphListing listing h)
    (fun graph => levelFlatNonentryValidCount listing h graph = valid.val)).elements.length
  rw [subtypeListing_length]
  apply congrArg List.length
  apply List.filter_congr
  intro graph _
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, level_flat_nonentry_tag_iff])

theorem level_flat_native_moment_distribution (listing : FiniteListing V) (h : V) (marks : Nat) :
    Binomial (listing.elements.length - 1) marks * levelRefinedNativeFixedMarkCount listing.elements.length marks =
      NatPrefixSum listing.elements.length (fun valid => Binomial valid marks * levelFlatNonentryDistribution listing h valid) := by
  have grouped := finite_weighted_grouping (flatStrongGraphListing listing h).elements
    (finListing listing.elements.length) (levelFlatNonentryValidTag listing h) (fun valid => Binomial valid.val marks)
  apply (level_flat_native_fixed_mark_moment listing h marks).trans
  apply grouped.trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro valid _
  rw [level_flat_nonentry_tag_count]
  exact Nat.mul_comm _ _

theorem level_flat_native_integer_moment (listing : FiniteListing V) (h : V) (marks : Nat) :
    IntBinomialTransform (listing.elements.length - 1)
      (fun valid => (levelFlatNonentryDistribution listing h valid : Int)) marks =
        (Binomial (listing.elements.length - 1) marks : Int) *
          (levelRefinedNativeFixedMarkCount listing.elements.length marks : Int) := by
  have horizon : listing.elements.length - 1 + 1 = listing.elements.length := by
    have positive := finite_listing_positive listing h
    omega
  have cast := sum_map_nat_cast (finListing listing.elements.length).elements
    (fun valid => Binomial valid.val marks * levelFlatNonentryDistribution listing h valid.val)
  simp only [Int.natCast_mul] at cast
  rw [IntBinomialTransform, horizon]
  exact cast.trans (congrArg (fun value : Nat => (value : Int))
    (level_flat_native_moment_distribution listing h marks).symm)

end ReducibleFlow.Formal

