module
public import CanonicalInflationLabelRecovery

@[expose] public section

/-! The whole label-frame sum grouped by literal added-label population
vectors. Its coefficients are proved multinomial quotients; unrealizable
vectors have coefficient zero, including empty sets of allowed positions. -/
namespace ReducibleFlow.Formal

universe u v

noncomputable def inflationProfileCellSize (core : MarkedStrongState.{u})
    {A : Type v} (extras : FiniteListing A)
    (counts : ColorPopulationVector extras {q // CanonicalInflatablePosition core q})
    (q : core.carrier) : Nat := by
  classical
  exact if position : CanonicalInflatablePosition core q then 1 + (counts ⟨q, position⟩).val else 1

theorem inflation_label_profile_cell_size (core : MarkedStrongState.{u})
    {A : Type v} (extras : FiniteListing A)
    (tag : A → {q // CanonicalInflatablePosition core q}) (q : core.carrier) :
    1 + (tagFiberListing extras (fun a => (tag a).val) q).elements.length =
      inflationProfileCellSize core extras (colorPopulationVector extras tag) q := by
  classical
  unfold inflationProfileCellSize
  by_cases position : CanonicalInflatablePosition core q
  · rw [dite_eq_left position]
    have predicateEq : (fun a => (tag a).val = q) = (fun a => tag a = ⟨q, position⟩) := by
      funext a
      apply propext
      exact ⟨fun same => Subtype.ext same, fun same => congrArg Subtype.val same⟩
    change 1 + (subtypeListing extras (fun a => (tag a).val = q)).elements.length =
      1 + (subtypeListing extras (fun a => tag a = ⟨q, position⟩)).elements.length
    rw [predicateEq]
  · rw [dite_eq_right position]
    have empty : ∀ a : {a : A // (tag a).val = q}, False :=
      fun a => position (a.property ▸ (tag a.val).property)
    have zero := (cardinality_from_listing
      ⟨tagFiberListing extras (fun a => (tag a).val) q⟩
      (tagFiberListing extras (fun a => (tag a).val) q)).symm.trans
        (cardinality_empty _ empty)
    rw [zero]

noncomputable def canonicalInflationProfileWeight (core : MarkedStrongState.{u})
    {A : Type v} (extras : FiniteListing A)
    (counts : ColorPopulationVector extras {q // CanonicalInflatablePosition core q}) : Nat :=
  (core.vertices.elements.map (fun q =>
    StrongRootNumber (inflationProfileCellSize core extras counts q) *
    (2 ^ inflationProfileCellSize core extras counts q - 1) ^
      graphOutDegree core.vertices core.relation q)).prod

/-- Actual unframed graph cardinality grouped by added-label profiles.
Every original graph occurs once, and the coefficient is the exact
factorial multinomial on the genuine allowed positions. -/
theorem canonical_inflation_unframed_multinomial_sum
    (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (loopless : ∀ q, ¬ core.relation q q) (shape : CoreSelfcoreShape core) :
    (finiteCardinality ⟨canonicalInflationUnframedListing core extras loopless shape⟩ : Int) =
      ((colorPopulationVectorListing extras (inflationPositionListing core)).elements.map (fun counts =>
        (colorPopulationVectorCoefficient extras (inflationPositionListing core) counts : Int) *
        (canonicalInflationProfileWeight core extras counts : Int))).sum := by
  have original := (canonical_inflation_unframed_count core extras loopless shape).trans
    (canonical_inflation_labeled_frame_sum core extras loopless shape)
  have profiles :
      ((generalPiListing extras (fun _ => inflationPositionListing core)).elements.map (fun tag =>
        (core.vertices.elements.map (fun q =>
          StrongRootNumber (1 + (tagFiberListing extras (fun a => (tag a).val) q).elements.length) *
          (2 ^ (1 + (tagFiberListing extras (fun a => (tag a).val) q).elements.length) - 1) ^
            graphOutDegree core.vertices core.relation q)).prod)).sum =
      ((generalPiListing extras (fun _ => inflationPositionListing core)).elements.map (fun tag =>
        canonicalInflationProfileWeight core extras (colorPopulationVector extras tag))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro tag _
    apply congrArg List.prod
    apply List.map_congr_left
    intro q _
    rw [inflation_label_profile_cell_size]
  have signed := congrArg (fun n : Nat => (n : Int)) (original.trans profiles)
  have cast := (sum_map_nat_cast
    (generalPiListing extras (fun _ => inflationPositionListing core)).elements
    (fun tag => canonicalInflationProfileWeight core extras (colorPopulationVector extras tag))).symm
  exact signed.trans (cast.trans (color_population_vector_weighted_grouping extras
    (inflationPositionListing core) (fun counts => (canonicalInflationProfileWeight core extras counts : Int))))

end ReducibleFlow.Formal

