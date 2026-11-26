module
public import CanonicalInflationFiberCounting
public import ColorPopulationVectors
public import SourcePartitionSubsetGrouping

@[expose] public section

/-! Physical labeled inflation frames retain each core vertex as its
own designated entry. Added labels can go ONLY to genuine inflatable
positions. This supplies the actual frame sum before multinomial grouping. -/
namespace ReducibleFlow.Formal

universe u v

noncomputable def inflationPositionListing (core : MarkedStrongState.{u}) :
    FiniteListing {q // CanonicalInflatablePosition core q} :=
  subtypeListing core.vertices _

noncomputable def canonicalInflationLabelFrame
    (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (loopless : ∀ q, ¬ core.relation q q) (shape : CoreSelfcoreShape core)
    (tag : A → {q // CanonicalInflatablePosition core q}) :
    CanonicalCoreInflationFrame core (Sum core.carrier A) where
  vertices := sumListing core.vertices extras
  label a := match a with
    | .inl q => q
    | .inr a => (tag a).val
  entry := Sum.inl
  entry_in _ := rfl
  noninflatable_singleton := by
    intro q absent a member
    cases a with
    | inl r => exact congrArg Sum.inl member
    | inr a => exact False.elim (absent (member ▸ (tag a).property))
  core_loopless := loopless
  core_shape := shape

noncomputable def inflationLabelFrameCellLabels
    (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (loopless : ∀ q, ¬ core.relation q q) (shape : CoreSelfcoreShape core)
    (tag : A → {q // CanonicalInflatablePosition core q}) (q : core.carrier) :
    LabelIso (InflationPhysicalCell (canonicalInflationLabelFrame core extras loopless shape tag) q)
      (Option {a : A // (tag a).val = q}) where
  forward a := match a with
    | ⟨.inl _, _⟩ => none
    | ⟨.inr a, member⟩ => some ⟨a, member⟩
  backward a := match a with
    | none => ⟨.inl q, rfl⟩
    | some a => ⟨.inr a.val, a.property⟩
  left_inverse := by
    intro a
    rcases a with ⟨a, member⟩
    cases a with
    | inl r => exact Subtype.ext (congrArg Sum.inl member.symm)
    | inr a => rfl
  right_inverse := by
    intro a
    cases a <;> rfl

theorem inflation_label_frame_cell_size
    (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (loopless : ∀ q, ¬ core.relation q q) (shape : CoreSelfcoreShape core)
    (tag : A → {q // CanonicalInflatablePosition core q}) (q : core.carrier) :
    (inflationPhysicalCellListing (canonicalInflationLabelFrame core extras loopless shape tag) q).elements.length =
      1 + (tagFiberListing extras (fun a => (tag a).val) q).elements.length := by
  let labels := inflationLabelFrameCellLabels core extras loopless shape tag q
  have count := bijection_listing_length
    (inflationPhysicalCellListing (canonicalInflationLabelFrame core extras loopless shape tag) q)
    (optionListing (tagFiberListing extras (fun a => (tag a).val) q))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact count.trans ((option_listing_size (tagFiberListing extras (fun a => (tag a).val) q)).trans
    (Nat.add_comm _ _))

noncomputable def canonicalInflationLabeledFamily
    (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (loopless : ∀ q, ¬ core.relation q q) (shape : CoreSelfcoreShape core) :=
  Sigma (fun tag : A → {q // CanonicalInflatablePosition core q} =>
    CanonicalInflationFiber (canonicalInflationLabelFrame core extras loopless shape tag))

noncomputable def canonicalInflationLabeledFamilyListing
    (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (loopless : ∀ q, ¬ core.relation q q) (shape : CoreSelfcoreShape core) :
    FiniteListing (canonicalInflationLabeledFamily core extras loopless shape) :=
  sigmaListing (generalPiListing extras (fun _ => inflationPositionListing core))
    (fun tag => canonicalInflationFiberListing (canonicalInflationLabelFrame core extras loopless shape tag))

/-- Entire physical label-frame sum: entries remain fixed, every added
label is assigned once, and each frame contributes its actual graph fiber. -/
theorem canonical_inflation_labeled_frame_sum
    (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (loopless : ∀ q, ¬ core.relation q q) (shape : CoreSelfcoreShape core) :
    finiteCardinality ⟨canonicalInflationLabeledFamilyListing core extras loopless shape⟩ =
      ((generalPiListing extras (fun _ => inflationPositionListing core)).elements.map (fun tag =>
        (core.vertices.elements.map (fun q =>
          StrongRootNumber (1 + (tagFiberListing extras (fun a => (tag a).val) q).elements.length) *
          (2 ^ (1 + (tagFiberListing extras (fun a => (tag a).val) q).elements.length) - 1) ^
            graphOutDegree core.vertices core.relation q)).prod)).sum := by
  have sum := cardinality_sigma (generalPiListing extras (fun _ => inflationPositionListing core))
    (fun tag => ⟨canonicalInflationFiberListing (canonicalInflationLabelFrame core extras loopless shape tag)⟩)
    ⟨canonicalInflationLabeledFamilyListing core extras loopless shape⟩
  apply sum.trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro tag _
  have count := canonical_inflation_fiber_degree_count (canonicalInflationLabelFrame core extras loopless shape tag)
  apply count.trans
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  rw [inflation_label_frame_cell_size]

end ReducibleFlow.Formal

