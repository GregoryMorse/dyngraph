module
public import CoreCountingModels
public import CountingPackages
public import WeightedPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u v

theorem core_pointed_count_native (size : Nat) : corePointedCount size = StrongRootNumber size := by
  have same : corePointedCount size = strongRoot size := by cases size <;> rfl
  exact same.trans (strongRoot_eq_native size)

theorem core_outdegree_native (core : MarkedStrongState.{u}) (q : core.carrier) :
    Nat.card {r : core.carrier // core.relation q r} = graphOutDegree core.vertices core.relation q := by
  letI := core_listing_finite core.vertices
  exact (outdegree_bridge core.vertices core.relation q).symm

theorem core_frame_product_native {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) :
    coreFrameProduct frame = (core.vertices.elements.map (fun q =>
      StrongRootNumber (inflationPhysicalCellListing frame q).elements.length *
      (2^(inflationPhysicalCellListing frame q).elements.length-1)^graphOutDegree core.vertices core.relation q)).prod := by
  letI := core_listing_finite core.vertices
  unfold coreFrameProduct
  rw [listing_product core.vertices]
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  unfold coreCellFactor
  have size := listing_nat_card (inflationPhysicalCellListing frame q)
  change Nat.card {a : V // frame.label a = q} = (inflationPhysicalCellListing frame q).elements.length at size
  rw [size, core_pointed_count_native, core_outdegree_native]

theorem core_frame_count {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) : Nat.card (CanonicalInflationFiber frame) = coreFrameProduct frame := by
  rw [core_frame_product_native]
  exact (native_card_eq_nat_card _).symm.trans (canonical_inflation_fiber_degree_count frame)

theorem core_multinomial_native (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (counts : CorePopulations core extras.elements.length) :
    coreMultinomial core extras counts = colorPopulationVectorCoefficient extras (inflationPositionListing core) counts := by
  letI := core_positions_finite core
  have represented : (∃ tag : A → {q // CanonicalInflatablePosition core q},
      ∀ q, Nat.card {a : A // tag a = q} = (counts q).val) ↔
      ∃ tag : A → {q // CanonicalInflatablePosition core q}, colorPopulationVector extras tag = counts := by
    constructor
    · rintro ⟨tag, sizes⟩
      refine ⟨tag, funext (fun q => Fin.ext ?_)⟩
      exact (listing_nat_card (tagFiberListing extras tag q)).symm.trans (sizes q)
    · rintro ⟨tag, same⟩
      refine ⟨tag, fun q => ?_⟩
      exact (listing_nat_card (tagFiberListing extras tag q)).trans (congrArg Fin.val (congrFun same q))
  unfold coreMultinomial colorPopulationVectorCoefficient
  rw [← represented]
  split
  · rw [listing_product (inflationPositionListing core)]
    simp only [native_factorial_eq]
  · rfl

theorem core_population_product_native (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (counts : CorePopulations core extras.elements.length) :
    corePopulationProduct core counts = canonicalInflationProfileWeight core extras counts := by
  letI := core_listing_finite core.vertices
  unfold corePopulationProduct canonicalInflationProfileWeight
  rw [listing_product core.vertices]
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  have size : 1+coreExtraCount core counts q = inflationProfileCellSize core extras counts q := by
    unfold coreExtraCount inflationProfileCellSize
    split <;> rfl
  unfold coreCellFactor
  rw [size, core_pointed_count_native, core_outdegree_native]

theorem core_allocation_count (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (loopless : Loopless core.relation) (shape : CoreSelfcoreShape core) :
    (Nat.card (CanonicalInflationUnframedGraphs core extras loopless shape) : Int) = coreInflationSum core extras := by
  letI := core_positions_finite core
  have physical := canonical_inflation_unframed_multinomial_sum core extras loopless shape
  rw [native_card_eq_nat_card] at physical
  refine physical.trans ?_
  unfold coreInflationSum
  rw [listing_sum (colorPopulationVectorListing extras (inflationPositionListing core))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro counts _
  rw [core_multinomial_native, core_population_product_native]

theorem core_frame_marks_iff {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) (graph : CanonicalInflationFiber frame) :
    (∀ a, core.marks (frame.label a) → T1T2Collapse graph.val.val a) ↔ core.AllMarksValid := by
  let data := canonicalInflationFiberToData frame graph
  have relation : singleEntryInflationRelation data = graph.val.val :=
    congrArg (fun g : CanonicalInflationFiber frame => g.val.val) (canonical_inflation_fiber_roundtrip frame graph)
  have validity := canonical_inflation_frame_joint_validity_iff frame data
  change core.AllMarksValid ↔ ∀ a, core.marks (frame.label a) → T1T2Collapse (singleEntryInflationRelation data) a at validity
  rw [relation] at validity
  exact validity.symm

theorem core_filter_card {A : Type u} (keep : A → Prop) (condition : Prop)
    (same : ∀ a, keep a ↔ condition) : Nat.card {a : A // keep a} = if condition then Nat.card A else 0 := by
  by_cases good : condition
  · rw [ite_eq_left good]
    exact Nat.card_congr ⟨Subtype.val, (fun a => ⟨a, (same a).mpr good⟩), fun _ => rfl, fun _ => rfl⟩
  · rw [ite_eq_right good]
    letI : IsEmpty {a : A // keep a} := ⟨fun a => good ((same a.val).mp a.property)⟩
    simp

theorem core_marked_frame_count {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) :
    Nat.card (CoreMarkedFrameFiber frame) = if core.AllMarksValid then coreFrameProduct frame else 0 := by
  unfold CoreMarkedFrameFiber
  rw [core_filter_card _ core.AllMarksValid (core_frame_marks_iff frame), core_frame_count]

theorem core_unframed_marks_iff (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (loopless : Loopless core.relation) (shape : CoreSelfcoreShape core)
    (graph : CanonicalInflationUnframedGraphs core extras loopless shape) :
    (canonicalInflationLabeledState core extras graph.val).AllMarksValid ↔ core.AllMarksValid := by
  obtain ⟨⟨tag, fiber⟩, same⟩ := graph.property
  rw [← same]
  change (canonicalInflationLabeledState core extras fiber.val).AllMarksValid ↔ _
  rw [← canonical_inflation_label_frame_original_state core extras loopless shape tag fiber.val]
  exact core_frame_marks_iff (canonicalInflationLabelFrame core extras loopless shape tag) fiber

theorem core_marked_allocation_count (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (loopless : Loopless core.relation) (shape : CoreSelfcoreShape core) :
    (Nat.card (CoreMarkedUnframedFiber core extras loopless shape) : Int) =
      if core.AllMarksValid then coreInflationSum core extras else 0 := by
  unfold CoreMarkedUnframedFiber
  rw [core_filter_card _ core.AllMarksValid (core_unframed_marks_iff core extras loopless shape)]
  split
  · exact core_allocation_count core extras loopless shape
  · rfl

theorem core_counting_package : CoreCountingSpecification.{u, v} := by
  refine ⟨canonical_marked_core_header_singleton, canonical_marked_core_mark_singleton,
    (fun state S e maximal v => canonical_marked_core_entry_fiber state S e v maximal), ?_, canonical_marked_core_joint_validity_iff,
    canonical_core_selfcore_shape, canonical_maximum_entry_inflatable, canonical_inflatable_position_unique_maximum,
    (fun _ _ => core_frame_count), (fun _ _ => core_marked_frame_count),
    (fun core _ => core_allocation_count core), (fun core _ => core_marked_allocation_count core)⟩
  intro state v guarded
  apply canonical_clean_core_outside_validity_iff state v
  intro region member
  rcases guarded with header | marked
  · exact region.property.1.2.1 (header ▸ member)
  · exact region.property.1.2.2 v member marked

#print axioms core_counting_package
end ReducibleFlow.Statement
