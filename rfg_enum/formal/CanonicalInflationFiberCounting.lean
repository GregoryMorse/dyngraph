module
public import CanonicalInflationCellChoices
public import GraphMassWeights

@[expose] public section

/-! Whole fixed-safe-frame canonical fiber cardinality from independent
literal W cells and nonempty source subsets per actual core arc. This is
an all-order graph count, not a finite control or an evaluator assumption.
Summing label frames/multinomials and the native selfcore table remain. -/
namespace ReducibleFlow.Formal

universe u v

noncomputable def inflationPhysicalCellListing
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) (q : core.carrier) :
    FiniteListing (InflationPhysicalCell frame q) := subtypeListing frame.vertices _

noncomputable def inflationCoreArcListing (core : MarkedStrongState.{u}) :
    FiniteListing (InflationCoreArc core) :=
  subtypeListing (productListing core.vertices core.vertices) _

noncomputable def inflationInternalChoicesListing
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) :
    FiniteListing (∀ q, StrongRootedGraph (InflationPhysicalCell frame q)
      ⟨frame.entry q, frame.entry_in q⟩) :=
  generalPiListing core.vertices (fun q =>
    strongRootedGraphListing (inflationPhysicalCellListing frame q) ⟨frame.entry q, frame.entry_in q⟩)

noncomputable def inflationOutgoingChoicesListing
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) :
    FiniteListing (∀ arc : InflationCoreArc core,
      {bits : InflationPhysicalCell frame arc.val.1 → Prop // ∃ a, bits a}) :=
  generalPiListing (inflationCoreArcListing core) (fun arc =>
    nonemptyPredicateListing (inflationPhysicalCellListing frame arc.val.1))

noncomputable def inflationIndependentCellsListing
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) : FiniteListing (InflationIndependentCells frame) :=
  productListing (inflationInternalChoicesListing frame) (inflationOutgoingChoicesListing frame)

noncomputable def canonicalInflationFiberListing
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) : FiniteListing (CanonicalInflationFiber frame) :=
  subtypeListing (strongRootedGraphListing frame.vertices (frame.entry core.header)) _

theorem inflation_physical_cell_size_positive
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) (q : core.carrier) :
    0 < (inflationPhysicalCellListing frame q).elements.length :=
  finite_listing_positive (inflationPhysicalCellListing frame q) ⟨frame.entry q, frame.entry_in q⟩

theorem inflation_independent_cells_count
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) :
    finiteCardinality ⟨inflationIndependentCellsListing frame⟩ =
      (core.vertices.elements.map (fun q =>
        StrongRootNumber (inflationPhysicalCellListing frame q).elements.length)).prod *
      ((inflationCoreArcListing core).elements.map (fun arc =>
        2 ^ (inflationPhysicalCellListing frame arc.val.1).elements.length - 1)).prod := by
  have productCount := cardinality_product ⟨inflationInternalChoicesListing frame⟩
    ⟨inflationOutgoingChoicesListing frame⟩ ⟨inflationIndependentCellsListing frame⟩
  have internal := cardinality_pi_general core.vertices
    (fun q => ⟨strongRootedGraphListing (inflationPhysicalCellListing frame q)
      ⟨frame.entry q, frame.entry_in q⟩⟩) ⟨inflationInternalChoicesListing frame⟩
  have outgoing := cardinality_pi_general (inflationCoreArcListing core)
    (fun arc => ⟨nonemptyPredicateListing (inflationPhysicalCellListing frame arc.val.1)⟩)
    ⟨inflationOutgoingChoicesListing frame⟩
  have internalValue := internal.trans (congrArg List.prod (List.map_congr_left (fun q _ =>
    strong_rooted_graph_count_by_size (inflationPhysicalCellListing frame q)
      ⟨frame.entry q, frame.entry_in q⟩)))
  have outgoingValue := outgoing.trans (congrArg List.prod (List.map_congr_left (fun arc _ =>
    nonempty_predicate_count (inflationPhysicalCellListing frame arc.val.1))))
  have both :
      (finiteCardinality ⟨inflationInternalChoicesListing frame⟩,
        finiteCardinality ⟨inflationOutgoingChoicesListing frame⟩) =
      ((core.vertices.elements.map (fun q =>
        StrongRootNumber (inflationPhysicalCellListing frame q).elements.length)).prod,
        ((inflationCoreArcListing core).elements.map (fun arc =>
          2 ^ (inflationPhysicalCellListing frame arc.val.1).elements.length - 1)).prod) :=
    Prod.ext internalValue outgoingValue
  exact productCount.trans (congrArg (fun pair : Nat × Nat => pair.1 * pair.2) both)

/-- Complete original canonical fiber cardinality, with every internal
edge/outgoing subset counted once through the proved whole inverse maps. -/
theorem canonical_inflation_fiber_count
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) :
    finiteCardinality ⟨canonicalInflationFiberListing frame⟩ =
      (core.vertices.elements.map (fun q =>
        StrongRootNumber (inflationPhysicalCellListing frame q).elements.length)).prod *
      ((inflationCoreArcListing core).elements.map (fun arc =>
        2 ^ (inflationPhysicalCellListing frame arc.val.1).elements.length - 1)).prod := by
  have whole := cardinality_bijection ⟨canonicalInflationFiberListing frame⟩
    ⟨inflationIndependentCellsListing frame⟩
    (fun graph => inflationDataToIndependentCells frame (canonicalInflationFiberToData frame graph))
    (fun cells => canonicalInflationDataToFiber frame (inflationIndependentCellsToData frame cells))
    (by intro graph; rw [inflation_independent_cells_data_roundtrip, canonical_inflation_fiber_roundtrip])
    (by intro cells; rw [canonical_inflation_data_roundtrip, inflation_independent_cells_roundtrip])
  exact whole.trans (inflation_independent_cells_count frame)

/-- The manuscript's complete per-core-vertex inflation factor, with
FULL actual core outdegree. Return arcs are not discarded here. -/
theorem canonical_inflation_fiber_degree_count
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) :
    finiteCardinality ⟨canonicalInflationFiberListing frame⟩ =
      (core.vertices.elements.map (fun q =>
        StrongRootNumber (inflationPhysicalCellListing frame q).elements.length *
        (2 ^ (inflationPhysicalCellListing frame q).elements.length - 1) ^
          graphOutDegree core.vertices core.relation q)).prod := by
  let capacity := fun q => 2 ^ (inflationPhysicalCellListing frame q).elements.length - 1
  have grouped :
      ((inflationCoreArcListing core).elements.map (fun arc => capacity arc.val.1)).prod =
      (core.vertices.elements.map (fun q => capacity q ^ graphOutDegree core.vertices core.relation q)).prod :=
    (graph_mass_weight_edges core.vertices capacity core.relation).symm
  have productEq := product_map_mul core.vertices.elements
    (fun q => StrongRootNumber (inflationPhysicalCellListing frame q).elements.length)
    (fun q => capacity q ^ graphOutDegree core.vertices core.relation q)
  exact (canonical_inflation_fiber_count frame).trans
    ((congrArg (fun n =>
      (core.vertices.elements.map (fun q =>
        StrongRootNumber (inflationPhysicalCellListing frame q).elements.length)).prod * n) grouped).trans
      productEq.symm)

end ReducibleFlow.Formal

