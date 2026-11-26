module
public import InflationCanonicalCoreIso

@[expose] public section

/-! The ORIGINAL canonical fiber on a fixed safe label-entry frame,
not the generic single-entry interface graph population. Actual canonical
fiber geometry and physical surviving entries yield all internal/port
conditions. Both whole graph/data inverse maps are then proved. -/
namespace ReducibleFlow.Formal

universe u v

noncomputable def canonicalInflationOriginalState
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (graph : StrongRootedGraph V (frame.entry core.header)) : MarkedStrongState.{v} where
  carrier := V
  vertices := frame.vertices
  relation := graph.val
  header := frame.entry core.header
  marks a := core.marks (frame.label a)
  strong := graph.property.1
  headerValid := graph.property.2.2

/-- Literal fixed-frame canonical-core fiber: the ACTUAL canonical
maximal-region equivalence equals the specified label partition, its
quotient is the supplied core, and every specified physical entry survives.
No local HU, outgoing-port or evaluator correctness law is assumed here. -/
def CanonicalInflationFiber
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) :=
  {graph : StrongRootedGraph V (frame.entry core.header) //
    (∀ a b, canonicalCleanSameFiber (canonicalInflationOriginalState frame graph) a b ↔
      frame.label a = frame.label b) ∧
    quotientRelation graph.val frame.label = core.relation ∧
    ∀ q, CanonicalCoreVisible (canonicalInflationOriginalState frame graph) (frame.entry q)}

theorem canonical_inflation_fiber_original_entry
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (graph : CanonicalInflationFiber frame) (a : V) :
    (canonicalOriginalInflationFrame (canonicalInflationOriginalState frame graph.val)).entry
      (canonicalMarkedCoreVertex (canonicalInflationOriginalState frame graph.val) a) =
      frame.entry (frame.label a) := by
  let state := canonicalInflationOriginalState frame graph.val
  have same : canonicalMarkedCoreVertex state (frame.entry (frame.label a)) = canonicalMarkedCoreVertex state a :=
    (canonical_marked_core_vertex_eq_iff state _ _).mpr
      ((graph.property.1 _ _).mpr (frame.entry_in (frame.label a)))
  rw [← same]
  exact canonical_core_representative_fixes_visible state (frame.entry (frame.label a))
    (graph.property.2.2 (frame.label a))

noncomputable def canonicalInflationFiberInterface
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (graph : CanonicalInflationFiber frame) :
    SingleEntryInflationGraph core.relation frame.label frame.entry := by
  let state := canonicalInflationOriginalState frame graph.val
  have same : ∀ a b, canonicalMarkedCoreVertex state a = canonicalMarkedCoreVertex state b ↔
      frame.label a = frame.label b := by
    intro a b
    exact (canonical_marked_core_vertex_eq_iff state a b).trans (graph.property.1 a b)
  refine ⟨graph.val.val, graph.val.property.2.1, ?_, ?_, ?_, graph.property.2.1⟩
  · intro a b labels
    apply reach_mono (h := canonical_marked_core_strong_fibers state a b ((same a b).mpr labels))
    intro x y edge
    exact ⟨(same x a).mp edge.1, (same y a).mp edge.2.1, edge.2.2⟩
  · intro q
    have localHU := canonical_original_fiber_hu state (canonicalMarkedCoreVertex state (frame.entry q))
    have predicateEq : (fun a => canonicalMarkedCoreVertex state a = canonicalMarkedCoreVertex state (frame.entry q)) =
        (fun a => frame.label a = q) := by
      funext a
      apply propext
      simpa only [frame.entry_in q] using same a (frame.entry q)
    have entryEq := canonical_inflation_fiber_original_entry frame graph (frame.entry q)
    rw [frame.entry_in q] at entryEq
    rw [predicateEq, entryEq] at localHU
    exact localHU
  · intro a b edge different
    have crossed := canonical_original_cross_entry state a b edge
      (fun eq => different ((same a b).mp eq))
    exact crossed.trans (canonical_inflation_fiber_original_entry frame graph b)

noncomputable def canonicalInflationFiberToData
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (graph : CanonicalInflationFiber frame) :
    SingleEntryInflationData core.relation frame.label frame.entry :=
  singleEntryInflationGraphToData frame.entry_in (canonicalInflationFiberInterface frame graph)

noncomputable def canonicalInflationDataToFiber
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry) :
    CanonicalInflationFiber frame :=
  ⟨⟨singleEntryInflationRelation data, (frame.inflated data).strong,
      single_entry_inflation_loopless data, (frame.inflated data).headerValid⟩,
    inflation_frame_canonical_same_fiber_iff frame data,
    single_entry_inflation_quotient data frame.entry_in frame.core_loopless,
    inflation_frame_entry_visible frame data⟩

/-- Entire ORIGINAL canonical graph fiber roundtrip. Internal and cross
edges, the label partition, physical entries and marks all remain exact. -/
theorem canonical_inflation_fiber_roundtrip
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (graph : CanonicalInflationFiber frame) :
    canonicalInflationDataToFiber frame (canonicalInflationFiberToData frame graph) = graph := by
  apply Subtype.ext
  apply Subtype.ext
  have same := single_entry_inflation_graph_roundtrip frame.entry_in frame.core_loopless
    (canonicalInflationFiberInterface frame graph)
  exact congrArg (fun g : SingleEntryInflationGraph core.relation frame.label frame.entry => g.val) same

/-- Entire independent cell-data roundtrip through the ACTUAL canonical
fiber, not an assumed generic-interface-to-canonical identification. -/
theorem canonical_inflation_data_roundtrip
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry) :
    canonicalInflationFiberToData frame (canonicalInflationDataToFiber frame data) = data :=
  single_entry_inflation_data_roundtrip frame.entry_in frame.core_loopless data

noncomputable def canonicalInflationFiberDataLabels
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) :
    LabelIso (CanonicalInflationFiber frame)
      (SingleEntryInflationData core.relation frame.label frame.entry) where
  forward := canonicalInflationFiberToData frame
  backward := canonicalInflationDataToFiber frame
  left_inverse := canonical_inflation_fiber_roundtrip frame
  right_inverse := canonical_inflation_data_roundtrip frame

end ReducibleFlow.Formal

