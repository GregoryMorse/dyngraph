module
public import CanonicalPhysicalEntryCore

@[expose] public section

/-! Every ORIGINAL graph supplies the exact independent inflation data
on its surviving physical-entry core. This removes quotient-label choices
from the whole labeled-family decomposition. -/
namespace ReducibleFlow.Formal

universe u

theorem canonical_physical_inflation_fiber_iff (state : MarkedStrongState.{u})
    (a : state.carrier) (q : {v // CanonicalCoreVisible state v}) :
    canonicalMarkedCoreVertex state a = canonicalMarkedCoreVertex state q.val ↔
      (canonicalPhysicalInflationFrame state).label a = q := by
  constructor
  · intro same
    exact (congrArg (canonicalCoreEntryLabels state).forward same).trans
      ((canonicalCoreEntryLabels state).right_inverse q)
  · intro same
    have projected := congrArg (canonicalCoreEntryLabels state).backward same
    exact ((canonicalCoreEntryLabels state).left_inverse (canonicalMarkedCoreVertex state a)).symm.trans projected

theorem canonical_physical_inflation_same_fiber_iff (state : MarkedStrongState.{u})
    (a b : state.carrier) :
    canonicalCleanSameFiber state a b ↔
      (canonicalPhysicalInflationFrame state).label a = (canonicalPhysicalInflationFrame state).label b := by
  apply (canonical_marked_core_vertex_eq_iff state a b).symm.trans
  exact ⟨congrArg (canonicalCoreEntryLabels state).forward,
    fun same => label_iso_injective (canonicalCoreEntryLabels state) same⟩

theorem canonical_physical_inflation_quotient (state : MarkedStrongState.{u}) :
    quotientRelation state.relation (canonicalPhysicalInflationFrame state).label =
      (canonicalPhysicalEntryCore state).relation := by
  have same : ∀ q r : {v // CanonicalCoreVisible state v},
      canonicalMarkedCoreVertex state q.val = canonicalMarkedCoreVertex state r.val ↔ q = r := by
    intro q r
    exact ⟨fun eq => Subtype.ext (canonical_core_visible_vertex_injective state q.val r.val q.property r.property eq),
      congrArg (fun v : {v // CanonicalCoreVisible state v} => canonicalMarkedCoreVertex state v.val)⟩
  funext q r
  apply propext
  change (_ ≠ _ ∧ ∃ a b, _ = _ ∧ _ = _ ∧ state.relation a b) ↔
    (canonicalMarkedCoreVertex state q.val ≠ canonicalMarkedCoreVertex state r.val ∧
      ∃ a b, canonicalMarkedCoreVertex state a = canonicalMarkedCoreVertex state q.val ∧
        canonicalMarkedCoreVertex state b = canonicalMarkedCoreVertex state r.val ∧ state.relation a b)
  constructor
  · rintro ⟨different, a, b, first, second, edge⟩
    exact ⟨fun eq => different ((same q r).mp eq), a, b,
      (canonical_physical_inflation_fiber_iff state a q).mpr first,
      (canonical_physical_inflation_fiber_iff state b r).mpr second, edge⟩
  · rintro ⟨different, a, b, first, second, edge⟩
    exact ⟨fun eq => different ((same q r).mpr eq), a, b,
      (canonical_physical_inflation_fiber_iff state a q).mp first,
      (canonical_physical_inflation_fiber_iff state b r).mp second, edge⟩

noncomputable def canonicalPhysicalOriginalInflationGraph (state : MarkedStrongState.{u})
    (loopless : ∀ a, ¬ state.relation a a) :
    SingleEntryInflationGraph (canonicalPhysicalEntryCore state).relation
      (canonicalPhysicalInflationFrame state).label (canonicalPhysicalInflationFrame state).entry := by
  let frame := canonicalPhysicalInflationFrame state
  refine ⟨state.relation, loopless, ?_, ?_, ?_, canonical_physical_inflation_quotient state⟩
  · intro a b same
    change (canonicalCoreEntryLabels state).forward (canonicalMarkedCoreVertex state a) =
      (canonicalCoreEntryLabels state).forward (canonicalMarkedCoreVertex state b) at same
    have oldSame := label_iso_injective (canonicalCoreEntryLabels state) same
    apply reach_mono (h := canonical_marked_core_strong_fibers state a b oldSame)
    intro x y edge
    exact ⟨congrArg (canonicalCoreEntryLabels state).forward edge.1,
      congrArg (canonicalCoreEntryLabels state).forward edge.2.1, edge.2.2⟩
  · intro q
    have localHU := canonical_original_fiber_hu state (canonicalMarkedCoreVertex state q.val)
    have predicateEq : (fun a => canonicalMarkedCoreVertex state a = canonicalMarkedCoreVertex state q.val) =
        (fun a => frame.label a = q) := by
      funext a
      apply propext
      exact canonical_physical_inflation_fiber_iff state a q
    have entryEq : (canonicalOriginalInflationFrame state).entry (canonicalMarkedCoreVertex state q.val) = q.val :=
      congrArg Subtype.val ((canonicalCoreEntryLabels state).right_inverse q)
    rw [predicateEq, entryEq] at localHU
    exact localHU
  · intro a b edge different
    have separated : canonicalMarkedCoreVertex state a ≠ canonicalMarkedCoreVertex state b :=
      fun eq => different (congrArg (canonicalCoreEntryLabels state).forward eq)
    exact canonical_original_cross_entry state a b edge separated

noncomputable def canonicalPhysicalOriginalInflationData (state : MarkedStrongState.{u})
    (loopless : ∀ a, ¬ state.relation a a) :
    SingleEntryInflationData (canonicalPhysicalEntryCore state).relation
      (canonicalPhysicalInflationFrame state).label (canonicalPhysicalInflationFrame state).entry :=
  singleEntryInflationGraphToData (canonicalPhysicalInflationFrame state).entry_in
    (canonicalPhysicalOriginalInflationGraph state loopless)

theorem canonical_physical_original_inflation_reconstructs (state : MarkedStrongState.{u})
    (loopless : ∀ a, ¬ state.relation a a) :
    singleEntryInflationRelation (canonicalPhysicalOriginalInflationData state loopless) = state.relation := by
  have same := single_entry_inflation_graph_roundtrip (canonicalPhysicalInflationFrame state).entry_in
    (canonicalPhysicalInflationFrame state).core_loopless (canonicalPhysicalOriginalInflationGraph state loopless)
  have projected := congrArg (fun graph : SingleEntryInflationGraph (canonicalPhysicalEntryCore state).relation
    (canonicalPhysicalInflationFrame state).label (canonicalPhysicalInflationFrame state).entry => graph.val) same
  change singleEntryInflationRelation (canonicalPhysicalOriginalInflationData state loopless) = state.relation at projected
  exact projected

end ReducibleFlow.Formal

