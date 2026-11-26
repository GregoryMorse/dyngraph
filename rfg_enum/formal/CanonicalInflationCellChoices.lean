module
public import CanonicalInflationFiberBijection
public import TaggedPredicateCounting
public import FinitePiBoundary

@[expose] public section

/-! Independent fixed-frame counting coordinates: one literal W graph
on each full physical cell and one nonempty source subset for each actual
core arc. No arbitrary unsupported bits or assumed counting laws. -/
namespace ReducibleFlow.Formal

universe u v

def InflationPhysicalCell {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) (q : core.carrier) := {a : V // frame.label a = q}

def InflationCoreArc (core : MarkedStrongState.{u}) :=
  {pair : core.carrier × core.carrier // core.relation pair.1 pair.2}

def InflationIndependentCells {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) :=
  (∀ q, StrongRootedGraph (InflationPhysicalCell frame q) ⟨frame.entry q, frame.entry_in q⟩) ×
  (∀ arc : InflationCoreArc core,
    {bits : InflationPhysicalCell frame arc.val.1 → Prop // ∃ a, bits a})

def inflationIndependentInternal {core : MarkedStrongState.{u}} {V : Type v}
    {frame : CanonicalCoreInflationFrame core V} (cells : InflationIndependentCells frame) (a b : V) : Prop :=
  ∃ (q : core.carrier) (first : frame.label a = q) (second : frame.label b = q), (cells.fst q).val ⟨a, first⟩ ⟨b, second⟩

def inflationIndependentOutgoing {core : MarkedStrongState.{u}} {V : Type v}
    {frame : CanonicalCoreInflationFrame core V} (cells : InflationIndependentCells frame)
    (a : V) (q : core.carrier) : Prop :=
  ∃ arc : InflationCoreArc core, ∃ first : frame.label a = arc.val.1,
    arc.val.2 = q ∧ (cells.snd arc).val ⟨a, first⟩

theorem inflation_independent_internal_cell_iff
    {core : MarkedStrongState.{u}} {V : Type v}
    {frame : CanonicalCoreInflationFrame core V} (cells : InflationIndependentCells frame)
    (q : core.carrier) (a b : InflationPhysicalCell frame q) :
    inflationIndependentInternal cells a.val b.val ↔ (cells.fst q).val a b := by
  constructor
  · rintro ⟨r, first, second, edge⟩
    have same : r = q := first.symm.trans a.property
    cases same
    exact edge
  · intro edge
    exact ⟨q, a.property, b.property, edge⟩

theorem inflation_independent_outgoing_cell_iff
    {core : MarkedStrongState.{u}} {V : Type v}
    {frame : CanonicalCoreInflationFrame core V} (cells : InflationIndependentCells frame)
    (arc : InflationCoreArc core) (a : InflationPhysicalCell frame arc.val.1) :
    inflationIndependentOutgoing cells a.val arc.val.2 ↔ (cells.snd arc).val a := by
  constructor
  · rintro ⟨other, first, second, selected⟩
    have same : other = arc := Subtype.ext (Prod.ext (first.symm.trans a.property) second)
    subst other
    exact selected
  · intro selected
    exact ⟨arc, a.property, rfl, selected⟩

noncomputable def inflationIndependentCellsToData
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) (cells : InflationIndependentCells frame) :
    SingleEntryInflationData core.relation frame.label frame.entry where
  internal := inflationIndependentInternal cells
  internal_supported := by
    rintro a b ⟨q, first, second, _⟩
    exact first.trans second.symm
  internal_loopless := by
    rintro a ⟨q, first, second, edge⟩
    exact (cells.fst q).property.2.1 ⟨a, first⟩ edge
  internal_strong := by
    intro a b same
    have path := (cells.fst (frame.label a)).property.1 ⟨a, rfl⟩ ⟨b, same.symm⟩
    apply reach_map Subtype.val ?_ path
    intro x y edge
    exact ⟨x.property, y.property, frame.label a, x.property, y.property, edge⟩
  internal_hu := by
    intro q
    have relationEq : inducedRelation (inflationIndependentInternal cells)
        (fun a => frame.label a = q) = (cells.fst q).val := by
      funext a b
      apply propext
      exact inflation_independent_internal_cell_iff cells q a b
    apply hu_from_induced ⟨frame.entry q, frame.entry_in q⟩
    rw [relationEq]
    exact collapse_hu (cells.fst q).property.2.2
  outgoing := inflationIndependentOutgoing cells
  outgoing_supported := by
    rintro a q ⟨arc, first, second, _⟩
    exact first.symm ▸ second ▸ arc.property
  outgoing_covered := by
    intro q r edge
    let arc : InflationCoreArc core := ⟨(q, r), edge⟩
    obtain ⟨a, selected⟩ := (cells.snd arc).property
    exact ⟨a.val, a.property, arc, a.property, rfl, selected⟩

noncomputable def inflationDataToIndependentCells
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry) :
    InflationIndependentCells frame := by
  have graphs : ∀ q, StrongRootedGraph (InflationPhysicalCell frame q)
      ⟨frame.entry q, frame.entry_in q⟩ := by
    intro q
    have strong : Strong (inducedRelation data.internal (fun a => frame.label a = q)) := by
      intro a b
      have path := data.internal_strong a.val b.val (a.property.trans b.property.symm)
      apply reach_subtype_lift (S := fun a => frame.label a = q) a.property b.property
      apply reach_mono (h := path)
      intro x y edge
      exact ⟨edge.1.trans a.property, edge.2.1.trans a.property, edge.2.2⟩
    refine ⟨inducedRelation data.internal (fun a => frame.label a = q), strong,
      (fun a => data.internal_loopless a.val), ?_⟩
    let listing := subtypeListing frame.vertices (fun a => frame.label a = q)
    exact (finite_collapse_iff_hu listing.elements listing.complete (strong _)).mpr
      (hu_induced ⟨frame.entry q, frame.entry_in q⟩ (data.internal_hu q))
  refine ⟨graphs, fun arc => ⟨(fun a => data.outgoing a.val arc.val.2), ?_⟩⟩
  obtain ⟨a, member, selected⟩ := data.outgoing_covered arc.val.1 arc.val.2 arc.property
  exact ⟨⟨a, member⟩, selected⟩

theorem inflation_independent_cells_data_roundtrip
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry) :
    inflationIndependentCellsToData frame (inflationDataToIndependentCells frame data) = data := by
  apply single_entry_inflation_data_ext
  · funext a b
    apply propext
    constructor
    · rintro ⟨q, first, second, edge⟩
      exact edge
    · intro edge
      exact ⟨frame.label a, rfl, (data.internal_supported a b edge).symm, edge⟩
  · funext a q
    apply propext
    constructor
    · rintro ⟨arc, first, second, selected⟩
      exact second ▸ selected
    · intro selected
      let arc : InflationCoreArc core := ⟨(frame.label a, q), data.outgoing_supported a q selected⟩
      exact ⟨arc, rfl, rfl, selected⟩

theorem inflation_independent_cells_roundtrip
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (cells : InflationIndependentCells frame) :
    inflationDataToIndependentCells frame (inflationIndependentCellsToData frame cells) = cells := by
  apply Prod.ext
  · funext q
    apply Subtype.ext
    funext a b
    apply propext
    exact inflation_independent_internal_cell_iff cells q a b
  · funext arc
    apply Subtype.ext
    funext a
    apply propext
    exact inflation_independent_outgoing_cell_iff cells arc a

noncomputable def inflationDataIndependentCellsLabels
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) :
    LabelIso (SingleEntryInflationData core.relation frame.label frame.entry)
      (InflationIndependentCells frame) where
  forward := inflationDataToIndependentCells frame
  backward := inflationIndependentCellsToData frame
  left_inverse := inflation_independent_cells_data_roundtrip frame
  right_inverse := inflation_independent_cells_roundtrip frame

end ReducibleFlow.Formal

