module
public import TowerNestedReturnComposition

@[expose] public section

/-! Bind the ACTUAL canonical nested return state to an original-physical
return state. Strongness and header validity are derived from the full iso. -/
namespace ReducibleFlow.Formal
universe u

noncomputable def towerNestedOriginalPhysicalState (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state))
    (different : q ≠ markedLevelLabel (block.returnState state) (block.returnState state).header)
    (noFresh : markedLevelLabel (block.returnState state) none ≠ q)
    (d : {v // block.region v}) (member : markedLevelLabel (block.returnState state) (some d) = q)
    (entry : markedLevelEntry (block.returnState state) q = some d) : MarkedStrongState.{u} := by
  let child := block.returnState state
  let inner := markedLevelChildBlock child q different
  let native := inner.returnState child
  let physical := returnRelation state.relation (markedTowerReturnPhysicalChild state block q)
    (⟨d.val, d, rfl, member⟩ : {v // markedTowerReturnPhysicalChild state block q v})
  let iso := towerNestedReturnGraphIso state block loopless q noFresh d member
  have nativeRelation : native.relation =
      returnRelation child.relation (fun v => markedLevelLabel child v = q) ⟨some d, member⟩ := by
    change returnRelation child.relation (fun v => markedLevelLabel child v = q) inner.entry = _
    have same : inner.entry = ⟨some d, member⟩ := Subtype.ext entry
    rw [same]
    rfl
  have nativeHeader : native.header = some (⟨some d, member⟩ : {v // markedLevelLabel child v = q}) :=
    congrArg some (Subtype.ext entry)
  have nativeStrong := native.strong
  rw [nativeRelation] at nativeStrong
  have nativeValid := native.headerValid
  rw [nativeRelation, nativeHeader] at nativeValid
  let vertices := optionListing (subtypeListing state.vertices (markedTowerReturnPhysicalChild state block q))
  have strong : Strong physical := graph_iso_strong iso nativeStrong
  have valid := iso_hu iso (collapse_hu nativeValid)
  rw [tower_nested_return_header state block loopless q noFresh d member] at valid
  exact {
    carrier := Option {v // markedTowerReturnPhysicalChild state block q v}
    vertices := vertices
    relation := physical
    header := some ⟨d.val, d, rfl, member⟩
    marks := fun v => match v with
      | none => False
      | some a => state.marks a.val ∧ a.val ≠ d.val
    strong := strong
    headerValid := (finite_collapse_iff_hu vertices.elements vertices.complete (strong _)).mpr valid }

noncomputable def towerNestedReturnStateIso (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state))
    (different : q ≠ markedLevelLabel (block.returnState state) (block.returnState state).header)
    (noFresh : markedLevelLabel (block.returnState state) none ≠ q)
    (d : {v // block.region v}) (member : markedLevelLabel (block.returnState state) (some d) = q)
    (entry : markedLevelEntry (block.returnState state) q = some d) :
    GraphIso ((markedLevelChildBlock (block.returnState state) q different).returnState (block.returnState state)).relation
      (towerNestedOriginalPhysicalState state block loopless q different noFresh d member entry).relation := by
  let iso := towerNestedReturnGraphIso state block loopless q noFresh d member
  exact {
    forward := iso.forward
    backward := iso.backward
    left_inverse := iso.left_inverse
    right_inverse := iso.right_inverse
    edge_iff := by
      intro a b
      change returnRelation (block.returnState state).relation
        (fun v => markedLevelLabel (block.returnState state) v = q)
        (markedLevelChildBlock (block.returnState state) q different).entry a b ↔ _
      have same : (markedLevelChildBlock (block.returnState state) q different).entry = ⟨some d, member⟩ := Subtype.ext entry
      rw [same]
      exact iso.edge_iff a b }

/-- The ACTUAL nested return state and original physical return state
match as complete marked, rooted graphs with derived validity. -/
theorem tower_actual_nested_return_state_binding (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state))
    (different : q ≠ markedLevelLabel (block.returnState state) (block.returnState state).header)
    (fat : MarkedLevelFatChild (block.returnState state) q) :
    ∃ noFresh : markedLevelLabel (block.returnState state) none ≠ q,
    ∃ d : {v // block.region v}, ∃ member : markedLevelLabel (block.returnState state) (some d) = q,
    ∃ entry : markedLevelEntry (block.returnState state) q = some d,
      let native := (markedLevelChildBlock (block.returnState state) q different).returnState (block.returnState state)
      let physical := towerNestedOriginalPhysicalState state block loopless q different noFresh d member entry
      let iso := towerNestedReturnStateIso state block loopless q different noFresh d member entry
      iso.forward native.header = physical.header ∧ ∀ v, native.marks v ↔ physical.marks (iso.forward v) := by
  obtain ⟨d, entry, _, fibers⟩ := marked_return_level_fat_child_old_scc state block q different fat
  have member : markedLevelLabel (block.returnState state) (some d) = q := by
    rw [← entry]
    exact (marked_level_entry_spec (block.returnState state) q).1
  have noFresh : markedLevelLabel (block.returnState state) none ≠ q := by
    intro fresh
    obtain ⟨a, impossible, _⟩ := (fibers none).mp fresh
    cases impossible
  refine ⟨noFresh, d, member, entry, ?_, ?_⟩
  · change Option.map (towerNestedReturnPhysicalLabels state block q noFresh).forward
      (some (markedLevelChildBlock (block.returnState state) q different).entry) = some ⟨d.val, d, rfl, member⟩
    have same : (markedLevelChildBlock (block.returnState state) q different).entry = ⟨some d, member⟩ := Subtype.ext entry
    rw [same]
    rfl
  · intro v
    cases v with
    | none => exact Iff.rfl
    | some a =>
      have same : (markedLevelChildBlock (block.returnState state) q different).entry = ⟨some d, member⟩ := Subtype.ext entry
      change ((block.returnState state).marks a.val ∧
        a ≠ (markedLevelChildBlock (block.returnState state) q different).entry) ↔
        state.marks ((towerNestedReturnPhysicalLabels state block q noFresh).forward a).val ∧
          ((towerNestedReturnPhysicalLabels state block q noFresh).forward a).val ≠ d.val
      rw [same]
      exact tower_nested_return_marks state block loopless q different noFresh d member (some a)

end ReducibleFlow.Formal

