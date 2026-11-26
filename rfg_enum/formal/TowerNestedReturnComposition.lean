module
public import TowerNestedReturnLabels

@[expose] public section

/-! Consecutive actual return augmentation has BOTH full carrier inverse
maps and preserves EVERY arc, including all original exterior shots. -/
namespace ReducibleFlow.Formal
universe u

noncomputable def towerNestedReturnGraphIso (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state))
    (noFresh : markedLevelLabel (block.returnState state) none ≠ q)
    (d : {v // block.region v}) (member : markedLevelLabel (block.returnState state) (some d) = q) :
    GraphIso
      (returnRelation (block.returnState state).relation
        (fun v => markedLevelLabel (block.returnState state) v = q) ⟨some d, member⟩)
      (returnRelation state.relation (markedTowerReturnPhysicalChild state block q) ⟨d.val, d, rfl, member⟩) where
  forward := Option.map (towerNestedReturnPhysicalLabels state block q noFresh).forward
  backward := Option.map (towerNestedReturnPhysicalLabels state block q noFresh).backward
  left_inverse := label_iso_option_roundtrip (towerNestedReturnPhysicalLabels state block q noFresh)
  right_inverse := label_iso_option_roundtrip (towerNestedReturnPhysicalLabels state block q noFresh).symm
  edge_iff := by
    intro a b
    let labels := towerNestedReturnPhysicalLabels state block q noFresh
    cases a with
    | none =>
      cases b with
      | none => exact Iff.rfl
      | some b =>
        change b = ⟨some d, member⟩ ↔ labels.forward b = labels.forward ⟨some d, member⟩
        exact ⟨congrArg labels.forward, fun same => label_iso_injective labels same⟩
    | some a =>
      rcases a with ⟨a, source⟩
      cases a with
      | none => exact False.elim (noFresh source)
      | some a =>
        cases b with
        | none =>
          change (∃ target, ¬ (markedLevelLabel (block.returnState state) target = q) ∧
            (block.returnState state).relation (some a) target) ↔
              ∃ v, ¬ markedTowerReturnPhysicalChild state block q v ∧ state.relation a.val v
          exact (marked_tower_child_exit_iff (block.returnState state) loopless q (some a) source).symm.trans
            (marked_tower_return_exit_original state block loopless q noFresh a source)
        | some b =>
          rcases b with ⟨b, target⟩
          cases b with
          | none => exact False.elim (noFresh target)
          | some b => exact Iff.rfl

/-- A genuine marked fat child derives every composition hypothesis and
uses its actual canonical physical entry. No arbitrary entry is substituted. -/
theorem tower_actual_nested_return_composition (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state))
    (different : q ≠ markedLevelLabel (block.returnState state) (block.returnState state).header)
    (fat : MarkedLevelFatChild (block.returnState state) q) :
    ∃ d : {v // block.region v}, ∃ member : markedLevelLabel (block.returnState state) (some d) = q,
      markedLevelEntry (block.returnState state) q = some d ∧
      Nonempty (GraphIso
        (returnRelation (block.returnState state).relation
          (fun v => markedLevelLabel (block.returnState state) v = q) ⟨some d, member⟩)
        (returnRelation state.relation (markedTowerReturnPhysicalChild state block q) ⟨d.val, d, rfl, member⟩)) := by
  obtain ⟨d, entry, _, fibers⟩ := marked_return_level_fat_child_old_scc state block q different fat
  have member : markedLevelLabel (block.returnState state) (some d) = q := by
    rw [← entry]
    exact (marked_level_entry_spec (block.returnState state) q).1
  have noFresh : markedLevelLabel (block.returnState state) none ≠ q := by
    intro fresh
    obtain ⟨a, impossible, _⟩ := (fibers none).mp fresh
    cases impossible
  exact ⟨d, member, entry, ⟨towerNestedReturnGraphIso state block loopless q noFresh d member⟩⟩

theorem tower_nested_return_header (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state))
    (noFresh : markedLevelLabel (block.returnState state) none ≠ q)
    (d : {v // block.region v}) (member : markedLevelLabel (block.returnState state) (some d) = q) :
    (towerNestedReturnGraphIso state block loopless q noFresh d member).forward (some ⟨some d, member⟩) =
      some ⟨d.val, d, rfl, member⟩ := rfl

/-- All proper physical marks are preserved, and both artificial returns
are unmarked. The old parent entry cannot belong to a proper child. -/
theorem tower_nested_return_marks (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state))
    (different : q ≠ markedLevelLabel (block.returnState state) (block.returnState state).header)
    (noFresh : markedLevelLabel (block.returnState state) none ≠ q)
    (d : {v // block.region v}) (member : markedLevelLabel (block.returnState state) (some d) = q)
    (v : Option {v : (block.returnState state).carrier // markedLevelLabel (block.returnState state) v = q}) :
    (match v with
      | none => False
      | some a => (block.returnState state).marks a.val ∧ a ≠ ⟨some d, member⟩) ↔
    (match (towerNestedReturnGraphIso state block loopless q noFresh d member).forward v with
      | none => False
      | some a => state.marks a.val ∧ a.val ≠ d.val) := by
  cases v with
  | none => exact Iff.rfl
  | some a =>
    rcases a with ⟨a, source⟩
    cases a with
    | none => exact False.elim (noFresh source)
    | some a =>
      have parentEntry : a ≠ block.entry := by
        intro same
        have root : markedLevelLabel (block.returnState state) (block.returnState state).header = q := by
          rw [same] at source
          exact source
        exact different root.symm
      change ((state.marks a.val ∧ a ≠ block.entry) ∧
        (⟨some a, source⟩ : {v : (block.returnState state).carrier // markedLevelLabel (block.returnState state) v = q}) ≠
          ⟨some d, member⟩) ↔ state.marks a.val ∧ a.val ≠ d.val
      constructor
      · rintro ⟨⟨marked, _⟩, notEntry⟩
        refine ⟨marked, ?_⟩
        intro same
        exact notEntry (Subtype.ext (congrArg some (Subtype.ext same)))
      · rintro ⟨marked, notEntry⟩
        refine ⟨⟨marked, parentEntry⟩, ?_⟩
        intro same
        exact notEntry (congrArg Subtype.val (Option.some.inj (congrArg Subtype.val same)))

end ReducibleFlow.Formal

