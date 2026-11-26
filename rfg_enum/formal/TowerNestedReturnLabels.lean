module
public import TowerCanonicalHistogramScalar

@[expose] public section

/-! Both entire physical carrier maps for consecutive return augmentation.
The old artificial return is excluded by actual child membership; the new
artificial return is retained as the unique none vertex. -/
namespace ReducibleFlow.Formal
universe u

noncomputable def towerNestedReturnPhysicalLabels (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (q : MarkedLevelVertex (block.returnState state))
    (noFresh : markedLevelLabel (block.returnState state) none ≠ q) :
    LabelIso {v : (block.returnState state).carrier // markedLevelLabel (block.returnState state) v = q}
      {v : state.carrier // markedTowerReturnPhysicalChild state block q v} where
  forward := fun v => match same : v.val with
    | none => False.elim (noFresh (same ▸ v.property))
    | some a => ⟨a.val, a, rfl, same ▸ v.property⟩
  backward := fun v => ⟨some (Classical.choose v.property), (Classical.choose_spec v.property).2⟩
  left_inverse := by
    rintro ⟨v, member⟩
    cases v with
    | none => exact False.elim (noFresh member)
    | some a =>
      apply Subtype.ext
      apply congrArg some
      apply Subtype.ext
      exact (Classical.choose_spec (show markedTowerReturnPhysicalChild state block q a.val from
        ⟨a, rfl, member⟩)).1.symm
  right_inverse := by
    intro v
    apply Subtype.ext
    exact (Classical.choose_spec v.property).1.symm

theorem tower_nested_return_physical_vertex (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (q : MarkedLevelVertex (block.returnState state))
    (noFresh : markedLevelLabel (block.returnState state) none ≠ q)
    (a : {v // block.region v}) (member : markedLevelLabel (block.returnState state) (some a) = q) :
    (towerNestedReturnPhysicalLabels state block q noFresh).forward ⟨some a, member⟩ =
      ⟨a.val, a, rfl, member⟩ := rfl

end ReducibleFlow.Formal

