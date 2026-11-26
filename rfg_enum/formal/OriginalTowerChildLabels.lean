module
public import OriginalTowerNodeChildren

@[expose] public section

/-! Both whole original physical child carrier maps, for arbitrary genuine
original tower nodes. No top-peel escape condition is used. -/
namespace ReducibleFlow.Formal
universe u

noncomputable def originalTowerChildLabels (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (q : MarkedLevelVertex (node.returnState state))
    (noFresh : markedLevelLabel (node.returnState state) none ≠ q) :
    LabelIso {v : (node.returnState state).carrier // markedLevelLabel (node.returnState state) v = q}
      {v : state.carrier // originalTowerChildRegion state node q v} where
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
      exact (Classical.choose_spec (show originalTowerChildRegion state node q a.val from
        ⟨a, rfl, member⟩)).1.symm
  right_inverse := by
    intro v
    apply Subtype.ext
    exact (Classical.choose_spec v.property).1.symm

noncomputable def originalTowerChildReturnIso (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (q : MarkedLevelVertex (node.returnState state))
    (noFresh : markedLevelLabel (node.returnState state) none ≠ q)
    (d : {v // node.region v}) (member : markedLevelLabel (node.returnState state) (some d) = q) :
    GraphIso (returnRelation (node.returnState state).relation
      (fun v => markedLevelLabel (node.returnState state) v = q) ⟨some d, member⟩)
      (returnRelation state.relation (originalTowerChildRegion state node q) ⟨d.val, d, rfl, member⟩) := by
  let labels := originalTowerChildLabels state node q noFresh
  exact {
    forward := Option.map labels.forward
    backward := Option.map labels.backward
    left_inverse := label_iso_option_roundtrip labels
    right_inverse := label_iso_option_roundtrip labels.symm
    edge_iff := by
      intro a b
      cases a with
      | none =>
        cases b with
        | none => exact Iff.rfl
        | some b =>
          change b = ⟨some d, member⟩ ↔ labels.forward b = labels.forward ⟨some d, member⟩
          exact ⟨congrArg labels.forward, fun same => label_iso_injective labels same⟩
      | some a =>
        rcases a with ⟨a, selected⟩
        cases a with
        | none => exact False.elim (noFresh selected)
        | some a =>
          cases b with
          | some b =>
            rcases b with ⟨b, selectedB⟩
            cases b with
            | none => exact False.elim (noFresh selectedB)
            | some b => exact Iff.rfl
          | none =>
            change (∃ target, ¬ (markedLevelLabel (node.returnState state) target = q) ∧
              (node.returnState state).relation (some a) target) ↔
                ∃ v, ¬ originalTowerChildRegion state node q v ∧ state.relation a.val v
            constructor
            · rintro ⟨target, outside, edge⟩
              cases target with
              | none =>
                obtain ⟨v, above, edge⟩ := edge
                refine ⟨v, ?_, edge⟩
                rintro ⟨z, same, _⟩
                exact above (same ▸ z.property)
              | some b =>
                refine ⟨b.val, ?_, edge⟩
                rintro ⟨z, same, label⟩
                have equal : b = z := Subtype.ext same
                exact outside (equal.symm ▸ label)
            · rintro ⟨v, outside, edge⟩
              by_cases parent : node.region v
              · exact ⟨some ⟨v, parent⟩, fun label => outside ⟨⟨v, parent⟩, rfl, label⟩, edge⟩
              · exact ⟨none, noFresh, v, parent, edge⟩ }

end ReducibleFlow.Formal

