module
public import LevelSequentialSlotTupleMaps

@[expose] public section

/-! Both inverse identities preserve complete original slot tuples. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

theorem level_sequential_slot_tuple_roundtrip (listing : FiniteListing V)
    (markPool childPool fillerPool : V → Prop) (signatures : List LevelSlotSignature)
    (tuple : LevelFixedSlotTuple (h := h) (marks := marks) (children := children) (ret := ret)
      listing markPool childPool fillerPool signatures) :
    levelSequentialSlotToTuple listing h marks children ret markPool childPool fillerPool signatures
      (levelFixedSlotTupleToSequential listing h marks children ret markPool childPool fillerPool signatures tuple) = tuple := by
  obtain ⟨data, valid⟩ := tuple
  induction signatures generalizing markPool childPool fillerPool data with
  | nil =>
      cases data with
      | nil => exact Subtype.ext rfl
      | cons head tail => exact False.elim valid
  | cons signature rest ih =>
      cases data with
      | nil => exact False.elim valid
      | cons head tail =>
          apply Subtype.ext
          change head :: (levelSequentialSlotToTuple listing h marks children ret
            (fun v => markPool v ∧ ¬ head.markLabels v)
            (fun v => childPool v ∧ ¬ head.childLabels v)
            (fun v => fillerPool v ∧ ¬ head.fillerLabels v) rest
            (levelFixedSlotTupleToSequential listing h marks children ret _ _ _ rest
              ⟨tail, level_fixed_slot_tuple_pool_restrict listing markPool childPool fillerPool head
                rest tail valid.2.1 valid.2.2⟩)).val = head :: tail
          exact congrArg (fun entries => head :: entries) (congrArg Subtype.val
            (ih _ _ _ tail (level_fixed_slot_tuple_pool_restrict listing markPool childPool fillerPool head
              rest tail valid.2.1 valid.2.2)))

theorem level_sequential_slot_selection_roundtrip (listing : FiniteListing V)
    (markPool childPool fillerPool : V → Prop) (signatures : List LevelSlotSignature)
    (selection : LevelSequentialSlotSelections listing h marks children ret markPool childPool fillerPool signatures) :
    levelFixedSlotTupleToSequential listing h marks children ret markPool childPool fillerPool signatures
      (levelSequentialSlotToTuple listing h marks children ret markPool childPool fillerPool signatures selection) = selection := by
  induction signatures generalizing markPool childPool fillerPool with
  | nil =>
      change PUnit.{u + 1} at selection
      cases selection
      rfl
  | cons signature rest ih =>
      obtain ⟨first, tail⟩ := selection
      obtain ⟨⟨head, numeric⟩, size⟩ := first
      change (⟨⟨⟨head, numeric⟩, size⟩,
        levelFixedSlotTupleToSequential listing h marks children ret
          (fun v => markPool v ∧ ¬ head.markLabels v)
          (fun v => childPool v ∧ ¬ head.childLabels v)
          (fun v => fillerPool v ∧ ¬ head.fillerLabels v) rest
          (levelSequentialSlotToTuple listing h marks children ret _ _ _ rest tail)⟩ :
        LevelSequentialSlotSelections listing h marks children ret markPool childPool fillerPool (signature :: rest)) = _
      rw [ih _ _ _ tail]

end ReducibleFlow.Formal

