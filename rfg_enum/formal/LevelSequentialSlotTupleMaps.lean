module
public import LevelFixedSlotTuplePoolMaps

@[expose] public section

/-! Actual sequential choices and disjoint fixed-signature tuples.
The maps retain every original color predicate, root and return flag. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def levelSequentialSlotToTuple (listing : FiniteListing V) (h : V)
    (marks children : V → Prop) (ret : Option V) :
    (markPool childPool fillerPool : V → Prop) → (signatures : List LevelSlotSignature) →
    LevelSequentialSlotSelections listing h marks children ret markPool childPool fillerPool signatures →
    LevelFixedSlotTuple (h := h) (marks := marks) (children := children) (ret := ret)
      listing markPool childPool fillerPool signatures
  | _, _, _, [], _ => ⟨[], True.intro⟩
  | markPool, childPool, fillerPool, signature :: rest, selection => by
      let tail := levelSequentialSlotToTuple listing h marks children ret
        (fun v => markPool v ∧ ¬ selection.1.val.val.markLabels v)
        (fun v => childPool v ∧ ¬ selection.1.val.val.childLabels v)
        (fun v => fillerPool v ∧ ¬ selection.1.val.val.fillerLabels v) rest selection.2
      refine ⟨selection.1.val.val :: tail.val, ⟨⟨selection.1.val.property, selection.1.property⟩,
        level_fixed_slot_tuple_pool_mono listing _ _ _ markPool childPool fillerPool
          (fun _ chosen => chosen.1) (fun _ chosen => chosen.1) (fun _ chosen => chosen.1)
          rest tail.val tail.property, ?_⟩⟩
      intro later member
      have contained := level_fixed_slot_tuple_member_pools listing _ _ _ rest tail later member
      exact ⟨fun v earlier chosen => (contained.1 v chosen).2 earlier,
        fun v earlier chosen => (contained.2.1 v chosen).2 earlier,
        fun v earlier chosen => (contained.2.2 v chosen).2 earlier⟩

noncomputable def levelFixedSlotTupleToSequential (listing : FiniteListing V) (h : V)
    (marks children : V → Prop) (ret : Option V) :
    (markPool childPool fillerPool : V → Prop) → (signatures : List LevelSlotSignature) →
    LevelFixedSlotTuple (h := h) (marks := marks) (children := children) (ret := ret)
      listing markPool childPool fillerPool signatures →
    LevelSequentialSlotSelections listing h marks children ret markPool childPool fillerPool signatures
  | _, _, _, [], tuple => by
      obtain ⟨data, valid⟩ := tuple
      cases data with
      | nil => exact PUnit.unit
      | cons head tail => exact False.elim valid
  | markPool, childPool, fillerPool, signature :: rest, tuple => by
      obtain ⟨data, valid⟩ := tuple
      cases data with
      | nil => exact False.elim valid
      | cons head tail =>
          let first : LevelSlotFullSizeStratum listing h marks children ret markPool childPool fillerPool
              signature.size signature.markCount signature.childCount signature.absorbed signature.rootColor :=
            ⟨⟨head, valid.1.1⟩, valid.1.2⟩
          exact ⟨first, levelFixedSlotTupleToSequential listing h marks children ret
            (fun v => markPool v ∧ ¬ head.markLabels v)
            (fun v => childPool v ∧ ¬ head.childLabels v)
            (fun v => fillerPool v ∧ ¬ head.fillerLabels v) rest
            ⟨tail, level_fixed_slot_tuple_pool_restrict listing markPool childPool fillerPool head
              rest tail valid.2.1 valid.2.2⟩⟩

end ReducibleFlow.Formal

