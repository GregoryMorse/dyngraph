module
public import LevelSequentialSlotPoolBudgets

@[expose] public section

/-! The genuine sequential family is counted by the executable ordered
product of original one-slot factors at the decremented actual budgets. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

theorem level_sequential_slot_product_count (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (markPool childPool fillerPool : V → Prop)
    (pools : LevelSlotPoolSpec h marks children ret markPool childPool fillerPool)
    (signatures : List LevelSlotSignature) :
    finiteCardinality ⟨levelSequentialSlotSelectionsListing listing h marks children ret
      markPool childPool fillerPool pools signatures⟩ =
    levelSequentialSlotLabelFactor (selectionSize listing.elements markPool) (selectionSize listing.elements childPool)
      (selectionSize listing.elements fillerPool) ret.isSome signatures := by
  induction signatures generalizing markPool childPool fillerPool with
  | nil =>
      rw [cardinality_from_listing _ (levelSequentialSlotSelectionsListing listing h marks children ret
        markPool childPool fillerPool pools [])]
      rfl
  | cons signature rest ih =>
      let heads := levelSlotFullSizeStratumListing listing markPool childPool fillerPool
        signature.size signature.markCount signature.childCount signature.absorbed signature.rootColor pools
      let tails := fun head : LevelSlotFullSizeStratum listing h marks children ret markPool childPool fillerPool
          signature.size signature.markCount signature.childCount signature.absorbed signature.rootColor =>
        levelSequentialSlotSelectionsListing listing h marks children ret
          (fun v => markPool v ∧ ¬ head.val.val.markLabels v)
          (fun v => childPool v ∧ ¬ head.val.val.childLabels v)
          (fun v => fillerPool v ∧ ¬ head.val.val.fillerLabels v)
          (level_slot_removed_pool_spec pools head.val.val.markLabels head.val.val.childLabels head.val.val.fillerLabels) rest
      change finiteCardinality ⟨sigmaListing heads tails⟩ = _
      rw [cardinality_sigma heads (fun head => ⟨tails head⟩)]
      have suffix (head : LevelSlotFullSizeStratum listing h marks children ret markPool childPool fillerPool
          signature.size signature.markCount signature.childCount signature.absorbed signature.rootColor) :
          finiteCardinality ⟨tails head⟩ =
          levelSequentialSlotLabelFactor (selectionSize listing.elements markPool - signature.markCount)
            (selectionSize listing.elements childPool - signature.childCount)
            (selectionSize listing.elements fillerPool - levelSlotSignatureFiller signature) ret.isSome rest := by
        have counted := ih
          (fun v => markPool v ∧ ¬ head.val.val.markLabels v)
          (fun v => childPool v ∧ ¬ head.val.val.childLabels v)
          (fun v => fillerPool v ∧ ¬ head.val.val.fillerLabels v)
          (level_slot_removed_pool_spec pools head.val.val.markLabels head.val.val.childLabels head.val.val.fillerLabels)
        have budgets := level_sequential_slot_head_pool_budgets listing markPool childPool fillerPool signature head
        rw [budgets.1, budgets.2.1, budgets.2.2] at counted
        exact counted
      simp only [suffix]
      rw [sum_map_constant, ← cardinality_from_listing ⟨heads⟩ heads,
        level_slot_full_size_stratum_count listing markPool childPool fillerPool
          signature.size signature.markCount signature.childCount signature.absorbed signature.rootColor colors pools]
      rfl

end ReducibleFlow.Formal

