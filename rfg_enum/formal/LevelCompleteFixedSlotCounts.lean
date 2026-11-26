module
public import LevelCompleteFixedSlotFamilies

@[expose] public section

/-! The executable guarded label product counts the exact original
complete allocation stratum, universally including inadmissible states. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

theorem level_slot_original_pool_spec (h : V) (marks children : V → Prop) (ret : Option V) :
    LevelSlotPoolSpec h marks children ret marks children (LevelOrdinaryFiller h marks children ret) where
  marked := fun _ chosen => chosen
  child := fun _ chosen => chosen
  filler := fun _ chosen => chosen

noncomputable def levelGuardedFixedSlotArrayListing (listing : FiniteListing V) (h : V)
    (marks children : V → Prop) (ret : Option V) (signatures : List LevelSlotSignature) :
    FiniteListing (LevelGuardedFixedSlotArray listing h marks children ret signatures) :=
  subtypeListing (levelFixedSlotArrayListing listing marks children (LevelOrdinaryFiller h marks children ret)
    (level_slot_original_pool_spec h marks children ret) signatures) _

noncomputable def levelCompleteFixedSlotArrayListing (listing : FiniteListing V) (h : V)
    (marks children : V → Prop) (ret : Option V) (signatures : List LevelSlotSignature) :
    FiniteListing (LevelCompleteFixedSlotArray listing h marks children ret signatures) :=
  listingFromCover
    ((levelGuardedFixedSlotArrayListing listing h marks children ret signatures).elements.map
      (levelCompleteFixedSlotJoin listing h marks children ret signatures))
    (fun array => List.mem_map.mpr
      ⟨levelCompleteFixedSlotExtract listing h marks children ret signatures array,
        (levelGuardedFixedSlotArrayListing listing h marks children ret signatures).complete _,
        level_complete_fixed_slot_join_extract listing h marks children ret signatures array⟩)

def levelCompleteSlotLabelFactor (mu chi phi : Nat) (present : Bool) (signatures : List LevelSlotSignature) : Nat :=
  if levelSlotSignatureBudgetGuard mu chi present signatures = true then
    levelSequentialSlotLabelFactor mu chi phi present signatures else 0

theorem level_guarded_fixed_slot_array_count (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (signatures : List LevelSlotSignature) :
    finiteCardinality ⟨levelGuardedFixedSlotArrayListing listing h marks children ret signatures⟩ =
    levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome signatures := by
  by_cases guarded : levelSlotSignatureBudgetGuard (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome signatures = true
  · rw [levelCompleteSlotLabelFactor, ite_eq_left guarded]
    have every (array : LevelFixedSlotArray listing h marks children ret marks children
        (LevelOrdinaryFiller h marks children ret) signatures) :=
      (level_fixed_slot_array_complete_guard_iff listing colors signatures array).mpr guarded
    have transported := cardinality_bijection
      ⟨levelGuardedFixedSlotArrayListing listing h marks children ret signatures⟩
      ⟨levelFixedSlotArrayListing listing marks children (LevelOrdinaryFiller h marks children ret)
        (level_slot_original_pool_spec h marks children ret) signatures⟩
      (fun array => array.val) (fun array => ⟨array, every array⟩)
      (fun _ => Subtype.ext rfl) (fun _ => rfl)
    exact transported.trans (level_fixed_slot_array_product_count listing colors marks children
      (LevelOrdinaryFiller h marks children ret) (level_slot_original_pool_spec h marks children ret) signatures)
  · rw [levelCompleteSlotLabelFactor, ite_eq_right guarded]
    apply cardinality_empty
    intro array
    exact guarded ((level_fixed_slot_array_complete_guard_iff listing colors signatures array.val).mp array.property)

theorem level_complete_fixed_slot_array_count (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (signatures : List LevelSlotSignature) :
    finiteCardinality ⟨levelCompleteFixedSlotArrayListing listing h marks children ret signatures⟩ =
    levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome signatures := by
  have transported := cardinality_bijection
    ⟨levelCompleteFixedSlotArrayListing listing h marks children ret signatures⟩
    ⟨levelGuardedFixedSlotArrayListing listing h marks children ret signatures⟩
    (levelCompleteFixedSlotExtract listing h marks children ret signatures)
    (levelCompleteFixedSlotJoin listing h marks children ret signatures)
    (level_complete_fixed_slot_join_extract listing h marks children ret signatures)
    (level_complete_fixed_slot_extract_join listing h marks children ret signatures)
  exact transported.trans (level_guarded_fixed_slot_array_count listing colors signatures)

end ReducibleFlow.Formal

