module
public import LevelFixedSlotSignatureGuard

@[expose] public section

/-! Exact numerical strata of the original complete colored allocations,
including literal joined disjointness and mandatory seed coverage. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev LevelGuardedFixedSlotArray (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
    (signatures : List LevelSlotSignature) :=
  {array : LevelFixedSlotArray listing h marks children ret marks children (LevelOrdinaryFiller h marks children ret) signatures //
    LevelOrderedSlotJoinedDisjoint array.val ∧
      LevelOrderedSlotSeedCoverage (fun i => levelColoredSlotJoinedLabels (array.val i)) marks children}

abbrev LevelCompleteFixedSlotArray (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
    (signatures : List LevelSlotSignature) :=
  {array : LevelColoredSlotArray h marks children ret signatures.length //
    ∀ i, LevelSlotSignatureSpec listing marks children (LevelOrdinaryFiller h marks children ret) signatures[i.val] (array.val i)}

noncomputable def levelCompleteFixedSlotExtract (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
    (signatures : List LevelSlotSignature) (array : LevelCompleteFixedSlotArray listing h marks children ret signatures) :
    LevelGuardedFixedSlotArray listing h marks children ret signatures :=
  ⟨⟨array.val.val, array.property, level_ordered_slot_joined_color_disjoint array.val.val array.val.property.1⟩,
    array.val.property⟩

noncomputable def levelCompleteFixedSlotJoin (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
    (signatures : List LevelSlotSignature) (array : LevelGuardedFixedSlotArray listing h marks children ret signatures) :
    LevelCompleteFixedSlotArray listing h marks children ret signatures :=
  ⟨⟨array.val.val, array.property⟩, array.val.property.1⟩

theorem level_complete_fixed_slot_join_extract (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
    (signatures : List LevelSlotSignature) (array : LevelCompleteFixedSlotArray listing h marks children ret signatures) :
    levelCompleteFixedSlotJoin listing h marks children ret signatures
      (levelCompleteFixedSlotExtract listing h marks children ret signatures array) = array :=
  Subtype.ext (Subtype.ext rfl)

theorem level_complete_fixed_slot_extract_join (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
    (signatures : List LevelSlotSignature) (array : LevelGuardedFixedSlotArray listing h marks children ret signatures) :
    levelCompleteFixedSlotExtract listing h marks children ret signatures
      (levelCompleteFixedSlotJoin listing h marks children ret signatures array) = array :=
  Subtype.ext (Subtype.ext rfl)

end ReducibleFlow.Formal

