module
public import LevelMarkedOrderedSequentialSlots

@[expose] public section

/-! Literal index specifications and pairwise color disjointness of
the complete fixed-signature tuple family. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

theorem level_slot_color_apart_symm (first second : LevelColoredSlotData h marks children ret)
    (apart : LevelSlotColorApart first second) : LevelSlotColorApart second first :=
  ⟨fun v later earlier => apart.1 v earlier later,
    fun v later earlier => apart.2.1 v earlier later,
    fun v later earlier => apart.2.2 v earlier later⟩

theorem level_fixed_slot_tuple_index_spec (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop)
    (signatures : List LevelSlotSignature) (data : List (LevelColoredSlotData h marks children ret))
    (valid : LevelFixedSlotTupleSpec listing markPool childPool fillerPool signatures data)
    (i : Nat) (withinSignatures : i < signatures.length) (withinData : i < data.length) :
    LevelSlotSignatureSpec listing markPool childPool fillerPool signatures[i] data[i] := by
  induction signatures generalizing data i with
  | nil => exact False.elim (Nat.not_lt_zero i withinSignatures)
  | cons signature rest ih =>
      cases data with
      | nil => exact False.elim valid
      | cons head tail =>
          cases i with
          | zero => exact valid.1
          | succ i => exact ih tail valid.2.1 i (by simpa using withinSignatures) (by simpa using withinData)

theorem level_fixed_slot_tuple_pairwise (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop)
    (signatures : List LevelSlotSignature) (data : List (LevelColoredSlotData h marks children ret))
    (valid : LevelFixedSlotTupleSpec listing markPool childPool fillerPool signatures data) :
    data.Pairwise LevelSlotColorApart := by
  induction signatures generalizing data with
  | nil =>
      cases data with
      | nil => exact List.Pairwise.nil
      | cons head tail => exact False.elim valid
  | cons signature rest ih =>
      cases data with
      | nil => exact False.elim valid
      | cons head tail => exact List.pairwise_cons.mpr ⟨valid.2.2, ih tail valid.2.1⟩

end ReducibleFlow.Formal

