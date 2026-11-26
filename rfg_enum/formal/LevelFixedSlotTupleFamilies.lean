module
public import LevelSequentialSlotProductCount

@[expose] public section

/-! Fixed-signature tuples on the original pools, with literal pairwise
color disjointness. Roots, return bits and full sizes remain in the data. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

def LevelSlotColorApart (first second : LevelColoredSlotData h marks children ret) : Prop :=
  (∀ v, first.markLabels v → ¬ second.markLabels v) ∧
  (∀ v, first.childLabels v → ¬ second.childLabels v) ∧
  (∀ v, first.fillerLabels v → ¬ second.fillerLabels v)

def LevelSlotSignatureSpec (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop)
    (signature : LevelSlotSignature) (data : LevelColoredSlotData h marks children ret) : Prop :=
  LevelSlotNumericSpec listing markPool childPool fillerPool signature.markCount signature.childCount
    (levelSlotSignatureFiller signature) signature.absorbed signature.rootColor data ∧
  selectionSize listing.elements (levelColoredSlotJoinedLabels data) = signature.size

def LevelFixedSlotTupleSpec (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop) :
    List LevelSlotSignature → List (LevelColoredSlotData h marks children ret) → Prop
  | [], [] => True
  | signature :: rest, head :: tail =>
      LevelSlotSignatureSpec listing markPool childPool fillerPool signature head ∧
      LevelFixedSlotTupleSpec listing markPool childPool fillerPool rest tail ∧
      ∀ later ∈ tail, LevelSlotColorApart head later
  | _, _ => False

abbrev LevelFixedSlotTuple (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop)
    (signatures : List LevelSlotSignature) :=
  {data : List (LevelColoredSlotData h marks children ret) //
    LevelFixedSlotTupleSpec listing markPool childPool fillerPool signatures data}

theorem level_fixed_slot_tuple_length (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop)
    (signatures : List LevelSlotSignature) (tuple : LevelFixedSlotTuple (h := h) (marks := marks)
      (children := children) (ret := ret) listing markPool childPool fillerPool signatures) :
    tuple.val.length = signatures.length := by
  obtain ⟨data, valid⟩ := tuple
  induction signatures generalizing data with
  | nil =>
      cases data with
      | nil => rfl
      | cons head tail => exact False.elim valid
  | cons signature rest ih =>
      cases data with
      | nil => exact False.elim valid
      | cons head tail => exact congrArg Nat.succ (ih tail valid.2.1)

theorem level_fixed_slot_tuple_member_pools (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop)
    (signatures : List LevelSlotSignature) (tuple : LevelFixedSlotTuple listing markPool childPool fillerPool signatures)
    (data : LevelColoredSlotData h marks children ret) (member : data ∈ tuple.val) :
    (∀ v, data.markLabels v → markPool v) ∧ (∀ v, data.childLabels v → childPool v) ∧
      (∀ v, data.fillerLabels v → fillerPool v) := by
  obtain ⟨entries, valid⟩ := tuple
  induction signatures generalizing entries with
  | nil =>
      cases entries with
      | nil => exact False.elim (List.not_mem_nil member)
      | cons head tail => exact False.elim valid
  | cons signature rest ih =>
      cases entries with
      | nil => exact False.elim valid
      | cons head tail =>
          rcases List.mem_cons.mp member with same | later
          · subst data
            exact ⟨valid.1.1.marked, valid.1.1.child, valid.1.1.filler⟩
          · exact ih tail valid.2.1 later

end ReducibleFlow.Formal

