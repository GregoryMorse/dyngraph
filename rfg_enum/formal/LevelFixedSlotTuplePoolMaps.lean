module
public import LevelFixedSlotTupleFamilies

@[expose] public section

/-! Pool transports retain the literal tuple. Restriction uses actual
head/tail color disjointness, rather than assuming successor containment. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

theorem level_slot_signature_pool_mono (listing : FiniteListing V)
    (markPool childPool fillerPool nextMarks nextChildren nextFillers : V → Prop)
    (widenMarks : ∀ v, markPool v → nextMarks v) (widenChildren : ∀ v, childPool v → nextChildren v)
    (widenFillers : ∀ v, fillerPool v → nextFillers v) (signature : LevelSlotSignature)
    (data : LevelColoredSlotData h marks children ret)
    (valid : LevelSlotSignatureSpec listing markPool childPool fillerPool signature data) :
    LevelSlotSignatureSpec listing nextMarks nextChildren nextFillers signature data :=
  ⟨{ valid.1 with
    marked := fun v chosen => widenMarks v (valid.1.marked v chosen)
    child := fun v chosen => widenChildren v (valid.1.child v chosen)
    filler := fun v chosen => widenFillers v (valid.1.filler v chosen) }, valid.2⟩

theorem level_fixed_slot_tuple_pool_mono (listing : FiniteListing V)
    (markPool childPool fillerPool nextMarks nextChildren nextFillers : V → Prop)
    (widenMarks : ∀ v, markPool v → nextMarks v) (widenChildren : ∀ v, childPool v → nextChildren v)
    (widenFillers : ∀ v, fillerPool v → nextFillers v) (signatures : List LevelSlotSignature)
    (data : List (LevelColoredSlotData h marks children ret))
    (valid : LevelFixedSlotTupleSpec listing markPool childPool fillerPool signatures data) :
    LevelFixedSlotTupleSpec listing nextMarks nextChildren nextFillers signatures data := by
  induction signatures generalizing data with
  | nil =>
      cases data with
      | nil => trivial
      | cons head tail => exact False.elim valid
  | cons signature rest ih =>
      cases data with
      | nil => exact False.elim valid
      | cons head tail =>
          exact ⟨level_slot_signature_pool_mono listing markPool childPool fillerPool
            nextMarks nextChildren nextFillers widenMarks widenChildren widenFillers signature head valid.1,
            ih tail valid.2.1, valid.2.2⟩

theorem level_fixed_slot_tuple_pool_restrict (listing : FiniteListing V)
    (markPool childPool fillerPool : V → Prop) (first : LevelColoredSlotData h marks children ret)
    (signatures : List LevelSlotSignature) (data : List (LevelColoredSlotData h marks children ret))
    (valid : LevelFixedSlotTupleSpec listing markPool childPool fillerPool signatures data)
    (apart : ∀ later ∈ data, LevelSlotColorApart first later) :
    LevelFixedSlotTupleSpec listing (fun v => markPool v ∧ ¬ first.markLabels v)
      (fun v => childPool v ∧ ¬ first.childLabels v) (fun v => fillerPool v ∧ ¬ first.fillerLabels v)
      signatures data := by
  induction signatures generalizing data with
  | nil =>
      cases data with
      | nil => trivial
      | cons head tail => exact False.elim valid
  | cons signature rest ih =>
      cases data with
      | nil => exact False.elim valid
      | cons head tail =>
          have disjoint := apart head (List.mem_cons_self)
          refine ⟨⟨{ valid.1.1 with
            marked := fun v chosen => ⟨valid.1.1.marked v chosen, fun earlier => disjoint.1 v earlier chosen⟩
            child := fun v chosen => ⟨valid.1.1.child v chosen, fun earlier => disjoint.2.1 v earlier chosen⟩
            filler := fun v chosen => ⟨valid.1.1.filler v chosen, fun earlier => disjoint.2.2 v earlier chosen⟩
            }, valid.1.2⟩, ih tail valid.2.1 (fun later member => apart later (List.mem_cons_of_mem head member)),
            valid.2.2⟩

end ReducibleFlow.Formal

