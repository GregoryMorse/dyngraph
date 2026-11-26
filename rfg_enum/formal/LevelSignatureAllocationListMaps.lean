module
public import LevelAllocationSignatureReindexing

@[expose] public section

/-! The indexed numerical allocation strata and the already counted
full signature lists have both inverse maps, retaining all slot data. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}
variable (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
  (c : Nat) (signatures : Fin c → LevelSlotSignature)

noncomputable def levelSignatureAllocationToList
    (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures) :
    LevelCompleteFixedSlotArray listing h marks children ret (List.ofFn signatures) := by
  let readIndex : Fin (List.ofFn signatures).length → Fin c := Fin.cast List.length_ofFn
  let writeIndex : Fin c → Fin (List.ofFn signatures).length := Fin.cast List.length_ofFn.symm
  let data := fun i => allocation.val.val (readIndex i)
  have indexRoundtrip (i : Fin c) : readIndex (writeIndex i) = i := Fin.ext rfl
  refine ⟨⟨data, ?_, ?_⟩, ?_⟩
  · intro i j different v first second
    have distinct : readIndex i ≠ readIndex j := fun same => different (Fin.ext (congrArg (fun k : Fin c => k.val) same))
    exact allocation.val.property.1 (readIndex i) (readIndex j) distinct v first second
  · intro v seed
    obtain ⟨i, member⟩ := allocation.val.property.2 v seed
    refine ⟨writeIndex i, ?_⟩
    change levelColoredSlotJoinedLabels (allocation.val.val (readIndex (writeIndex i))) v
    rw [indexRoundtrip]
    exact member
  · intro i
    simpa only [List.getElem_ofFn, readIndex, Fin.cast, data] using allocation.property (readIndex i)

noncomputable def levelSignatureAllocationFromList
    (allocation : LevelCompleteFixedSlotArray listing h marks children ret (List.ofFn signatures)) :
    LevelSignatureAllocationStratum listing h marks children ret c signatures := by
  let readIndex : Fin (List.ofFn signatures).length → Fin c := Fin.cast List.length_ofFn
  let writeIndex : Fin c → Fin (List.ofFn signatures).length := Fin.cast List.length_ofFn.symm
  let data := fun i => allocation.val.val (writeIndex i)
  have indexRoundtrip (i : Fin (List.ofFn signatures).length) : writeIndex (readIndex i) = i := Fin.ext rfl
  refine ⟨⟨data, ?_, ?_⟩, ?_⟩
  · intro i j different v first second
    have distinct : writeIndex i ≠ writeIndex j := fun same => different
      (Fin.ext (congrArg (fun k : Fin (List.ofFn signatures).length => k.val) same))
    exact allocation.val.property.1 (writeIndex i) (writeIndex j) distinct v first second
  · intro v seed
    obtain ⟨i, member⟩ := allocation.val.property.2 v seed
    refine ⟨readIndex i, ?_⟩
    change levelColoredSlotJoinedLabels (allocation.val.val (writeIndex (readIndex i))) v
    rw [indexRoundtrip]
    exact member
  · intro i
    simpa only [List.getElem_ofFn, writeIndex, Fin.cast, data] using allocation.property (writeIndex i)

theorem level_signature_allocation_list_roundtrip
    (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures) :
    levelSignatureAllocationFromList listing h marks children ret c signatures
      (levelSignatureAllocationToList listing h marks children ret c signatures allocation) = allocation := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  rfl

theorem level_signature_list_allocation_roundtrip
    (allocation : LevelCompleteFixedSlotArray listing h marks children ret (List.ofFn signatures)) :
    levelSignatureAllocationToList listing h marks children ret c signatures
      (levelSignatureAllocationFromList listing h marks children ret c signatures allocation) = allocation := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  rfl

end ReducibleFlow.Formal

