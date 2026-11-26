module
public import LevelRecursiveSignatureInputSizes

@[expose] public section

/-! Literal local return flags and proper recursive input colors come
from the original complete allocation, with no convention change to q. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}

theorem level_recursive_allocation_return_flag (colors : LevelSlotColorSpec h marks children ret)
    (allocation : LevelColoredSlotArray h marks children ret c) (i : Fin c) :
    (levelPartialContentReturn (levelRecursiveAllocationIndexed colors allocation).val.partition ret
      (levelRecursiveAllocationRoot colors allocation i)).isSome = (allocation.val i).absorbed := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro present
    cases localReturn : levelPartialContentReturn (levelRecursiveAllocationIndexed colors allocation).val.partition ret
        (levelRecursiveAllocationRoot colors allocation i) with
    | none => simp [localReturn] at present
    | some vertex =>
        have returned := (level_partial_content_return_some_iff (levelRecursiveAllocationIndexed colors allocation).val.partition ret
          (levelRecursiveAllocationRoot colors allocation i) vertex).mp localReturn
        have joined := (level_recursive_allocation_fiber_joined colors allocation i vertex.val).mp vertex.property
        exact (level_colored_slot_join_return colors (allocation.val i) vertex.val returned).mp joined
  · intro absorbed
    have present := (allocation.val i).returnPresent absorbed
    have physical : ∃ vertex, ret = some vertex := by
      cases ret with
      | none => simp at present
      | some vertex => exact ⟨vertex, rfl⟩
    obtain ⟨vertex, returned⟩ := physical
    have joined := (level_colored_slot_join_return colors (allocation.val i) vertex returned).mpr absorbed
    let localVertex : LevelPartialFiber (levelRecursiveAllocationIndexed colors allocation).val.partition
        (levelRecursiveAllocationRoot colors allocation i) :=
      ⟨vertex, (level_recursive_allocation_fiber_joined colors allocation i vertex).mpr joined⟩
    have localReturn := (level_partial_content_return_some_iff (levelRecursiveAllocationIndexed colors allocation).val.partition ret
      (levelRecursiveAllocationRoot colors allocation i) localVertex).mpr returned
    rw [localReturn]
    rfl

theorem level_recursive_signature_return_flag (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature) (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)
    (i : Fin c) :
    (levelPartialContentReturn (levelRecursiveAllocationIndexed colors allocation.val).val.partition ret
      (levelRecursiveAllocationRoot colors allocation.val i)).isSome = (signatures i).absorbed :=
  (level_recursive_allocation_return_flag colors allocation.val i).trans (allocation.property i).1.returnFlag

theorem level_recursive_allocation_input_colors (colors : LevelSlotColorSpec h marks children ret)
    (allocation : LevelColoredSlotArray h marks children ret c) (i : Fin c) :
    LevelSlotColorSpec
      (levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation).val.partition (levelRecursiveAllocationRoot colors allocation i))
      (fun vertex => marks vertex.val ∧ vertex ≠ levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation).val.partition
        (levelRecursiveAllocationRoot colors allocation i))
      (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation).val.partition
        (levelRecursiveAllocationRoot colors allocation i))
      (levelPartialContentReturn (levelRecursiveAllocationIndexed colors allocation).val.partition ret
        (levelRecursiveAllocationRoot colors allocation i)) where
  markNonroot := fun _ selected => selected.2
  childNonroot := fun _ selected => selected.2
  disjoint := fun vertex marked child => colors.disjoint vertex.val marked.1 child.1
  properReturn := by
    intro vertex localReturn
    have returned := (level_partial_content_return_some_iff (levelRecursiveAllocationIndexed colors allocation).val.partition ret
      (levelRecursiveAllocationRoot colors allocation i) vertex).mp localReturn
    have proper := colors.properReturn vertex.val returned
    have nonreturn := (levelRecursiveAllocationIndexed colors allocation).property.1 i
    change ret ≠ some (levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation).val.partition
      (levelRecursiveAllocationRoot colors allocation i)).val at nonreturn
    refine ⟨?_, fun marked => proper.2.1 marked.1, fun child => proper.2.2 child.1⟩
    intro same
    apply nonreturn
    exact returned.trans (congrArg (fun value : LevelPartialFiber (levelRecursiveAllocationIndexed colors allocation).val.partition
      (levelRecursiveAllocationRoot colors allocation i) => some value.val) same)

end ReducibleFlow.Formal

