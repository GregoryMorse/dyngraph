module
public import LevelAllocationLabelReverse

@[expose] public section

/-! Reverse original root/free transports are the actual inverse maps.
The dependent content index therefore returns to its original root. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (signatures : Fin c → LevelSlotSignature)
  (first second : LevelSignatureAllocationStratum listing h marks children ret c signatures)

local notation "source" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) first.val
local notation "roots" => levelAllocationRootLabels listing colors signatures first second
local notation "reverseRoots" => levelAllocationRootLabels listing colors signatures second first

theorem level_allocation_root_labels_reverse :
    levelAllocationRootLabels listing colors signatures second first = (roots).symm := by
  apply label_iso_ext
  intro root
  apply Subtype.ext
  rfl

theorem level_allocation_free_labels_reverse :
    levelAllocationFreeLabels listing colors signatures second first =
      (levelAllocationFreeLabels listing colors signatures first second).symm := by
  apply label_iso_ext
  intro vertex
  apply Subtype.ext
  rfl

theorem level_allocation_content_index_roundtrip (root : LevelPartialRoot (source).val.partition) :
    (roots).backward ((reverseRoots).backward root) = root := by
  rw [level_allocation_root_labels_reverse listing colors signatures first second]
  exact (roots).left_inverse root

end ReducibleFlow.Formal

