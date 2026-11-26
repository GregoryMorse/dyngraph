module
public import LevelAllocationCarrierReverse

@[expose] public section

/-! Every original independent graft coordinate is recovered by actual
forward and reverse equal-signature allocation transport. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (signatures : Fin c → LevelSlotSignature)
  (first second : LevelSignatureAllocationStratum listing h marks children ret c signatures)

local notation "labels" => levelAllocationStratumLabelIso listing colors signatures first second
local notation "source" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) first.val
local notation "roots" => levelAllocationRootLabels listing colors signatures first second
local notation "reverseRoots" => levelAllocationRootLabels listing colors signatures second first
local notation "frees" => levelAllocationFreeLabels listing colors signatures first second
local notation "reverseFrees" => levelAllocationFreeLabels listing colors signatures second first

theorem level_partial_content_coordinate_congr (partition : LevelPartialPartition V h)
    (content : ∀ root, LevelPartialFiber partition root → LevelPartialFiber partition root → Prop)
    (first second : LevelPartialRoot partition) (matched : first = second)
    (a b : LevelPartialFiber partition first) (x y : LevelPartialFiber partition second)
    (atA : a.val = x.val) (atB : b.val = y.val) :
    content first a b ↔ content second x y := by
  cases matched
  have firstVertex : a = x := Subtype.ext atA
  have secondVertex : b = y := Subtype.ext atB
  rw [firstVertex, secondVertex]

theorem level_allocation_graft_transport_roundtrip
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition)) :
    levelAllocationGraftDataTransport listing colors signatures second first
      (levelAllocationGraftDataTransport listing colors signatures first second data) = data := by
  apply level_graft_data_ext
  · change transportAllLevelAssemblyData reverseRoots reverseFrees (transportAllLevelAssemblyData roots frees data.assembly) = _
    rw [level_allocation_root_labels_reverse listing colors signatures first second,
      level_allocation_free_labels_reverse listing colors signatures first second]
    exact level_all_transport_roundtrip roots frees data.assembly
  · funext root
    apply Subtype.ext
    change (labels).val.backward ((labels).val.forward
      (data.root ((roots).backward ((reverseRoots).backward root))).val) = (data.root root).val
    rw [(labels).val.left_inverse, level_allocation_content_index_roundtrip listing colors signatures first second]
  · funext root a b
    apply propext
    refine level_partial_content_coordinate_congr (source).val.partition data.content
      ((roots).backward ((reverseRoots).backward root)) root
      (level_allocation_content_index_roundtrip listing colors signatures first second root) _ _ a b ?_ ?_
    · change (labels).val.backward ((labels).val.forward a.val) = a.val
      exact (labels).val.left_inverse a.val
    · change (labels).val.backward ((labels).val.forward b.val) = b.val
      exact (labels).val.left_inverse b.val
  · funext root
    change data.ownEscape ((roots).backward ((reverseRoots).backward root)) = data.ownEscape root
    rw [level_allocation_content_index_roundtrip listing colors signatures first second]
  · funext free
    change data.freeEscape ((frees).backward ((reverseFrees).backward free)) = data.freeEscape free
    rw [level_allocation_free_labels_reverse listing colors signatures first second]
    exact congrArg data.freeEscape ((frees).left_inverse free)

end ReducibleFlow.Formal

