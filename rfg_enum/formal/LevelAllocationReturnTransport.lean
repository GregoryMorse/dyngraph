module
public import LevelPartialReturnTransport

@[expose] public section

/-! Equal-stratum maps retain the literal physical return and its
actual optional assembly/free and recursive-content representations. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (signatures : Fin c → LevelSlotSignature)
  (first second : LevelSignatureAllocationStratum listing h marks children ret c signatures)

local notation "labels" => levelAllocationStratumLabelIso listing colors signatures first second
local notation "source" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) first.val
local notation "target" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) second.val

theorem level_allocation_return_fixed : ret.map (labels).val.forward = ret := by
  apply Option.ext
  intro vertex
  rw [label_iso_option_some]
  have same := level_allocation_labels_return_predicate colors first.val second.val labels ((labels).val.backward vertex)
  rw [(labels).val.right_inverse] at same
  exact same

theorem level_allocation_assembly_return_transport :
    (levelPartialAssemblyReturn (source).val.partition ret).map
      (levelAllocationFreeLabels listing colors signatures first second).forward =
    levelPartialAssemblyReturn (target).val.partition ret := by
  have transported := level_partial_assembly_return_transport (source).val.partition (target).val.partition (labels).val
    (level_allocation_stratum_owner listing colors signatures first second)
    (level_allocation_labels_fix_entry first.val second.val labels) ret
  rw [level_allocation_return_fixed listing colors signatures first second] at transported
  exact transported

theorem level_allocation_content_return_transport (root : LevelPartialRoot (target).val.partition) :
    (levelPartialContentReturn (source).val.partition ret
      ((levelAllocationRootLabels listing colors signatures first second).backward root)).map
      (levelAllocationContentLabels listing colors signatures first second root).forward =
    levelPartialContentReturn (target).val.partition ret root := by
  have transported := level_partial_content_return_transport (source).val.partition (target).val.partition (labels).val
    (level_allocation_stratum_owner listing colors signatures first second) ret
    ((levelAllocationRootLabels listing colors signatures first second).backward root) root ((labels).val.right_inverse root.val)
  rw [level_allocation_return_fixed listing colors signatures first second] at transported
  exact transported

end ReducibleFlow.Formal

