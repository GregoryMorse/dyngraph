module
public import LevelPartialCarrierTransport

@[expose] public section

/-! Actual cone-root, physical-free and recursive content carrier
isomorphisms for equal original signature strata. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (signatures : Fin c → LevelSlotSignature)
  (first second : LevelSignatureAllocationStratum listing h marks children ret c signatures)

local notation "labels" => levelAllocationStratumLabelIso listing colors signatures first second
local notation "source" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) first.val
local notation "target" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) second.val

noncomputable def levelAllocationRootLabels :
    LabelIso (LevelPartialRoot (source).val.partition) (LevelPartialRoot (target).val.partition) :=
  levelPartialRootTransportLabels (source).val.partition (target).val.partition (labels).val
    (level_allocation_stratum_owner listing colors signatures first second)

noncomputable def levelAllocationFreeLabels :
    LabelIso (LevelPartialFree (source).val.partition) (LevelPartialFree (target).val.partition) :=
  levelPartialFreeTransportLabels (source).val.partition (target).val.partition (labels).val
    (level_allocation_stratum_owner listing colors signatures first second)
    (level_allocation_labels_fix_entry first.val second.val labels)

noncomputable def levelAllocationContentLabels (root : LevelPartialRoot (target).val.partition) :
    LabelIso (LevelPartialFiber (source).val.partition
      ((levelAllocationRootLabels listing colors signatures first second).backward root))
      (LevelPartialFiber (target).val.partition root) :=
  levelPartialFiberTransportLabels (source).val.partition (target).val.partition (labels).val
    (level_allocation_stratum_owner listing colors signatures first second)
    ((levelAllocationRootLabels listing colors signatures first second).backward root) root ((labels).val.right_inverse root.val)

theorem level_allocation_root_labels_index (i : Fin c) :
    (levelAllocationRootLabels listing colors signatures first second).forward
      ⟨(source).val.roots i, (source).val.rootFixed i⟩ = ⟨(target).val.roots i, (target).val.rootFixed i⟩ :=
  Subtype.ext (level_allocation_stratum_indexed_roots listing colors signatures first second i)

theorem level_allocation_content_labels_root (root : LevelPartialRoot (target).val.partition) :
    (levelAllocationContentLabels listing colors signatures first second root).forward
      (levelPartialFiberRoot (source).val.partition
        ((levelAllocationRootLabels listing colors signatures first second).backward root)) =
    levelPartialFiberRoot (target).val.partition root :=
  level_partial_fiber_transport_root (source).val.partition (target).val.partition (labels).val
    (level_allocation_stratum_owner listing colors signatures first second)
    ((levelAllocationRootLabels listing colors signatures first second).backward root) root ((labels).val.right_inverse root.val)

end ReducibleFlow.Formal

