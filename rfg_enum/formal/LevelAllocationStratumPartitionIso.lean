module
public import LevelAllocationLabelPreservation

@[expose] public section

/-! The actual equal-stratum label isomorphism sends complete joined
slots, designated roots and reconstructed original owner partitions. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}

open Classical

variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (signatures : Fin c → LevelSlotSignature)
  (first second : LevelSignatureAllocationStratum listing h marks children ret c signatures)

local notation "labels" => levelAllocationStratumLabelIso listing colors signatures first second
local notation "source" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) first.val
local notation "target" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) second.val

theorem level_allocation_stratum_joined (i : Fin c) (v : V) :
    levelColoredSlotJoinedLabels (first.val.val i) v ↔
    levelColoredSlotJoinedLabels (second.val.val i) ((labels).val.forward v) := by
  have marked := level_allocation_labels_selected_color colors first.val second.val labels i .mark v
  have child := level_allocation_labels_selected_color colors first.val second.val labels i .child v
  have filler := level_allocation_labels_selected_color colors first.val second.val labels i .filler v
  change (first.val.val i).markLabels v ↔ (second.val.val i).markLabels ((labels).val.forward v) at marked
  change (first.val.val i).childLabels v ↔ (second.val.val i).childLabels ((labels).val.forward v) at child
  change (first.val.val i).fillerLabels v ↔ (second.val.val i).fillerLabels ((labels).val.forward v) at filler
  have absorbed : (first.val.val i).absorbed = (second.val.val i).absorbed :=
    (first.property i).1.returnFlag.trans (second.property i).1.returnFlag.symm
  simp only [levelColoredSlotJoinedLabels, marked, child, filler, absorbed,
    level_allocation_labels_return_predicate colors first.val second.val labels v]

theorem level_allocation_stratum_indexed_roots (i : Fin c) :
    (labels).val.forward ((source).val.roots i) = (target).val.roots i :=
  level_allocation_labels_root colors first.val second.val labels i

theorem level_allocation_stratum_owner (v : V) :
    (target).val.partition.owner ((labels).val.forward v) = Option.map (labels).val.forward ((source).val.partition.owner v) := by
  let sourceSlots := levelOrderedColoredSlotsJoin colors first.val
  let targetSlots := levelOrderedColoredSlotsJoin colors second.val
  change levelOrderedSlotOwner targetSlots.val.val.1 targetSlots.val.val.2 ((labels).val.forward v) =
    Option.map (labels).val.forward (levelOrderedSlotOwner sourceSlots.val.val.1 sourceSlots.val.val.2 v)
  by_cases member : ∃ i, levelColoredSlotJoinedLabels (first.val.val i) v
  · obtain ⟨i, chosen⟩ := member
    have sourceOwned := level_ordered_slot_owner_member sourceSlots.val.val.1 sourceSlots.val.val.2 sourceSlots.val.property i v chosen
    have targetOwned := level_ordered_slot_owner_member targetSlots.val.val.1 targetSlots.val.val.2 targetSlots.val.property i
      ((labels).val.forward v) ((level_allocation_stratum_joined listing colors signatures first second i v).mp chosen)
    rw [sourceOwned, targetOwned, Option.map_some]
    exact congrArg some (level_allocation_labels_root colors first.val second.val labels i).symm
  · have targetAbsent : ¬ ∃ i, levelColoredSlotJoinedLabels (second.val.val i) ((labels).val.forward v) := by
      rintro ⟨i, chosen⟩
      exact member ⟨i, (level_allocation_stratum_joined listing colors signatures first second i v).mpr chosen⟩
    have sourceAbsent : ¬ ∃ i, sourceSlots.val.val.1 i v := member
    have otherAbsent : ¬ ∃ i, targetSlots.val.val.1 i ((labels).val.forward v) := targetAbsent
    rw [levelOrderedSlotOwner, dite_eq_right otherAbsent, levelOrderedSlotOwner, dite_eq_right sourceAbsent]
    rfl

end ReducibleFlow.Formal

