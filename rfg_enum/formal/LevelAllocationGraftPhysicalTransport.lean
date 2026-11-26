module
public import LevelAllocationGraftOldContentTransport

@[expose] public section

/-! Equal original signature allocations preserve the full original
physical-return clause and every field of the marked decoration spec. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (signatures : Fin c → LevelSlotSignature)
  (first second : LevelSignatureAllocationStratum listing h marks children ret c signatures)

local notation "labels" => levelAllocationStratumLabelIso listing colors signatures first second
local notation "source" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) first.val
local notation "target" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) second.val
local notation "rootMaps" => levelAllocationRootLabels listing colors signatures first second
local notation "carrier" => levelAllocationContentLabels listing colors signatures first second

theorem level_allocation_graft_transport_physical
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition))
    (valid : LevelPartialPhysicalReturnSpec (source).val.partition data ret) :
    LevelPartialPhysicalReturnSpec (target).val.partition
      (levelAllocationGraftDataTransport listing colors signatures first second data) ret := by
  intro r returned root member
  have fixed := level_allocation_labels_fix_return colors first.val second.val labels r returned
  have backFixed := label_iso_backward_root (labels).val fixed
  have oldMember : (source).val.partition.owner r = some ((rootMaps).backward root).val := by
    have owned := level_partial_owner_transport_backward (source).val.partition (target).val.partition (labels).val
      (level_allocation_stratum_owner listing colors signatures first second) r
    rw [member, Option.map_some, backFixed] at owned
    exact owned
  have original := valid r returned ((rootMaps).backward root) oldMember
  refine ⟨?_, ?_, level_allocation_graft_transport_old_contents listing colors signatures first second data r returned original.2.2⟩
  · change Option.map (rootMaps).forward (data.assembly.focus ((rootMaps).backward root)) = none
    rw [original.1]
    rfl
  · intro vertex
    have returnBack : (carrier root).backward ⟨r, member⟩ = ⟨r, oldMember⟩ := Subtype.ext backFixed
    change data.content ((rootMaps).backward root) ((carrier root).backward ⟨r, member⟩)
      ((carrier root).backward vertex) ↔ vertex = (carrier root).forward (data.root ((rootMaps).backward root))
    rw [returnBack, original.2.1]
    constructor
    · intro same
      exact ((carrier root).right_inverse vertex).symm.trans (congrArg (carrier root).forward same)
    · intro same
      exact (congrArg (carrier root).backward same).trans ((carrier root).left_inverse _)

theorem level_allocation_graft_transport_spec
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition))
    (valid : LevelMarkedDecorationSpec listing (source).val.partition data (fun vertex => marks vertex ∨ children vertex) ret) :
    LevelMarkedDecorationSpec listing (target).val.partition
      (levelAllocationGraftDataTransport listing colors signatures first second data)
      (fun vertex => marks vertex ∨ children vertex) ret where
  seedNonroot := valid.seedNonroot
  properReturn := valid.properReturn
  roots := level_allocation_graft_transport_roots listing colors signatures first second data valid.roots
  covered := (target).property.2
  contents := level_allocation_graft_transport_contents listing colors signatures first second data valid.contents
  assembly := level_allocation_graft_transport_assembly listing colors signatures first second data valid.assembly
  freeEscape := level_allocation_graft_transport_free_escape listing colors signatures first second data valid.freeEscape
  marked := level_allocation_graft_transport_marked listing colors signatures first second data valid.contents valid.marked
  physical := level_allocation_graft_transport_physical listing colors signatures first second data valid.physical

end ReducibleFlow.Formal

