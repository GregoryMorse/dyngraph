module
public import LevelAllocationGraftRoundtrip

@[expose] public section

/-! BOTH inverse maps on the ORIGINAL valid independent decorations.
All original constraints are kept; no graph-selection invariance is assumed. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (signatures : Fin c → LevelSlotSignature)
  (first second : LevelSignatureAllocationStratum listing h marks children ret c signatures)

local notation "source" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) first.val
local notation "target" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) second.val

noncomputable def levelAllocationValidGraftLabels :
    LabelIso
      {data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
        (LevelPartialFiber (source).val.partition) //
        LevelMarkedDecorationSpec listing (source).val.partition data (fun vertex => marks vertex ∨ children vertex) ret}
      {data : LevelConeGraftData (LevelPartialRoot (target).val.partition) (LevelPartialFree (target).val.partition)
        (LevelPartialFiber (target).val.partition) //
        LevelMarkedDecorationSpec listing (target).val.partition data (fun vertex => marks vertex ∨ children vertex) ret} where
  forward := fun data => ⟨levelAllocationGraftDataTransport listing colors signatures first second data.val,
    level_allocation_graft_transport_spec listing colors signatures first second data.val data.property⟩
  backward := fun data => ⟨levelAllocationGraftDataTransport listing colors signatures second first data.val,
    level_allocation_graft_transport_spec listing colors signatures second first data.val data.property⟩
  left_inverse := fun data => Subtype.ext (level_allocation_graft_transport_roundtrip listing colors signatures first second data.val)
  right_inverse := fun data => Subtype.ext (level_allocation_graft_transport_roundtrip listing colors signatures second first data.val)

end ReducibleFlow.Formal

