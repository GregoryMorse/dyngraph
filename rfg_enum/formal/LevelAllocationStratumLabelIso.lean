module
public import LevelAllocationTagSlotCounts

@[expose] public section

/-! Equal actual signature strata have identical complete vertex-tag
fibers, giving a genuine isomorphism of their whole original label sets. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}

open Classical

noncomputable def levelAllocationTagSize (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
    (c : Nat) (signatures : Fin c → LevelSlotSignature) : LevelAllocationVertexTag c → Nat
  | .inl false => 1
  | .inl true => bitValue ret.isSome
  | .inr none => selectionSize listing.elements (LevelOrdinaryFiller h marks children ret) -
      ((finListing c).elements.map (fun i => levelSlotSignatureFiller (signatures i))).sum
  | .inr (some (i, color, rootBit)) =>
      if rootBit then bitValue (decide ((signatures i).rootColor = color)) else
        levelSlotRootChoiceCount color (signatures i).markCount (signatures i).childCount (levelSlotSignatureFiller (signatures i)) -
          bitValue (decide ((signatures i).rootColor = color))

theorem level_allocation_tag_profile (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature)
    (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures) (tag : LevelAllocationVertexTag c) :
    (tagFiberListing listing (levelAllocationVertexTag allocation.val) tag).elements.length =
    levelAllocationTagSize listing h marks children ret c signatures tag := by
  cases tag with
  | inl bit =>
      cases bit with
      | false => exact level_allocation_tag_entry_count listing allocation.val
      | true => exact level_allocation_tag_return_count listing colors allocation.val
  | inr slot =>
      cases slot with
      | none =>
          rw [level_allocation_tag_free_count listing colors allocation.val]
          change selectionSize listing.elements (LevelOrdinaryFiller h marks children ret) -
            ((finListing c).elements.map (fun i => selectionSize listing.elements (allocation.val.val i).fillerLabels)).sum =
            selectionSize listing.elements (LevelOrdinaryFiller h marks children ret) -
              ((finListing c).elements.map (fun i => levelSlotSignatureFiller (signatures i))).sum
          have same := congrArg List.sum (List.map_congr_left (l := (finListing c).elements)
            (fun i _ => (allocation.property i).1.fillerSize))
          rw [same]
      | some cell =>
          obtain ⟨i, color, rootBit⟩ := cell
          exact level_allocation_tag_slot_count listing colors signatures allocation i color rootBit

noncomputable def levelAllocationStratumLabelIso (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature)
    (first second : LevelSignatureAllocationStratum listing h marks children ret c signatures) :
    ColoredLabelIso (levelAllocationVertexTag first.val) (levelAllocationVertexTag second.val) :=
  equalColorSizeLabels listing listing (levelAllocationVertexTag first.val) (levelAllocationVertexTag second.val)
    (fun tag => (level_allocation_tag_profile listing colors signatures first tag).trans
      (level_allocation_tag_profile listing colors signatures second tag).symm)

end ReducibleFlow.Formal

