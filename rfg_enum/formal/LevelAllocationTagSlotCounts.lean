module
public import LevelAllocationTagSpecialCounts

@[expose] public section

/-! Each actual slot/color/root-bit tag is counted by its fixed numerical
color size and original designated root color. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}

open Classical

theorem level_slot_signature_color_count (listing : FiniteListing V) (signature : LevelSlotSignature)
    (data : LevelColoredSlotData h marks children ret)
    (valid : LevelSlotSignatureSpec listing marks children (LevelOrdinaryFiller h marks children ret) signature data)
    (color : LevelSlotRootColor) :
    selectionSize listing.elements (levelSlotRootPredicate color data.markLabels data.childLabels data.fillerLabels) =
    levelSlotRootChoiceCount color signature.markCount signature.childCount (levelSlotSignatureFiller signature) := by
  cases color with
  | mark => exact valid.1.markSize
  | child => exact valid.1.childSize
  | filler => exact valid.1.fillerSize

theorem level_allocation_tag_slot_count (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature)
    (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)
    (i : Fin c) (color : LevelSlotRootColor) (rootBit : Bool) :
    (tagFiberListing listing (levelAllocationVertexTag allocation.val) (.inr (some (i, color, rootBit)))).elements.length =
    if rootBit then bitValue (decide ((signatures i).rootColor = color)) else
      levelSlotRootChoiceCount color (signatures i).markCount (signatures i).childCount (levelSlotSignatureFiller (signatures i)) -
        bitValue (decide ((signatures i).rootColor = color)) := by
  let selected := levelSlotRootPredicate color (allocation.val.val i).markLabels
    (allocation.val.val i).childLabels (allocation.val.val i).fillerLabels
  let root := (allocation.val.val i).root
  have rootColor : levelSlotSelectedColor (allocation.val.val i) root = (signatures i).rootColor :=
    level_slot_root_color_unique colors (allocation.val.val i) (signatures i).rootColor (allocation.property i).1.rootColor
  have rootMembership : selected root ↔ (signatures i).rootColor = color := by
    have member := level_slot_selected_color_iff colors (allocation.val.val i) root (allocation.val.val i).rootSelected color
    rw [rootColor] at member
    exact member.symm
  have rootCount : selectionSize listing.elements (fun v => v = root ∧ selected v) =
      bitValue (decide ((signatures i).rootColor = color)) := by
    rw [selection_size_at_point]
    by_cases matching : (signatures i).rootColor = color
    · have hit := rootMembership.mpr matching
      simp [hit, matching]
    · have absent : ¬ selected root := fun hit => matching (rootMembership.mp hit)
      simp [absent, matching]
  change (subtypeListing listing (fun v => levelAllocationVertexTag allocation.val v = .inr (some (i, color, rootBit)))).elements.length = _
  rw [selection_size_listing]
  have tests : (fun v => levelAllocationVertexTag allocation.val v = .inr (some (i, color, rootBit))) =
      (fun v => selected v ∧ decide (v = root) = rootBit) :=
    funext fun v => propext (level_allocation_tag_slot colors allocation.val i color rootBit v)
  rw [tests]
  cases rootBit with
  | true =>
      have predicates : (fun v => selected v ∧ decide (v = root) = true) = (fun v => v = root ∧ selected v) := by
        funext v
        apply propext
        simp [and_comm]
      rw [predicates]
      exact rootCount
  | false =>
      have predicates : (fun v => selected v ∧ decide (v = root) = false) = (fun v => ¬ v = root ∧ selected v) := by
        funext v
        apply propext
        simp [and_comm]
      rw [predicates]
      have split := selection_size_test_partition listing.elements selected (fun v => v = root)
      have colorCount := level_slot_signature_color_count listing (signatures i) (allocation.val.val i) (allocation.property i) color
      change selectionSize listing.elements selected = _ at colorCount
      rw [colorCount, rootCount] at split
      change selectionSize listing.elements (fun v => ¬ v = root ∧ selected v) =
        levelSlotRootChoiceCount color (signatures i).markCount (signatures i).childCount (levelSlotSignatureFiller (signatures i)) -
          bitValue (decide ((signatures i).rootColor = color))
      omega

end ReducibleFlow.Formal

