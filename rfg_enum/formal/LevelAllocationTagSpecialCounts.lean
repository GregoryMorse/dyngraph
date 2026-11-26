module
public import LevelAllocationUnallocatedTags

@[expose] public section

/-! Exact entry and literal-return tag fibers, including an absent return. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}

open Classical

theorem level_option_vertex_selection_size (listing : FiniteListing V) (ret : Option V) :
    selectionSize listing.elements (fun v => ret = some v) = bitValue ret.isSome := by
  cases ret with
  | none => simp [selectionSize, bitValue]
  | some r =>
      have tests : (fun v => (some r : Option V) = some v) = (fun v => v = r ∧ True) := by
        funext v
        apply propext
        simp [eq_comm]
      rw [tests, selection_size_at_point]
      simp [bitValue]

theorem level_allocation_tag_entry_count (listing : FiniteListing V)
    (allocation : LevelColoredSlotArray h marks children ret c) :
    (tagFiberListing listing (levelAllocationVertexTag allocation) (.inl false)).elements.length = 1 := by
  change (subtypeListing listing (fun v => levelAllocationVertexTag allocation v = .inl false)).elements.length = 1
  rw [selection_size_listing]
  have tests : (fun v => levelAllocationVertexTag allocation v = .inl false) = (fun v => v = h ∧ True) :=
    funext fun v => propext ((level_allocation_tag_entry allocation v).trans (by simp))
  rw [tests, selection_size_at_point]
  simp [bitValue]

theorem level_allocation_tag_return_count (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (allocation : LevelColoredSlotArray h marks children ret c) :
    (tagFiberListing listing (levelAllocationVertexTag allocation) (.inl true)).elements.length = bitValue ret.isSome := by
  change (subtypeListing listing (fun v => levelAllocationVertexTag allocation v = .inl true)).elements.length = _
  rw [selection_size_listing]
  have tests : (fun v => levelAllocationVertexTag allocation v = .inl true) = (fun v => ret = some v) :=
    funext fun v => propext (level_allocation_tag_return colors allocation v)
  rw [tests]
  exact level_option_vertex_selection_size listing ret

end ReducibleFlow.Formal

