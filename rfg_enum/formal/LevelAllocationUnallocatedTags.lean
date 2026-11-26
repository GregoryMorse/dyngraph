module
public import LevelAllocationVertexTags

@[expose] public section

/-! The unallocated class consists exactly of unused ordinary fillers;
original complete mark/child coverage excludes all other label colors. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}

open Classical

theorem level_allocation_tag_free_ordinary (colors : LevelSlotColorSpec h marks children ret)
    (allocation : LevelColoredSlotArray h marks children ret c) (v : V) :
    levelAllocationVertexTag allocation v = .inr none ↔
    LevelOrdinaryFiller h marks children ret v ∧ ¬ ∃ i, (allocation.val i).fillerLabels v := by
  rw [level_allocation_tag_unallocated]
  constructor
  · rintro ⟨entry, returned, absent⟩
    have notMarked : ¬ marks v := by
      intro marked
      obtain ⟨i, joined⟩ := allocation.property.2 v (Or.inl marked)
      have chosen := (level_colored_slot_join_marked colors (allocation.val i) v).mp ⟨joined, marked⟩
      exact absent ⟨i, Or.inl chosen⟩
    have notChild : ¬ children v := by
      intro child
      obtain ⟨i, joined⟩ := allocation.property.2 v (Or.inr child)
      have chosen := (level_colored_slot_join_child colors (allocation.val i) v).mp ⟨joined, child⟩
      exact absent ⟨i, Or.inr (Or.inl chosen)⟩
    exact ⟨⟨entry, notMarked, notChild, returned⟩, fun ⟨i, filler⟩ => absent ⟨i, Or.inr (Or.inr filler)⟩⟩
  · rintro ⟨ordinary, absent⟩
    refine ⟨ordinary.1, ordinary.2.2.2, ?_⟩
    rintro ⟨i, marked | child | filler⟩
    · exact ordinary.2.1 ((allocation.val i).markContained v marked)
    · exact ordinary.2.2.1 ((allocation.val i).childContained v child)
    · exact absent ⟨i, filler⟩

theorem level_allocation_tag_free_count (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (allocation : LevelColoredSlotArray h marks children ret c) :
    (tagFiberListing listing (levelAllocationVertexTag allocation) (.inr none)).elements.length =
    selectionSize listing.elements (LevelOrdinaryFiller h marks children ret) -
      ((finListing c).elements.map (fun i => selectionSize listing.elements (allocation.val i).fillerLabels)).sum := by
  let chosen := fun i => (allocation.val i).fillerLabels
  have disjoint := (level_ordered_slot_joined_color_disjoint allocation.val allocation.property.1).2.2
  have used := level_slot_disjoint_color_count listing chosen disjoint
  have contained : ∀ v, LevelSlotColorUsed chosen v → LevelOrdinaryFiller h marks children ret v := by
    rintro v ⟨i, filler⟩
    exact (allocation.val i).fillerContained v filler
  have remaining := level_slot_remaining_color_budget listing (LevelOrdinaryFiller h marks children ret)
    ((finListing c).elements.map (fun i => selectionSize listing.elements (chosen i))).sum
    ⟨LevelSlotColorUsed chosen, contained, used⟩
  change (subtypeListing listing (fun v => levelAllocationVertexTag allocation v = .inr none)).elements.length = _
  rw [selection_size_listing]
  have predicates : (fun v => levelAllocationVertexTag allocation v = .inr none) =
      (fun v => LevelOrdinaryFiller h marks children ret v ∧ ¬ LevelSlotColorUsed chosen v) :=
    funext fun v => propext (level_allocation_tag_free_ordinary colors allocation v)
  rw [predicates]
  exact remaining

end ReducibleFlow.Formal

