module
public import LevelPartialPrefixColorLabels

@[expose] public section

/-! Each next actual cone draws its original color labels from the
literal unspent pools, with exact selected size and designated root. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

open Classical

theorem level_partial_unspent_fiber_color (partition : LevelPartialPartition V h)
    (prior : List (LevelPartialRoot partition)) (color : V → Prop) (c : LevelPartialRoot partition)
    (fresh : c ∉ prior) (v : V) (selected : color v ∧ partition.owner v = some c.val) :
    LevelPartialRemainingColor partition prior color v := by
  refine ⟨selected.1, ?_⟩
  rintro ⟨d, used, owned⟩
  have same : d = c := level_partial_fiber_root_unique partition d c v owned selected.2
  exact fresh (same ▸ used)

noncomputable def levelPartialRemainingFiberColorSelection (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (prior : List (LevelPartialRoot partition)) (color : V → Prop) (c : LevelPartialRoot partition) (fresh : c ∉ prior) :
    ContainedSubset listing (LevelPartialRemainingColor partition prior color)
      (selectionSize (levelPartialFiberListing listing partition c).elements (fun a => color a.val)) :=
  ⟨(levelPartialFiberColorSelection listing partition color c).val,
    level_partial_unspent_fiber_color partition prior color c fresh,
    (levelPartialFiberColorSelection listing partition color c).property.2⟩

theorem level_partial_remaining_fiber_color_selection_iff (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (prior : List (LevelPartialRoot partition)) (color : V → Prop) (c : LevelPartialRoot partition) (fresh : c ∉ prior) (v : V) :
    (levelPartialRemainingFiberColorSelection listing partition prior color c fresh).val v ↔
      color v ∧ partition.owner v = some c.val := Iff.rfl

noncomputable def levelPartialRemainingSlotLabelSelections (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (prior : List (LevelPartialRoot partition)) (marks children : V → Prop) (ret : Option V)
    (c : LevelPartialRoot partition) (fresh : c ∉ prior) :
    LevelSlotLabelSelections listing (LevelPartialRemainingColor partition prior marks)
      (LevelPartialRemainingColor partition prior children)
      (LevelPartialRemainingColor partition prior (LevelOrdinaryFiller h marks children ret))
      (selectionSize (levelPartialFiberListing listing partition c).elements (fun a => marks a.val))
      (selectionSize (levelPartialFiberListing listing partition c).elements (fun a => children a.val))
      (selectionSize (levelPartialFiberListing listing partition c).elements (fun a => LevelOrdinaryFiller h marks children ret a.val)) :=
  (levelPartialRemainingFiberColorSelection listing partition prior marks c fresh,
    levelPartialRemainingFiberColorSelection listing partition prior children c fresh,
    levelPartialRemainingFiberColorSelection listing partition prior (LevelOrdinaryFiller h marks children ret) c fresh)

theorem level_partial_remaining_slot_mark_root_label (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (prior : List (LevelPartialRoot partition)) (marks children : V → Prop) (ret : Option V)
    (c : LevelPartialRoot partition) (fresh : c ∉ prior) (marked : marks c.val) :
    (levelPartialRemainingSlotLabelSelections listing partition prior marks children ret c fresh).1.val c.val :=
  ⟨marked, c.property⟩

theorem level_partial_remaining_slot_child_root_label (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (prior : List (LevelPartialRoot partition)) (marks children : V → Prop) (ret : Option V)
    (c : LevelPartialRoot partition) (fresh : c ∉ prior) (child : children c.val) :
    (levelPartialRemainingSlotLabelSelections listing partition prior marks children ret c fresh).2.1.val c.val :=
  ⟨child, c.property⟩

theorem level_partial_remaining_slot_filler_root_label (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (prior : List (LevelPartialRoot partition)) (marks children : V → Prop) (ret : Option V)
    (c : LevelPartialRoot partition) (fresh : c ∉ prior) (filler : LevelOrdinaryFiller h marks children ret c.val) :
    (levelPartialRemainingSlotLabelSelections listing partition prior marks children ret c fresh).2.2.val c.val :=
  ⟨filler, c.property⟩

theorem level_partial_remaining_color_step (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (prior : List (LevelPartialRoot partition)) (color : V → Prop) (c : LevelPartialRoot partition) :
    LevelPartialRemainingColor partition (prior ++ [c]) color =
      (fun v => LevelPartialRemainingColor partition prior color v ∧
        ¬ (levelPartialFiberColorSelection listing partition color c).val v) := by
  funext v
  apply propext
  constructor
  · rintro ⟨colored, unused⟩
    refine ⟨⟨colored, ?_⟩, ?_⟩
    · rintro ⟨d, old, owned⟩
      exact unused ⟨d, List.mem_append.mpr (Or.inl old), owned⟩
    · intro selected
      exact unused ⟨c, List.mem_append.mpr (Or.inr (by simp)), selected.2⟩
  · rintro ⟨⟨colored, unused⟩, notSelected⟩
    refine ⟨colored, ?_⟩
    rintro ⟨d, member, owned⟩
    rcases List.mem_append.mp member with old | latest
    · exact unused ⟨d, old, owned⟩
    · have same : d = c := List.mem_singleton.mp latest
      exact notSelected ⟨colored, same ▸ owned⟩

theorem level_partial_remaining_color_step_budget (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (prior : List (LevelPartialRoot partition)) (color : V → Prop) (c : LevelPartialRoot partition) (fresh : c ∉ prior) :
    selectionSize listing.elements (LevelPartialRemainingColor partition (prior ++ [c]) color) =
      selectionSize listing.elements (LevelPartialRemainingColor partition prior color) -
      selectionSize (levelPartialFiberListing listing partition c).elements (fun a => color a.val) := by
  rw [level_partial_remaining_color_step listing partition prior color c]
  exact level_slot_remaining_color_budget listing (LevelPartialRemainingColor partition prior color) _
    (levelPartialRemainingFiberColorSelection listing partition prior color c fresh)

end ReducibleFlow.Formal

