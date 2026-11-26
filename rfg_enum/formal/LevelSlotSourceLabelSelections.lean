module
public import LevelSlotLabelFactors

@[expose] public section

/-! Actual independent cone fibers determine the contained original
label selections counted by the one-slot label/root factors. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

open Classical

noncomputable def levelPartialFiberColorSelection (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (color : V → Prop) (c : LevelPartialRoot partition) :
    ContainedSubset listing color
      (selectionSize (levelPartialFiberListing listing partition c).elements (fun a => color a.val)) := by
  let chosen := fun v => color v ∧ partition.owner v = some c.val
  have count := contained_selection_size listing (S := fun v => partition.owner v = some c.val)
    (P := chosen) (fun _ hit => hit.2)
  have predicates : subsetRestriction (fun v => partition.owner v = some c.val) chosen =
      (fun a : LevelPartialFiber partition c => color a.val) := by
    funext a
    exact propext ⟨And.left, fun selected => ⟨selected, a.property⟩⟩
  rw [predicates] at count
  exact ⟨chosen, fun _ hit => hit.1, count.symm⟩

theorem level_partial_fiber_color_selection_iff (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (color : V → Prop) (c : LevelPartialRoot partition) (v : V) :
    (levelPartialFiberColorSelection listing partition color c).val v ↔ color v ∧ partition.owner v = some c.val := Iff.rfl

noncomputable def levelPartialSlotLabelSelections (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (marks children : V → Prop) (ret : Option V) (c : LevelPartialRoot partition) :
    LevelSlotLabelSelections listing marks children (LevelOrdinaryFiller h marks children ret)
      (selectionSize (levelPartialFiberListing listing partition c).elements (fun a => marks a.val))
      (selectionSize (levelPartialFiberListing listing partition c).elements (fun a => children a.val))
      (selectionSize (levelPartialFiberListing listing partition c).elements
        (fun a => LevelOrdinaryFiller h marks children ret a.val)) :=
  (levelPartialFiberColorSelection listing partition marks c,
    levelPartialFiberColorSelection listing partition children c,
    levelPartialFiberColorSelection listing partition (LevelOrdinaryFiller h marks children ret) c)

theorem level_partial_slot_mark_root_label (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (marks children : V → Prop) (ret : Option V) (c : LevelPartialRoot partition) (marked : marks c.val) :
    (levelPartialSlotLabelSelections listing partition marks children ret c).1.val c.val :=
  ⟨marked, c.property⟩

theorem level_partial_slot_child_root_label (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (marks children : V → Prop) (ret : Option V) (c : LevelPartialRoot partition) (child : children c.val) :
    (levelPartialSlotLabelSelections listing partition marks children ret c).2.1.val c.val :=
  ⟨child, c.property⟩

theorem level_partial_slot_filler_root_label (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (marks children : V → Prop) (ret : Option V) (c : LevelPartialRoot partition)
    (filler : LevelOrdinaryFiller h marks children ret c.val) :
    (levelPartialSlotLabelSelections listing partition marks children ret c).2.2.val c.val :=
  ⟨filler, c.property⟩

end ReducibleFlow.Formal

