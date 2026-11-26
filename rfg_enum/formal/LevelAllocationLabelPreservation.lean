module
public import LevelAllocationStratumLabelIso

@[expose] public section

/-! Tag-preserving label isomorphisms retain the original entry,
physical return, every selected color and each designated slot root. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}

open Classical

variable (colors : LevelSlotColorSpec h marks children ret)
  (first second : LevelColoredSlotArray h marks children ret c)
  (labels : ColoredLabelIso (levelAllocationVertexTag first) (levelAllocationVertexTag second))

theorem level_allocation_labels_fix_entry : labels.val.forward h = h := by
  apply (level_allocation_tag_entry second _).mp
  exact (labels.property h).trans ((level_allocation_tag_entry first h).mpr rfl)

include colors in
theorem level_allocation_labels_return_predicate (v : V) :
    ret = some v ↔ ret = some (labels.val.forward v) := by
  constructor
  · intro returned
    exact (level_allocation_tag_return colors second _).mp
      ((labels.property v).trans ((level_allocation_tag_return colors first v).mpr returned))
  · intro returned
    exact (level_allocation_tag_return colors first v).mp
      ((labels.property v).symm.trans ((level_allocation_tag_return colors second _).mpr returned))

include colors in
theorem level_allocation_labels_fix_return (r : V) (returned : ret = some r) : labels.val.forward r = r :=
  (Option.some.inj (returned.symm.trans ((level_allocation_labels_return_predicate colors first second labels r).mp returned))).symm

include colors in
theorem level_allocation_labels_selected_color (i : Fin c) (color : LevelSlotRootColor) (v : V) :
    levelSlotRootPredicate color (first.val i).markLabels (first.val i).childLabels (first.val i).fillerLabels v ↔
    levelSlotRootPredicate color (second.val i).markLabels (second.val i).childLabels (second.val i).fillerLabels (labels.val.forward v) := by
  constructor
  · intro selected
    let rootBit := decide (v = (first.val i).root)
    have original := (level_allocation_tag_slot colors first i color rootBit v).mpr ⟨selected, rfl⟩
    have transported := (labels.property v).trans original
    exact ((level_allocation_tag_slot colors second i color rootBit _).mp transported).1
  · intro selected
    let rootBit := decide (labels.val.forward v = (second.val i).root)
    have target := (level_allocation_tag_slot colors second i color rootBit _).mpr ⟨selected, rfl⟩
    have original := (labels.property v).symm.trans target
    exact ((level_allocation_tag_slot colors first i color rootBit v).mp original).1

include colors in
theorem level_allocation_labels_root (i : Fin c) : labels.val.forward (first.val i).root = (second.val i).root := by
  let color := levelSlotActualRootColor (first.val i)
  have original := (level_allocation_tag_slot colors first i color true (first.val i).root).mpr
    ⟨level_slot_actual_root_color_selected (first.val i), by simp⟩
  have target := (labels.property (first.val i).root).trans original
  have rooted := ((level_allocation_tag_slot colors second i color true _).mp target).2
  exact of_decide_eq_true rooted

include colors in
theorem level_allocation_labels_global_mark (v : V) : marks v ↔ marks (labels.val.forward v) := by
  constructor
  · intro marked
    obtain ⟨i, member⟩ := first.property.2 v (Or.inl marked)
    have selected := (level_colored_slot_join_marked colors (first.val i) v).mp ⟨member, marked⟩
    have target := (level_allocation_labels_selected_color colors first second labels i .mark v).mp selected
    exact (second.val i).markContained _ target
  · intro marked
    obtain ⟨i, member⟩ := second.property.2 (labels.val.forward v) (Or.inl marked)
    have selected := (level_colored_slot_join_marked colors (second.val i) _).mp ⟨member, marked⟩
    have original := (level_allocation_labels_selected_color colors first second labels i .mark v).mpr selected
    exact (first.val i).markContained v original

include colors in
theorem level_allocation_labels_global_child (v : V) : children v ↔ children (labels.val.forward v) := by
  constructor
  · intro child
    obtain ⟨i, member⟩ := first.property.2 v (Or.inr child)
    have selected := (level_colored_slot_join_child colors (first.val i) v).mp ⟨member, child⟩
    have target := (level_allocation_labels_selected_color colors first second labels i .child v).mp selected
    exact (second.val i).childContained _ target
  · intro child
    obtain ⟨i, member⟩ := second.property.2 (labels.val.forward v) (Or.inr child)
    have selected := (level_colored_slot_join_child colors (second.val i) _).mp ⟨member, child⟩
    have original := (level_allocation_labels_selected_color colors first second labels i .child v).mpr selected
    exact (first.val i).childContained v original

include colors in
theorem level_allocation_labels_global_filler (v : V) :
    LevelOrdinaryFiller h marks children ret v ↔ LevelOrdinaryFiller h marks children ret (labels.val.forward v) := by
  have entry : labels.val.forward v = h ↔ v = h :=
    ⟨fun same => label_iso_injective labels.val (same.trans (level_allocation_labels_fix_entry first second labels).symm),
      fun same => same ▸ level_allocation_labels_fix_entry first second labels⟩
  change (v ≠ h ∧ ¬ marks v ∧ ¬ children v ∧ ret ≠ some v) ↔
    (labels.val.forward v ≠ h ∧ ¬ marks (labels.val.forward v) ∧ ¬ children (labels.val.forward v) ∧ ret ≠ some (labels.val.forward v))
  simp only [Ne, entry, ← level_allocation_labels_global_mark colors first second labels v,
    ← level_allocation_labels_global_child colors first second labels v,
    ← level_allocation_labels_return_predicate colors first second labels v]

end ReducibleFlow.Formal

