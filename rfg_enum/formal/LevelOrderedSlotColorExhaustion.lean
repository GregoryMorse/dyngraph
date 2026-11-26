module
public import LevelDisjointColorSelectionCounting

@[expose] public section

/-! On the original finite labels, disjoint contained selections cover
a color exactly when their total count exhausts that color's budget. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}

open Classical

theorem level_contained_color_count_eq_iff (listing : FiniteListing V) (small large : V → Prop)
    (contained : ∀ v, small v → large v) :
    selectionSize listing.elements small = selectionSize listing.elements large ↔ ∀ v, large v → small v := by
  constructor
  · intro equal v bigger
    have split := selection_size_test_partition listing.elements large small
    have selected : (fun v => small v ∧ large v) = small := by
      funext v
      exact propext ⟨And.left, fun hit => ⟨hit, contained v hit⟩⟩
    rw [selected] at split
    have missing : selectionSize listing.elements (fun v => ¬ small v ∧ large v) = 0 := by omega
    exact Classical.byContradiction (fun notSmall =>
      selection_size_zero_no_member missing (listing.complete v) ⟨notSmall, bigger⟩)
  · intro covered
    have same : small = large := by
      funext v
      exact propext ⟨contained v, covered v⟩
    rw [same]

theorem level_slot_color_coverage_count_iff (listing : FiniteListing V) (color : V → Prop) (selected : Fin c → V → Prop)
    (contained : ∀ i v, selected i v → color v)
    (disjoint : ∀ i j, i ≠ j → ∀ v, selected i v → ¬ selected j v) :
    (∀ v, color v → ∃ i, selected i v) ↔
    selectionSize listing.elements color =
      ((finListing c).elements.map (fun i => selectionSize listing.elements (selected i))).sum := by
  rw [← level_slot_disjoint_color_count listing selected disjoint]
  have subset : ∀ v, LevelSlotColorUsed selected v → color v := by
    rintro v ⟨i, selected⟩
    exact contained i v selected
  have equivalent := level_contained_color_count_eq_iff listing (LevelSlotColorUsed selected) color subset
  exact ⟨fun covered => (equivalent.mpr covered).symm, fun counts => equivalent.mp counts.symm⟩

variable (colors : LevelSlotColorSpec h marks children ret) (listing : FiniteListing V)
  (data : Fin c → LevelColoredSlotData h marks children ret)

include colors in
theorem level_ordered_slot_seed_exhaustion_iff (disjoint : LevelOrderedSlotColorDisjoint data) :
    LevelOrderedSlotSeedCoverage (fun i => levelColoredSlotJoinedLabels (data i)) marks children ↔
    selectionSize listing.elements marks = ((finListing c).elements.map (fun i =>
      selectionSize listing.elements (data i).markLabels)).sum ∧
    selectionSize listing.elements children = ((finListing c).elements.map (fun i =>
      selectionSize listing.elements (data i).childLabels)).sum := by
  have marked := level_slot_color_coverage_count_iff listing marks (fun i => (data i).markLabels)
    (fun i => (data i).markContained) disjoint.1
  have child := level_slot_color_coverage_count_iff listing children (fun i => (data i).childLabels)
    (fun i => (data i).childContained) disjoint.2.1
  constructor
  · intro coverage
    refine ⟨marked.mp ?_, child.mp ?_⟩
    · intro v selected
      obtain ⟨i, member⟩ := coverage v (Or.inl selected)
      exact ⟨i, (level_colored_slot_join_marked colors (data i) v).mp ⟨member, selected⟩⟩
    · intro v selected
      obtain ⟨i, member⟩ := coverage v (Or.inr selected)
      exact ⟨i, (level_colored_slot_join_child colors (data i) v).mp ⟨member, selected⟩⟩
  · rintro ⟨markCount, childCount⟩ v (selected | selected)
    · obtain ⟨i, member⟩ := marked.mpr markCount v selected
      exact ⟨i, Or.inl member⟩
    · obtain ⟨i, member⟩ := child.mpr childCount v selected
      exact ⟨i, Or.inr (Or.inl member)⟩

end ReducibleFlow.Formal

