module
public import LevelOrderedSlotNumericGuard

@[expose] public section

/-! Actual disjoint pointed slots use at most the parent non-entry
labels. Their recursive s_i-1 input sizes therefore strictly decrease. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}

open Classical

theorem level_nonentry_selection_size (listing : FiniteListing V) (h : V) :
    selectionSize listing.elements (fun v => v ≠ h) = listing.elements.length - 1 := by
  have count := allowed_one_length listing h
  rw [allowedLoopListing, selection_size_listing] at count
  exact count

variable (colors : LevelSlotColorSpec h marks children ret) (listing : FiniteListing V)
  (data : Fin c → LevelColoredSlotData h marks children ret)

include colors in
theorem level_ordered_slot_full_size_positive (i : Fin c) :
    0 < selectionSize listing.elements (levelColoredSlotJoinedLabels (data i)) :=
  (selection_size_positive_iff_exists listing (levelColoredSlotJoinedLabels (data i))).mpr
    ⟨(data i).root, (levelColoredSlotJoin colors (data i)).property.rootMember⟩

include colors in
theorem level_ordered_slot_total_size_bound (disjoint : LevelOrderedSlotJoinedDisjoint data) :
    ((finListing c).elements.map (fun i => selectionSize listing.elements (levelColoredSlotJoinedLabels (data i)))).sum ≤
      listing.elements.length - 1 := by
  have used := level_slot_disjoint_color_count listing (fun i => levelColoredSlotJoinedLabels (data i)) disjoint
  have contained : ∀ v, LevelSlotColorUsed (fun i => levelColoredSlotJoinedLabels (data i)) v → v ≠ h := by
    rintro v ⟨i, member⟩
    exact (levelColoredSlotJoin colors (data i)).property.entryExcluded v member
  have bound := selection_size_monotone listing.elements
    (LevelSlotColorUsed (fun i => levelColoredSlotJoinedLabels (data i))) (fun v => v ≠ h) contained
  rw [used, level_nonentry_selection_size] at bound
  exact bound

include colors in
theorem level_ordered_slot_count_bound (disjoint : LevelOrderedSlotJoinedDisjoint data) : c ≤ listing.elements.length - 1 := by
  have positive := level_ordered_slot_full_size_positive colors listing data
  have countBound (indices : List (Fin c)) :
      indices.length ≤ (indices.map (fun i => selectionSize listing.elements (levelColoredSlotJoinedLabels (data i)))).sum := by
    induction indices with
    | nil => exact Nat.le_refl 0
    | cons i tail ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have nonempty := positive i
        omega
  have smaller := countBound (finListing c).elements
  have larger := level_ordered_slot_total_size_bound colors listing data disjoint
  have length : (finListing c).elements.length = c := by simp [finListing]
  rw [length] at smaller
  omega

include colors in
theorem level_ordered_slot_full_size_bound (disjoint : LevelOrderedSlotJoinedDisjoint data) (i : Fin c) :
    selectionSize listing.elements (levelColoredSlotJoinedLabels (data i)) ≤ listing.elements.length - 1 := by
  have termBound (indices : List (Fin c)) (member : i ∈ indices) :
      selectionSize listing.elements (levelColoredSlotJoinedLabels (data i)) ≤
      (indices.map (fun j => selectionSize listing.elements (levelColoredSlotJoinedLabels (data j)))).sum := by
    induction indices with
    | nil => cases member
    | cons j tail ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp member with same | inTail
        · subst j
          omega
        · have smaller := ih inTail
          omega
  exact Nat.le_trans (termBound (finListing c).elements ((finListing c).complete i))
    (level_ordered_slot_total_size_bound colors listing data disjoint)

include colors in
theorem level_ordered_slot_recursive_size_decreases (disjoint : LevelOrderedSlotJoinedDisjoint data) (i : Fin c) :
    selectionSize listing.elements (levelColoredSlotJoinedLabels (data i)) - 1 < listing.elements.length - 1 := by
  have positive := level_ordered_slot_full_size_positive colors listing data i
  have bounded := level_ordered_slot_full_size_bound colors listing data disjoint i
  omega

end ReducibleFlow.Formal

