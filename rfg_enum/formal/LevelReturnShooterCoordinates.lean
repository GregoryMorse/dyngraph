module
public import LevelNamedTableBoundarySupport

@[expose] public section

/-! Literal return shooters split into the entry, every indexed child,
and all remaining vertices. Tower hard shooters omit children only. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def levelIndexedChildReturnShots (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (E : V → V → Prop) (ret : Option V) : Nat :=
  ((finListing (selectionSize listing.elements children)).elements.map
    (fun child => bitValue (levelActualReturnShot E ret (indexing.forward child).val))).sum

noncomputable def levelActualHardReturnInDegree (listing : FiniteListing V) (children : V → Prop)
    (E : V → V → Prop) (ret : Option V) : Nat :=
  selectionSize listing.elements (fun vertex => ¬ children vertex ∧ levelActualReturnShot E ret vertex = true)

noncomputable def levelActualReducedReturnInDegree (listing : FiniteListing V) (h : V) (children : V → Prop)
    (E : V → V → Prop) (ret : Option V) : Nat :=
  selectionSize listing.elements
    (fun vertex => vertex ≠ h ∧ ¬ children vertex ∧ levelActualReturnShot E ret vertex = true)

def levelChildDegreeWordShots {parentSize chi : Nat} (word : LevelChildDegreeWord parentSize chi) : Nat :=
  ((finListing chi).elements.map (fun child => bitValue (word child).2)).sum

theorem level_indexed_child_return_shot_count (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (E : V → V → Prop) (ret : Option V) :
    selectionSize listing.elements (fun vertex => children vertex ∧ levelActualReturnShot E ret vertex = true) =
      levelIndexedChildReturnShots listing indexing E ret := by
  classical
  have restricted := contained_selection_size listing
    (S := children) (P := fun vertex => children vertex ∧ levelActualReturnShot E ret vertex = true)
    (fun _ hit => hit.1)
  have masks : subsetRestriction children (fun vertex => children vertex ∧ levelActualReturnShot E ret vertex = true) =
      (fun vertex : {vertex // children vertex} => levelActualReturnShot E ret vertex.val = true) := by
    funext vertex
    exact propext ⟨fun hit => hit.2, fun hit => ⟨vertex.property, hit⟩⟩
  rw [masks] at restricted
  have transported := selection_size_marked_relabel
    (finListing (selectionSize listing.elements children)) (subtypeListing listing children) indexing
    (fun child => levelActualReturnShot E ret (indexing.forward child).val = true)
    (fun vertex => levelActualReturnShot E ret vertex.val = true) (fun _ => Iff.rfl)
  calc
    _ = selectionSize (finListing (selectionSize listing.elements children)).elements
        (fun child => levelActualReturnShot E ret (indexing.forward child).val = true) :=
      restricted.symm.trans transported.symm
    _ = _ := by
      rw [selection_size_bit_sum]
      apply congrArg List.sum
      apply List.map_congr_left
      intro child _
      cases levelActualReturnShot E ret (indexing.forward child).val <;> simp [bitValue]

theorem level_actual_full_hard_return_partition (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (E : V → V → Prop) (ret : Option V) :
    levelActualReturnInDegree listing E ret =
      levelActualHardReturnInDegree listing children E ret + levelIndexedChildReturnShots listing indexing E ret := by
  rw [level_actual_return_in_degree_selection,
    selection_size_test_partition (part := children), level_indexed_child_return_shot_count listing indexing E ret]
  rfl

theorem level_actual_hard_reduced_return_partition (listing : FiniteListing V) (h : V) (children : V → Prop)
    (nonroot : ¬ children h) (E : V → V → Prop) (ret : Option V) :
    levelActualHardReturnInDegree listing children E ret =
      levelActualReducedReturnInDegree listing h children E ret + bitValue (levelActualReturnShot E ret h) := by
  classical
  unfold levelActualHardReturnInDegree levelActualReducedReturnInDegree
  rw [selection_size_test_partition (part := fun vertex => vertex = h)]
  congr 1
  rw [selection_size_unique_bit_indicator listing
    (fun vertex => vertex = h ∧ ¬ children vertex ∧ levelActualReturnShot E ret vertex = true)
    (fun a b first second => first.1.trans second.1.symm)]
  have same : (∃ vertex, vertex = h ∧ ¬ children vertex ∧ levelActualReturnShot E ret vertex = true) ↔
      levelActualReturnShot E ret h = true := by
    constructor
    · rintro ⟨vertex, rfl, _, shot⟩
      exact shot
    · intro shot
      exact ⟨h, rfl, nonroot, shot⟩
  rw [propext same]
  cases levelActualReturnShot E ret h <;> simp [bitValue]

theorem level_actual_full_reduced_return_partition (listing : FiniteListing V) (h : V) {children : V → Prop}
    (nonroot : ¬ children h)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (E : V → V → Prop) (ret : Option V) :
    levelActualReturnInDegree listing E ret = bitValue (levelActualReturnShot E ret h) +
      levelIndexedChildReturnShots listing indexing E ret + levelActualReducedReturnInDegree listing h children E ret := by
  rw [level_actual_full_hard_return_partition listing indexing E ret,
    level_actual_hard_reduced_return_partition listing h children nonroot E ret]
  omega

theorem level_actual_hard_return_coordinate (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (E : V → V → Prop) (ret : Option V) :
    levelActualHardReturnInDegree listing children E ret =
      levelActualReturnInDegree listing E ret - levelIndexedChildReturnShots listing indexing E ret := by
  have partition := level_actual_full_hard_return_partition listing indexing E ret
  omega

theorem level_actual_reduced_return_coordinate (listing : FiniteListing V) (h : V) {children : V → Prop}
    (nonroot : ¬ children h)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (E : V → V → Prop) (ret : Option V) :
    levelActualReducedReturnInDegree listing h children E ret =
      levelActualReturnInDegree listing E ret - bitValue (levelActualReturnShot E ret h) -
        levelIndexedChildReturnShots listing indexing E ret := by
  have partition := level_actual_full_reduced_return_partition listing h nonroot indexing E ret
  omega

theorem level_actual_hard_return_restore_entry (listing : FiniteListing V) (h : V) (children : V → Prop)
    (nonroot : ¬ children h) (E : V → V → Prop) (ret : Option V) :
    levelActualHardReturnInDegree listing children E ret =
      levelActualReducedReturnInDegree listing h children E ret + bitValue (levelActualReturnShot E ret h) :=
  level_actual_hard_reduced_return_partition listing h children nonroot E ret

theorem level_named_child_return_shots_selected (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    {h : V} {seeds : V → Prop} {ret : Option V}
    (word : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children))
    (returnIn : Nat) (graph : LevelMarkedFlatGraph V h seeds ret)
    (selected : LevelNamedChildInputSelection listing indexing ret word returnIn graph) :
    levelIndexedChildReturnShots listing indexing graph.val ret = levelChildDegreeWordShots word := by
  unfold levelIndexedChildReturnShots levelChildDegreeWordShots
  apply congrArg List.sum
  apply List.map_congr_left
  intro child _
  exact congrArg bitValue (congrArg (fun key : Nat × Bool => key.2) (selected.1 child))

end ReducibleFlow.Formal

