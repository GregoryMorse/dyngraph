module
public import LevelNamedReturnCoordinateTables

@[expose] public section

/-! The complete NONRETURN degree histogram counts every CHILD shot.
Its shot total is recovered from the actual getters at all bounded tags. -/
namespace ReducibleFlow.Formal

def levelFiniteRefinedChildReturnShots {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi) : Nat :=
  ((levelBoundedDegreeShotListing parentSize).elements.map (fun tag => (key.2.1 tag).val * bitValue tag.2)).sum

theorem level_child_degree_word_histogram_shots {parentSize chi : Nat} (word : LevelChildDegreeWord parentSize chi) :
    levelChildDegreeWordShots word =
      ((levelBoundedDegreeShotListing parentSize).elements.map
        (fun tag => levelChildDegreeWordHistogram word tag * bitValue tag.2)).sum := by
  have grouped := weighted_tag_grouping_nat (finListing chi).elements (levelBoundedDegreeShotListing parentSize)
    word (fun _ => 1) (fun tag => bitValue tag.2)
  simp only [Nat.one_mul] at grouped
  apply grouped.trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro tag _
  congr 1
  rw [← level_child_degree_word_histogram_selection word tag, bipartite_selection_degree_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro child _
  by_cases same : word child = tag <;> simp only [same, ite_true, ite_false]

universe u
variable {V : Type u}

theorem level_nonreturn_named_child_input_histogram (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    {h : V} {seeds : V → Prop} {ret : Option V} (hardReturn : Bool)
    (word : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children))
    (returnIn : Nat) (graph : LevelMarkedFlatGraph V h seeds ret)
    (selected : LevelNonReturnNamedChildInputSelection listing indexing ret hardReturn word returnIn graph)
    (tag : LevelBoundedDegreeShot (listing.elements.length - 1)) :
    levelActualChildKeyHistogram listing graph.val ret children (tag.1.val, tag.2) =
      levelChildDegreeWordHistogram word tag := by
  classical
  let actual := fun vertex => (levelActualNonReturnDegree listing graph.val ret vertex,
    levelActualReturnShot graph.val ret vertex) = (tag.1.val, tag.2)
  have restricted := contained_selection_size listing (S := children)
    (P := fun vertex => children vertex ∧ actual vertex) (fun _ hit => hit.1)
  have masks : subsetRestriction children (fun vertex => children vertex ∧ actual vertex) =
      (fun vertex : {vertex // children vertex} => actual vertex.val) := by
    funext vertex
    exact propext ⟨fun hit => hit.2, fun hit => ⟨vertex.property, hit⟩⟩
  rw [masks] at restricted
  have transported := selection_size_marked_relabel
    (finListing (selectionSize listing.elements children)) (subtypeListing listing children) indexing
    (fun child => word child = tag) (fun vertex => actual vertex.val) (by
      intro child
      change (_, _) = _ ↔ _
      rw [selected.1 child]
      constructor
      · intro same
        exact Prod.ext (Fin.ext (congrArg (fun value : Nat × Bool => value.1) same))
          (congrArg (fun value : Nat × Bool => value.2) same)
      · intro same
        exact congrArg (fun value : LevelBoundedDegreeShot (listing.elements.length - 1) => (value.1.val, value.2)) same)
  exact restricted.symm.trans (transported.symm.trans (level_child_degree_word_histogram_selection word tag))

theorem level_actual_finite_refined_child_return_shots (listing : FiniteListing V) (h : V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    {seeds : V → Prop} {ret : Option V} (graph : LevelMarkedFlatGraph V h seeds ret) :
    levelFiniteRefinedChildReturnShots (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless) =
      levelIndexedChildReturnShots listing indexing graph.val ret := by
  let key := levelActualNamedReturnCoordinateInputKey listing indexing false graph
  have selected := (level_actual_named_return_coordinate_input_selection listing indexing false graph key).mp rfl
  have shots := level_nonreturn_named_child_return_shots_selected listing indexing false key.1 key.2.val graph selected
  rw [shots, level_child_degree_word_histogram_shots]
  apply congrArg List.sum
  apply List.map_congr_left
  intro tag _
  congr 1
  exact level_nonreturn_named_child_input_histogram listing indexing false key.1 key.2.val graph selected tag

end ReducibleFlow.Formal

