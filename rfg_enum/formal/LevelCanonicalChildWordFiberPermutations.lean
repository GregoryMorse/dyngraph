module
public import LevelCanonicalChildGraphPermutations

@[expose] public section

/-! Equal-histogram named words have BOTH full ORIGINAL source-fiber
maps, preserving every graph clause and literal q, including empty fibers. -/
namespace ReducibleFlow.Formal

theorem level_canonical_child_word_permutation_selection (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize) (first second : LevelChildDegreeWord parentSize chi)
    (same : ∀ tag, levelChildDegreeWordHistogram first tag = levelChildDegreeWordHistogram second tag)
    (graph : LevelCanonicalChildWordGraph parentSize mu chi parentReturn) :
    levelCanonicalChildDegreeWord parentSize mu chi parentReturn guard graph = first ↔
      levelCanonicalChildDegreeWord parentSize mu chi parentReturn guard
        ((levelCanonicalChildGraphLabels parentSize mu chi parentReturn (levelChildDegreeWordLabels first second same)).forward graph) = second := by
  let labels := levelChildDegreeWordLabels first second same
  constructor
  · intro selected
    funext child
    have pushed := level_canonical_child_graph_word_push parentSize mu chi parentReturn guard labels graph (labels.backward child)
    rw [labels.right_inverse, selected] at pushed
    exact pushed.trans (level_child_degree_word_labels_backward first second same child)
  · intro selected
    funext child
    have pushed := level_canonical_child_graph_word_push parentSize mu chi parentReturn guard labels graph child
    rw [selected] at pushed
    exact pushed.symm.trans (level_child_degree_word_labels_forward first second same child)

noncomputable def levelCanonicalChildWordFiberPermutationLabels (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize) (first second : LevelChildDegreeWord parentSize chi)
    (same : ∀ tag, levelChildDegreeWordHistogram first tag = levelChildDegreeWordHistogram second tag) (returnIn : Nat) :
    LabelIso (LevelCanonicalChildWordFiber parentSize mu chi parentReturn guard first returnIn)
      (LevelCanonicalChildWordFiber parentSize mu chi parentReturn guard second returnIn) := by
  let labels := levelChildDegreeWordLabels first second same
  let graphs := levelCanonicalChildGraphLabels parentSize mu chi parentReturn labels
  exact {
    forward := fun graph => ⟨graphs.forward graph.val,
      (level_canonical_child_word_permutation_selection parentSize mu chi parentReturn guard first second same graph.val).mp graph.property.1,
      (level_canonical_child_graph_return_push parentSize mu chi parentReturn labels graph.val).trans graph.property.2⟩
    backward := fun graph => ⟨graphs.backward graph.val,
      (level_canonical_child_word_permutation_selection parentSize mu chi parentReturn guard first second same
        (graphs.backward graph.val)).mpr
        ((congrArg (levelCanonicalChildDegreeWord parentSize mu chi parentReturn guard) (graphs.right_inverse graph.val)).trans graph.property.1),
      (level_canonical_child_graph_return_push parentSize mu chi parentReturn labels (graphs.backward graph.val)).symm.trans
        ((congrArg (fun original => levelActualReturnInDegree (levelNumericInputListing parentSize mu chi parentReturn) original.val
          (levelNumericInputReturn parentSize mu chi parentReturn)) (graphs.right_inverse graph.val)).trans graph.property.2)⟩
    left_inverse := fun graph => Subtype.ext (graphs.left_inverse graph.val)
    right_inverse := fun graph => Subtype.ext (graphs.right_inverse graph.val) }

theorem level_canonical_child_word_coefficient_histogram_invariant (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize) (first second : LevelChildDegreeWord parentSize chi)
    (same : ∀ tag, levelChildDegreeWordHistogram first tag = levelChildDegreeWordHistogram second tag) (returnIn : Nat) :
    levelCanonicalChildWordCoefficient parentSize mu chi parentReturn guard first returnIn =
      levelCanonicalChildWordCoefficient parentSize mu chi parentReturn guard second returnIn := by
  let labels := levelCanonicalChildWordFiberPermutationLabels parentSize mu chi parentReturn guard first second same returnIn
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

end ReducibleFlow.Formal

