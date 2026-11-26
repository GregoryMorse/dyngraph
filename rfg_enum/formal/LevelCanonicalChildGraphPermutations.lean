module
public import LevelChildDegreeWordPermutations

@[expose] public section

/-! BOTH complete ORIGINAL graph maps under child permutations preserve
all original spec clauses, the named FULL-degree word and literal return q. -/
namespace ReducibleFlow.Formal

noncomputable def levelCanonicalChildGraphLabels (parentSize mu chi : Nat) (parentReturn : Bool)
    (labels : LabelIso (Fin chi) (Fin chi)) :
    LabelIso (LevelCanonicalChildWordGraph parentSize mu chi parentReturn) (LevelCanonicalChildWordGraph parentSize mu chi parentReturn) :=
  levelMarkedFlatGraphRelabelLabels (levelNumericInputListing parentSize mu chi parentReturn)
    (levelNumericInputListing parentSize mu chi parentReturn) (levelCanonicalChildPermutation parentSize mu chi parentReturn labels)
    (levelNumericInputEntry parentSize mu chi parentReturn) (levelNumericInputEntry parentSize mu chi parentReturn)
    (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
    (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
    (levelNumericInputReturn parentSize mu chi parentReturn) (levelNumericInputReturn parentSize mu chi parentReturn)
    (level_canonical_child_permutation_entry parentSize mu chi parentReturn labels)
    (level_canonical_child_permutation_seeds parentSize mu chi parentReturn labels)
    (level_canonical_child_permutation_return parentSize mu chi parentReturn labels)

theorem level_canonical_child_graph_word_push (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize) (labels : LabelIso (Fin chi) (Fin chi))
    (graph : LevelCanonicalChildWordGraph parentSize mu chi parentReturn) (child : Fin chi) :
    levelCanonicalChildDegreeWord parentSize mu chi parentReturn guard
      ((levelCanonicalChildGraphLabels parentSize mu chi parentReturn labels).forward graph) (labels.forward child) =
        levelCanonicalChildDegreeWord parentSize mu chi parentReturn guard graph child := by
  let palette := levelCanonicalChildPermutation parentSize mu chi parentReturn labels
  let iso := transportedRelationIso palette graph.val
  have degree := level_actual_full_degree_iso (levelNumericInputListing parentSize mu chi parentReturn)
    (levelNumericInputListing parentSize mu chi parentReturn) iso (levelNumericChildVertex parentSize mu chi parentReturn child)
  change bipartiteOutDegree (levelNumericInputListing parentSize mu chi parentReturn)
    ((levelCanonicalChildGraphLabels parentSize mu chi parentReturn labels).forward graph).val
    (palette.forward (levelNumericChildVertex parentSize mu chi parentReturn child)) = _ at degree
  rw [level_canonical_child_permutation_child] at degree
  have shot := level_actual_return_shot_iso iso (levelNumericInputReturn parentSize mu chi parentReturn)
    (levelNumericChildVertex parentSize mu chi parentReturn child)
  change levelActualReturnShot ((levelCanonicalChildGraphLabels parentSize mu chi parentReturn labels).forward graph).val
    ((levelNumericInputReturn parentSize mu chi parentReturn).map palette.forward)
    (palette.forward (levelNumericChildVertex parentSize mu chi parentReturn child)) = _ at shot
  rw [level_canonical_child_permutation_return, level_canonical_child_permutation_child] at shot
  apply Prod.ext
  · apply Fin.ext
    exact degree
  · exact shot

theorem level_canonical_child_graph_return_push (parentSize mu chi : Nat) (parentReturn : Bool)
    (labels : LabelIso (Fin chi) (Fin chi)) (graph : LevelCanonicalChildWordGraph parentSize mu chi parentReturn) :
    levelActualReturnInDegree (levelNumericInputListing parentSize mu chi parentReturn)
      ((levelCanonicalChildGraphLabels parentSize mu chi parentReturn labels).forward graph).val
      (levelNumericInputReturn parentSize mu chi parentReturn) =
        levelActualReturnInDegree (levelNumericInputListing parentSize mu chi parentReturn) graph.val
          (levelNumericInputReturn parentSize mu chi parentReturn) :=
  level_marked_graph_relabel_return_key (levelNumericInputListing parentSize mu chi parentReturn)
    (levelNumericInputListing parentSize mu chi parentReturn) (levelCanonicalChildPermutation parentSize mu chi parentReturn labels)
    (levelNumericInputEntry parentSize mu chi parentReturn) (levelNumericInputEntry parentSize mu chi parentReturn)
    (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
    (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
    (levelNumericInputReturn parentSize mu chi parentReturn) (levelNumericInputReturn parentSize mu chi parentReturn)
    (level_canonical_child_permutation_entry parentSize mu chi parentReturn labels)
    (level_canonical_child_permutation_seeds parentSize mu chi parentReturn labels)
    (level_canonical_child_permutation_return parentSize mu chi parentReturn labels) graph

end ReducibleFlow.Formal

