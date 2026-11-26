module
public import SelfcoreLiteralRecoveredTerminalData

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

section
variable (firstLevel secondLevel : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (firstState secondState : SelfcoreNativeChainState (remaining.length+2))
  (first : selfcoreLiteralNativeChainChoice firstLevel remaining firstState)
  (second : selfcoreLiteralNativeChainChoice secondLevel remaining secondState)
  (iso : SelfcoreNativeChainStateIso
    (selfcoreLiteralNativeChainAdvance firstLevel remaining firstState first)
    (selfcoreLiteralNativeChainAdvance secondLevel remaining secondState second))

theorem selfcore_literal_recovered_child_ALL_forward_original_embeddings (a : firstState.carrier) :
    let child := selfcoreLiteralCrossFrameActualRecoveredChildTaggedIso firstLevel secondLevel remaining
      firstState secondState first second iso
    iso.graph.forward (some (selfcoreLiteralNativeChainOldEmbedding firstLevel remaining firstState first a))=
      some (selfcoreLiteralNativeChainOldEmbedding secondLevel remaining secondState second
        ((selfcoreReturnIsoWholeBodyLabels child.graph child.fresh).forward a)) := by
  let child := selfcoreLiteralCrossFrameActualRecoveredChildTaggedIso firstLevel secondLevel remaining
    firstState secondState first second iso
  have image := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates child.graph child.fresh a
  change some ((selfcoreLiteralCrossFrameActualBodyLabels firstLevel secondLevel remaining firstState secondState first second iso).forward a)=
    some ((selfcoreReturnIsoWholeBodyLabels child.graph child.fresh).forward a) at image
  have names := Option.some.inj image
  have coordinates := selfcore_literal_cross_frame_actual_ALL_old_embedded_body_coordinates
    firstLevel secondLevel remaining firstState secondState first second iso a
  rw [names] at coordinates
  exact coordinates

end

section
variable (firstLevel secondLevel : SelfcoreLiteralMLevel) (firstRemaining secondRemaining : List SelfcoreLiteralMLevel)
  (schedule : firstRemaining.map selfcoreLiteralMLevelFrame=secondRemaining.map selfcoreLiteralMLevelFrame)
  (firstState : SelfcoreNativeChainState (firstRemaining.length+2))
  (secondState : SelfcoreNativeChainState (secondRemaining.length+2))
  (first : selfcoreLiteralNativeChainChoice firstLevel firstRemaining firstState)
  (second : selfcoreLiteralNativeChainChoice secondLevel secondRemaining secondState)
  (iso : SelfcoreNativeChainStateIso (selfcoreLiteralNativeChainAdvance firstLevel firstRemaining firstState first)
    (selfcoreLiteralSuffixOutputRetag firstRemaining secondRemaining schedule
      (selfcoreLiteralNativeChainAdvance secondLevel secondRemaining secondState second)))

noncomputable def selfcoreLiteralDistinctSuffixRecoveredChildBodyLabels :=
  let child := selfcoreLiteralDistinctSuffixRecoveredChildTaggedIso firstLevel secondLevel firstRemaining secondRemaining
    schedule firstState secondState first second iso
  selfcoreReturnIsoWholeBodyLabels child.graph child.fresh

theorem selfcore_literal_distinct_suffix_recovered_child_ALL_forward_original_embeddings (a : firstState.carrier) :
    iso.graph.forward (some (selfcoreLiteralNativeChainOldEmbedding firstLevel firstRemaining firstState first a))=
      some (selfcoreLiteralNativeChainOldEmbedding secondLevel secondRemaining secondState second
        ((selfcoreLiteralDistinctSuffixRecoveredChildBodyLabels firstLevel secondLevel firstRemaining secondRemaining
          schedule firstState secondState first second iso).forward a)) := by
  let aligned := selfcoreLiteralSuffixStateRetag secondRemaining firstRemaining
    (selfcore_literal_equal_suffix_source_schedules_length secondRemaining firstRemaining schedule.symm) secondState
  let shifted := (selfcoreLiteralSuffixChoiceLabels secondLevel secondRemaining firstRemaining schedule.symm secondState).forward second
  let common := selfcoreLiteralDistinctSuffixCommonAdvanceTaggedIso firstLevel secondLevel firstRemaining secondRemaining
    schedule firstState secondState first second iso
  exact selfcore_literal_recovered_child_ALL_forward_original_embeddings firstLevel secondLevel firstRemaining
    firstState aligned first shifted common a

theorem selfcore_literal_distinct_suffix_recovered_child_ALL_backward_original_embeddings (b : secondState.carrier) :
    iso.graph.backward (some (selfcoreLiteralNativeChainOldEmbedding secondLevel secondRemaining secondState second b))=
      some (selfcoreLiteralNativeChainOldEmbedding firstLevel firstRemaining firstState first
        ((selfcoreLiteralDistinctSuffixRecoveredChildBodyLabels firstLevel secondLevel firstRemaining secondRemaining
          schedule firstState secondState first second iso).backward b)) := by
  let labels := selfcoreLiteralDistinctSuffixRecoveredChildBodyLabels firstLevel secondLevel firstRemaining secondRemaining
    schedule firstState secondState first second iso
  have forward := selfcore_literal_distinct_suffix_recovered_child_ALL_forward_original_embeddings
    firstLevel secondLevel firstRemaining secondRemaining schedule firstState secondState first second iso (labels.backward b)
  change iso.graph.forward (some (selfcoreLiteralNativeChainOldEmbedding firstLevel firstRemaining firstState first (labels.backward b)))=
    some (selfcoreLiteralNativeChainOldEmbedding secondLevel secondRemaining secondState second (labels.forward (labels.backward b))) at forward
  have settled := forward.trans (congrArg
    (fun c : secondState.carrier => some (selfcoreLiteralNativeChainOldEmbedding secondLevel secondRemaining secondState second c))
    (labels.right_inverse b))
  exact (congrArg iso.graph.backward settled).symm.trans (iso.graph.left_inverse _)

theorem selfcore_literal_distinct_suffix_recovered_child_WHOLE_original_support_iff
    (x : Option (selfcoreLiteralNativeChainAdvance firstLevel firstRemaining firstState first).carrier) :
    (∃ a : firstState.carrier,x=some (selfcoreLiteralNativeChainOldEmbedding firstLevel firstRemaining firstState first a)) ↔
    (∃ b : secondState.carrier,iso.graph.forward x=some
      (selfcoreLiteralNativeChainOldEmbedding secondLevel secondRemaining secondState second b)) := by
  let labels := selfcoreLiteralDistinctSuffixRecoveredChildBodyLabels firstLevel secondLevel firstRemaining secondRemaining
    schedule firstState secondState first second iso
  constructor
  · rintro ⟨a,same⟩
    subst x
    exact ⟨labels.forward a,selfcore_literal_distinct_suffix_recovered_child_ALL_forward_original_embeddings
      firstLevel secondLevel firstRemaining secondRemaining schedule firstState secondState first second iso a⟩
  · rintro ⟨b,same⟩
    refine ⟨labels.backward b,?_⟩
    exact (iso.graph.left_inverse x).symm.trans ((congrArg iso.graph.backward same).trans
      (selfcore_literal_distinct_suffix_recovered_child_ALL_backward_original_embeddings
        firstLevel secondLevel firstRemaining secondRemaining schedule firstState secondState first second iso b))

end
end ReducibleFlow.Formal

