module
public import SelfcoreLiteralPrefixOriginalEmbedding

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_native_tagged_iso_state_cast_physical_pairs
    {parts : Nat} {first second nextFirst nextSecond : SelfcoreNativeChainState parts}
    (firstEq : first=nextFirst) (secondEq : second=nextSecond)
    (iso : SelfcoreNativeChainStateIso first second)
    (a : first.carrier) (b : second.carrier) (nextA : nextFirst.carrier) (nextB : nextSecond.carrier)
    (firstPair : (⟨first,a⟩ : (state : SelfcoreNativeChainState parts) × state.carrier)=⟨nextFirst,nextA⟩)
    (secondPair : (⟨second,b⟩ : (state : SelfcoreNativeChainState parts) × state.carrier)=⟨nextSecond,nextB⟩) :
    iso.graph.forward (some a)=some b ↔
      (selfcoreNativeChainTaggedIsoStateCast firstEq secondEq iso).graph.forward (some nextA)=some nextB := by
  cases firstEq
  cases secondEq
  have pointsA : a=nextA := eq_of_heq (Sigma.mk.inj firstPair).2
  have pointsB : b=nextB := eq_of_heq (Sigma.mk.inj secondPair).2
  subst nextA
  subst nextB
  exact Iff.rfl

theorem selfcore_native_minimum_iso_uncast_ALL_physical_pairs
    {firstParts nextFirstParts secondParts nextSecondParts : Nat}
    (firstSizes : firstParts=nextFirstParts) (secondSizes : secondParts=nextSecondParts)
    (first : SelfcoreNativeChainState firstParts) (second : SelfcoreNativeChainState secondParts)
    (iso : SelfcoreNativeChainMinimumIso (selfcoreNativeChainPartsCast firstSizes first)
      (selfcoreNativeChainPartsCast secondSizes second)) (a : first.carrier) (b : second.carrier) :
    (selfcoreNativeChainMinimumIsoUncast firstSizes secondSizes first second iso).graph.forward (some a)=some b ↔
      iso.graph.forward (some ((selfcoreNativeChainPartsCastBodyLabels firstSizes first).forward a))=
        some ((selfcoreNativeChainPartsCastBodyLabels secondSizes second).forward b) := by
  cases firstSizes
  cases secondSizes
  exact Iff.rfl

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

theorem selfcore_literal_distinct_suffix_reverse_child_ALL_physical_pairs
    (a : firstState.carrier) (b : secondState.carrier) :
    let child := selfcoreLiteralDistinctSuffixRecoveredChildTaggedIso firstLevel secondLevel firstRemaining secondRemaining
      schedule firstState secondState first second iso
    iso.graph.forward (some (selfcoreLiteralNativeChainOldEmbedding firstLevel firstRemaining firstState first a))=
      some (selfcoreLiteralNativeChainOldEmbedding secondLevel secondRemaining secondState second b) ↔
        child.graph.forward (some a)=some b := by
  let child := selfcoreLiteralDistinctSuffixRecoveredChildTaggedIso firstLevel secondLevel firstRemaining secondRemaining
    schedule firstState secondState first second iso
  let labels := selfcoreLiteralDistinctSuffixRecoveredChildBodyLabels firstLevel secondLevel firstRemaining secondRemaining
    schedule firstState secondState first second iso
  have output := selfcore_literal_distinct_suffix_recovered_child_ALL_forward_original_embeddings
    firstLevel secondLevel firstRemaining secondRemaining schedule firstState secondState first second iso a
  have input := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates child.graph child.fresh a
  constructor
  · intro seen
    have points := congrArg Subtype.val (Option.some.inj (output.symm.trans seen))
    change Sum.inr (labels.forward a)=Sum.inr b at points
    exact input.trans (congrArg some (Sum.inr.inj points))
  · intro seen
    have points := Option.some.inj (input.symm.trans seen)
    exact output.trans (congrArg (fun v => some (selfcoreLiteralNativeChainOldEmbedding secondLevel secondRemaining secondState second v)) points)

end
section
variable (firstFront secondFront : List SelfcoreLiteralMLevel) (firstLevel secondLevel : SelfcoreLiteralMLevel)
  (firstSuffix secondSuffix : List SelfcoreLiteralMLevel)
  (schedule : firstSuffix.map selfcoreLiteralMLevelFrame=secondSuffix.map selfcoreLiteralMLevelFrame)
  (firstState : SelfcoreNativeChainState (((firstFront++[firstLevel])++firstSuffix).length+1))
  (secondState : SelfcoreNativeChainState (((secondFront++[secondLevel])++secondSuffix).length+1))
  (first : SelfcoreLiteralNativePrefixCode (firstFront++[firstLevel]) firstSuffix firstState)
  (second : SelfcoreLiteralNativePrefixCode (secondFront++[secondLevel]) secondSuffix secondState)
  (iso : SelfcoreNativeChainStateIso
    (selfcoreLiteralNativePrefixProduce (firstFront++[firstLevel]) firstSuffix firstState first)
    (selfcoreLiteralSuffixOutputRetag firstSuffix secondSuffix schedule
      (selfcoreLiteralNativePrefixProduce (secondFront++[secondLevel]) secondSuffix secondState second)))


theorem selfcore_literal_contextual_reverse_peel_ALL_original_physical_pairs
    (a : firstState.carrier) (b : secondState.carrier) :
    iso.graph.forward (some (selfcoreLiteralNativePrefixOriginalEmbedding (firstFront++[firstLevel]) firstSuffix firstState first a))=
      some (selfcoreLiteralNativePrefixOriginalEmbedding (secondFront++[secondLevel]) secondSuffix secondState second b) ↔
    (selfcoreLiteralContextualReverseEarlierPrefixTaggedIso firstFront secondFront firstLevel secondLevel
      firstSuffix secondSuffix schedule firstState secondState first second iso).graph.forward
      (some (selfcoreLiteralNativePrefixOriginalEmbedding firstFront (firstLevel::firstSuffix)
        (selfcoreLiteralPrefixAppendState firstFront [firstLevel] firstSuffix firstState)
        ((selfcoreLiteralPrefixAppendLabels firstFront [firstLevel] firstSuffix firstState).forward first).fst
        ((selfcoreNativeChainPartsCastBodyLabels
          (congrArg (fun r : List SelfcoreLiteralMLevel => r.length+1) (List.append_assoc firstFront [firstLevel] firstSuffix)) firstState).forward a)))=
      some (selfcoreLiteralNativePrefixOriginalEmbedding secondFront (secondLevel::secondSuffix)
        (selfcoreLiteralPrefixAppendState secondFront [secondLevel] secondSuffix secondState)
        ((selfcoreLiteralPrefixAppendLabels secondFront [secondLevel] secondSuffix secondState).forward second).fst
        ((selfcoreNativeChainPartsCastBodyLabels
          (congrArg (fun r : List SelfcoreLiteralMLevel => r.length+1) (List.append_assoc secondFront [secondLevel] secondSuffix)) secondState).forward b)) := by
  let firstInput := selfcoreLiteralContextualLastInput firstFront firstLevel firstSuffix firstState first
  let secondInput := selfcoreLiteralContextualLastInput secondFront secondLevel secondSuffix secondState second
  let firstChoice := selfcoreLiteralContextualLastChoice firstFront firstLevel firstSuffix firstState first
  let secondChoice := selfcoreLiteralContextualLastChoice secondFront secondLevel secondSuffix secondState second
  let firstBefore := selfcoreLiteralContextualLastOriginalEmbedding firstFront firstLevel firstSuffix firstState first a
  let secondBefore := selfcoreLiteralContextualLastOriginalEmbedding secondFront secondLevel secondSuffix secondState second b
  let lastIso := selfcoreLiteralDistinctSuffixContextualLastNextTaggedIso firstFront secondFront firstLevel secondLevel
    firstSuffix secondSuffix schedule firstState secondState first second iso
  have firstEq := selfcore_literal_contextual_prefix_actual_last_step_producer_exact firstFront firstLevel firstSuffix firstState first
  have secondEq := congrArg (selfcoreLiteralSuffixOutputRetag firstSuffix secondSuffix schedule)
    (selfcore_literal_contextual_prefix_actual_last_step_producer_exact secondFront secondLevel secondSuffix secondState second)
  have firstPair := selfcore_literal_contextual_LAST_step_ENTIRE_producer_and_original_embedding_exact
    firstFront firstLevel firstSuffix firstState first a
  have secondPair := congrArg (fun point : (out : SelfcoreNativeChainState (secondSuffix.length+1)) × out.carrier =>
      (⟨selfcoreLiteralSuffixOutputRetag firstSuffix secondSuffix schedule point.fst,point.snd⟩ :
        (out : SelfcoreNativeChainState (firstSuffix.length+1)) × out.carrier))
    (selfcore_literal_contextual_LAST_step_ENTIRE_producer_and_original_embedding_exact
      secondFront secondLevel secondSuffix secondState second b)
  have outer := selfcore_native_tagged_iso_state_cast_physical_pairs firstEq secondEq iso
    (selfcoreLiteralNativePrefixOriginalEmbedding (firstFront++[firstLevel]) firstSuffix firstState first a)
    (selfcoreLiteralNativePrefixOriginalEmbedding (secondFront++[secondLevel]) secondSuffix secondState second b)
    (selfcoreLiteralNativeChainOldEmbedding firstLevel firstSuffix firstInput firstChoice firstBefore)
    (selfcoreLiteralNativeChainOldEmbedding secondLevel secondSuffix secondInput secondChoice secondBefore) firstPair secondPair
  have middle := selfcore_literal_distinct_suffix_reverse_child_ALL_physical_pairs firstLevel secondLevel firstSuffix secondSuffix schedule
    firstInput secondInput firstChoice secondChoice lastIso firstBefore secondBefore
  let child := selfcoreLiteralDistinctSuffixContextualRecoveredLastChildTaggedIso firstFront secondFront firstLevel secondLevel
    firstSuffix secondSuffix schedule firstState secondState first second iso
  let nextSchedule := selfcore_literal_distinct_suffix_contextual_recovered_source_schedule_extended firstFront secondFront firstLevel secondLevel
    firstSuffix secondSuffix schedule firstState secondState first second iso
  have firstInnerEq := selfcore_literal_prefix_append_LAST_input_exact firstFront firstLevel firstSuffix firstState first
  have secondInnerEq :
      selfcoreLiteralSuffixStateRetag secondSuffix firstSuffix
        (selfcore_literal_equal_suffix_source_schedules_length secondSuffix firstSuffix schedule.symm) secondInput=
      selfcoreLiteralSuffixOutputRetag (firstLevel::firstSuffix) (secondLevel::secondSuffix) nextSchedule
        (selfcoreLiteralNativePrefixProduce secondFront (secondLevel::secondSuffix)
          (selfcoreLiteralPrefixAppendState secondFront [secondLevel] secondSuffix secondState)
          ((selfcoreLiteralPrefixAppendLabels secondFront [secondLevel] secondSuffix secondState).forward second).fst) :=
    (congrArg (selfcoreLiteralSuffixStateRetag secondSuffix firstSuffix
      (selfcore_literal_equal_suffix_source_schedules_length secondSuffix firstSuffix schedule.symm))
      (selfcore_literal_prefix_append_LAST_input_exact secondFront secondLevel secondSuffix secondState second)).trans (by rfl)
  have firstInnerPair := congrArg (fun triple : (out : SelfcoreNativeChainState (firstSuffix.length+2)) ×
      (_choice : selfcoreLiteralNativeChainChoice firstLevel firstSuffix out) × out.carrier =>
        (⟨triple.fst,triple.snd.snd⟩ : (out : SelfcoreNativeChainState (firstSuffix.length+2)) × out.carrier))
    (selfcore_literal_prefix_append_LAST_input_choice_and_original_embedding_exact firstFront firstLevel firstSuffix firstState first a)
  have secondInnerPair := congrArg (fun triple : (out : SelfcoreNativeChainState (secondSuffix.length+2)) ×
      (_choice : selfcoreLiteralNativeChainChoice secondLevel secondSuffix out) × out.carrier =>
        (⟨selfcoreLiteralSuffixStateRetag secondSuffix firstSuffix
          (selfcore_literal_equal_suffix_source_schedules_length secondSuffix firstSuffix schedule.symm) triple.fst,triple.snd.snd⟩ :
          (out : SelfcoreNativeChainState (firstSuffix.length+2)) × out.carrier))
    (selfcore_literal_prefix_append_LAST_input_choice_and_original_embedding_exact secondFront secondLevel secondSuffix secondState second b)
  have inner := selfcore_native_tagged_iso_state_cast_physical_pairs firstInnerEq secondInnerEq child firstBefore secondBefore
    (selfcoreLiteralNativePrefixOriginalEmbedding firstFront (firstLevel::firstSuffix)
      (selfcoreLiteralPrefixAppendState firstFront [firstLevel] firstSuffix firstState)
      ((selfcoreLiteralPrefixAppendLabels firstFront [firstLevel] firstSuffix firstState).forward first).fst
      ((selfcoreNativeChainPartsCastBodyLabels
        (congrArg (fun r : List SelfcoreLiteralMLevel => r.length+1) (List.append_assoc firstFront [firstLevel] firstSuffix)) firstState).forward a))
    (selfcoreLiteralNativePrefixOriginalEmbedding secondFront (secondLevel::secondSuffix)
      (selfcoreLiteralPrefixAppendState secondFront [secondLevel] secondSuffix secondState)
      ((selfcoreLiteralPrefixAppendLabels secondFront [secondLevel] secondSuffix secondState).forward second).fst
      ((selfcoreNativeChainPartsCastBodyLabels
        (congrArg (fun r : List SelfcoreLiteralMLevel => r.length+1) (List.append_assoc secondFront [secondLevel] secondSuffix)) secondState).forward b))
    firstInnerPair secondInnerPair
  exact outer.trans (middle.trans inner)

end
end ReducibleFlow.Formal

