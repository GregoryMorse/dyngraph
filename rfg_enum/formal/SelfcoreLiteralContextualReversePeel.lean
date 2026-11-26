module
public import SelfcoreLiteralPrefixAppendFactorization

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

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

noncomputable def selfcoreLiteralContextualReverseEarlierPrefixTaggedIso :
    SelfcoreNativeChainStateIso
      (selfcoreLiteralNativePrefixProduce firstFront (firstLevel::firstSuffix)
        (selfcoreLiteralPrefixAppendState firstFront [firstLevel] firstSuffix firstState)
        ((selfcoreLiteralPrefixAppendLabels firstFront [firstLevel] firstSuffix firstState).forward first).fst)
      (selfcoreLiteralSuffixOutputRetag (firstLevel::firstSuffix) (secondLevel::secondSuffix)
        (selfcore_literal_distinct_suffix_contextual_recovered_source_schedule_extended
          firstFront secondFront firstLevel secondLevel firstSuffix secondSuffix schedule firstState secondState first second iso)
        (selfcoreLiteralNativePrefixProduce secondFront (secondLevel::secondSuffix)
          (selfcoreLiteralPrefixAppendState secondFront [secondLevel] secondSuffix secondState)
          ((selfcoreLiteralPrefixAppendLabels secondFront [secondLevel] secondSuffix secondState).forward second).fst)) := by
  have firstEq := selfcore_literal_prefix_append_LAST_input_exact firstFront firstLevel firstSuffix firstState first
  have secondEq :
      selfcoreLiteralSuffixStateRetag secondSuffix firstSuffix
        (selfcore_literal_equal_suffix_source_schedules_length secondSuffix firstSuffix schedule.symm)
        (selfcoreLiteralContextualLastInput secondFront secondLevel secondSuffix secondState second)=
      selfcoreLiteralSuffixOutputRetag (firstLevel::firstSuffix) (secondLevel::secondSuffix)
        (selfcore_literal_distinct_suffix_contextual_recovered_source_schedule_extended
          firstFront secondFront firstLevel secondLevel firstSuffix secondSuffix schedule firstState secondState first second iso)
        (selfcoreLiteralNativePrefixProduce secondFront (secondLevel::secondSuffix)
          (selfcoreLiteralPrefixAppendState secondFront [secondLevel] secondSuffix secondState)
          ((selfcoreLiteralPrefixAppendLabels secondFront [secondLevel] secondSuffix secondState).forward second).fst) :=
    (congrArg (selfcoreLiteralSuffixStateRetag secondSuffix firstSuffix
      (selfcore_literal_equal_suffix_source_schedules_length secondSuffix firstSuffix schedule.symm))
      (selfcore_literal_prefix_append_LAST_input_exact secondFront secondLevel secondSuffix secondState second)).trans (by rfl)
  exact selfcoreNativeChainTaggedIsoStateCast firstEq secondEq
    (selfcoreLiteralDistinctSuffixContextualRecoveredLastChildTaggedIso firstFront secondFront firstLevel secondLevel
      firstSuffix secondSuffix schedule firstState secondState first second iso)

end
end ReducibleFlow.Formal

