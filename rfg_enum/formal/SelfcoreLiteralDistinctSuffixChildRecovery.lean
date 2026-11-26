module
public import SelfcoreLiteralContextualLastSourceRecovery

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreLiteralSuffixOutputRetag
    (first second : List SelfcoreLiteralMLevel)
    (schedule : first.map selfcoreLiteralMLevelFrame=second.map selfcoreLiteralMLevelFrame)
    (state : SelfcoreNativeChainState (second.length+1)) : SelfcoreNativeChainState (first.length+1) :=
  selfcoreNativeSeedRetag state (first.length+1)
    (fun a => Fin.cast (congrArg (fun n => n+1)
      (selfcore_literal_equal_suffix_source_schedules_length first second schedule).symm) (state.assignment a))

noncomputable def selfcoreLiteralDistinctSuffixAlignedOutputTaggedIso
    (level : SelfcoreLiteralMLevel) (first second : List SelfcoreLiteralMLevel)
    (schedule : first.map selfcoreLiteralMLevelFrame=second.map selfcoreLiteralMLevelFrame)
    (state : SelfcoreNativeChainState (second.length+2))
    (code : selfcoreLiteralNativeChainChoice level second state) :
    SelfcoreNativeChainStateIso
      (selfcoreLiteralSuffixOutputRetag first second schedule
        (selfcoreLiteralNativeChainAdvance level second state code))
      (selfcoreLiteralNativeChainAdvance level first
        (selfcoreLiteralSuffixStateRetag second first
          (selfcore_literal_equal_suffix_source_schedules_length second first schedule.symm) state)
        ((selfcoreLiteralSuffixChoiceLabels level second first schedule.symm state).forward code)) := by
  let old := selfcoreLiteralSuffixOutputRetag first second schedule
    (selfcoreLiteralNativeChainAdvance level second state code)
  let next := selfcoreLiteralSuffixStateRetag second first
    (selfcore_literal_equal_suffix_source_schedules_length second first schedule.symm) state
  let shifted := (selfcoreLiteralSuffixChoiceLabels level second first schedule.symm state).forward code
  let out := selfcoreLiteralNativeChainAdvance level first next shifted
  have graphs : old.returned.graph.val=out.returned.graph.val :=
    selfcore_literal_suffix_reindex_ENTIRE_actual_advance_graph level second first schedule.symm state code
  let graph : GraphIso old.returned.graph.val out.returned.graph.val :=
    ⟨id,id,fun _ => rfl,fun _ => rfl,fun a b => Iff.of_eq (congrFun (congrFun graphs a) b)⟩
  have fresh : graph.forward none=none := rfl
  refine ⟨graph,fresh,rfl,rfl,?_⟩
  intro a
  apply Fin.ext
  have coordinates := selfcore_return_iso_shooter_ALL_forward_physical_coordinates graph fresh a
  have values : a.val=((selfcoreReturnIsoShooterLabels graph fresh).forward a).val :=
    Option.some.inj coordinates
  exact (selfcore_literal_suffix_reindex_ALL_actual_next_minimum_values level second first schedule.symm state code a
    ((selfcoreReturnIsoShooterLabels graph fresh).forward a) values).symm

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

noncomputable def selfcoreLiteralDistinctSuffixCommonAdvanceTaggedIso :
    SelfcoreNativeChainStateIso (selfcoreLiteralNativeChainAdvance firstLevel firstRemaining firstState first)
      (selfcoreLiteralNativeChainAdvance secondLevel firstRemaining
        (selfcoreLiteralSuffixStateRetag secondRemaining firstRemaining
          (selfcore_literal_equal_suffix_source_schedules_length secondRemaining firstRemaining schedule.symm) secondState)
        ((selfcoreLiteralSuffixChoiceLabels secondLevel secondRemaining firstRemaining schedule.symm secondState).forward second)) :=
  iso.trans (selfcoreLiteralDistinctSuffixAlignedOutputTaggedIso secondLevel firstRemaining secondRemaining schedule secondState second)

noncomputable def selfcoreLiteralDistinctSuffixRecoveredChildTaggedIso :
    SelfcoreNativeChainStateIso firstState
      (selfcoreLiteralSuffixStateRetag secondRemaining firstRemaining
        (selfcore_literal_equal_suffix_source_schedules_length secondRemaining firstRemaining schedule.symm) secondState) :=
  selfcoreLiteralCrossFrameActualRecoveredChildTaggedIso firstLevel secondLevel firstRemaining firstState
    (selfcoreLiteralSuffixStateRetag secondRemaining firstRemaining
      (selfcore_literal_equal_suffix_source_schedules_length secondRemaining firstRemaining schedule.symm) secondState)
    first ((selfcoreLiteralSuffixChoiceLabels secondLevel secondRemaining firstRemaining schedule.symm secondState).forward second)
    (selfcoreLiteralDistinctSuffixCommonAdvanceTaggedIso firstLevel secondLevel firstRemaining secondRemaining schedule firstState secondState first second iso)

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

noncomputable def selfcoreLiteralDistinctSuffixContextualLastNextTaggedIso :
    SelfcoreNativeChainStateIso
      (selfcoreLiteralNativeChainAdvance firstLevel firstSuffix
        (selfcoreLiteralContextualLastInput firstFront firstLevel firstSuffix firstState first)
        (selfcoreLiteralContextualLastChoice firstFront firstLevel firstSuffix firstState first))
      (selfcoreLiteralSuffixOutputRetag firstSuffix secondSuffix schedule
        (selfcoreLiteralNativeChainAdvance secondLevel secondSuffix
          (selfcoreLiteralContextualLastInput secondFront secondLevel secondSuffix secondState second)
          (selfcoreLiteralContextualLastChoice secondFront secondLevel secondSuffix secondState second))) :=
  selfcoreNativeChainTaggedIsoStateCast
    (selfcore_literal_contextual_prefix_actual_last_step_producer_exact firstFront firstLevel firstSuffix firstState first)
    (congrArg (selfcoreLiteralSuffixOutputRetag firstSuffix secondSuffix schedule)
      (selfcore_literal_contextual_prefix_actual_last_step_producer_exact secondFront secondLevel secondSuffix secondState second)) iso

noncomputable def selfcoreLiteralDistinctSuffixContextualRecoveredLastChildTaggedIso :
    SelfcoreNativeChainStateIso
      (selfcoreLiteralContextualLastInput firstFront firstLevel firstSuffix firstState first)
      (selfcoreLiteralSuffixStateRetag secondSuffix firstSuffix
        (selfcore_literal_equal_suffix_source_schedules_length secondSuffix firstSuffix schedule.symm)
        (selfcoreLiteralContextualLastInput secondFront secondLevel secondSuffix secondState second)) :=
  selfcoreLiteralDistinctSuffixRecoveredChildTaggedIso firstLevel secondLevel firstSuffix secondSuffix schedule
    (selfcoreLiteralContextualLastInput firstFront firstLevel firstSuffix firstState first)
    (selfcoreLiteralContextualLastInput secondFront secondLevel secondSuffix secondState second)
    (selfcoreLiteralContextualLastChoice firstFront firstLevel firstSuffix firstState first)
    (selfcoreLiteralContextualLastChoice secondFront secondLevel secondSuffix secondState second)
    (selfcoreLiteralDistinctSuffixContextualLastNextTaggedIso firstFront secondFront firstLevel secondLevel
      firstSuffix secondSuffix schedule firstState secondState first second iso)

include firstFront secondFront firstState secondState first second iso in
theorem selfcore_literal_distinct_suffix_contextual_recovered_source_schedule_extended :
    (firstLevel::firstSuffix).map selfcoreLiteralMLevelFrame=
      (secondLevel::secondSuffix).map selfcoreLiteralMLevelFrame :=
  selfcore_literal_actual_distinct_suffix_recovered_source_schedule_extended firstLevel secondLevel firstSuffix secondSuffix schedule
    (selfcoreLiteralContextualLastInput firstFront firstLevel firstSuffix firstState first)
    (selfcoreLiteralContextualLastInput secondFront secondLevel secondSuffix secondState second)
    (selfcoreLiteralContextualLastChoice firstFront firstLevel firstSuffix firstState first)
    (selfcoreLiteralContextualLastChoice secondFront secondLevel secondSuffix secondState second)
    (selfcoreLiteralDistinctSuffixContextualLastNextTaggedIso firstFront secondFront firstLevel secondLevel
      firstSuffix secondSuffix schedule firstState secondState first second iso)

end
end ReducibleFlow.Formal

