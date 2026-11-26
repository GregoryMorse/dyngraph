module
public import SelfcoreLiteralWholeOriginalPhysicalRecovery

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

noncomputable def selfcoreLiteralActualLevelPrimitiveGraphIso :
    GraphIso firstLevel.graph.val.val.val secondLevel.graph.val.val.val :=
  selfcoreCountedMCrossFramePrimitiveGraphIso (⟨0,by omega⟩ : Fin (firstLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩ (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega) (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega) (finListing (firstLevel.size+3)) firstState.vertices firstState.point firstLevel.graph firstState.returned (remaining.length+1) firstState.assignment (remaining.map selfcoreLiteralMLevelFrame) (selfcoreLiteralCrossFrameActualGuard firstLevel remaining firstState first) first.snd.val (⟨0,by omega⟩ : Fin (secondLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩ (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega) (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega) (finListing (secondLevel.size+3)) secondState.vertices secondState.point secondLevel.graph secondState.returned (remaining.length+1) secondState.assignment (remaining.map selfcoreLiteralMLevelFrame) (selfcoreLiteralCrossFrameActualGuard secondLevel remaining secondState second) second.snd.val iso.graph (by rw [selfcore_literal_cross_frame_actual_FULL_header_encode,selfcore_literal_cross_frame_actual_FULL_header_encode]; exact iso.root)

theorem selfcore_literal_actual_level_primitive_header_child_return_roles :
    (selfcoreLiteralActualLevelPrimitiveGraphIso firstLevel secondLevel remaining firstState secondState first second iso).forward ⟨0,by omega⟩=⟨0,by omega⟩ ∧
    (selfcoreLiteralActualLevelPrimitiveGraphIso firstLevel secondLevel remaining firstState secondState first second iso).forward ⟨1,by omega⟩=⟨1,by omega⟩ ∧
    (selfcoreLiteralActualLevelPrimitiveGraphIso firstLevel secondLevel remaining firstState secondState first second iso).forward ⟨2,by omega⟩=⟨2,by omega⟩ :=
  selfcore_counted_M_cross_frame_actual_header_child_return_roles (⟨0,by omega⟩ : Fin (firstLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩ (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega) (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega) (finListing (firstLevel.size+3)) firstState.vertices firstState.point firstLevel.graph firstState.returned (remaining.length+1) firstState.assignment (remaining.map selfcoreLiteralMLevelFrame) (selfcoreLiteralCrossFrameActualGuard firstLevel remaining firstState first) first.snd.val (⟨0,by omega⟩ : Fin (secondLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩ (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega) (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega) (finListing (secondLevel.size+3)) secondState.vertices secondState.point secondLevel.graph secondState.returned (remaining.length+1) secondState.assignment (remaining.map selfcoreLiteralMLevelFrame) (selfcoreLiteralCrossFrameActualGuard secondLevel remaining secondState second) second.snd.val iso.graph (by rw [selfcore_literal_cross_frame_actual_FULL_header_encode,selfcore_literal_cross_frame_actual_FULL_header_encode]; exact iso.root) iso.fresh firstState.mark secondState.mark (by rw [selfcore_literal_cross_frame_actual_FULL_body_encode,selfcore_literal_cross_frame_actual_FULL_body_encode]; exact iso.mark)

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

noncomputable def selfcoreLiteralDistinctSuffixActualLevelPrimitiveGraphIso :
    GraphIso firstLevel.graph.val.val.val secondLevel.graph.val.val.val :=
  selfcoreLiteralActualLevelPrimitiveGraphIso firstLevel secondLevel firstRemaining firstState
    (selfcoreLiteralSuffixStateRetag secondRemaining firstRemaining
      (selfcore_literal_equal_suffix_source_schedules_length secondRemaining firstRemaining schedule.symm) secondState)
    first ((selfcoreLiteralSuffixChoiceLabels secondLevel secondRemaining firstRemaining schedule.symm secondState).forward second)
    (selfcoreLiteralDistinctSuffixCommonAdvanceTaggedIso firstLevel secondLevel firstRemaining secondRemaining schedule firstState secondState first second iso)

noncomputable def selfcoreLiteralDistinctSuffixRecoveredOriginalChoice :
    selfcoreLiteralNativeChainChoice secondLevel secondRemaining secondState :=
  (selfcoreLiteralSuffixChoiceLabels secondLevel secondRemaining firstRemaining schedule.symm secondState).backward
    (selfcoreLiteralCrossFrameActualRecoveredChoice firstLevel secondLevel firstRemaining firstState
      (selfcoreLiteralSuffixStateRetag secondRemaining firstRemaining
        (selfcore_literal_equal_suffix_source_schedules_length secondRemaining firstRemaining schedule.symm) secondState)
      first ((selfcoreLiteralSuffixChoiceLabels secondLevel secondRemaining firstRemaining schedule.symm secondState).forward second)
      (selfcoreLiteralDistinctSuffixCommonAdvanceTaggedIso firstLevel secondLevel firstRemaining secondRemaining schedule firstState secondState first second iso))

theorem selfcore_literal_distinct_suffix_ENTIRE_original_literal_choice_recovered :
    selfcoreLiteralDistinctSuffixRecoveredOriginalChoice firstLevel secondLevel firstRemaining secondRemaining schedule
      firstState secondState first second iso=second := by
  let labels := selfcoreLiteralSuffixChoiceLabels secondLevel secondRemaining firstRemaining schedule.symm secondState
  have recovered := selfcore_literal_cross_frame_actual_ENTIRE_literal_choice_recovered firstLevel secondLevel firstRemaining firstState
    (selfcoreLiteralSuffixStateRetag secondRemaining firstRemaining
      (selfcore_literal_equal_suffix_source_schedules_length secondRemaining firstRemaining schedule.symm) secondState)
    first (labels.forward second)
    (selfcoreLiteralDistinctSuffixCommonAdvanceTaggedIso firstLevel secondLevel firstRemaining secondRemaining schedule firstState secondState first second iso)
  exact (congrArg labels.backward recovered).trans (labels.left_inverse second)

include firstRemaining secondRemaining schedule firstState secondState first second iso in
theorem selfcore_literal_distinct_suffix_actual_level_primitive_header_child_return_roles :
    (selfcoreLiteralDistinctSuffixActualLevelPrimitiveGraphIso firstLevel secondLevel firstRemaining secondRemaining schedule firstState secondState first second iso).forward ⟨0,by omega⟩=⟨0,by omega⟩ ∧
    (selfcoreLiteralDistinctSuffixActualLevelPrimitiveGraphIso firstLevel secondLevel firstRemaining secondRemaining schedule firstState secondState first second iso).forward ⟨1,by omega⟩=⟨1,by omega⟩ ∧
    (selfcoreLiteralDistinctSuffixActualLevelPrimitiveGraphIso firstLevel secondLevel firstRemaining secondRemaining schedule firstState secondState first second iso).forward ⟨2,by omega⟩=⟨2,by omega⟩ :=
  selfcore_literal_actual_level_primitive_header_child_return_roles firstLevel secondLevel firstRemaining firstState
    (selfcoreLiteralSuffixStateRetag secondRemaining firstRemaining
      (selfcore_literal_equal_suffix_source_schedules_length secondRemaining firstRemaining schedule.symm) secondState)
    first ((selfcoreLiteralSuffixChoiceLabels secondLevel secondRemaining firstRemaining schedule.symm secondState).forward second)
    (selfcoreLiteralDistinctSuffixCommonAdvanceTaggedIso firstLevel secondLevel firstRemaining secondRemaining schedule firstState secondState first second iso)

end
end ReducibleFlow.Formal

