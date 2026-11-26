module
public import SelfcoreLiteralWholeLastSourceRecovery

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreLiteralContextualLastInput :
    (front : List SelfcoreLiteralMLevel) → (level : SelfcoreLiteralMLevel) →
    (suffix : List SelfcoreLiteralMLevel) →
    (state : SelfcoreNativeChainState (((front++[level])++suffix).length+1)) →
    SelfcoreLiteralNativePrefixCode (front++[level]) suffix state →
    SelfcoreNativeChainState (suffix.length+2)
  | [],_level,_suffix,state,_code => state
  | head::remaining,level,suffix,state,code =>
    selfcoreLiteralContextualLastInput remaining level suffix
      (selfcoreLiteralNativeChainAdvance head ((remaining++[level])++suffix) state code.fst) code.snd
termination_by structural front => front

noncomputable def selfcoreLiteralContextualLastChoice :
    (front : List SelfcoreLiteralMLevel) → (level : SelfcoreLiteralMLevel) →
    (suffix : List SelfcoreLiteralMLevel) →
    (state : SelfcoreNativeChainState (((front++[level])++suffix).length+1)) →
    (code : SelfcoreLiteralNativePrefixCode (front++[level]) suffix state) →
    selfcoreLiteralNativeChainChoice level suffix (selfcoreLiteralContextualLastInput front level suffix state code)
  | [],_level,_suffix,_state,code => code.fst
  | head::remaining,level,suffix,state,code =>
    selfcoreLiteralContextualLastChoice remaining level suffix
      (selfcoreLiteralNativeChainAdvance head ((remaining++[level])++suffix) state code.fst) code.snd
termination_by structural front => front

theorem selfcore_literal_contextual_prefix_actual_last_step_producer_exact
    (front : List SelfcoreLiteralMLevel) (level : SelfcoreLiteralMLevel) (suffix : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (((front++[level])++suffix).length+1))
    (code : SelfcoreLiteralNativePrefixCode (front++[level]) suffix state) :
    selfcoreLiteralNativePrefixProduce (front++[level]) suffix state code=
      selfcoreLiteralNativeChainAdvance level suffix
        (selfcoreLiteralContextualLastInput front level suffix state code)
        (selfcoreLiteralContextualLastChoice front level suffix state code) := by
  induction front with
  | nil => rfl
  | cons head remaining ih =>
    exact ih (selfcoreLiteralNativeChainAdvance head ((remaining++[level])++suffix) state code.fst) code.snd

theorem selfcore_literal_actual_contextual_step_source_frame_recovered
    (firstLevel secondLevel : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (firstState secondState : SelfcoreNativeChainState (remaining.length+2))
    (first : selfcoreLiteralNativeChainChoice firstLevel remaining firstState)
    (second : selfcoreLiteralNativeChainChoice secondLevel remaining secondState)
    (iso : SelfcoreNativeChainStateIso (selfcoreLiteralNativeChainAdvance firstLevel remaining firstState first)
      (selfcoreLiteralNativeChainAdvance secondLevel remaining secondState second)) :
    selfcoreLiteralMLevelFrame firstLevel=selfcoreLiteralMLevelFrame secondLevel := by
  have keys : selfcoreLiteralMLevelKey firstLevel=selfcoreLiteralMLevelKey secondLevel :=
    (selfcore_counted_M_cross_frame_WHOLE_primitive_arity_and_FULL_source_key (⟨0,by omega⟩ : Fin (firstLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩ (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega) (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega) (finListing (firstLevel.size+3)) firstState.vertices firstState.point firstLevel.graph firstState.returned (remaining.length+1) firstState.assignment (remaining.map selfcoreLiteralMLevelFrame) (selfcoreLiteralCrossFrameActualGuard firstLevel remaining firstState first) first.snd.val (⟨0,by omega⟩ : Fin (secondLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩ (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega) (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega) (finListing (secondLevel.size+3)) secondState.vertices secondState.point secondLevel.graph secondState.returned (remaining.length+1) secondState.assignment (remaining.map selfcoreLiteralMLevelFrame) (selfcoreLiteralCrossFrameActualGuard secondLevel remaining secondState second) second.snd.val iso.graph
      (by exact (congrArg iso.graph.forward (selfcore_literal_cross_frame_actual_FULL_header_encode firstLevel remaining firstState first)).trans (iso.root.trans (selfcore_literal_cross_frame_actual_FULL_header_encode secondLevel remaining secondState second).symm))
      iso.fresh firstState.mark secondState.mark
      (by exact (congrArg iso.graph.forward (selfcore_literal_cross_frame_actual_FULL_body_encode firstLevel remaining firstState first firstState.mark)).trans (iso.mark.trans (selfcore_literal_cross_frame_actual_FULL_body_encode secondLevel remaining secondState second secondState.mark).symm))).2
  exact congrArg (fun key : StandaloneValidHeaderFMMP2bMKey => (([key.1,key.2.1],key.2.2) : List Nat × Nat)) keys


theorem selfcore_literal_actual_distinct_suffix_step_source_frame_recovered
    (firstLevel secondLevel : SelfcoreLiteralMLevel) (firstRemaining secondRemaining : List SelfcoreLiteralMLevel)
    (schedule : firstRemaining.map selfcoreLiteralMLevelFrame=secondRemaining.map selfcoreLiteralMLevelFrame)
    (firstState : SelfcoreNativeChainState (firstRemaining.length+2))
    (secondState : SelfcoreNativeChainState (secondRemaining.length+2))
    (first : selfcoreLiteralNativeChainChoice firstLevel firstRemaining firstState)
    (second : selfcoreLiteralNativeChainChoice secondLevel secondRemaining secondState)
    (iso : SelfcoreNativeChainStateIso (selfcoreLiteralNativeChainAdvance firstLevel firstRemaining firstState first)
      (selfcoreNativeSeedRetag
        (selfcoreLiteralNativeChainAdvance secondLevel secondRemaining secondState second) (firstRemaining.length+1)
        (fun a => Fin.cast (congrArg (fun n => n+1)
          (selfcore_literal_equal_suffix_source_schedules_length firstRemaining secondRemaining schedule).symm)
          ((selfcoreLiteralNativeChainAdvance secondLevel secondRemaining secondState second).assignment a)))) :
    selfcoreLiteralMLevelFrame firstLevel=selfcoreLiteralMLevelFrame secondLevel := by
  have keys : selfcoreLiteralMLevelKey firstLevel=selfcoreLiteralMLevelKey secondLevel :=
    (selfcore_counted_M_cross_frame_WHOLE_primitive_arity_and_FULL_source_key (⟨0,by omega⟩ : Fin (firstLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩ (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega) (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega) (finListing (firstLevel.size+3)) firstState.vertices firstState.point firstLevel.graph firstState.returned (firstRemaining.length+1) firstState.assignment (firstRemaining.map selfcoreLiteralMLevelFrame) (selfcoreLiteralCrossFrameActualGuard firstLevel firstRemaining firstState first) first.snd.val (⟨0,by omega⟩ : Fin (secondLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩ (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega) (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega) (finListing (secondLevel.size+3)) secondState.vertices secondState.point secondLevel.graph secondState.returned (secondRemaining.length+1) secondState.assignment (secondRemaining.map selfcoreLiteralMLevelFrame) (selfcoreLiteralCrossFrameActualGuard secondLevel secondRemaining secondState second) second.snd.val iso.graph
      (by exact (congrArg iso.graph.forward (selfcore_literal_cross_frame_actual_FULL_header_encode firstLevel firstRemaining firstState first)).trans (iso.root.trans (selfcore_literal_cross_frame_actual_FULL_header_encode secondLevel secondRemaining secondState second).symm))
      iso.fresh firstState.mark secondState.mark
      (by exact (congrArg iso.graph.forward (selfcore_literal_cross_frame_actual_FULL_body_encode firstLevel firstRemaining firstState first firstState.mark)).trans (iso.mark.trans (selfcore_literal_cross_frame_actual_FULL_body_encode secondLevel secondRemaining secondState second secondState.mark).symm))).2
  exact congrArg (fun key : StandaloneValidHeaderFMMP2bMKey => (([key.1,key.2.1],key.2.2) : List Nat × Nat)) keys


theorem selfcore_literal_actual_distinct_suffix_recovered_source_schedule_extended
    (firstLevel secondLevel : SelfcoreLiteralMLevel) (firstRemaining secondRemaining : List SelfcoreLiteralMLevel)
    (schedule : firstRemaining.map selfcoreLiteralMLevelFrame=secondRemaining.map selfcoreLiteralMLevelFrame)
    (firstState : SelfcoreNativeChainState (firstRemaining.length+2))
    (secondState : SelfcoreNativeChainState (secondRemaining.length+2))
    (first : selfcoreLiteralNativeChainChoice firstLevel firstRemaining firstState)
    (second : selfcoreLiteralNativeChainChoice secondLevel secondRemaining secondState)
    (iso : SelfcoreNativeChainStateIso (selfcoreLiteralNativeChainAdvance firstLevel firstRemaining firstState first)
      (selfcoreNativeSeedRetag
        (selfcoreLiteralNativeChainAdvance secondLevel secondRemaining secondState second) (firstRemaining.length+1)
        (fun a => Fin.cast (congrArg (fun n => n+1)
          (selfcore_literal_equal_suffix_source_schedules_length firstRemaining secondRemaining schedule).symm)
          ((selfcoreLiteralNativeChainAdvance secondLevel secondRemaining secondState second).assignment a)))) :
    (firstLevel::firstRemaining).map selfcoreLiteralMLevelFrame=
      (secondLevel::secondRemaining).map selfcoreLiteralMLevelFrame := by
  have frames := selfcore_literal_actual_distinct_suffix_step_source_frame_recovered
    firstLevel secondLevel firstRemaining secondRemaining schedule firstState secondState first second iso
  simp only [List.map_cons]
  rw [frames,schedule]


section
variable (firstFront secondFront : List SelfcoreLiteralMLevel) (firstLevel secondLevel : SelfcoreLiteralMLevel)
  (suffix : List SelfcoreLiteralMLevel)
  (firstState : SelfcoreNativeChainState (((firstFront++[firstLevel])++suffix).length+1))
  (secondState : SelfcoreNativeChainState (((secondFront++[secondLevel])++suffix).length+1))
  (first : SelfcoreLiteralNativePrefixCode (firstFront++[firstLevel]) suffix firstState)
  (second : SelfcoreLiteralNativePrefixCode (secondFront++[secondLevel]) suffix secondState)
  (iso : SelfcoreNativeChainStateIso
    (selfcoreLiteralNativePrefixProduce (firstFront++[firstLevel]) suffix firstState first)
    (selfcoreLiteralNativePrefixProduce (secondFront++[secondLevel]) suffix secondState second))

noncomputable def selfcoreLiteralContextualLastNextTaggedIso :
    SelfcoreNativeChainStateIso
      (selfcoreLiteralNativeChainAdvance firstLevel suffix
        (selfcoreLiteralContextualLastInput firstFront firstLevel suffix firstState first)
        (selfcoreLiteralContextualLastChoice firstFront firstLevel suffix firstState first))
      (selfcoreLiteralNativeChainAdvance secondLevel suffix
        (selfcoreLiteralContextualLastInput secondFront secondLevel suffix secondState second)
        (selfcoreLiteralContextualLastChoice secondFront secondLevel suffix secondState second)) :=
  selfcoreNativeChainTaggedIsoStateCast
    (selfcore_literal_contextual_prefix_actual_last_step_producer_exact firstFront firstLevel suffix firstState first)
    (selfcore_literal_contextual_prefix_actual_last_step_producer_exact secondFront secondLevel suffix secondState second) iso

noncomputable def selfcoreLiteralContextualRecoveredLastChildTaggedIso :
    SelfcoreNativeChainStateIso
      (selfcoreLiteralContextualLastInput firstFront firstLevel suffix firstState first)
      (selfcoreLiteralContextualLastInput secondFront secondLevel suffix secondState second) :=
  selfcoreLiteralCrossFrameActualRecoveredChildTaggedIso firstLevel secondLevel suffix
    (selfcoreLiteralContextualLastInput firstFront firstLevel suffix firstState first)
    (selfcoreLiteralContextualLastInput secondFront secondLevel suffix secondState second)
    (selfcoreLiteralContextualLastChoice firstFront firstLevel suffix firstState first)
    (selfcoreLiteralContextualLastChoice secondFront secondLevel suffix secondState second)
    (selfcoreLiteralContextualLastNextTaggedIso firstFront secondFront firstLevel secondLevel suffix firstState secondState first second iso)

include firstFront secondFront suffix firstState secondState first second iso in
theorem selfcore_literal_contextual_prefix_last_source_frame_recovered :
    selfcoreLiteralMLevelFrame firstLevel=selfcoreLiteralMLevelFrame secondLevel :=
  selfcore_literal_actual_contextual_step_source_frame_recovered firstLevel secondLevel suffix
    (selfcoreLiteralContextualLastInput firstFront firstLevel suffix firstState first)
    (selfcoreLiteralContextualLastInput secondFront secondLevel suffix secondState second)
    (selfcoreLiteralContextualLastChoice firstFront firstLevel suffix firstState first)
    (selfcoreLiteralContextualLastChoice secondFront secondLevel suffix secondState second)
    (selfcoreLiteralContextualLastNextTaggedIso firstFront secondFront firstLevel secondLevel suffix firstState secondState first second iso)

end
end ReducibleFlow.Formal

