module
public import SelfcoreLiteralNativePrefixFactorization

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

def selfcoreNativeChainTaggedIsoStateCast {parts : Nat}
    {first second nextFirst nextSecond : SelfcoreNativeChainState parts}
    (firstEq : first=nextFirst) (secondEq : second=nextSecond)
    (iso : SelfcoreNativeChainStateIso first second) : SelfcoreNativeChainStateIso nextFirst nextSecond := by
  cases firstEq
  cases secondEq
  exact iso

noncomputable def selfcoreLiteralNativeLastInput
    (front : List SelfcoreLiteralMLevel) (level : SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState ((front++[level]).length+1))
    (code : SelfcoreLiteralNativeChainCode (front++[level]) state) : SelfcoreNativeChainState 2 :=
  let split := (selfcoreLiteralNativeWholePrefixSuffixLabels front [level] state).forward code
  selfcoreLiteralNativePrefixProduce front [level] state split.fst

noncomputable def selfcoreLiteralNativeLastChoice
    (front : List SelfcoreLiteralMLevel) (level : SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState ((front++[level]).length+1))
    (code : SelfcoreLiteralNativeChainCode (front++[level]) state) :
    selfcoreLiteralNativeChainChoice level [] (selfcoreLiteralNativeLastInput front level state code) :=
  ((selfcoreLiteralNativeWholePrefixSuffixLabels front [level] state).forward code).snd.fst

theorem selfcore_literal_WHOLE_actual_last_step_producer_exact
    (front : List SelfcoreLiteralMLevel) (level : SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState ((front++[level]).length+1))
    (code : SelfcoreLiteralNativeChainCode (front++[level]) state) :
    selfcoreLiteralNativeChainProduce (front++[level]) state code=
      selfcoreLiteralNativeChainAdvance level [] (selfcoreLiteralNativeLastInput front level state code)
        (selfcoreLiteralNativeLastChoice front level state code) :=
  selfcore_literal_WHOLE_prefix_suffix_actual_producer_exact front [level] state code

section
variable (firstFront secondFront : List SelfcoreLiteralMLevel) (firstLevel secondLevel : SelfcoreLiteralMLevel)
  (firstState : SelfcoreNativeChainState ((firstFront++[firstLevel]).length+1))
  (secondState : SelfcoreNativeChainState ((secondFront++[secondLevel]).length+1))
  (first : SelfcoreLiteralNativeChainCode (firstFront++[firstLevel]) firstState)
  (second : SelfcoreLiteralNativeChainCode (secondFront++[secondLevel]) secondState)
  (iso : SelfcoreNativeChainStateIso
    (selfcoreLiteralNativeChainProduce (firstFront++[firstLevel]) firstState first)
    (selfcoreLiteralNativeChainProduce (secondFront++[secondLevel]) secondState second))

noncomputable def selfcoreLiteralNativeLastNextTaggedIso :
    SelfcoreNativeChainStateIso
      (selfcoreLiteralNativeChainAdvance firstLevel [] (selfcoreLiteralNativeLastInput firstFront firstLevel firstState first)
        (selfcoreLiteralNativeLastChoice firstFront firstLevel firstState first))
      (selfcoreLiteralNativeChainAdvance secondLevel [] (selfcoreLiteralNativeLastInput secondFront secondLevel secondState second)
        (selfcoreLiteralNativeLastChoice secondFront secondLevel secondState second)) :=
  selfcoreNativeChainTaggedIsoStateCast
    (selfcore_literal_WHOLE_actual_last_step_producer_exact firstFront firstLevel firstState first)
    (selfcore_literal_WHOLE_actual_last_step_producer_exact secondFront secondLevel secondState second) iso

noncomputable def selfcoreLiteralNativeRecoveredLastChildTaggedIso :
    SelfcoreNativeChainStateIso (selfcoreLiteralNativeLastInput firstFront firstLevel firstState first)
      (selfcoreLiteralNativeLastInput secondFront secondLevel secondState second) :=
  selfcoreLiteralCrossFrameActualRecoveredChildTaggedIso firstLevel secondLevel []
    (selfcoreLiteralNativeLastInput firstFront firstLevel firstState first)
    (selfcoreLiteralNativeLastInput secondFront secondLevel secondState second)
    (selfcoreLiteralNativeLastChoice firstFront firstLevel firstState first)
    (selfcoreLiteralNativeLastChoice secondFront secondLevel secondState second)
    (selfcoreLiteralNativeLastNextTaggedIso firstFront secondFront firstLevel secondLevel firstState secondState first second iso)

end

theorem selfcore_literal_actual_final_step_source_frame_recovered
    (firstLevel secondLevel : SelfcoreLiteralMLevel) (firstState secondState : SelfcoreNativeChainState 2)
    (first : selfcoreLiteralNativeChainChoice firstLevel [] firstState)
    (second : selfcoreLiteralNativeChainChoice secondLevel [] secondState)
    (iso : SelfcoreNativeChainStateIso (selfcoreLiteralNativeChainAdvance firstLevel [] firstState first)
      (selfcoreLiteralNativeChainAdvance secondLevel [] secondState second)) :
    selfcoreLiteralMLevelFrame firstLevel=selfcoreLiteralMLevelFrame secondLevel := by
  have keys : selfcoreLiteralMLevelKey firstLevel=selfcoreLiteralMLevelKey secondLevel :=
    (selfcore_counted_M_cross_frame_WHOLE_primitive_arity_and_FULL_source_key (⟨0,by omega⟩ : Fin (firstLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩ (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega) (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega) (finListing (firstLevel.size+3)) firstState.vertices firstState.point firstLevel.graph firstState.returned 1 firstState.assignment [] (selfcoreLiteralCrossFrameActualGuard firstLevel [] firstState first) first.snd.val (⟨0,by omega⟩ : Fin (secondLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩ (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega) (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega) (finListing (secondLevel.size+3)) secondState.vertices secondState.point secondLevel.graph secondState.returned 1 secondState.assignment [] (selfcoreLiteralCrossFrameActualGuard secondLevel [] secondState second) second.snd.val iso.graph
      (by exact (congrArg iso.graph.forward (selfcore_literal_cross_frame_actual_FULL_header_encode firstLevel [] firstState first)).trans (iso.root.trans (selfcore_literal_cross_frame_actual_FULL_header_encode secondLevel [] secondState second).symm))
      iso.fresh firstState.mark secondState.mark
      (by exact (congrArg iso.graph.forward (selfcore_literal_cross_frame_actual_FULL_body_encode firstLevel [] firstState first firstState.mark)).trans (iso.mark.trans (selfcore_literal_cross_frame_actual_FULL_body_encode secondLevel [] secondState second secondState.mark).symm))).2
  exact congrArg (fun key : StandaloneValidHeaderFMMP2bMKey => (([key.1,key.2.1],key.2.2) : List Nat × Nat)) keys

theorem selfcore_literal_WHOLE_arbitrary_chain_last_source_frame_recovered
    (firstFront secondFront : List SelfcoreLiteralMLevel) (firstLevel secondLevel : SelfcoreLiteralMLevel)
    (firstState : SelfcoreNativeChainState ((firstFront++[firstLevel]).length+1))
    (secondState : SelfcoreNativeChainState ((secondFront++[secondLevel]).length+1))
    (first : SelfcoreLiteralNativeChainCode (firstFront++[firstLevel]) firstState)
    (second : SelfcoreLiteralNativeChainCode (secondFront++[secondLevel]) secondState)
    (iso : SelfcoreNativeChainStateIso
      (selfcoreLiteralNativeChainProduce (firstFront++[firstLevel]) firstState first)
      (selfcoreLiteralNativeChainProduce (secondFront++[secondLevel]) secondState second)) :
    selfcoreLiteralMLevelFrame firstLevel=selfcoreLiteralMLevelFrame secondLevel :=
  selfcore_literal_actual_final_step_source_frame_recovered firstLevel secondLevel
    (selfcoreLiteralNativeLastInput firstFront firstLevel firstState first)
    (selfcoreLiteralNativeLastInput secondFront secondLevel secondState second)
    (selfcoreLiteralNativeLastChoice firstFront firstLevel firstState first)
    (selfcoreLiteralNativeLastChoice secondFront secondLevel secondState second)
    (selfcoreLiteralNativeLastNextTaggedIso firstFront secondFront firstLevel secondLevel firstState secondState first second iso)

end ReducibleFlow.Formal

