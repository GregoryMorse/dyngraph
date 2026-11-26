module
public import SelfcoreLiteralDistinctSuffixLevelChoiceRecovery

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

inductive SelfcoreLiteralContextualReverseChoiceTrace :
    (firstFront secondFront firstSuffix secondSuffix : List SelfcoreLiteralMLevel) →
    (schedule : firstSuffix.map selfcoreLiteralMLevelFrame=secondSuffix.map selfcoreLiteralMLevelFrame) →
    (firstState : SelfcoreNativeChainState ((firstFront++firstSuffix).length+1)) →
    (secondState : SelfcoreNativeChainState ((secondFront++secondSuffix).length+1)) →
    (first : SelfcoreLiteralNativePrefixCode firstFront firstSuffix firstState) →
    (second : SelfcoreLiteralNativePrefixCode secondFront secondSuffix secondState) →
    (iso : SelfcoreNativeChainStateIso
      (selfcoreLiteralNativePrefixProduce firstFront firstSuffix firstState first)
      (selfcoreLiteralSuffixOutputRetag firstSuffix secondSuffix schedule
        (selfcoreLiteralNativePrefixProduce secondFront secondSuffix secondState second))) → Prop where
  | terminal
    (firstSuffix secondSuffix : List SelfcoreLiteralMLevel)
    (schedule : firstSuffix.map selfcoreLiteralMLevelFrame=secondSuffix.map selfcoreLiteralMLevelFrame)
    (firstState : SelfcoreNativeChainState (([]++firstSuffix).length+1))
    (secondState : SelfcoreNativeChainState (([]++secondSuffix).length+1))
    (first : SelfcoreLiteralNativePrefixCode [] firstSuffix firstState)
    (second : SelfcoreLiteralNativePrefixCode [] secondSuffix secondState)
    (iso : SelfcoreNativeChainStateIso
      (selfcoreLiteralNativePrefixProduce [] firstSuffix firstState first)
      (selfcoreLiteralSuffixOutputRetag firstSuffix secondSuffix schedule
        (selfcoreLiteralNativePrefixProduce [] secondSuffix secondState second))) :
    SelfcoreLiteralContextualReverseChoiceTrace [] [] firstSuffix secondSuffix schedule firstState secondState first second iso
  | peel
    (firstFront secondFront : List SelfcoreLiteralMLevel) (firstLevel secondLevel : SelfcoreLiteralMLevel)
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
    (roles : (selfcoreLiteralDistinctSuffixActualLevelPrimitiveGraphIso firstLevel secondLevel firstSuffix secondSuffix schedule (selfcoreLiteralContextualLastInput firstFront firstLevel firstSuffix firstState first) (selfcoreLiteralContextualLastInput secondFront secondLevel secondSuffix secondState second) (selfcoreLiteralContextualLastChoice firstFront firstLevel firstSuffix firstState first) (selfcoreLiteralContextualLastChoice secondFront secondLevel secondSuffix secondState second) (selfcoreLiteralDistinctSuffixContextualLastNextTaggedIso firstFront secondFront firstLevel secondLevel firstSuffix secondSuffix schedule firstState secondState first second iso)).forward ⟨0,by omega⟩=⟨0,by omega⟩ ∧
      (selfcoreLiteralDistinctSuffixActualLevelPrimitiveGraphIso firstLevel secondLevel firstSuffix secondSuffix schedule (selfcoreLiteralContextualLastInput firstFront firstLevel firstSuffix firstState first) (selfcoreLiteralContextualLastInput secondFront secondLevel secondSuffix secondState second) (selfcoreLiteralContextualLastChoice firstFront firstLevel firstSuffix firstState first) (selfcoreLiteralContextualLastChoice secondFront secondLevel secondSuffix secondState second) (selfcoreLiteralDistinctSuffixContextualLastNextTaggedIso firstFront secondFront firstLevel secondLevel firstSuffix secondSuffix schedule firstState secondState first second iso)).forward ⟨1,by omega⟩=⟨1,by omega⟩ ∧
      (selfcoreLiteralDistinctSuffixActualLevelPrimitiveGraphIso firstLevel secondLevel firstSuffix secondSuffix schedule (selfcoreLiteralContextualLastInput firstFront firstLevel firstSuffix firstState first) (selfcoreLiteralContextualLastInput secondFront secondLevel secondSuffix secondState second) (selfcoreLiteralContextualLastChoice firstFront firstLevel firstSuffix firstState first) (selfcoreLiteralContextualLastChoice secondFront secondLevel secondSuffix secondState second) (selfcoreLiteralDistinctSuffixContextualLastNextTaggedIso firstFront secondFront firstLevel secondLevel firstSuffix secondSuffix schedule firstState secondState first second iso)).forward ⟨2,by omega⟩=⟨2,by omega⟩)
    (choiceExact : selfcoreLiteralDistinctSuffixRecoveredOriginalChoice firstLevel secondLevel firstSuffix secondSuffix schedule (selfcoreLiteralContextualLastInput firstFront firstLevel firstSuffix firstState first) (selfcoreLiteralContextualLastInput secondFront secondLevel secondSuffix secondState second) (selfcoreLiteralContextualLastChoice firstFront firstLevel firstSuffix firstState first) (selfcoreLiteralContextualLastChoice secondFront secondLevel secondSuffix secondState second) (selfcoreLiteralDistinctSuffixContextualLastNextTaggedIso firstFront secondFront firstLevel secondLevel firstSuffix secondSuffix schedule firstState secondState first second iso)=(selfcoreLiteralContextualLastChoice secondFront secondLevel secondSuffix secondState second))
    (previous : SelfcoreLiteralContextualReverseChoiceTrace firstFront secondFront (firstLevel::firstSuffix) (secondLevel::secondSuffix)
      (selfcore_literal_distinct_suffix_contextual_recovered_source_schedule_extended firstFront secondFront firstLevel secondLevel firstSuffix secondSuffix schedule firstState secondState first second iso)
      (selfcoreLiteralPrefixAppendState firstFront [firstLevel] firstSuffix firstState)
      (selfcoreLiteralPrefixAppendState secondFront [secondLevel] secondSuffix secondState)
      ((selfcoreLiteralPrefixAppendLabels firstFront [firstLevel] firstSuffix firstState).forward first).fst
      ((selfcoreLiteralPrefixAppendLabels secondFront [secondLevel] secondSuffix secondState).forward second).fst
      (selfcoreLiteralContextualReverseEarlierPrefixTaggedIso firstFront secondFront firstLevel secondLevel firstSuffix secondSuffix schedule firstState secondState first second iso)) :
    SelfcoreLiteralContextualReverseChoiceTrace (firstFront++[firstLevel]) (secondFront++[secondLevel]) firstSuffix secondSuffix schedule firstState secondState first second iso

theorem selfcore_literal_contextual_WHOLE_reverse_choice_trace
    (firstFront secondFront firstSuffix secondSuffix : List SelfcoreLiteralMLevel)
    (schedule : firstSuffix.map selfcoreLiteralMLevelFrame=secondSuffix.map selfcoreLiteralMLevelFrame)
    (firstState : SelfcoreNativeChainState ((firstFront++firstSuffix).length+1))
    (secondState : SelfcoreNativeChainState ((secondFront++secondSuffix).length+1))
    (first : SelfcoreLiteralNativePrefixCode firstFront firstSuffix firstState)
    (second : SelfcoreLiteralNativePrefixCode secondFront secondSuffix secondState)
    (firstFlat : Acyclic (deleteVertex (fun a b => firstState.returned.graph.val (some a) (some b)) firstState.point))
    (secondFlat : Acyclic (deleteVertex (fun a b => secondState.returned.graph.val (some a) (some b)) secondState.point))
    (firstFat : ∃ a : firstState.carrier,a≠firstState.mark)
    (secondFat : ∃ a : secondState.carrier,a≠secondState.mark)
    (iso : SelfcoreNativeChainStateIso
      (selfcoreLiteralNativePrefixProduce firstFront firstSuffix firstState first)
      (selfcoreLiteralSuffixOutputRetag firstSuffix secondSuffix schedule
        (selfcoreLiteralNativePrefixProduce secondFront secondSuffix secondState second))) :
    SelfcoreLiteralContextualReverseChoiceTrace firstFront secondFront firstSuffix secondSuffix schedule firstState secondState first second iso := by
  generalize sizeEq : firstFront.length=n
  induction n using Nat.strongRecOn generalizing firstFront secondFront firstSuffix secondSuffix with
  | ind n ih =>
    have boundary := selfcore_literal_distinct_suffix_contextual_terminal_boundary_recovered
      firstFront secondFront firstSuffix secondSuffix schedule firstState secondState first second
      firstFlat secondFlat firstFat secondFat iso
    by_cases empty : firstFront=[]
    · have secondEmpty := boundary.mp empty
      subst firstFront
      subst secondFront
      exact .terminal firstSuffix secondSuffix schedule firstState secondState first second iso
    · have secondNonempty : secondFront≠[] := fun secondEmpty => empty (boundary.mpr secondEmpty)
      obtain ⟨firstEarlier,firstLevel,firstSplit⟩ := selfcore_literal_nonempty_roster_last_split firstFront empty
      obtain ⟨secondEarlier,secondLevel,secondSplit⟩ := selfcore_literal_nonempty_roster_last_split secondFront secondNonempty
      subst firstFront
      subst secondFront
      have smaller : firstEarlier.length<n := by
        simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero] at sizeEq
        omega
      let nextFirst := selfcoreLiteralPrefixAppendState firstEarlier [firstLevel] firstSuffix firstState
      let nextSecond := selfcoreLiteralPrefixAppendState secondEarlier [secondLevel] secondSuffix secondState
      let firstCode := ((selfcoreLiteralPrefixAppendLabels firstEarlier [firstLevel] firstSuffix firstState).forward first).fst
      let secondCode := ((selfcoreLiteralPrefixAppendLabels secondEarlier [secondLevel] secondSuffix secondState).forward second).fst
      have firstProps := (selfcore_native_chain_parts_cast_actual_flat_and_fat
        (congrArg (fun roster : List SelfcoreLiteralMLevel => roster.length+1)
          (List.append_assoc firstEarlier [firstLevel] firstSuffix)) firstState).mp ⟨firstFlat,firstFat⟩
      have secondProps := (selfcore_native_chain_parts_cast_actual_flat_and_fat
        (congrArg (fun roster : List SelfcoreLiteralMLevel => roster.length+1)
          (List.append_assoc secondEarlier [secondLevel] secondSuffix)) secondState).mp ⟨secondFlat,secondFat⟩
      have nextSchedule := selfcore_literal_distinct_suffix_contextual_recovered_source_schedule_extended
        firstEarlier secondEarlier firstLevel secondLevel firstSuffix secondSuffix schedule firstState secondState first second iso
      let nextIso := selfcoreLiteralContextualReverseEarlierPrefixTaggedIso
        firstEarlier secondEarlier firstLevel secondLevel firstSuffix secondSuffix schedule firstState secondState first second iso
      have recovered := ih firstEarlier.length smaller firstEarlier secondEarlier
        (firstLevel::firstSuffix) (secondLevel::secondSuffix) nextSchedule nextFirst nextSecond firstCode secondCode
        firstProps.1 secondProps.1 firstProps.2 secondProps.2 nextIso rfl
      exact .peel firstEarlier secondEarlier firstLevel secondLevel firstSuffix secondSuffix schedule firstState secondState first second iso
        (selfcore_literal_distinct_suffix_actual_level_primitive_header_child_return_roles firstLevel secondLevel firstSuffix secondSuffix schedule (selfcoreLiteralContextualLastInput firstEarlier firstLevel firstSuffix firstState first) (selfcoreLiteralContextualLastInput secondEarlier secondLevel secondSuffix secondState second) (selfcoreLiteralContextualLastChoice firstEarlier firstLevel firstSuffix firstState first) (selfcoreLiteralContextualLastChoice secondEarlier secondLevel secondSuffix secondState second) (selfcoreLiteralDistinctSuffixContextualLastNextTaggedIso firstEarlier secondEarlier firstLevel secondLevel firstSuffix secondSuffix schedule firstState secondState first second iso))
        (selfcore_literal_distinct_suffix_ENTIRE_original_literal_choice_recovered firstLevel secondLevel firstSuffix secondSuffix schedule (selfcoreLiteralContextualLastInput firstEarlier firstLevel firstSuffix firstState first) (selfcoreLiteralContextualLastInput secondEarlier secondLevel secondSuffix secondState second) (selfcoreLiteralContextualLastChoice firstEarlier firstLevel firstSuffix firstState first) (selfcoreLiteralContextualLastChoice secondEarlier secondLevel secondSuffix secondState second) (selfcoreLiteralDistinctSuffixContextualLastNextTaggedIso firstEarlier secondEarlier firstLevel secondLevel firstSuffix secondSuffix schedule firstState secondState first second iso)) recovered

noncomputable def SelfcoreLiteralWholeNativeReverseChoiceTrace
    (firstLevels secondLevels : List SelfcoreLiteralMLevel)
    (firstState : SelfcoreNativeChainState (firstLevels.length+1))
    (secondState : SelfcoreNativeChainState (secondLevels.length+1))
    (first : SelfcoreLiteralNativeChainCode firstLevels firstState)
    (second : SelfcoreLiteralNativeChainCode secondLevels secondState)
    (iso : SelfcoreNativeChainStateIso
      (selfcoreLiteralNativeChainProduce firstLevels firstState first)
      (selfcoreLiteralNativeChainProduce secondLevels secondState second)) :
    Prop :=
  let firstStart := selfcoreNativeChainPartsCast
    (congrArg (fun r : List SelfcoreLiteralMLevel => r.length+1) (List.append_nil firstLevels).symm) firstState
  let secondStart := selfcoreNativeChainPartsCast
    (congrArg (fun r : List SelfcoreLiteralMLevel => r.length+1) (List.append_nil secondLevels).symm) secondState
  let firstWhole := (selfcoreLiteralWholeRosterCastLabels firstLevels (firstLevels++[])
    (List.append_nil firstLevels).symm firstState).forward first
  let secondWhole := (selfcoreLiteralWholeRosterCastLabels secondLevels (secondLevels++[])
    (List.append_nil secondLevels).symm secondState).forward second
  let firstSplit := (selfcoreLiteralNativeWholePrefixSuffixLabels firstLevels [] firstStart).forward firstWhole
  let secondSplit := (selfcoreLiteralNativeWholePrefixSuffixLabels secondLevels [] secondStart).forward secondWhole
  let firstEq : selfcoreLiteralNativeChainProduce firstLevels firstState first=
      selfcoreLiteralNativePrefixProduce firstLevels [] firstStart firstSplit.fst :=
    (selfcore_literal_whole_roster_cast_ENTIRE_producer_exact firstLevels (firstLevels++[])
      (List.append_nil firstLevels).symm firstState first).symm.trans
      (selfcore_literal_WHOLE_prefix_suffix_actual_producer_exact firstLevels [] firstStart firstWhole)
  let secondEq : selfcoreLiteralNativeChainProduce secondLevels secondState second=
      selfcoreLiteralSuffixOutputRetag [] [] rfl
        (selfcoreLiteralNativePrefixProduce secondLevels [] secondStart secondSplit.fst) :=
    (selfcore_literal_whole_roster_cast_ENTIRE_producer_exact secondLevels (secondLevels++[])
      (List.append_nil secondLevels).symm secondState second).symm.trans
      (selfcore_literal_WHOLE_prefix_suffix_actual_producer_exact secondLevels [] secondStart secondWhole)
  let prefixIso := selfcoreNativeChainTaggedIsoStateCast firstEq secondEq iso
  SelfcoreLiteralContextualReverseChoiceTrace firstLevels secondLevels [] [] rfl
    firstStart secondStart firstSplit.fst secondSplit.fst prefixIso

theorem selfcore_literal_WHOLE_arbitrary_chain_ALL_actual_primitive_choices_recovered
    (firstLevels secondLevels : List SelfcoreLiteralMLevel)
    (firstState : SelfcoreNativeChainState (firstLevels.length+1))
    (secondState : SelfcoreNativeChainState (secondLevels.length+1))
    (first : SelfcoreLiteralNativeChainCode firstLevels firstState)
    (second : SelfcoreLiteralNativeChainCode secondLevels secondState)
    (firstFlat : Acyclic (deleteVertex (fun a b => firstState.returned.graph.val (some a) (some b)) firstState.point))
    (secondFlat : Acyclic (deleteVertex (fun a b => secondState.returned.graph.val (some a) (some b)) secondState.point))
    (firstFat : ∃ a : firstState.carrier,a≠firstState.mark)
    (secondFat : ∃ a : secondState.carrier,a≠secondState.mark)
    (iso : SelfcoreNativeChainStateIso
      (selfcoreLiteralNativeChainProduce firstLevels firstState first)
      (selfcoreLiteralNativeChainProduce secondLevels secondState second)) :
    SelfcoreLiteralWholeNativeReverseChoiceTrace firstLevels secondLevels firstState secondState first second iso := by
  let firstStart := selfcoreNativeChainPartsCast
    (congrArg (fun r : List SelfcoreLiteralMLevel => r.length+1) (List.append_nil firstLevels).symm) firstState
  let secondStart := selfcoreNativeChainPartsCast
    (congrArg (fun r : List SelfcoreLiteralMLevel => r.length+1) (List.append_nil secondLevels).symm) secondState
  let firstWhole := (selfcoreLiteralWholeRosterCastLabels firstLevels (firstLevels++[])
    (List.append_nil firstLevels).symm firstState).forward first
  let secondWhole := (selfcoreLiteralWholeRosterCastLabels secondLevels (secondLevels++[])
    (List.append_nil secondLevels).symm secondState).forward second
  let firstSplit := (selfcoreLiteralNativeWholePrefixSuffixLabels firstLevels [] firstStart).forward firstWhole
  let secondSplit := (selfcoreLiteralNativeWholePrefixSuffixLabels secondLevels [] secondStart).forward secondWhole
  have firstEq : selfcoreLiteralNativeChainProduce firstLevels firstState first=
      selfcoreLiteralNativePrefixProduce firstLevels [] firstStart firstSplit.fst :=
    (selfcore_literal_whole_roster_cast_ENTIRE_producer_exact firstLevels (firstLevels++[])
      (List.append_nil firstLevels).symm firstState first).symm.trans
      (selfcore_literal_WHOLE_prefix_suffix_actual_producer_exact firstLevels [] firstStart firstWhole)
  have secondEq : selfcoreLiteralNativeChainProduce secondLevels secondState second=
      selfcoreLiteralSuffixOutputRetag [] [] rfl
        (selfcoreLiteralNativePrefixProduce secondLevels [] secondStart secondSplit.fst) :=
    (selfcore_literal_whole_roster_cast_ENTIRE_producer_exact secondLevels (secondLevels++[])
      (List.append_nil secondLevels).symm secondState second).symm.trans
      (selfcore_literal_WHOLE_prefix_suffix_actual_producer_exact secondLevels [] secondStart secondWhole)
  let prefixIso := selfcoreNativeChainTaggedIsoStateCast firstEq secondEq iso
  have firstProps := (selfcore_native_chain_parts_cast_actual_flat_and_fat
    (congrArg (fun r : List SelfcoreLiteralMLevel => r.length+1) (List.append_nil firstLevels).symm) firstState).mp ⟨firstFlat,firstFat⟩
  have secondProps := (selfcore_native_chain_parts_cast_actual_flat_and_fat
    (congrArg (fun r : List SelfcoreLiteralMLevel => r.length+1) (List.append_nil secondLevels).symm) secondState).mp ⟨secondFlat,secondFat⟩
  exact selfcore_literal_contextual_WHOLE_reverse_choice_trace firstLevels secondLevels [] [] rfl
    firstStart secondStart firstSplit.fst secondSplit.fst firstProps.1 secondProps.1 firstProps.2 secondProps.2 prefixIso

end ReducibleFlow.Formal

