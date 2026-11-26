module
public import SelfcoreLiteralPrefixTerminalBoundary

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreLiteralWholeRosterCastLabels
    (first second : List SelfcoreLiteralMLevel) (rosters : first=second)
    (state : SelfcoreNativeChainState (first.length+1)) :
    LabelIso (SelfcoreLiteralNativeChainCode first state)
      (SelfcoreLiteralNativeChainCode second
        (selfcoreNativeChainPartsCast (congrArg (fun r => r.length+1) rosters) state)) := by
  cases rosters
  exact ⟨id,id,fun _ => rfl,fun _ => rfl⟩

theorem selfcore_literal_whole_roster_cast_ENTIRE_producer_exact
    (first second : List SelfcoreLiteralMLevel) (rosters : first=second)
    (state : SelfcoreNativeChainState (first.length+1))
    (code : SelfcoreLiteralNativeChainCode first state) :
    selfcoreLiteralNativeChainProduce second
      (selfcoreNativeChainPartsCast (congrArg (fun r => r.length+1) rosters) state)
      ((selfcoreLiteralWholeRosterCastLabels first second rosters state).forward code)=
      selfcoreLiteralNativeChainProduce first state code := by
  cases rosters
  rfl

theorem selfcore_literal_nonempty_roster_last_split
    (levels : List SelfcoreLiteralMLevel) (nonempty : levels≠[]) :
    ∃ front level,levels=front++[level] := by
  induction levels with
  | nil => exact False.elim (nonempty rfl)
  | cons head remaining ih =>
    by_cases empty : remaining=[]
    · subst remaining
      exact ⟨[],head,rfl⟩
    · obtain ⟨front,level,same⟩ := ih empty
      exact ⟨head::front,level,congrArg (List.cons head) same⟩

theorem selfcore_literal_contextual_WHOLE_source_schedule_recovered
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
    (firstFront++firstSuffix).map selfcoreLiteralMLevelFrame=
      (secondFront++secondSuffix).map selfcoreLiteralMLevelFrame := by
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
      exact schedule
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
      have nextIso := selfcoreLiteralContextualReverseEarlierPrefixTaggedIso
        firstEarlier secondEarlier firstLevel secondLevel firstSuffix secondSuffix schedule firstState secondState first second iso
      have recovered := ih firstEarlier.length smaller firstEarlier secondEarlier
        (firstLevel::firstSuffix) (secondLevel::secondSuffix) nextSchedule nextFirst nextSecond firstCode secondCode
        firstProps.1 secondProps.1 firstProps.2 secondProps.2 nextIso rfl
      simpa only [List.append_assoc,List.singleton_append] using recovered

theorem selfcore_literal_WHOLE_arbitrary_chain_ALL_source_frames_recovered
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
    firstLevels.map selfcoreLiteralMLevelFrame=secondLevels.map selfcoreLiteralMLevelFrame := by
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
  have prefixIso := selfcoreNativeChainTaggedIsoStateCast firstEq secondEq iso
  have firstProps := (selfcore_native_chain_parts_cast_actual_flat_and_fat
    (congrArg (fun r : List SelfcoreLiteralMLevel => r.length+1) (List.append_nil firstLevels).symm) firstState).mp ⟨firstFlat,firstFat⟩
  have secondProps := (selfcore_native_chain_parts_cast_actual_flat_and_fat
    (congrArg (fun r : List SelfcoreLiteralMLevel => r.length+1) (List.append_nil secondLevels).symm) secondState).mp ⟨secondFlat,secondFat⟩
  have recovered := selfcore_literal_contextual_WHOLE_source_schedule_recovered firstLevels secondLevels [] [] rfl
    firstStart secondStart firstSplit.fst secondSplit.fst firstProps.1 secondProps.1 firstProps.2 secondProps.2 prefixIso
  simpa only [List.append_nil] using recovered

theorem selfcore_literal_WHOLE_arbitrary_chain_depth_recovered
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
    firstLevels.length=secondLevels.length := by
  have schedules := selfcore_literal_WHOLE_arbitrary_chain_ALL_source_frames_recovered firstLevels secondLevels
    firstState secondState first second firstFlat secondFlat firstFat secondFat iso
  simpa only [List.length_map] using congrArg List.length schedules

end ReducibleFlow.Formal

