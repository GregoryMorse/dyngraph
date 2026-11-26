module
public import SelfcoreLiteralReversePhysicalPairTransport

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_literal_contextual_WHOLE_initial_physical_iso_exists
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
    ∃ recovered : SelfcoreNativeChainMinimumIso firstState secondState,
      ∀ (a : firstState.carrier) (b : secondState.carrier),
        iso.graph.forward (some (selfcoreLiteralNativePrefixOriginalEmbedding firstFront firstSuffix firstState first a))=
          some (selfcoreLiteralNativePrefixOriginalEmbedding secondFront secondSuffix secondState second b) ↔
        recovered.graph.forward (some a)=some b := by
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
      exact ⟨selfcoreNativeChainMinimumIsoOfSuffixRetag firstSuffix secondSuffix schedule firstState secondState iso,fun _ _ => Iff.rfl⟩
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
      rcases recovered with ⟨recovered,pairs⟩
      refine ⟨selfcoreNativeChainMinimumIsoUncast
        (congrArg (fun roster : List SelfcoreLiteralMLevel => roster.length+1)
          (List.append_assoc firstEarlier [firstLevel] firstSuffix))
        (congrArg (fun roster : List SelfcoreLiteralMLevel => roster.length+1)
          (List.append_assoc secondEarlier [secondLevel] secondSuffix)) firstState secondState recovered,?_⟩
      intro a b
      have peel := selfcore_literal_contextual_reverse_peel_ALL_original_physical_pairs
        firstEarlier secondEarlier firstLevel secondLevel firstSuffix secondSuffix schedule firstState secondState first second iso a b
      have previous := pairs
        ((selfcoreNativeChainPartsCastBodyLabels
          (congrArg (fun roster : List SelfcoreLiteralMLevel => roster.length+1)
            (List.append_assoc firstEarlier [firstLevel] firstSuffix)) firstState).forward a)
        ((selfcoreNativeChainPartsCastBodyLabels
          (congrArg (fun roster : List SelfcoreLiteralMLevel => roster.length+1)
            (List.append_assoc secondEarlier [secondLevel] secondSuffix)) secondState).forward b)
      have uncast := selfcore_native_minimum_iso_uncast_ALL_physical_pairs
        (congrArg (fun roster : List SelfcoreLiteralMLevel => roster.length+1)
          (List.append_assoc firstEarlier [firstLevel] firstSuffix))
        (congrArg (fun roster : List SelfcoreLiteralMLevel => roster.length+1)
          (List.append_assoc secondEarlier [secondLevel] secondSuffix)) firstState secondState recovered a b
      exact peel.trans (previous.trans uncast.symm)

noncomputable def selfcoreLiteralContextualWholeRecoveredPhysicalIso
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
    {recovered : SelfcoreNativeChainMinimumIso firstState secondState //
      ∀ (a : firstState.carrier) (b : secondState.carrier),
        iso.graph.forward (some (selfcoreLiteralNativePrefixOriginalEmbedding firstFront firstSuffix firstState first a))=
          some (selfcoreLiteralNativePrefixOriginalEmbedding secondFront secondSuffix secondState second b) ↔
        recovered.graph.forward (some a)=some b} :=
  ⟨Classical.choose (selfcore_literal_contextual_WHOLE_initial_physical_iso_exists firstFront secondFront firstSuffix secondSuffix schedule firstState secondState first second firstFlat secondFlat firstFat secondFat iso),
    Classical.choose_spec (selfcore_literal_contextual_WHOLE_initial_physical_iso_exists firstFront secondFront firstSuffix secondSuffix schedule firstState secondState first second firstFlat secondFlat firstFat secondFat iso)⟩

section
variable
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
      (selfcoreLiteralNativePrefixProduce secondFront secondSuffix secondState second)))

theorem selfcore_literal_contextual_WHOLE_recovered_initial_ALL_forward_embeddings (a : firstState.carrier) :
    let recovered := selfcoreLiteralContextualWholeRecoveredPhysicalIso firstFront secondFront firstSuffix secondSuffix schedule firstState secondState first second firstFlat secondFlat firstFat secondFat iso
    iso.graph.forward (some (selfcoreLiteralNativePrefixOriginalEmbedding firstFront firstSuffix firstState first a))=
      some (selfcoreLiteralNativePrefixOriginalEmbedding secondFront secondSuffix secondState second
        ((selfcoreReturnIsoWholeBodyLabels recovered.val.graph recovered.val.fresh).forward a)) := by
  let recovered := selfcoreLiteralContextualWholeRecoveredPhysicalIso firstFront secondFront firstSuffix secondSuffix schedule firstState secondState first second firstFlat secondFlat firstFat secondFat iso
  exact (recovered.property a ((selfcoreReturnIsoWholeBodyLabels recovered.val.graph recovered.val.fresh).forward a)).mpr
    (selfcore_return_iso_WHOLE_body_ALL_forward_coordinates recovered.val.graph recovered.val.fresh a)

theorem selfcore_literal_contextual_WHOLE_recovered_initial_ALL_backward_embeddings (b : secondState.carrier) :
    let recovered := selfcoreLiteralContextualWholeRecoveredPhysicalIso firstFront secondFront firstSuffix secondSuffix schedule firstState secondState first second firstFlat secondFlat firstFat secondFat iso
    iso.graph.backward (some (selfcoreLiteralNativePrefixOriginalEmbedding secondFront secondSuffix secondState second b))=
      some (selfcoreLiteralNativePrefixOriginalEmbedding firstFront firstSuffix firstState first
        ((selfcoreReturnIsoWholeBodyLabels recovered.val.graph recovered.val.fresh).backward b)) := by
  let recovered := selfcoreLiteralContextualWholeRecoveredPhysicalIso firstFront secondFront firstSuffix secondSuffix schedule firstState secondState first second firstFlat secondFlat firstFat secondFat iso
  let labels := selfcoreReturnIsoWholeBodyLabels recovered.val.graph recovered.val.fresh
  have forward := selfcore_literal_contextual_WHOLE_recovered_initial_ALL_forward_embeddings firstFront secondFront firstSuffix secondSuffix schedule firstState secondState first second firstFlat secondFlat firstFat secondFat iso (labels.backward b)
  have settled := forward.trans (congrArg
    (fun c : secondState.carrier => some (selfcoreLiteralNativePrefixOriginalEmbedding secondFront secondSuffix secondState second c))
    (labels.right_inverse b))
  exact (congrArg iso.graph.backward settled).symm.trans (iso.graph.left_inverse _)

include firstFlat secondFlat firstFat secondFat in
theorem selfcore_literal_contextual_WHOLE_recovered_initial_original_support_iff
    (x : Option (selfcoreLiteralNativePrefixProduce firstFront firstSuffix firstState first).carrier) :
    (∃ a : firstState.carrier,x=some (selfcoreLiteralNativePrefixOriginalEmbedding firstFront firstSuffix firstState first a)) ↔
    (∃ b : secondState.carrier,iso.graph.forward x=some
      (selfcoreLiteralNativePrefixOriginalEmbedding secondFront secondSuffix secondState second b)) := by
  let recovered := selfcoreLiteralContextualWholeRecoveredPhysicalIso firstFront secondFront firstSuffix secondSuffix schedule firstState secondState first second firstFlat secondFlat firstFat secondFat iso
  let labels := selfcoreReturnIsoWholeBodyLabels recovered.val.graph recovered.val.fresh
  constructor
  · rintro ⟨a,same⟩
    subst x
    exact ⟨labels.forward a,selfcore_literal_contextual_WHOLE_recovered_initial_ALL_forward_embeddings firstFront secondFront firstSuffix secondSuffix schedule firstState secondState first second firstFlat secondFlat firstFat secondFat iso a⟩
  · rintro ⟨b,same⟩
    refine ⟨labels.backward b,?_⟩
    exact (iso.graph.left_inverse x).symm.trans ((congrArg iso.graph.backward same).trans
      (selfcore_literal_contextual_WHOLE_recovered_initial_ALL_backward_embeddings firstFront secondFront firstSuffix secondSuffix schedule firstState secondState first second firstFlat secondFlat firstFat secondFat iso b))

end
end ReducibleFlow.Formal

