module
public import SelfcoreLiteralWholeOriginalEmbeddingBridge

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_literal_WHOLE_arbitrary_chain_initial_physical_iso_exists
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
    ∃ recovered : SelfcoreNativeChainMinimumIso firstState secondState,
      ∀ (a : firstState.carrier) (b : secondState.carrier),
        iso.graph.forward (some (selfcoreWholeChainOriginalEmbedding firstLevels firstState first a))=
          some (selfcoreWholeChainOriginalEmbedding secondLevels secondState second b) ↔
        recovered.graph.forward (some a)=some b := by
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
  have recovered := selfcore_literal_contextual_WHOLE_initial_physical_iso_exists firstLevels secondLevels [] [] rfl
    firstStart secondStart firstSplit.fst secondSplit.fst firstProps.1 secondProps.1 firstProps.2 secondProps.2 prefixIso
  rcases recovered with ⟨recovered,pairs⟩
  refine ⟨selfcoreNativeChainMinimumIsoUncast
    (congrArg (fun r : List SelfcoreLiteralMLevel => r.length+1) (List.append_nil firstLevels).symm)
    (congrArg (fun r : List SelfcoreLiteralMLevel => r.length+1) (List.append_nil secondLevels).symm)
    firstState secondState recovered,?_⟩
  intro a b
  let firstLabels := selfcoreNativeChainPartsCastBodyLabels
    (congrArg (fun r : List SelfcoreLiteralMLevel => r.length+1) (List.append_nil firstLevels).symm) firstState
  let secondLabels := selfcoreNativeChainPartsCastBodyLabels
    (congrArg (fun r : List SelfcoreLiteralMLevel => r.length+1) (List.append_nil secondLevels).symm) secondState
  have firstPair := (selfcore_literal_whole_roster_cast_ENTIRE_producer_and_original_embedding_exact
    firstLevels (firstLevels++[]) (List.append_nil firstLevels).symm firstState first a).symm.trans
    (selfcore_literal_WHOLE_prefix_suffix_ENTIRE_producer_and_original_embedding_exact
      firstLevels [] firstStart firstWhole (firstLabels.forward a))
  have secondPair := (selfcore_literal_whole_roster_cast_ENTIRE_producer_and_original_embedding_exact
    secondLevels (secondLevels++[]) (List.append_nil secondLevels).symm secondState second b).symm.trans
    (selfcore_literal_WHOLE_prefix_suffix_ENTIRE_producer_and_original_embedding_exact
      secondLevels [] secondStart secondWhole (secondLabels.forward b))
  have outer := selfcore_native_tagged_iso_state_cast_physical_pairs firstEq secondEq iso
    (selfcoreWholeChainOriginalEmbedding firstLevels firstState first a)
    (selfcoreWholeChainOriginalEmbedding secondLevels secondState second b)
    (selfcoreLiteralNativePrefixOriginalEmbedding firstLevels [] firstStart firstSplit.fst (firstLabels.forward a))
    (selfcoreLiteralNativePrefixOriginalEmbedding secondLevels [] secondStart secondSplit.fst (secondLabels.forward b))
    firstPair secondPair
  have middle := pairs (firstLabels.forward a) (secondLabels.forward b)
  have uncast := selfcore_native_minimum_iso_uncast_ALL_physical_pairs
    (congrArg (fun r : List SelfcoreLiteralMLevel => r.length+1) (List.append_nil firstLevels).symm)
    (congrArg (fun r : List SelfcoreLiteralMLevel => r.length+1) (List.append_nil secondLevels).symm)
    firstState secondState recovered a b
  exact outer.trans (middle.trans uncast.symm)

noncomputable def selfcoreLiteralWholeRecoveredOriginalPhysicalIso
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
    {recovered : SelfcoreNativeChainMinimumIso firstState secondState //
      ∀ (a : firstState.carrier) (b : secondState.carrier),
        iso.graph.forward (some (selfcoreWholeChainOriginalEmbedding firstLevels firstState first a))=
          some (selfcoreWholeChainOriginalEmbedding secondLevels secondState second b) ↔
        recovered.graph.forward (some a)=some b} :=
  ⟨Classical.choose (selfcore_literal_WHOLE_arbitrary_chain_initial_physical_iso_exists firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat iso),
    Classical.choose_spec (selfcore_literal_WHOLE_arbitrary_chain_initial_physical_iso_exists firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat iso)⟩

noncomputable def selfcoreLiteralWholeRecoveredOriginalTaggedPhysicalIso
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
    {recovered : SelfcoreNativeChainStateIso firstState
      (selfcoreNativeSeedRetag secondState (firstLevels.length+1)
        (fun a => Fin.cast (congrArg (fun n => n+1) (selfcore_literal_WHOLE_arbitrary_chain_depth_recovered firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat iso)).symm (secondState.assignment a))) //
      ∀ (a : firstState.carrier) (b : secondState.carrier),
        iso.graph.forward (some (selfcoreWholeChainOriginalEmbedding firstLevels firstState first a))=
          some (selfcoreWholeChainOriginalEmbedding secondLevels secondState second b) ↔
        recovered.graph.forward (some a)=some b} := by
  let recovered := selfcoreLiteralWholeRecoveredOriginalPhysicalIso firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat iso
  exact ⟨selfcoreNativeChainMinimumIsoToTagged (congrArg (fun n => n+1) (selfcore_literal_WHOLE_arbitrary_chain_depth_recovered firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat iso)) firstState secondState recovered.val,recovered.property⟩

section
variable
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
    (selfcoreLiteralNativeChainProduce secondLevels secondState second))

theorem selfcore_literal_WHOLE_recovered_original_ALL_forward_embeddings (a : firstState.carrier) :
    let recovered := selfcoreLiteralWholeRecoveredOriginalTaggedPhysicalIso firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat iso
    iso.graph.forward (some (selfcoreWholeChainOriginalEmbedding firstLevels firstState first a))=
      some (selfcoreWholeChainOriginalEmbedding secondLevels secondState second
        ((selfcoreReturnIsoWholeBodyLabels recovered.val.graph recovered.val.fresh).forward a)) := by
  let recovered := selfcoreLiteralWholeRecoveredOriginalTaggedPhysicalIso firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat iso
  exact (recovered.property a ((selfcoreReturnIsoWholeBodyLabels recovered.val.graph recovered.val.fresh).forward a)).mpr
    (selfcore_return_iso_WHOLE_body_ALL_forward_coordinates recovered.val.graph recovered.val.fresh a)

theorem selfcore_literal_WHOLE_recovered_original_ALL_backward_embeddings (b : secondState.carrier) :
    let recovered := selfcoreLiteralWholeRecoveredOriginalTaggedPhysicalIso firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat iso
    iso.graph.backward (some (selfcoreWholeChainOriginalEmbedding secondLevels secondState second b))=
      some (selfcoreWholeChainOriginalEmbedding firstLevels firstState first
        ((selfcoreReturnIsoWholeBodyLabels recovered.val.graph recovered.val.fresh).backward b)) := by
  let recovered := selfcoreLiteralWholeRecoveredOriginalTaggedPhysicalIso firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat iso
  let labels := selfcoreReturnIsoWholeBodyLabels recovered.val.graph recovered.val.fresh
  have forward := selfcore_literal_WHOLE_recovered_original_ALL_forward_embeddings firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat iso (labels.backward b)
  have settled := forward.trans (congrArg
    (fun c : secondState.carrier => some (selfcoreWholeChainOriginalEmbedding secondLevels secondState second c))
    (labels.right_inverse b))
  exact (congrArg iso.graph.backward settled).symm.trans (iso.graph.left_inverse _)

include firstFlat secondFlat firstFat secondFat in
theorem selfcore_literal_WHOLE_recovered_original_support_iff
    (x : Option (selfcoreLiteralNativeChainProduce firstLevels firstState first).carrier) :
    (∃ a : firstState.carrier,x=some (selfcoreWholeChainOriginalEmbedding firstLevels firstState first a)) ↔
    (∃ b : secondState.carrier,iso.graph.forward x=some
      (selfcoreWholeChainOriginalEmbedding secondLevels secondState second b)) := by
  let recovered := selfcoreLiteralWholeRecoveredOriginalTaggedPhysicalIso firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat iso
  let labels := selfcoreReturnIsoWholeBodyLabels recovered.val.graph recovered.val.fresh
  constructor
  · rintro ⟨a,same⟩
    subst x
    exact ⟨labels.forward a,selfcore_literal_WHOLE_recovered_original_ALL_forward_embeddings firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat iso a⟩
  · rintro ⟨b,same⟩
    refine ⟨labels.backward b,?_⟩
    exact (iso.graph.left_inverse x).symm.trans ((congrArg iso.graph.backward same).trans
      (selfcore_literal_WHOLE_recovered_original_ALL_backward_embeddings firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat iso b))

theorem selfcore_literal_WHOLE_recovered_original_ALL_decode_coordinates
    (v : (selfcoreLiteralNativeChainProduce firstLevels firstState first).carrier) :
    let recovered := selfcoreLiteralWholeRecoveredOriginalTaggedPhysicalIso firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat iso
    let outputLabels := selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh
    let initialLabels := selfcoreReturnIsoWholeBodyLabels recovered.val.graph recovered.val.fresh
    selfcoreWholeChainOriginalDecode secondLevels secondState second (outputLabels.forward v)=
      Option.map initialLabels.forward (selfcoreWholeChainOriginalDecode firstLevels firstState first v) := by
  let recovered := selfcoreLiteralWholeRecoveredOriginalTaggedPhysicalIso firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat iso
  let outputLabels := selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh
  let initialLabels := selfcoreReturnIsoWholeBodyLabels recovered.val.graph recovered.val.fresh
  have coordinates := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates iso.graph iso.fresh v
  cases seen : selfcoreWholeChainOriginalDecode firstLevels firstState first v with
  | some a =>
    have original := (selfcore_WHOLE_chain_original_decode_exact_inverse firstLevels firstState first v a).mp seen
    have moved := selfcore_literal_WHOLE_recovered_original_ALL_forward_embeddings firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat iso a
    have embedded : outputLabels.forward v=selfcoreWholeChainOriginalEmbedding secondLevels secondState second (initialLabels.forward a) :=
      Option.some.inj (coordinates.symm.trans ((congrArg iso.graph.forward (congrArg some original)).trans moved))
    exact (selfcore_WHOLE_chain_original_decode_exact_inverse secondLevels secondState second
      (outputLabels.forward v) (initialLabels.forward a)).mpr embedded
  | none =>
    cases other : selfcoreWholeChainOriginalDecode secondLevels secondState second (outputLabels.forward v) with
    | none => exact other
    | some b =>
      have embedded := (selfcore_WHOLE_chain_original_decode_exact_inverse secondLevels secondState second (outputLabels.forward v) b).mp other
      have moved := coordinates.trans (congrArg some embedded)
      have backward := selfcore_literal_WHOLE_recovered_original_ALL_backward_embeddings firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat iso b
      have original : v=selfcoreWholeChainOriginalEmbedding firstLevels firstState first (initialLabels.backward b) :=
        Option.some.inj ((iso.graph.left_inverse (some v)).symm.trans ((congrArg iso.graph.backward moved).trans backward))
      have old := (selfcore_WHOLE_chain_original_decode_exact_inverse firstLevels firstState first v (initialLabels.backward b)).mpr original
      have impossible : (none : Option firstState.carrier)=some (initialLabels.backward b) := seen.symm.trans old
      cases impossible

end
end ReducibleFlow.Formal

