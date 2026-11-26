module
public import SelfcoreLiteralWholeReverseChoiceTrace
public import SelfcoreCountedACrossFrameMatrixRecovery

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

section
variable (firstLevels secondLevels : List SelfcoreLiteralMLevel)
  (firstState : SelfcoreNativeChainState (firstLevels.length+1))
  (secondState : SelfcoreNativeChainState (secondLevels.length+1))
  (first : SelfcoreLiteralNativeChainCode firstLevels firstState)
  (second : SelfcoreLiteralNativeChainCode secondLevels secondState)
  (firstSize secondSize : Nat)
  (firstPrimitive : FlatMarkedWholeValidGraph (Fin (firstSize+2)) ⟨0,Nat.zero_lt_succ (firstSize+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ firstSize)⟩)
  (secondPrimitive : FlatMarkedWholeValidGraph (Fin (secondSize+2)) ⟨0,Nat.zero_lt_succ (secondSize+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ secondSize)⟩)


variable
  (firstMatrix : ExitLiftEdges (Fin (selectionSize (finListing (firstSize+2)).elements (fun q => firstPrimitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ firstSize)⟩ q)))
    {a : ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).carrier // ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).returned.graph.val (some a) none} (fun _ => True))
  (secondMatrix : ExitLiftEdges (Fin (selectionSize (finListing (secondSize+2)).elements (fun q => secondPrimitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ secondSize)⟩ q)))
    {a : ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).carrier // ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).returned.graph.val (some a) none} (fun _ => True))
  (iso : GraphIso (selfcoreLiteralNativeChainOuterGraph firstLevels firstState first firstSize firstPrimitive firstMatrix).val
    (selfcoreLiteralNativeChainOuterGraph secondLevels secondState second secondSize secondPrimitive secondMatrix).val)
  (roots : iso.forward (selfcoreNativeOneChildEntry (⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ firstSize)⟩ : Fin (firstSize+2)) ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).point ⟨0,Nat.zero_lt_succ (firstSize+1)⟩)=
    selfcoreNativeOneChildEntry (⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ secondSize)⟩ : Fin (secondSize+2)) ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).point ⟨0,Nat.zero_lt_succ (secondSize+1)⟩)
  (marked : iso.forward (.inr ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).mark)=.inr ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).mark)

include roots marked firstMatrix secondMatrix in
noncomputable def selfcoreLiteralOuterAWholeChildTaggedIso : SelfcoreNativeChainStateIso (selfcoreLiteralNativeChainProduce firstLevels firstState first) (selfcoreLiteralNativeChainProduce secondLevels secondState second) := by
  let graph := selfcoreCountedACrossFrameChildReturnGraphIso (⟨0,by omega⟩ : Fin (firstSize+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (secondSize+2)) ⟨1,by omega⟩
    (finListing (firstSize+2)) (finListing (secondSize+2))
    ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).vertices ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).vertices ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).point ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).point
    firstPrimitive secondPrimitive ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).returned ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).returned
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) firstMatrix secondMatrix iso roots ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).mark ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).mark marked
  have roles := selfcore_counted_A_cross_frame_FULL_child_return_fresh_entry_mark_coordinates (⟨0,by omega⟩ : Fin (firstSize+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (secondSize+2)) ⟨1,by omega⟩
    (finListing (firstSize+2)) (finListing (secondSize+2))
    ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).vertices ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).vertices ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).point ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).point
    firstPrimitive secondPrimitive ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).returned ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).returned
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) firstMatrix secondMatrix iso roots ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).mark ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).mark marked
  refine ⟨graph,roles.1,roles.2.1,roles.2.2,?_⟩
  intro a
  apply Fin.ext
  have firstBound := (((selfcoreLiteralNativeChainProduce firstLevels firstState first)).assignment a).isLt
  have secondBound := (((selfcoreLiteralNativeChainProduce secondLevels secondState second)).assignment ((selfcoreReturnIsoShooterLabels graph roles.1).forward a)).isLt
  omega

include roots marked firstMatrix secondMatrix in
noncomputable def selfcoreLiteralOuterAWholePrimitiveGraphIso : GraphIso firstPrimitive.val.val secondPrimitive.val.val :=
  selfcoreCountedACrossFramePrimitiveGraphIso (⟨0,by omega⟩ : Fin (firstSize+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (secondSize+2)) ⟨1,by omega⟩
    (finListing (firstSize+2)) (finListing (secondSize+2))
    ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).vertices ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).vertices ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).point ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).point
    firstPrimitive secondPrimitive ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).returned ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).returned
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) firstMatrix secondMatrix iso roots

include roots marked firstMatrix secondMatrix in
theorem selfcore_literal_outer_A_WHOLE_primitive_header_child_coordinates :
    (selfcoreLiteralOuterAWholePrimitiveGraphIso firstLevels secondLevels firstState secondState first second firstSize secondSize firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots).forward ⟨0,by omega⟩=⟨0,by omega⟩ ∧
    (selfcoreLiteralOuterAWholePrimitiveGraphIso firstLevels secondLevels firstState secondState first second firstSize secondSize firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots).forward ⟨1,by omega⟩=⟨1,by omega⟩ :=
  ⟨selfcore_counted_A_cross_frame_actual_primitive_header_coordinate (⟨0,by omega⟩ : Fin (firstSize+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (secondSize+2)) ⟨1,by omega⟩
    (finListing (firstSize+2)) (finListing (secondSize+2))
    ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).vertices ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).vertices ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).point ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).point
    firstPrimitive secondPrimitive ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).returned ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).returned
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) firstMatrix secondMatrix iso roots,
    selfcore_counted_A_cross_frame_actual_primitive_child_coordinate (⟨0,by omega⟩ : Fin (firstSize+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (secondSize+2)) ⟨1,by omega⟩
    (finListing (firstSize+2)) (finListing (secondSize+2))
    ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).vertices ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).vertices ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).point ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).point
    firstPrimitive secondPrimitive ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).returned ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).returned
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) firstMatrix secondMatrix iso roots ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).mark ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).mark marked⟩

include roots marked firstMatrix secondMatrix in
noncomputable def selfcoreLiteralOuterAWholeMatrixLabels :=
  selfcoreCountedACrossFrameMatrixLabels (⟨0,by omega⟩ : Fin (firstSize+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (secondSize+2)) ⟨1,by omega⟩
    (finListing (firstSize+2)) (finListing (secondSize+2))
    ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).vertices ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).vertices ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).point ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).point
    firstPrimitive secondPrimitive ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).returned ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).returned
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) firstMatrix secondMatrix iso roots ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).mark ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).mark marked

include roots marked firstMatrix secondMatrix in
theorem selfcore_literal_outer_A_WHOLE_ENTIRE_matrix_recovered :
    (selfcoreLiteralOuterAWholeMatrixLabels firstLevels secondLevels firstState secondState first second firstSize secondSize firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots marked).forward firstMatrix=secondMatrix :=
  selfcore_counted_A_cross_frame_ENTIRE_actual_raw_matrix_recovered (⟨0,by omega⟩ : Fin (firstSize+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (secondSize+2)) ⟨1,by omega⟩
    (finListing (firstSize+2)) (finListing (secondSize+2))
    ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).vertices ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).vertices ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).point ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).point
    firstPrimitive secondPrimitive ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).returned ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).returned
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) firstMatrix secondMatrix iso roots ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).mark ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).mark marked

include roots marked firstMatrix secondMatrix in
theorem selfcore_literal_outer_A_WHOLE_child_ALL_physical_coordinates (a : ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).carrier) :
    let child := selfcoreLiteralOuterAWholeChildTaggedIso firstLevels secondLevels firstState secondState first second firstSize secondSize firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots marked
    iso.forward (.inr a)=.inr ((selfcoreReturnIsoWholeBodyLabels child.graph child.fresh).forward a) := by
  let child := selfcoreLiteralOuterAWholeChildTaggedIso firstLevels secondLevels firstState secondState first second firstSize secondSize firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots marked
  have image := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates child.graph child.fresh a
  change some ((selfcoreCountedACrossFrameBodyLabels (⟨0,by omega⟩ : Fin (firstSize+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (secondSize+2)) ⟨1,by omega⟩
    (finListing (firstSize+2)) (finListing (secondSize+2))
    ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).vertices ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).vertices ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).point ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).point
    firstPrimitive secondPrimitive ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).returned ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).returned
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) firstMatrix secondMatrix iso roots ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).mark ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).mark marked).forward a)=
    some ((selfcoreReturnIsoWholeBodyLabels child.graph child.fresh).forward a) at image
  have names := Option.some.inj image
  exact (selfcore_counted_A_cross_frame_ALL_child_body_coordinates (⟨0,by omega⟩ : Fin (firstSize+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (secondSize+2)) ⟨1,by omega⟩
    (finListing (firstSize+2)) (finListing (secondSize+2))
    ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).vertices ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).vertices ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).point ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).point
    firstPrimitive secondPrimitive ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).returned ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).returned
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) firstMatrix secondMatrix iso roots ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).mark ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).mark marked a).trans (congrArg Sum.inr names)

variable
  (firstFlat : Acyclic (deleteVertex (fun a b => firstState.returned.graph.val (some a) (some b)) firstState.point))
  (secondFlat : Acyclic (deleteVertex (fun a b => secondState.returned.graph.val (some a) (some b)) secondState.point))
  (firstFat : ∃ a : firstState.carrier,a≠firstState.mark)
  (secondFat : ∃ a : secondState.carrier,a≠secondState.mark)

include roots marked firstMatrix secondMatrix firstFlat secondFlat firstFat secondFat in
theorem selfcore_literal_outer_A_COMPLETE_ALL_source_frames_recovered :
    firstLevels.map selfcoreLiteralMLevelFrame=secondLevels.map selfcoreLiteralMLevelFrame :=
  selfcore_literal_WHOLE_arbitrary_chain_ALL_source_frames_recovered firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat (selfcoreLiteralOuterAWholeChildTaggedIso firstLevels secondLevels firstState secondState first second firstSize secondSize firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots marked)

include roots marked firstMatrix secondMatrix firstFlat secondFlat firstFat secondFat in
theorem selfcore_literal_outer_A_COMPLETE_native_chain_depth_recovered : firstLevels.length=secondLevels.length :=
  selfcore_literal_WHOLE_arbitrary_chain_depth_recovered firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat (selfcoreLiteralOuterAWholeChildTaggedIso firstLevels secondLevels firstState secondState first second firstSize secondSize firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots marked)

include roots marked firstFlat secondFlat firstFat secondFat in
theorem selfcore_literal_outer_A_COMPLETE_ALL_primitive_choices_recovered :
    SelfcoreLiteralWholeNativeReverseChoiceTrace firstLevels secondLevels firstState secondState first second (selfcoreLiteralOuterAWholeChildTaggedIso firstLevels secondLevels firstState secondState first second firstSize secondSize firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots marked) :=
  selfcore_literal_WHOLE_arbitrary_chain_ALL_actual_primitive_choices_recovered firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat (selfcoreLiteralOuterAWholeChildTaggedIso firstLevels secondLevels firstState secondState first second firstSize secondSize firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots marked)

include roots marked firstFlat secondFlat firstFat secondFat in
theorem selfcore_literal_outer_A_COMPLETE_ALL_original_seed_physical_coordinates (a : firstState.carrier) :
    let recovered := selfcoreLiteralWholeRecoveredOriginalTaggedPhysicalIso firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat (selfcoreLiteralOuterAWholeChildTaggedIso firstLevels secondLevels firstState secondState first second firstSize secondSize firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots marked)
    iso.forward (.inr (selfcoreWholeChainOriginalEmbedding firstLevels firstState first a))=
      .inr (selfcoreWholeChainOriginalEmbedding secondLevels secondState second
        ((selfcoreReturnIsoWholeBodyLabels recovered.val.graph recovered.val.fresh).forward a)) := by
  let child := selfcoreLiteralOuterAWholeChildTaggedIso firstLevels secondLevels firstState secondState first second firstSize secondSize firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots marked
  have outer := selfcore_literal_outer_A_WHOLE_child_ALL_physical_coordinates firstLevels secondLevels firstState secondState first second firstSize secondSize firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots marked
    (selfcoreWholeChainOriginalEmbedding firstLevels firstState first a)
  have whole := selfcore_literal_WHOLE_recovered_original_ALL_forward_embeddings firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat (selfcoreLiteralOuterAWholeChildTaggedIso firstLevels secondLevels firstState secondState first second firstSize secondSize firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots marked) a
  have image := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates child.graph child.fresh
    (selfcoreWholeChainOriginalEmbedding firstLevels firstState first a)
  exact outer.trans (congrArg Sum.inr (Option.some.inj (image.symm.trans whole)))

include roots marked firstFlat secondFlat firstFat secondFat in
theorem selfcore_literal_outer_A_COMPLETE_ALL_original_seed_backward_coordinates (b : secondState.carrier) :
    let recovered := selfcoreLiteralWholeRecoveredOriginalTaggedPhysicalIso firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat (selfcoreLiteralOuterAWholeChildTaggedIso firstLevels secondLevels firstState secondState first second firstSize secondSize firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots marked)
    iso.backward (.inr (selfcoreWholeChainOriginalEmbedding secondLevels secondState second b))=
      .inr (selfcoreWholeChainOriginalEmbedding firstLevels firstState first
        ((selfcoreReturnIsoWholeBodyLabels recovered.val.graph recovered.val.fresh).backward b)) := by
  let recovered := selfcoreLiteralWholeRecoveredOriginalTaggedPhysicalIso firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat (selfcoreLiteralOuterAWholeChildTaggedIso firstLevels secondLevels firstState secondState first second firstSize secondSize firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots marked)
  let labels := selfcoreReturnIsoWholeBodyLabels recovered.val.graph recovered.val.fresh
  have forward := selfcore_literal_outer_A_COMPLETE_ALL_original_seed_physical_coordinates firstLevels secondLevels firstState secondState first second firstSize secondSize firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots marked firstFlat secondFlat firstFat secondFat (labels.backward b)
  have settled := forward.trans (congrArg
    (fun c : secondState.carrier => Sum.inr (selfcoreWholeChainOriginalEmbedding secondLevels secondState second c))
    (labels.right_inverse b))
  exact (congrArg iso.backward settled).symm.trans (iso.left_inverse _)

include roots marked firstFlat secondFlat firstFat secondFat in
theorem selfcore_literal_outer_A_COMPLETE_WHOLE_original_seed_support_iff
    (v : SelfcoreNativeOneChildCarrier (Fin (firstSize+2)) ⟨1,by omega⟩
      (selfcoreLiteralNativeChainProduce firstLevels firstState first).carrier) :
    (∃ a : firstState.carrier,v=.inr (selfcoreWholeChainOriginalEmbedding firstLevels firstState first a)) ↔
    (∃ b : secondState.carrier,iso.forward v=.inr (selfcoreWholeChainOriginalEmbedding secondLevels secondState second b)) := by
  let recovered := selfcoreLiteralWholeRecoveredOriginalTaggedPhysicalIso firstLevels secondLevels firstState secondState first second firstFlat secondFlat firstFat secondFat (selfcoreLiteralOuterAWholeChildTaggedIso firstLevels secondLevels firstState secondState first second firstSize secondSize firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots marked)
  let labels := selfcoreReturnIsoWholeBodyLabels recovered.val.graph recovered.val.fresh
  constructor
  · rintro ⟨a,same⟩
    subst v
    exact ⟨labels.forward a,selfcore_literal_outer_A_COMPLETE_ALL_original_seed_physical_coordinates firstLevels secondLevels firstState secondState first second firstSize secondSize firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots marked firstFlat secondFlat firstFat secondFat a⟩
  · rintro ⟨b,same⟩
    refine ⟨labels.backward b,?_⟩
    exact (iso.left_inverse v).symm.trans ((congrArg iso.backward same).trans
      (selfcore_literal_outer_A_COMPLETE_ALL_original_seed_backward_coordinates firstLevels secondLevels firstState secondState first second firstSize secondSize firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots marked firstFlat secondFlat firstFat secondFat b))

end
end ReducibleFlow.Formal

