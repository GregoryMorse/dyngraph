module
public import SelfcoreLiteralCrossFrameMinimumRecovery
public import SelfcoreCountedMCrossFrameChildReturnIso

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcoreLiteralCrossFrameActualGuard (level : SelfcoreLiteralMLevel)
    (remaining : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
    standaloneValidHeaderSelfcoreReverseGuard
      (([(selfcoreLiteralMLevelKey level).1,bitValue (levelActualReturnShot level.graph.val.val.val (some ⟨2,by omega⟩) ⟨1,by omega⟩)],
        (selfcoreLiteralMLevelKey level).2.2)::remaining.map selfcoreLiteralMLevelFrame)
      (selectionSize (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements
        (fun a => (state.assignment a).val<remaining.length+1))=true := by
  have coordinates := selfcore_primitive_M_source_key_exact_physical_shooter_target_coordinates
    (finListing (level.size+3)) level.graph.val.val.val ⟨1,by omega⟩ ⟨2,by omega⟩
  have shotKey := congrArg (fun key : StandaloneValidHeaderFMMP2bMKey => key.2.1) coordinates
  have guarded := choice.snd.property
  change standaloneValidHeaderSelfcoreReverseGuard
    (([(selfcoreLiteralMLevelKey level).1,(selfcoreLiteralMLevelKey level).2.1],(selfcoreLiteralMLevelKey level).2.2)::remaining.map selfcoreLiteralMLevelFrame) _=true at guarded
  change (selfcoreLiteralMLevelKey level).2.1=bitValue (levelActualReturnShot level.graph.val.val.val (some ⟨2,by omega⟩) ⟨1,by omega⟩) at shotKey
  rw [shotKey] at guarded
  exact guarded

theorem selfcore_literal_cross_frame_actual_FULL_body_encode (level : SelfcoreLiteralMLevel)
    (remaining : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) (a : state.carrier) :
    (selfcoreCountedMActualFullReturnGraphIso (⟨0,by omega⟩ : Fin (level.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
    (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega)
    (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega)
    (finListing (level.size+3)) state.vertices state.point level.graph state.returned
    (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame)
    (selfcoreLiteralCrossFrameActualGuard level remaining state choice) choice.snd.val).forward (.inr a)=
      some (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a) :=
  level_return_encode_survivor _ (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)

theorem selfcore_literal_cross_frame_actual_FULL_header_encode (level : SelfcoreLiteralMLevel)
    (remaining : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
    selfcoreCountedMReturnQuotientEntry (⟨0,by omega⟩ : Fin (level.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
    (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega)
    (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega)
    (finListing (level.size+3)) state.vertices state.point level.graph state.returned
    (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame)
    (selfcoreLiteralCrossFrameActualGuard level remaining state choice) choice.snd.val ⟨0,by omega⟩=
      some (selfcoreLiteralNativeChainAdvance level remaining state choice).point :=
  level_return_encode_survivor _ (selfcoreLiteralNativeChainAdvance level remaining state choice).point

section
variable (firstLevel secondLevel : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (firstState secondState : SelfcoreNativeChainState (remaining.length+2))
  (first : selfcoreLiteralNativeChainChoice firstLevel remaining firstState)
  (second : selfcoreLiteralNativeChainChoice secondLevel remaining secondState)
  (iso : SelfcoreNativeChainStateIso
    (selfcoreLiteralNativeChainAdvance firstLevel remaining firstState first)
    (selfcoreLiteralNativeChainAdvance secondLevel remaining secondState second))

noncomputable def selfcoreLiteralCrossFrameActualChildReturnIso :
    GraphIso firstState.returned.graph.val secondState.returned.graph.val :=
  selfcoreCountedMCrossFrameChildReturnGraphIso (⟨0,by omega⟩ : Fin (firstLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩
  (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
  (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega)
  (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega)
  (finListing (firstLevel.size+3)) firstState.vertices firstState.point firstLevel.graph firstState.returned
  (remaining.length+1) firstState.assignment (remaining.map selfcoreLiteralMLevelFrame)
  (selfcoreLiteralCrossFrameActualGuard firstLevel remaining firstState first) first.snd.val (⟨0,by omega⟩ : Fin (secondLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩
  (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
  (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega)
  (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega)
  (finListing (secondLevel.size+3)) secondState.vertices secondState.point secondLevel.graph secondState.returned
  (remaining.length+1) secondState.assignment (remaining.map selfcoreLiteralMLevelFrame)
  (selfcoreLiteralCrossFrameActualGuard secondLevel remaining secondState second) second.snd.val iso.graph
    (by rw [selfcore_literal_cross_frame_actual_FULL_header_encode,selfcore_literal_cross_frame_actual_FULL_header_encode]; exact iso.root) iso.fresh firstState.mark secondState.mark (by rw [selfcore_literal_cross_frame_actual_FULL_body_encode,selfcore_literal_cross_frame_actual_FULL_body_encode]; exact iso.mark)

theorem selfcore_literal_cross_frame_actual_child_fresh_root_mark_coordinates :
    (selfcoreLiteralCrossFrameActualChildReturnIso firstLevel secondLevel remaining firstState secondState first second iso).forward none=none ∧
    (selfcoreLiteralCrossFrameActualChildReturnIso firstLevel secondLevel remaining firstState secondState first second iso).forward (some firstState.point)=some secondState.point ∧
    (selfcoreLiteralCrossFrameActualChildReturnIso firstLevel secondLevel remaining firstState secondState first second iso).forward (some firstState.mark)=some secondState.mark :=
  selfcore_counted_M_cross_frame_FULL_child_return_fresh_entry_mark_coordinates (⟨0,by omega⟩ : Fin (firstLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩
  (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
  (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega)
  (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega)
  (finListing (firstLevel.size+3)) firstState.vertices firstState.point firstLevel.graph firstState.returned
  (remaining.length+1) firstState.assignment (remaining.map selfcoreLiteralMLevelFrame)
  (selfcoreLiteralCrossFrameActualGuard firstLevel remaining firstState first) first.snd.val (⟨0,by omega⟩ : Fin (secondLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩
  (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
  (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega)
  (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega)
  (finListing (secondLevel.size+3)) secondState.vertices secondState.point secondLevel.graph secondState.returned
  (remaining.length+1) secondState.assignment (remaining.map selfcoreLiteralMLevelFrame)
  (selfcoreLiteralCrossFrameActualGuard secondLevel remaining secondState second) second.snd.val iso.graph
    (by rw [selfcore_literal_cross_frame_actual_FULL_header_encode,selfcore_literal_cross_frame_actual_FULL_header_encode]; exact iso.root) iso.fresh firstState.mark secondState.mark (by rw [selfcore_literal_cross_frame_actual_FULL_body_encode,selfcore_literal_cross_frame_actual_FULL_body_encode]; exact iso.mark)

noncomputable def selfcoreLiteralCrossFrameActualBodyLabels :=
  selfcoreCountedMCrossFrameBodyLabels (⟨0,by omega⟩ : Fin (firstLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩
  (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
  (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega)
  (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega)
  (finListing (firstLevel.size+3)) firstState.vertices firstState.point firstLevel.graph firstState.returned
  (remaining.length+1) firstState.assignment (remaining.map selfcoreLiteralMLevelFrame)
  (selfcoreLiteralCrossFrameActualGuard firstLevel remaining firstState first) first.snd.val (⟨0,by omega⟩ : Fin (secondLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩
  (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
  (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega)
  (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega)
  (finListing (secondLevel.size+3)) secondState.vertices secondState.point secondLevel.graph secondState.returned
  (remaining.length+1) secondState.assignment (remaining.map selfcoreLiteralMLevelFrame)
  (selfcoreLiteralCrossFrameActualGuard secondLevel remaining secondState second) second.snd.val iso.graph
    (by rw [selfcore_literal_cross_frame_actual_FULL_header_encode,selfcore_literal_cross_frame_actual_FULL_header_encode]; exact iso.root) iso.fresh firstState.mark secondState.mark (by rw [selfcore_literal_cross_frame_actual_FULL_body_encode,selfcore_literal_cross_frame_actual_FULL_body_encode]; exact iso.mark)

theorem selfcore_literal_cross_frame_actual_ALL_old_embedded_body_coordinates (a : firstState.carrier) :
    iso.graph.forward (some (selfcoreLiteralNativeChainOldEmbedding firstLevel remaining firstState first a))=
      some (selfcoreLiteralNativeChainOldEmbedding secondLevel remaining secondState second
        ((selfcoreLiteralCrossFrameActualBodyLabels firstLevel secondLevel remaining firstState secondState first second iso).forward a)) := by
  let full1 := selfcoreCountedMActualFullReturnGraphIso (⟨0,by omega⟩ : Fin (firstLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩   (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)   (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega)   (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega)   (finListing (firstLevel.size+3)) firstState.vertices firstState.point firstLevel.graph firstState.returned   (remaining.length+1) firstState.assignment (remaining.map selfcoreLiteralMLevelFrame)   (selfcoreLiteralCrossFrameActualGuard firstLevel remaining firstState first) first.snd.val
  let full2 := selfcoreCountedMActualFullReturnGraphIso (⟨0,by omega⟩ : Fin (secondLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩   (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)   (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega)   (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega)   (finListing (secondLevel.size+3)) secondState.vertices secondState.point secondLevel.graph secondState.returned   (remaining.length+1) secondState.assignment (remaining.map selfcoreLiteralMLevelFrame)   (selfcoreLiteralCrossFrameActualGuard secondLevel remaining secondState second) second.snd.val
  let bodyLabels := selfcoreLiteralCrossFrameActualBodyLabels firstLevel secondLevel remaining firstState secondState first second iso
  have coordinates := selfcore_counted_M_cross_frame_ALL_child_body_coordinates (⟨0,by omega⟩ : Fin (firstLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩   (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)   (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega)   (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega)   (finListing (firstLevel.size+3)) firstState.vertices firstState.point firstLevel.graph firstState.returned   (remaining.length+1) firstState.assignment (remaining.map selfcoreLiteralMLevelFrame)   (selfcoreLiteralCrossFrameActualGuard firstLevel remaining firstState first) first.snd.val (⟨0,by omega⟩ : Fin (secondLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩   (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)   (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega)   (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega)   (finListing (secondLevel.size+3)) secondState.vertices secondState.point secondLevel.graph secondState.returned   (remaining.length+1) secondState.assignment (remaining.map selfcoreLiteralMLevelFrame)   (selfcoreLiteralCrossFrameActualGuard secondLevel remaining secondState second) second.snd.val iso.graph     (by rw [selfcore_literal_cross_frame_actual_FULL_header_encode,selfcore_literal_cross_frame_actual_FULL_header_encode]; exact iso.root) iso.fresh firstState.mark secondState.mark (by rw [selfcore_literal_cross_frame_actual_FULL_body_encode,selfcore_literal_cross_frame_actual_FULL_body_encode]; exact iso.mark) a
  have lifted := congrArg full2.forward coordinates
  change full2.forward (full2.backward (iso.graph.forward (full1.forward (.inr a))))=full2.forward (.inr (bodyLabels.forward a)) at lifted
  have decoded := (full2.right_inverse (iso.graph.forward (full1.forward (.inr a)))).symm.trans lifted
  have firstEncode : full1.forward (.inr a)=some (selfcoreLiteralNativeChainOldEmbedding firstLevel remaining firstState first a) :=
    level_return_encode_survivor _ (selfcoreLiteralNativeChainOldEmbedding firstLevel remaining firstState first a)
  have secondEncode : full2.forward (.inr (bodyLabels.forward a))=some (selfcoreLiteralNativeChainOldEmbedding secondLevel remaining secondState second (bodyLabels.forward a)) :=
    level_return_encode_survivor _ (selfcoreLiteralNativeChainOldEmbedding secondLevel remaining secondState second (bodyLabels.forward a))
  exact (congrArg iso.graph.forward firstEncode).symm.trans (decoded.trans secondEncode)

noncomputable def selfcoreLiteralCrossFrameActualRecoveredChildTaggedIso : SelfcoreNativeChainStateIso firstState secondState := by
  let graph := selfcoreLiteralCrossFrameActualChildReturnIso firstLevel secondLevel remaining firstState secondState first second iso
  have roles := selfcore_literal_cross_frame_actual_child_fresh_root_mark_coordinates firstLevel secondLevel remaining firstState secondState first second iso
  let bodyLabels := selfcoreLiteralCrossFrameActualBodyLabels firstLevel secondLevel remaining firstState secondState first second iso
  apply selfcoreLiteralCrossFrameRecoveredChildTaggedIso firstLevel secondLevel remaining firstState secondState first second iso graph roles.1 roles.2.1 roles.2.2
  intro a
  have image := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates graph roles.1 a
  change some (bodyLabels.forward a)=some ((selfcoreReturnIsoWholeBodyLabels graph roles.1).forward a) at image
  have names := Option.some.inj image
  have coordinates := selfcore_literal_cross_frame_actual_ALL_old_embedded_body_coordinates firstLevel secondLevel remaining firstState secondState first second iso a
  rw [names] at coordinates
  exact coordinates

end
end ReducibleFlow.Formal

