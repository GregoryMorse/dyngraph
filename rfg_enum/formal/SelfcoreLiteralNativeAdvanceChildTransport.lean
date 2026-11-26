module
public import SelfcoreOriginalTerminalFrameBoundary

@[expose] public section

/-! Literal native advancement on a genuinely relabeled recursive child.
Choices and produced states use the actual source guard and physical matrix. -/
namespace ReducibleFlow.Formal
open Classical

section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2))
  {D : Type} (vertices : FiniteListing D) (point : D)
  (returned : SelfcoreTowerReturnGraph D point)
  (iso : GraphIso state.returned.graph.val returned.graph.val)
  (fresh : iso.forward none=none)
  (root : iso.forward (some state.point)=some point)

noncomputable def selfcoreNativeChainRelabeledChild : SelfcoreNativeChainState (remaining.length+2) where
  carrier := D
  vertices := vertices
  point := point
  mark := (selfcoreReturnIsoWholeBodyLabels iso fresh).forward state.mark
  returned := returned
  assignment := fun a => state.assignment ((selfcoreReturnIsoShooterLabels iso fresh).backward a)

public theorem selectedBudget :
    selectionSize (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements
      (fun a => (state.assignment a).val<remaining.length+1)=
    selectionSize (subtypeListing vertices (fun a => returned.graph.val (some a) none)).elements
      (fun a => ((selfcoreNativeChainRelabeledChild remaining state vertices point returned iso fresh).assignment a).val<remaining.length+1) := by
  exact selection_size_marked_relabel
    (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none))
    (subtypeListing vertices (fun a => returned.graph.val (some a) none))
    (selfcoreReturnIsoShooterLabels iso fresh) _ _ (by
      intro a
      change (state.assignment ((selfcoreReturnIsoShooterLabels iso fresh).backward
          ((selfcoreReturnIsoShooterLabels iso fresh).forward a))).val<remaining.length+1 ↔
        (state.assignment a).val<remaining.length+1
      rw [LabelIso.left_inverse])

noncomputable def selfcoreNativeChainRelabeledChoiceLabels :
    LabelIso (selfcoreLiteralNativeChainChoice level remaining state)
      (selfcoreLiteralNativeChainChoice level remaining
        (selfcoreNativeChainRelabeledChild remaining state vertices point returned iso fresh)) := by
  let matrices := selfcoreCountedMChildIncidenceLabels (T := Fin (selfcoreLiteralMLevelKey level).2.2) (selfcoreReturnIsoShooterLabels iso fresh)
    (fun a => ¬ (state.assignment a).val<remaining.length+1)
  have budget := selectedBudget remaining state vertices point returned iso fresh
  refine ⟨fun choice => ⟨choice.fst,⟨matrices.forward choice.snd.val,?_⟩⟩,
    fun choice => ⟨choice.fst,⟨matrices.backward choice.snd.val,?_⟩⟩,?_,?_⟩
  · dsimp only [selfcoreNativeChainRelabeledChild] at budget ⊢
    rw [← budget]
    exact choice.snd.property
  · dsimp only [selfcoreNativeChainRelabeledChild] at budget
    rw [budget]
    exact choice.snd.property
  · intro choice
    dsimp only [selfcoreLiteralNativeChainChoice] at choice ⊢
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Subtype.ext
      exact matrices.left_inverse choice.snd.val
  · intro choice
    dsimp only [selfcoreLiteralNativeChainChoice] at choice ⊢
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Subtype.ext
      exact matrices.right_inverse choice.snd.val

public theorem portPrivate_SelfcoreLiteralNativeAdvanceChildTransport_actualGuard (choice : selfcoreLiteralNativeChainChoice level remaining state) :
    standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val ⟨1,by omega⟩ ⟨2,by omega⟩).1,
        bitValue (levelActualReturnShot level.graph.val.val.val (some ⟨2,by omega⟩) ⟨1,by omega⟩)],
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val ⟨1,by omega⟩ ⟨2,by omega⟩).2.2)::remaining.map selfcoreLiteralMLevelFrame)
      (selectionSize (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements
        (fun a => (state.assignment a).val<remaining.length+1))=true := by
  have coordinates := selfcore_primitive_M_source_key_exact_physical_shooter_target_coordinates
    (finListing (level.size+3)) level.graph.val.val.val ⟨1,by omega⟩ ⟨2,by omega⟩
  have shotKey := congrArg (fun key : StandaloneValidHeaderFMMP2bMKey => key.2.1) coordinates
  have guarded := choice.snd.property
  change standaloneValidHeaderSelfcoreReverseGuard
    (([(flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val ⟨1,by omega⟩ ⟨2,by omega⟩).1,
      (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val ⟨1,by omega⟩ ⟨2,by omega⟩).2.1],
      (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val ⟨1,by omega⟩ ⟨2,by omega⟩).2.2)::remaining.map selfcoreLiteralMLevelFrame) _=true at guarded
  rw [shotKey] at guarded
  exact guarded

include root in
noncomputable def selfcoreNativeChainRelabeledAdvanceGraphIso
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
    GraphIso (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val
      (selfcoreLiteralNativeChainAdvance level remaining
        (selfcoreNativeChainRelabeledChild remaining state vertices point returned iso fresh)
        ((selfcoreNativeChainRelabeledChoiceLabels level remaining state vertices point returned iso fresh).forward choice)).returned.graph.val := by
  dsimp only [selfcoreLiteralNativeChainAdvance,selfcoreNativeChainRelabeledChild,
    selfcoreNativeChainRelabeledChoiceLabels]
  exact selfcoreCountedMChildWholeReturnedGraphIso
    (⟨0,by omega⟩ : Fin (level.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩
    (by intro same; have v := congrArg Fin.val same; simp at v)
    (by intro same; have v := congrArg Fin.val same; simp at v)
    (by intro same; have v := congrArg Fin.val same; simp at v)
    (finListing (level.size+3)) state.vertices state.point level.graph state.returned
    (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame)
    (portPrivate_SelfcoreLiteralNativeAdvanceChildTransport_actualGuard level remaining state choice) choice.snd.val vertices point returned iso fresh root

include root in
theorem selfcore_literal_native_advance_child_transport_fresh
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
    (selfcoreNativeChainRelabeledAdvanceGraphIso level remaining state vertices point returned iso fresh root choice).forward none=none := rfl

include root in
theorem selfcore_literal_native_advance_child_transport_root
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
    (selfcoreNativeChainRelabeledAdvanceGraphIso level remaining state vertices point returned iso fresh root choice).forward (some (selfcoreLiteralNativeChainAdvance level remaining state choice).point)=some (selfcoreLiteralNativeChainAdvance level remaining (selfcoreNativeChainRelabeledChild remaining state vertices point returned iso fresh) ((selfcoreNativeChainRelabeledChoiceLabels level remaining state vertices point returned iso fresh).forward choice)).point := by
  apply congrArg some
  apply Subtype.ext
  change (selfcoreCountedMChildExpandedCarrierLabels
    (⟨1,by omega⟩ : Fin (level.size+3)) state.point state.returned point returned iso fresh).forward
    (selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (level.size+3)) state.point ⟨0,by omega⟩)=
    selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (level.size+3)) point ⟨0,by omega⟩
  exact selfcore_counted_M_child_expanded_ALL_entries
    (⟨1,by omega⟩ : Fin (level.size+3)) state.point state.returned point returned iso fresh root ⟨0,by omega⟩

include root in
theorem selfcore_literal_native_advance_child_transport_mark
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
    (selfcoreNativeChainRelabeledAdvanceGraphIso level remaining state vertices point returned iso fresh root choice).forward (some (selfcoreLiteralNativeChainAdvance level remaining state choice).mark)=some (selfcoreLiteralNativeChainAdvance level remaining (selfcoreNativeChainRelabeledChild remaining state vertices point returned iso fresh) ((selfcoreNativeChainRelabeledChoiceLabels level remaining state vertices point returned iso fresh).forward choice)).mark := by
  apply congrArg some
  apply Subtype.ext
  rfl

include root in
theorem selfcore_literal_native_advance_child_transport_ALL_minimum_getters
    (choice : selfcoreLiteralNativeChainChoice level remaining state)
    (source : {a : (selfcoreLiteralNativeChainAdvance level remaining state choice).carrier // (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val (some a) none}) :
    (selfcoreLiteralNativeChainAdvance level remaining (selfcoreNativeChainRelabeledChild remaining state vertices point returned iso fresh) ((selfcoreNativeChainRelabeledChoiceLabels level remaining state vertices point returned iso fresh).forward choice)).assignment
      ((selfcoreReturnIsoShooterLabels (selfcoreNativeChainRelabeledAdvanceGraphIso level remaining state vertices point returned iso fresh root choice)
        (selfcore_literal_native_advance_child_transport_fresh level remaining state vertices point returned iso fresh root choice)).forward source)=
      (selfcoreLiteralNativeChainAdvance level remaining state choice).assignment source := by
  dsimp only [selfcoreLiteralNativeChainAdvance,selfcoreNativeChainRelabeledChild,
    selfcoreNativeChainRelabeledChoiceLabels,selfcoreNativeChainRelabeledAdvanceGraphIso]
  exact selfcore_counted_M_child_native_ALL_parent_minimum_getters
    (⟨0,by omega⟩ : Fin (level.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩
    (by intro same; have v := congrArg Fin.val same; simp at v)
    (by intro same; have v := congrArg Fin.val same; simp at v)
    (by intro same; have v := congrArg Fin.val same; simp at v)
    (finListing (level.size+3)) state.vertices state.point level.graph state.returned
    (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame)
    (portPrivate_SelfcoreLiteralNativeAdvanceChildTransport_actualGuard level remaining state choice) choice.snd.val vertices point returned iso fresh root choice.fst source

include root in
theorem selfcore_literal_native_advance_child_transport_ALL_edges
    (choice : selfcoreLiteralNativeChainChoice level remaining state) (a b) :
    (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val a b ↔
      (selfcoreLiteralNativeChainAdvance level remaining (selfcoreNativeChainRelabeledChild remaining state vertices point returned iso fresh) ((selfcoreNativeChainRelabeledChoiceLabels level remaining state vertices point returned iso fresh).forward choice)).returned.graph.val ((selfcoreNativeChainRelabeledAdvanceGraphIso level remaining state vertices point returned iso fresh root choice).forward a) ((selfcoreNativeChainRelabeledAdvanceGraphIso level remaining state vertices point returned iso fresh root choice).forward b) :=
  (selfcoreNativeChainRelabeledAdvanceGraphIso level remaining state vertices point returned iso fresh root choice).edge_iff a b

theorem selfcore_literal_native_advance_child_choice_BOTH_inverses :
    (∀ a,(selfcoreNativeChainRelabeledChoiceLabels level remaining state vertices point returned iso fresh).backward
      ((selfcoreNativeChainRelabeledChoiceLabels level remaining state vertices point returned iso fresh).forward a)=a) ∧
    (∀ b,(selfcoreNativeChainRelabeledChoiceLabels level remaining state vertices point returned iso fresh).forward
      ((selfcoreNativeChainRelabeledChoiceLabels level remaining state vertices point returned iso fresh).backward b)=b) :=
  ⟨(selfcoreNativeChainRelabeledChoiceLabels level remaining state vertices point returned iso fresh).left_inverse,
    (selfcoreNativeChainRelabeledChoiceLabels level remaining state vertices point returned iso fresh).right_inverse⟩

end
end ReducibleFlow.Formal

