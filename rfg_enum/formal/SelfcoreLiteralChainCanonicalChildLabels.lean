module
public import SelfcoreRemainingBodyCanonicalRecovery

@[expose] public section

/-! Literal chain advance recovers the original physical body as its canonical
child, with independent extraction and assembly label maps. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreLiteralNativeChainOldEmbedding
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) (a : state.carrier) :
    (selfcoreLiteralNativeChainAdvance level remaining state choice).carrier := by
  let child : Fin (level.size+3) := ⟨1,by omega⟩
  let r : Fin (level.size+3) := ⟨2,by omega⟩
  have different : r≠child := by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega
  exact ⟨Sum.inr a,by
    change Sum.inr a≠selfcoreNativeOneChildEntry child state.point r
    simp only [selfcoreNativeOneChildEntry,dite_eq_right different,ne_eq,Sum.inr_ne_inl,not_false_eq_true]⟩

theorem selfcore_literal_native_chain_advance_canonical_child_labels
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  let embed := selfcoreLiteralNativeChainOldEmbedding level remaining state choice
  ∀ a, ChildRegion (fun x y => next.returned.graph.val (some x) (some y)) (fun _ => True)
      next.point (embed state.point) a ↔ selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (level.size+3)) a.val=⟨1,by omega⟩ := by
  let h : Fin (level.size+3) := ⟨0,by omega⟩
  let child : Fin (level.size+3) := ⟨1,by omega⟩
  let r : Fin (level.size+3) := ⟨2,by omega⟩
  have childDifferent : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  have returnDifferent : h≠r := by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega
  have returnNotChild : r≠child := by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega
  have accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).1,
        bitValue (levelActualReturnShot level.graph.val.val.val (some r) child)],
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.2)::remaining.map selfcoreLiteralMLevelFrame)
      (selectionSize (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements
        (fun a => (state.assignment a).val<remaining.length+1))=true := by
    have coordinates := selfcore_primitive_M_source_key_exact_physical_shooter_target_coordinates
      (finListing (level.size+3)) level.graph.val.val.val child r
    have shotKey := congrArg (fun key : StandaloneValidHeaderFMMP2bMKey => key.2.1) coordinates
    have guarded := choice.snd.property
    change standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).1,
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.1],
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.2)::remaining.map selfcoreLiteralMLevelFrame) _=true at guarded
    rw [shotKey] at guarded
    exact guarded

  have recovered := selfcore_counted_M_remaining_body_canonical_child_and_entry
    h child r childDifferent returnDifferent returnNotChild (finListing (level.size+3)) state.vertices state.point
    level.graph state.returned (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame)
    accepted choice.snd.val
  simpa only [selfcoreLiteralNativeChainAdvance,selfcoreNativeOneChildEntry,dite_true,selfcoreLiteralNativeChainOldEmbedding,h,child,r] using recovered.1

theorem selfcore_literal_native_chain_advance_canonical_child_unique_old
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  let embed := selfcoreLiteralNativeChainOldEmbedding level remaining state choice
  ∀ a, ChildRegion (fun x y => next.returned.graph.val (some x) (some y)) (fun _ => True)
      next.point (embed state.point) a ↔ ∃ old : state.carrier, a=embed old ∧ ∀ other : state.carrier, a=embed other → other=old := by
  intro next embed a
  rw [selfcore_literal_native_chain_advance_canonical_child_labels level remaining state choice a]
  rcases a with ⟨physical,survives⟩
  cases physical with
  | inl q =>
    constructor
    · intro same; exact False.elim (q.property same)
    · rintro ⟨old,same,_⟩
      have values := congrArg Subtype.val same
      change Sum.inl q=Sum.inr old at values
      cases values
  | inr old =>
    constructor
    · intro _
      refine ⟨old,Subtype.ext rfl,?_⟩
      intro other same
      have values := congrArg Subtype.val same
      change Sum.inr old=Sum.inr other at values
      exact (Sum.inr.inj values).symm
    · intro _; rfl

noncomputable def selfcoreLiteralNativeChainCanonicalChildLabels
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  let embed := selfcoreLiteralNativeChainOldEmbedding level remaining state choice
  LabelIso state.carrier {a : next.carrier //
    ChildRegion (fun x y => next.returned.graph.val (some x) (some y)) (fun _ => True) next.point (embed state.point) a} := by
  intro next embed
  let member := selfcore_literal_native_chain_advance_canonical_child_unique_old level remaining state choice
  let recover := fun a : {a : next.carrier //
    ChildRegion (fun x y => next.returned.graph.val (some x) (some y)) (fun _ => True) next.point (embed state.point) a} =>
    Classical.choose ((member a.val).mp a.property)
  refine ⟨fun old => ⟨embed old,(member (embed old)).mpr ⟨old,rfl,?_⟩⟩,recover,?_,?_⟩
  · intro other same
    have values := congrArg Subtype.val same
    change Sum.inr old=Sum.inr other at values
    exact (Sum.inr.inj values).symm
  · intro old
    have selected := Classical.choose_spec ((member (embed old)).mp ((member (embed old)).mpr
      ⟨old,rfl,fun other same => by
        have values := congrArg Subtype.val same
        change Sum.inr old=Sum.inr other at values
        exact (Sum.inr.inj values).symm⟩))
    have values := congrArg Subtype.val selected.1
    dsimp only [embed,selfcoreLiteralNativeChainOldEmbedding] at values
    exact (Sum.inr.inj values).symm
  · intro a
    exact Subtype.ext (Classical.choose_spec ((member a.val).mp a.property)).1.symm

theorem selfcore_literal_native_chain_advance_old_body_edges_iff
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) (a b : state.carrier) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  let embed := selfcoreLiteralNativeChainOldEmbedding level remaining state choice
  state.returned.graph.val (some a) (some b) ↔ next.returned.graph.val (some (embed a)) (some (embed b)) := by
  let h : Fin (level.size+3) := ⟨0,by omega⟩
  let child : Fin (level.size+3) := ⟨1,by omega⟩
  let r : Fin (level.size+3) := ⟨2,by omega⟩
  have childDifferent : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  have returnDifferent : h≠r := by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega
  have returnNotChild : r≠child := by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega
  have accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).1,
        bitValue (levelActualReturnShot level.graph.val.val.val (some r) child)],
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.2)::remaining.map selfcoreLiteralMLevelFrame)
      (selectionSize (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements
        (fun a => (state.assignment a).val<remaining.length+1))=true := by
    have coordinates := selfcore_primitive_M_source_key_exact_physical_shooter_target_coordinates
      (finListing (level.size+3)) level.graph.val.val.val child r
    have shotKey := congrArg (fun key : StandaloneValidHeaderFMMP2bMKey => key.2.1) coordinates
    have guarded := choice.snd.property
    change standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).1,
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.1],
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.2)::remaining.map selfcoreLiteralMLevelFrame) _=true at guarded
    rw [shotKey] at guarded
    exact guarded

  let vertices := sumListing (subtypeListing (finListing (level.size+3)) (fun q => q≠child)) state.vertices
  let entryIn := selfcore_native_one_child_ALL_entries_exact child state.point
  let frame := (selfcorePhysicalBranchNativeFrame (sumListing (subtypeListing (finListing (level.size+3)) (fun q => q≠child)) state.vertices) (selfcore_native_one_child_ALL_entries_exact child state.point) (some r) child
      (selfcore_native_one_child_ALL_other_cells_are_singletons child state.point) (selfcoreNativeOneChildReturnGraph child state.point state.vertices state.returned)
      (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)) (selfcoreNativeOneChildShooterLabels child state.point state.vertices state.returned) (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame)
      (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).1
      (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.2 accepted)
  let matrices := (selfcoreIndependentCountedReturnStepMatrixLabels h child r childDifferent returnDifferent returnNotChild (finListing (level.size+3)) state.vertices state.point level.graph state.returned (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame) accepted).forward choice.snd.val
  let choices := selfcoreTowerExitMatricesToReturnChoices frame matrices
  let data := selfcoreTowerReturnChoicesToInflationData vertices entryIn choices
  let labels := selfcoreNativeOneChildCellLabels (C := state.carrier) child
  have internal := selfcore_tower_return_internal_physical_cell_iff choices child (labels.forward a) (labels.forward b)
  have childGraph : choices.returns child=selfcoreNativeOneChildReturnGraph child state.point state.vertices state.returned := by
    simp [choices,frame,selfcoreTowerExitMatricesToReturnChoices,selfcorePhysicalBranchNativeFrame,
      selfcoreIndependentOneChildFrame,selfcoreIndependentOneChildReturns]
  rw [childGraph] at internal
  have inner : data.internal (Sum.inr a) (Sum.inr b) ↔ state.returned.graph.val (some a) (some b) := internal
  change state.returned.graph.val (some a) (some b) ↔ singleEntryInflationRelation data (Sum.inr a) (Sum.inr b)
  constructor
  · intro edge
    exact ((single_entry_inflation_internal_iff data (Sum.inr a) (Sum.inr b)).mpr (inner.mpr edge)).1
  · intro edge
    exact inner.mp ((single_entry_inflation_internal_iff data (Sum.inr a) (Sum.inr b)).mp ⟨edge,rfl⟩)

noncomputable def selfcoreLiteralNativeChainCanonicalChildGraphIso
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  let embed := selfcoreLiteralNativeChainOldEmbedding level remaining state choice
  GraphIso (fun a b => state.returned.graph.val (some a) (some b))
    (inducedRelation (fun a b => next.returned.graph.val (some a) (some b))
      (ChildRegion (fun a b => next.returned.graph.val (some a) (some b)) (fun _ => True) next.point (embed state.point))) := by
  intro next embed
  let labels := selfcoreLiteralNativeChainCanonicalChildLabels level remaining state choice
  exact ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,
    selfcore_literal_native_chain_advance_old_body_edges_iff level remaining state choice⟩

theorem selfcore_literal_native_chain_canonical_child_entry_and_mark_recovery
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
  let labels := selfcoreLiteralNativeChainCanonicalChildLabels level remaining state choice
  let embed := selfcoreLiteralNativeChainOldEmbedding level remaining state choice
  (labels.forward state.point).val=embed state.point ∧
    (labels.forward state.mark).val=(selfcoreLiteralNativeChainAdvance level remaining state choice).mark ∧
    labels.backward (labels.forward state.point)=state.point ∧
    labels.backward (labels.forward state.mark)=state.mark := by
  intro labels embed
  exact ⟨rfl,rfl,labels.left_inverse state.point,labels.left_inverse state.mark⟩

end ReducibleFlow.Formal

