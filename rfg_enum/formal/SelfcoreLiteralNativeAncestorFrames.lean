module
public import CanonicalBodyAncestorFrameTransport

@[expose] public section

/-! Literal native producers build genuine ORIGINAL adjacent ancestor frames
with the exact number of source M levels, without a frame supplied by callers. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreLiteralMAncestorFramePrepend
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame (selfcoreNativeChainOriginalBodyMarkedState state) depth) :
    TowerPhysicalAncestorFrame
      (selfcoreNativeChainOriginalBodyMarkedState (selfcoreLiteralNativeChainAdvance level remaining state choice)) (depth+1) := by
  let old := selfcoreNativeChainOriginalBodyMarkedState state
  let next := selfcoreNativeChainOriginalBodyMarkedState (selfcoreLiteralNativeChainAdvance level remaining state choice)
  let iso := selfcoreLiteralNativeChainCanonicalChildGraphIso level remaining state choice
  let region := ChildRegion next.relation (fun _ => True) next.header
    (selfcoreLiteralNativeChainOldEmbedding level remaining state choice state.point)
  exact canonicalBodyAncestorFramePrepend old next region iso rfl
    (selfcore_literal_chain_advance_ALL_original_hierarchy_nodes_lift level remaining state choice) frame

noncomputable def selfcoreLiteralWholeChainBodyAncestorFrame :
    (levels : List SelfcoreLiteralMLevel) → (state : SelfcoreNativeChainState (levels.length+1)) →
    (code : SelfcoreLiteralNativeChainCode levels state) → (depth : Nat) →
    TowerPhysicalAncestorFrame (selfcoreNativeChainOriginalBodyMarkedState state) depth →
    TowerPhysicalAncestorFrame (selfcoreNativeChainOriginalBodyMarkedState (selfcoreLiteralNativeChainProduce levels state code))
      (depth+levels.length)
  | [],_state,_code,_depth,frame => frame
  | level::remaining,state,code,depth,frame => by
    let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
    let first := selfcoreLiteralMAncestorFramePrepend level remaining state code.fst frame
    let result := selfcoreLiteralWholeChainBodyAncestorFrame remaining next code.snd (depth+1) first
    exact ⟨result.region,result.header,result.representative,result.initial,result.initialHeader,
      fun i bound => result.proper i (by simp only [List.length_cons] at bound; omega),
      fun i bound => result.nextRegion i (by simp only [List.length_cons] at bound; omega),
      fun i bound => result.nextEntry i (by simp only [List.length_cons] at bound; omega),
      fun i bound => result.nextHierarchy i (by simp only [List.length_cons] at bound; omega)⟩
termination_by structural levels => levels

theorem selfcore_literal_WHOLE_chain_body_frame_original_terminal_exact
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (depth : Nat)
    (frame : TowerPhysicalAncestorFrame (selfcoreNativeChainOriginalBodyMarkedState state) depth) :
    (selfcoreLiteralWholeChainBodyAncestorFrame levels state code depth frame).region (depth+levels.length)=
      (fun v => ∃ a : state.carrier,frame.region depth a ∧ v=selfcoreWholeChainOriginalEmbedding levels state code a) ∧
    (selfcoreLiteralWholeChainBodyAncestorFrame levels state code depth frame).header (depth+levels.length)=
      selfcoreWholeChainOriginalEmbedding levels state code (frame.header depth) := by
  induction levels generalizing depth with
  | nil =>
    constructor
    · funext v
      exact propext ⟨fun inside => ⟨v,inside,rfl⟩,fun ⟨a,inside,same⟩ => same ▸ inside⟩
    · rfl
  | cons level remaining ih =>
    let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
    let first := selfcoreLiteralMAncestorFramePrepend level remaining state code.fst frame
    have result := ih next code.snd (depth+1) first
    have index : depth+(level::remaining).length=(depth+1)+remaining.length := by simp only [List.length_cons]; omega
    change (selfcoreLiteralWholeChainBodyAncestorFrame remaining next code.snd (depth+1) first).region (depth+(level::remaining).length)=_ ∧
      (selfcoreLiteralWholeChainBodyAncestorFrame remaining next code.snd (depth+1) first).header (depth+(level::remaining).length)=_
    rw [index,result.1,result.2]
    have firstRegion : first.region (depth+1)=
        (fun v => ∃ a : state.carrier,frame.region depth a ∧ v=selfcoreLiteralNativeChainOldEmbedding level remaining state code.fst a) := by
      exact (canonical_body_ancestor_frame_prepend_ALL_regions_and_entries
        (selfcoreNativeChainOriginalBodyMarkedState state) (selfcoreNativeChainOriginalBodyMarkedState next)
        (ChildRegion (selfcoreNativeChainOriginalBodyMarkedState next).relation (fun _ => True)
          (selfcoreNativeChainOriginalBodyMarkedState next).header (selfcoreLiteralNativeChainOldEmbedding level remaining state code.fst state.point))
        (selfcoreLiteralNativeChainCanonicalChildGraphIso level remaining state code.fst) rfl
        (selfcore_literal_chain_advance_ALL_original_hierarchy_nodes_lift level remaining state code.fst) frame depth).1
    have firstHeader : first.header (depth+1)=selfcoreLiteralNativeChainOldEmbedding level remaining state code.fst (frame.header depth) := by
      exact (canonical_body_ancestor_frame_prepend_ALL_regions_and_entries
        (selfcoreNativeChainOriginalBodyMarkedState state) (selfcoreNativeChainOriginalBodyMarkedState next)
        (ChildRegion (selfcoreNativeChainOriginalBodyMarkedState next).relation (fun _ => True)
          (selfcoreNativeChainOriginalBodyMarkedState next).header (selfcoreLiteralNativeChainOldEmbedding level remaining state code.fst state.point))
        (selfcoreLiteralNativeChainCanonicalChildGraphIso level remaining state code.fst) rfl
        (selfcore_literal_chain_advance_ALL_original_hierarchy_nodes_lift level remaining state code.fst) frame depth).2
    rw [firstRegion,firstHeader]
    constructor
    · funext v
      apply propext
      constructor
      · rintro ⟨b,⟨a,inside,same⟩,placed⟩
        subst b; exact ⟨a,inside,placed⟩
      · rintro ⟨a,inside,placed⟩
        exact ⟨selfcoreLiteralNativeChainOldEmbedding level remaining state code.fst a,⟨a,inside,rfl⟩,placed⟩
    · rfl

noncomputable def selfcoreLiteralFinalAAncestorFramePrepend
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (depth : Nat)
    (frame : TowerPhysicalAncestorFrame
      (selfcoreNativeChainOriginalBodyMarkedState (selfcoreLiteralNativeChainProduce levels state code)) depth) :
  let final := selfcoreLiteralNativeChainProduce levels state code
  let different : (⟨1,by omega⟩ : Fin (size+2))≠⟨0,by omega⟩ := by
    intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  TowerPhysicalAncestorFrame
    (selfcoreCountedAOriginalMarkedState ⟨0,by omega⟩ ⟨1,by omega⟩ (finListing (size+2)) final.vertices final.point
      primitive final.returned different matrix final.mark) (depth+1) := by
  intro final different
  let old := selfcoreNativeChainOriginalBodyMarkedState final
  let next := selfcoreCountedAOriginalMarkedState ⟨0,by omega⟩ ⟨1,by omega⟩ (finListing (size+2)) final.vertices final.point
    primitive final.returned different matrix final.mark
  let iso := selfcoreCountedACanonicalChildGraphIso (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (finListing (size+2))
    final.vertices final.point primitive final.returned different matrix
  let region := ChildRegion next.relation (fun _ => True) next.header (Sum.inr final.point)
  exact canonicalBodyAncestorFramePrepend old next region iso rfl
    (selfcore_counted_A_ALL_original_body_hierarchy_nodes_lift (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (finListing (size+2))
      final.vertices final.point primitive final.returned different matrix) frame

noncomputable def selfcoreLiteralWholeFinalAAncestorFrame
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
 :
  let final := selfcoreLiteralNativeChainProduce levels state code
  let different : (⟨1,by omega⟩ : Fin (size+2))≠⟨0,by omega⟩ := by
    intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  TowerPhysicalAncestorFrame
    (selfcoreCountedAOriginalMarkedState ⟨0,by omega⟩ ⟨1,by omega⟩ (finListing (size+2)) final.vertices final.point
      primitive final.returned different matrix final.mark) (levels.length+1) := by
  intro final different
  let start := towerAncestorRootFrame (selfcoreNativeChainOriginalBodyMarkedState state)
  let insideFrame := selfcoreLiteralWholeChainBodyAncestorFrame levels state code 0 start
  let result := selfcoreLiteralFinalAAncestorFramePrepend levels state code size primitive matrix (0+levels.length) insideFrame
  exact ⟨result.region,result.header,result.representative,result.initial,result.initialHeader,
    fun i bound => result.proper i (by omega),fun i bound => result.nextRegion i (by omega),
    fun i bound => result.nextEntry i (by omega),fun i bound => result.nextHierarchy i (by omega)⟩

theorem selfcore_literal_WHOLE_final_A_frame_exact_source_length_terminal_and_entry
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
 :
    (selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix).region (levels.length+1)=
      (fun v => ∃ a : state.carrier,v=Sum.inr (selfcoreWholeChainOriginalEmbedding levels state code a)) ∧
    (selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix).header (levels.length+1)=
      Sum.inr (selfcoreWholeChainOriginalEmbedding levels state code state.point) := by
  let final := selfcoreLiteralNativeChainProduce levels state code
  let different : (⟨1,by omega⟩ : Fin (size+2))≠⟨0,by omega⟩ := by
    intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  let start := towerAncestorRootFrame (selfcoreNativeChainOriginalBodyMarkedState state)
  let insideFrame := selfcoreLiteralWholeChainBodyAncestorFrame levels state code 0 start
  let oldState := selfcoreNativeChainOriginalBodyMarkedState final
  let next := selfcoreCountedAOriginalMarkedState ⟨0,by omega⟩ ⟨1,by omega⟩ (finListing (size+2)) final.vertices final.point
    primitive final.returned different matrix final.mark
  let iso := selfcoreCountedACanonicalChildGraphIso (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (finListing (size+2))
    final.vertices final.point primitive final.returned different matrix
  let region := ChildRegion next.relation (fun _ => True) next.header (Sum.inr final.point)
  have before := selfcore_literal_WHOLE_chain_body_frame_original_terminal_exact levels state code 0 start
  have bodyRegion : insideFrame.region levels.length=(fun v => ∃ a : state.carrier,True ∧ v=selfcoreWholeChainOriginalEmbedding levels state code a) := by
    have exactRegion := before.1
    change insideFrame.region (0+levels.length)=(fun v => ∃ a : state.carrier,True ∧ v=selfcoreWholeChainOriginalEmbedding levels state code a) at exactRegion
    exact (congrArg insideFrame.region (Nat.zero_add levels.length)).symm.trans exactRegion
  have bodyEntry : insideFrame.header levels.length=selfcoreWholeChainOriginalEmbedding levels state code state.point := by
    have exactEntry := before.2
    change insideFrame.header (0+levels.length)=selfcoreWholeChainOriginalEmbedding levels state code state.point at exactEntry
    exact (congrArg insideFrame.header (Nat.zero_add levels.length)).symm.trans exactEntry
  have gained := canonical_body_ancestor_frame_prepend_ALL_regions_and_entries oldState next region iso rfl
    (selfcore_counted_A_ALL_original_body_hierarchy_nodes_lift (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (finListing (size+2))
      final.vertices final.point primitive final.returned different matrix) insideFrame levels.length
  constructor
  · change (canonicalBodyAncestorFramePrepend oldState next region iso rfl
      (selfcore_counted_A_ALL_original_body_hierarchy_nodes_lift (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (finListing (size+2))
        final.vertices final.point primitive final.returned different matrix) insideFrame).region (levels.length+1)=_
    rw [gained.1]
    change (fun v => ∃ b : final.carrier,insideFrame.region levels.length b ∧ v=Sum.inr b)=_
    rw [bodyRegion]
    funext v
    apply propext
    constructor
    · rintro ⟨b,⟨a,_,same⟩,placed⟩
      subst b; exact ⟨a,placed⟩
    · rintro ⟨a,placed⟩
      exact ⟨selfcoreWholeChainOriginalEmbedding levels state code a,⟨a,trivial,rfl⟩,placed⟩
  · exact gained.2.trans (congrArg Sum.inr bodyEntry)

theorem selfcore_literal_final_A_canonical_ancestor_length_and_ALL_prefix_recovery
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True)) :
  let final := selfcoreLiteralNativeChainProduce levels state code
  let different : (⟨1,by omega⟩ : Fin (size+2))≠⟨0,by omega⟩ := by
    intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  let actual := selfcoreCountedAOriginalMarkedState ⟨0,by omega⟩ ⟨1,by omega⟩ (finListing (size+2)) final.vertices final.point
    primitive final.returned different matrix final.mark
  ∀ observedDepth (observed : TowerPhysicalAncestorFrame actual observedDepth),
    observed.region observedDepth=(fun v => ∃ a : state.carrier,v=Sum.inr (selfcoreWholeChainOriginalEmbedding levels state code a)) →
    observedDepth=levels.length+1 ∧
      ∀ i,i≤observedDepth → i≤levels.length+1 →
        observed.region i=(selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix).region i ∧
        observed.header i=(selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix).header i := by
  intro final different actual observedDepth observed terminal
  let source := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
  have sourceTerminal := (selfcore_literal_WHOLE_final_A_frame_exact_source_length_terminal_and_entry
    levels state code size primitive matrix).1
  have matched : observed.region observedDepth=source.region (levels.length+1) := terminal.trans sourceTerminal.symm
  exact ⟨tower_ancestor_same_terminal_depth actual observed source matched,
    fun i beforeObserved beforeSource => tower_ancestor_same_terminal_prefix actual observed source matched i beforeObserved beforeSource⟩

end ReducibleFlow.Formal

