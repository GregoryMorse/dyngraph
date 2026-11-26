module
public import SelfcoreWholeChainCurrentTagRecovery
public import SelfcoreIndependentCountedMMatrixPhysicalCells

@[expose] public section

/-! Actual native-chain M target slots and raw incidence cells have physical
coordinates; the target is a non-return outgoing core target, not a shooter. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreLiteralMMatrixTarget
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state)
    (target : Fin (selfcoreLiteralMLevelKey level).2.2) :
    (selfcoreLiteralNativeChainAdvance level remaining state choice).carrier := by
  let child : Fin (level.size+3) := ⟨1,by omega⟩
  let returned : Fin (level.size+3) := ⟨2,by omega⟩
  let native := (selfcorePrimitiveMOutgoingTargetLabels (finListing (level.size+3))
    level.graph.val.val.val child returned).forward target
  exact ⟨selfcoreNativeOneChildEntry child state.point native.val,by
    intro same
    have equal : native.val=returned := (selfcore_native_one_child_ALL_entries_exact child state.point native.val).symm.trans
      ((congrArg (selfcoreNativeOneChildLabel child) same).trans
        (selfcore_native_one_child_ALL_entries_exact child state.point returned))
    exact native.property.2 (congrArg some equal.symm)⟩

noncomputable def selfcoreFixedPhysicalMMatrixTargetAtom (level : SelfcoreLiteralMLevel)
    (target : Fin (selfcoreLiteralMLevelKey level).2.2) : Fin (level.size+1) := by
  let child : Fin (level.size+3) := ⟨1,by omega⟩
  let returned : Fin (level.size+3) := ⟨2,by omega⟩
  let native := (selfcorePrimitiveMOutgoingTargetLabels (finListing (level.size+3))
    level.graph.val.val.val child returned).forward target
  have notChild : native.val.val≠1 := by
    intro same
    have equal : native.val=child := Fin.ext same
    have edge := native.property.1
    rw [equal] at edge
    exact level.graph.val.val.property.2.2 child edge
  have notReturn : native.val.val≠2 := by
    intro same
    have equal : native.val=returned := Fin.ext same
    exact native.property.2 (congrArg some equal.symm)
  exact ⟨if native.val.val=0 then 0 else native.val.val-2,by
    have bound := native.val.isLt
    split <;> omega⟩

theorem selfcore_actual_M_fixed_physical_ALL_matrix_target_coordinates_exact
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state)
    (target : Fin (selfcoreLiteralMLevelKey level).2.2) :
  (selfcoreActualMFixedPhysicalLabels level remaining state choice).forward
    (selfcoreLiteralMMatrixTarget level remaining state choice target)=
      .inl (selfcoreFixedPhysicalMMatrixTargetAtom level target) := by
  let child : Fin (level.size+3) := ⟨1,by omega⟩
  let returned : Fin (level.size+3) := ⟨2,by omega⟩
  let native := (selfcorePrimitiveMOutgoingTargetLabels (finListing (level.size+3))
    level.graph.val.val.val child returned).forward target
  have notChild : native.val≠child := by
    intro same
    have edge := native.property.1
    rw [same] at edge
    exact level.graph.val.val.property.2.2 child edge
  have returnChild : returned≠child := by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega
  let physical : (selfcoreLiteralNativeChainAdvance level remaining state choice).carrier :=
    ⟨.inl ⟨native.val,notChild⟩,by
      change Sum.inl (⟨native.val,notChild⟩ : {q : Fin (level.size+3) // q≠child})≠selfcoreNativeOneChildEntry child state.point returned
      rw [selfcoreNativeOneChildEntry,dite_eq_right returnChild]
      intro same
      have equal := congrArg Subtype.val (Sum.inl.inj same)
      exact native.property.2 (congrArg some equal.symm)⟩
  have same : selfcoreLiteralMMatrixTarget level remaining state choice target=physical := by
    apply Subtype.ext
    change selfcoreNativeOneChildEntry child state.point native.val=.inl ⟨native.val,notChild⟩
    rw [selfcoreNativeOneChildEntry,dite_eq_right notChild]
  exact (congrArg (selfcoreActualMFixedPhysicalLabels level remaining state choice).forward same).trans rfl

theorem selfcore_literal_native_M_ALL_raw_matrix_returned_body_cells_exact
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state)
    (source : {a : state.carrier // state.returned.graph.val (some a) none})
    (target : Fin (selfcoreLiteralMLevelKey level).2.2) :
  (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val
    (some (selfcoreLiteralNativeChainOldEmbedding level remaining state choice source.val))
    (some (selfcoreLiteralMMatrixTarget level remaining state choice target)) ↔ choice.snd.val.val source target := by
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
  exact selfcore_independent_counted_M_ALL_raw_matrix_returned_body_cells_exact h child r childDifferent returnDifferent returnNotChild
    (finListing (level.size+3)) state.vertices state.point level.graph state.returned
    (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame) accepted choice.snd.val source target

noncomputable def selfcoreFixedPhysicalMMatrixOuterTarget
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel) (C : Type) (size : Nat)
    (target : Fin (selfcoreLiteralMLevelKey level).2.2) : SelfcoreFixedPhysicalOuterCarrier (level::remaining) C size :=
  .inr (selfcoreFixedPhysicalSeedEmbedding remaining (.inl (selfcoreFixedPhysicalMMatrixTargetAtom level target)))

theorem selfcore_WHOLE_fixed_physical_ALL_first_M_matrix_target_coordinates_exact
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (code : SelfcoreLiteralNativeChainCode (level::remaining) state) (size : Nat)
    (target : Fin (selfcoreLiteralMLevelKey level).2.2) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
  (selfcoreWHOLEChainFixedOuterPhysicalLabels (level::remaining) state code size).forward
    (.inr (selfcoreWholeChainOriginalEmbedding remaining next code.snd
      (selfcoreLiteralMMatrixTarget level remaining state code.fst target)))=
    selfcoreFixedPhysicalMMatrixOuterTarget level remaining state.carrier size target := by
  intro next
  let labels := selfcoreFixedPhysicalChainSeedRelabel remaining
    (selfcoreActualMFixedPhysicalLabels level remaining state code.fst)
  let point := selfcoreLiteralMMatrixTarget level remaining state code.fst target
  have old := selfcore_WHOLE_fixed_physical_labels_ALL_original_seed_coordinates_exact remaining next code.snd point
  have moved := (congrArg labels.forward old).trans
    (selfcore_fixed_physical_chain_seed_relabel_ALL_seed_coordinates_exact remaining
      (selfcoreActualMFixedPhysicalLabels level remaining state code.fst) point)
  have coordinates := selfcore_actual_M_fixed_physical_ALL_matrix_target_coordinates_exact level remaining state code.fst target
  exact congrArg Sum.inr (moved.trans (congrArg (selfcoreFixedPhysicalSeedEmbedding remaining) coordinates))

theorem selfcore_WHOLE_fixed_physical_graph_ALL_first_M_raw_matrix_cells_exact
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (code : SelfcoreLiteralNativeChainCode (level::remaining) state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements
      (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce (level::remaining) state code).carrier //
        (selfcoreLiteralNativeChainProduce (level::remaining) state code).returned.graph.val (some a) none} (fun _ => True))
    (source : {a : state.carrier // state.returned.graph.val (some a) none})
    (target : Fin (selfcoreLiteralMLevelKey level).2.2) :
  (selfcoreLiteralWHOLEFixedPhysicalOuterGraph (level::remaining) state code size primitive matrix).val
    (.inr (selfcoreFixedPhysicalSeedEmbedding (level::remaining) source.val))
    (selfcoreFixedPhysicalMMatrixOuterTarget level remaining state.carrier size target) ↔
      code.fst.snd.val.val source target := by
  let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
  let final := selfcoreLiteralNativeChainProduce remaining next code.snd
  let embed := selfcoreWholeChainOriginalEmbedding remaining next code.snd
  let a := selfcoreLiteralNativeChainOldEmbedding level remaining state code.fst source.val
  let b := selfcoreLiteralMMatrixTarget level remaining state code.fst target
  let labels := selfcoreWHOLEChainFixedOuterPhysicalLabels (level::remaining) state code size
  let iso := selfcoreLiteralWHOLEFixedPhysicalOuterGraphIso (level::remaining) state code size primitive matrix
  have different : (⟨1,by omega⟩ : Fin (size+2))≠⟨0,by omega⟩ := by
    intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  let childIso := selfcoreCountedACanonicalChildGraphIso (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩
    (finListing (size+2)) final.vertices final.point primitive final.returned different matrix
  have bodyEdges : (selfcoreLiteralNativeChainOuterGraph (level::remaining) state code size primitive matrix).val
      (.inr (embed a)) (.inr (embed b)) ↔ next.returned.graph.val (some a) (some b) :=
    (childIso.edge_iff (embed a) (embed b)).symm.trans
      (selfcore_WHOLE_chain_original_body_edges_iff remaining next code.snd a b).symm
  have raw := selfcore_literal_native_M_ALL_raw_matrix_returned_body_cells_exact level remaining state code.fst source target
  have sourceCoordinates : labels.forward (.inr (embed a))=
      .inr (selfcoreFixedPhysicalSeedEmbedding (level::remaining) source.val) :=
    congrArg Sum.inr (selfcore_WHOLE_fixed_physical_labels_ALL_original_seed_coordinates_exact
      (level::remaining) state code source.val)
  have targetCoordinates := selfcore_WHOLE_fixed_physical_ALL_first_M_matrix_target_coordinates_exact
    level remaining state code size target
  let fixedGraph := selfcoreLiteralWHOLEFixedPhysicalOuterGraph (level::remaining) state code size primitive matrix
  have coordinates := (congrArg (fun v => fixedGraph.val v (labels.forward (.inr (embed b)))) sourceCoordinates).trans
    (congrArg (fixedGraph.val (.inr (selfcoreFixedPhysicalSeedEmbedding (level::remaining) source.val))) targetCoordinates)
  have moved := iso.edge_iff (.inr (embed a)) (.inr (embed b))
  exact (Iff.of_eq coordinates).symm.trans (moved.symm.trans (bodyEdges.trans raw))

theorem selfcore_WHOLE_fixed_seed_graph_ALL_first_M_raw_matrix_cells_exact {parts : Nat}
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (seed : SelfcoreNativeChainState parts) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (code : SelfcoreLiteralNativeSeedWholeMatrixCode (level::remaining) seed
      (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
    (source : {a : seed.carrier // seed.returned.graph.val (some a) none})
    (target : Fin (selfcoreLiteralMLevelKey level).2.2) :
  (selfcoreNativeWholeSeedFixedPhysicalGraphMap (level::remaining) seed size primitive code).val
    (.inr (selfcoreFixedPhysicalSeedEmbedding (level::remaining) source.val))
    (selfcoreFixedPhysicalMMatrixOuterTarget level remaining seed.carrier size target) ↔
      code.snd.fst.fst.snd.val.val source target :=
  selfcore_WHOLE_fixed_physical_graph_ALL_first_M_raw_matrix_cells_exact level remaining
    (selfcoreNativeSeedRetag seed ((level::remaining).length+1) code.fst) code.snd.fst size primitive code.snd.snd source target

theorem selfcore_WHOLE_fixed_seed_graph_equality_forces_ALL_first_M_matrix_cells_equal {parts : Nat}
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (seed : SelfcoreNativeChainState parts) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (first second : SelfcoreLiteralNativeSeedWholeMatrixCode (level::remaining) seed
      (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
    (same : selfcoreNativeWholeSeedFixedPhysicalGraphMap (level::remaining) seed size primitive first=
      selfcoreNativeWholeSeedFixedPhysicalGraphMap (level::remaining) seed size primitive second) :
  first.snd.fst.fst.snd.val.val=second.snd.fst.fst.snd.val.val := by
  funext source target
  apply propext
  have left := selfcore_WHOLE_fixed_seed_graph_ALL_first_M_raw_matrix_cells_exact level remaining seed size primitive first source target
  have right := selfcore_WHOLE_fixed_seed_graph_ALL_first_M_raw_matrix_cells_exact level remaining seed size primitive second source target
  have moved := congrArg (fun graph => graph.val
    (.inr (selfcoreFixedPhysicalSeedEmbedding (level::remaining) source.val))
    (selfcoreFixedPhysicalMMatrixOuterTarget level remaining seed.carrier size target)) same
  exact left.symm.trans ((Iff.of_eq moved).trans right)

noncomputable def selfcoreNativeWholeSeedFirstChoice {parts : Nat}
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (seed : SelfcoreNativeChainState parts) (degree : Nat)
    (code : SelfcoreLiteralNativeSeedWholeMatrixCode (level::remaining) seed degree) :
  (assignment : {a : seed.carrier // seed.returned.graph.val (some a) none} → Fin (remaining.length+2)) ×
    selfcoreLiteralNativeChainChoice level remaining (selfcoreNativeSeedRetag seed (remaining.length+2) assignment) :=
  ⟨code.fst,code.snd.fst.fst⟩

theorem selfcore_WHOLE_fixed_seed_graph_equality_forces_exact_first_native_choice {parts : Nat}
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (seed : SelfcoreNativeChainState parts) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (first second : SelfcoreLiteralNativeSeedWholeMatrixCode (level::remaining) seed
      (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
    (same : selfcoreNativeWholeSeedFixedPhysicalGraphMap (level::remaining) seed size primitive first=
      selfcoreNativeWholeSeedFixedPhysicalGraphMap (level::remaining) seed size primitive second) :
  selfcoreNativeWholeSeedFirstChoice level remaining seed _ first=
    selfcoreNativeWholeSeedFirstChoice level remaining seed _ second := by
  rcases first with ⟨firstAssignment,firstBody⟩
  rcases second with ⟨secondAssignment,secondBody⟩
  have assignments := selfcore_WHOLE_fixed_physical_graph_equality_forces_ALL_initial_tags_equal
    (level::remaining) seed size primitive ⟨firstAssignment,firstBody⟩ ⟨secondAssignment,secondBody⟩ same
  change firstAssignment=secondAssignment at assignments
  cases assignments
  have tags := selfcore_WHOLE_fixed_seed_graph_equality_forces_ALL_first_current_M_tags_equal
    level remaining seed size primitive ⟨firstAssignment,firstBody⟩ ⟨firstAssignment,secondBody⟩ same
  have cells := selfcore_WHOLE_fixed_seed_graph_equality_forces_ALL_first_M_matrix_cells_equal
    level remaining seed size primitive ⟨firstAssignment,firstBody⟩ ⟨firstAssignment,secondBody⟩ same
  have matrices : firstBody.fst.fst.snd=secondBody.fst.fst.snd := Subtype.ext (Subtype.ext cells)
  have choices : firstBody.fst.fst=secondBody.fst.fst := Sigma.ext tags (heq_of_eq matrices)
  exact congrArg (fun choice => Sigma.mk firstAssignment choice) choices

end ReducibleFlow.Formal

