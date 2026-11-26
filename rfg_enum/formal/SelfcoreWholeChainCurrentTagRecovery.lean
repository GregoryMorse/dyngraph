module
public import SelfcoreWholeChainFixedAncestorRegions
public import SelfcoreActualMTaggedMinimumRecovery

@[expose] public section

/-! Current M shooter coordinates are independent of all native choices.
The graph-only physical minimum getter recovers their actual assignments. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreFixedPhysicalCurrentMOuterPoint
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel) (C : Type) (size : Nat)
    (q : Fin (selfcoreLiteralMLevelKey level).1) :
    SelfcoreFixedPhysicalOuterCarrier (level::remaining) C size :=
  .inr (selfcoreFixedPhysicalSeedEmbedding remaining (.inl (selfcoreFixedPhysicalMCurrentAtom level q)))

theorem selfcore_WHOLE_fixed_physical_ALL_first_current_M_coordinates_exact
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (code : SelfcoreLiteralNativeChainCode (level::remaining) state) (size : Nat)
    (q : Fin (selfcoreLiteralMLevelKey level).1) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
  let row := (selfcoreLiteralMNextTaggedShooterLabels level remaining state code.fst).forward (.inl q)
  (selfcoreWHOLEChainFixedOuterPhysicalLabels (level::remaining) state code size).forward
    (.inr (selfcoreWholeChainOriginalEmbedding remaining next code.snd row.val))=
      selfcoreFixedPhysicalCurrentMOuterPoint level remaining state.carrier size q := by
  intro next row
  let labels := selfcoreFixedPhysicalChainSeedRelabel remaining
    (selfcoreActualMFixedPhysicalLabels level remaining state code.fst)
  have old := selfcore_WHOLE_fixed_physical_labels_ALL_original_seed_coordinates_exact remaining next code.snd row.val
  have forward := (congrArg labels.forward old).trans
    (selfcore_fixed_physical_chain_seed_relabel_ALL_seed_coordinates_exact remaining
      (selfcoreActualMFixedPhysicalLabels level remaining state code.fst) row.val)
  have current := selfcore_actual_M_fixed_physical_ALL_current_shooter_coordinates_exact level remaining state code.fst q
  exact congrArg Sum.inr (forward.trans (congrArg (selfcoreFixedPhysicalSeedEmbedding remaining) current))

theorem selfcore_WHOLE_fixed_graph_minimum_recovers_ALL_first_current_M_tags
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (code : SelfcoreLiteralNativeChainCode (level::remaining) state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements
      (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce (level::remaining) state code).carrier //
        (selfcoreLiteralNativeChainProduce (level::remaining) state code).returned.graph.val (some a) none} (fun _ => True))
    (q : Fin (selfcoreLiteralMLevelKey level).1) :
  selfcoreFixedPhysicalMinimumExit (level::remaining) size
    (selfcoreLiteralWHOLEFixedPhysicalOuterGraph (level::remaining) state code size primitive matrix).val
    (selfcoreFixedPhysicalCurrentMOuterPoint level remaining state.carrier size q)=
      some ⟨(code.fst.fst q).val,by have bound := (code.fst.fst q).isLt; simp only [List.length_cons]; omega⟩ := by
  let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
  let row := (selfcoreLiteralMNextTaggedShooterLabels level remaining state code.fst).forward (.inl q)
  let physical : SelfcoreNativeOneChildCarrier (Fin (size+2)) (⟨1,by omega⟩ : Fin (size+2))
      (selfcoreLiteralNativeChainProduce (level::remaining) state code).carrier :=
    Sum.inr (selfcoreWholeChainOriginalEmbedding remaining next code.snd row.val)
  have moved := selfcore_WHOLE_actual_final_A_minimum_fixed_physical_exact (level::remaining) state code size primitive matrix physical
  have native := selfcore_actual_M_ALL_introduced_retained_source_rows_COMPLETE_minimum_getter level remaining state code size primitive matrix (.inl q)
  have coordinates := selfcore_WHOLE_fixed_physical_ALL_first_current_M_coordinates_exact level remaining state code size q
  have translated := congrArg (selfcoreFixedPhysicalMinimumExit (level::remaining) size
    (selfcoreLiteralWHOLEFixedPhysicalOuterGraph (level::remaining) state code size primitive matrix).val) coordinates
  exact translated.symm.trans (moved.symm.trans native)

theorem selfcore_WHOLE_fixed_seed_graph_minimum_recovers_ALL_first_current_M_tags {parts : Nat}
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (seed : SelfcoreNativeChainState parts) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (code : SelfcoreLiteralNativeSeedWholeMatrixCode (level::remaining) seed
      (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
    (q : Fin (selfcoreLiteralMLevelKey level).1) :
  selfcoreFixedPhysicalMinimumExit (level::remaining) size
    (selfcoreNativeWholeSeedFixedPhysicalGraphMap (level::remaining) seed size primitive code).val
    (selfcoreFixedPhysicalCurrentMOuterPoint level remaining seed.carrier size q)=
      some ⟨(code.snd.fst.fst.fst q).val,by
        have bound := (code.snd.fst.fst.fst q).isLt; simp only [List.length_cons]; omega⟩ :=
  selfcore_WHOLE_fixed_graph_minimum_recovers_ALL_first_current_M_tags level remaining
    (selfcoreNativeSeedRetag seed ((level::remaining).length+1) code.fst) code.snd.fst size primitive code.snd.snd q

theorem selfcore_WHOLE_fixed_seed_graph_equality_forces_ALL_first_current_M_tags_equal {parts : Nat}
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (seed : SelfcoreNativeChainState parts) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (first second : SelfcoreLiteralNativeSeedWholeMatrixCode (level::remaining) seed
      (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
    (same : selfcoreNativeWholeSeedFixedPhysicalGraphMap (level::remaining) seed size primitive first=
      selfcoreNativeWholeSeedFixedPhysicalGraphMap (level::remaining) seed size primitive second) :
  first.snd.fst.fst.fst=second.snd.fst.fst.fst := by
  funext q
  have firstTag := selfcore_WHOLE_fixed_seed_graph_minimum_recovers_ALL_first_current_M_tags level remaining seed size primitive first q
  have secondTag := selfcore_WHOLE_fixed_seed_graph_minimum_recovers_ALL_first_current_M_tags level remaining seed size primitive second q
  have moved := congrArg (fun graph => selfcoreFixedPhysicalMinimumExit (level::remaining) size graph.val
    (selfcoreFixedPhysicalCurrentMOuterPoint level remaining seed.carrier size q)) same
  have equal := Option.some.inj (firstTag.symm.trans (moved.trans secondTag))
  exact Fin.ext (congrArg (fun tag : Fin ((level::remaining).length+1) => tag.val) equal)

end ReducibleFlow.Formal

