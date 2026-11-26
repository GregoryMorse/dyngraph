module
public import SelfcoreWholeChainOriginalReturnRealization
public import SelfcoreLiteralNativeAncestorFrames

@[expose] public section

/-! The full original return graph recovered through an arbitrary actual
native chain lives on the accepted canonical ancestor frame's terminal cell.
The terminal outside-shot union is exact on ALL original physical sources. -/
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_WHOLE_final_A_original_return_region_is_canonical_terminal
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True)) :
  let h : Fin (size+2) := ⟨0,by omega⟩
  let child : Fin (size+2) := ⟨1,by omega⟩
  let different : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  (selfcoreWholeChainFinalAPhysicalReturnRealization h child (finListing (size+2)) primitive different levels state code matrix).region=
    (selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix).region (levels.length+1) := by
  let final := selfcoreLiteralNativeChainProduce levels state code
  let h : Fin (size+2) := ⟨0,by omega⟩
  let child : Fin (size+2) := ⟨1,by omega⟩
  have different : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  let actual := selfcoreWholeChainFinalAPhysicalReturnRealization h child (finListing (size+2)) primitive different levels state code matrix
  let frame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
  have terminal := (selfcore_literal_WHOLE_final_A_frame_exact_source_length_terminal_and_entry levels state code size primitive matrix).1
  funext v
  apply propext
  change actual.region v ↔ frame.region (levels.length+1) v
  rw [terminal]
  exact selfcore_WHOLE_final_A_return_realization_ENTIRE_original_carrier_exact h child (finListing (size+2)) primitive different levels state code matrix v

theorem selfcore_WHOLE_final_A_ALL_original_canonical_terminal_outside_shots_exact
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True)) (a : state.carrier) :
  let final := selfcoreLiteralNativeChainProduce levels state code
  let h : Fin (size+2) := ⟨0,by omega⟩
  let child : Fin (size+2) := ⟨1,by omega⟩
  let different : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  let graph := selfcoreIndependentCountedAGraph h child (finListing (size+2)) final.vertices final.point primitive final.returned different matrix
  let frame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
  (∃ v : SelfcoreNativeOneChildCarrier (Fin (size+2)) child final.carrier,
    ¬ frame.region (levels.length+1) v ∧ graph.val (Sum.inr (selfcoreWholeChainOriginalEmbedding levels state code a)) v) ↔
      state.returned.graph.val (some a) none := by
  let final := selfcoreLiteralNativeChainProduce levels state code
  let h : Fin (size+2) := ⟨0,by omega⟩
  let child : Fin (size+2) := ⟨1,by omega⟩
  have different : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  let actual := selfcoreWholeChainFinalAPhysicalReturnRealization h child (finListing (size+2)) primitive different levels state code matrix
  let frame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
  have outside := selfcore_WHOLE_final_A_return_realization_ALL_original_outside_shots_exact h child (finListing (size+2)) primitive different levels state code matrix a
  have regions := selfcore_WHOLE_final_A_original_return_region_is_canonical_terminal levels state code size primitive matrix
  change (∃ v,¬ actual.region v ∧ (selfcoreIndependentCountedAGraph h child (finListing (size+2)) final.vertices final.point primitive final.returned different matrix).val
    (Sum.inr (selfcoreWholeChainOriginalEmbedding levels state code a)) v) ↔ state.returned.graph.val (some a) none at outside
  rw [regions] at outside
  exact outside

end ReducibleFlow.Formal

