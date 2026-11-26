module
public import SelfcoreActualMTaggedMinimumRecovery
public import StandaloneValidHeaderSelfcorePackedDigits
public import SelfcorePhysicalHistogramUpdate

@[expose] public section

/-! Complete original-arc minimum histogram and packed representations for
actual M native row populations, with every bin and source row preserved. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreActualMCanonicalMinimumHistogram
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (code : SelfcoreLiteralNativeChainCode (level::remaining) state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce (level::remaining) state code).carrier //
        (selfcoreLiteralNativeChainProduce (level::remaining) state code).returned.graph.val (some a) none} (fun _ => True))
 : List Nat :=
  let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
  let final := selfcoreLiteralNativeChainProduce (level::remaining) state code
  let h : Fin (size+2) := ⟨0,by omega⟩
  let child : Fin (size+2) := ⟨1,by omega⟩
  let different : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  let ambient := selfcoreCountedAOriginalMarkedState h child (finListing (size+2)) final.vertices final.point
    primitive final.returned different matrix final.mark
  let frame := selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state code size primitive matrix
  (finListing (remaining.length+1)).elements.map (fun i =>
    selectionSize (subtypeListing next.vertices (fun a => next.returned.graph.val (some a) none)).elements
      (fun a => towerPhysicalMinimumExit ambient frame
        (Sum.inr (selfcoreWholeChainOriginalEmbedding remaining next code.snd a.val))=
          some ⟨i.val,by have bound := i.isLt; simp only [List.length_cons]; omega⟩))

theorem selfcore_actual_M_WHOLE_canonical_histogram_equals_native_assignment_histogram
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (code : SelfcoreLiteralNativeChainCode (level::remaining) state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce (level::remaining) state code).carrier //
        (selfcoreLiteralNativeChainProduce (level::remaining) state code).returned.graph.val (some a) none} (fun _ => True))
 :
  let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
  selfcoreActualMCanonicalMinimumHistogram level remaining state code size primitive matrix=
    selfcorePhysicalHistogram (subtypeListing next.vertices (fun a => next.returned.graph.val (some a) none))
      (remaining.length+1) next.assignment := by
  unfold selfcoreActualMCanonicalMinimumHistogram selfcorePhysicalHistogram
  apply List.map_congr_left
  intro i _
  simp only [tagFiberListing,TagFiber]
  rw [selection_size_listing]
  apply congrArg (selectionSize _)
  funext a
  apply propext
  rw [selfcore_actual_M_ALL_next_shooter_COMPLETE_minimum_getter]
  simp only [Option.some.injEq,Fin.ext_iff]

theorem selfcore_actual_M_WHOLE_canonical_histogram_exact_source_merge
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (code : SelfcoreLiteralNativeChainCode (level::remaining) state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce (level::remaining) state code).carrier //
        (selfcoreLiteralNativeChainProduce (level::remaining) state code).returned.graph.val (some a) none} (fun _ => True))
 :
  selfcoreActualMCanonicalMinimumHistogram level remaining state code size primitive matrix=
    List.zipWith (·+·)
      (selfcorePhysicalHistogram (finListing (selfcoreLiteralMLevelKey level).1) (remaining.length+1) code.fst.fst)
      (selfcorePhysicalHistogram (subtypeListing
        (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none))
        (fun a => (state.assignment a).val<remaining.length+1)) (remaining.length+1)
        (selfcorePhysicalReverseRetainedAssignment (remaining.length+1) state.assignment)) := by
  unfold selfcoreActualMCanonicalMinimumHistogram selfcorePhysicalHistogram
  rw [List.zipWith_map,List.zipWith_self]
  apply List.map_congr_left
  intro i _
  have bin := selfcore_actual_M_COMPLETE_native_minimum_histogram_exact_source_rows level remaining state code size primitive matrix
    ⟨i.val,by have bound := i.isLt; simp only [List.length_cons]; omega⟩
  simp only [tagFiberListing,TagFiber]
  rw [selection_size_listing,selection_size_listing]
  simpa only [Fin.ext_iff,selfcorePhysicalReverseRetainedAssignment] using bin

theorem selfcore_actual_M_WHOLE_original_histogram_PACK_DECODE_SUM_exact
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (code : SelfcoreLiteralNativeChainCode (level::remaining) state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce (level::remaining) state code).carrier //
        (selfcoreLiteralNativeChainProduce (level::remaining) state code).returned.graph.val (some a) none} (fun _ => True))
    (base : Nat)
    (budget : (subtypeListing (selfcoreLiteralNativeChainAdvance level remaining state code.fst).vertices
      (fun a => (selfcoreLiteralNativeChainAdvance level remaining state code.fst).returned.graph.val (some a) none)).elements.length<base) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
  let current := selfcorePhysicalHistogram (finListing (selfcoreLiteralMLevelKey level).1) (remaining.length+1) code.fst.fst
  let retained := selfcorePhysicalHistogram (subtypeListing
    (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none))
    (fun a => (state.assignment a).val<remaining.length+1)) (remaining.length+1)
    (selfcorePhysicalReverseRetainedAssignment (remaining.length+1) state.assignment)
  let packed := standaloneValidHeaderSelfcorePackLoop base current+standaloneValidHeaderSelfcorePackLoop base retained
  standaloneValidHeaderSelfcorePackLoop base (selfcoreActualMCanonicalMinimumHistogram level remaining state code size primitive matrix)=packed ∧
    standaloneValidHeaderSelfcoreDecode base (remaining.length+1) packed=
      selfcoreActualMCanonicalMinimumHistogram level remaining state code size primitive matrix ∧
    standaloneValidHeaderSelfcoreDigitSumLoop base (remaining.length+1) packed 0=
      (subtypeListing next.vertices (fun a => next.returned.graph.val (some a) none)).elements.length := by
  let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
  let nextRows := subtypeListing next.vertices (fun a => next.returned.graph.val (some a) none)
  let currentRows := finListing (selfcoreLiteralMLevelKey level).1
  let retainedRows := subtypeListing (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none))
    (fun a => (state.assignment a).val<remaining.length+1)
  let current := selfcorePhysicalHistogram currentRows (remaining.length+1) code.fst.fst
  let retained := selfcorePhysicalHistogram retainedRows (remaining.length+1)
    (selfcorePhysicalReverseRetainedAssignment (remaining.length+1) state.assignment)
  let whole := selfcoreActualMCanonicalMinimumHistogram level remaining state code size primitive matrix
  let packed := standaloneValidHeaderSelfcorePackLoop base current+standaloneValidHeaderSelfcorePackLoop base retained
  have merge : whole=List.zipWith (·+·) current retained :=
    selfcore_actual_M_WHOLE_canonical_histogram_exact_source_merge level remaining state code size primitive matrix
  have currentLength : current.length=remaining.length+1 := by simp only [current,selfcorePhysicalHistogram,List.length_map,fin_listing_length]
  have retainedLength : retained.length=remaining.length+1 := by simp only [retained,selfcorePhysicalHistogram,List.length_map,fin_listing_length]
  have currentTotal : current.sum=currentRows.elements.length := color_population_vector_total currentRows (finListing (remaining.length+1)) code.fst.fst
  have retainedTotal : retained.sum=retainedRows.elements.length := color_population_vector_total retainedRows (finListing (remaining.length+1))
    (selfcorePhysicalReverseRetainedAssignment (remaining.length+1) state.assignment)
  let labels := selfcoreLiteralMNextTaggedShooterLabels level remaining state code.fst
  have counts := bijection_listing_length (sumListing currentRows retainedRows) nextRows
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have sameCount : currentRows.elements.length+retainedRows.elements.length=nextRows.elements.length := by
    simpa only [sumListing,List.length_append,List.length_map] using counts
  have capacity : current.sum+retained.sum<base := by rw [currentTotal,retainedTotal,sameCount]; exact budget
  have total : whole.sum=nextRows.elements.length := by
    exact (congrArg List.sum (selfcore_actual_M_WHOLE_canonical_histogram_equals_native_assignment_histogram
      level remaining state code size primitive matrix)).trans
      (color_population_vector_total nextRows (finListing (remaining.length+1)) next.assignment)
  have packedExact : standaloneValidHeaderSelfcorePackLoop base whole=packed := by
    rw [merge]
    simp only [packed,standalone_valid_header_selfcore_pack_actual_place_loop]
    exact standalone_valid_header_selfcore_packed_add_exact base current retained (currentLength.trans retainedLength.symm)
  have decoded : standaloneValidHeaderSelfcoreDecode base (remaining.length+1) packed=whole := by
    change standaloneValidHeaderSelfcoreDecode base (remaining.length+1)
      (standaloneValidHeaderSelfcorePackLoop base current+standaloneValidHeaderSelfcorePackLoop base retained)=whole
    rw [standalone_valid_header_selfcore_pack_actual_place_loop,standalone_valid_header_selfcore_pack_actual_place_loop,
      ← currentLength,standalone_valid_header_selfcore_packed_add_no_carry_decode base current retained (currentLength.trans retainedLength.symm) capacity,← merge]
  refine ⟨packedExact,decoded,?_⟩
  rw [standalone_valid_header_selfcore_actual_divmod_digit_sum_loop,decoded,Nat.zero_add]
  exact total

end ReducibleFlow.Formal

