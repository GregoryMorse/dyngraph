module
public import SelfcoreWholeChainSourceMinimumRecovery

@[expose] public section

/-! Every ACTUAL M next-shooter row, including introduced primitive rows,
retains its exact source assignment in the COMPLETE original ancestor getter. -/
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_actual_M_ALL_next_shooter_COMPLETE_minimum_getter
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (code : SelfcoreLiteralNativeChainCode (level::remaining) state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce (level::remaining) state code).carrier //
        (selfcoreLiteralNativeChainProduce (level::remaining) state code).returned.graph.val (some a) none} (fun _ => True))
    (a : {a : (selfcoreLiteralNativeChainAdvance level remaining state code.fst).carrier //
      (selfcoreLiteralNativeChainAdvance level remaining state code.fst).returned.graph.val (some a) none}) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
  let final := selfcoreLiteralNativeChainProduce (level::remaining) state code
  let h : Fin (size+2) := ⟨0,by omega⟩
  let child : Fin (size+2) := ⟨1,by omega⟩
  let different : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  let ambient := selfcoreCountedAOriginalMarkedState h child (finListing (size+2)) final.vertices final.point
    primitive final.returned different matrix final.mark
  let frame := selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state code size primitive matrix
  towerPhysicalMinimumExit ambient frame (Sum.inr (selfcoreWholeChainOriginalEmbedding remaining next code.snd a.val))=
    some ⟨(next.assignment a).val,by have bound := (next.assignment a).isLt; simp only [List.length_cons]; omega⟩ := by
  let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
  let final := selfcoreLiteralNativeChainProduce (level::remaining) state code
  let h : Fin (size+2) := ⟨0,by omega⟩
  let child : Fin (size+2) := ⟨1,by omega⟩
  have different : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  let ambient := selfcoreCountedAOriginalMarkedState h child (finListing (size+2)) final.vertices final.point
    primitive final.returned different matrix final.mark
  let frame := selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state code size primitive matrix
  let suffix := selfcoreLiteralWholeFinalAAncestorFrame remaining next code.snd size primitive matrix
  let source : SelfcoreNativeOneChildCarrier (Fin (size+2)) child final.carrier :=
    Sum.inr (selfcoreWholeChainOriginalEmbedding remaining next code.snd a.val)
  have suffixThreshold := selfcore_WHOLE_actual_canonical_prefix_exits_iff_original_source_tag remaining next code.snd size primitive matrix a
  have threshold : ∀ (j : Nat) (_ : j≤remaining.length+1),
      (∃ v,¬ frame.region j v ∧ ambient.relation source v) ↔ (next.assignment a).val<j := by
    intro j bound
    have tail : (∃ v,¬ suffix.region j v ∧ ambient.relation source v) ↔ (next.assignment a).val<j := suffixThreshold j bound
    have common := (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state code size primitive matrix j bound).1
    rw [← common] at tail
    exact tail
  have bound := (next.assignment a).isLt
  obtain ⟨i,found,_⟩ := (tower_physical_minimum_prefix ambient frame source (remaining.length+1) (by simp only [List.length_cons]; omega)).mpr
    ((threshold (remaining.length+1) (Nat.le_refl _)).mpr bound)
  have noEarlier : ¬ i.val<(next.assignment a).val := by
    intro before
    have exited := (tower_physical_minimum_prefix ambient frame source (next.assignment a).val (by simp only [List.length_cons]; omega)).mp ⟨i,found,before⟩
    have impossible := (threshold (next.assignment a).val (by omega)).mp exited
    omega
  have beforeNext : i.val<(next.assignment a).val+1 := by
    obtain ⟨other,alsoFound,before⟩ := (tower_physical_minimum_prefix ambient frame source ((next.assignment a).val+1) (by simp only [List.length_cons]; omega)).mpr
      ((threshold ((next.assignment a).val+1) (by omega)).mpr (Nat.lt_succ_self _))
    have same : i=other := Option.some.inj (found.symm.trans alsoFound)
    exact (congrArg Fin.val same) ▸ before
  have same : i=⟨(next.assignment a).val,by simp only [List.length_cons]; omega⟩ := Fin.ext (by change i.val=(next.assignment a).val; omega)
  exact found.trans (congrArg some same)

theorem selfcore_actual_M_ALL_introduced_retained_source_rows_COMPLETE_minimum_getter
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (code : SelfcoreLiteralNativeChainCode (level::remaining) state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce (level::remaining) state code).carrier //
        (selfcoreLiteralNativeChainProduce (level::remaining) state code).returned.graph.val (some a) none} (fun _ => True))
    (source : Sum (Fin (selfcoreLiteralMLevelKey level).1)
      {a : {a : state.carrier // state.returned.graph.val (some a) none} // (state.assignment a).val<remaining.length+1}) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
  let final := selfcoreLiteralNativeChainProduce (level::remaining) state code
  let h : Fin (size+2) := ⟨0,by omega⟩
  let child : Fin (size+2) := ⟨1,by omega⟩
  let different : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  let ambient := selfcoreCountedAOriginalMarkedState h child (finListing (size+2)) final.vertices final.point
    primitive final.returned different matrix final.mark
  let frame := selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state code size primitive matrix
  let row := (selfcoreLiteralMNextTaggedShooterLabels level remaining state code.fst).forward source
  let tag := Sum.elim code.fst.fst (selfcorePhysicalReverseRetainedAssignment (remaining.length+1) state.assignment) source
  towerPhysicalMinimumExit ambient frame (Sum.inr (selfcoreWholeChainOriginalEmbedding remaining next code.snd row.val))=
    some ⟨tag.val,by have bound := tag.isLt; simp only [List.length_cons]; omega⟩ := by
  have getter := selfcore_actual_M_ALL_next_shooter_COMPLETE_minimum_getter level remaining state code size primitive matrix
    ((selfcoreLiteralMNextTaggedShooterLabels level remaining state code.fst).forward source)
  simpa only [selfcore_literal_M_ALL_actual_next_tagged_shooter_assignments] using getter

theorem selfcore_actual_M_COMPLETE_native_minimum_histogram_exact_source_rows
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (code : SelfcoreLiteralNativeChainCode (level::remaining) state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce (level::remaining) state code).carrier //
        (selfcoreLiteralNativeChainProduce (level::remaining) state code).returned.graph.val (some a) none} (fun _ => True))
    (j : Fin ((level::remaining).length+1)) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
  let final := selfcoreLiteralNativeChainProduce (level::remaining) state code
  let h : Fin (size+2) := ⟨0,by omega⟩
  let child : Fin (size+2) := ⟨1,by omega⟩
  let different : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  let ambient := selfcoreCountedAOriginalMarkedState h child (finListing (size+2)) final.vertices final.point
    primitive final.returned different matrix final.mark
  let frame := selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state code size primitive matrix
  selectionSize (subtypeListing next.vertices (fun a => next.returned.graph.val (some a) none)).elements
    (fun a => towerPhysicalMinimumExit ambient frame
      (Sum.inr (selfcoreWholeChainOriginalEmbedding remaining next code.snd a.val))=some j)=
    selectionSize (finListing (selfcoreLiteralMLevelKey level).1).elements (fun q => (code.fst.fst q).val=j.val) +
    selectionSize (subtypeListing
      (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none))
      (fun a => (state.assignment a).val<remaining.length+1)).elements
      (fun a => (state.assignment a.val).val=j.val) := by
  let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
  let final := selfcoreLiteralNativeChainProduce (level::remaining) state code
  let h : Fin (size+2) := ⟨0,by omega⟩
  let child : Fin (size+2) := ⟨1,by omega⟩
  have different : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  let ambient := selfcoreCountedAOriginalMarkedState h child (finListing (size+2)) final.vertices final.point
    primitive final.returned different matrix final.mark
  let frame := selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state code size primitive matrix
  let introduced := finListing (selfcoreLiteralMLevelKey level).1
  let retained := subtypeListing (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none))
    (fun a => (state.assignment a).val<remaining.length+1)
  let leftMarks := fun q : Fin (selfcoreLiteralMLevelKey level).1 => (code.fst.fst q).val=j.val
  let rightMarks := fun a : {a : {a : state.carrier // state.returned.graph.val (some a) none} // (state.assignment a).val<remaining.length+1} =>
    (state.assignment a.val).val=j.val
  let first := Sum.elim leftMarks rightMarks
  let second := fun a : {a : next.carrier // next.returned.graph.val (some a) none} =>
    towerPhysicalMinimumExit ambient frame (Sum.inr (selfcoreWholeChainOriginalEmbedding remaining next code.snd a.val))=some j
  let labels := selfcoreLiteralMNextTaggedShooterLabels level remaining state code.fst
  have marks : ∀ source,second (labels.forward source) ↔ first source := by
    intro source
    have getter := selfcore_actual_M_ALL_introduced_retained_source_rows_COMPLETE_minimum_getter
      level remaining state code size primitive matrix source
    change towerPhysicalMinimumExit ambient frame
      (Sum.inr (selfcoreWholeChainOriginalEmbedding remaining next code.snd (labels.forward source).val))=some j ↔ first source
    rw [getter]
    simp only [Option.some.injEq,Fin.ext_iff]
    cases source <;> exact Iff.rfl
  have same := selection_size_marked_relabel (sumListing introduced retained)
    (subtypeListing next.vertices (fun a => next.returned.graph.val (some a) none)) labels first second marks
  exact same.symm.trans (selection_size_marked_sum introduced retained leftMarks rightMarks)

end ReducibleFlow.Formal

