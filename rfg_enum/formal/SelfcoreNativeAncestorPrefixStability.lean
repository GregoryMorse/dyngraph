module
public import SelfcoreWholeChainCanonicalReturnRecovery

@[expose] public section

/-! Actual native suffixes preserve every common ancestor prefix independently
of the deeper initial frame. This identifies intermediate return boundaries
inside the complete source-ordered canonical frame. -/
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_WHOLE_native_chain_common_ancestor_prefix_exact
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (leftDepth rightDepth : Nat)
    (left : TowerPhysicalAncestorFrame (selfcoreNativeChainOriginalBodyMarkedState state) leftDepth)
    (right : TowerPhysicalAncestorFrame (selfcoreNativeChainOriginalBodyMarkedState state) rightDepth)
    (common : Nat)
    (agree : ∀ i,i≤common → left.region i=right.region i ∧ left.header i=right.header i) :
    ∀ i,i≤common+levels.length →
      (selfcoreLiteralWholeChainBodyAncestorFrame levels state code leftDepth left).region i=
        (selfcoreLiteralWholeChainBodyAncestorFrame levels state code rightDepth right).region i ∧
      (selfcoreLiteralWholeChainBodyAncestorFrame levels state code leftDepth left).header i=
        (selfcoreLiteralWholeChainBodyAncestorFrame levels state code rightDepth right).header i := by
  induction levels generalizing leftDepth rightDepth common with
  | nil => exact agree
  | cons level remaining ih =>
    let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
    let firstLeft := selfcoreLiteralMAncestorFramePrepend level remaining state code.fst left
    let firstRight := selfcoreLiteralMAncestorFramePrepend level remaining state code.fst right
    have firstAgree : ∀ i,i≤common+1 → firstLeft.region i=firstRight.region i ∧ firstLeft.header i=firstRight.header i := by
      intro i bound
      cases i with
      | zero => exact ⟨firstLeft.initial.trans firstRight.initial.symm,firstLeft.initialHeader.trans firstRight.initialHeader.symm⟩
      | succ i =>
        have earlier := agree i (by omega)
        dsimp only [firstLeft,firstRight,selfcoreLiteralMAncestorFramePrepend,canonicalBodyAncestorFramePrepend]
        simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
        exact ⟨congrArg (canonicalBodyRegionImage (selfcoreLiteralNativeChainCanonicalChildGraphIso level remaining state code.fst)) earlier.1,
          congrArg (fun a => ((selfcoreLiteralNativeChainCanonicalChildGraphIso level remaining state code.fst).forward a).val) earlier.2⟩
    intro i bound
    change (selfcoreLiteralWholeChainBodyAncestorFrame remaining next code.snd (leftDepth+1) firstLeft).region i=
      (selfcoreLiteralWholeChainBodyAncestorFrame remaining next code.snd (rightDepth+1) firstRight).region i ∧
      (selfcoreLiteralWholeChainBodyAncestorFrame remaining next code.snd (leftDepth+1) firstLeft).header i=
      (selfcoreLiteralWholeChainBodyAncestorFrame remaining next code.snd (rightDepth+1) firstRight).header i
    exact ih next code.snd (leftDepth+1) (rightDepth+1) firstLeft firstRight (common+1) firstAgree i
      (by simp only [List.length_cons] at bound; omega)

theorem selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (code : SelfcoreLiteralNativeChainCode (level::remaining) state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce (level::remaining) state code).carrier //
        (selfcoreLiteralNativeChainProduce (level::remaining) state code).returned.graph.val (some a) none} (fun _ => True)) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
  ∀ i,i≤remaining.length+1 →
    (selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state code size primitive matrix).region i=
      (selfcoreLiteralWholeFinalAAncestorFrame remaining next code.snd size primitive matrix).region i ∧
    (selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state code size primitive matrix).header i=
      (selfcoreLiteralWholeFinalAAncestorFrame remaining next code.snd size primitive matrix).header i := by
  let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
  let first := selfcoreLiteralMAncestorFramePrepend level remaining state code.fst
    (towerAncestorRootFrame (selfcoreNativeChainOriginalBodyMarkedState state))
  let start := towerAncestorRootFrame (selfcoreNativeChainOriginalBodyMarkedState next)
  have initial : ∀ i,i≤0 → first.region i=start.region i ∧ first.header i=start.header i := by
    intro i bound
    have zero : i=0 := by omega
    subst i
    exact ⟨first.initial.trans start.initial.symm,first.initialHeader.trans start.initialHeader.symm⟩
  have inner := selfcore_WHOLE_native_chain_common_ancestor_prefix_exact remaining next code.snd 1 0 first start 0 initial
  let final := selfcoreLiteralNativeChainProduce remaining next code.snd
  let h : Fin (size+2) := ⟨0,by omega⟩
  let child : Fin (size+2) := ⟨1,by omega⟩
  have different : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  let iso := selfcoreCountedACanonicalChildGraphIso h child (finListing (size+2))
    final.vertices final.point primitive final.returned different matrix
  change ∀ i,i≤remaining.length+1 →
    (selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state code size primitive matrix).region i=
      (selfcoreLiteralWholeFinalAAncestorFrame remaining next code.snd size primitive matrix).region i ∧
    (selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state code size primitive matrix).header i=
      (selfcoreLiteralWholeFinalAAncestorFrame remaining next code.snd size primitive matrix).header i
  intro i bound
  cases i with
  | zero =>
    let full := selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state code size primitive matrix
    let suffix := selfcoreLiteralWholeFinalAAncestorFrame remaining next code.snd size primitive matrix
    exact ⟨full.initial.trans suffix.initial.symm,full.initialHeader.trans suffix.initialHeader.symm⟩
  | succ i =>
    have before := inner i (by omega)
    dsimp only [selfcoreLiteralWholeFinalAAncestorFrame,selfcoreLiteralFinalAAncestorFramePrepend,canonicalBodyAncestorFramePrepend]
    simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
    exact ⟨congrArg (canonicalBodyRegionImage iso) before.1,
      congrArg (fun a => (iso.forward a).val) before.2⟩

theorem selfcore_actual_M_COMPLETE_canonical_prefix_outside_shots_iff_source_retained
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (code : SelfcoreLiteralNativeChainCode (level::remaining) state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce (level::remaining) state code).carrier //
        (selfcoreLiteralNativeChainProduce (level::remaining) state code).returned.graph.val (some a) none} (fun _ => True))
    (a : {a : state.carrier // state.returned.graph.val (some a) none}) :
  let final := selfcoreLiteralNativeChainProduce (level::remaining) state code
  let h : Fin (size+2) := ⟨0,by omega⟩
  let child : Fin (size+2) := ⟨1,by omega⟩
  let different : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  let graph := selfcoreIndependentCountedAGraph h child (finListing (size+2)) final.vertices final.point primitive final.returned different matrix
  let frame := selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state code size primitive matrix
  (∃ v : SelfcoreNativeOneChildCarrier (Fin (size+2)) child final.carrier,
    ¬ frame.region (remaining.length+1) v ∧
      graph.val (Sum.inr (selfcoreWholeChainOriginalEmbedding (level::remaining) state code a.val)) v) ↔
    (state.assignment a).val<remaining.length+1 := by
  let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
  have outside := selfcore_WHOLE_final_A_ALL_original_canonical_terminal_outside_shots_exact
    remaining next code.snd size primitive matrix
    (selfcoreLiteralNativeChainOldEmbedding level remaining state code.fst a.val)
  have commonPrefix := (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact
    level remaining state code size primitive matrix (remaining.length+1) (Nat.le_refl _)).1
  dsimp only at outside
  rw [← commonPrefix] at outside
  exact outside.trans (selfcore_literal_M_actual_source_tag_return_peeling_and_settled_exit
    level remaining state code.fst a).1

theorem selfcore_actual_M_SETTLED_original_shooter_first_ancestor_layer_exact
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (code : SelfcoreLiteralNativeChainCode (level::remaining) state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce (level::remaining) state code).carrier //
        (selfcoreLiteralNativeChainProduce (level::remaining) state code).returned.graph.val (some a) none} (fun _ => True))
    (a : {a : state.carrier // state.returned.graph.val (some a) none})
    (settled : (state.assignment a).val=remaining.length+1) :
  let final := selfcoreLiteralNativeChainProduce (level::remaining) state code
  let h : Fin (size+2) := ⟨0,by omega⟩
  let child : Fin (size+2) := ⟨1,by omega⟩
  let different : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  let graph := selfcoreIndependentCountedAGraph h child (finListing (size+2)) final.vertices final.point primitive final.returned different matrix
  let frame := selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state code size primitive matrix
  (∃ v : SelfcoreNativeOneChildCarrier (Fin (size+2)) child final.carrier,
    frame.region (remaining.length+1) v ∧ ¬ frame.region (remaining.length+2) v ∧
      graph.val (Sum.inr (selfcoreWholeChainOriginalEmbedding (level::remaining) state code a.val)) v) ∧
    (∀ i,i<remaining.length+1 → ∀ v,¬ frame.region (i+1) v →
      ¬ graph.val (Sum.inr (selfcoreWholeChainOriginalEmbedding (level::remaining) state code a.val)) v) := by
  let final := selfcoreLiteralNativeChainProduce (level::remaining) state code
  let h : Fin (size+2) := ⟨0,by omega⟩
  let child : Fin (size+2) := ⟨1,by omega⟩
  have different : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  let graph := selfcoreIndependentCountedAGraph h child (finListing (size+2)) final.vertices final.point primitive final.returned different matrix
  let frame := selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state code size primitive matrix
  let ambient := selfcoreCountedAOriginalMarkedState h child (finListing (size+2)) final.vertices final.point
    primitive final.returned different matrix final.mark
  let source : SelfcoreNativeOneChildCarrier (Fin (size+2)) child final.carrier := Sum.inr (selfcoreWholeChainOriginalEmbedding (level::remaining) state code a.val)
  have boundary := selfcore_actual_M_COMPLETE_canonical_prefix_outside_shots_iff_source_retained
    level remaining state code size primitive matrix a
  have absent : ¬ ∃ v,¬ frame.region (remaining.length+1) v ∧ graph.val source v := by
    intro hit
    have earlier := boundary.mp hit
    omega
  have allOutside := selfcore_WHOLE_final_A_ALL_original_canonical_terminal_outside_shots_exact
    (level::remaining) state code size primitive matrix a.val
  obtain ⟨v,outside,edge⟩ := allOutside.mpr a.property
  have inside : frame.region (remaining.length+1) v := by
    by_cases member : frame.region (remaining.length+1) v
    · exact member
    · exact False.elim (absent ⟨v,member,edge⟩)
  constructor
  · exact ⟨v,inside,outside,edge⟩
  · intro i before v out edge
    have exterior : ¬ frame.region (remaining.length+1) v := by
      intro member
      exact out (tower_ancestor_frame_nested ambient frame (i+1) (remaining.length+1)
        (by omega) (by simp only [List.length_cons]; omega) v member)
    exact absent ⟨v,exterior,edge⟩

end ReducibleFlow.Formal

