module
public import SelfcoreNativeAncestorPrefixStability
public import TowerPhysicalMinimumExit

@[expose] public section

/-! Every original native source tag is the actual first ancestor-exit index
in the complete canonical frame. Prefix exits are proved on original arcs. -/
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_WHOLE_actual_canonical_prefix_exits_iff_original_source_tag
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (a : {a : state.carrier // state.returned.graph.val (some a) none}) :
  let final := selfcoreLiteralNativeChainProduce levels state code
  let h : Fin (size+2) := ⟨0,by omega⟩
  let child : Fin (size+2) := ⟨1,by omega⟩
  let different : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  let graph := selfcoreIndependentCountedAGraph h child (finListing (size+2)) final.vertices final.point primitive final.returned different matrix
  let frame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
  ∀ (j : Nat) (_ : j≤levels.length+1),
    (∃ v : SelfcoreNativeOneChildCarrier (Fin (size+2)) child final.carrier,
      ¬ frame.region j v ∧ graph.val (Sum.inr (selfcoreWholeChainOriginalEmbedding levels state code a.val)) v) ↔
      (state.assignment a).val<j := by
  induction levels with
  | nil =>
    let h : Fin (size+2) := ⟨0,by omega⟩
    let child : Fin (size+2) := ⟨1,by omega⟩
    have different : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
    let graph := selfcoreIndependentCountedAGraph h child (finListing (size+2)) state.vertices state.point primitive state.returned different matrix
    let frame := selfcoreLiteralWholeFinalAAncestorFrame [] state code size primitive matrix
    change ∀ (j : Nat) (_ : j≤1), (∃ v,¬ frame.region j v ∧ graph.val (Sum.inr a.val) v) ↔ (state.assignment a).val<j
    intro j bounded
    have tag : (state.assignment a).val=0 := by have bound := (state.assignment a).isLt; change (state.assignment a).val<1 at bound; omega
    by_cases zero : j=0
    · subst j
      rw [frame.initial]
      constructor
      · rintro ⟨v,absent,_⟩; exact False.elim (absent trivial)
      · intro before; omega
    · have one : j=1 := by omega
      subst j
      have outside := (selfcore_WHOLE_final_A_ALL_original_canonical_terminal_outside_shots_exact [] state code size primitive matrix a.val).mpr a.property
      exact ⟨fun _ => by omega,fun _ => outside⟩
  | cons level remaining ih =>
    let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
    let final := selfcoreLiteralNativeChainProduce (level::remaining) state code
    let h : Fin (size+2) := ⟨0,by omega⟩
    let child : Fin (size+2) := ⟨1,by omega⟩
    have different : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
    let graph := selfcoreIndependentCountedAGraph h child (finListing (size+2)) final.vertices final.point primitive final.returned different matrix
    let frame := selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state code size primitive matrix
    let ambient := selfcoreCountedAOriginalMarkedState h child (finListing (size+2)) final.vertices final.point
      primitive final.returned different matrix final.mark
    let source : SelfcoreNativeOneChildCarrier (Fin (size+2)) child final.carrier :=
      Sum.inr (selfcoreWholeChainOriginalEmbedding (level::remaining) state code a.val)
    change ∀ (j : Nat) (_ : j≤(level::remaining).length+1),
      (∃ v,¬ frame.region j v ∧ graph.val source v) ↔ (state.assignment a).val<j
    intro j bounded
    by_cases last : j=(level::remaining).length+1
    · subst j
      have outside := (selfcore_WHOLE_final_A_ALL_original_canonical_terminal_outside_shots_exact (level::remaining) state code size primitive matrix a.val).mpr a.property
      exact ⟨fun _ => (state.assignment a).isLt,fun _ => outside⟩
    · have inPrefix : j≤remaining.length+1 := by simp only [List.length_cons] at bounded last; omega
      by_cases retained : (state.assignment a).val<remaining.length+1
      · let nextShooter : {x : next.carrier // next.returned.graph.val (some x) none} :=
          ⟨selfcoreLiteralNativeChainOldEmbedding level remaining state code.fst a.val,
            (selfcore_literal_M_actual_source_tag_return_peeling_and_settled_exit level remaining state code.fst a).1.mpr retained⟩
        have sameTag : (next.assignment nextShooter).val=(state.assignment a).val :=
          selfcore_literal_M_retained_ORIGINAL_physical_shooter_tag_value_exact level remaining state code.fst ⟨a,retained⟩
        let suffix := selfcoreLiteralWholeFinalAAncestorFrame remaining next code.snd size primitive matrix
        have tail : (∃ v : SelfcoreNativeOneChildCarrier (Fin (size+2)) child final.carrier,
          ¬ suffix.region j v ∧ graph.val source v) ↔ (next.assignment nextShooter).val<j :=
          ih next code.snd matrix nextShooter j inPrefix
        have sameRegion := (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state code size primitive matrix j inPrefix).1
        rw [← sameRegion,sameTag] at tail
        exact tail
      · have boundary := selfcore_actual_M_COMPLETE_canonical_prefix_outside_shots_iff_source_retained level remaining state code size primitive matrix a
        have absent : ¬ ∃ v,¬ frame.region (remaining.length+1) v ∧ graph.val source v :=
          fun hit => retained (boundary.mp hit)
        constructor
        · rintro ⟨v,outside,edge⟩
          have exterior : ¬ frame.region (remaining.length+1) v := by
            intro member
            exact outside (tower_ancestor_frame_nested ambient frame j (remaining.length+1) inPrefix
              (by simp only [List.length_cons]; omega) v member)
          exact False.elim (absent ⟨v,exterior,edge⟩)
        · intro before
          exact False.elim (retained (Nat.lt_of_lt_of_le before inPrefix))

theorem selfcore_WHOLE_actual_ORIGINAL_minimum_getter_equals_source_tag
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (a : {a : state.carrier // state.returned.graph.val (some a) none}) :
  let final := selfcoreLiteralNativeChainProduce levels state code
  let h : Fin (size+2) := ⟨0,by omega⟩
  let child : Fin (size+2) := ⟨1,by omega⟩
  let different : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  let ambient := selfcoreCountedAOriginalMarkedState h child (finListing (size+2)) final.vertices final.point
    primitive final.returned different matrix final.mark
  let frame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
  towerPhysicalMinimumExit ambient frame (Sum.inr (selfcoreWholeChainOriginalEmbedding levels state code a.val))=
    some (state.assignment a) := by
  let final := selfcoreLiteralNativeChainProduce levels state code
  let h : Fin (size+2) := ⟨0,by omega⟩
  let child : Fin (size+2) := ⟨1,by omega⟩
  have different : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  let ambient := selfcoreCountedAOriginalMarkedState h child (finListing (size+2)) final.vertices final.point
    primitive final.returned different matrix final.mark
  let frame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
  let source : SelfcoreNativeOneChildCarrier (Fin (size+2)) child final.carrier :=
    Sum.inr (selfcoreWholeChainOriginalEmbedding levels state code a.val)
  have threshold := selfcore_WHOLE_actual_canonical_prefix_exits_iff_original_source_tag levels state code size primitive matrix a
  have bound := (state.assignment a).isLt
  obtain ⟨i,found,_⟩ := (tower_physical_minimum_prefix ambient frame source (levels.length+1) (Nat.le_refl _)).mpr
    ((threshold (levels.length+1) (Nat.le_refl _)).mpr bound)
  have noEarlier : ¬ i.val<(state.assignment a).val := by
    intro before
    have exited := (tower_physical_minimum_prefix ambient frame source (state.assignment a).val (by omega)).mp ⟨i,found,before⟩
    have impossible := (threshold (state.assignment a).val (by omega)).mp exited
    omega
  have beforeNext : i.val<(state.assignment a).val+1 := by
    obtain ⟨other,alsoFound,before⟩ := (tower_physical_minimum_prefix ambient frame source ((state.assignment a).val+1) (by omega)).mpr
      ((threshold ((state.assignment a).val+1) (by omega)).mpr (Nat.lt_succ_self _))
    have same : i=other := Option.some.inj (found.symm.trans alsoFound)
    exact (congrArg Fin.val same) ▸ before
  have same : i=state.assignment a := Fin.ext (by omega)
  exact found.trans (congrArg some same)

end ReducibleFlow.Formal

