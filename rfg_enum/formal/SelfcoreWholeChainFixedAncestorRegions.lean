module
public import SelfcoreWholeChainFixedPhysicalLabels

@[expose] public section

/-! ALL original ancestor regions of an arbitrary native chain are fixed
physical coordinate sets. They do not depend on the chosen tags or matrices. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreFixedPhysicalBodyRegion : (levels : List SelfcoreLiteralMLevel) →
    {C : Type} → Nat → SelfcoreFixedPhysicalChainCarrier levels C → Prop
  | [],_C,_i,_v => True
  | level::remaining,C,i,v =>
    if i≤remaining.length then selfcoreFixedPhysicalBodyRegion remaining i v
    else ∃ a : C,v=selfcoreFixedPhysicalSeedEmbedding (level::remaining) a

public def sumSeedLabels {A C D : Type} (labels : LabelIso C D) : LabelIso (Sum A C) (Sum A D) where
  forward := fun a => match a with | .inl a => .inl a | .inr c => .inr (labels.forward c)
  backward := fun a => match a with | .inl a => .inl a | .inr d => .inr (labels.backward d)
  left_inverse := by intro a; cases a <;> simp only [labels.left_inverse]
  right_inverse := by intro a; cases a <;> simp only [labels.right_inverse]

theorem selfcore_fixed_physical_body_region_ALL_seed_relabel_exact
    (levels : List SelfcoreLiteralMLevel) {C D : Type} (labels : LabelIso C D)
    (i : Nat) (v : SelfcoreFixedPhysicalChainCarrier levels C) :
  selfcoreFixedPhysicalBodyRegion levels i v ↔ selfcoreFixedPhysicalBodyRegion levels i
    ((selfcoreFixedPhysicalChainSeedRelabel levels labels).forward v) := by
  induction levels generalizing C D with
  | nil => rfl
  | cons level remaining ih =>
    by_cases earlier : i≤remaining.length
    · simp only [selfcoreFixedPhysicalBodyRegion,ite_eq_left earlier]
      exact ih (sumSeedLabels (A := Fin (level.size+1)) labels) v
    · simp only [selfcoreFixedPhysicalBodyRegion,ite_eq_right earlier]
      constructor
      · rintro ⟨a,same⟩
        exact ⟨labels.forward a,(congrArg (selfcoreFixedPhysicalChainSeedRelabel (level::remaining) labels).forward same).trans
          (selfcore_fixed_physical_chain_seed_relabel_ALL_seed_coordinates_exact (level::remaining) labels a)⟩
      · rintro ⟨a,same⟩
        refine ⟨labels.backward a,label_iso_injective (selfcoreFixedPhysicalChainSeedRelabel (level::remaining) labels) ?_⟩
        exact same.trans ((selfcore_fixed_physical_chain_seed_relabel_ALL_seed_coordinates_exact
          (level::remaining) labels (labels.backward a)).trans
          (congrArg (selfcoreFixedPhysicalSeedEmbedding (level::remaining)) (labels.right_inverse a))).symm

theorem selfcore_WHOLE_actual_body_ancestor_regions_fixed_physical_exact
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) :
  ∀ i,i≤levels.length → ∀ v,
    (selfcoreLiteralWholeChainBodyAncestorFrame levels state code 0
      (towerAncestorRootFrame (selfcoreNativeChainOriginalBodyMarkedState state))).region i v ↔
    selfcoreFixedPhysicalBodyRegion levels i ((selfcoreWHOLEChainFixedPhysicalLabels levels state code).forward v) := by
  induction levels with
  | nil => intro i _bound v; rfl
  | cons level remaining ih =>
    let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
    let first := selfcoreLiteralMAncestorFramePrepend level remaining state code.fst
      (towerAncestorRootFrame (selfcoreNativeChainOriginalBodyMarkedState state))
    let start := towerAncestorRootFrame (selfcoreNativeChainOriginalBodyMarkedState next)
    have common : ∀ i,i≤0 → first.region i=start.region i ∧ first.header i=start.header i := by
      intro i bound
      have zero : i=0 := by omega
      subst i
      exact ⟨first.initial.trans start.initial.symm,first.initialHeader.trans start.initialHeader.symm⟩
    have prefixes := selfcore_WHOLE_native_chain_common_ancestor_prefix_exact remaining next code.snd 1 0 first start 0 common
    intro i bound v
    by_cases earlier : i≤remaining.length
    · have same := (prefixes i (by omega)).1
      have old := ih next code.snd i earlier v
      have moved := selfcore_fixed_physical_body_region_ALL_seed_relabel_exact remaining
        (selfcoreActualMFixedPhysicalLabels level remaining state code.fst) i
        ((selfcoreWHOLEChainFixedPhysicalLabels remaining next code.snd).forward v)
      have physical :
          (selfcoreLiteralWholeChainBodyAncestorFrame (level::remaining) state code 0
            (towerAncestorRootFrame (selfcoreNativeChainOriginalBodyMarkedState state))).region i v ↔
          (selfcoreLiteralWholeChainBodyAncestorFrame remaining next code.snd 0 start).region i v :=
        Iff.of_eq (congrFun same v)
      change _ ↔ selfcoreFixedPhysicalBodyRegion (level::remaining) i _
      simp only [selfcoreFixedPhysicalBodyRegion,ite_eq_left earlier]
      exact physical.trans (old.trans moved)
    · have last : i=(level::remaining).length := by simp only [List.length_cons] at bound ⊢; omega
      subst i
      have terminal := (selfcore_literal_WHOLE_chain_body_frame_original_terminal_exact
        (level::remaining) state code 0 (towerAncestorRootFrame (selfcoreNativeChainOriginalBodyMarkedState state))).1
      simp only [Nat.zero_add] at terminal
      have physical := Iff.of_eq (congrFun terminal v)
      change _ ↔ selfcoreFixedPhysicalBodyRegion (level::remaining) (level::remaining).length _
      simp only [selfcoreFixedPhysicalBodyRegion,ite_eq_right (by simp only [List.length_cons]; omega : ¬ (level::remaining).length≤remaining.length)]
      refine physical.trans ?_
      constructor
      · rintro ⟨a,_inside,same⟩
        exact ⟨a,(congrArg (selfcoreWHOLEChainFixedPhysicalLabels (level::remaining) state code).forward same).trans
          (selfcore_WHOLE_fixed_physical_labels_ALL_original_seed_coordinates_exact (level::remaining) state code a)⟩
      · rintro ⟨a,same⟩
        refine ⟨a,trivial,label_iso_injective (selfcoreWHOLEChainFixedPhysicalLabels (level::remaining) state code) ?_⟩
        exact same.trans (selfcore_WHOLE_fixed_physical_labels_ALL_original_seed_coordinates_exact
          (level::remaining) state code a).symm

noncomputable def selfcoreFixedPhysicalOuterRegion (levels : List SelfcoreLiteralMLevel) {C : Type} (size : Nat) :
    Nat → SelfcoreFixedPhysicalOuterCarrier levels C size → Prop
  | 0,_v => True
  | i+1,v => match v with | .inl _ => False | .inr body => selfcoreFixedPhysicalBodyRegion levels i body

theorem selfcore_WHOLE_actual_final_A_ancestor_regions_fixed_physical_exact
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements
      (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True)) :
  ∀ i,i≤levels.length+1 → ∀ v,
    (selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix).region i v ↔
      selfcoreFixedPhysicalOuterRegion levels size i
        ((selfcoreWHOLEChainFixedOuterPhysicalLabels levels state code size).forward v) := by
  intro i bound v
  cases i with
  | zero => rfl
  | succ j =>
    have inside := selfcore_WHOLE_actual_body_ancestor_regions_fixed_physical_exact levels state code j (by omega)
    let bodyFrame := selfcoreLiteralWholeChainBodyAncestorFrame levels state code 0
      (towerAncestorRootFrame (selfcoreNativeChainOriginalBodyMarkedState state))
    dsimp only [selfcoreLiteralWholeFinalAAncestorFrame,selfcoreLiteralFinalAAncestorFramePrepend,
      canonicalBodyAncestorFramePrepend]
    simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
    change (∃ a,bodyFrame.region j a ∧ v=Sum.inr a) ↔ _
    cases v with
    | inl q =>
      constructor
      · rintro ⟨a,_inside,same⟩; cases same
      · exact False.elim
    | inr a =>
      change (∃ b,bodyFrame.region j b ∧ Sum.inr a=Sum.inr b) ↔ _
      constructor
      · rintro ⟨b,member,same⟩
        have equal := Sum.inr.inj same
        exact (inside a).mp (equal.symm ▸ member)
      · intro member
        exact ⟨a,(inside a).mpr member,rfl⟩

noncomputable def selfcoreFixedPhysicalMinimumExit (levels : List SelfcoreLiteralMLevel) {C : Type} (size : Nat)
    (E : SelfcoreFixedPhysicalOuterCarrier levels C size → SelfcoreFixedPhysicalOuterCarrier levels C size → Prop)
    (a : SelfcoreFixedPhysicalOuterCarrier levels C size) : Option (Fin (levels.length+1)) :=
  firstExitLayer (levels.length+1) (fun i => decide (∃ b,
    selfcoreFixedPhysicalOuterRegion levels size i.val b ∧
      ¬ selfcoreFixedPhysicalOuterRegion levels size (i.val+1) b ∧ E a b))

theorem selfcore_WHOLE_actual_final_A_minimum_fixed_physical_exact
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements
      (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (a : SelfcoreNativeOneChildCarrier (Fin (size+2)) (⟨1,by omega⟩ : Fin (size+2))
      (selfcoreLiteralNativeChainProduce levels state code).carrier) :
  let final := selfcoreLiteralNativeChainProduce levels state code
  let h : Fin (size+2) := ⟨0,by omega⟩
  let child : Fin (size+2) := ⟨1,by omega⟩
  let different : child≠h := by
    intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  let ambient := selfcoreCountedAOriginalMarkedState h child (finListing (size+2))
    final.vertices final.point primitive final.returned different matrix final.mark
  towerPhysicalMinimumExit ambient (selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix) a=
    selfcoreFixedPhysicalMinimumExit levels size
      (selfcoreLiteralWHOLEFixedPhysicalOuterGraph levels state code size primitive matrix).val
      ((selfcoreWHOLEChainFixedOuterPhysicalLabels levels state code size).forward a) := by
  intro final h child different ambient
  let labels := selfcoreWHOLEChainFixedOuterPhysicalLabels levels state code size
  let iso := selfcoreLiteralWHOLEFixedPhysicalOuterGraphIso levels state code size primitive matrix
  let frame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
  have regions := selfcore_WHOLE_actual_final_A_ancestor_regions_fixed_physical_exact levels state code size primitive matrix
  apply congrArg (firstExitLayer (levels.length+1))
  funext i
  unfold towerPhysicalLayerHit
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨b,⟨member,outside⟩,edge⟩
    exact ⟨labels.forward b,(regions i.val (by omega) b).mp member,
      (fun inner => outside ((regions (i.val+1) (by omega) b).mpr inner)),(iso.edge_iff a b).mp edge⟩
  · rintro ⟨b,member,outside,edge⟩
    refine ⟨labels.backward b,⟨?_,?_⟩,?_⟩
    · exact (regions i.val (by omega) (labels.backward b)).mpr
        ((labels.right_inverse b).symm ▸ member)
    · intro inner
      exact outside ((labels.right_inverse b) ▸ (regions (i.val+1) (by omega) (labels.backward b)).mp inner)
    · exact (iso.edge_iff a (labels.backward b)).mpr
        (Eq.mpr (congrArg (fun target =>
          (selfcoreLiteralWHOLEFixedPhysicalOuterGraph levels state code size primitive matrix).val (labels.forward a) target)
          (labels.right_inverse b)) edge)

theorem selfcore_WHOLE_fixed_physical_graph_minimum_recovers_ALL_initial_tags {parts : Nat}
    (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (code : SelfcoreLiteralNativeSeedWholeMatrixCode levels seed
      (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
    (a : {a : seed.carrier // seed.returned.graph.val (some a) none}) :
  selfcoreFixedPhysicalMinimumExit levels size
    (selfcoreNativeWholeSeedFixedPhysicalGraphMap levels seed size primitive code).val
    (.inr (selfcoreFixedPhysicalSeedEmbedding levels a.val))=some (code.fst a) := by
  let state := selfcoreNativeSeedRetag seed (levels.length+1) code.fst
  let embed := selfcoreWholeChainOriginalEmbedding levels state code.snd.fst
  let labels := selfcoreWHOLEChainFixedOuterPhysicalLabels levels state code.snd.fst size
  have physical := selfcore_WHOLE_actual_final_A_minimum_fixed_physical_exact levels state code.snd.fst size primitive
    code.snd.snd (.inr (embed a.val))
  have coordinates : labels.forward (.inr (embed a.val))=.inr (selfcoreFixedPhysicalSeedEmbedding levels a.val) :=
    congrArg Sum.inr (selfcore_WHOLE_fixed_physical_labels_ALL_original_seed_coordinates_exact levels state code.snd.fst a.val)
  have native := selfcore_WHOLE_actual_ORIGINAL_minimum_getter_equals_source_tag levels state code.snd.fst size primitive
    code.snd.snd a
  have moved := congrArg (selfcoreFixedPhysicalMinimumExit levels size
    (selfcoreLiteralWHOLEFixedPhysicalOuterGraph levels state code.snd.fst size primitive code.snd.snd).val) coordinates
  exact moved.symm.trans (physical.symm.trans native)

theorem selfcore_WHOLE_fixed_physical_graph_equality_forces_ALL_initial_tags_equal {parts : Nat}
    (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (first second : SelfcoreLiteralNativeSeedWholeMatrixCode levels seed
      (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
    (same : selfcoreNativeWholeSeedFixedPhysicalGraphMap levels seed size primitive first=
      selfcoreNativeWholeSeedFixedPhysicalGraphMap levels seed size primitive second) : first.fst=second.fst := by
  funext a
  have recoveredFirst := selfcore_WHOLE_fixed_physical_graph_minimum_recovers_ALL_initial_tags levels seed size primitive first a
  have recoveredSecond := selfcore_WHOLE_fixed_physical_graph_minimum_recovers_ALL_initial_tags levels seed size primitive second a
  have moved := congrArg (fun graph => selfcoreFixedPhysicalMinimumExit levels size graph.val
    (.inr (selfcoreFixedPhysicalSeedEmbedding levels a.val))) same
  exact Option.some.inj (recoveredFirst.symm.trans (moved.trans recoveredSecond))

end ReducibleFlow.Formal

