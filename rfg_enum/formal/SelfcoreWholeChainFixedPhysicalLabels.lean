module
public import SelfcoreSourceNativeWholeChainOrder
public import SelfcoreWholeChainSourceMinimumRecovery

@[expose] public section

/-! Choice-independent physical coordinates for ENTIRE actual native chains.
A source M level adds its entry and ordinary vertices; the child is expanded
and the physical return vertex is represented by the next return boundary. -/
namespace ReducibleFlow.Formal
open Classical

public def atoms (size : Nat) := {q : Fin (size+3) // q.val≠1 ∧ q.val≠2}

public def atomLabels (size : Nat) : LabelIso (atoms size) (Fin (size+1)) where
  forward := fun q => ⟨if q.val.val=0 then 0 else q.val.val-2,by
    have bound := q.val.isLt
    have first := q.property.1
    have second := q.property.2
    split <;> omega⟩
  backward := fun q => ⟨⟨if q.val=0 then 0 else q.val+2,by have bound := q.isLt; split <;> omega⟩,by
    have bound := q.isLt
    dsimp only
    split <;> omega⟩
  left_inverse := by
    intro q
    apply Subtype.ext
    apply Fin.ext
    dsimp only
    have first := q.property.1
    have second := q.property.2
    split <;> split <;> omega
  right_inverse := by
    intro q
    apply Fin.ext
    dsimp only
    split <;> split <;> omega

noncomputable def selfcoreActualMFixedPhysicalLabels
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
  LabelIso (selfcoreLiteralNativeChainAdvance level remaining state choice).carrier
    (Sum (Fin (level.size+1)) state.carrier) := by
  let child : Fin (level.size+3) := ⟨1,by omega⟩
  let returned : Fin (level.size+3) := ⟨2,by omega⟩
  have different : returned≠child := by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega
  let source := {a : SelfcoreNativeOneChildCarrier (Fin (level.size+3)) child state.carrier //
    a≠selfcoreNativeOneChildEntry child state.point returned}
  let separate : LabelIso source (Sum (atoms level.size) state.carrier) := {
    forward := fun a => match same : a.val with
      | .inl q => .inl ⟨q.val,(fun equal => q.property (Fin.ext equal)),by
          intro equal
          apply a.property
          rw [same,selfcoreNativeOneChildEntry,dite_eq_right different]
          exact congrArg Sum.inl (Subtype.ext (Fin.ext equal))⟩
      | .inr old => .inr old
    backward := fun a => match a with
      | .inl q => ⟨.inl ⟨q.val,fun equal => q.property.1 (congrArg Fin.val equal)⟩,by
          rw [selfcoreNativeOneChildEntry,dite_eq_right different]
          intro equal
          exact q.property.2 (congrArg (fun a => a.val.val) (Sum.inl.inj equal))⟩
      | .inr old => ⟨.inr old,by rw [selfcoreNativeOneChildEntry,dite_eq_right different]; intro same; cases same⟩
    left_inverse := by
      rintro ⟨a,notReturned⟩
      cases a <;> rfl
    right_inverse := by
      intro a
      cases a <;> rfl }
  let normalized : LabelIso (Sum (atoms level.size) state.carrier) (Sum (Fin (level.size+1)) state.carrier) := {
    forward := fun a => match a with | .inl q => .inl ((atomLabels level.size).forward q) | .inr old => .inr old
    backward := fun a => match a with | .inl q => .inl ((atomLabels level.size).backward q) | .inr old => .inr old
    left_inverse := by intro a; cases a <;> simp only [LabelIso.left_inverse]
    right_inverse := by intro a; cases a <;> simp only [LabelIso.right_inverse] }
  exact separate.trans normalized

noncomputable def SelfcoreFixedPhysicalChainCarrier : List SelfcoreLiteralMLevel → Type → Type
  | [],C => C
  | level::remaining,C => SelfcoreFixedPhysicalChainCarrier remaining (Sum (Fin (level.size+1)) C)

public def sumLabels {A C D : Type} (labels : LabelIso C D) : LabelIso (Sum A C) (Sum A D) where
  forward := fun a => match a with | .inl a => .inl a | .inr c => .inr (labels.forward c)
  backward := fun a => match a with | .inl a => .inl a | .inr d => .inr (labels.backward d)
  left_inverse := by intro a; cases a <;> simp only [labels.left_inverse]
  right_inverse := by intro a; cases a <;> simp only [labels.right_inverse]

public noncomputable def reindex : (levels : List SelfcoreLiteralMLevel) → {C D : Type} → LabelIso C D →
    LabelIso (SelfcoreFixedPhysicalChainCarrier levels C) (SelfcoreFixedPhysicalChainCarrier levels D)
  | [],_C,_D,labels => labels
  | _level::remaining,_C,_D,labels => reindex remaining (sumLabels labels)

noncomputable def selfcoreWHOLEChainFixedPhysicalLabels :
    (levels : List SelfcoreLiteralMLevel) → (state : SelfcoreNativeChainState (levels.length+1)) →
    (code : SelfcoreLiteralNativeChainCode levels state) →
    LabelIso (selfcoreLiteralNativeChainProduce levels state code).carrier
      (SelfcoreFixedPhysicalChainCarrier levels state.carrier)
  | [],_state,_code => ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  | level::remaining,state,code =>
    (selfcoreWHOLEChainFixedPhysicalLabels remaining
      (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd).trans
      (reindex remaining (selfcoreActualMFixedPhysicalLabels level remaining state code.fst))
termination_by structural levels => levels

noncomputable def selfcoreFixedPhysicalSeedEmbedding :
    (levels : List SelfcoreLiteralMLevel) → {C : Type} → C → SelfcoreFixedPhysicalChainCarrier levels C
  | [],_C,a => a
  | _level::remaining,_C,a => selfcoreFixedPhysicalSeedEmbedding remaining (.inr a)

public theorem reindex_seed (levels : List SelfcoreLiteralMLevel) {C D : Type} (labels : LabelIso C D) (a : C) :
  (reindex levels labels).forward (selfcoreFixedPhysicalSeedEmbedding levels a)=
    selfcoreFixedPhysicalSeedEmbedding levels (labels.forward a) := by
  induction levels generalizing C D with
  | nil => rfl
  | cons level remaining ih => exact ih (sumLabels labels) (.inr a)

theorem selfcore_WHOLE_fixed_physical_labels_ALL_original_seed_coordinates_exact
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (a : state.carrier) :
  (selfcoreWHOLEChainFixedPhysicalLabels levels state code).forward (selfcoreWholeChainOriginalEmbedding levels state code a)=
    selfcoreFixedPhysicalSeedEmbedding levels a := by
  induction levels with
  | nil => rfl
  | cons level remaining ih =>
    change (reindex remaining (selfcoreActualMFixedPhysicalLabels level remaining state code.fst)).forward
      ((selfcoreWHOLEChainFixedPhysicalLabels remaining (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd).forward
        (selfcoreWholeChainOriginalEmbedding remaining (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd
          (selfcoreLiteralNativeChainOldEmbedding level remaining state code.fst a)))=_
    rw [ih,reindex_seed]
    rfl

noncomputable def selfcoreFixedPhysicalChainListing : (levels : List SelfcoreLiteralMLevel) →
    {C : Type} → FiniteListing C → FiniteListing (SelfcoreFixedPhysicalChainCarrier levels C)
  | [],_C,vertices => vertices
  | level::remaining,_C,vertices => selfcoreFixedPhysicalChainListing remaining (sumListing (finListing (level.size+1)) vertices)

theorem selfcore_WHOLE_fixed_physical_carrier_size
    (levels : List SelfcoreLiteralMLevel) {C : Type} (vertices : FiniteListing C) :
  (selfcoreFixedPhysicalChainListing levels vertices).elements.length=
    vertices.elements.length+(levels.map (fun level => level.size+1)).sum := by
  induction levels generalizing C with
  | nil =>
    simp only [selfcoreFixedPhysicalChainListing,List.map_nil,List.sum_nil,Nat.add_zero]
    rfl
  | cons level remaining ih =>
    change (selfcoreFixedPhysicalChainListing remaining (sumListing (finListing (level.size+1)) vertices)).elements.length=_
    exact (ih (sumListing (finListing (level.size+1)) vertices)).trans (by
      simp only [sumListing,List.length_append,List.length_map,fin_listing_length,List.map_cons,List.sum_cons]
      omega)

noncomputable def SelfcoreFixedPhysicalOuterCarrier (levels : List SelfcoreLiteralMLevel) (C : Type) (size : Nat) : Type :=
  Sum {q : Fin (size+2) // q≠(⟨1,by omega⟩ : Fin (size+2))} (SelfcoreFixedPhysicalChainCarrier levels C)

noncomputable def selfcoreWHOLEChainFixedOuterPhysicalLabels
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat) :
  LabelIso (SelfcoreNativeOneChildCarrier (Fin (size+2)) (⟨1,by omega⟩ : Fin (size+2))
      (selfcoreLiteralNativeChainProduce levels state code).carrier)
    (SelfcoreFixedPhysicalOuterCarrier levels state.carrier size) :=
  sumLabels (selfcoreWHOLEChainFixedPhysicalLabels levels state code)

noncomputable def selfcoreFixedPhysicalOuterListing (levels : List SelfcoreLiteralMLevel) {C : Type}
    (vertices : FiniteListing C) (size : Nat) : FiniteListing (SelfcoreFixedPhysicalOuterCarrier levels C size) :=
  sumListing (subtypeListing (finListing (size+2)) (fun q => q≠(⟨1,by omega⟩ : Fin (size+2))))
    (selfcoreFixedPhysicalChainListing levels vertices)

noncomputable def selfcoreFixedPhysicalOuterRoot (levels : List SelfcoreLiteralMLevel) (C : Type) (size : Nat) :
    SelfcoreFixedPhysicalOuterCarrier levels C size := .inl ⟨⟨0,by omega⟩,by intro same; have values := congrArg Fin.val same; change 0=1 at values; omega⟩

theorem selfcore_WHOLE_fixed_outer_physical_header_and_mark_exact
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat) :
  (selfcoreWHOLEChainFixedOuterPhysicalLabels levels state code size).forward
    (selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (size+2))
      (selfcoreLiteralNativeChainProduce levels state code).point ⟨0,by omega⟩)=
    selfcoreFixedPhysicalOuterRoot levels state.carrier size ∧
  (selfcoreWHOLEChainFixedOuterPhysicalLabels levels state code size).forward
    (.inr (selfcoreLiteralNativeChainProduce levels state code).mark)=
    .inr (selfcoreFixedPhysicalSeedEmbedding levels state.mark) := by
  constructor
  · have different : (⟨0,by omega⟩ : Fin (size+2))≠⟨1,by omega⟩ := by
      intro same; have values := congrArg Fin.val same; change 0=1 at values; omega
    simp only [selfcoreNativeOneChildEntry,dite_eq_right different]
    rfl
  · have mark := (selfcore_WHOLE_chain_original_mark_forward_and_inverse levels state code).1
    have recovered := selfcore_WHOLE_fixed_physical_labels_ALL_original_seed_coordinates_exact levels state code state.mark
    exact congrArg Sum.inr ((congrArg (selfcoreWHOLEChainFixedPhysicalLabels levels state code).forward mark).symm.trans recovered)

noncomputable def selfcoreLiteralWHOLEFixedPhysicalOuterGraph
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements
      (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True)) :
    StrongRootedGraph (SelfcoreFixedPhysicalOuterCarrier levels state.carrier size)
      (selfcoreFixedPhysicalOuterRoot levels state.carrier size) :=
  transportStrongRootedGraph (selfcoreWHOLEChainFixedOuterPhysicalLabels levels state code size)
    (selfcoreFixedPhysicalOuterListing levels state.vertices size)
    (selfcore_WHOLE_fixed_outer_physical_header_and_mark_exact levels state code size).1
    (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix)

noncomputable def selfcoreLiteralWHOLEFixedPhysicalOuterGraphIso
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements
      (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True)) :
  GraphIso (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).val
    (selfcoreLiteralWHOLEFixedPhysicalOuterGraph levels state code size primitive matrix).val :=
  transportedRelationIso (selfcoreWHOLEChainFixedOuterPhysicalLabels levels state code size)
    (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).val

theorem selfcore_WHOLE_fixed_physical_outer_graph_ALL_original_body_edges_exact
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements
      (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (a b : state.carrier) :
  (selfcoreLiteralWHOLEFixedPhysicalOuterGraph levels state code size primitive matrix).val
      (.inr (selfcoreFixedPhysicalSeedEmbedding levels a)) (.inr (selfcoreFixedPhysicalSeedEmbedding levels b)) ↔
    state.returned.graph.val (some a) (some b) := by
  let final := selfcoreLiteralNativeChainProduce levels state code
  let embed := selfcoreWholeChainOriginalEmbedding levels state code
  let labels := selfcoreWHOLEChainFixedOuterPhysicalLabels levels state code size
  let graphIso := selfcoreLiteralWHOLEFixedPhysicalOuterGraphIso levels state code size primitive matrix
  have coordinatesA : labels.forward (.inr (embed a))=.inr (selfcoreFixedPhysicalSeedEmbedding levels a) :=
    congrArg Sum.inr (selfcore_WHOLE_fixed_physical_labels_ALL_original_seed_coordinates_exact levels state code a)
  have coordinatesB : labels.forward (.inr (embed b))=.inr (selfcoreFixedPhysicalSeedEmbedding levels b) :=
    congrArg Sum.inr (selfcore_WHOLE_fixed_physical_labels_ALL_original_seed_coordinates_exact levels state code b)
  have different : (⟨1,by omega⟩ : Fin (size+2))≠⟨0,by omega⟩ := by
    intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  let childIso := selfcoreCountedACanonicalChildGraphIso (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩
    (finListing (size+2)) final.vertices final.point primitive final.returned different matrix
  have outerEdges := childIso.edge_iff (embed a) (embed b)
  have nativeEdges : (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).val
      (.inr (embed a)) (.inr (embed b)) ↔ state.returned.graph.val (some a) (some b) :=
    outerEdges.symm.trans (selfcore_WHOLE_chain_original_body_edges_iff levels state code a b).symm
  have transported := graphIso.edge_iff (.inr (embed a)) (.inr (embed b))
  change (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).val
      (.inr (embed a)) (.inr (embed b)) ↔
    (selfcoreLiteralWHOLEFixedPhysicalOuterGraph levels state code size primitive matrix).val
      (labels.forward (.inr (embed a))) (labels.forward (.inr (embed b))) at transported
  rw [coordinatesA,coordinatesB] at transported
  exact transported.symm.trans nativeEdges

noncomputable def selfcoreNativeWholeSeedFixedPhysicalGraphMap {parts : Nat}
    (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (code : SelfcoreLiteralNativeSeedWholeMatrixCode levels seed
      (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q))) :
  StrongRootedGraph (SelfcoreFixedPhysicalOuterCarrier levels seed.carrier size)
    (selfcoreFixedPhysicalOuterRoot levels seed.carrier size) :=
  selfcoreLiteralWHOLEFixedPhysicalOuterGraph levels
    (selfcoreNativeSeedRetag seed (levels.length+1) code.fst) code.snd.fst size primitive code.snd.snd

theorem selfcore_native_WHOLE_seed_fixed_physical_graph_ALL_original_edges_recovered {parts : Nat}
    (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (code : SelfcoreLiteralNativeSeedWholeMatrixCode levels seed
      (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
    (a b : seed.carrier) :
  (selfcoreNativeWholeSeedFixedPhysicalGraphMap levels seed size primitive code).val
    (.inr (selfcoreFixedPhysicalSeedEmbedding levels a)) (.inr (selfcoreFixedPhysicalSeedEmbedding levels b)) ↔
    seed.returned.graph.val (some a) (some b) :=
  selfcore_WHOLE_fixed_physical_outer_graph_ALL_original_body_edges_exact levels
    (selfcoreNativeSeedRetag seed (levels.length+1) code.fst) code.snd.fst size primitive code.snd.snd a b

noncomputable def selfcoreFixedPhysicalChainHeader :
    (levels : List SelfcoreLiteralMLevel) → {C : Type} → C → SelfcoreFixedPhysicalChainCarrier levels C
  | [],_C,point => point
  | level::remaining,_C,_point => selfcoreFixedPhysicalChainHeader remaining
      (.inl (⟨0,by omega⟩ : Fin (level.size+1)))

public theorem reindex_header (levels : List SelfcoreLiteralMLevel) {C D : Type} (labels : LabelIso C D) (point : C) :
  (reindex levels labels).forward (selfcoreFixedPhysicalChainHeader levels point)=
    selfcoreFixedPhysicalChainHeader levels (labels.forward point) := by
  induction levels generalizing C D with
  | nil => rfl
  | cons level remaining ih => exact ih (sumLabels (A := Fin (level.size+1)) labels) (.inl (⟨0,by omega⟩ : Fin (level.size+1)))

theorem selfcore_WHOLE_fixed_physical_labels_actual_header_exact
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) :
  (selfcoreWHOLEChainFixedPhysicalLabels levels state code).forward
      (selfcoreLiteralNativeChainProduce levels state code).point=
    selfcoreFixedPhysicalChainHeader levels state.point := by
  induction levels with
  | nil => rfl
  | cons level remaining ih =>
    change (reindex remaining (selfcoreActualMFixedPhysicalLabels level remaining state code.fst)).forward
      ((selfcoreWHOLEChainFixedPhysicalLabels remaining (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd).forward
        (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd).point)=_
    rw [ih,reindex_header]
    have header : (selfcoreActualMFixedPhysicalLabels level remaining state code.fst).forward
        (selfcoreLiteralNativeChainAdvance level remaining state code.fst).point=
        .inl (⟨0,by omega⟩ : Fin (level.size+1)) := by
      let zero : Fin (level.size+3) := ⟨0,by omega⟩
      let child : Fin (level.size+3) := ⟨1,by omega⟩
      let returned : Fin (level.size+3) := ⟨2,by omega⟩
      have zeroChild : zero≠child := by intro same; have values := congrArg Fin.val same; change 0=1 at values; omega
      have returnChild : returned≠child := by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega
      let concrete : (selfcoreLiteralNativeChainAdvance level remaining state code.fst).carrier :=
        ⟨.inl ⟨zero,zeroChild⟩,by
          change Sum.inl (⟨zero,zeroChild⟩ : {q : Fin (level.size+3) // q≠child})≠
            selfcoreNativeOneChildEntry child state.point returned
          rw [selfcoreNativeOneChildEntry,dite_eq_right returnChild]
          intro same
          have values := congrArg (fun q => q.val.val) (Sum.inl.inj same)
          change 0=2 at values
          omega⟩
      have pointSame : (selfcoreLiteralNativeChainAdvance level remaining state code.fst).point=concrete := by
        apply Subtype.ext
        change selfcoreNativeOneChildEntry child state.point zero=.inl ⟨zero,zeroChild⟩
        rw [selfcoreNativeOneChildEntry,dite_eq_right zeroChild]
      exact (congrArg (selfcoreActualMFixedPhysicalLabels level remaining state code.fst).forward pointSame).trans rfl
    exact congrArg (selfcoreFixedPhysicalChainHeader remaining) header

noncomputable def selfcoreFixedPhysicalChainSeedRelabel (levels : List SelfcoreLiteralMLevel) {C D : Type}
    (labels : LabelIso C D) :
    LabelIso (SelfcoreFixedPhysicalChainCarrier levels C) (SelfcoreFixedPhysicalChainCarrier levels D) :=
  reindex levels labels

theorem selfcore_fixed_physical_chain_seed_relabel_ALL_seed_coordinates_exact
    (levels : List SelfcoreLiteralMLevel) {C D : Type} (labels : LabelIso C D) (a : C) :
  (selfcoreFixedPhysicalChainSeedRelabel levels labels).forward (selfcoreFixedPhysicalSeedEmbedding levels a)=
    selfcoreFixedPhysicalSeedEmbedding levels (labels.forward a) := reindex_seed levels labels a

noncomputable def selfcoreFixedPhysicalMCurrentAtom (level : SelfcoreLiteralMLevel)
    (q : Fin (selfcoreLiteralMLevelKey level).1) : Fin (level.size+1) := by
  let child : Fin (level.size+3) := ⟨1,by omega⟩
  let returned : Fin (level.size+3) := ⟨2,by omega⟩
  let native := (selfcorePrimitiveMCurrentShooterLabels (finListing (level.size+3))
    level.graph.val.val.val child returned).forward q
  have notReturned : native.val.val≠2 := by
    intro same
    have equal : native.val=returned := Fin.ext same
    have edge := native.property.2
    rw [equal] at edge
    exact level.graph.val.val.property.2.2 returned edge
  exact (atomLabels level.size).forward ⟨native.val,
    (fun same => native.property.1 (Fin.ext same)),notReturned⟩

theorem selfcore_actual_M_fixed_physical_ALL_current_shooter_coordinates_exact
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state)
    (q : Fin (selfcoreLiteralMLevelKey level).1) :
  (selfcoreActualMFixedPhysicalLabels level remaining state choice).forward
    ((selfcoreLiteralMNextTaggedShooterLabels level remaining state choice).forward (.inl q)).val=
      .inl (selfcoreFixedPhysicalMCurrentAtom level q) := by
  let child : Fin (level.size+3) := ⟨1,by omega⟩
  let returned : Fin (level.size+3) := ⟨2,by omega⟩
  let native := (selfcorePrimitiveMCurrentShooterLabels (finListing (level.size+3))
    level.graph.val.val.val child returned).forward q
  have returnChild : returned≠child := by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega
  let physical : (selfcoreLiteralNativeChainAdvance level remaining state choice).carrier :=
    ⟨.inl ⟨native.val,native.property.1⟩,by
      change Sum.inl (⟨native.val,native.property.1⟩ : {p : Fin (level.size+3) // p≠child})≠
        selfcoreNativeOneChildEntry child state.point returned
      rw [selfcoreNativeOneChildEntry,dite_eq_right returnChild]
      intro same
      have equal := congrArg Subtype.val (Sum.inl.inj same)
      have edge := native.property.2
      rw [equal] at edge
      exact level.graph.val.val.property.2.2 returned edge⟩
  have same : ((selfcoreLiteralMNextTaggedShooterLabels level remaining state choice).forward (.inl q)).val=physical := by
    apply Subtype.ext
    change selfcoreNativeOneChildEntry child state.point native.val=.inl ⟨native.val,native.property.1⟩
    rw [selfcoreNativeOneChildEntry,dite_eq_right native.property.1]
  exact (congrArg (selfcoreActualMFixedPhysicalLabels level remaining state choice).forward same).trans rfl

end ReducibleFlow.Formal

