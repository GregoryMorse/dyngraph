module
public import PhysicalReturnRealization

@[expose] public section

/-! Entire arbitrary-length ACTUAL native chains recover their original
full return graphs in the final ambient graph, with both physical inverses. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreLiteralMPhysicalReturnDescend
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state)
    {V : Type} (E : V → V → Prop)
    (outer : PhysicalReturnRealization (selfcoreLiteralNativeChainAdvance level remaining state choice).point
      (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val E) :
    PhysicalReturnRealization state.point state.returned.graph.val E := by
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  let P := fun v : next.carrier => selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (level.size+3)) v.val=⟨1,by omega⟩
  let labels : LabelIso state.carrier {v // P v} := {
    forward := fun a => ⟨selfcoreLiteralNativeChainOldEmbedding level remaining state choice a,rfl⟩
    backward := fun a => match physical : a.val.val with
      | .inl q => False.elim (q.property (by have inside := a.property; change selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (level.size+3)) a.val.val=⟨1,by omega⟩ at inside; rw [physical] at inside; exact inside))
      | .inr old => old
    left_inverse := fun _ => rfl
    right_inverse := by
      rintro ⟨⟨a,survives⟩,inside⟩
      cases a with
      | inl q => exact False.elim (q.property inside)
      | inr a => rfl }
  exact physicalReturnRealizationDescend state.point state.returned.graph.val next.point next.returned.graph.val E
    outer P labels (selfcoreLiteralMOriginalNormalizedReturnGraphIso level remaining state choice)
    rfl (fun _ => rfl)

noncomputable def selfcoreWholeChainPhysicalReturnRealization {V : Type} (E : V → V → Prop) :
    (levels : List SelfcoreLiteralMLevel) → (state : SelfcoreNativeChainState (levels.length+1)) →
    (code : SelfcoreLiteralNativeChainCode levels state) →
    PhysicalReturnRealization (selfcoreLiteralNativeChainProduce levels state code).point
      (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val E →
    PhysicalReturnRealization state.point state.returned.graph.val E
  | [],_state,_code,outer => outer
  | level::remaining,state,code,outer =>
    selfcoreLiteralMPhysicalReturnDescend level remaining state code.fst E
      (selfcoreWholeChainPhysicalReturnRealization E remaining
        (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd outer)
termination_by structural levels => levels

theorem selfcore_WHOLE_chain_return_realization_ALL_original_physical_vertices
    {V : Type} (E : V → V → Prop) (levels : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (levels.length+1)) (code : SelfcoreLiteralNativeChainCode levels state)
    (outer : PhysicalReturnRealization (selfcoreLiteralNativeChainProduce levels state code).point
      (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val E) (a : state.carrier) :
    ((selfcoreWholeChainPhysicalReturnRealization E levels state code outer).labels.forward a).val =
      (outer.labels.forward (selfcoreWholeChainOriginalEmbedding levels state code a)).val := by
  induction levels with
  | nil => rfl
  | cons level remaining ih =>
    change ((selfcoreWholeChainPhysicalReturnRealization E remaining
      (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd outer).labels.forward
      (selfcoreLiteralNativeChainOldEmbedding level remaining state code.fst a)).val = _
    exact ih (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd outer
      (selfcoreLiteralNativeChainOldEmbedding level remaining state code.fst a)

noncomputable def selfcoreCountedAPhysicalReturnRealization
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h) (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True)) :
    PhysicalReturnRealization point returned.graph.val
      (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val := by
  let labels := selfcoreNativeOneChildCellLabels (C := C) child
  let oldIso := selfcoreCountedAOriginalChildReturnGraphIso h child targets body point primitive returned different matrix
  let iso : GraphIso returned.graph.val (returnRelation
    (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val
    (fun a => selfcoreNativeOneChildLabel child a=child) (labels.forward point)) := {
      forward := Option.map labels.forward
      backward := Option.map labels.backward
      left_inverse := fun a => by cases a <;> simp only [Option.map_none,Option.map_some,labels.left_inverse]
      right_inverse := fun a => by cases a <;> simp only [Option.map_none,Option.map_some,labels.right_inverse]
      edge_iff := fun a b => by
        have edge := oldIso.edge_iff a b
        simpa only [oldIso,selfcoreCountedAOriginalChildReturnGraphIso,labels,selfcoreNativeOneChildCellLabels,selfcoreNativeOneChildEntry,dite_true] using edge }
  exact ⟨_,labels,iso,rfl,fun _ => rfl⟩

noncomputable def selfcoreWholeChainFinalAPhysicalReturnRealization
    {Q : Type} (h child : Q) (targets : FiniteListing Q)
    (primitive : FlatMarkedWholeValidGraph Q h child) (different : child≠h)
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state)
    (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True)) :
  let final := selfcoreLiteralNativeChainProduce levels state code
  PhysicalReturnRealization state.point state.returned.graph.val
    (selfcoreIndependentCountedAGraph h child targets final.vertices final.point primitive final.returned different matrix).val := by
  let final := selfcoreLiteralNativeChainProduce levels state code
  exact selfcoreWholeChainPhysicalReturnRealization _ levels state code
    (selfcoreCountedAPhysicalReturnRealization h child targets final.vertices final.point primitive final.returned different matrix)

theorem selfcore_WHOLE_final_A_return_realization_ALL_original_physical_vertices
    {Q : Type} (h child : Q) (targets : FiniteListing Q)
    (primitive : FlatMarkedWholeValidGraph Q h child) (different : child≠h)
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state)
    (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True)) (a : state.carrier) :
  ((selfcoreWholeChainFinalAPhysicalReturnRealization h child targets primitive different levels state code matrix).labels.forward a).val=
    Sum.inr (selfcoreWholeChainOriginalEmbedding levels state code a) := by
  let final := selfcoreLiteralNativeChainProduce levels state code
  exact selfcore_WHOLE_chain_return_realization_ALL_original_physical_vertices _ levels state code
    (selfcoreCountedAPhysicalReturnRealization h child targets final.vertices final.point primitive final.returned different matrix) a

theorem selfcore_WHOLE_final_A_return_realization_ENTIRE_original_carrier_exact
    {Q : Type} (h child : Q) (targets : FiniteListing Q)
    (primitive : FlatMarkedWholeValidGraph Q h child) (different : child≠h)
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state)
    (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True)) (v : SelfcoreNativeOneChildCarrier Q child (selfcoreLiteralNativeChainProduce levels state code).carrier) :
  (selfcoreWholeChainFinalAPhysicalReturnRealization h child targets primitive different levels state code matrix).region v ↔
    ∃ a : state.carrier,v=Sum.inr (selfcoreWholeChainOriginalEmbedding levels state code a) := by
  let actual := selfcoreWholeChainFinalAPhysicalReturnRealization h child targets primitive different levels state code matrix
  have coordinates := selfcore_WHOLE_final_A_return_realization_ALL_original_physical_vertices h child targets primitive different levels state code matrix
  constructor
  · intro inside
    let vertex : {v // actual.region v} := ⟨v,inside⟩
    let a := actual.labels.backward vertex
    have same := congrArg Subtype.val (actual.labels.right_inverse vertex)
    exact ⟨a,same.symm.trans (coordinates a)⟩
  · rintro ⟨a,same⟩
    have inside := (actual.labels.forward a).property
    rw [coordinates a] at inside
    exact same ▸ inside

theorem selfcore_WHOLE_final_A_return_realization_ALL_original_outside_shots_exact
    {Q : Type} (h child : Q) (targets : FiniteListing Q)
    (primitive : FlatMarkedWholeValidGraph Q h child) (different : child≠h)
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state)
    (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True)) (a : state.carrier) :
  let final := selfcoreLiteralNativeChainProduce levels state code
  let graph := selfcoreIndependentCountedAGraph h child targets final.vertices final.point primitive final.returned different matrix
  let actual := selfcoreWholeChainFinalAPhysicalReturnRealization h child targets primitive different levels state code matrix
  (∃ v : SelfcoreNativeOneChildCarrier Q child final.carrier,
    ¬ actual.region v ∧ graph.val (Sum.inr (selfcoreWholeChainOriginalEmbedding levels state code a)) v) ↔
      state.returned.graph.val (some a) none := by
  let final := selfcoreLiteralNativeChainProduce levels state code
  let graph := selfcoreIndependentCountedAGraph h child targets final.vertices final.point primitive final.returned different matrix
  let actual := selfcoreWholeChainFinalAPhysicalReturnRealization h child targets primitive different levels state code matrix
  have edge := actual.graphIso.edge_iff (some a) none
  rw [actual.physical,actual.fresh] at edge
  change state.returned.graph.val (some a) none ↔ ∃ v,¬ actual.region v ∧ graph.val ((actual.labels.forward a).val) v at edge
  rw [selfcore_WHOLE_final_A_return_realization_ALL_original_physical_vertices h child targets primitive different levels state code matrix a] at edge
  exact edge.symm

end ReducibleFlow.Formal

