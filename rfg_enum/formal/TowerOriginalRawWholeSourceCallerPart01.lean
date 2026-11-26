module
public import TowerOriginalIndependentPhysicalGraft
import all Init.Data.Int.Bitwise.Basic
import all Init.Data.Repr
public import DoubledTrees

@[expose] public section

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem MarkedTowerRefinedSourceRawRecursiveFullModels.runtime {F G K V : Type} {cache : MarkedTowerRefinedShapeFullContext F G K V}
    (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) :
    MarkedTowerRefinedRuntimeCacheModels (markedTowerRefinedDegreeRuntimeView (markedTowerRefinedShapeFullView cache)) := valid.1.runtime

theorem MarkedTowerRefinedSourceRawRecursiveFullModels.closed {F G K V : Type} {cache : MarkedTowerRefinedShapeFullContext F G K V}
    (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) :
    MarkedTowerSourceMemoModels MarkedTowerRefinedPublicDegreeTableCorrect
      (markedTowerNamespaceView markedTowerRefinedDegreeClosedSelect cache.tt) := valid.1.closed

theorem MarkedTowerRefinedSourceRawRecursiveFullModels.disk {F G K V : Type} {cache : MarkedTowerRefinedShapeFullContext F G K V}
    (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) :
    ∀ disk,markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect () cache.tt=some disk →
      MarkedTowerSourceMemoModels MarkedTowerRefinedPublicDegreeTableCorrect disk := valid.1.disk

theorem MarkedTowerRefinedSourceRawRecursiveFullModels.groups {F G K V : Type} {cache : MarkedTowerRefinedShapeFullContext F G K V}
    (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) :
    MarkedTowerSourceMemoModels MarkedTowerRefinedShapeGroupsCorrect
      (markedTowerNamespaceView markedTowerRefinedShapeFFGroupsSelect cache.orbits.ff.dictionary) := valid.1.groups

theorem marked_tower_refined_source_raw_whole_ENTIRE_core_models
    {F G K V : Type} (cache : MarkedTowerRefinedShapeFullContext F G K V)
    (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) :
    MarkedTowerRefinedDegreeContextModels (markedTowerRefinedShapeFullView cache) :=
  marked_tower_refined_shape_full_ENTIRE_core_models cache valid.1

noncomputable def markedTowerRefinedSourceRawWholeStoreW {F G K V : Type} (key : MarkedTowerWCacheKey)
    (table : FiniteWeightedTable MarkedTowerRefinedSourceSignature) (cache : MarkedTowerRefinedShapeFullContext F G K V) :=
  {cache with tt := (markedTowerNamespaceStore markedTowerRefinedDegreeWSelect
    (fun entry => .wd entry.1 entry.2) key table cache.tt)}

noncomputable def markedTowerRefinedSourceRawWholeChildOptionAt {F G K V : Type} (targets depth : Nat) (flag : Bool)
    (entry : MarkedTowerRefinedSourceSignature × Int) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedShapeFullContext F G K V) :=
  let signature := entry.1
  let hp := signature.1.take depth
  let op := signature.2.1.take depth
  let ac := hp.sum+(op.map List.length).sum
  if decide (0<ac)=flag then
    let run := markedTowerRefinedLiftCached targets op
      (signature.1.getD depth 0) hp.sum (signature.2.1.getD depth []) cache.lift
    (weightedTableScale entry.2 (weightedTablePushforward
      (fun lifted => (hp,lifted.1,sortedMassList (signature.2.2++lifted.2)))
      (weightedTableRemoveZeros run.1)),{cache with lift := run.2})
  else ([],cache)

noncomputable def markedTowerRefinedSourceRawWholeChildOptions {F G K V : Type}
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (row : MarkedTowerNumericChildRow)
    (depth : Nat) (input : Nat×Bool) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedShapeFullContext F G K V) :=
  let key := (row,depth,input)
  match markedTowerSourceMemoFind key cache.options with
  | some table => (table,cache)
  | none =>
    let sub := query row.1 row.2.1 row.2.2 (depth+1) cache
    let run := markedTowerLevelStateFlatMap (markedTowerRefinedSourceRawWholeChildOptionAt input.1 depth input.2) sub.1 sub.2
    let table := weightedTableCoalesce run.1
    (table,{run.2 with options := markedTowerSourceMemoStore key table run.2.options})

noncomputable def markedTowerRefinedSourceRawWholeRow {F G K V : Type}
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (depth : Nat) (input : Nat×Bool)
    (state : MarkedTowerRefinedChildrenState) (row : MarkedTowerNumericChildRow)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedChildrenState × (MarkedTowerRefinedShapeFullContext F G K V) :=
  if state.2.2.1<row.1-row.2.1 then ([],cache) else
    let run := markedTowerRefinedSourceRawWholeChildOptions query row depth input cache
    let labels := markedTowerRefinedChildrenLabelFactor state.2.2.1 state.2.1 row
    (if labels=0 then [] else weightedTableScale (labels : Int)
      (weightedTablePushforward (markedTowerRefinedChildrenAdvance depth row state) run.1),run.2)

noncomputable def markedTowerRefinedSourceRawWholeTransition {F G K V : Type}
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (depth : Nat) (input : Nat×Bool)
    (state : MarkedTowerRefinedChildrenState) : (MarkedTowerRefinedShapeFullContext F G K V) →
    FiniteWeightedTable MarkedTowerRefinedChildrenState × (MarkedTowerRefinedShapeFullContext F G K V) :=
  markedTowerLevelStateFlatMap (fun size =>
    markedTowerLevelStateFlatMap (fun marks =>
      markedTowerLevelStateFlatMap (fun em => markedTowerRefinedSourceRawWholeRow query depth input state (size,marks,em))
        boolListing.elements) (List.range' 1 (min state.2.1 size))) (List.range' 2 (state.1-1))

noncomputable def markedTowerRefinedSourceRawWholeStatesStep {F G K V : Type}
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (depth : Nat) (input : Nat×Bool)
    (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedChildrenState × (MarkedTowerRefinedShapeFullContext F G K V) :=
  let run := markedTowerLevelStateFlatMap (fun entry current =>
    let next := markedTowerRefinedSourceRawWholeTransition query depth input entry.1 current
    (weightedTableScale entry.2 next.1,next.2)) states cache
  (weightedTableCoalesce run.1,run.2)

noncomputable def markedTowerRefinedSourceRawWholeChildrenDP {F G K V : Type}
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (depth : Nat) : List (Nat×Bool) →
    FiniteWeightedTable MarkedTowerRefinedChildrenState → (MarkedTowerRefinedShapeFullContext F G K V) →
    FiniteWeightedTable MarkedTowerRefinedChildrenState × (MarkedTowerRefinedShapeFullContext F G K V)
  | [],states,cache => (states,cache)
  | input::inputs,states,cache =>
    let run := markedTowerRefinedSourceRawWholeStatesStep query depth input states cache
    markedTowerRefinedSourceRawWholeChildrenDP query depth inputs run.1 run.2

noncomputable def markedTowerRefinedSourceRawWholeChildren {F G K V : Type}
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (depth : Nat) (inputs : List (Nat×Bool))
    (size proper free : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedShapeFullContext F G K V) :=
  let key := (size,proper,inputs.length,depth,free,inputs)
  match markedTowerSourceMemoFind key cache.children with
  | some table => (table,cache)
  | none =>
    let run := markedTowerRefinedSourceRawWholeChildrenDP query depth inputs
      [((size,proper,free,markedTowerRefinedChildrenZero depth),1)] cache
    let table := markedTowerRefinedChildrenFinal run.1
    (table,{run.2 with children := markedTowerSourceMemoStore key table run.2.children})

noncomputable def markedTowerRefinedSourceRawWholeMItem {F G K V : Type}
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (depth size proper free : Nat) (factor : Int)
    (entry : MarkedTowerRefinedMOrbitKey × Int) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedShapeFullContext F G K V) :=
  let run := markedTowerRefinedSourceRawWholeChildren query depth entry.1.2.1 size proper free cache
  (weightedTableScale entry.2 (weightedTableScale factor
    (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth entry.1)
      (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own) run.1))),run.2)


variable {F G K V : Type}

def MarkedTowerRefinedSourceRawWholeWQueryModels (parent : Nat) (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) : Prop :=
  ∀ size,size<parent → ∀ marks em depth,0<depth → ∀ cache,MarkedTowerRefinedSourceRawRecursiveFullModels cache →
    (∀ consume,weightedTableObservation (query size marks em depth cache).1 consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume) ∧
    MarkedTowerRefinedSourceRawRecursiveFullModels (query size marks em depth cache).2


theorem marked_tower_refined_source_raw_whole_child_option_ENTIRE_lift_cache
    (targets depth : Nat) (flag : Bool) (entry : MarkedTowerRefinedSourceSignature × Int)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedSourceRawWholeChildOptionAt targets depth flag entry cache).1 consume=
      entry.2*weightedTableObservation (markedTowerRefinedChildOptionAt targets depth flag entry.1) consume ∧
    MarkedTowerRefinedSourceRawRecursiveFullModels (markedTowerRefinedSourceRawWholeChildOptionAt targets depth flag entry cache).2 := by
  unfold markedTowerRefinedSourceRawWholeChildOptionAt markedTowerRefinedChildOptionAt
  dsimp only
  split
  · have lifted := marked_tower_refined_lift_cached_ENTIRE_payload targets (entry.1.2.1.take depth)
      (entry.1.1.getD depth 0) (entry.1.1.take depth).sum (entry.1.2.1.getD depth []) cache.lift valid.runtime.lift
    exact ⟨by rw [weighted_table_scale_observation,lifted.1],
      ⟨⟨⟨valid.runtime.orbits,lifted.2,valid.runtime.w,valid.runtime.options,valid.runtime.children⟩,valid.closed,valid.disk,valid.groups⟩,valid.2⟩⟩
  · exact ⟨(Int.mul_zero _).symm,valid⟩


theorem marked_tower_refined_source_raw_whole_child_options_ENTIRE_execution
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedSourceRawWholeWQueryModels parent query)
    (row : MarkedTowerNumericChildRow) (smaller : row.1<parent) (depth : Nat) (input : Nat×Bool)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedSourceRawWholeChildOptions query row depth input cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedChildrenRowOptions markedTowerNumericMixedEntryHierarchyGraphW depth row input) consume) ∧
    MarkedTowerRefinedSourceRawRecursiveFullModels (markedTowerRefinedSourceRawWholeChildOptions query row depth input cache).2 := by
  cases found : markedTowerSourceMemoFind (row,depth,input) cache.options with
  | some table =>
    simp only [markedTowerRefinedSourceRawWholeChildOptions,found]
    exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ valid.runtime.options table found,valid⟩
  | none =>
    let sub := query row.1 row.2.1 row.2.2 (depth+1) cache
    let run := markedTowerLevelStateFlatMap (markedTowerRefinedSourceRawWholeChildOptionAt input.1 depth input.2) sub.1 sub.2
    have called := callback row.1 smaller row.2.1 row.2.2 (depth+1) (by omega) cache valid
    have executed : ∀ consume,weightedTableObservation run.1 consume=
        weightedTableObservation
          (markedTowerRefinedChildrenRowOptions markedTowerNumericMixedEntryHierarchyGraphW depth row input) consume ∧
        MarkedTowerRefinedSourceRawRecursiveFullModels run.2 := by
      intro consume
      have loop := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedSourceRawRecursiveFullModels
        (markedTowerRefinedSourceRawWholeChildOptionAt input.1 depth input.2)
        (fun entry => weightedTableScale entry.2 (markedTowerRefinedChildOptionAt input.1 depth input.2 entry.1))
        consume sub.1 (fun entry _ current models =>
          (marked_tower_refined_source_raw_whole_child_option_ENTIRE_lift_cache input.1 depth input.2 entry current models consume).imp
            (fun h => h.trans (weighted_table_scale_observation _ _ _).symm) id) sub.2 called.2
      refine ⟨loop.1.trans ?_,loop.2⟩
      change weightedTableObservation
        (weightedTableBind sub.1 (markedTowerRefinedChildOptionAt input.1 depth input.2)) consume=_
      rw [weighted_table_bind_observation,called.1]
      exact (marked_tower_refined_child_options_ENTIRE_consumer input.1 depth input.2 _ consume).symm
    have tableCorrect : MarkedTowerRefinedChildOptionsRuntimeTableCorrect (row,depth,input)
        (weightedTableCoalesce run.1) := by
      intro consume
      rw [weighted_table_coalesce_observation]
      exact (executed consume).1
    have last := (executed (fun _ => 0)).2
    simp only [markedTowerRefinedSourceRawWholeChildOptions,found]
    exact ⟨tableCorrect,⟨⟨⟨last.runtime.orbits,last.runtime.lift,last.runtime.w,
      marked_tower_source_memo_ENTIRE_store _ _ _ _ last.runtime.options tableCorrect,last.runtime.children⟩,last.closed,last.disk,last.groups⟩,last.2⟩⟩


theorem marked_tower_refined_source_raw_whole_row_ENTIRE_execution
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedSourceRawWholeWQueryModels parent query)
    (depth : Nat) (input : Nat×Bool) (state : MarkedTowerRefinedChildrenState)
    (row : MarkedTowerNumericChildRow) (smaller : row.1<parent)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedSourceRawWholeRow query depth input state row cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedChildrenRowTransition markedTowerNumericMixedEntryHierarchyGraphW depth input state row) consume) ∧
    MarkedTowerRefinedSourceRawRecursiveFullModels (markedTowerRefinedSourceRawWholeRow query depth input state row cache).2 := by
  unfold markedTowerRefinedSourceRawWholeRow markedTowerRefinedChildrenRowTransition
  split
  · exact ⟨fun _ => rfl,valid⟩
  · have run := marked_tower_refined_source_raw_whole_child_options_ENTIRE_execution
      query parent callback row smaller depth input cache valid
    refine ⟨?_,run.2⟩
    intro consume
    dsimp only
    split
    · rfl
    · rw [weighted_table_scale_observation,weighted_table_scale_observation,
        weighted_table_pushforward_observation,weighted_table_pushforward_observation,run.1]


theorem marked_tower_refined_source_raw_whole_row_ENTIRE_remaining_bound
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (depth : Nat) (input : Nat×Bool)
    (state : MarkedTowerRefinedChildrenState) (row : MarkedTowerNumericChildRow)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    WeightedTableKeyProperty (fun next : MarkedTowerRefinedChildrenState => next.1≤state.1)
      (markedTowerRefinedSourceRawWholeRow query depth input state row cache).1 := by
  unfold markedTowerRefinedSourceRawWholeRow
  split
  · intro entry member; cases member
  · dsimp only
    split
    · intro entry member; cases member
    · intro entry member
      obtain ⟨scaled,inside,rfl⟩ := List.mem_map.mp member
      obtain ⟨original,_,rfl⟩ := List.mem_map.mp inside
      exact Nat.sub_le _ _


theorem marked_tower_refined_source_raw_whole_flatMap_ENTIRE_key_property
    {I Out : Type} (visit : I → (MarkedTowerRefinedShapeFullContext F G K V) → FiniteWeightedTable Out × (MarkedTowerRefinedShapeFullContext F G K V))
    (indices : List I) (allowed : Out → Prop)
    (correct : ∀ i∈indices,∀ cache,WeightedTableKeyProperty allowed (visit i cache).1)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    WeightedTableKeyProperty allowed (markedTowerLevelStateFlatMap visit indices cache).1 := by
  induction indices generalizing cache with
  | nil => intro entry member; cases member
  | cons i rest ih =>
    intro entry member
    rcases List.mem_append.mp member with first | later
    · exact correct i List.mem_cons_self cache entry first
    · exact ih (fun j included => correct j (List.mem_cons_of_mem _ included)) _ entry later


theorem marked_tower_refined_source_raw_whole_transition_ENTIRE_execution
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedSourceRawWholeWQueryModels parent query)
    (depth : Nat) (input : Nat×Bool) (state : MarkedTowerRefinedChildrenState) (smaller : state.1<parent)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache)
    (consume : MarkedTowerRefinedChildrenState → Int) :
    weightedTableObservation (markedTowerRefinedSourceRawWholeTransition query depth input state cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedChildrenTransition markedTowerNumericMixedEntryHierarchyGraphW depth input state) consume ∧
    MarkedTowerRefinedSourceRawRecursiveFullModels (markedTowerRefinedSourceRawWholeTransition query depth input state cache).2 := by
  unfold markedTowerRefinedSourceRawWholeTransition markedTowerRefinedChildrenTransition
  apply marked_tower_refined_state_flatMap_ENTIRE_observation
  intro size member current models
  have small := marked_tower_native_ENTIRE_traversed_child_physical_size_smaller parent state.1 size smaller member
  apply marked_tower_refined_state_flatMap_ENTIRE_observation
  intro marks _ current models
  apply marked_tower_refined_state_flatMap_ENTIRE_observation
  intro em _ current models
  have row := marked_tower_refined_source_raw_whole_row_ENTIRE_execution query parent callback
    depth input state (size,marks,em) small current models
  exact ⟨row.1 consume,row.2⟩
  all_goals assumption


theorem marked_tower_refined_source_raw_whole_transition_ENTIRE_remaining_bound
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (depth : Nat) (input : Nat×Bool)
    (state : MarkedTowerRefinedChildrenState) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    WeightedTableKeyProperty (fun next : MarkedTowerRefinedChildrenState => next.1≤state.1)
      (markedTowerRefinedSourceRawWholeTransition query depth input state cache).1 := by
  unfold markedTowerRefinedSourceRawWholeTransition
  apply marked_tower_refined_source_raw_whole_flatMap_ENTIRE_key_property
  intro size _ current
  apply marked_tower_refined_source_raw_whole_flatMap_ENTIRE_key_property
  intro marks _ current
  apply marked_tower_refined_source_raw_whole_flatMap_ENTIRE_key_property
  intro em _ current
  exact marked_tower_refined_source_raw_whole_row_ENTIRE_remaining_bound query depth input state (size,marks,em) current


theorem marked_tower_refined_source_raw_whole_states_step_ENTIRE_execution
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedSourceRawWholeWQueryModels parent query)
    (depth : Nat) (input : Nat×Bool) (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (bounded : WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent) states)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedSourceRawWholeStatesStep query depth input states cache).1 consume=
      weightedTableObservation (weightedTableCoalesce (weightedTableBind states
        (markedTowerRefinedChildrenTransition markedTowerNumericMixedEntryHierarchyGraphW depth input))) consume) ∧
    MarkedTowerRefinedSourceRawRecursiveFullModels (markedTowerRefinedSourceRawWholeStatesStep query depth input states cache).2 := by
  have executed : ∀ consume,
      weightedTableObservation
        (markedTowerLevelStateFlatMap (fun entry current =>
          let next := markedTowerRefinedSourceRawWholeTransition query depth input entry.1 current
          (weightedTableScale entry.2 next.1,next.2)) states cache).1 consume=
        weightedTableObservation (weightedTableBind states
          (markedTowerRefinedChildrenTransition markedTowerNumericMixedEntryHierarchyGraphW depth input)) consume ∧
      MarkedTowerRefinedSourceRawRecursiveFullModels
        (markedTowerLevelStateFlatMap (fun entry current =>
          let next := markedTowerRefinedSourceRawWholeTransition query depth input entry.1 current
          (weightedTableScale entry.2 next.1,next.2)) states cache).2 := by
    intro consume
    apply marked_tower_refined_state_flatMap_ENTIRE_observation
    intro entry member current models
    have transitioned := marked_tower_refined_source_raw_whole_transition_ENTIRE_execution query parent callback depth input
      entry.1 (bounded entry member) current models consume
    exact ⟨by rw [weighted_table_scale_observation,weighted_table_scale_observation,transitioned.1],transitioned.2⟩
    all_goals assumption
  exact ⟨fun consume => by
    unfold markedTowerRefinedSourceRawWholeStatesStep
    rw [weighted_table_coalesce_observation,weighted_table_coalesce_observation]
    exact (executed consume).1,(executed (fun _ => 0)).2⟩


theorem marked_tower_refined_source_raw_whole_states_step_ENTIRE_remaining_bound
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (parent depth : Nat) (input : Nat×Bool)
    (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (bounded : WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent) states)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent)
      (markedTowerRefinedSourceRawWholeStatesStep query depth input states cache).1 := by
  unfold markedTowerRefinedSourceRawWholeStatesStep
  apply weighted_table_coalesce_key_property
  apply marked_tower_refined_source_raw_whole_flatMap_ENTIRE_key_property
  intro entry member current next inside
  change next∈weightedTableScale entry.2
    (markedTowerRefinedSourceRawWholeTransition query depth input entry.1 current).1 at inside
  unfold weightedTableScale at inside
  obtain ⟨original,originalMember,rfl⟩ := List.mem_map.mp inside
  have smaller := marked_tower_refined_source_raw_whole_transition_ENTIRE_remaining_bound query depth input entry.1 current original originalMember
  have before := bounded entry member
  exact Nat.lt_of_le_of_lt smaller before


theorem marked_tower_refined_source_raw_whole_children_DP_ENTIRE_execution
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedSourceRawWholeWQueryModels parent query)
    (depth : Nat) (inputs : List (Nat×Bool)) (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (bounded : WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent) states)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedSourceRawWholeChildrenDP query depth inputs states cache).1 consume=
      weightedTableObservation (markedTowerRefinedChildrenDP
        markedTowerNumericMixedEntryHierarchyGraphW depth inputs states) consume) ∧
    MarkedTowerRefinedSourceRawRecursiveFullModels (markedTowerRefinedSourceRawWholeChildrenDP query depth inputs states cache).2 := by
  induction inputs generalizing states cache with
  | nil => exact ⟨fun _ => rfl,valid⟩
  | cons input inputs ih =>
    have step := marked_tower_refined_source_raw_whole_states_step_ENTIRE_execution query parent callback
      depth input states bounded cache valid
    have remain := marked_tower_refined_source_raw_whole_states_step_ENTIRE_remaining_bound query parent depth input states bounded cache
    have later := ih _ remain _ step.2
    refine ⟨?_,later.2⟩
    intro consume
    refine (later.1 consume).trans ?_
    rw [markedTowerRefinedChildrenDP,marked_tower_refined_children_DP_ENTIRE_derivation_quotient,
      marked_tower_refined_children_DP_ENTIRE_derivation_quotient]
    exact step.1 _


theorem marked_tower_refined_source_raw_whole_children_ENTIRE_execution
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedSourceRawWholeWQueryModels parent query)
    (depth : Nat) (inputs : List (Nat×Bool)) (size proper free : Nat) (smaller : size<parent)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedSourceRawWholeChildren query depth inputs size proper free cache).1 consume=
      weightedTableObservation (markedTowerRefinedChildrenDictionary
        markedTowerNumericMixedEntryHierarchyGraphW depth inputs size proper free) consume) ∧
    MarkedTowerRefinedSourceRawRecursiveFullModels (markedTowerRefinedSourceRawWholeChildren query depth inputs size proper free cache).2 := by
  cases found : markedTowerSourceMemoFind (size,proper,inputs.length,depth,free,inputs) cache.children with
  | some table =>
    simp only [markedTowerRefinedSourceRawWholeChildren,found]
    exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ valid.runtime.children table found rfl,valid⟩
  | none =>
    have bounded : WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent)
        [((size,proper,free,markedTowerRefinedChildrenZero depth),1)] := by
      intro entry member
      have same := List.mem_singleton.mp member
      subst entry
      exact smaller
    have executed := marked_tower_refined_source_raw_whole_children_DP_ENTIRE_execution query parent callback depth inputs
      [((size,proper,free,markedTowerRefinedChildrenZero depth),1)] bounded cache valid
    let run := markedTowerRefinedSourceRawWholeChildrenDP query depth inputs
      [((size,proper,free,markedTowerRefinedChildrenZero depth),1)] cache
    have tableCorrect : MarkedTowerRefinedChildrenRuntimeTableCorrect
        (size,proper,inputs.length,depth,free,inputs) (markedTowerRefinedChildrenFinal run.1) := by
      intro _ consume
      rw [markedTowerRefinedChildrenDictionary,marked_tower_refined_children_final_ENTIRE_consumer,
        marked_tower_refined_children_final_ENTIRE_consumer,executed.1]
    simp only [markedTowerRefinedSourceRawWholeChildren,found]
    exact ⟨tableCorrect rfl,⟨⟨⟨executed.2.runtime.orbits,executed.2.runtime.lift,executed.2.runtime.w,executed.2.runtime.options,
      marked_tower_source_memo_ENTIRE_store _ _ _ _ executed.2.runtime.children tableCorrect⟩,executed.2.closed,executed.2.disk,executed.2.groups⟩,executed.2.2⟩⟩


theorem marked_tower_refined_source_raw_whole_M_item_ENTIRE_execution
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedSourceRawWholeWQueryModels parent query)
    (depth size proper free : Nat) (smaller : size<parent) (factor : Int)
    (entry : MarkedTowerRefinedMOrbitKey × Int)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedSourceRawWholeMItem query depth size proper free factor entry cache).1 consume=
      weightedTableObservation (weightedTableScale entry.2 (weightedTableScale factor
        (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth entry.1)
          (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own)
            (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW
              depth entry.1.2.1 size proper free))))) consume ∧
    MarkedTowerRefinedSourceRawRecursiveFullModels
      (markedTowerRefinedSourceRawWholeMItem query depth size proper free factor entry cache).2 := by
  have run := marked_tower_refined_source_raw_whole_children_ENTIRE_execution query parent callback depth entry.1.2.1
    size proper free smaller cache valid
  refine ⟨?_,run.2⟩
  unfold markedTowerRefinedSourceRawWholeMItem
  simp only [weighted_table_scale_observation,weighted_table_bind_observation,weighted_table_pushforward_observation,run.1]

noncomputable def markedTowerRefinedSourceRawWholeWTmp {F G K V : Type}
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedShapeFullContext F G K V) :=
  if MarkedTowerRefinedLiteralWGroupRejected size marks em sigma sing j then ([],cache) else
    let called := markedTowerRefinedSourceRawRecursiveFullMQuery (sing+sigma+j+1) j sigma cache
    let current := called.2
    let factor := markedTowerNumericWParentLabelFactor size marks em sigma sing
    if factor=0 then ([],current) else
      let run := markedTowerLevelStateFlatMap
        (markedTowerRefinedSourceRawWholeMItem query depth (size-1-sigma-sing)
          (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))) (factor : Int)) called.1 current
      (weightedTableCoalesce run.1,run.2)


noncomputable def markedTowerRefinedSourceRawWholeWDividedGroup {F G K V : Type}
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedShapeFullContext F G K V) :=
  let run := markedTowerRefinedSourceRawWholeWTmp query size marks em sigma sing j depth cache
  (run.1.map (fun entry => (entry.1,entry.2/(Factorial j : Int))),run.2)


noncomputable def markedTowerRefinedSourceRawWholeWOut {F G K V : Type}
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (size marks : Nat) (em : Bool)
    (depth : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedShapeFullContext F G K V) :=
  if marks≤size then
    if bitValue em≤marks then
      let run := markedTowerLevelStateFlatMap (fun sigma =>
        markedTowerLevelStateFlatMap (fun j =>
          markedTowerLevelStateFlatMap (fun sing =>
            markedTowerRefinedSourceRawWholeWDividedGroup query size marks em sigma sing j depth)
            (List.range size)) (List.range (marks-bitValue em+1))) (List.range (marks-bitValue em+1)) cache
      (weightedTableCoalesce run.1,run.2)
    else ([],cache)
  else ([],cache)


noncomputable def markedTowerRefinedSourceRawWholeWFuel {F G K V : Type} : Nat → (MarkedTowerRefinedShapeFullWQuery F G K V)
  | 0,size,marks,em,depth,cache =>
    ((markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt).getD [],cache)
  | fuel+1,size,marks,em,depth,cache =>
    match markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt with
    | some table => (table,cache)
    | none =>
      let run := markedTowerRefinedSourceRawWholeWOut (markedTowerRefinedSourceRawWholeWFuel fuel) size marks em depth cache
      (run.1,markedTowerRefinedSourceRawWholeStoreW (size,marks,em,depth) run.1 run.2)


noncomputable def markedTowerRefinedSourceRawWholeW {F G K V : Type} : (MarkedTowerRefinedShapeFullWQuery F G K V) :=
  fun size marks em depth => markedTowerRefinedSourceRawWholeWFuel (size+1) size marks em depth


theorem marked_tower_refined_source_raw_whole_W_tmp_ENTIRE_execution
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (size marks : Nat) (em : Bool)
    (callback : MarkedTowerRefinedSourceRawWholeWQueryModels size query)
    (sigma sing j depth : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V))
    (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedSourceRawWholeWTmp query size marks em sigma sing j depth cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedLiteralWTmp markedTowerNumericMixedEntryHierarchyGraphW size marks em sigma sing j depth
          markedTowerRefinedOrbitColdCache) consume) ∧
    MarkedTowerRefinedSourceRawRecursiveFullModels (markedTowerRefinedSourceRawWholeWTmp query size marks em sigma sing j depth cache).2 := by
  by_cases rejected : MarkedTowerRefinedLiteralWGroupRejected size marks em sigma sing j
  · simp only [markedTowerRefinedSourceRawWholeWTmp,ite_eq_left rejected,markedTowerRefinedLiteralWTmp,
      ite_eq_left (Or.inl rejected)]
    exact ⟨fun _ => trivial,valid⟩
  · have smaller : size-1-sigma-sing<size := by
      have positive : 0<size := by
        have notSmall : ¬size<1+sigma+sing+2*j := fun small => rejected (Or.inr (Or.inr (Or.inl small)))
        omega
      omega
    let called := markedTowerRefinedSourceRawRecursiveFullMQuery (sing+sigma+j+1) j sigma cache
    let current := called.2
    have queried := marked_tower_refined_source_raw_recursive_full_ENTIRE_M_dictionary (sing+sigma+j+1) j sigma cache valid
    have models : MarkedTowerRefinedSourceRawRecursiveFullModels current := queried.2.1
    have native := marked_tower_refined_M_orbit_cached_ENTIRE_dictionary (sing+sigma+j+1) j sigma
      (markedTowerRefinedShapeFFOrbitView cache.orbits) valid.runtime.orbits
    have bridge : ∀ consume,weightedTableObservation called.1 consume=
        weightedTableObservation (markedTowerRefinedMOrbitCached (sing+sigma+j+1) j sigma
          (markedTowerRefinedShapeFFOrbitView cache.orbits)).1 consume :=
      marked_tower_source_table_ENTIRE_permutation_observation _ _ (queried.1.trans native.1.symm)
    by_cases factor : markedTowerNumericWParentLabelFactor size marks em sigma sing=0
    · simp only [markedTowerRefinedSourceRawWholeWTmp,ite_eq_right rejected,ite_eq_left factor,
        markedTowerRefinedLiteralWTmp,ite_eq_left (Or.inr factor)]
      exact ⟨fun _ => trivial,models⟩
    · let visit := markedTowerRefinedSourceRawWholeMItem query depth (size-1-sigma-sing)
        (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))
        (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)
      have executed : ∀ consume,
          weightedTableObservation (markedTowerLevelStateFlatMap visit called.1 current).1 consume=
            weightedTableObservation
              (weightedTableScale (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)
                (markedTowerRefinedMChildrenNumerator markedTowerNumericMixedEntryHierarchyGraphW
                  (sing+sigma+j+1) j sigma depth (size-1-sigma-sing)
                  (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))) (markedTowerRefinedShapeFFOrbitView cache.orbits))) consume ∧
          MarkedTowerRefinedSourceRawRecursiveFullModels (markedTowerLevelStateFlatMap visit called.1 current).2 := by
        intro consume
        have loop := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedSourceRawRecursiveFullModels visit
          (fun entry => weightedTableScale entry.2
            (weightedTableScale (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)
              (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth entry.1)
                (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own)
                  (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW depth entry.1.2.1
                    (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))))))))
          consume called.1 (fun entry _ state stateValid =>
            marked_tower_refined_source_raw_whole_M_item_ENTIRE_execution query size callback depth _ _ _ smaller _ entry state stateValid consume)
          current models
        refine ⟨loop.1.trans ?_,loop.2⟩
        change weightedTableObservation (weightedTableBind called.1
          (fun key => weightedTableScale (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)
            (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth key)
              (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own)
                (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW depth key.2.1
                  (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))))))) consume=_
        rw [weighted_table_bind_observation,weighted_table_scale_observation,
          markedTowerRefinedMChildrenNumerator,weighted_table_coalesce_observation,weighted_table_bind_observation,bridge]
        simp only [weighted_table_scale_observation]
        unfold weightedTableObservation
        rw [←sum_map_mul_left_integer]
        apply congrArg List.sum
        apply List.map_congr_left
        intro entry _
        dsimp only
        ac_rfl
      have accepted : ¬(MarkedTowerRefinedLiteralWGroupRejected size marks em sigma sing j ∨
          markedTowerNumericWParentLabelFactor size marks em sigma sing=0) :=
        fun bad => bad.elim rejected factor
      refine ⟨?_,by
        simpa only [markedTowerRefinedSourceRawWholeWTmp,ite_eq_right rejected,ite_eq_right factor]
          using (executed (fun _ => 0)).2⟩
      intro consume
      simp only [markedTowerRefinedSourceRawWholeWTmp,ite_eq_right rejected,ite_eq_right factor,
        markedTowerRefinedLiteralWTmp,ite_eq_right accepted]
      rw [weighted_table_coalesce_observation,(executed consume).1,
        weighted_table_coalesce_observation,weighted_table_scale_observation,weighted_table_scale_observation]
      rw [marked_tower_refined_runtime_M_ENTIRE_orbit_cache_independence _ _ _ _ _ _ _ _
        (markedTowerRefinedShapeFFOrbitView cache.orbits) markedTowerRefinedOrbitColdCache valid.runtime.orbits marked_tower_refined_orbit_ENTIRE_cold_models]


theorem marked_tower_refined_source_raw_whole_W_tmp_ENTIRE_unique
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    ((markedTowerRefinedSourceRawWholeWTmp query size marks em sigma sing j depth cache).1.map Prod.fst).Nodup := by
  unfold markedTowerRefinedSourceRawWholeWTmp
  split
  · exact List.nodup_nil
  · dsimp only
    split
    · exact List.nodup_nil
    · exact marked_tower_source_table_coalesce_ENTIRE_unique _


theorem marked_tower_refined_source_raw_whole_W_group_ENTIRE_execution
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (size marks : Nat) (em : Bool)
    (callback : MarkedTowerRefinedSourceRawWholeWQueryModels size query)
    (sigma sing j depth : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V))
    (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedSourceRawWholeWDividedGroup query size marks em sigma sing j depth cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedLiteralWDividedGroup markedTowerNumericMixedEntryHierarchyGraphW
          size marks em sigma sing j depth markedTowerRefinedOrbitColdCache) consume) ∧
    MarkedTowerRefinedSourceRawRecursiveFullModels
      (markedTowerRefinedSourceRawWholeWDividedGroup query size marks em sigma sing j depth cache).2 := by
  have tmp := marked_tower_refined_source_raw_whole_W_tmp_ENTIRE_execution query size marks em callback sigma sing j depth cache valid
  refine ⟨?_,tmp.2⟩
  intro consume
  unfold markedTowerRefinedSourceRawWholeWDividedGroup markedTowerRefinedLiteralWDividedGroup
  apply weighted_table_lookup_observation_ext
  intro wanted
  have referenceUnique : ((markedTowerRefinedLiteralWTmp markedTowerNumericMixedEntryHierarchyGraphW
      size marks em sigma sing j depth markedTowerRefinedOrbitColdCache).map Prod.fst).Nodup := by
    unfold markedTowerRefinedLiteralWTmp
    split
    · exact List.nodup_nil
    · exact marked_tower_source_table_coalesce_ENTIRE_unique _
  rw [marked_tower_source_table_ENTIRE_map_weights_lookup _
      (marked_tower_refined_source_raw_whole_W_tmp_ENTIRE_unique query size marks em sigma sing j depth cache)
      (fun weight => weight/(Factorial j : Int)) (Int.zero_ediv _) wanted,
    marked_tower_source_table_ENTIRE_map_weights_lookup _ referenceUnique
      (fun weight => weight/(Factorial j : Int)) (Int.zero_ediv _) wanted]
  exact congrArg (fun weight => weight/(Factorial j : Int)) (tmp.1 _)


theorem marked_tower_refined_source_raw_whole_W_out_ENTIRE_execution
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (size marks : Nat) (em : Bool)
    (callback : MarkedTowerRefinedSourceRawWholeWQueryModels size query)
    (depth : Nat) (positive : 0<depth)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedSourceRawWholeWOut query size marks em depth cache).1 consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume) ∧
    MarkedTowerRefinedSourceRawRecursiveFullModels (markedTowerRefinedSourceRawWholeWOut query size marks em depth cache).2 := by
  by_cases within : marks≤size
  · by_cases marked : bitValue em≤marks
    · let run := markedTowerLevelStateFlatMap (fun sigma =>
        markedTowerLevelStateFlatMap (fun j =>
          markedTowerLevelStateFlatMap (fun sing =>
            markedTowerRefinedSourceRawWholeWDividedGroup query size marks em sigma sing j depth)
            (List.range size)) (List.range (marks-bitValue em+1))) (List.range (marks-bitValue em+1)) cache
      have executed : ∀ consume,weightedTableObservation run.1 consume=
          weightedTableObservation
            ((List.range (marks-bitValue em+1)).flatMap (fun sigma =>
              (List.range (marks-bitValue em+1)).flatMap (fun j =>
                (List.range size).flatMap (fun sing => markedTowerRefinedLiteralWDividedGroup
                  markedTowerNumericMixedEntryHierarchyGraphW size marks em sigma sing j depth
                    markedTowerRefinedOrbitColdCache)))) consume ∧
          MarkedTowerRefinedSourceRawRecursiveFullModels run.2 := by
        intro consume
        apply marked_tower_refined_state_flatMap_ENTIRE_observation
        intro sigma _ current models
        apply marked_tower_refined_state_flatMap_ENTIRE_observation
        intro j _ current models
        apply marked_tower_refined_state_flatMap_ENTIRE_observation
        intro sing _ current models
        have group := marked_tower_refined_source_raw_whole_W_group_ENTIRE_execution query size marks em callback
          sigma sing j depth current models
        exact ⟨group.1 consume,group.2⟩
        all_goals assumption
      have counted : ∀ consume,weightedTableObservation run.1 consume=
          weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume := by
        intro consume
        have original := marked_tower_refined_literal_W_ENTIRE_source_out_original_graph size marks em within
          depth positive markedTowerNumericMixedEntryHierarchyGraphW (fun _ _ _ _ _ _ _ => rfl)
          markedTowerRefinedOrbitColdCache marked_tower_refined_orbit_ENTIRE_cold_models consume
        rw [markedTowerRefinedLiteralWOut,ite_eq_left marked,weighted_table_coalesce_observation] at original
        exact (executed consume).1.trans original
      simp only [markedTowerRefinedSourceRawWholeWOut,ite_eq_left within,ite_eq_left marked]
      exact ⟨fun consume => (weighted_table_coalesce_observation _ consume).trans (counted consume),
        (executed (fun _ => 0)).2⟩
    · have invalid : ¬(bitValue em≤marks ∧ marks+bitValue (!em)≤size) := fun state => marked state.1
      simp only [markedTowerRefinedSourceRawWholeWOut,ite_eq_left within,ite_eq_right marked,
        markedTowerNumericMixedEntryHierarchyGraphW,ite_eq_right invalid]
      exact ⟨fun _ => trivial,valid⟩
  · have invalid : ¬(bitValue em≤marks ∧ marks+bitValue (!em)≤size) := by omega
    simp only [markedTowerRefinedSourceRawWholeWOut,ite_eq_right within,
      markedTowerNumericMixedEntryHierarchyGraphW,ite_eq_right invalid]
    exact ⟨fun _ => trivial,valid⟩


/-- Actual Wd assignment preserves all other TT populations and the entire
FF state, while deriving the new complete cache model from the stored value. -/
theorem marked_tower_refined_source_raw_whole_ENTIRE_W_assignment_models
    (key : MarkedTowerWCacheKey) (table : FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache)
    (correct : MarkedTowerRefinedWRuntimeTableCorrect key table) :
    MarkedTowerRefinedSourceRawRecursiveFullModels (markedTowerRefinedSourceRawWholeStoreW key table cache) ∧
      markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect (markedTowerRefinedSourceRawWholeStoreW key table cache).tt=
        markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect cache.tt ∧
      markedTowerRefinedShapeFFForeignView (markedTowerRefinedSourceRawWholeStoreW key table cache).orbits.ff=
        markedTowerRefinedShapeFFForeignView cache.orbits.ff := by
  let view := markedTowerRefinedShapeFullView cache
  have operations := marked_tower_refined_public_degree_ENTIRE_shared_W_operations key table view
  have retained {A : Type} (select : MarkedTowerRefinedDegreeTTEntry K V → Option A)
      (outside : ∀ key table,select (.wd key table)=none) :
      markedTowerNamespaceView select (markedTowerRefinedDegreeStoreW key table view).tt=
        markedTowerNamespaceView select view.tt := by
    rw [←marked_tower_refined_public_degree_ENTIRE_nonW_projection select outside,operations.2.2,
      marked_tower_refined_public_degree_ENTIRE_nonW_projection select outside]
  refine ⟨⟨?_,valid.2⟩,operations.2.2,rfl⟩
  constructor
  · change MarkedTowerRefinedRuntimeCacheModels
      (markedTowerRefinedDegreeRuntimeView (markedTowerRefinedDegreeStoreW key table view))
    rw [operations.2.1]
    exact ⟨valid.runtime.orbits,valid.runtime.lift,
      marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.runtime.w correct,valid.runtime.options,valid.runtime.children⟩
  · change MarkedTowerSourceMemoModels MarkedTowerRefinedPublicDegreeTableCorrect
      (markedTowerNamespaceView markedTowerRefinedDegreeClosedSelect (markedTowerRefinedDegreeStoreW key table view).tt)
    rw [retained markedTowerRefinedDegreeClosedSelect (fun _ _ => rfl)]
    exact valid.closed
  · intro disk found
    change markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect ()
      (markedTowerRefinedDegreeStoreW key table view).tt=some disk at found
    apply valid.disk disk
    rw [marked_tower_namespace_ENTIRE_lookup] at found ⊢
    rw [retained markedTowerRefinedDegreeDiskSelect (fun _ _ => rfl)] at found
    exact found
  · exact valid.groups

/-- Every adequate fuel executes the whole recursive source-row W and actual
Wd lookup/store. Hits use valid stored values; misses derive all child calls
by strict physical-size descent, without a supplied W or graph grammar. -/
theorem marked_tower_refined_source_raw_whole_W_fuel_ENTIRE_execution
    (fuel size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth) (enough : size<fuel)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedSourceRawWholeWFuel fuel size marks em depth cache).1 consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume) ∧
      MarkedTowerRefinedSourceRawRecursiveFullModels (markedTowerRefinedSourceRawWholeWFuel fuel size marks em depth cache).2 := by
  induction fuel generalizing size marks em depth cache with
  | zero => omega
  | succ fuel ih =>
    have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt
    cases found : markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt with
    | some table =>
      have hit := marked_tower_source_memo_ENTIRE_find _ _ _ valid.runtime.w table (lookup.symm.trans found)
      simp only [markedTowerRefinedSourceRawWholeWFuel,found]
      exact ⟨hit positive,valid⟩
    | none =>
      have callback : MarkedTowerRefinedSourceRawWholeWQueryModels (F:=F) (G:=G) (K:=K) (V:=V) size (markedTowerRefinedSourceRawWholeWFuel fuel) := by
        intro child smaller childMarks childEntry childDepth childPositive current models
        exact ih child childMarks childEntry childDepth childPositive (by omega) current models
      have executed := marked_tower_refined_source_raw_whole_W_out_ENTIRE_execution (markedTowerRefinedSourceRawWholeWFuel fuel)
        size marks em callback depth positive cache valid
      have tableCorrect : MarkedTowerRefinedWRuntimeTableCorrect (size,marks,em,depth)
          (markedTowerRefinedSourceRawWholeWOut (markedTowerRefinedSourceRawWholeWFuel fuel) size marks em depth cache).1 :=
        fun _ => executed.1
      have stored := marked_tower_refined_source_raw_whole_ENTIRE_W_assignment_models (size,marks,em,depth) _ _ executed.2 tableCorrect
      simp only [markedTowerRefinedSourceRawWholeWFuel,found]
      exact ⟨executed.1,stored.1⟩

theorem marked_tower_refined_source_raw_whole_W_ENTIRE_execution
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedSourceRawWholeW size marks em depth cache).1 consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume) ∧
      MarkedTowerRefinedSourceRawRecursiveFullModels (markedTowerRefinedSourceRawWholeW size marks em depth cache).2 :=
  marked_tower_refined_source_raw_whole_W_fuel_ENTIRE_execution (size+1) size marks em depth positive (by omega) cache valid

theorem marked_tower_refined_source_raw_whole_W_ENTIRE_callback_models (parent : Nat) :
    MarkedTowerRefinedSourceRawWholeWQueryModels parent (markedTowerRefinedSourceRawWholeW (F:=F) (G:=G) (K:=K) (V:=V)) := by
  intro size _ marks em depth positive cache valid
  exact marked_tower_refined_source_raw_whole_W_ENTIRE_execution size marks em depth positive cache valid
theorem marked_tower_refined_source_raw_whole_W_ENTIRE_group_divmod
    (size marks : Nat) (em : Bool)
    (state : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (positive : 0<depth) (sigmaBound : sigma≤marks-bitValue em)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache)
    (wanted : MarkedTowerRefinedSourceSignature) :
    (Factorial j : Int)*weightedTableLookup
      (markedTowerRefinedSourceRawWholeWDividedGroup markedTowerRefinedSourceRawWholeW size marks em sigma sing j depth cache).1 wanted=
      weightedTableLookup
        (markedTowerRefinedSourceRawWholeWTmp markedTowerRefinedSourceRawWholeW size marks em sigma sing j depth cache).1 wanted ∧
    weightedTableLookup
      (markedTowerRefinedSourceRawWholeWTmp markedTowerRefinedSourceRawWholeW size marks em sigma sing j depth cache).1 wanted % (Factorial j : Int)=0 := by
  have tmp := marked_tower_refined_source_raw_whole_W_tmp_ENTIRE_execution markedTowerRefinedSourceRawWholeW size marks em
    (marked_tower_refined_source_raw_whole_W_ENTIRE_callback_models _) sigma sing j depth cache valid
  have divisible : (Factorial j : Int)∣weightedTableLookup
      (markedTowerRefinedSourceRawWholeWTmp markedTowerRefinedSourceRawWholeW size marks em sigma sing j depth cache).1 wanted := by
    change (Factorial j : Int)∣weightedTableObservation _ (fun signature => if signature=wanted then 1 else 0)
    rw [tmp.1]
    exact marked_tower_refined_literal_W_ENTIRE_tmp_divisible size marks em state sigma sing j depth positive
      sigmaBound markedTowerNumericMixedEntryHierarchyGraphW (fun _ _ _ _ _ _ _ => rfl)
      markedTowerRefinedOrbitColdCache marked_tower_refined_orbit_ENTIRE_cold_models wanted
  constructor
  · unfold markedTowerRefinedSourceRawWholeWDividedGroup
    rw [marked_tower_source_table_ENTIRE_map_weights_lookup _
      (marked_tower_refined_source_raw_whole_W_tmp_ENTIRE_unique markedTowerRefinedSourceRawWholeW size marks em sigma sing j depth cache)
      (fun weight => weight/(Factorial j : Int)) (Int.zero_ediv _) wanted]
    exact Int.mul_ediv_cancel' divisible
  · obtain ⟨multiple,same⟩ := divisible
    rw [same]
    exact Int.mul_emod_right _ _


theorem marked_tower_refined_source_raw_whole_W_ENTIRE_original_graph_output_fiber
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache)
    (wanted : MarkedTowerRefinedSourceSignature) :
    weightedTableLookup (markedTowerRefinedSourceRawWholeW size marks em depth cache).1 wanted=
      if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
        ((if em then 1 else size-marks : Nat) : Int)*
          (finiteCardinality ⟨subtypeListing
            (markedTowerNumericHierarchyGraphDataListing (size,marks,em) depth)
            (fun data => markedTowerNumericHierarchyGraphDataSignature (size,marks,em) depth data=wanted)⟩ : Int)
      else 0 := by
  unfold weightedTableLookup
  rw [(marked_tower_refined_source_raw_whole_W_ENTIRE_execution size marks em depth positive cache valid).1]
  unfold markedTowerNumericMixedEntryHierarchyGraphW
  split
  · rw [weighted_table_scale_observation,
      marked_tower_numeric_hierarchy_ENTIRE_fixed_entry_graph_W_observation (size,marks,em) depth,
      finite_listing_indicator_count_integer]
  · rfl


theorem marked_tower_refined_source_raw_whole_W_ENTIRE_actual_physical_graph_recurrence
    {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
    (different : fresh≠header) (unmarked : ¬marks fresh) (depth : Nat) (positive : 0<depth)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth).elements.map
      (fun data => consume (markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data))).sum=
      markedTowerRefinedReturnedPrunedMObservation
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length depth
        (fun size count em level => (markedTowerRefinedSourceRawWholeW size count em level cache).1) (markedTowerRefinedShapeFFOrbitView cache.orbits) consume :=
  (marked_tower_returned_ENTIRE_original_graph_cached_M_recurrence vertices header fresh marks
    different unmarked depth (fun size count em level => (markedTowerRefinedSourceRawWholeW size count em level cache).1)
    (fun child _ childMarks childEntry childDepth childPositive observe =>
      (marked_tower_refined_source_raw_whole_W_ENTIRE_execution child childMarks childEntry childDepth childPositive cache valid).1 observe)
    (markedTowerRefinedShapeFFOrbitView cache.orbits) valid.runtime.orbits positive consume).trans
      (marked_tower_refined_returned_ENTIRE_cached_M_remaining_mark_pruning _ _ _ _ (markedTowerRefinedShapeFFOrbitView cache.orbits) valid.runtime.orbits consume)


theorem marked_tower_refined_source_raw_whole_W_ENTIRE_actual_physical_graph_output_fiber
    {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
    (different : fresh≠header) (unmarked : ¬marks fresh) (depth : Nat) (positive : 0<depth)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache)
    (wanted : MarkedTowerRefinedSourceSignature) :
    markedTowerRefinedReturnedPrunedMObservation
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length depth
        (fun size count em level => (markedTowerRefinedSourceRawWholeW size count em level cache).1) (markedTowerRefinedShapeFFOrbitView cache.orbits)
        (fun signature => if signature=wanted then 1 else 0)=
      (finiteCardinality ⟨subtypeListing
        (markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth)
        (fun data => markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data=wanted)⟩ : Int) :=
  (marked_tower_refined_source_raw_whole_W_ENTIRE_actual_physical_graph_recurrence vertices header fresh marks
    different unmarked depth positive cache valid _).symm.trans (finite_listing_indicator_count_integer _ _)



noncomputable def markedTowerRefinedSourceRawWholeRItem {F G K V : Type} (size proper free : Nat) (factor : Int)
    (entry : MarkedTowerRefinedROrbitKey × Int) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedShapeFullContext F G K V) :=
  let run := markedTowerRefinedSourceRawWholeChildren markedTowerRefinedSourceRawWholeW 0
    (entry.1.1.map (fun target => (target,false))) size proper free cache
  (weightedTableScale entry.2 (weightedTableScale factor
    (weightedTablePushforward (markedTowerRefinedRootDegreeMerge entry.1.2) run.1)),run.2)


noncomputable def markedTowerRefinedSourceRawWholeRChildrenNumerator {F G K V : Type}
    (m J sigma size proper free : Nat) (factor : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedShapeFullContext F G K V) :=
  let called := markedTowerRefinedSourceRawRecursiveFullRQuery m J sigma cache
  let current := called.2
  if factor=0 then ([],current) else
    let run := markedTowerLevelStateFlatMap (markedTowerRefinedSourceRawWholeRItem size proper free (factor : Int)) called.1 current
    (weightedTableCoalesce run.1,run.2)


theorem marked_tower_refined_source_raw_whole_R_item_ENTIRE_execution
    (size proper free : Nat) (factor : Int) (entry : MarkedTowerRefinedROrbitKey × Int)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedSourceRawWholeRItem size proper free factor entry cache).1 consume=
      weightedTableObservation (weightedTableScale entry.2 (weightedTableScale factor
        (weightedTablePushforward (markedTowerRefinedRootDegreeMerge entry.1.2)
          (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW 0
            (entry.1.1.map (fun target => (target,false))) size proper free)))) consume ∧
    MarkedTowerRefinedSourceRawRecursiveFullModels (markedTowerRefinedSourceRawWholeRItem size proper free factor entry cache).2 := by
  have run := marked_tower_refined_source_raw_whole_children_ENTIRE_execution markedTowerRefinedSourceRawWholeW (size+1)
    (marked_tower_refined_source_raw_whole_W_ENTIRE_callback_models _) 0
    (entry.1.1.map (fun target => (target,false))) size proper free (by omega) cache valid
  exact ⟨by
    unfold markedTowerRefinedSourceRawWholeRItem
    simp only [weighted_table_scale_observation,weighted_table_pushforward_observation,run.1],run.2⟩


theorem marked_tower_refined_source_raw_whole_R_children_numerator_ENTIRE_execution
    (m J sigma size proper free factor : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V))
    (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedSourceRawWholeRChildrenNumerator m J sigma size proper free factor cache).1 consume=
      (factor : Int)*weightedTableObservation
        (markedTowerRefinedRChildrenNumerator markedTowerNumericMixedEntryHierarchyGraphW
          m J sigma size proper free (markedTowerRefinedShapeFFOrbitView cache.orbits)) consume) ∧
    MarkedTowerRefinedSourceRawRecursiveFullModels
      (markedTowerRefinedSourceRawWholeRChildrenNumerator m J sigma size proper free factor cache).2 := by
  let called := markedTowerRefinedSourceRawRecursiveFullRQuery m J sigma cache
  let current := called.2
  have queried := marked_tower_refined_source_raw_recursive_full_ENTIRE_R_dictionary m J sigma cache valid
  have models : MarkedTowerRefinedSourceRawRecursiveFullModels current := queried.2.1
  have native := marked_tower_refined_R_orbit_cached_ENTIRE_dictionary m J sigma
    (markedTowerRefinedShapeFFOrbitView cache.orbits) valid.runtime.orbits
  have bridge : ∀ consume,weightedTableObservation called.1 consume=
      weightedTableObservation (markedTowerRefinedROrbitCached m J sigma (markedTowerRefinedShapeFFOrbitView cache.orbits)).1 consume :=
    marked_tower_source_table_ENTIRE_permutation_observation _ _ (queried.1.trans native.1.symm)
  by_cases zero : factor=0
  · simp only [markedTowerRefinedSourceRawWholeRChildrenNumerator,zero,ite_true,Int.natCast_zero,Int.zero_mul]
    exact ⟨fun _ => by trivial,models⟩
  · let visit := markedTowerRefinedSourceRawWholeRItem (F:=F) (G:=G) (K:=K) (V:=V) size proper free (factor : Int)
    have loop : ∀ consume,weightedTableObservation
        (markedTowerLevelStateFlatMap visit called.1 current).1 consume=
        (factor : Int)*weightedTableObservation (markedTowerRefinedRChildrenNumerator
          markedTowerNumericMixedEntryHierarchyGraphW m J sigma size proper free (markedTowerRefinedShapeFFOrbitView cache.orbits)) consume ∧
        MarkedTowerRefinedSourceRawRecursiveFullModels (markedTowerLevelStateFlatMap visit called.1 current).2 := by
      intro consume
      have run := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedSourceRawRecursiveFullModels visit
        (fun entry => weightedTableScale entry.2 (weightedTableScale (factor : Int)
          (weightedTablePushforward (markedTowerRefinedRootDegreeMerge entry.1.2)
            (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW 0
              (entry.1.1.map (fun target => (target,false))) size proper free))))
        consume called.1 (fun entry _ state stateValid =>
          marked_tower_refined_source_raw_whole_R_item_ENTIRE_execution size proper free (factor : Int) entry state stateValid consume)
        current models
      refine ⟨run.1.trans ?_,run.2⟩
      change weightedTableObservation (weightedTableBind called.1
        (fun key => weightedTableScale (factor : Int)
          (weightedTablePushforward (markedTowerRefinedRootDegreeMerge key.2)
            (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW 0
              (key.1.map (fun target => (target,false))) size proper free)))) consume=_
      rw [weighted_table_bind_observation,markedTowerRefinedRChildrenNumerator,
        weighted_table_coalesce_observation,weighted_table_bind_observation,bridge]
      simp only [weighted_table_scale_observation]
      unfold weightedTableObservation
      rw [←sum_map_mul_left_integer]
      apply congrArg List.sum
      apply List.map_congr_left
      intro entry _
      dsimp only
      ac_rfl
    simp only [markedTowerRefinedSourceRawWholeRChildrenNumerator,ite_eq_right zero]
    exact ⟨fun consume => (weighted_table_coalesce_observation _ consume).trans (loop consume).1,
      (loop (fun _ => 0)).2⟩


universe sourceWGraphU
theorem marked_tower_refined_source_raw_whole_R_children_numerator_ENTIRE_physical_consumer
    {C : Type sourceWGraphU} {h : C} (vertices : FiniteListing C) {marks children : C → Prop}
    (colors : LevelSlotColorSpec h marks children none)
    (size proper free factor : Nat) (exhaust : size=free+proper)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedSourceRawWholeRChildrenNumerator vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) size proper free factor cache).1 consume=
      (factor : Int)*
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) none).elements.map (fun graph =>
        weightedTableObservation
          (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW 0
            (markedTowerFlatRefinedChildWord vertices graph.val h children none) size proper free)
          (fun child => consume (sortedMassList
            (((markedTowerFlatRefinedFreeWord vertices graph.val h (fun a => marks a ∨ children a) none).map Prod.fst)++child.2.2))))).sum := by
  rw [(marked_tower_refined_source_raw_whole_R_children_numerator_ENTIRE_execution _ _ _ _ _ _ _ cache valid).1,
    marked_tower_refined_R_children_numerator_ENTIRE_physical_consumer vertices colors size proper free exhaust
      _ (markedTowerRefinedShapeFFOrbitView cache.orbits) valid.runtime.orbits consume]


/-- Empty actual FF/TT state discharges every cache premise for ALL returned
W graph/signature fibers. There is no supplied W/census/cache oracle. -/
theorem marked_tower_refined_source_raw_whole_W_ENTIRE_cold_original_output_fiber
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (wanted : MarkedTowerRefinedSourceSignature) :
    let run := markedTowerRefinedSourceRawWholeW size marks em depth (markedTowerRefinedShapeFullColdContext F G K V)
    weightedTableLookup run.1 wanted=
      (if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
        ((if em then 1 else size-marks : Nat) : Int)*
          (finiteCardinality ⟨subtypeListing (markedTowerNumericHierarchyGraphDataListing (size,marks,em) depth)
            (fun data => markedTowerNumericHierarchyGraphDataSignature (size,marks,em) depth data=wanted)⟩ : Int)
       else 0) ∧ MarkedTowerRefinedSourceRawRecursiveFullModels run.2 :=
  ⟨marked_tower_refined_source_raw_whole_W_ENTIRE_original_graph_output_fiber size marks em depth positive
      (markedTowerRefinedShapeFullColdContext F G K V) (marked_tower_refined_source_raw_recursive_full_ENTIRE_cold_models F G K V) wanted,
    (marked_tower_refined_source_raw_whole_W_ENTIRE_execution size marks em depth positive
      (markedTowerRefinedShapeFullColdContext F G K V) (marked_tower_refined_source_raw_recursive_full_ENTIRE_cold_models F G K V)).2⟩

/-- A real Wd hit returns the complete stored table and skips every recursive
source DP, orbit, lift and child operation, even at zero recursion fuel. -/
theorem marked_tower_refined_source_raw_whole_W_fuel_ENTIRE_hit
    (fuel size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerRefinedShapeFullContext F G K V)
    (table : FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (hit : markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt=some table) :
    markedTowerRefinedSourceRawWholeWFuel fuel size marks em depth cache=(table,cache) := by
  cases fuel <;> simp only [markedTowerRefinedSourceRawWholeWFuel,hit,Option.getD_some]

theorem marked_tower_refined_source_raw_whole_W_ENTIRE_stored
    (size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    let run := markedTowerRefinedSourceRawWholeW size marks em depth cache
    markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) run.2.tt=some run.1 := by
  cases hit : markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt with
  | some table => simp only [markedTowerRefinedSourceRawWholeW,markedTowerRefinedSourceRawWholeWFuel,hit]
  | none =>
    simp only [markedTowerRefinedSourceRawWholeW,markedTowerRefinedSourceRawWholeWFuel,hit]
    let run := markedTowerRefinedSourceRawWholeWOut (markedTowerRefinedSourceRawWholeWFuel size) size marks em depth cache
    have assigned := marked_tower_namespace_ENTIRE_assignment markedTowerRefinedDegreeWSelect
      (fun entry => MarkedTowerRefinedDegreeTTEntry.wd (K:=K) (V:=V) entry.1 entry.2) (fun _ => rfl)
      (size,marks,em,depth) run.1 run.2.tt
    have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedDegreeWSelect (size,marks,em,depth)
      (markedTowerRefinedSourceRawWholeStoreW (size,marks,em,depth) run.1 run.2).tt
    exact lookup.trans ((congrArg (markedTowerSourceMemoFind (size,marks,em,depth)) assigned).trans
      (marked_tower_source_memo_ENTIRE_stored_find _ _ _))

theorem marked_tower_refined_source_raw_whole_W_ENTIRE_repeat
    (size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    let run := markedTowerRefinedSourceRawWholeW size marks em depth cache
    markedTowerRefinedSourceRawWholeW size marks em depth run.2=(run.1,run.2) :=
  marked_tower_refined_source_raw_whole_W_fuel_ENTIRE_hit (size+1) size marks em depth _ _
    (marked_tower_refined_source_raw_whole_W_ENTIRE_stored size marks em depth cache)
theorem marked_tower_refined_source_raw_whole_R_children_numerator_ENTIRE_original_graph_source_census
    {C : Type sourceWGraphU} {h : C} (vertices : FiniteListing C) {marks children : C → Prop}
    (colors : LevelSlotColorSpec h marks children none)
    (size proper free factor : Nat) (exhaust : size=free+proper)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedSourceRawWholeRChildrenNumerator vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) size proper free factor cache).1 consume=
      (factor : Int)*
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) none).elements.map (fun graph =>
        ((markedTowerNumericWChildRowIteration
          (markedTowerFlatRefinedChildWord vertices graph.val h children none).length size proper).map (fun rows =>
          (markedTowerRefinedOrderedGraphChildrenLabelFactor rows free proper : Int)*
            markedTowerRefinedOrderedGraphChildrenSourceObservation 0 rows
              (markedTowerFlatRefinedChildWord vertices graph.val h children none) (markedTowerRefinedChildrenZero 0)
              (fun child => consume (sortedMassList
                (((markedTowerFlatRefinedFreeWord vertices graph.val h (fun a => marks a ∨ children a) none).map Prod.fst)++child.2.2))))).sum)).sum ∧
    MarkedTowerRefinedSourceRawRecursiveFullModels (markedTowerRefinedSourceRawWholeRChildrenNumerator vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) size proper free factor cache).2 := by
  refine ⟨?_,(marked_tower_refined_source_raw_whole_R_children_numerator_ENTIRE_execution _ _ _ _ _ _ _ cache valid).2⟩
  rw [marked_tower_refined_source_raw_whole_R_children_numerator_ENTIRE_physical_consumer vertices colors size proper free factor exhaust cache valid consume]
  apply congrArg (fun total : Int => (factor : Int)*total)
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  exact marked_tower_refined_children_DP_ENTIRE_original_graph_source_census _ _ _ _ _ _



end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
variable {F G K V : Type}

noncomputable def markedTowerRefinedSourceRawWholeStoreClosed {F G K V : Type}
    (key : Int×Int) (table : FiniteWeightedTable (List Int)) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    MarkedTowerRefinedShapeFullContext F G K V :=
  {cache with tt := (markedTowerNamespaceStore markedTowerRefinedDegreeClosedSelect
    (fun entry => .closed entry.1 entry.2) key table cache.tt)}

noncomputable def markedTowerRefinedSourceRawWholeDiskLoad {F G K V : Type} (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    MarkedTowerDegreeDisk×MarkedTowerRefinedShapeFullContext F G K V :=
  match markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect () cache.tt with
  | some disk => (disk,cache)
  | none => ([],{cache with tt := (markedTowerNamespaceStore markedTowerRefinedDegreeDiskSelect
      (fun entry => .disk entry.2) () [] cache.tt)})

noncomputable def markedTowerRootSourceRawWholeRowsGroupNumerator {F G K V : Type}
    (plain proper sigma j sing : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedShapeFullContext F G K V) :=
  if proper-sigma<j then ([],cache) else
    if plain+proper-sigma-sing<2*j then ([],cache) else
      markedTowerRefinedSourceRawWholeRChildrenNumerator (1+sigma+sing+j) j sigma
        (plain+proper-sigma-sing) (proper-sigma) (plain-sing) (Binomial plain sing*Binomial proper sigma) cache


noncomputable def markedTowerRootSourceRawWholeRowsDividedGroup {F G K V : Type}
    (plain proper sigma j sing : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedShapeFullContext F G K V) :=
  let run := markedTowerRootSourceRawWholeRowsGroupNumerator plain proper sigma j sing cache
  ((weightedTableCoalesce run.1).map (fun entry => (entry.1,entry.2/(Factorial j : Int))),run.2)


noncomputable def markedTowerRootSourceRawWholeRowsFlat {F G K V : Type}
    (plain proper : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedShapeFullContext F G K V) :=
  let run := markedTowerRefinedSourceRawRecursiveFullRQuery (plain+proper+1) 0 proper cache
  (weightedTablePushforward Prod.snd run.1,run.2)


noncomputable def markedTowerRootSourceRawWholeRowsPositive {F G K V : Type}
    (plain proper : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedShapeFullContext F G K V) :=
  markedTowerLevelStateFlatMap (fun row : Nat×Nat×Nat =>
    markedTowerRootSourceRawWholeRowsDividedGroup plain proper row.1 row.2.1 row.2.2)
    (markedTowerRootSourceGroups plain proper) cache


noncomputable def markedTowerRootSourceRawWholeRowsMiss {F G K V : Type}
    (plain proper : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedShapeFullContext F G K V) :=
  let flat := markedTowerRootSourceRawWholeRowsFlat plain proper cache
  let nonflat := markedTowerRootSourceRawWholeRowsPositive plain proper flat.2
  (weightedTableCompact (flat.1++nonflat.1),nonflat.2)


/-- Value bridge to the protected original runtime theorem. The source-row
execution retains its own actual state; cache lists are not identified. -/
theorem marked_tower_refined_source_raw_whole_R_children_ENTIRE_runtime_observation
    (m j sigma size proper free factor : Nat) (cache : MarkedTowerRefinedShapeFullContext F G K V)
    (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedSourceRawWholeRChildrenNumerator m j sigma size proper free factor cache).1 consume=
      weightedTableObservation (markedTowerRefinedRuntimeRChildrenNumerator m j sigma size proper free factor
        (markedTowerRefinedDegreeRuntimeView (markedTowerRefinedShapeFullView cache))).1 consume :=
  ((marked_tower_refined_source_raw_whole_R_children_numerator_ENTIRE_execution m j sigma size proper free factor cache valid).1 consume).trans
    ((marked_tower_refined_runtime_R_children_numerator_ENTIRE_execution m j sigma size proper free factor
      (markedTowerRefinedDegreeRuntimeView (markedTowerRefinedShapeFullView cache)) valid.runtime).1 consume).symm

/-- The actual flat source R call runs first and retains its complete FF state
in the real TT caller, before any positive-J group is visited. -/
theorem marked_tower_root_R_ENTIRE_source_raw_whole_rows_full_flat_cache
    (plain proper : Nat) (cache : MarkedTowerRefinedShapeFullContext F G K V) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRootSourceRawWholeRowsFlat plain proper cache).1 consume=
      weightedTableObservation (markedTowerRefinedRootFlatDegreeBoundary (plain+proper+1) proper
        (markedTowerRefinedShapeFFOrbitView cache.orbits)).1 consume ∧
      MarkedTowerRefinedSourceRawRecursiveFullModels (markedTowerRootSourceRawWholeRowsFlat plain proper cache).2 := by
  have run := marked_tower_refined_source_raw_recursive_full_ENTIRE_R_dictionary (plain+proper+1) 0 proper cache valid
  have native := marked_tower_refined_R_orbit_cached_ENTIRE_dictionary (plain+proper+1) 0 proper
    (markedTowerRefinedShapeFFOrbitView cache.orbits) valid.runtime.orbits
  refine ⟨?_,run.2.1⟩
  unfold markedTowerRootSourceRawWholeRowsFlat markedTowerRefinedRootFlatDegreeBoundary
  simp only [weighted_table_pushforward_observation]
  exact marked_tower_source_table_ENTIRE_permutation_observation _ _ (run.1.trans native.1.symm) _

theorem marked_tower_root_R_ENTIRE_source_raw_whole_guarded_rows_full_group_observation
    (plain proper sigma j sing : Nat) (sigmaBound : sigma≤proper)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) (consume : List Nat → Int) :
    let run := markedTowerRootSourceRawWholeRowsGroupNumerator plain proper sigma j sing cache
    weightedTableObservation run.1 consume/(Factorial j : Int)=
      markedTowerRootSourceGuardedGroupObservation plain proper sigma j sing (markedTowerRefinedShapeFFOrbitView cache.orbits) consume ∧
      MarkedTowerRefinedSourceRawRecursiveFullModels run.2 := by
  dsimp only
  unfold markedTowerRootSourceRawWholeRowsGroupNumerator markedTowerRootSourceGuardedGroupObservation
  by_cases marks : proper-sigma<j
  · rw [ite_eq_left marks,ite_eq_left marks]
    exact ⟨by simp [weightedTableObservation],valid⟩
  · rw [ite_eq_right marks,ite_eq_right marks]
    by_cases size : plain+proper-sigma-sing<2*j
    · rw [ite_eq_left size,ite_eq_left size]
      exact ⟨by simp [weightedTableObservation],valid⟩
    · rw [ite_eq_right size,ite_eq_right size]
      have run := marked_tower_refined_source_raw_whole_R_children_numerator_ENTIRE_execution (1+sigma+sing+j) j sigma
        (plain+proper-sigma-sing) (proper-sigma) (plain-sing) (Binomial plain sing*Binomial proper sigma) cache valid
      by_cases own : plain<sing
      · have factor : Binomial plain sing*Binomial proper sigma=0 := by rw [binomial_above plain sing own,Nat.zero_mul]
        refine ⟨?_,run.2⟩
        rw [run.1 consume,factor,marked_tower_root_R_ENTIRE_group_oversize_own_zero plain proper sigma j sing own]
        simp only [Int.natCast_zero,Int.zero_mul,Int.zero_ediv]
      · have pools : plain+proper-sigma-sing=(plain-sing)+(proper-sigma) := by omega
        have order : 1+sigma+sing+j=sing+sigma+j+1 := by omega
        refine ⟨?_,run.2⟩
        rw [run.1 consume,pools,order]
        rfl


theorem marked_tower_root_R_ENTIRE_source_raw_whole_rows_full_group_divisible
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (sigma j sing : Nat)
    (sigmaBound : sigma≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (arityBound : j≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache)
    (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    (Factorial j : Int)∣weightedTableObservation
      (markedTowerRootSourceRawWholeRowsGroupNumerator plain proper sigma j sing cache).1 consume := by
  dsimp only
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  change (Factorial j : Int)∣weightedTableObservation
    (markedTowerRootSourceRawWholeRowsGroupNumerator plain proper sigma j sing cache).1 consume
  unfold markedTowerRootSourceRawWholeRowsGroupNumerator
  split
  · exact ⟨0,by simp [weightedTableObservation]⟩
  · split
    · exact ⟨0,by simp [weightedTableObservation]⟩
    · by_cases own : plain<sing
      · have run := marked_tower_refined_source_raw_whole_R_children_numerator_ENTIRE_execution (1+sigma+sing+j) j sigma
          (plain+proper-sigma-sing) (proper-sigma) (plain-sing) (Binomial plain sing*Binomial proper sigma) cache valid
        have factor : Binomial plain sing*Binomial proper sigma=0 := by rw [binomial_above plain sing own,Nat.zero_mul]
        rw [run.1 consume,factor,Int.natCast_zero,Int.zero_mul]
        exact ⟨0,by simp⟩
      · have pools : plain+proper-sigma-sing=(plain-sing)+(proper-sigma) := by
          change sigma≤proper at sigmaBound; omega
        have order : 1+sigma+sing+j=sing+sigma+j+1 := by omega
        rw [pools,order]
        have counted := marked_tower_root_R_ENTIRE_runtime_original_group_exact_division vertices header marks
          sigma j sing (by omega) (by change j≤proper at arityBound; change j<plain+proper+1; omega)
          (by change sing<plain+1; omega)
          (markedTowerRefinedDegreeRuntimeView (markedTowerRefinedShapeFullView cache)) valid.runtime consume
        rw [marked_tower_refined_source_raw_whole_R_children_ENTIRE_runtime_observation _ _ _ _ _ _ _ cache valid consume]
        exact ⟨_,counted.1⟩


theorem marked_tower_root_R_ENTIRE_source_raw_whole_rows_full_divided_group
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (sigma j sing : Nat)
    (sigmaBound : sigma≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (arityBound : j≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache)
    (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRootSourceRawWholeRowsDividedGroup plain proper sigma j sing cache
    weightedTableObservation run.1 consume=
      markedTowerRootSourceGuardedGroupObservation plain proper sigma j sing (markedTowerRefinedShapeFFOrbitView cache.orbits) consume ∧
      MarkedTowerRefinedSourceRawRecursiveFullModels run.2 := by
  dsimp only
  have run := marked_tower_root_R_ENTIRE_source_raw_whole_guarded_rows_full_group_observation
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma j sing sigmaBound cache valid consume
  refine ⟨?_,run.2⟩
  unfold markedTowerRootSourceRawWholeRowsDividedGroup
  rw [marked_tower_refined_ENTIRE_exact_quotient_observation _
    (marked_tower_source_table_coalesce_ENTIRE_unique _) _
    (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (factorial_positive _)))
    (fun key => by
      unfold weightedTableLookup
      rw [weighted_table_coalesce_observation]
      exact marked_tower_root_R_ENTIRE_source_raw_whole_rows_full_group_divisible vertices header marks sigma j sing
        sigmaBound arityBound cache valid _) consume,weighted_table_coalesce_observation]
  exact run.1


theorem marked_tower_root_R_ENTIRE_source_raw_whole_rows_full_positive_execution
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache reference : (MarkedTowerRefinedShapeFullContext F G K V))
    (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) (referenceValid : MarkedTowerRefinedSourceRawRecursiveFullModels reference)
    (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRootSourceRawWholeRowsPositive plain proper cache
    weightedTableObservation run.1 consume=
      markedTowerRootSourceGuardedPositiveObservation plain proper (markedTowerRefinedShapeFFOrbitView reference.orbits) consume ∧
      MarkedTowerRefinedSourceRawRecursiveFullModels run.2 := by
  dsimp only
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  let groups := markedTowerRootSourceGroups plain proper
  let visit := fun row : Nat×Nat×Nat =>
    markedTowerRootSourceRawWholeRowsDividedGroup (F:=F) (G:=G) (K:=K) (V:=V) plain proper row.1 row.2.1 row.2.2
  have correct : ∀ row∈groups,∀ state,MarkedTowerRefinedSourceRawRecursiveFullModels state →
      weightedTableObservation (visit row state).1 consume=
        weightedTableObservation (visit row reference).1 consume ∧
        MarkedTowerRefinedSourceRawRecursiveFullModels (visit row state).2 := by
    intro row member state stateValid
    have bounds := marked_tower_root_R_ENTIRE_source_group_bounds plain proper row member
    have first := marked_tower_root_R_ENTIRE_source_raw_whole_rows_full_divided_group vertices header marks row.1 row.2.1 row.2.2
      bounds.1 bounds.2.2.1 state stateValid consume
    have second := marked_tower_root_R_ENTIRE_source_raw_whole_rows_full_divided_group vertices header marks row.1 row.2.1 row.2.2
      bounds.1 bounds.2.2.1 reference referenceValid consume
    have same := marked_tower_root_R_ENTIRE_source_guarded_group_cache_independent plain proper row.1 row.2.1 row.2.2
      (markedTowerRefinedShapeFFOrbitView state.orbits) (markedTowerRefinedShapeFFOrbitView reference.orbits) stateValid.runtime.orbits referenceValid.runtime.orbits consume
    exact ⟨first.1.trans (same.trans second.1.symm),first.2⟩
  have run := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedSourceRawRecursiveFullModels visit
    (fun row => (visit row reference).1) consume groups correct cache valid
  refine ⟨run.1.trans ?_,run.2⟩
  rw [weighted_table_ENTIRE_flat_map_observation]
  calc
    _=(groups.map (fun row => markedTowerRootSourceGuardedGroupObservation plain proper
        row.1 row.2.1 row.2.2 (markedTowerRefinedShapeFFOrbitView reference.orbits) consume)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro row member
      have bounds := marked_tower_root_R_ENTIRE_source_group_bounds plain proper row member
      exact (marked_tower_root_R_ENTIRE_source_raw_whole_rows_full_divided_group vertices header marks row.1 row.2.1 row.2.2
        bounds.1 bounds.2.2.1 reference referenceValid consume).1
    _=markedTowerRootSourceGuardedPositiveObservation plain proper (markedTowerRefinedShapeFFOrbitView reference.orbits) consume := by
      simp only [groups,markedTowerRootSourceGroups,flat_map_weight_sum_integer,
        List.map_map,Function.comp_def,markedTowerRootSourceGuardedPositiveObservation]


theorem marked_tower_root_R_ENTIRE_source_raw_whole_rows_full_miss_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache)
    (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRootSourceRawWholeRowsMiss plain proper cache
    weightedTableObservation run.1 consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val))).sum ∧
      MarkedTowerRefinedSourceRawRecursiveFullModels run.2 := by
  dsimp only
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  have flat := marked_tower_root_R_ENTIRE_source_raw_whole_rows_full_flat_cache plain proper cache valid consume
  have nonflat := marked_tower_root_R_ENTIRE_source_raw_whole_rows_full_positive_execution vertices header marks
    (markedTowerRootSourceRawWholeRowsFlat plain proper cache).2 cache flat.2 valid consume
  refine ⟨?_,nonflat.2⟩
  unfold markedTowerRootSourceRawWholeRowsMiss
  rw [weighted_table_compact_observation,weighted_table_observation_append,flat.1,nonflat.1]
  exact (marked_tower_root_R_ENTIRE_flat_first_guarded_source_original_graph_census vertices header marks (markedTowerRefinedShapeFFOrbitView cache.orbits)
    valid.runtime.orbits consume).symm


theorem marked_tower_root_R_ENTIRE_source_raw_whole_rows_full_miss_original_output_fiber
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache)
    (wanted : List Nat) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    weightedTableLookup (markedTowerRootSourceRawWholeRowsMiss plain proper cache).1 wanted=
      (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
        (fun graph => markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val=wanted)⟩ : Int) :=
  (marked_tower_root_R_ENTIRE_source_raw_whole_rows_full_miss_original_graph_census vertices header marks cache valid _).1.trans
    (finite_listing_indicator_count_integer _ _)


theorem marked_tower_root_R_ENTIRE_source_raw_whole_rows_full_group_divmod
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (sigma j sing : Nat)
    (sigmaBound : sigma≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (arityBound : j≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache)
    (wanted : List Nat) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let numerator := weightedTableLookup (markedTowerRootSourceRawWholeRowsGroupNumerator plain proper sigma j sing cache).1 wanted
    (Factorial j : Int)*weightedTableLookup
      (markedTowerRootSourceRawWholeRowsDividedGroup plain proper sigma j sing cache).1 wanted=numerator ∧
      numerator%(Factorial j : Int)=0 := by
  dsimp only
  have divisible := marked_tower_root_R_ENTIRE_source_raw_whole_rows_full_group_divisible vertices header marks sigma j sing
    sigmaBound arityBound cache valid (fun word => if word=wanted then 1 else 0)
  change (Factorial j : Int)∣weightedTableLookup _ wanted at divisible
  constructor
  · unfold markedTowerRootSourceRawWholeRowsDividedGroup
    rw [marked_tower_source_table_ENTIRE_map_weights_lookup _
      (marked_tower_source_table_coalesce_ENTIRE_unique _) (fun weight => weight/(Factorial j : Int)) (Int.zero_ediv _) wanted]
    unfold weightedTableLookup
    rw [weighted_table_coalesce_observation]
    exact Int.mul_ediv_cancel' divisible
  · obtain ⟨multiple,same⟩ := divisible
    rw [same]
    exact Int.mul_emod_right _ _


theorem marked_tower_root_R_ENTIRE_source_raw_whole_rows_full_miss_cache_models
    (plain proper : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) :
    MarkedTowerRefinedSourceRawRecursiveFullModels (markedTowerRootSourceRawWholeRowsMiss plain proper cache).2 := by
  have flat := marked_tower_root_R_ENTIRE_source_raw_whole_rows_full_flat_cache plain proper cache valid (fun _ => 0)
  have loop := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedSourceRawRecursiveFullModels
    (fun row : Nat×Nat×Nat => markedTowerRootSourceRawWholeRowsDividedGroup plain proper row.1 row.2.1 row.2.2)
    (fun _ => []) (fun _ => 0) (markedTowerRootSourceGroups plain proper)
    (by
      intro row member state stateValid
      have bound := marked_tower_root_R_ENTIRE_source_group_bounds plain proper row member
      refine ⟨?_,?_⟩
      · simp [weightedTableObservation,sum_map_zero_integer]
      · exact (marked_tower_root_R_ENTIRE_source_raw_whole_guarded_rows_full_group_observation
          plain proper row.1 row.2.1 row.2.2 bound.1 state stateValid (fun _ => 0)).2)
    (markedTowerRootSourceRawWholeRowsFlat plain proper cache).2 flat.2
  exact loop.2

noncomputable def markedTowerRefinedSourceRawWholePublicDegreeMiss {F G K V : Type} (n s : Int)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    FiniteWeightedTable (List Int)×MarkedTowerRefinedShapeFullContext F G K V :=
  let run := markedTowerRootSourceRawWholeRowsMiss (n-s).toNat (s-1).toNat cache
  (weightedTablePushforward (fun word => word.map Int.ofNat) run.1,run.2)


noncomputable def markedTowerRefinedSourceRawWholePublicDegreeQuery {F G K V : Type} (n s : Int)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    Except (Int×Int) (FiniteWeightedTable (List Int))×MarkedTowerRefinedShapeFullContext F G K V :=
  if s-1<1 ∨ n<s then (.error (n,s),cache) else
    match markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt with
    | some table => (.ok (markedTowerRefinedDegreeTableCopy table),cache)
    | none =>
      let loaded := markedTowerRefinedSourceRawWholeDiskLoad cache
      match markedTowerSourceMemoFind (n,s) loaded.1 with
      | some table => (.ok (markedTowerRefinedDegreeTableCopy table),{loaded.2 with tt := (
          markedTowerNamespaceStore markedTowerRefinedDegreeClosedSelect (fun entry => .closed entry.1 entry.2)
            (n,s) table loaded.2.tt)})
      | none =>
        let run := markedTowerRefinedSourceRawWholePublicDegreeMiss n s loaded.2
        (.ok (markedTowerRefinedDegreeTableCopy run.1),{run.2 with tt := (
          markedTowerNamespaceStore markedTowerRefinedDegreeClosedSelect (fun entry => .closed entry.1 entry.2)
            (n,s) run.1 run.2.tt)})


/-- Primitive actual full-context closed stores are the same genuine TT
operation as the independently proved degree interface; FF is retained. -/
theorem marked_tower_refined_source_raw_whole_public_degree_ENTIRE_closed_store_models
    (key : Int×Int) (table : FiniteWeightedTable (List Int)) (cache : MarkedTowerRefinedShapeFullContext F G K V)
    (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) (correct : MarkedTowerRefinedPublicDegreeTableCorrect key table) :
    MarkedTowerRefinedSourceRawRecursiveFullModels (markedTowerRefinedSourceRawWholeStoreClosed key table cache) :=
  by
  have core := marked_tower_refined_public_degree_ENTIRE_closed_store_models key table
    (markedTowerRefinedShapeFullView cache) (marked_tower_refined_source_raw_whole_ENTIRE_core_models cache valid) correct
  exact ⟨⟨core.runtime,core.closed,core.disk,valid.groups⟩,valid.2⟩

theorem marked_tower_refined_source_raw_whole_public_degree_ENTIRE_closed_stored
    (key : Int×Int) (table : FiniteWeightedTable (List Int)) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect key (markedTowerRefinedSourceRawWholeStoreClosed key table cache).tt=some table :=
  (marked_tower_refined_public_degree_ENTIRE_closed_assignment key table (markedTowerRefinedShapeFullView cache)).2.2.2

/-- Existing signed disk is reused; the absent-file model installs the empty
signed disk. File parsing/getter effects remain a separate required gate. -/
theorem marked_tower_refined_source_raw_whole_public_degree_ENTIRE_disk_load_models
    (cache : MarkedTowerRefinedShapeFullContext F G K V) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) :
    let run := markedTowerRefinedSourceRawWholeDiskLoad cache
    MarkedTowerSourceMemoModels MarkedTowerRefinedPublicDegreeTableCorrect run.1 ∧
      MarkedTowerRefinedSourceRawRecursiveFullModels run.2 := by
  have actual :
      (markedTowerRefinedSourceRawWholeDiskLoad cache).1=(markedTowerRefinedDegreeDiskLoad (markedTowerRefinedShapeFullView cache)).1 ∧
      markedTowerRefinedShapeFullView (markedTowerRefinedSourceRawWholeDiskLoad cache).2=
        (markedTowerRefinedDegreeDiskLoad (markedTowerRefinedShapeFullView cache)).2 ∧
      (markedTowerRefinedSourceRawWholeDiskLoad cache).2.orbits=cache.orbits := by
    unfold markedTowerRefinedSourceRawWholeDiskLoad markedTowerRefinedDegreeDiskLoad
    dsimp only [markedTowerRefinedShapeFullView]
    cases markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect () cache.tt <;> exact ⟨rfl,rfl,rfl⟩
  have reference := marked_tower_refined_public_degree_ENTIRE_disk_load (markedTowerRefinedShapeFullView cache)
    (marked_tower_refined_source_raw_whole_ENTIRE_core_models cache valid)
  have core : MarkedTowerRefinedDegreeContextModels
      (markedTowerRefinedShapeFullView (markedTowerRefinedSourceRawWholeDiskLoad cache).2) := by
    rw [actual.2.1]
    exact reference.2.2.2.2
  refine ⟨actual.1.symm ▸ reference.2.2.2.1,⟨⟨core.runtime,core.closed,core.disk,?_⟩,?_⟩⟩
  · change MarkedTowerSourceMemoModels MarkedTowerRefinedShapeGroupsCorrect
      (markedTowerNamespaceView markedTowerRefinedShapeFFGroupsSelect
        (markedTowerRefinedSourceRawWholeDiskLoad cache).2.orbits.ff.dictionary)
    rw [actual.2.2]
    exact valid.groups
  · change MarkedTowerRefinedSourceRawOuterFFModels (markedTowerRefinedSourceRawWholeDiskLoad cache).2.orbits.ff
    rw [actual.2.2]
    exact valid.2


/-- The computed public fallback now executes source DP rows, full W/root
loops and every actual FF/TT cache update. Its contract ranges over ALL
original physical populations and arbitrary signed output-word consumers. -/
theorem marked_tower_refined_source_raw_whole_public_degree_ENTIRE_miss_original_contract
    (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedShapeFullContext F G K V)
    (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) :
    MarkedTowerRefinedPublicDegreeTableCorrect (n,s) (markedTowerRefinedSourceRawWholePublicDegreeMiss n s cache).1 ∧
      MarkedTowerRefinedSourceRawRecursiveFullModels (markedTowerRefinedSourceRawWholePublicDegreeMiss n s cache).2 := by
  constructor
  · constructor
    · have unique : (((markedTowerRootSourceRawWholeRowsMiss (n-s).toNat (s-1).toNat cache).1).map Prod.fst).Nodup :=
        marked_tower_source_table_compact_ENTIRE_unique _
      have mapped := nodup_map_on unique (fun a _ b _ (same : a.map Int.ofNat=b.map Int.ofNat) => by
        have recovered := congrArg (List.map Int.toNat) same
        simp only [List.map_map] at recovered
        change a.map (fun n => n)=b.map (fun n => n) at recovered
        simpa only [List.map_id'] using recovered)
      simpa only [markedTowerRefinedSourceRawWholePublicDegreeMiss,weightedTablePushforward,List.map_map,Function.comp_def] using mapped
    · intro C vertices header marks sizeEq marksEq consume
      have total := marked_tower_original_root_ENTIRE_proper_color_total vertices header marks
      have plain : (n-s).toNat=(markedTowerNumericProperColorPool vertices header marks false).elements.length := by
        dsimp only at sizeEq marksEq; omega
      have proper : (s-1).toNat=(markedTowerNumericProperColorPool vertices header marks true).elements.length := by
        dsimp only at marksEq; omega
      unfold markedTowerRefinedSourceRawWholePublicDegreeMiss
      rw [weighted_table_pushforward_observation,plain,proper]
      exact (marked_tower_root_R_ENTIRE_source_raw_whole_rows_full_miss_original_graph_census vertices header marks
        cache valid (fun word => consume (word.map Int.ofNat))).1
  · exact marked_tower_root_R_ENTIRE_source_raw_whole_rows_full_miss_cache_models _ _ cache valid

theorem marked_tower_refined_source_raw_whole_public_degree_ENTIRE_invalid
    (n s : Int) (invalid : s-1<1 ∨ n<s) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedSourceRawWholePublicDegreeQuery n s cache=(.error (n,s),cache) := by
  simp only [markedTowerRefinedSourceRawWholePublicDegreeQuery,ite_eq_left invalid]


theorem marked_tower_refined_source_raw_whole_public_degree_ENTIRE_closed_hit
    (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedShapeFullContext F G K V)
    (table : FiniteWeightedTable (List Int))
    (found : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt=some table) :
    markedTowerRefinedSourceRawWholePublicDegreeQuery n s cache=(.ok table,cache) := by
  simp only [markedTowerRefinedSourceRawWholePublicDegreeQuery,ite_eq_right guard,found,
    marked_tower_refined_public_degree_ENTIRE_copy_content]


theorem marked_tower_refined_source_raw_whole_public_degree_ENTIRE_disk_hit
    (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedShapeFullContext F G K V)
    (absent : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt=none)
    (table : FiniteWeightedTable (List Int))
    (found : markedTowerSourceMemoFind (n,s) (markedTowerRefinedSourceRawWholeDiskLoad cache).1=some table) :
    markedTowerRefinedSourceRawWholePublicDegreeQuery n s cache=
      (.ok table,markedTowerRefinedSourceRawWholeStoreClosed (n,s) table (markedTowerRefinedSourceRawWholeDiskLoad cache).2) := by
  simp only [markedTowerRefinedSourceRawWholePublicDegreeQuery,ite_eq_right guard,absent,found,
    marked_tower_refined_public_degree_ENTIRE_copy_content,markedTowerRefinedSourceRawWholeStoreClosed]


theorem marked_tower_refined_source_raw_whole_public_degree_ENTIRE_miss_route
    (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedShapeFullContext F G K V)
    (absent : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt=none)
    (diskAbsent : markedTowerSourceMemoFind (n,s) (markedTowerRefinedSourceRawWholeDiskLoad cache).1=none) :
    markedTowerRefinedSourceRawWholePublicDegreeQuery n s cache=
      let run := markedTowerRefinedSourceRawWholePublicDegreeMiss n s (markedTowerRefinedSourceRawWholeDiskLoad cache).2
      (.ok run.1,markedTowerRefinedSourceRawWholeStoreClosed (n,s) run.1 run.2) := by
  simp only [markedTowerRefinedSourceRawWholePublicDegreeQuery,ite_eq_right guard,absent,diskAbsent,
    marked_tower_refined_public_degree_ENTIRE_copy_content,markedTowerRefinedSourceRawWholeStoreClosed]


/-- Every valid signed public call returns its exact original-graph table,
retains all complete cache models and stores precisely that table at degclosed.
The computed fallback executes grouped source DP rows through all W/root loops. -/
theorem marked_tower_refined_source_raw_whole_public_degree_ENTIRE_valid_execution
    (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedShapeFullContext F G K V)
    (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) :
    let run := markedTowerRefinedSourceRawWholePublicDegreeQuery n s cache
    ∃ table,run.1=.ok table ∧ MarkedTowerRefinedPublicDegreeTableCorrect (n,s) table ∧
      MarkedTowerRefinedSourceRawRecursiveFullModels run.2 ∧
      markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) run.2.tt=some table := by
  dsimp only
  cases found : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt with
  | some table =>
    rw [marked_tower_refined_source_raw_whole_public_degree_ENTIRE_closed_hit n s guard cache table found]
    refine ⟨table,rfl,?_,valid,found⟩
    apply marked_tower_source_memo_ENTIRE_find _ (n,s) _ valid.closed table
    exact (marked_tower_namespace_ENTIRE_lookup _ _ _).symm.trans found
  | none =>
    have loaded := marked_tower_refined_source_raw_whole_public_degree_ENTIRE_disk_load_models cache valid
    cases diskFound : markedTowerSourceMemoFind (n,s) (markedTowerRefinedSourceRawWholeDiskLoad cache).1 with
    | some table =>
      rw [marked_tower_refined_source_raw_whole_public_degree_ENTIRE_disk_hit n s guard cache found table diskFound]
      have correct := marked_tower_source_memo_ENTIRE_find _ (n,s) _ loaded.1 table diskFound
      exact ⟨table,rfl,correct,
        marked_tower_refined_source_raw_whole_public_degree_ENTIRE_closed_store_models _ _ _ loaded.2 correct,
        marked_tower_refined_source_raw_whole_public_degree_ENTIRE_closed_stored _ _ _⟩
    | none =>
      rw [marked_tower_refined_source_raw_whole_public_degree_ENTIRE_miss_route n s guard cache found diskFound]
      have run := marked_tower_refined_source_raw_whole_public_degree_ENTIRE_miss_original_contract n s guard
        (markedTowerRefinedSourceRawWholeDiskLoad cache).2 loaded.2
      exact ⟨_,rfl,run.1,
        marked_tower_refined_source_raw_whole_public_degree_ENTIRE_closed_store_models _ _ _ run.2 run.1,
        marked_tower_refined_source_raw_whole_public_degree_ENTIRE_closed_stored _ _ _⟩

/-- Repeated source public calls return the stored copy and the SAME complete
actual FF/TT state, skipping disk loading and all graph/DP recomputation. -/
theorem marked_tower_refined_source_raw_whole_public_degree_ENTIRE_query_repeat
    (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedShapeFullContext F G K V)
    (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache) :
    let run := markedTowerRefinedSourceRawWholePublicDegreeQuery n s cache
    ∃ table,run.1=.ok table ∧ markedTowerRefinedSourceRawWholePublicDegreeQuery n s run.2=(.ok table,run.2) := by
  obtain ⟨table,result,_,_,found⟩ := marked_tower_refined_source_raw_whole_public_degree_ENTIRE_valid_execution n s guard cache valid
  exact ⟨table,result,marked_tower_refined_source_raw_whole_public_degree_ENTIRE_closed_hit n s guard _ table found⟩

/-- The signed public source interface counts EVERY original labeled graph
and entire hierarchy-inflatable degree word at EVERY physical order. -/
theorem marked_tower_refined_source_raw_whole_public_degree_ENTIRE_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache)
    (consume : List Int → Int) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedSourceRawWholePublicDegreeQuery vertices.elements.length (proper+1) cache
    ∃ table,run.1=.ok table ∧ (table.map Prod.fst).Nodup ∧ weightedTableObservation table consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume ((markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat))).sum ∧
      MarkedTowerRefinedSourceRawRecursiveFullModels run.2 := by
  dsimp only
  have total := marked_tower_original_root_ENTIRE_proper_color_total vertices header marks
  have guard : ¬(((markedTowerNumericProperColorPool vertices header marks true).elements.length+1 : Int)-1<1 ∨
      (vertices.elements.length : Int)<(markedTowerNumericProperColorPool vertices header marks true).elements.length+1) := by omega
  obtain ⟨table,result,correct,models,_⟩ := marked_tower_refined_source_raw_whole_public_degree_ENTIRE_valid_execution
    vertices.elements.length ((markedTowerNumericProperColorPool vertices header marks true).elements.length+1) guard cache valid
  exact ⟨table,result,correct.1,correct.2 C vertices header marks rfl rfl consume,models⟩

/-- Every signed word, including absent negative coordinates, has its actual
original graph-fiber cardinality. No finite-prefix output bound is supplied. -/
theorem marked_tower_refined_source_raw_whole_public_degree_ENTIRE_original_output_fiber
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache)
    (wanted : List Int) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedSourceRawWholePublicDegreeQuery vertices.elements.length (proper+1) cache
    ∃ table,run.1=.ok table ∧ weightedTableLookup table wanted=
      (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
        (fun graph => (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat=wanted)⟩ : Int) ∧
      MarkedTowerRefinedSourceRawRecursiveFullModels run.2 := by
  obtain ⟨table,result,_,counted,models⟩ := marked_tower_refined_source_raw_whole_public_degree_ENTIRE_original_graph_census
    vertices header marks positive cache valid (fun word => if word=wanted then 1 else 0)
  exact ⟨table,result,counted.trans (finite_listing_indicator_count_integer _ _),models⟩

/-- Cold source execution derives every warm-cache assumption from the empty
actual FF/TT state. Actual archive decoding/I/O is a separate required gate. -/
theorem marked_tower_refined_source_raw_whole_public_degree_ENTIRE_cold_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (consume : List Int → Int) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedSourceRawWholePublicDegreeQuery vertices.elements.length (proper+1)
      (markedTowerRefinedShapeFullColdContext F G K V)
    ∃ table,run.1=.ok table ∧ (table.map Prod.fst).Nodup ∧ weightedTableObservation table consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume ((markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat))).sum ∧
      MarkedTowerRefinedSourceRawRecursiveFullModels run.2 :=
  marked_tower_refined_source_raw_whole_public_degree_ENTIRE_original_graph_census vertices header marks positive
    (markedTowerRefinedShapeFullColdContext F G K V) (marked_tower_refined_source_raw_recursive_full_ENTIRE_cold_models F G K V) consume

/-- ALL original root graphs, including zero proper marks and the one-header
boundary, start from empty actual FF/TT state with no warm cache premise. -/
theorem marked_tower_root_R_ENTIRE_source_raw_whole_rows_full_cold_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRootSourceRawWholeRowsMiss plain proper (markedTowerRefinedShapeFullColdContext F G K V)
    weightedTableObservation run.1 consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val))).sum ∧
      MarkedTowerRefinedSourceRawRecursiveFullModels run.2 :=
  marked_tower_root_R_ENTIRE_source_raw_whole_rows_full_miss_original_graph_census vertices header marks
    (markedTowerRefinedShapeFullColdContext F G K V) (marked_tower_refined_source_raw_recursive_full_ENTIRE_cold_models F G K V) consume

theorem marked_tower_refined_source_raw_whole_public_degree_ENTIRE_cold_original_output_fiber
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length) (wanted : List Int) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedSourceRawWholePublicDegreeQuery vertices.elements.length (proper+1)
      (markedTowerRefinedShapeFullColdContext F G K V)
    ∃ table,run.1=.ok table ∧ weightedTableLookup table wanted=
      (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
        (fun graph => (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat=wanted)⟩ : Int) ∧
      MarkedTowerRefinedSourceRawRecursiveFullModels run.2 :=
  marked_tower_refined_source_raw_whole_public_degree_ENTIRE_original_output_fiber vertices header marks positive
    (markedTowerRefinedShapeFullColdContext F G K V) (marked_tower_refined_source_raw_recursive_full_ENTIRE_cold_models F G K V) wanted


end ReducibleFlow.Formal


-- FR610: all independent raw FF/TT rows and genuine signed level/R0 cache execution.
set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem marked_tower_refined_source_raw_recursive_ENTIRE_assembly_unconditional_foreign
    {K V : Type} (disk : MarkedTowerAssemblyCacheKey → Option (FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey))
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V) :
    markedTowerRefinedShapeFFForeignView (markedTowerRefinedSourceRawOuterAssemblyCached disk key cache).2=
      markedTowerRefinedShapeFFForeignView cache := by
  unfold markedTowerRefinedSourceRawOuterAssemblyCached
  cases markedTowerNamespaceFind markedTowerRefinedShapeFFAssemblySelect key cache.dictionary with
  | some table => rfl
  | none =>
    cases disk key with
    | some table => exact (marked_tower_refined_shape_cache_ENTIRE_assembly_assignment key table cache).2.2
    | none =>
      exact (marked_tower_refined_shape_cache_ENTIRE_assembly_assignment key _ _).2.2.trans
        (marked_tower_refined_source_raw_outer_cache_ENTIRE_DP_unconditional_foreign key cache)

/-- Actual recursive FF writes preserve independent populations at EVERY
fuel, including inadequate fuel and arbitrary incorrect active cache values. -/
theorem marked_tower_refined_source_raw_recursive_ENTIRE_level_fuel_unconditional_foreign
    {K V : Type} (fuel size mu chi : Nat) (present : Bool) (cache : MarkedTowerRefinedShapeFFContext K V) :
    markedTowerRefinedShapeFFForeignView (markedTowerRefinedSourceRawRecursiveLevelFuel fuel size mu chi present cache).2=
      markedTowerRefinedShapeFFForeignView cache := by
  induction fuel generalizing size mu chi present cache with
  | zero => rfl
  | succ fuel ih =>
    unfold markedTowerRefinedSourceRawRecursiveLevelFuel
    cases markedTowerNamespaceFind markedTowerRefinedShapeFFLevelSelect (size,mu,chi,present) cache.dictionary with
    | some table => rfl
    | none =>
      exact (marked_tower_refined_shape_cache_ENTIRE_level_assignment (size,mu,chi,present) _ _).2.2.trans
        (marked_tower_refined_cached_miss_ENTIRE_projection_retained markedTowerRefinedShapeFFForeignView
          (markedTowerRefinedShapeFFMappedCached (markedTowerRefinedSourceRawRecursiveLevelFuel fuel))
          markedTowerRefinedSourceRawRecursiveLevelAssemblyCached
          (fun signature current => marked_tower_refined_shape_cache_ENTIRE_mapped_unconditional_foreign
            (markedTowerRefinedSourceRawRecursiveLevelFuel fuel) ih signature current)
          (fun rows n returned current => marked_tower_refined_source_raw_recursive_ENTIRE_assembly_unconditional_foreign
            (fun _ => none) _ current) size mu chi present cache)


theorem marked_tower_refined_source_raw_recursive_ENTIRE_M_unconditional_foreign
    {K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedShapeFFOrbitContext K V) :
    markedTowerRefinedShapeFFForeignView (markedTowerRefinedSourceRawRecursiveMOrbitCached m j sig cache).2.ff=
      markedTowerRefinedShapeFFForeignView cache.ff := by
  unfold markedTowerRefinedSourceRawRecursiveMOrbitCached
  cases markedTowerSourceMemoFind (m,j,sig) cache.dM with
  | some table => rfl
  | none =>
    exact marked_tower_refined_source_raw_recursive_ENTIRE_level_fuel_unconditional_foreign
      (m+1) m sig j true cache.ff

theorem marked_tower_refined_source_raw_recursive_ENTIRE_R_unconditional_foreign
    {K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedShapeFFOrbitContext K V) :
    markedTowerRefinedShapeFFForeignView (markedTowerRefinedSourceRawRecursiveROrbitCached m j sig cache).2.ff=
      markedTowerRefinedShapeFFForeignView cache.ff := by
  unfold markedTowerRefinedSourceRawRecursiveROrbitCached
  cases markedTowerSourceMemoFind (m,j,sig) cache.dR with
  | some table => rfl
  | none =>
    exact marked_tower_refined_source_raw_recursive_ENTIRE_level_fuel_unconditional_foreign
      ((m-1)+1) (m-1) sig j false cache.ff

section ShapeFullIndependentRetention
variable {F G K V O : Type}
variable (select : MarkedTowerRefinedDegreeTTEntry K V → Option O)

theorem marked_tower_refined_source_raw_whole_ENTIRE_M_independent_retained
    (m j sig : Nat) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select (markedTowerRefinedSourceRawRecursiveFullMQuery m j sig cache).2=
      markedTowerRefinedShapeFullIndependentView select cache :=
  Prod.ext (marked_tower_refined_source_raw_recursive_ENTIRE_M_unconditional_foreign m j sig cache.orbits) rfl

theorem marked_tower_refined_source_raw_whole_ENTIRE_R_independent_retained
    (m j sig : Nat) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select (markedTowerRefinedSourceRawRecursiveFullRQuery m j sig cache).2=
      markedTowerRefinedShapeFullIndependentView select cache :=
  Prod.ext (marked_tower_refined_source_raw_recursive_ENTIRE_R_unconditional_foreign m j sig cache.orbits) rfl

theorem marked_tower_refined_source_raw_whole_ENTIRE_W_store_independent_retained
    (outside : ∀ key table,select (.wd key table)=none)
    (key : MarkedTowerWCacheKey) (table : FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select (markedTowerRefinedSourceRawWholeStoreW key table cache)=
      markedTowerRefinedShapeFullIndependentView select cache := by
  unfold markedTowerRefinedShapeFullIndependentView
  refine Prod.ext rfl ?_
  exact marked_tower_namespace_ENTIRE_other_assignment markedTowerRefinedDegreeWSelect
    (fun entry => .wd entry.1 entry.2) select
    (by
      intro entry found
      cases entry <;> try (simp [markedTowerRefinedDegreeWSelect] at found)
      exact outside _ _)
    (fun entry => outside entry.1 entry.2) key table cache.tt

theorem marked_tower_refined_source_raw_whole_ENTIRE_child_option_independent_retained
    (targets depth : Nat) (flag : Bool) (entry : MarkedTowerRefinedSourceSignature×Int)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select (markedTowerRefinedSourceRawWholeChildOptionAt targets depth flag entry cache).2=
      markedTowerRefinedShapeFullIndependentView select cache := by
  unfold markedTowerRefinedSourceRawWholeChildOptionAt
  dsimp only
  split <;> rfl

variable (query : MarkedTowerRefinedShapeFullWQuery F G K V)
variable (callback : ∀ size marks em depth current,
  markedTowerRefinedShapeFullIndependentView select (query size marks em depth current).2=
    markedTowerRefinedShapeFullIndependentView select current)
include callback

theorem marked_tower_refined_source_raw_whole_ENTIRE_child_options_independent_retained
    (row : MarkedTowerNumericChildRow) (depth : Nat) (input : Nat×Bool)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select (markedTowerRefinedSourceRawWholeChildOptions query row depth input cache).2=
      markedTowerRefinedShapeFullIndependentView select cache := by
  unfold markedTowerRefinedSourceRawWholeChildOptions
  dsimp only
  cases markedTowerSourceMemoFind (row,depth,input) cache.options with
  | some table => rfl
  | none =>
    exact (marked_tower_refined_state_flatMap_ENTIRE_projection_retained
      (markedTowerRefinedShapeFullIndependentView select)
      (markedTowerRefinedSourceRawWholeChildOptionAt input.1 depth input.2)
      (fun entry current => marked_tower_refined_source_raw_whole_ENTIRE_child_option_independent_retained
        select input.1 depth input.2 entry current) _ _).trans (callback _ _ _ _ cache)

theorem marked_tower_refined_source_raw_whole_ENTIRE_row_independent_retained
    (depth : Nat) (input : Nat×Bool) (state : MarkedTowerRefinedChildrenState)
    (row : MarkedTowerNumericChildRow) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select (markedTowerRefinedSourceRawWholeRow query depth input state row cache).2=
      markedTowerRefinedShapeFullIndependentView select cache := by
  unfold markedTowerRefinedSourceRawWholeRow
  split
  · rfl
  · exact marked_tower_refined_source_raw_whole_ENTIRE_child_options_independent_retained select query callback row depth input cache

theorem marked_tower_refined_source_raw_whole_ENTIRE_transition_independent_retained
    (depth : Nat) (input : Nat×Bool) (state : MarkedTowerRefinedChildrenState)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select (markedTowerRefinedSourceRawWholeTransition query depth input state cache).2=
      markedTowerRefinedShapeFullIndependentView select cache := by
  unfold markedTowerRefinedSourceRawWholeTransition
  apply marked_tower_refined_state_flatMap_ENTIRE_projection_retained
  intro size current
  apply marked_tower_refined_state_flatMap_ENTIRE_projection_retained
  intro marks next
  apply marked_tower_refined_state_flatMap_ENTIRE_projection_retained
  intro em after
  exact marked_tower_refined_source_raw_whole_ENTIRE_row_independent_retained select query callback depth input state (size,marks,em) after

theorem marked_tower_refined_source_raw_whole_ENTIRE_states_step_independent_retained
    (depth : Nat) (input : Nat×Bool) (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select (markedTowerRefinedSourceRawWholeStatesStep query depth input states cache).2=
      markedTowerRefinedShapeFullIndependentView select cache := by
  unfold markedTowerRefinedSourceRawWholeStatesStep
  apply marked_tower_refined_state_flatMap_ENTIRE_projection_retained
  intro entry current
  exact marked_tower_refined_source_raw_whole_ENTIRE_transition_independent_retained select query callback depth input entry.1 current

theorem marked_tower_refined_source_raw_whole_ENTIRE_children_DP_independent_retained
    (depth : Nat) (inputs : List (Nat×Bool)) (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select (markedTowerRefinedSourceRawWholeChildrenDP query depth inputs states cache).2=
      markedTowerRefinedShapeFullIndependentView select cache := by
  induction inputs generalizing states cache with
  | nil => rfl
  | cons input inputs ih =>
    exact (ih _ _).trans
      (marked_tower_refined_source_raw_whole_ENTIRE_states_step_independent_retained select query callback depth input states cache)

theorem marked_tower_refined_source_raw_whole_ENTIRE_children_independent_retained
    (depth : Nat) (inputs : List (Nat×Bool)) (size proper free : Nat)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select (markedTowerRefinedSourceRawWholeChildren query depth inputs size proper free cache).2=
      markedTowerRefinedShapeFullIndependentView select cache := by
  unfold markedTowerRefinedSourceRawWholeChildren
  dsimp only
  cases markedTowerSourceMemoFind (size,proper,inputs.length,depth,free,inputs) cache.children with
  | some table => rfl
  | none => exact marked_tower_refined_source_raw_whole_ENTIRE_children_DP_independent_retained select query callback depth inputs _ cache

theorem marked_tower_refined_source_raw_whole_ENTIRE_M_item_independent_retained
    (depth size proper free : Nat) (factor : Int) (entry : MarkedTowerRefinedMOrbitKey×Int)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select (markedTowerRefinedSourceRawWholeMItem query depth size proper free factor entry cache).2=
      markedTowerRefinedShapeFullIndependentView select cache :=
  marked_tower_refined_source_raw_whole_ENTIRE_children_independent_retained select query callback depth entry.1.2.1 size proper free cache


theorem marked_tower_refined_source_raw_whole_ENTIRE_W_tmp_independent_retained
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select
      (markedTowerRefinedSourceRawWholeWTmp query size marks em sigma sing j depth cache).2=
      markedTowerRefinedShapeFullIndependentView select cache := by
  unfold markedTowerRefinedSourceRawWholeWTmp
  dsimp only
  split
  · rfl
  · split
    · exact marked_tower_refined_source_raw_whole_ENTIRE_M_independent_retained select (sing+sigma+j+1) j sigma cache
    · exact (marked_tower_refined_state_flatMap_ENTIRE_projection_retained
        (markedTowerRefinedShapeFullIndependentView select)
        (markedTowerRefinedSourceRawWholeMItem query depth (size-1-sigma-sing)
          (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))
          (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int))
        (fun entry current => marked_tower_refined_source_raw_whole_ENTIRE_M_item_independent_retained
          select query callback depth _ _ _ _ entry current) _ _).trans
        (marked_tower_refined_source_raw_whole_ENTIRE_M_independent_retained select (sing+sigma+j+1) j sigma cache)

theorem marked_tower_refined_source_raw_whole_ENTIRE_W_group_independent_retained
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select
      (markedTowerRefinedSourceRawWholeWDividedGroup query size marks em sigma sing j depth cache).2=
      markedTowerRefinedShapeFullIndependentView select cache :=
  marked_tower_refined_source_raw_whole_ENTIRE_W_tmp_independent_retained select query callback size marks em sigma sing j depth cache

theorem marked_tower_refined_source_raw_whole_ENTIRE_W_out_independent_retained
    (size marks : Nat) (em : Bool) (depth : Nat)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select
      (markedTowerRefinedSourceRawWholeWOut query size marks em depth cache).2=
      markedTowerRefinedShapeFullIndependentView select cache := by
  unfold markedTowerRefinedSourceRawWholeWOut
  split
  · split
    · apply marked_tower_refined_state_flatMap_ENTIRE_projection_retained
      intro sigma current
      apply marked_tower_refined_state_flatMap_ENTIRE_projection_retained
      intro j next
      apply marked_tower_refined_state_flatMap_ENTIRE_projection_retained
      intro sing after
      exact marked_tower_refined_source_raw_whole_ENTIRE_W_group_independent_retained
        select query callback size marks em sigma sing j depth after
    · rfl
  · rfl

end ShapeFullIndependentRetention



section ShapeWholeIndependentRetention
variable {F G K V O : Type}
variable (select : MarkedTowerRefinedDegreeTTEntry K V → Option O)
variable (outside : ∀ key table,select (.wd key table)=none)
include outside

/-- No valid-cache/counting premise is needed for ordered unrelated FF/TT
retention. This is the actual full-state recursive W at EVERY fuel. -/
theorem marked_tower_refined_source_raw_whole_ENTIRE_W_fuel_independent_retained
    (fuel size marks : Nat) (em : Bool) (depth : Nat)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select
      (markedTowerRefinedSourceRawWholeWFuel fuel size marks em depth cache).2=
      markedTowerRefinedShapeFullIndependentView select cache := by
  induction fuel generalizing size marks em depth cache with
  | zero => rfl
  | succ fuel ih =>
    unfold markedTowerRefinedSourceRawWholeWFuel
    cases markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt with
    | some table => rfl
    | none =>
      exact (marked_tower_refined_source_raw_whole_ENTIRE_W_store_independent_retained select outside _ _ _).trans
        (marked_tower_refined_source_raw_whole_ENTIRE_W_out_independent_retained select
          (markedTowerRefinedSourceRawWholeWFuel fuel) ih size marks em depth cache)

theorem marked_tower_refined_source_raw_whole_ENTIRE_W_independent_retained
    (size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select
      (markedTowerRefinedSourceRawWholeW size marks em depth cache).2=
      markedTowerRefinedShapeFullIndependentView select cache :=
  marked_tower_refined_source_raw_whole_ENTIRE_W_fuel_independent_retained select outside (size+1) size marks em depth cache

theorem marked_tower_refined_source_raw_whole_ENTIRE_R_item_independent_retained
    (size proper free : Nat) (factor : Int) (entry : MarkedTowerRefinedROrbitKey×Int)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select
      (markedTowerRefinedSourceRawWholeRItem size proper free factor entry cache).2=
      markedTowerRefinedShapeFullIndependentView select cache :=
  marked_tower_refined_source_raw_whole_ENTIRE_children_independent_retained select markedTowerRefinedSourceRawWholeW
    (marked_tower_refined_source_raw_whole_ENTIRE_W_independent_retained select outside) 0 (entry.1.1.map (fun target => (target,false))) size proper free cache

theorem marked_tower_refined_source_raw_whole_ENTIRE_R_children_independent_retained
    (m j sigma size proper free factor : Nat) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select
      (markedTowerRefinedSourceRawWholeRChildrenNumerator m j sigma size proper free factor cache).2=
      markedTowerRefinedShapeFullIndependentView select cache := by
  unfold markedTowerRefinedSourceRawWholeRChildrenNumerator
  dsimp only
  split
  · exact marked_tower_refined_source_raw_whole_ENTIRE_R_independent_retained select m j sigma cache
  · exact (marked_tower_refined_state_flatMap_ENTIRE_projection_retained
      (markedTowerRefinedShapeFullIndependentView select)
      (markedTowerRefinedSourceRawWholeRItem size proper free (factor : Int))
      (fun entry current => marked_tower_refined_source_raw_whole_ENTIRE_R_item_independent_retained
        select outside size proper free (factor : Int) entry current) _ _).trans
        (marked_tower_refined_source_raw_whole_ENTIRE_R_independent_retained select m j sigma cache)

theorem marked_tower_root_R_ENTIRE_source_raw_whole_group_independent_retained
    (plain proper sigma j sing : Nat) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select
      (markedTowerRootSourceRawWholeRowsGroupNumerator plain proper sigma j sing cache).2=
      markedTowerRefinedShapeFullIndependentView select cache := by
  unfold markedTowerRootSourceRawWholeRowsGroupNumerator
  split
  · rfl
  · split
    · rfl
    · exact marked_tower_refined_source_raw_whole_ENTIRE_R_children_independent_retained select outside _ _ _ _ _ _ _ cache

theorem marked_tower_root_R_ENTIRE_source_raw_whole_divided_group_independent_retained
    (plain proper sigma j sing : Nat) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select
      (markedTowerRootSourceRawWholeRowsDividedGroup plain proper sigma j sing cache).2=
      markedTowerRefinedShapeFullIndependentView select cache :=
  marked_tower_root_R_ENTIRE_source_raw_whole_group_independent_retained select outside plain proper sigma j sing cache

omit outside in
theorem marked_tower_root_R_ENTIRE_source_raw_whole_flat_independent_retained
    (plain proper : Nat) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select
      (markedTowerRootSourceRawWholeRowsFlat plain proper cache).2=
      markedTowerRefinedShapeFullIndependentView select cache :=
  marked_tower_refined_source_raw_whole_ENTIRE_R_independent_retained select (plain+proper+1) 0 proper cache

theorem marked_tower_root_R_ENTIRE_source_raw_whole_positive_independent_retained
    (plain proper : Nat) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select
      (markedTowerRootSourceRawWholeRowsPositive plain proper cache).2=
      markedTowerRefinedShapeFullIndependentView select cache := by
  unfold markedTowerRootSourceRawWholeRowsPositive
  apply marked_tower_refined_state_flatMap_ENTIRE_projection_retained
  intro row current
  exact marked_tower_root_R_ENTIRE_source_raw_whole_divided_group_independent_retained select outside plain proper row.1 row.2.1 row.2.2 current

/-- The actual flat-first root execution preserves EVERY ordered independent
FF row and any TT population disjoint from W, for arbitrary initial payloads. -/
theorem marked_tower_root_R_ENTIRE_source_raw_whole_miss_independent_retained
    (plain proper : Nat) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select
      (markedTowerRootSourceRawWholeRowsMiss plain proper cache).2=
      markedTowerRefinedShapeFullIndependentView select cache :=
  (marked_tower_root_R_ENTIRE_source_raw_whole_positive_independent_retained select outside plain proper _).trans
    (marked_tower_root_R_ENTIRE_source_raw_whole_flat_independent_retained select plain proper cache)

end ShapeWholeIndependentRetention



section ShapePublicIndependentRetention
variable {F G K V O : Type}
variable (select : MarkedTowerRefinedDegreeTTEntry K V → Option O)

theorem marked_tower_refined_source_raw_whole_ENTIRE_closed_store_independent_retained
    (outside : ∀ key table,select (.closed key table)=none)
    (key : Int×Int) (table : FiniteWeightedTable (List Int))
    (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select (markedTowerRefinedSourceRawWholeStoreClosed key table cache)=
      markedTowerRefinedShapeFullIndependentView select cache := by
  unfold markedTowerRefinedShapeFullIndependentView
  refine Prod.ext rfl ?_
  exact marked_tower_namespace_ENTIRE_other_assignment markedTowerRefinedDegreeClosedSelect
    (fun entry => .closed entry.1 entry.2) select
    (by
      intro entry found
      cases entry <;> try (simp [markedTowerRefinedDegreeClosedSelect] at found)
      exact outside _ _)
    (fun entry => outside entry.1 entry.2) key table cache.tt

theorem marked_tower_refined_source_raw_whole_ENTIRE_disk_load_independent_retained
    (outside : ∀ disk,select (.disk disk)=none)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select (markedTowerRefinedSourceRawWholeDiskLoad cache).2=
      markedTowerRefinedShapeFullIndependentView select cache := by
  unfold markedTowerRefinedSourceRawWholeDiskLoad
  cases markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect () cache.tt with
  | some disk => rfl
  | none =>
    unfold markedTowerRefinedShapeFullIndependentView
    refine Prod.ext rfl ?_
    exact marked_tower_namespace_ENTIRE_other_assignment markedTowerRefinedDegreeDiskSelect
      (fun entry => .disk entry.2) select
      (by
        intro entry found
        cases entry <;> try (simp [markedTowerRefinedDegreeDiskSelect] at found)
        exact outside _)
      (fun entry => outside entry.2) () [] cache.tt

theorem marked_tower_refined_source_raw_whole_ENTIRE_public_miss_independent_retained
    (outside : ∀ key table,select (.wd key table)=none)
    (n s : Int) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select
      (markedTowerRefinedSourceRawWholePublicDegreeMiss n s cache).2=
      markedTowerRefinedShapeFullIndependentView select cache :=
  marked_tower_root_R_ENTIRE_source_raw_whole_miss_independent_retained select outside (n-s).toNat (s-1).toNat cache

/-- EVERY signed public route retains ordered independent FF/TT rows:
invalid input, closed hit, disk hit and full computed fallback. Active W,
closed and disk writes remain real writes, not declared foreign. -/
theorem marked_tower_refined_source_raw_whole_ENTIRE_public_query_independent_retained
    (outsideW : ∀ key table,select (.wd key table)=none)
    (outsideClosed : ∀ key table,select (.closed key table)=none)
    (outsideDisk : ∀ disk,select (.disk disk)=none)
    (n s : Int) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeFullIndependentView select
      (markedTowerRefinedSourceRawWholePublicDegreeQuery n s cache).2=
      markedTowerRefinedShapeFullIndependentView select cache := by
  unfold markedTowerRefinedSourceRawWholePublicDegreeQuery
  split
  · rfl
  · cases markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt with
    | some table => rfl
    | none =>
      dsimp only
      cases markedTowerSourceMemoFind (n,s) (markedTowerRefinedSourceRawWholeDiskLoad cache).1 with
      | some table =>
        exact (marked_tower_refined_source_raw_whole_ENTIRE_closed_store_independent_retained select outsideClosed
          (n,s) table (markedTowerRefinedSourceRawWholeDiskLoad cache).2).trans
          (marked_tower_refined_source_raw_whole_ENTIRE_disk_load_independent_retained select outsideDisk cache)
      | none =>
        exact (marked_tower_refined_source_raw_whole_ENTIRE_closed_store_independent_retained select outsideClosed
          (n,s) _ _).trans
          ((marked_tower_refined_source_raw_whole_ENTIRE_public_miss_independent_retained select outsideW
            n s (markedTowerRefinedSourceRawWholeDiskLoad cache).2).trans
            (marked_tower_refined_source_raw_whole_ENTIRE_disk_load_independent_retained select outsideDisk cache))

end ShapePublicIndependentRetention

/-- Concrete whole-W fuel contract retains the ENTIRE ordered non-W TT
population and original independent FF rows, including other refinements. -/
theorem marked_tower_refined_source_raw_whole_ENTIRE_W_fuel_ALL_independent_rows
    {F G K V : Type} (fuel size marks : Nat) (em : Bool) (depth : Nat)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    let run := markedTowerRefinedSourceRawWholeWFuel fuel size marks em depth cache
    markedTowerRefinedShapeFFForeignView run.2.orbits.ff=markedTowerRefinedShapeFFForeignView cache.orbits.ff ∧
      markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect run.2.tt=
        markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect cache.tt := by
  have retained := marked_tower_refined_source_raw_whole_ENTIRE_W_fuel_independent_retained
    markedTowerRefinedDegreeNonWSelect (fun _ _ => rfl) fuel size marks em depth cache
  exact ⟨congrArg Prod.fst retained,congrArg Prod.snd retained⟩

/-- Original root source loops retain both ordered independent populations
for every physical pool size and arbitrary initial active cache payloads. -/
theorem marked_tower_root_R_ENTIRE_source_raw_whole_miss_ALL_independent_rows
    {F G K V : Type} (plain proper : Nat) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    let run := markedTowerRootSourceRawWholeRowsMiss plain proper cache
    markedTowerRefinedShapeFFForeignView run.2.orbits.ff=markedTowerRefinedShapeFFForeignView cache.orbits.ff ∧
      markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect run.2.tt=
        markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect cache.tt := by
  have retained := marked_tower_root_R_ENTIRE_source_raw_whole_miss_independent_retained
    markedTowerRefinedDegreeNonWSelect (fun _ _ => rfl) plain proper cache
  exact ⟨congrArg Prod.fst retained,congrArg Prod.snd retained⟩

/-- Complete signed public execution retains all ordered unrelated FF rows
and every independent TT key/payload, through all recursive active writes. -/
theorem marked_tower_refined_source_raw_whole_ENTIRE_public_ALL_independent_rows
    {F G K V : Type} (n s : Int) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    let run := markedTowerRefinedSourceRawWholePublicDegreeQuery n s cache
    markedTowerRefinedShapeFFForeignView run.2.orbits.ff=markedTowerRefinedShapeFFForeignView cache.orbits.ff ∧
      markedTowerNamespaceView markedTowerRefinedFullTTForeignSelect run.2.tt=
        markedTowerNamespaceView markedTowerRefinedFullTTForeignSelect cache.tt := by
  have retained := marked_tower_refined_source_raw_whole_ENTIRE_public_query_independent_retained
    markedTowerRefinedFullTTForeignSelect (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) n s cache
  exact ⟨congrArg Prod.fst retained,congrArg Prod.snd retained⟩



/-- The protected ENTIRE original root graph census and the newly proved
unconditional ordered-state laws apply to the SAME actual execution. -/
theorem marked_tower_root_R_ENTIRE_source_raw_whole_original_graph_census_and_independent_state
    {C F G K V : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache)
    (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRootSourceRawWholeRowsMiss plain proper cache
    weightedTableObservation run.1 consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val))).sum ∧
      MarkedTowerRefinedSourceRawRecursiveFullModels run.2 ∧
      markedTowerRefinedShapeFFForeignView run.2.orbits.ff=markedTowerRefinedShapeFFForeignView cache.orbits.ff ∧
      markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect run.2.tt=
        markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect cache.tt := by
  have counted := marked_tower_root_R_ENTIRE_source_raw_whole_rows_full_miss_original_graph_census
    vertices header marks cache valid consume
  exact ⟨counted.1,counted.2,marked_tower_root_R_ENTIRE_source_raw_whole_miss_ALL_independent_rows _ _ cache⟩

/-- Original all-order public graph/full-word counts retain the actual
active shape/group model AND every independent FF/TT row in source order. -/
theorem marked_tower_refined_source_raw_whole_ENTIRE_public_original_graph_census_and_independent_state
    {C F G K V : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) (valid : MarkedTowerRefinedSourceRawRecursiveFullModels cache)
    (consume : List Int → Int) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedSourceRawWholePublicDegreeQuery vertices.elements.length (proper+1) cache
    ∃ table,run.1=.ok table ∧ (table.map Prod.fst).Nodup ∧ weightedTableObservation table consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume ((markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat))).sum ∧
      MarkedTowerRefinedSourceRawRecursiveFullModels run.2 ∧
      markedTowerRefinedShapeFFForeignView run.2.orbits.ff=markedTowerRefinedShapeFFForeignView cache.orbits.ff ∧
      markedTowerNamespaceView markedTowerRefinedFullTTForeignSelect run.2.tt=
        markedTowerNamespaceView markedTowerRefinedFullTTForeignSelect cache.tt := by
  obtain ⟨table,result,unique,counted,models⟩ :=
    marked_tower_refined_source_raw_whole_public_degree_ENTIRE_original_graph_census
      vertices header marks positive cache valid consume
  exact ⟨table,result,unique,counted,models,
    marked_tower_refined_source_raw_whole_ENTIRE_public_ALL_independent_rows _ _ cache⟩


/-- Literal signed dlvl coordinates; subtraction is INTEGER subtraction. -/
abbrev MarkedTowerRefinedSourceRawSignedLevelKey := Int×Int×Int×Bool

def MarkedTowerRefinedSourceRawSignedNonnegative (key : MarkedTowerRefinedSourceRawSignedLevelKey) : Prop :=
  0≤key.1 ∧ 0≤key.2.1 ∧ 0≤key.2.2.1

abbrev MarkedTowerRefinedSourceRawSignedInvalidKey :=
  {key : MarkedTowerRefinedSourceRawSignedLevelKey // ¬MarkedTowerRefinedSourceRawSignedNonnegative key}

/-- Signed-negative levels occupy their own recognized foreign-key tag
in the SAME existing FF array. Native positive dlvl, shape, assembly,
DP and other refinement constructors remain unchanged. -/
abbrev MarkedTowerRefinedSourceRawSignedFFContext (K V : Type) :=
  MarkedTowerRefinedShapeFFContext (Sum MarkedTowerRefinedSourceRawSignedInvalidKey K)
    (Sum (FiniteWeightedTable MarkedTowerRefinedLevelRawKey) V)

def markedTowerRefinedSourceRawSignedInvalidRead {K V : Type} :
    MarkedTowerRefinedFFEntry (Sum MarkedTowerRefinedSourceRawSignedInvalidKey K)
      (Sum (FiniteWeightedTable MarkedTowerRefinedLevelRawKey) V) →
    Option (MarkedTowerRefinedSourceRawSignedInvalidKey×FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
  | .foreign (.inl key) (.inl table) => some (key,table)
  | _ => none

def markedTowerRefinedSourceRawSignedInvalidSelect {K V : Type}
    (entry : MarkedTowerRefinedShapeFFEntry (Sum MarkedTowerRefinedSourceRawSignedInvalidKey K)
      (Sum (FiniteWeightedTable MarkedTowerRefinedLevelRawKey) V)) :=
  (markedTowerRefinedShapeFFForeignSelect entry).bind markedTowerRefinedSourceRawSignedInvalidRead

def markedTowerRefinedSourceRawSignedInvalidBuild {K V : Type}
    (entry : MarkedTowerRefinedSourceRawSignedInvalidKey×FiniteWeightedTable MarkedTowerRefinedLevelRawKey) :
    MarkedTowerRefinedShapeFFEntry (Sum MarkedTowerRefinedSourceRawSignedInvalidKey K)
      (Sum (FiniteWeightedTable MarkedTowerRefinedLevelRawKey) V) :=
  .prior (.foreign (.inl entry.1) (.inl entry.2))

noncomputable def markedTowerRefinedSourceRawSignedInvalidStore {K V : Type}
    (key : MarkedTowerRefinedSourceRawSignedInvalidKey) (table : FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (cache : MarkedTowerRefinedSourceRawSignedFFContext K V) : MarkedTowerRefinedSourceRawSignedFFContext K V :=
  {cache with dictionary := (markedTowerNamespaceStore markedTowerRefinedSourceRawSignedInvalidSelect
    markedTowerRefinedSourceRawSignedInvalidBuild key table cache.dictionary)}

def MarkedTowerRefinedSourceRawSignedFFModels {K V : Type} (cache : MarkedTowerRefinedSourceRawSignedFFContext K V) : Prop :=
  MarkedTowerRefinedSourceRawOuterFFModels cache ∧
    MarkedTowerSourceMemoModels (fun _ table => table=[])
      (markedTowerNamespaceView markedTowerRefinedSourceRawSignedInvalidSelect cache.dictionary)

theorem marked_tower_refined_source_raw_signed_ENTIRE_negative_projection {K V : Type}
    (entries : List (MarkedTowerRefinedShapeFFEntry (Sum MarkedTowerRefinedSourceRawSignedInvalidKey K)
      (Sum (FiniteWeightedTable MarkedTowerRefinedLevelRawKey) V))) :
    markedTowerNamespaceView markedTowerRefinedSourceRawSignedInvalidSelect entries=
      (markedTowerNamespaceView markedTowerRefinedShapeFFForeignSelect entries).filterMap
        markedTowerRefinedSourceRawSignedInvalidRead := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    cases found : markedTowerRefinedShapeFFForeignSelect entry with
    | none => simp [markedTowerNamespaceView,markedTowerRefinedSourceRawSignedInvalidSelect,found,ih]
    | some value =>
      cases read : markedTowerRefinedSourceRawSignedInvalidRead value <;>
        simp [markedTowerNamespaceView,markedTowerRefinedSourceRawSignedInvalidSelect,found,read,ih]

theorem marked_tower_refined_source_raw_signed_ENTIRE_invalid_store_other
    {K V A : Type}
    (select : MarkedTowerRefinedShapeFFEntry (Sum MarkedTowerRefinedSourceRawSignedInvalidKey K)
      (Sum (FiniteWeightedTable MarkedTowerRefinedLevelRawKey) V) → Option A)
    (outside : ∀ key table,select (markedTowerRefinedSourceRawSignedInvalidBuild (key,table))=none)
    (key : MarkedTowerRefinedSourceRawSignedInvalidKey) (table : FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (cache : MarkedTowerRefinedSourceRawSignedFFContext K V) :
    markedTowerNamespaceView select (markedTowerRefinedSourceRawSignedInvalidStore key table cache).dictionary=
      markedTowerNamespaceView select cache.dictionary := by
  unfold markedTowerRefinedSourceRawSignedInvalidStore
  apply marked_tower_namespace_ENTIRE_other_assignment markedTowerRefinedSourceRawSignedInvalidSelect
    markedTowerRefinedSourceRawSignedInvalidBuild select
  · intro entry found
    cases entry with
    | shapes k t => exact False.elim (found rfl)
    | prior inner =>
      cases inner <;> try exact False.elim (found rfl)
      case foreign k v =>
        cases k <;> cases v <;> try exact False.elim (found rfl)
        exact outside _ _
  · exact fun entry => outside entry.1 entry.2

theorem marked_tower_refined_source_raw_signed_ENTIRE_invalid_store_models {K V : Type}
    (key : MarkedTowerRefinedSourceRawSignedInvalidKey) (cache : MarkedTowerRefinedSourceRawSignedFFContext K V)
    (valid : MarkedTowerRefinedSourceRawSignedFFModels cache) :
    MarkedTowerRefinedSourceRawSignedFFModels (markedTowerRefinedSourceRawSignedInvalidStore key [] cache) := by
  have levels := marked_tower_refined_source_raw_signed_ENTIRE_invalid_store_other markedTowerRefinedShapeFFLevelSelect (fun _ _ => rfl) key [] cache
  have assembly := marked_tower_refined_source_raw_signed_ENTIRE_invalid_store_other markedTowerRefinedShapeFFAssemblySelect (fun _ _ => rfl) key [] cache
  have dp := marked_tower_refined_source_raw_signed_ENTIRE_invalid_store_other markedTowerRefinedShapeFFDPSelect (fun _ _ => rfl) key [] cache
  have groups := marked_tower_refined_source_raw_signed_ENTIRE_invalid_store_other markedTowerRefinedShapeFFGroupsSelect (fun _ _ => rfl) key [] cache
  have native : markedTowerRefinedShapeFFView (markedTowerRefinedSourceRawSignedInvalidStore key [] cache)=
      markedTowerRefinedShapeFFView cache := by
    unfold markedTowerRefinedShapeFFView
    rw [levels,assembly,dp]
    rfl
  refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,?_⟩
  · rw [native]; exact valid.1.1.1
  · rw [groups]; exact valid.1.1.2
  · rw [groups]; exact valid.1.2.1
  · rw [dp]; exact valid.1.2.2
  · have assigned := marked_tower_namespace_ENTIRE_assignment markedTowerRefinedSourceRawSignedInvalidSelect
      markedTowerRefinedSourceRawSignedInvalidBuild (fun _ => rfl) key [] cache.dictionary
    change MarkedTowerSourceMemoModels _ (markedTowerNamespaceView markedTowerRefinedSourceRawSignedInvalidSelect
      (markedTowerRefinedSourceRawSignedInvalidStore key [] cache).dictionary)
    unfold markedTowerRefinedSourceRawSignedInvalidStore
    rw [assigned]
    exact marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.2 rfl

noncomputable def markedTowerRefinedSourceRawSignedInvalidCached {K V : Type}
    (key : MarkedTowerRefinedSourceRawSignedInvalidKey) (cache : MarkedTowerRefinedSourceRawSignedFFContext K V) :
    FiniteWeightedTable MarkedTowerRefinedLevelRawKey×MarkedTowerRefinedSourceRawSignedFFContext K V :=
  match markedTowerNamespaceFind markedTowerRefinedSourceRawSignedInvalidSelect key cache.dictionary with
  | some table => (table,cache)
  | none => ([],markedTowerRefinedSourceRawSignedInvalidStore key [] cache)

theorem marked_tower_refined_source_raw_signed_ENTIRE_invalid_cached {K V : Type}
    (key : MarkedTowerRefinedSourceRawSignedInvalidKey) (cache : MarkedTowerRefinedSourceRawSignedFFContext K V)
    (valid : MarkedTowerRefinedSourceRawSignedFFModels cache) :
    let run := markedTowerRefinedSourceRawSignedInvalidCached key cache
    run.1=[] ∧ MarkedTowerRefinedSourceRawSignedFFModels run.2 := by
  have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedSourceRawSignedInvalidSelect key cache.dictionary
  cases found : markedTowerNamespaceFind markedTowerRefinedSourceRawSignedInvalidSelect key cache.dictionary with
  | some table =>
    have correct := marked_tower_source_memo_ENTIRE_find _ _ _ valid.2 table (lookup.symm.trans found)
    simp only [markedTowerRefinedSourceRawSignedInvalidCached,found]
    exact ⟨correct,valid⟩
  | none =>
    simp only [markedTowerRefinedSourceRawSignedInvalidCached,found]
    exact ⟨trivial,marked_tower_refined_source_raw_signed_ENTIRE_invalid_store_models key cache valid⟩

noncomputable def markedTowerRefinedSourceRawSignedLevelSource {K V : Type}
    (key : MarkedTowerRefinedSourceRawSignedLevelKey) (cache : MarkedTowerRefinedSourceRawSignedFFContext K V) :
    FiniteWeightedTable MarkedTowerRefinedLevelRawKey×MarkedTowerRefinedSourceRawSignedFFContext K V :=
  if nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative key then
    markedTowerRefinedSourceRawRecursiveLevelSource key.1.toNat key.2.1.toNat key.2.2.1.toNat key.2.2.2 cache
  else markedTowerRefinedSourceRawSignedInvalidCached ⟨key,nonnegative⟩ cache

def MarkedTowerRefinedSourceRawSignedLevelCorrect (key : MarkedTowerRefinedSourceRawSignedLevelKey)
    (table : FiniteWeightedTable MarkedTowerRefinedLevelRawKey) : Prop :=
  if MarkedTowerRefinedSourceRawSignedNonnegative key then
    MarkedTowerRefinedLevelTableCorrect (key.1.toNat,key.2.1.toNat,key.2.2.1.toNat,key.2.2.2) table
  else table=[]

theorem marked_tower_refined_source_raw_signed_ENTIRE_level {K V : Type}
    (key : MarkedTowerRefinedSourceRawSignedLevelKey) (cache : MarkedTowerRefinedSourceRawSignedFFContext K V)
    (valid : MarkedTowerRefinedSourceRawSignedFFModels cache) :
    let run := markedTowerRefinedSourceRawSignedLevelSource key cache
    MarkedTowerRefinedSourceRawSignedLevelCorrect key run.1 ∧ MarkedTowerRefinedSourceRawSignedFFModels run.2 := by
  unfold markedTowerRefinedSourceRawSignedLevelSource MarkedTowerRefinedSourceRawSignedLevelCorrect
  split
  · have called := marked_tower_refined_source_raw_recursive_ENTIRE_level_dictionary
      key.1.toNat key.2.1.toNat key.2.2.1.toNat key.2.2.2 cache valid.1
    refine ⟨called.1,called.2.1,?_⟩
    rw [marked_tower_refined_source_raw_signed_ENTIRE_negative_projection]
    change MarkedTowerSourceMemoModels _
      ((markedTowerRefinedShapeFFForeignView
        (markedTowerRefinedSourceRawRecursiveLevelSource key.1.toNat key.2.1.toNat key.2.2.1.toNat key.2.2.2 cache).2).filterMap
          markedTowerRefinedSourceRawSignedInvalidRead)
    rw [called.2.2]
    change MarkedTowerSourceMemoModels _
      ((markedTowerNamespaceView markedTowerRefinedShapeFFForeignSelect cache.dictionary).filterMap
        markedTowerRefinedSourceRawSignedInvalidRead)
    rw [←marked_tower_refined_source_raw_signed_ENTIRE_negative_projection]
    exact valid.2
  · exact marked_tower_refined_source_raw_signed_ENTIRE_invalid_cached _ cache valid



def markedTowerRefinedSourceRawSignedLevelLiteralKey (key : MarkedTowerRefinedSourceRawSignedLevelKey) :
    String×Int×Int×Int×Nat := ("dlvl",key.1,key.2.1,key.2.2.1,bitValue key.2.2.2)

theorem marked_tower_refined_source_raw_signed_ENTIRE_literal_key_injective
    (first second : MarkedTowerRefinedSourceRawSignedLevelKey) :
    markedTowerRefinedSourceRawSignedLevelLiteralKey first=markedTowerRefinedSourceRawSignedLevelLiteralKey second ↔ first=second := by
  rcases first with ⟨k,m,c,ret⟩
  rcases second with ⟨l,n,d,returned⟩
  cases ret <;> cases returned <;> simp [markedTowerRefinedSourceRawSignedLevelLiteralKey,Prod.ext_iff,bitValue]

theorem marked_tower_refined_source_raw_signed_ENTIRE_negative_ne_native
    (key : MarkedTowerRefinedSourceRawSignedInvalidKey) (native : MarkedTowerLevelRawCacheKey) :
    markedTowerRefinedSourceRawSignedLevelLiteralKey key.val≠
      markedTowerRefinedSourceRawSignedLevelLiteralKey ((native.1 : Int),(native.2.1 : Int),(native.2.2.1 : Int),native.2.2.2) := by
  intro same
  have keys := (marked_tower_refined_source_raw_signed_ENTIRE_literal_key_injective _ _).mp same
  apply key.property
  rw [keys]
  exact ⟨Int.natCast_nonneg _,Int.natCast_nonneg _,Int.natCast_nonneg _⟩

def MarkedTowerRefinedSourceRawSignedLevelGuard (key : MarkedTowerRefinedSourceRawSignedLevelKey) : Prop :=
  0≤key.2.1+key.2.2.1+(bitValue key.2.2.2 : Int) ∧
    key.2.1+key.2.2.1+(bitValue key.2.2.2 : Int)≤key.1 ∧ 0≤key.2.1 ∧ 0≤key.2.2.1

theorem marked_tower_refined_source_raw_signed_ENTIRE_invalid_guard_false
    (key : MarkedTowerRefinedSourceRawSignedInvalidKey) : ¬MarkedTowerRefinedSourceRawSignedLevelGuard key.val := by
  intro guard
  apply key.property
  exact ⟨by have low := guard.1; have high := guard.2.1; omega,guard.2.2⟩

theorem marked_tower_refined_source_raw_signed_ENTIRE_negative_level {K V : Type}
    (key : MarkedTowerRefinedSourceRawSignedLevelKey) (negative : ¬MarkedTowerRefinedSourceRawSignedNonnegative key)
    (cache : MarkedTowerRefinedSourceRawSignedFFContext K V) (valid : MarkedTowerRefinedSourceRawSignedFFModels cache) :
    (markedTowerRefinedSourceRawSignedLevelSource key cache).1=[] := by
  have run := (marked_tower_refined_source_raw_signed_ENTIRE_level key cache valid).1
  simpa only [MarkedTowerRefinedSourceRawSignedLevelCorrect,ite_eq_right negative] using run

theorem marked_tower_refined_source_raw_signed_ENTIRE_cold_FF_models (K V : Type) :
    MarkedTowerRefinedSourceRawSignedFFModels
      (markedTowerRefinedShapeFFColdContext (Sum MarkedTowerRefinedSourceRawSignedInvalidKey K)
        (Sum (FiniteWeightedTable MarkedTowerRefinedLevelRawKey) V)) :=
  ⟨marked_tower_refined_source_raw_outer_cache_ENTIRE_cold_models _ _,marked_tower_source_memo_ENTIRE_empty _⟩

abbrev MarkedTowerRefinedSourceRawSignedOrbitContext (K V : Type) :=
  MarkedTowerRefinedShapeFFOrbitContext (Sum MarkedTowerRefinedSourceRawSignedInvalidKey K)
    (Sum (FiniteWeightedTable MarkedTowerRefinedLevelRawKey) V)

/-- Literal source R convention. The zero key is EMPTY, not the
one-vertex value obtained by truncating integer -1 to natural zero. -/
def MarkedTowerRefinedSourceRawSignedRCorrect (key : MarkedTowerRefinedOrbitQueryKey)
    (table : FiniteWeightedTable MarkedTowerRefinedROrbitKey) : Prop :=
  if key.1=0 then table=[] else MarkedTowerRefinedROrbitTableCorrect key table

def MarkedTowerRefinedSourceRawSignedOrbitModels {K V : Type}
    (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V) : Prop :=
  MarkedTowerSourceMemoModels MarkedTowerRefinedSourceRawSignedRCorrect cache.dR ∧
    MarkedTowerRefinedSourceRawSignedFFModels cache.ff

/-- SAME original R LRU and FF dictionary, with genuine signed m-1.
Positive calls use the actual whole raw level engine. Zero calls query
and store the actual negative dlvl key before storing the empty R row. -/
noncomputable def markedTowerRefinedSourceRawSignedROrbitCached {K V : Type} (m j sig : Nat)
    (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V) :
    FiniteWeightedTable MarkedTowerRefinedROrbitKey×MarkedTowerRefinedSourceRawSignedOrbitContext K V :=
  match markedTowerSourceMemoFind (m,j,sig) cache.dR with
  | some table => (table,cache)
  | none =>
    let run := markedTowerRefinedSourceRawSignedLevelSource ((m : Int)-1,(sig : Int),(j : Int),false) cache.ff
    let table := markedTowerRefinedOrbitAggregate markedTowerRefinedROrbitKey run.1
    (table,{cache with ff:=run.2,dR:=markedTowerSourceMemoStore (m,j,sig) table cache.dR})

theorem marked_tower_refined_source_raw_signed_ENTIRE_R_execution {K V : Type}
    (m j sig : Nat) (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V)
    (valid : MarkedTowerRefinedSourceRawSignedOrbitModels cache) :
    let run := markedTowerRefinedSourceRawSignedROrbitCached m j sig cache
    MarkedTowerRefinedSourceRawSignedRCorrect (m,j,sig) run.1 ∧
      MarkedTowerRefinedSourceRawSignedOrbitModels run.2 ∧ run.2.dM=cache.dM := by
  cases found : markedTowerSourceMemoFind (m,j,sig) cache.dR with
  | some table =>
    simp only [markedTowerRefinedSourceRawSignedROrbitCached,found]
    exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ valid.1 table found,valid,trivial⟩
  | none =>
    let run := markedTowerRefinedSourceRawSignedLevelSource ((m : Int)-1,(sig : Int),(j : Int),false) cache.ff
    have level := marked_tower_refined_source_raw_signed_ENTIRE_level ((m : Int)-1,(sig : Int),(j : Int),false) cache.ff valid.2
    have correct : MarkedTowerRefinedSourceRawSignedRCorrect (m,j,sig)
        (markedTowerRefinedOrbitAggregate markedTowerRefinedROrbitKey run.1) := by
      unfold MarkedTowerRefinedSourceRawSignedRCorrect
      dsimp only
      by_cases zero : m=0
      · rw [ite_eq_left zero]
        have negative : ¬MarkedTowerRefinedSourceRawSignedNonnegative ((m : Int)-1,(sig : Int),(j : Int),false) := by
          rw [zero]
          unfold MarkedTowerRefinedSourceRawSignedNonnegative
          dsimp only
          omega
        rw [marked_tower_refined_source_raw_signed_ENTIRE_negative_level _ negative cache.ff valid.2]
        rfl
      · rw [ite_eq_right zero]
        have nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative ((m : Int)-1,(sig : Int),(j : Int),false) := by
          unfold MarkedTowerRefinedSourceRawSignedNonnegative
          dsimp only
          omega
        have source := level.1
        unfold MarkedTowerRefinedSourceRawSignedLevelCorrect at source
        rw [ite_eq_left nonnegative] at source
        have size : ((m : Int)-1).toNat=m-1 := by omega
        simp only [Int.toNat_natCast] at source
        rw [size] at source
        exact marked_tower_refined_orbit_aggregate_ENTIRE_permutation markedTowerRefinedROrbitKey _ _ source
    simp only [markedTowerRefinedSourceRawSignedROrbitCached,found]
    exact ⟨correct,⟨marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.1 correct,level.2⟩,trivial⟩

/-- ALL positive source calls are exactly the already-proved actual
raw R call, in the SAME context, including every cache effect. -/
theorem marked_tower_refined_source_raw_signed_ENTIRE_positive_R_same_run {K V : Type}
    (m j sig : Nat) (positive : 0<m) (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V) :
    markedTowerRefinedSourceRawSignedROrbitCached m j sig cache=
      markedTowerRefinedSourceRawRecursiveROrbitCached m j sig cache := by
  unfold markedTowerRefinedSourceRawSignedROrbitCached markedTowerRefinedSourceRawRecursiveROrbitCached
  cases found : markedTowerSourceMemoFind (m,j,sig) cache.dR with
  | some table => rfl
  | none =>
    have nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative ((m : Int)-1,(sig : Int),(j : Int),false) := by
      unfold MarkedTowerRefinedSourceRawSignedNonnegative
      dsimp only
      omega
    have size : ((m : Int)-1).toNat=m-1 := by omega
    simp only [markedTowerRefinedSourceRawSignedLevelSource,dite_eq_left nonnegative,Int.toNat_natCast,size]

theorem marked_tower_refined_source_raw_signed_ENTIRE_R0 {K V : Type}
    (j sig : Nat) (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V)
    (valid : MarkedTowerRefinedSourceRawSignedOrbitModels cache) :
    (markedTowerRefinedSourceRawSignedROrbitCached 0 j sig cache).1=[] := by
  have run := (marked_tower_refined_source_raw_signed_ENTIRE_R_execution 0 j sig cache valid).1
  simpa only [MarkedTowerRefinedSourceRawSignedRCorrect,ite_true] using run

theorem marked_tower_refined_source_raw_signed_ENTIRE_cold_orbit_models (K V : Type) :
    MarkedTowerRefinedSourceRawSignedOrbitModels
      (markedTowerRefinedShapeFFOrbitColdContext (Sum MarkedTowerRefinedSourceRawSignedInvalidKey K)
        (Sum (FiniteWeightedTable MarkedTowerRefinedLevelRawKey) V)) :=
  ⟨marked_tower_source_memo_ENTIRE_empty _,marked_tower_refined_source_raw_signed_ENTIRE_cold_FF_models K V⟩

theorem marked_tower_refined_source_raw_signed_ENTIRE_cold_R0 (K V : Type) (j sig : Nat) :
    let cache := markedTowerRefinedShapeFFOrbitColdContext (Sum MarkedTowerRefinedSourceRawSignedInvalidKey K)
      (Sum (FiniteWeightedTable MarkedTowerRefinedLevelRawKey) V)
    (markedTowerRefinedSourceRawSignedROrbitCached 0 j sig cache).1=[] :=
  marked_tower_refined_source_raw_signed_ENTIRE_R0 j sig _
    (marked_tower_refined_source_raw_signed_ENTIRE_cold_orbit_models K V)


noncomputable def markedTowerRefinedSourceRawSignedLevelFind {K V : Type}
    (key : MarkedTowerRefinedSourceRawSignedLevelKey) (cache : MarkedTowerRefinedSourceRawSignedFFContext K V) :
    Option (FiniteWeightedTable MarkedTowerRefinedLevelRawKey) :=
  if nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative key then
    markedTowerNamespaceFind markedTowerRefinedShapeFFLevelSelect
      (key.1.toNat,key.2.1.toNat,key.2.2.1.toNat,key.2.2.2) cache.dictionary
  else markedTowerNamespaceFind markedTowerRefinedSourceRawSignedInvalidSelect ⟨key,nonnegative⟩ cache.dictionary

theorem marked_tower_refined_source_raw_signed_ENTIRE_invalid_stored {K V : Type}
    (key : MarkedTowerRefinedSourceRawSignedInvalidKey) (cache : MarkedTowerRefinedSourceRawSignedFFContext K V) :
    let run := markedTowerRefinedSourceRawSignedInvalidCached key cache
    markedTowerNamespaceFind markedTowerRefinedSourceRawSignedInvalidSelect key run.2.dictionary=some run.1 := by
  rw [markedTowerRefinedSourceRawSignedInvalidCached]
  cases found : markedTowerNamespaceFind markedTowerRefinedSourceRawSignedInvalidSelect key cache.dictionary with
  | some table => exact found
  | none =>
    have assigned := marked_tower_namespace_ENTIRE_assignment markedTowerRefinedSourceRawSignedInvalidSelect
      markedTowerRefinedSourceRawSignedInvalidBuild (fun _ => rfl) key [] cache.dictionary
    exact (marked_tower_namespace_ENTIRE_lookup markedTowerRefinedSourceRawSignedInvalidSelect key _).trans
      ((congrArg (markedTowerSourceMemoFind key) assigned).trans (marked_tower_source_memo_ENTIRE_stored_find _ _ _))

theorem marked_tower_refined_source_raw_signed_ENTIRE_level_stored {K V : Type}
    (key : MarkedTowerRefinedSourceRawSignedLevelKey) (cache : MarkedTowerRefinedSourceRawSignedFFContext K V) :
    let run := markedTowerRefinedSourceRawSignedLevelSource key cache
    markedTowerRefinedSourceRawSignedLevelFind key run.2=some run.1 := by
  unfold markedTowerRefinedSourceRawSignedLevelSource markedTowerRefinedSourceRawSignedLevelFind
  split
  · exact marked_tower_refined_source_raw_recursive_ENTIRE_level_stored _ _ _ _ cache
  · exact marked_tower_refined_source_raw_signed_ENTIRE_invalid_stored _ cache

theorem marked_tower_refined_source_raw_signed_ENTIRE_level_hit {K V : Type}
    (key : MarkedTowerRefinedSourceRawSignedLevelKey) (cache : MarkedTowerRefinedSourceRawSignedFFContext K V)
    (table : FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (found : markedTowerRefinedSourceRawSignedLevelFind key cache=some table) :
    markedTowerRefinedSourceRawSignedLevelSource key cache=(table,cache) := by
  by_cases nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative key
  · simp only [markedTowerRefinedSourceRawSignedLevelSource,markedTowerRefinedSourceRawSignedLevelFind,
      dite_eq_left nonnegative] at found ⊢
    exact marked_tower_refined_source_raw_recursive_ENTIRE_level_fuel_hit (key.1.toNat+1) _ _ _ _ cache table found
  · simp only [markedTowerRefinedSourceRawSignedLevelSource,markedTowerRefinedSourceRawSignedLevelFind,
      dite_eq_right nonnegative] at found ⊢
    rw [markedTowerRefinedSourceRawSignedInvalidCached,found]

theorem marked_tower_refined_source_raw_signed_ENTIRE_level_repeat {K V : Type}
    (key : MarkedTowerRefinedSourceRawSignedLevelKey) (cache : MarkedTowerRefinedSourceRawSignedFFContext K V) :
    let run := markedTowerRefinedSourceRawSignedLevelSource key cache
    markedTowerRefinedSourceRawSignedLevelSource key run.2=run :=
  marked_tower_refined_source_raw_signed_ENTIRE_level_hit key _ _
    (marked_tower_refined_source_raw_signed_ENTIRE_level_stored key cache)

theorem marked_tower_refined_source_raw_signed_ENTIRE_R_stored {K V : Type}
    (m j sig : Nat) (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V) :
    let run := markedTowerRefinedSourceRawSignedROrbitCached m j sig cache
    markedTowerSourceMemoFind (m,j,sig) run.2.dR=some run.1 := by
  rw [markedTowerRefinedSourceRawSignedROrbitCached]
  cases found : markedTowerSourceMemoFind (m,j,sig) cache.dR with
  | some table => exact found
  | none => exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_refined_source_raw_signed_ENTIRE_R_hit {K V : Type}
    (m j sig : Nat) (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V)
    (table : FiniteWeightedTable MarkedTowerRefinedROrbitKey)
    (found : markedTowerSourceMemoFind (m,j,sig) cache.dR=some table) :
    markedTowerRefinedSourceRawSignedROrbitCached m j sig cache=(table,cache) := by
  rw [markedTowerRefinedSourceRawSignedROrbitCached,found]

theorem marked_tower_refined_source_raw_signed_ENTIRE_R_repeat {K V : Type}
    (m j sig : Nat) (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V) :
    let run := markedTowerRefinedSourceRawSignedROrbitCached m j sig cache
    markedTowerRefinedSourceRawSignedROrbitCached m j sig run.2=run :=
  marked_tower_refined_source_raw_signed_ENTIRE_R_hit m j sig _ _
    (marked_tower_refined_source_raw_signed_ENTIRE_R_stored m j sig cache)

/-- The genuine R0 cold path writes BOTH actual keys: R(0,j,sig)
and dlvl(-1,sig,j,0), each with the empty result. Neither key is
replaced by a natural zero level or by a finite-prefix control. -/
theorem marked_tower_refined_source_raw_signed_ENTIRE_cold_R0_actual_keys
    (K V : Type) (j sig : Nat) :
    let cache := markedTowerRefinedShapeFFOrbitColdContext (Sum MarkedTowerRefinedSourceRawSignedInvalidKey K)
      (Sum (FiniteWeightedTable MarkedTowerRefinedLevelRawKey) V)
    let run := markedTowerRefinedSourceRawSignedROrbitCached 0 j sig cache
    run.1=[] ∧ markedTowerSourceMemoFind (0,j,sig) run.2.dR=some [] ∧
      markedTowerRefinedSourceRawSignedLevelFind (-1,(sig : Int),(j : Int),false) run.2.ff=some [] := by
  let cache := markedTowerRefinedShapeFFOrbitColdContext (Sum MarkedTowerRefinedSourceRawSignedInvalidKey K)
    (Sum (FiniteWeightedTable MarkedTowerRefinedLevelRawKey) V)
  have empty : (markedTowerRefinedSourceRawSignedROrbitCached 0 j sig cache).1=[] :=
    marked_tower_refined_source_raw_signed_ENTIRE_cold_R0 K V j sig
  have rStored : markedTowerSourceMemoFind (0,j,sig)
      (markedTowerRefinedSourceRawSignedROrbitCached 0 j sig cache).2.dR=
      some (markedTowerRefinedSourceRawSignedROrbitCached 0 j sig cache).1 :=
    marked_tower_refined_source_raw_signed_ENTIRE_R_stored 0 j sig cache
  rw [empty] at rStored
  refine ⟨empty,rStored,?_⟩
  have negative : ¬MarkedTowerRefinedSourceRawSignedNonnegative (-1,(sig : Int),(j : Int),false) := by
    unfold MarkedTowerRefinedSourceRawSignedNonnegative
    dsimp only
    omega
  have levelEmpty := marked_tower_refined_source_raw_signed_ENTIRE_negative_level _ negative cache.ff
    (marked_tower_refined_source_raw_signed_ENTIRE_cold_FF_models K V)
  have levelStored : markedTowerRefinedSourceRawSignedLevelFind (-1,(sig : Int),(j : Int),false)
      (markedTowerRefinedSourceRawSignedLevelSource (-1,(sig : Int),(j : Int),false) cache.ff).2=
      some (markedTowerRefinedSourceRawSignedLevelSource (-1,(sig : Int),(j : Int),false) cache.ff).1 :=
    marked_tower_refined_source_raw_signed_ENTIRE_level_stored (-1,(sig : Int),(j : Int),false) cache.ff
  rw [levelEmpty] at levelStored
  exact levelStored

/-- All real whole-source R call sites have positive m by construction;
the signed correction preserves their COMPLETE actual runs. -/
theorem marked_tower_refined_source_raw_signed_ENTIRE_actual_R_call_sites {K V : Type}
    (plain proper sigma sing j : Nat) (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V) :
    markedTowerRefinedSourceRawSignedROrbitCached (1+sigma+sing+j) j sigma cache=
      markedTowerRefinedSourceRawRecursiveROrbitCached (1+sigma+sing+j) j sigma cache ∧
    markedTowerRefinedSourceRawSignedROrbitCached (plain+proper+1) 0 proper cache=
      markedTowerRefinedSourceRawRecursiveROrbitCached (plain+proper+1) 0 proper cache :=
  ⟨marked_tower_refined_source_raw_signed_ENTIRE_positive_R_same_run _ _ _ (by omega) cache,
    marked_tower_refined_source_raw_signed_ENTIRE_positive_R_same_run _ _ _ (by omega) cache⟩


theorem marked_tower_refined_source_raw_signed_ENTIRE_natural_level_same_run {K V : Type}
    (size mu chi : Nat) (present : Bool) (cache : MarkedTowerRefinedSourceRawSignedFFContext K V) :
    markedTowerRefinedSourceRawSignedLevelSource ((size : Int),(mu : Int),(chi : Int),present) cache=
      markedTowerRefinedSourceRawRecursiveLevelSource size mu chi present cache := by
  have nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative ((size : Int),(mu : Int),(chi : Int),present) :=
    ⟨Int.natCast_nonneg _,Int.natCast_nonneg _,Int.natCast_nonneg _⟩
  simp only [markedTowerRefinedSourceRawSignedLevelSource,dite_eq_left nonnegative,Int.toNat_natCast]

universe rawSignedU

/-- The R source assertions derive from the ENTIRE original no-return
graph population on the actual signed call's level rows. -/
theorem marked_tower_refined_source_raw_signed_ENTIRE_original_R_assertions
    {C : Type rawSignedU} {K V : Type} {header : C} (vertices : FiniteListing C) {marks children : C → Prop}
    (colors : LevelSlotColorSpec header marks children none) (cache : MarkedTowerRefinedSourceRawSignedFFContext K V)
    (valid : MarkedTowerRefinedSourceRawSignedFFModels cache) :
    ∀ row∈(markedTowerRefinedSourceRawSignedLevelSource
      ((vertices.elements.length : Int)-1,(selectionSize vertices.elements marks : Int),
        (selectionSize vertices.elements children : Int),false) cache).1,
      MarkedTowerRefinedRootAssertions row.1 := by
  have positive : 0<vertices.elements.length := by
    cases list : vertices.elements with
    | nil => have member := vertices.complete header; rw [list] at member; cases member
    | cons a rest => simp only [List.length_cons]; omega
  have size : (vertices.elements.length : Int)-1=((vertices.elements.length-1 : Nat) : Int) := by omega
  rw [size,marked_tower_refined_source_raw_signed_ENTIRE_natural_level_same_run]
  have source := marked_tower_refined_source_raw_recursive_ENTIRE_level_dictionary (vertices.elements.length-1)
    (selectionSize vertices.elements marks) (selectionSize vertices.elements children) false cache valid.1
  have reference := marked_tower_refined_level_cached_source_ENTIRE_dictionary (vertices.elements.length-1)
    (selectionSize vertices.elements marks) (selectionSize vertices.elements children) false
    (markedTowerRefinedShapeFFView cache) valid.1.1.1
  have assertions := marked_tower_refined_level_cached_R_ENTIRE_assertions vertices colors
    (markedTowerRefinedShapeFFView cache) valid.1.1.1
  intro row member
  exact assertions row ((source.1.trans reference.1.symm).mem_iff.mp member)

/-- EVERY original physical no-return graph observation is counted by
the SAME signed source R execution, including valid warm contexts that
already contain the corrected R0 entry and negative dlvl keys. -/
theorem marked_tower_refined_source_raw_signed_ENTIRE_original_R_physical_consumer
    {C : Type rawSignedU} {K V : Type} {header : C} (vertices : FiniteListing C) {marks children : C → Prop}
    (colors : LevelSlotColorSpec header marks children none) (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V)
    (valid : MarkedTowerRefinedSourceRawSignedOrbitModels cache) (observe : MarkedTowerRefinedROrbitKey → Int) :
    let run := markedTowerRefinedSourceRawSignedROrbitCached vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache
    weightedTableObservation run.1 observe=
      ((levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) none).elements.map
        (fun graph => observe (markedTowerOriginalRefinedROrbitKey vertices marks children graph))).sum ∧
      MarkedTowerRefinedSourceRawSignedOrbitModels run.2 ∧ run.2.dM=cache.dM := by
  have positive : 0<vertices.elements.length := by
    cases list : vertices.elements with
    | nil => have member := vertices.complete header; rw [list] at member; cases member
    | cons a rest => simp only [List.length_cons]; omega
  have run := marked_tower_refined_source_raw_signed_ENTIRE_R_execution vertices.elements.length
    (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache valid
  have correct : MarkedTowerRefinedROrbitTableCorrect
      (vertices.elements.length,selectionSize vertices.elements children,selectionSize vertices.elements marks)
      (markedTowerRefinedSourceRawSignedROrbitCached vertices.elements.length
        (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache).1 := by
    have source := run.1
    simpa only [MarkedTowerRefinedSourceRawSignedRCorrect,ite_eq_right (Nat.ne_of_gt positive)] using source
  refine ⟨?_,run.2⟩
  rw [marked_tower_source_table_ENTIRE_permutation_observation _ _ correct observe]
  rw [markedTowerRefinedROrbitValue,marked_tower_refined_orbit_aggregate_ENTIRE_observation]
  change weightedTableObservation (markedTowerRefinedPrunedColdValue (vertices.elements.length-1)
    (selectionSize vertices.elements marks) (selectionSize vertices.elements children) (none : Option C).isSome)
    (fun key => observe (markedTowerRefinedROrbitKey key))=_
  rw [marked_tower_refined_cold_ENTIRE_physical_observation vertices colors]
  exact congrArg List.sum (List.map_congr_left (fun graph _ =>
    congrArg observe (marked_tower_original_refined_R_ENTIRE_physical_coordinate vertices marks children graph)))

end ReducibleFlow.Formal

-- FR611: actual signed-R0 warm whole-public graph census and cache-key retention.
set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Read-only mathematical view of positive R rows. It is NEVER called
by the runtime evaluator to reconstruct, remove or install cache data. -/
def markedTowerRefinedSourceRawPositiveRRows
    (rows : List (MarkedTowerRefinedOrbitQueryKey×FiniteWeightedTable MarkedTowerRefinedROrbitKey)) :=
  rows.filter (fun entry => decide (entry.1.1≠0))

def markedTowerRefinedSourceRawZeroRRows
    (rows : List (MarkedTowerRefinedOrbitQueryKey×FiniteWeightedTable MarkedTowerRefinedROrbitKey)) :=
  rows.filter (fun entry => decide (entry.1.1=0))

def markedTowerRefinedSourceRawWarmView {F G K V : Type}
    (cache : MarkedTowerRefinedShapeFullContext F G K V) : MarkedTowerRefinedShapeFullContext F G K V :=
  {cache with orbits := {cache.orbits with dR:=markedTowerRefinedSourceRawPositiveRRows cache.orbits.dR}}

def markedTowerRefinedSourceRawWarmZeroView {F G K V : Type}
    (cache : MarkedTowerRefinedShapeFullContext F G K V) := markedTowerRefinedSourceRawZeroRRows cache.orbits.dR

theorem marked_tower_refined_source_raw_warm_ENTIRE_positive_find
    (m j sig : Nat) (positive : 0<m)
    (rows : List (MarkedTowerRefinedOrbitQueryKey×FiniteWeightedTable MarkedTowerRefinedROrbitKey)) :
    markedTowerSourceMemoFind (m,j,sig) (markedTowerRefinedSourceRawPositiveRRows rows)=markedTowerSourceMemoFind (m,j,sig) rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    by_cases zero : row.1.1=0
    · have different : row.1≠(m,j,sig) := by
        intro same
        have first := congrArg (fun key : MarkedTowerRefinedOrbitQueryKey => key.1) same
        omega
      simp [markedTowerRefinedSourceRawPositiveRRows,markedTowerSourceMemoFind,zero,different] at ih ⊢
      exact ih
    · simp only [markedTowerRefinedSourceRawPositiveRRows,List.filter_cons,zero,ne_eq,not_false_eq_true,decide_true,ite_true,
        markedTowerSourceMemoFind]
      split
      · rfl
      · exact ih

theorem marked_tower_refined_source_raw_warm_ENTIRE_positive_store
    (m j sig : Nat) (positive : 0<m) (table : FiniteWeightedTable MarkedTowerRefinedROrbitKey)
    (rows : List (MarkedTowerRefinedOrbitQueryKey×FiniteWeightedTable MarkedTowerRefinedROrbitKey)) :
    markedTowerRefinedSourceRawPositiveRRows (markedTowerSourceMemoStore (m,j,sig) table rows)=
      markedTowerSourceMemoStore (m,j,sig) table (markedTowerRefinedSourceRawPositiveRRows rows) := by
  unfold markedTowerRefinedSourceRawPositiveRRows markedTowerSourceMemoStore
  simp only [List.filter_cons,Nat.ne_of_gt positive,ne_eq,not_false_eq_true,decide_true,ite_true,List.filter_filter]
  apply congrArg (fun rest => ((m,j,sig),table)::rest)
  apply List.filter_congr
  intro entry _
  exact Bool.and_comm _ _

theorem marked_tower_refined_source_raw_warm_ENTIRE_zero_store_positive
    (m j sig : Nat) (positive : 0<m) (table : FiniteWeightedTable MarkedTowerRefinedROrbitKey)
    (rows : List (MarkedTowerRefinedOrbitQueryKey×FiniteWeightedTable MarkedTowerRefinedROrbitKey)) :
    markedTowerRefinedSourceRawZeroRRows (markedTowerSourceMemoStore (m,j,sig) table rows)=markedTowerRefinedSourceRawZeroRRows rows := by
  unfold markedTowerRefinedSourceRawZeroRRows markedTowerSourceMemoStore
  simp only [List.filter_cons,Nat.ne_of_gt positive,decide_false,Bool.false_eq_true,ite_false,List.filter_filter]
  apply List.filter_congr
  intro entry _
  by_cases zero : entry.1.1=0
  · have different : entry.1≠(m,j,sig) := by
      intro same
      have first := congrArg (fun key : MarkedTowerRefinedOrbitQueryKey => key.1) same
      omega
    simp [zero,different]
  · simp [zero]

/-- Exact value/state simulation AND retention of actual zero R rows. -/
def MarkedTowerRefinedSourceRawWarmLaw {A F G K V : Type}
    (run : MarkedTowerRefinedShapeFullContext F G K V → A×MarkedTowerRefinedShapeFullContext F G K V) : Prop :=
  ∀ cache,run (markedTowerRefinedSourceRawWarmView cache)=
      ((run cache).1,markedTowerRefinedSourceRawWarmView (run cache).2) ∧
    markedTowerRefinedSourceRawWarmZeroView (run cache).2=markedTowerRefinedSourceRawWarmZeroView cache

theorem marked_tower_refined_source_raw_warm_ENTIRE_M
    {F G K V : Type} (m j sig : Nat) :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerRefinedSourceRawRecursiveFullMQuery (F:=F) (G:=G) (K:=K) (V:=V) m j sig) := by
  intro cache
  unfold markedTowerRefinedSourceRawRecursiveFullMQuery markedTowerRefinedSourceRawRecursiveMOrbitCached
  simp only [markedTowerRefinedSourceRawWarmView]
  cases found : markedTowerSourceMemoFind (m,j,sig) cache.orbits.dM <;> exact ⟨rfl,rfl⟩

theorem marked_tower_refined_source_raw_warm_ENTIRE_R
    {F G K V : Type} (m j sig : Nat) (positive : 0<m) :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerRefinedSourceRawRecursiveFullRQuery (F:=F) (G:=G) (K:=K) (V:=V) m j sig) := by
  intro cache
  unfold markedTowerRefinedSourceRawRecursiveFullRQuery markedTowerRefinedSourceRawRecursiveROrbitCached
  have lookup := marked_tower_refined_source_raw_warm_ENTIRE_positive_find m j sig positive cache.orbits.dR
  change markedTowerSourceMemoFind (m,j,sig) (markedTowerRefinedSourceRawWarmView cache).orbits.dR=
    markedTowerSourceMemoFind (m,j,sig) cache.orbits.dR at lookup
  rw [lookup]
  cases found : markedTowerSourceMemoFind (m,j,sig) cache.orbits.dR with
  | some table => exact ⟨rfl,rfl⟩
  | none =>
    constructor
    · unfold markedTowerRefinedSourceRawWarmView
      rw [marked_tower_refined_source_raw_warm_ENTIRE_positive_store m j sig positive]
    · exact marked_tower_refined_source_raw_warm_ENTIRE_zero_store_positive m j sig positive _ _

theorem marked_tower_refined_source_raw_warm_ENTIRE_flatMap
    {A B F G K V : Type}
    (visit : A → MarkedTowerRefinedShapeFullContext F G K V → List B×MarkedTowerRefinedShapeFullContext F G K V)
    (calls : ∀ a,MarkedTowerRefinedSourceRawWarmLaw (visit a)) (inputs : List A) :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerLevelStateFlatMap visit inputs) := by
  intro cache
  induction inputs generalizing cache with
  | nil => exact ⟨rfl,rfl⟩
  | cons a inputs ih =>
    have first := calls a cache
    have later := ih (visit a cache).2
    constructor
    · simp only [markedTowerLevelStateFlatMap]
      rw [first.1]
      dsimp only
      rw [later.1]
    · exact later.2.trans first.2

theorem marked_tower_refined_source_raw_warm_ENTIRE_map
    {A B F G K V : Type}
    (run : MarkedTowerRefinedShapeFullContext F G K V → A×MarkedTowerRefinedShapeFullContext F G K V)
    (pure : A → B) (law : MarkedTowerRefinedSourceRawWarmLaw run) :
    MarkedTowerRefinedSourceRawWarmLaw (fun cache => let called := run cache; (pure called.1,called.2)) := by
  intro cache
  have called := law cache
  constructor
  · dsimp only
    rw [called.1]
  · exact called.2


theorem marked_tower_refined_source_raw_warm_ENTIRE_bind
    {A B F G K V : Type}
    (first : MarkedTowerRefinedShapeFullContext F G K V → A×MarkedTowerRefinedShapeFullContext F G K V)
    (next : A → MarkedTowerRefinedShapeFullContext F G K V → B×MarkedTowerRefinedShapeFullContext F G K V)
    (firstLaw : MarkedTowerRefinedSourceRawWarmLaw first)
    (nextLaw : ∀ a,MarkedTowerRefinedSourceRawWarmLaw (next a)) :
    MarkedTowerRefinedSourceRawWarmLaw (fun cache => let called := first cache; next called.1 called.2) := by
  intro cache
  have initial := firstLaw cache
  have later := nextLaw (first cache).1 (first cache).2
  constructor
  · dsimp only
    rw [initial.1]
    exact later.1
  · exact later.2.trans initial.2

variable {F G K V : Type}

def MarkedTowerRefinedSourceRawWarmQueryLaw (query : MarkedTowerRefinedShapeFullWQuery F G K V) : Prop :=
  ∀ size marks em depth,MarkedTowerRefinedSourceRawWarmLaw (query size marks em depth)

theorem marked_tower_refined_source_raw_warm_ENTIRE_child_option
    (targets depth : Nat) (flag : Bool) (entry : MarkedTowerRefinedSourceSignature×Int) :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerRefinedSourceRawWholeChildOptionAt (F:=F) (G:=G) (K:=K) (V:=V)
      targets depth flag entry) := by
  intro cache
  unfold markedTowerRefinedSourceRawWholeChildOptionAt
  dsimp only
  split <;> exact ⟨rfl,rfl⟩

theorem marked_tower_refined_source_raw_warm_ENTIRE_child_options
    (query : MarkedTowerRefinedShapeFullWQuery F G K V) (law : MarkedTowerRefinedSourceRawWarmQueryLaw query)
    (row : MarkedTowerNumericChildRow) (depth : Nat) (input : Nat×Bool) :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerRefinedSourceRawWholeChildOptions query row depth input) := by
  intro cache
  unfold markedTowerRefinedSourceRawWholeChildOptions
  dsimp only
  have lookup : markedTowerSourceMemoFind (row,depth,input) (markedTowerRefinedSourceRawWarmView cache).options=
      markedTowerSourceMemoFind (row,depth,input) cache.options := rfl
  rw [lookup]
  cases found : markedTowerSourceMemoFind (row,depth,input) cache.options with
  | some table => exact ⟨rfl,rfl⟩
  | none =>
    have child := law row.1 row.2.1 row.2.2 (depth+1) cache
    have loop := marked_tower_refined_source_raw_warm_ENTIRE_flatMap
      (markedTowerRefinedSourceRawWholeChildOptionAt input.1 depth input.2)
      (fun entry => marked_tower_refined_source_raw_warm_ENTIRE_child_option input.1 depth input.2 entry)
      (query row.1 row.2.1 row.2.2 (depth+1) cache).1
      (query row.1 row.2.1 row.2.2 (depth+1) cache).2
    constructor
    · rw [child.1]
      dsimp only
      rw [loop.1]
      rfl
    · exact loop.2.trans child.2

theorem marked_tower_refined_source_raw_warm_ENTIRE_row
    (query : MarkedTowerRefinedShapeFullWQuery F G K V) (law : MarkedTowerRefinedSourceRawWarmQueryLaw query)
    (depth : Nat) (input : Nat×Bool) (state : MarkedTowerRefinedChildrenState) (row : MarkedTowerNumericChildRow) :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerRefinedSourceRawWholeRow query depth input state row) := by
  unfold markedTowerRefinedSourceRawWholeRow
  split
  · intro cache; exact ⟨rfl,rfl⟩
  · exact marked_tower_refined_source_raw_warm_ENTIRE_map _
      (fun table => if markedTowerRefinedChildrenLabelFactor state.2.2.1 state.2.1 row=0 then [] else
        weightedTableScale (markedTowerRefinedChildrenLabelFactor state.2.2.1 state.2.1 row : Int)
          (weightedTablePushforward (markedTowerRefinedChildrenAdvance depth row state) table))
      (marked_tower_refined_source_raw_warm_ENTIRE_child_options query law row depth input)

theorem marked_tower_refined_source_raw_warm_ENTIRE_transition
    (query : MarkedTowerRefinedShapeFullWQuery F G K V) (law : MarkedTowerRefinedSourceRawWarmQueryLaw query)
    (depth : Nat) (input : Nat×Bool) (state : MarkedTowerRefinedChildrenState) :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerRefinedSourceRawWholeTransition query depth input state) := by
  unfold markedTowerRefinedSourceRawWholeTransition
  apply marked_tower_refined_source_raw_warm_ENTIRE_flatMap
  intro size
  apply marked_tower_refined_source_raw_warm_ENTIRE_flatMap
  intro marks
  apply marked_tower_refined_source_raw_warm_ENTIRE_flatMap
  intro em
  exact marked_tower_refined_source_raw_warm_ENTIRE_row query law depth input state (size,marks,em)

theorem marked_tower_refined_source_raw_warm_ENTIRE_states_step
    (query : MarkedTowerRefinedShapeFullWQuery F G K V) (law : MarkedTowerRefinedSourceRawWarmQueryLaw query)
    (depth : Nat) (input : Nat×Bool) (states : FiniteWeightedTable MarkedTowerRefinedChildrenState) :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerRefinedSourceRawWholeStatesStep query depth input states) := by
  apply marked_tower_refined_source_raw_warm_ENTIRE_map _ weightedTableCoalesce
  apply marked_tower_refined_source_raw_warm_ENTIRE_flatMap
  intro entry
  exact marked_tower_refined_source_raw_warm_ENTIRE_map _ (weightedTableScale entry.2)
    (marked_tower_refined_source_raw_warm_ENTIRE_transition query law depth input entry.1)

theorem marked_tower_refined_source_raw_warm_ENTIRE_children_DP
    (query : MarkedTowerRefinedShapeFullWQuery F G K V) (law : MarkedTowerRefinedSourceRawWarmQueryLaw query)
    (depth : Nat) (inputs : List (Nat×Bool)) (states : FiniteWeightedTable MarkedTowerRefinedChildrenState) :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerRefinedSourceRawWholeChildrenDP query depth inputs states) := by
  induction inputs generalizing states with
  | nil => intro cache; exact ⟨rfl,rfl⟩
  | cons input inputs ih =>
    exact marked_tower_refined_source_raw_warm_ENTIRE_bind _ _
      (marked_tower_refined_source_raw_warm_ENTIRE_states_step query law depth input states) ih

theorem marked_tower_refined_source_raw_warm_ENTIRE_children
    (query : MarkedTowerRefinedShapeFullWQuery F G K V) (law : MarkedTowerRefinedSourceRawWarmQueryLaw query)
    (depth : Nat) (inputs : List (Nat×Bool)) (size proper free : Nat) :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerRefinedSourceRawWholeChildren query depth inputs size proper free) := by
  intro cache
  unfold markedTowerRefinedSourceRawWholeChildren
  dsimp only
  have lookup : markedTowerSourceMemoFind (size,proper,inputs.length,depth,free,inputs)
      (markedTowerRefinedSourceRawWarmView cache).children=
      markedTowerSourceMemoFind (size,proper,inputs.length,depth,free,inputs) cache.children := rfl
  rw [lookup]
  cases found : markedTowerSourceMemoFind (size,proper,inputs.length,depth,free,inputs) cache.children with
  | some table => exact ⟨rfl,rfl⟩
  | none =>
    have loop := marked_tower_refined_source_raw_warm_ENTIRE_children_DP query law depth inputs
      [((size,proper,free,markedTowerRefinedChildrenZero depth),1)] cache
    constructor
    · rw [loop.1]
      rfl
    · exact loop.2

theorem marked_tower_refined_source_raw_warm_ENTIRE_M_item
    (query : MarkedTowerRefinedShapeFullWQuery F G K V) (law : MarkedTowerRefinedSourceRawWarmQueryLaw query)
    (depth size proper free : Nat) (factor : Int) (entry : MarkedTowerRefinedMOrbitKey×Int) :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerRefinedSourceRawWholeMItem query depth size proper free factor entry) := by
  exact marked_tower_refined_source_raw_warm_ENTIRE_map _
    (fun table => weightedTableScale entry.2 (weightedTableScale factor
      (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth entry.1)
        (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own) table))))
    (marked_tower_refined_source_raw_warm_ENTIRE_children query law depth entry.1.2.1 size proper free)


theorem marked_tower_refined_source_raw_warm_ENTIRE_W_tmp
    (query : MarkedTowerRefinedShapeFullWQuery F G K V) (law : MarkedTowerRefinedSourceRawWarmQueryLaw query)
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerRefinedSourceRawWholeWTmp query size marks em sigma sing j depth) := by
  unfold markedTowerRefinedSourceRawWholeWTmp
  split
  · intro cache; exact ⟨rfl,rfl⟩
  · apply marked_tower_refined_source_raw_warm_ENTIRE_bind
      (markedTowerRefinedSourceRawRecursiveFullMQuery (sing+sigma+j+1) j sigma)
      (fun table current =>
        if markedTowerNumericWParentLabelFactor size marks em sigma sing=0 then ([],current) else
          let run := markedTowerLevelStateFlatMap
            (markedTowerRefinedSourceRawWholeMItem query depth (size-1-sigma-sing) (marks-bitValue em-sigma)
              (size-marks-(sing+bitValue (!em))) (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)) table current
          (weightedTableCoalesce run.1,run.2))
      (marked_tower_refined_source_raw_warm_ENTIRE_M _ _ _)
    intro table
    split
    · intro cache; exact ⟨rfl,rfl⟩
    · apply marked_tower_refined_source_raw_warm_ENTIRE_map _ weightedTableCoalesce
      apply marked_tower_refined_source_raw_warm_ENTIRE_flatMap
      intro entry
      exact marked_tower_refined_source_raw_warm_ENTIRE_M_item query law depth (size-1-sigma-sing)
        (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))) _ entry

theorem marked_tower_refined_source_raw_warm_ENTIRE_W_group
    (query : MarkedTowerRefinedShapeFullWQuery F G K V) (law : MarkedTowerRefinedSourceRawWarmQueryLaw query)
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerRefinedSourceRawWholeWDividedGroup query size marks em sigma sing j depth) :=
  marked_tower_refined_source_raw_warm_ENTIRE_map _ (fun table => table.map (fun entry => (entry.1,entry.2/(Factorial j : Int))))
    (marked_tower_refined_source_raw_warm_ENTIRE_W_tmp query law size marks em sigma sing j depth)

theorem marked_tower_refined_source_raw_warm_ENTIRE_W_out
    (query : MarkedTowerRefinedShapeFullWQuery F G K V) (law : MarkedTowerRefinedSourceRawWarmQueryLaw query)
    (size marks : Nat) (em : Bool) (depth : Nat) :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerRefinedSourceRawWholeWOut query size marks em depth) := by
  unfold markedTowerRefinedSourceRawWholeWOut
  split
  · split
    · apply marked_tower_refined_source_raw_warm_ENTIRE_map _ weightedTableCoalesce
      apply marked_tower_refined_source_raw_warm_ENTIRE_flatMap
      intro sigma
      apply marked_tower_refined_source_raw_warm_ENTIRE_flatMap
      intro j
      apply marked_tower_refined_source_raw_warm_ENTIRE_flatMap
      intro sing
      exact marked_tower_refined_source_raw_warm_ENTIRE_W_group query law size marks em sigma sing j depth
    · intro cache; exact ⟨rfl,rfl⟩
  · intro cache; exact ⟨rfl,rfl⟩

theorem marked_tower_refined_source_raw_warm_ENTIRE_W_fuel
    (fuel size marks : Nat) (em : Bool) (depth : Nat) :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerRefinedSourceRawWholeWFuel (F:=F) (G:=G) (K:=K) (V:=V) fuel size marks em depth) := by
  induction fuel generalizing size marks em depth with
  | zero => intro cache; exact ⟨rfl,rfl⟩
  | succ fuel ih =>
    intro cache
    unfold markedTowerRefinedSourceRawWholeWFuel
    have lookup : markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth)
        (markedTowerRefinedSourceRawWarmView cache).tt=
        markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt := rfl
    rw [lookup]
    cases found : markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt with
    | some table => exact ⟨rfl,rfl⟩
    | none =>
      have run := marked_tower_refined_source_raw_warm_ENTIRE_W_out
        (markedTowerRefinedSourceRawWholeWFuel fuel) (fun s m e d => ih s m e d) size marks em depth cache
      constructor
      · rw [run.1]
        rfl
      · exact run.2

theorem marked_tower_refined_source_raw_warm_ENTIRE_W_query :
    MarkedTowerRefinedSourceRawWarmQueryLaw (markedTowerRefinedSourceRawWholeW (F:=F) (G:=G) (K:=K) (V:=V)) :=
  fun size marks em depth => marked_tower_refined_source_raw_warm_ENTIRE_W_fuel (size+1) size marks em depth

theorem marked_tower_refined_source_raw_warm_ENTIRE_R_item
    (size proper free : Nat) (factor : Int) (entry : MarkedTowerRefinedROrbitKey×Int) :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerRefinedSourceRawWholeRItem (F:=F) (G:=G) (K:=K) (V:=V) size proper free factor entry) :=
  marked_tower_refined_source_raw_warm_ENTIRE_map _
    (fun table => weightedTableScale entry.2 (weightedTableScale factor
      (weightedTablePushforward (markedTowerRefinedRootDegreeMerge entry.1.2) table)))
    (marked_tower_refined_source_raw_warm_ENTIRE_children markedTowerRefinedSourceRawWholeW
      marked_tower_refined_source_raw_warm_ENTIRE_W_query 0 (entry.1.1.map (fun target => (target,false))) size proper free)

theorem marked_tower_refined_source_raw_warm_ENTIRE_R_numerator
    (m j sigma size proper free factor : Nat) (positive : 0<m) :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerRefinedSourceRawWholeRChildrenNumerator (F:=F) (G:=G) (K:=K) (V:=V)
      m j sigma size proper free factor) := by
  unfold markedTowerRefinedSourceRawWholeRChildrenNumerator
  apply marked_tower_refined_source_raw_warm_ENTIRE_bind (markedTowerRefinedSourceRawRecursiveFullRQuery m j sigma)
    (fun table current => if factor=0 then ([],current) else
      let run := markedTowerLevelStateFlatMap (markedTowerRefinedSourceRawWholeRItem size proper free (factor : Int)) table current
      (weightedTableCoalesce run.1,run.2))
    (marked_tower_refined_source_raw_warm_ENTIRE_R m j sigma positive)
  intro table
  split
  · intro cache; exact ⟨rfl,rfl⟩
  · apply marked_tower_refined_source_raw_warm_ENTIRE_map _ weightedTableCoalesce
    apply marked_tower_refined_source_raw_warm_ENTIRE_flatMap
    intro entry
    exact marked_tower_refined_source_raw_warm_ENTIRE_R_item size proper free (factor : Int) entry

theorem marked_tower_refined_source_raw_warm_ENTIRE_root_group_numerator
    (plain proper sigma j sing : Nat) :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerRootSourceRawWholeRowsGroupNumerator (F:=F) (G:=G) (K:=K) (V:=V)
      plain proper sigma j sing) := by
  unfold markedTowerRootSourceRawWholeRowsGroupNumerator
  split
  · intro cache; exact ⟨rfl,rfl⟩
  · split
    · intro cache; exact ⟨rfl,rfl⟩
    · exact marked_tower_refined_source_raw_warm_ENTIRE_R_numerator _ _ _ _ _ _ _ (by omega)

theorem marked_tower_refined_source_raw_warm_ENTIRE_root_group
    (plain proper sigma j sing : Nat) :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerRootSourceRawWholeRowsDividedGroup (F:=F) (G:=G) (K:=K) (V:=V)
      plain proper sigma j sing) :=
  marked_tower_refined_source_raw_warm_ENTIRE_map _
    (fun table => (weightedTableCoalesce table).map (fun entry => (entry.1,entry.2/(Factorial j : Int))))
    (marked_tower_refined_source_raw_warm_ENTIRE_root_group_numerator plain proper sigma j sing)

theorem marked_tower_refined_source_raw_warm_ENTIRE_root_flat (plain proper : Nat) :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerRootSourceRawWholeRowsFlat (F:=F) (G:=G) (K:=K) (V:=V) plain proper) :=
  marked_tower_refined_source_raw_warm_ENTIRE_map _ (weightedTablePushforward Prod.snd)
    (marked_tower_refined_source_raw_warm_ENTIRE_R _ _ _ (by omega))

theorem marked_tower_refined_source_raw_warm_ENTIRE_root_positive (plain proper : Nat) :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerRootSourceRawWholeRowsPositive (F:=F) (G:=G) (K:=K) (V:=V) plain proper) := by
  unfold markedTowerRootSourceRawWholeRowsPositive
  apply marked_tower_refined_source_raw_warm_ENTIRE_flatMap
  intro row
  exact marked_tower_refined_source_raw_warm_ENTIRE_root_group plain proper row.1 row.2.1 row.2.2

theorem marked_tower_refined_source_raw_warm_ENTIRE_root_miss (plain proper : Nat) :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerRootSourceRawWholeRowsMiss (F:=F) (G:=G) (K:=K) (V:=V) plain proper) := by
  unfold markedTowerRootSourceRawWholeRowsMiss
  exact marked_tower_refined_source_raw_warm_ENTIRE_bind _ _
    (marked_tower_refined_source_raw_warm_ENTIRE_root_flat plain proper)
    (fun flat => marked_tower_refined_source_raw_warm_ENTIRE_map _
      (fun positive => weightedTableCompact (flat++positive))
      (marked_tower_refined_source_raw_warm_ENTIRE_root_positive plain proper))

theorem marked_tower_refined_source_raw_warm_ENTIRE_public_miss (n s : Int) :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerRefinedSourceRawWholePublicDegreeMiss (F:=F) (G:=G) (K:=K) (V:=V) n s) :=
  marked_tower_refined_source_raw_warm_ENTIRE_map _
    (weightedTablePushforward (fun word => word.map Int.ofNat))
    (marked_tower_refined_source_raw_warm_ENTIRE_root_miss (n-s).toNat (s-1).toNat)

theorem marked_tower_refined_source_raw_warm_ENTIRE_disk_load :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerRefinedSourceRawWholeDiskLoad (F:=F) (G:=G) (K:=K) (V:=V)) := by
  intro cache
  unfold markedTowerRefinedSourceRawWholeDiskLoad
  have lookup : markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect () (markedTowerRefinedSourceRawWarmView cache).tt=
      markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect () cache.tt := rfl
  rw [lookup]
  cases markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect () cache.tt <;> exact ⟨rfl,rfl⟩

theorem marked_tower_refined_source_raw_warm_ENTIRE_public (n s : Int) :
    MarkedTowerRefinedSourceRawWarmLaw (markedTowerRefinedSourceRawWholePublicDegreeQuery (F:=F) (G:=G) (K:=K) (V:=V) n s) := by
  intro cache
  unfold markedTowerRefinedSourceRawWholePublicDegreeQuery
  split
  · exact ⟨rfl,rfl⟩
  · have lookup : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) (markedTowerRefinedSourceRawWarmView cache).tt=
        markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt := rfl
    rw [lookup]
    cases markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt with
    | some table => exact ⟨rfl,rfl⟩
    | none =>
      have loaded := marked_tower_refined_source_raw_warm_ENTIRE_disk_load cache
      rw [loaded.1]
      dsimp only
      cases found : markedTowerSourceMemoFind (n,s) (markedTowerRefinedSourceRawWholeDiskLoad cache).1 with
      | some table => dsimp only; exact ⟨rfl,loaded.2⟩
      | none =>
        dsimp only
        have computed := marked_tower_refined_source_raw_warm_ENTIRE_public_miss n s
          (markedTowerRefinedSourceRawWholeDiskLoad cache).2
        constructor
        · rw [computed.1]
          rfl
        · exact computed.2.trans loaded.2


theorem marked_tower_refined_source_raw_warm_ENTIRE_models_filter {A B : Type}
    (correct : A → B → Prop) (rows : List (A×B)) (test : A×B → Bool)
    (valid : MarkedTowerSourceMemoModels correct rows) : MarkedTowerSourceMemoModels correct (rows.filter test) :=
  ⟨valid.1.sublist (List.filter_sublist.map Prod.fst),fun row member => valid.2 row (List.mem_filter.mp member).1⟩

theorem marked_tower_refined_source_raw_warm_ENTIRE_models_tail {A B : Type}
    (correct : A → B → Prop) (row : A×B) (rows : List (A×B))
    (valid : MarkedTowerSourceMemoModels correct (row::rows)) : MarkedTowerSourceMemoModels correct rows :=
  ⟨(List.nodup_cons.mp valid.1).2,fun entry member => valid.2 entry (List.mem_cons_of_mem _ member)⟩

/-- Join disjoint key populations without losing full dictionary
uniqueness or allowing a second copy of any complete key. -/
theorem marked_tower_refined_source_raw_warm_ENTIRE_models_join {A B : Type}
    (correct : A → B → Prop) (test : A → Bool) (rows : List (A×B))
    (yes : MarkedTowerSourceMemoModels correct (rows.filter (fun entry => test entry.1)))
    (no : MarkedTowerSourceMemoModels correct (rows.filter (fun entry => !test entry.1))) :
    MarkedTowerSourceMemoModels correct rows := by
  induction rows with
  | nil => exact ⟨List.nodup_nil,by intro _ member; cases member⟩
  | cons row rows ih =>
    cases bit : test row.1 with
    | false =>
      simp only [List.filter_cons,bit,Bool.false_eq_true,ite_false,Bool.not_false,ite_true] at yes no
      have rest := ih yes (marked_tower_refined_source_raw_warm_ENTIRE_models_tail correct _ _ no)
      refine ⟨List.nodup_cons.mpr ⟨?_,rest.1⟩,?_⟩
      · intro member
        obtain ⟨entry,inside,key⟩ := List.mem_map.mp member
        have same := congrArg test key
        exact (List.nodup_cons.mp no.1).1 (List.mem_map.mpr
          ⟨entry,List.mem_filter.mpr ⟨inside,by rw [same,bit]; rfl⟩,key⟩)
      · intro entry member
        rcases List.mem_cons.mp member with same | inside
        · subst entry; exact no.2 row List.mem_cons_self
        · exact rest.2 entry inside
    | true =>
      simp only [List.filter_cons,bit,ite_true,Bool.not_true,Bool.false_eq_true,ite_false] at yes no
      have rest := ih (marked_tower_refined_source_raw_warm_ENTIRE_models_tail correct _ _ yes) no
      refine ⟨List.nodup_cons.mpr ⟨?_,rest.1⟩,?_⟩
      · intro member
        obtain ⟨entry,inside,key⟩ := List.mem_map.mp member
        have same := congrArg test key
        exact (List.nodup_cons.mp yes.1).1 (List.mem_map.mpr
          ⟨entry,List.mem_filter.mpr ⟨inside,by rw [same,bit]⟩,key⟩)
      · intro entry member
        rcases List.mem_cons.mp member with same | inside
        · subst entry; exact yes.2 row List.mem_cons_self
        · exact rest.2 entry inside

abbrev MarkedTowerRefinedSourceRawSignedFullContext (F G K V : Type) :=
  MarkedTowerRefinedShapeFullContext (Sum MarkedTowerRefinedSourceRawSignedInvalidKey F)
    (Sum (FiniteWeightedTable MarkedTowerRefinedLevelRawKey) G) K V

/-- Cache invariant for actual source states containing R0. The positive
projection occurs ONLY in this logical model; runtime arrays remain
untouched. The actual zero R rows and negative FF keys retain their
source values, uniqueness and complete key fields. -/
def MarkedTowerRefinedSourceRawWarmFullModels
    (cache : MarkedTowerRefinedSourceRawSignedFullContext F G K V) : Prop :=
  MarkedTowerRefinedSourceRawRecursiveFullModels (markedTowerRefinedSourceRawWarmView cache) ∧
    MarkedTowerSourceMemoModels (fun _ table => table=[]) (markedTowerRefinedSourceRawWarmZeroView cache) ∧
    MarkedTowerSourceMemoModels (fun _ table => table=[])
      (markedTowerNamespaceView markedTowerRefinedSourceRawSignedInvalidSelect cache.orbits.ff.dictionary)

theorem marked_tower_refined_source_raw_warm_ENTIRE_signed_orbit_models
    (cache : MarkedTowerRefinedSourceRawSignedFullContext F G K V)
    (valid : MarkedTowerRefinedSourceRawWarmFullModels cache) :
    MarkedTowerRefinedSourceRawSignedOrbitModels cache.orbits := by
  have positiveOld := valid.1.runtime.orbits.2.1
  have positive : MarkedTowerSourceMemoModels MarkedTowerRefinedSourceRawSignedRCorrect
      (markedTowerRefinedSourceRawPositiveRRows cache.orbits.dR) := by
    refine ⟨positiveOld.1,?_⟩
    intro row member
    have nonzero : row.1.1≠0 := of_decide_eq_true (List.mem_filter.mp member).2
    unfold MarkedTowerRefinedSourceRawSignedRCorrect
    rw [ite_eq_right nonzero]
    exact positiveOld.2 row member
  have zero : MarkedTowerSourceMemoModels MarkedTowerRefinedSourceRawSignedRCorrect
      (markedTowerRefinedSourceRawZeroRRows cache.orbits.dR) := by
    refine ⟨valid.2.1.1,?_⟩
    intro row member
    have isZero : row.1.1=0 := of_decide_eq_true (List.mem_filter.mp member).2
    unfold MarkedTowerRefinedSourceRawSignedRCorrect
    rw [ite_eq_left isZero]
    exact valid.2.1.2 row member
  have complement : cache.orbits.dR.filter (fun entry => !decide (entry.1.1≠0))=
      markedTowerRefinedSourceRawZeroRRows cache.orbits.dR := by
    apply List.filter_congr
    intro entry _
    by_cases zero : entry.1.1=0 <;> simp [zero]
  have combined := marked_tower_refined_source_raw_warm_ENTIRE_models_join MarkedTowerRefinedSourceRawSignedRCorrect
    (fun key => decide (key.1≠0)) cache.orbits.dR positive (by rw [complement]; exact zero)
  exact ⟨combined,valid.1.2,valid.2.2⟩

theorem marked_tower_refined_source_raw_warm_ENTIRE_cold_models (F G K V : Type) :
    MarkedTowerRefinedSourceRawWarmFullModels
      (markedTowerRefinedShapeFullColdContext (Sum MarkedTowerRefinedSourceRawSignedInvalidKey F)
        (Sum (FiniteWeightedTable MarkedTowerRefinedLevelRawKey) G) K V) :=
  ⟨marked_tower_refined_source_raw_recursive_full_ENTIRE_cold_models _ _ _ _,
    marked_tower_source_memo_ENTIRE_empty _,marked_tower_source_memo_ENTIRE_empty _⟩

theorem marked_tower_refined_source_raw_warm_ENTIRE_models_after_run {A : Type}
    (run : MarkedTowerRefinedSourceRawSignedFullContext F G K V → A×MarkedTowerRefinedSourceRawSignedFullContext F G K V)
    (law : MarkedTowerRefinedSourceRawWarmLaw run)
    (cache : MarkedTowerRefinedSourceRawSignedFullContext F G K V) (valid : MarkedTowerRefinedSourceRawWarmFullModels cache)
    (reference : MarkedTowerRefinedSourceRawRecursiveFullModels (run (markedTowerRefinedSourceRawWarmView cache)).2)
    (foreign : markedTowerRefinedShapeFFForeignView (run cache).2.orbits.ff=markedTowerRefinedShapeFFForeignView cache.orbits.ff) :
    MarkedTowerRefinedSourceRawWarmFullModels (run cache).2 := by
  have sim := law cache
  refine ⟨?_,?_,?_⟩
  · have states := congrArg Prod.snd sim.1
    dsimp only at states
    rw [←states]
    exact reference
  · change MarkedTowerSourceMemoModels _ (markedTowerRefinedSourceRawWarmZeroView (run cache).2)
    rw [sim.2]
    exact valid.2.1
  · rw [marked_tower_refined_source_raw_signed_ENTIRE_negative_projection]
    change MarkedTowerSourceMemoModels _
      ((markedTowerRefinedShapeFFForeignView (run cache).2.orbits.ff).filterMap markedTowerRefinedSourceRawSignedInvalidRead)
    rw [foreign]
    change MarkedTowerSourceMemoModels _
      ((markedTowerNamespaceView markedTowerRefinedShapeFFForeignSelect cache.orbits.ff.dictionary).filterMap
        markedTowerRefinedSourceRawSignedInvalidRead)
    rw [←marked_tower_refined_source_raw_signed_ENTIRE_negative_projection]
    exact valid.2.2

/-- ENTIRE original public graph/full-word census on actual source
states containing R0, with complete model and independent FF/TT rows
preserved on the SAME run. No zero entry is removed at execution time. -/
theorem marked_tower_refined_source_raw_warm_ENTIRE_public_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerRefinedSourceRawSignedFullContext F G K V)
    (valid : MarkedTowerRefinedSourceRawWarmFullModels cache) (consume : List Int → Int) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedSourceRawWholePublicDegreeQuery vertices.elements.length (proper+1) cache
    ∃ table,run.1=.ok table ∧ (table.map Prod.fst).Nodup ∧ weightedTableObservation table consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume ((markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat))).sum ∧
      MarkedTowerRefinedSourceRawWarmFullModels run.2 ∧
      markedTowerRefinedShapeFFForeignView run.2.orbits.ff=markedTowerRefinedShapeFFForeignView cache.orbits.ff ∧
      markedTowerNamespaceView markedTowerRefinedFullTTForeignSelect run.2.tt=
        markedTowerNamespaceView markedTowerRefinedFullTTForeignSelect cache.tt := by
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  have simulation := marked_tower_refined_source_raw_warm_ENTIRE_public (vertices.elements.length : Int) (proper+1) cache
  obtain ⟨table,result,unique,counted,models⟩ := marked_tower_refined_source_raw_whole_public_degree_ENTIRE_original_graph_census
    vertices header marks positive (markedTowerRefinedSourceRawWarmView cache) valid.1 consume
  have value := congrArg Prod.fst simulation.1
  dsimp only at value
  have retained := marked_tower_refined_source_raw_whole_ENTIRE_public_ALL_independent_rows
    (vertices.elements.length : Int) (proper+1) cache
  exact ⟨table,value.symm.trans result,unique,counted,
    marked_tower_refined_source_raw_warm_ENTIRE_models_after_run _
      (marked_tower_refined_source_raw_warm_ENTIRE_public _ _) cache valid models retained.1,retained⟩


theorem marked_tower_refined_source_raw_warm_ENTIRE_positive_store_zero
    (j sig : Nat) (table : FiniteWeightedTable MarkedTowerRefinedROrbitKey)
    (rows : List (MarkedTowerRefinedOrbitQueryKey×FiniteWeightedTable MarkedTowerRefinedROrbitKey)) :
    markedTowerRefinedSourceRawPositiveRRows (markedTowerSourceMemoStore (0,j,sig) table rows)=
      markedTowerRefinedSourceRawPositiveRRows rows := by
  unfold markedTowerRefinedSourceRawPositiveRRows markedTowerSourceMemoStore
  simp only [List.filter_cons,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,List.filter_filter]
  apply List.filter_congr
  intro entry _
  by_cases zero : entry.1.1=0
  · simp [zero]
  · have different : entry.1≠(0,j,sig) := fun same => zero (congrArg Prod.fst same)
    simp [zero,different]

theorem marked_tower_refined_source_raw_warm_ENTIRE_signed_R0_positive_rows
    (j sig : Nat) (cache : MarkedTowerRefinedSourceRawSignedOrbitContext F G) :
    markedTowerRefinedSourceRawPositiveRRows (markedTowerRefinedSourceRawSignedROrbitCached 0 j sig cache).2.dR=
      markedTowerRefinedSourceRawPositiveRRows cache.dR := by
  rw [markedTowerRefinedSourceRawSignedROrbitCached]
  cases found : markedTowerSourceMemoFind (0,j,sig) cache.dR with
  | some table => rfl
  | none => exact marked_tower_refined_source_raw_warm_ENTIRE_positive_store_zero j sig _ _

theorem marked_tower_refined_source_raw_warm_ENTIRE_zero_models_from_signed
    (rows : List (MarkedTowerRefinedOrbitQueryKey×FiniteWeightedTable MarkedTowerRefinedROrbitKey))
    (valid : MarkedTowerSourceMemoModels MarkedTowerRefinedSourceRawSignedRCorrect rows) :
    MarkedTowerSourceMemoModels (fun _ table => table=[]) (markedTowerRefinedSourceRawZeroRRows rows) := by
  have filtered := marked_tower_refined_source_raw_warm_ENTIRE_models_filter _ rows (fun entry => decide (entry.1.1=0)) valid
  refine ⟨filtered.1,?_⟩
  intro row member
  have zero : row.1.1=0 := of_decide_eq_true (List.mem_filter.mp member).2
  have source := filtered.2 row member
  simpa only [MarkedTowerRefinedSourceRawSignedRCorrect,ite_eq_left zero] using source

/-- Actual R0 call in the full context; only the real R/FF stores run. -/
noncomputable def markedTowerRefinedSourceRawWarmR0Query
    (j sig : Nat) (cache : MarkedTowerRefinedSourceRawSignedFullContext F G K V) :
    FiniteWeightedTable MarkedTowerRefinedROrbitKey×MarkedTowerRefinedSourceRawSignedFullContext F G K V :=
  let run := markedTowerRefinedSourceRawSignedROrbitCached 0 j sig cache.orbits
  (run.1,{cache with orbits:=run.2})

/-- The corrected source R0 call preserves the WHOLE admissible warm
state, including all preexisting positive R data and cached graph words. -/
theorem marked_tower_refined_source_raw_warm_ENTIRE_R0_models
    (j sig : Nat) (cache : MarkedTowerRefinedSourceRawSignedFullContext F G K V)
    (valid : MarkedTowerRefinedSourceRawWarmFullModels cache) :
    let run := markedTowerRefinedSourceRawWarmR0Query j sig cache
    run.1=[] ∧ MarkedTowerRefinedSourceRawWarmFullModels run.2 ∧ run.2.tt=cache.tt := by
  have signed := marked_tower_refined_source_raw_warm_ENTIRE_signed_orbit_models cache valid
  have called := marked_tower_refined_source_raw_signed_ENTIRE_R_execution 0 j sig cache.orbits signed
  have empty := marked_tower_refined_source_raw_signed_ENTIRE_R0 j sig cache.orbits signed
  have previous := valid.1.1
  have positive := marked_tower_refined_source_raw_warm_ENTIRE_signed_R0_positive_rows j sig cache.orbits
  have raw := called.2.1.2.1
  refine ⟨empty,⟨⟨?_,raw⟩,?_,called.2.1.2.2⟩,rfl⟩
  · refine ⟨⟨⟨?_,?_,raw.1.1⟩,previous.runtime.lift,previous.runtime.w,
      previous.runtime.options,previous.runtime.children⟩,previous.closed,previous.disk,raw.1.2⟩
    · change MarkedTowerSourceMemoModels MarkedTowerRefinedMOrbitTableCorrect
        (markedTowerRefinedSourceRawSignedROrbitCached 0 j sig cache.orbits).2.dM
      rw [called.2.2]
      exact previous.runtime.orbits.1
    · change MarkedTowerSourceMemoModels MarkedTowerRefinedROrbitTableCorrect
        (markedTowerRefinedSourceRawPositiveRRows (markedTowerRefinedSourceRawSignedROrbitCached 0 j sig cache.orbits).2.dR)
      rw [positive]
      exact previous.runtime.orbits.2.1
  · exact marked_tower_refined_source_raw_warm_ENTIRE_zero_models_from_signed _ called.2.1.1

theorem marked_tower_refined_source_raw_warm_ENTIRE_public_original_output_fiber
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerRefinedSourceRawSignedFullContext F G K V)
    (valid : MarkedTowerRefinedSourceRawWarmFullModels cache) (wanted : List Int) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedSourceRawWholePublicDegreeQuery vertices.elements.length (proper+1) cache
    ∃ table,run.1=.ok table ∧ weightedTableLookup table wanted=
      (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
        (fun graph => (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat=wanted)⟩ : Int) ∧
      MarkedTowerRefinedSourceRawWarmFullModels run.2 := by
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  have simulation := marked_tower_refined_source_raw_warm_ENTIRE_public (vertices.elements.length : Int) (proper+1) cache
  obtain ⟨table,result,counted,models⟩ := marked_tower_refined_source_raw_whole_public_degree_ENTIRE_original_output_fiber
    vertices header marks positive (markedTowerRefinedSourceRawWarmView cache) valid.1 wanted
  have value := congrArg Prod.fst simulation.1
  dsimp only at value
  have foreign := (marked_tower_refined_source_raw_whole_ENTIRE_public_ALL_independent_rows
    (vertices.elements.length : Int) (proper+1) cache).1
  exact ⟨table,value.symm.trans result,counted,
    marked_tower_refined_source_raw_warm_ENTIRE_models_after_run _
      (marked_tower_refined_source_raw_warm_ENTIRE_public _ _) cache valid models foreign⟩

/-- No supplied cache oracle: first execute genuine R0 in the cold full
state, then the ENTIRE original public graph census on its actual output
state, retaining both corrected signed caches and all native graph data. -/
theorem marked_tower_refined_source_raw_warm_ENTIRE_cold_R0_then_public_original_graph_census
    {C : Type} (F G K V : Type) (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (j sig : Nat) (consume : List Int → Int) :
    let initial := markedTowerRefinedShapeFullColdContext (Sum MarkedTowerRefinedSourceRawSignedInvalidKey F)
      (Sum (FiniteWeightedTable MarkedTowerRefinedLevelRawKey) G) K V
    let warmed := markedTowerRefinedSourceRawWarmR0Query j sig initial
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedSourceRawWholePublicDegreeQuery vertices.elements.length (proper+1) warmed.2
    warmed.1=[] ∧ ∃ table,run.1=.ok table ∧ (table.map Prod.fst).Nodup ∧ weightedTableObservation table consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume ((markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat))).sum ∧
      MarkedTowerRefinedSourceRawWarmFullModels run.2 ∧
      markedTowerRefinedShapeFFForeignView run.2.orbits.ff=markedTowerRefinedShapeFFForeignView warmed.2.orbits.ff ∧
      markedTowerNamespaceView markedTowerRefinedFullTTForeignSelect run.2.tt=
        markedTowerNamespaceView markedTowerRefinedFullTTForeignSelect warmed.2.tt := by
  have warm := marked_tower_refined_source_raw_warm_ENTIRE_R0_models j sig _
    (marked_tower_refined_source_raw_warm_ENTIRE_cold_models F G K V)
  exact ⟨warm.1,marked_tower_refined_source_raw_warm_ENTIRE_public_original_graph_census vertices header marks positive _ warm.2.1 consume⟩


theorem marked_tower_refined_source_raw_warm_ENTIRE_public_valid_execution
    (n s : Int) (guard : ¬(s-1<1 ∨ n<s))
    (cache : MarkedTowerRefinedSourceRawSignedFullContext F G K V) (valid : MarkedTowerRefinedSourceRawWarmFullModels cache) :
    let run := markedTowerRefinedSourceRawWholePublicDegreeQuery n s cache
    ∃ table,run.1=.ok table ∧ MarkedTowerRefinedPublicDegreeTableCorrect (n,s) table ∧
      MarkedTowerRefinedSourceRawWarmFullModels run.2 ∧
      markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) run.2.tt=some table := by
  have simulation := marked_tower_refined_source_raw_warm_ENTIRE_public n s cache
  obtain ⟨table,result,correct,models,stored⟩ := marked_tower_refined_source_raw_whole_public_degree_ENTIRE_valid_execution
    n s guard (markedTowerRefinedSourceRawWarmView cache) valid.1
  have value := congrArg Prod.fst simulation.1
  have states := congrArg Prod.snd simulation.1
  dsimp only at value states
  have foreign := (marked_tower_refined_source_raw_whole_ENTIRE_public_ALL_independent_rows n s cache).1
  refine ⟨table,value.symm.trans result,correct,
    marked_tower_refined_source_raw_warm_ENTIRE_models_after_run _
      (marked_tower_refined_source_raw_warm_ENTIRE_public n s) cache valid models foreign,?_⟩
  rw [states] at stored
  exact stored

theorem marked_tower_refined_source_raw_warm_ENTIRE_zero_find
    (j sig : Nat) (rows : List (MarkedTowerRefinedOrbitQueryKey×FiniteWeightedTable MarkedTowerRefinedROrbitKey)) :
    markedTowerSourceMemoFind (0,j,sig) (markedTowerRefinedSourceRawZeroRRows rows)=markedTowerSourceMemoFind (0,j,sig) rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    by_cases zero : row.1.1=0
    · simp only [markedTowerRefinedSourceRawZeroRRows,List.filter_cons,zero,decide_true,ite_true,markedTowerSourceMemoFind]
      split
      · rfl
      · exact ih
    · have different : row.1≠(0,j,sig) := fun same => zero (congrArg Prod.fst same)
      simp [markedTowerRefinedSourceRawZeroRRows,markedTowerSourceMemoFind,zero,different] at ih ⊢
      exact ih

theorem marked_tower_refined_source_raw_warm_ENTIRE_public_zero_key_retained
    (n s : Int) (j sig : Nat) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerSourceMemoFind (0,j,sig) (markedTowerRefinedSourceRawWholePublicDegreeQuery n s cache).2.orbits.dR=
      markedTowerSourceMemoFind (0,j,sig) cache.orbits.dR := by
  rw [←marked_tower_refined_source_raw_warm_ENTIRE_zero_find]
  change markedTowerSourceMemoFind (0,j,sig)
      (markedTowerRefinedSourceRawWarmZeroView (markedTowerRefinedSourceRawWholePublicDegreeQuery n s cache).2)=_
  rw [(marked_tower_refined_source_raw_warm_ENTIRE_public n s cache).2]
  exact marked_tower_refined_source_raw_warm_ENTIRE_zero_find j sig cache.orbits.dR

theorem marked_tower_refined_source_raw_warm_ENTIRE_public_negative_FF_view
    (n s : Int) (cache : MarkedTowerRefinedSourceRawSignedFullContext F G K V) :
    markedTowerNamespaceView markedTowerRefinedSourceRawSignedInvalidSelect
      (markedTowerRefinedSourceRawWholePublicDegreeQuery n s cache).2.orbits.ff.dictionary=
      markedTowerNamespaceView markedTowerRefinedSourceRawSignedInvalidSelect cache.orbits.ff.dictionary := by
  rw [marked_tower_refined_source_raw_signed_ENTIRE_negative_projection,marked_tower_refined_source_raw_signed_ENTIRE_negative_projection]
  change (markedTowerRefinedShapeFFForeignView (markedTowerRefinedSourceRawWholePublicDegreeQuery n s cache).2.orbits.ff).filterMap
      markedTowerRefinedSourceRawSignedInvalidRead=
    (markedTowerRefinedShapeFFForeignView cache.orbits.ff).filterMap markedTowerRefinedSourceRawSignedInvalidRead
  rw [(marked_tower_refined_source_raw_whole_ENTIRE_public_ALL_independent_rows n s cache).1]

theorem marked_tower_refined_source_raw_warm_ENTIRE_public_negative_key_retained
    (n s : Int) (key : MarkedTowerRefinedSourceRawSignedInvalidKey)
    (cache : MarkedTowerRefinedSourceRawSignedFullContext F G K V) :
    markedTowerRefinedSourceRawSignedLevelFind key.val (markedTowerRefinedSourceRawWholePublicDegreeQuery n s cache).2.orbits.ff=
      markedTowerRefinedSourceRawSignedLevelFind key.val cache.orbits.ff := by
  simp only [markedTowerRefinedSourceRawSignedLevelFind,dite_eq_right key.property]
  rw [marked_tower_namespace_ENTIRE_lookup,marked_tower_namespace_ENTIRE_lookup,
    marked_tower_refined_source_raw_warm_ENTIRE_public_negative_FF_view]

/-- Both source boundary cache keys remain readable after EVERY whole
public route, including the full computed path. Exact original graph
counts and warm models apply to this same state above. -/
theorem marked_tower_refined_source_raw_warm_ENTIRE_cold_R0_then_public_actual_keys
    (F G K V : Type) (j sig : Nat) (n s : Int) :
    let initial := markedTowerRefinedShapeFullColdContext (Sum MarkedTowerRefinedSourceRawSignedInvalidKey F)
      (Sum (FiniteWeightedTable MarkedTowerRefinedLevelRawKey) G) K V
    let warmed := markedTowerRefinedSourceRawWarmR0Query j sig initial
    let run := markedTowerRefinedSourceRawWholePublicDegreeQuery n s warmed.2
    warmed.1=[] ∧ markedTowerSourceMemoFind (0,j,sig) run.2.orbits.dR=some [] ∧
      markedTowerRefinedSourceRawSignedLevelFind (-1,(sig : Int),(j : Int),false) run.2.orbits.ff=some [] := by
  let initial := markedTowerRefinedShapeFullColdContext (Sum MarkedTowerRefinedSourceRawSignedInvalidKey F)
    (Sum (FiniteWeightedTable MarkedTowerRefinedLevelRawKey) G) K V
  let warmed := markedTowerRefinedSourceRawWarmR0Query j sig initial
  have keys := marked_tower_refined_source_raw_signed_ENTIRE_cold_R0_actual_keys F G j sig
  refine ⟨keys.1,?_,?_⟩
  · rw [marked_tower_refined_source_raw_warm_ENTIRE_public_zero_key_retained]
    exact keys.2.1
  · have negative : ¬MarkedTowerRefinedSourceRawSignedNonnegative (-1,(sig : Int),(j : Int),false) := by
      unfold MarkedTowerRefinedSourceRawSignedNonnegative
      dsimp only
      omega
    exact (marked_tower_refined_source_raw_warm_ENTIRE_public_negative_key_retained n s
      ⟨(-1,(sig : Int),(j : Int),false),negative⟩ warmed.2).trans keys.2.2

end ReducibleFlow.Formal

-- FR612: literal lower helper LRUs through the ENTIRE raw recursive DP and original graph census.
set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- An actual unbounded helper LRU. Its invariant is erased proof data;
lookup returns the stored value and only a miss evaluates the helper. -/
structure MarkedTowerRefinedSourceLowerLRU (K A : Type) (answer : K → A) where
  rows : List (K×A)
  models : MarkedTowerSourceMemoModels (fun key value => value=answer key) rows

noncomputable def markedTowerRefinedSourceLowerQuery {K A : Type} {answer : K → A}
    (key : K) (cache : MarkedTowerRefinedSourceLowerLRU K A answer) :
    A×MarkedTowerRefinedSourceLowerLRU K A answer :=
  match markedTowerSourceMemoFind key cache.rows with
  | some value => (value,cache)
  | none =>
    let value := answer key
    (value,⟨markedTowerSourceMemoStore key value cache.rows,
      marked_tower_source_memo_ENTIRE_store _ _ _ _ cache.models rfl⟩)

theorem marked_tower_refined_source_lower_ENTIRE_query {K A : Type} {answer : K → A}
    (key : K) (cache : MarkedTowerRefinedSourceLowerLRU K A answer) :
    (markedTowerRefinedSourceLowerQuery key cache).1=answer key := by
  unfold markedTowerRefinedSourceLowerQuery
  cases found : markedTowerSourceMemoFind key cache.rows with
  | none => rfl
  | some value => exact marked_tower_source_memo_ENTIRE_find _ _ _ cache.models _ found

def markedTowerRefinedSourceLowerCold (K A : Type) (answer : K → A) :
    MarkedTowerRefinedSourceLowerLRU K A answer := ⟨[],marked_tower_source_memo_ENTIRE_empty _⟩

def markedTowerRefinedSourceLowerCompositionAnswer (key : Nat×Nat) : List (List Nat) :=
  numericWeakCompositions key.2 key.1

def markedTowerRefinedSourceLowerMultinomialAnswer (key : Nat×List Nat) : Nat :=
  numericSequentialMultinomial key.1 key.2

def markedTowerRefinedSourceLowerConeAnswer (key : Nat×Nat×Nat) : FiniteWeightedTable LayerConePickerKey :=
  markedTowerRefinedSourceConeRegimes key.1 key.2.1 key.2.2

/-- Three independent global helper LRUs used INSIDE _cls/_expand.
The other shape/mask helpers are separate future obligations. -/
structure MarkedTowerRefinedSourceLowerStock where
  compositions : MarkedTowerRefinedSourceLowerLRU (Nat×Nat) (List (List Nat)) markedTowerRefinedSourceLowerCompositionAnswer
  multinomials : MarkedTowerRefinedSourceLowerLRU (Nat×List Nat) Nat markedTowerRefinedSourceLowerMultinomialAnswer
  cones : MarkedTowerRefinedSourceLowerLRU (Nat×Nat×Nat) (FiniteWeightedTable LayerConePickerKey) markedTowerRefinedSourceLowerConeAnswer

def markedTowerRefinedSourceLowerStockCold : MarkedTowerRefinedSourceLowerStock :=
  ⟨markedTowerRefinedSourceLowerCold _ _ _,markedTowerRefinedSourceLowerCold _ _ _,markedTowerRefinedSourceLowerCold _ _ _⟩

noncomputable def markedTowerRefinedSourceLowerCompositions (total arity : Nat) (stock : MarkedTowerRefinedSourceLowerStock) :
    List (List Nat)×MarkedTowerRefinedSourceLowerStock :=
  let run := markedTowerRefinedSourceLowerQuery (total,arity) stock.compositions
  (run.1,{stock with compositions:=run.2})

noncomputable def markedTowerRefinedSourceLowerMultinomial (total : Nat) (parts : List Nat) (stock : MarkedTowerRefinedSourceLowerStock) :
    Nat×MarkedTowerRefinedSourceLowerStock :=
  let run := markedTowerRefinedSourceLowerQuery (total,parts) stock.multinomials
  (run.1,{stock with multinomials:=run.2})

noncomputable def markedTowerRefinedSourceLowerCones (plain single late : Nat) (stock : MarkedTowerRefinedSourceLowerStock) :
    FiniteWeightedTable LayerConePickerKey×MarkedTowerRefinedSourceLowerStock :=
  let run := markedTowerRefinedSourceLowerQuery (plain,single,late) stock.cones
  (run.1,{stock with cones:=run.2})

theorem marked_tower_refined_source_lower_ENTIRE_compositions (total arity : Nat) (stock : MarkedTowerRefinedSourceLowerStock) :
    (markedTowerRefinedSourceLowerCompositions total arity stock).1=numericWeakCompositions arity total :=
  marked_tower_refined_source_lower_ENTIRE_query _ _

theorem marked_tower_refined_source_lower_ENTIRE_multinomial (total : Nat) (parts : List Nat) (stock : MarkedTowerRefinedSourceLowerStock) :
    (markedTowerRefinedSourceLowerMultinomial total parts stock).1=numericSequentialMultinomial total parts :=
  marked_tower_refined_source_lower_ENTIRE_query _ _

theorem marked_tower_refined_source_lower_ENTIRE_cones (plain single late : Nat) (stock : MarkedTowerRefinedSourceLowerStock) :
    (markedTowerRefinedSourceLowerCones plain single late stock).1=markedTowerRefinedSourceConeRegimes plain single late :=
  marked_tower_refined_source_lower_ENTIRE_query _ _

noncomputable def markedTowerRefinedSourceLowerMap {A B : Type} (run : A → MarkedTowerRefinedSourceLowerStock → B×MarkedTowerRefinedSourceLowerStock) :
    List A → MarkedTowerRefinedSourceLowerStock → List B×MarkedTowerRefinedSourceLowerStock
  | [],stock => ([],stock)
  | item::items,stock =>
    let first := run item stock
    let rest := markedTowerRefinedSourceLowerMap run items first.2
    (first.1::rest.1,rest.2)

theorem marked_tower_refined_source_lower_ENTIRE_map {A B : Type}
    (run : A → MarkedTowerRefinedSourceLowerStock → B×MarkedTowerRefinedSourceLowerStock) (answer : A → B)
    (correct : ∀ item stock,(run item stock).1=answer item) (items : List A) (stock : MarkedTowerRefinedSourceLowerStock) :
    (markedTowerRefinedSourceLowerMap run items stock).1=items.map answer := by
  induction items generalizing stock with
  | nil => rfl
  | cons item items ih =>
    simp only [markedTowerRefinedSourceLowerMap,List.map_cons,correct,ih]

def markedTowerRefinedSourceLowerRows {I : Type} (total : Nat) (classes : FiniteListing I)
    (rows : List (List Nat)) (same : rows=numericWeakCompositions classes.elements.length total) :
    List (NumericCompositionRow total classes) :=
  rows.attach.map (fun row => ⟨row.val,same ▸ row.property⟩)

theorem marked_tower_refined_source_lower_ENTIRE_rows {I : Type} (total : Nat) (classes : FiniteListing I)
    (rows : List (List Nat)) (same : rows=numericWeakCompositions classes.elements.length total) :
    markedTowerRefinedSourceLowerRows total classes rows same=(numericCompositionRowListing total classes).elements := by
  cases same
  change (numericWeakCompositions classes.elements.length total).attach.map (fun row => row)=_
  exact List.map_id _

noncomputable def markedTowerRefinedSourceLowerOneClassRow (oldDegree total targets : Nat) (oldShot eligible : Bool)
    (parts : NumericCompositionRow total (markedTowerRefinedSourceDegreeCells targets oldShot eligible))
    (stock : MarkedTowerRefinedSourceLowerStock) :
    (LayerRefinedProductionClassKey×Int)×MarkedTowerRefinedSourceLowerStock :=
  let weight := markedTowerRefinedSourceLowerMultinomial total parts.val stock
  let row := markedTowerRefinedSourceClassRowLoop oldDegree
    ((markedTowerRefinedSourceDegreeCells targets oldShot eligible).elements.zip parts.val) ⟨weight.1,0,[]⟩
  (((row.classes,row.shots),(row.weight : Int)),weight.2)

noncomputable def markedTowerRefinedSourceLowerOneClass (oldDegree total targets : Nat) (oldShot eligible : Bool)
    (stock : MarkedTowerRefinedSourceLowerStock) :
    FiniteWeightedTable LayerRefinedProductionClassKey×MarkedTowerRefinedSourceLowerStock :=
  let comps := markedTowerRefinedSourceLowerCompositions total (markedTowerRefinedSourceDegreeCells targets oldShot eligible).elements.length stock
  let rows := markedTowerRefinedSourceLowerRows total (markedTowerRefinedSourceDegreeCells targets oldShot eligible) comps.1
    (marked_tower_refined_source_lower_ENTIRE_compositions _ _ stock)
  markedTowerRefinedSourceLowerMap (markedTowerRefinedSourceLowerOneClassRow oldDegree total targets oldShot eligible) rows comps.2

theorem marked_tower_refined_source_lower_ENTIRE_one_class (oldDegree total targets : Nat) (oldShot eligible : Bool)
    (stock : MarkedTowerRefinedSourceLowerStock) :
    (markedTowerRefinedSourceLowerOneClass oldDegree total targets oldShot eligible stock).1=
      markedTowerRefinedSourceLiteralOneClass oldDegree total targets oldShot eligible := by
  let answer := fun parts : NumericCompositionRow total (markedTowerRefinedSourceDegreeCells targets oldShot eligible) =>
    let row := markedTowerRefinedSourceClassRowLoop oldDegree
      ((markedTowerRefinedSourceDegreeCells targets oldShot eligible).elements.zip parts.val)
      ⟨numericSequentialMultinomial total parts.val,0,[]⟩
    ((row.classes,row.shots),(row.weight : Int))
  have correct : ∀ parts cache,(markedTowerRefinedSourceLowerOneClassRow oldDegree total targets oldShot eligible parts cache).1=answer parts := by
    intro parts cache
    dsimp only [markedTowerRefinedSourceLowerOneClassRow,answer]
    rw [marked_tower_refined_source_lower_ENTIRE_multinomial]
  unfold markedTowerRefinedSourceLowerOneClass
  rw [marked_tower_refined_source_lower_ENTIRE_map _ answer correct,marked_tower_refined_source_lower_ENTIRE_rows]
  rfl


noncomputable def markedTowerRefinedSourceLowerClsLoop (targets : Nat) (eligible : Bool) :
    LayerRefinedProductionClasses → FiniteWeightedTable LayerRefinedProductionClassKey →
      MarkedTowerRefinedSourceLowerStock → FiniteWeightedTable LayerRefinedProductionClassKey×MarkedTowerRefinedSourceLowerStock
  | [],outs,stock => (outs,stock)
  | entry::entries,outs,stock =>
    let current := markedTowerRefinedSourceLowerOneClass entry.1.1 entry.2 targets entry.1.2 eligible stock
    let next := weightedTableBind current.1
      (fun item => weightedTablePushforward (fun previous => layerRefinedProductionJoinClassKeys previous item) outs)
    markedTowerRefinedSourceLowerClsLoop targets eligible entries next current.2

theorem marked_tower_refined_source_lower_ENTIRE_cls_loop (targets : Nat) (eligible : Bool)
    (classes : LayerRefinedProductionClasses) (outs : FiniteWeightedTable LayerRefinedProductionClassKey)
    (stock : MarkedTowerRefinedSourceLowerStock) :
    (markedTowerRefinedSourceLowerClsLoop targets eligible classes outs stock).1=markedTowerRefinedSourceClsLoop targets eligible classes outs := by
  induction classes generalizing outs stock with
  | nil => rfl
  | cons entry entries ih =>
    simp only [markedTowerRefinedSourceLowerClsLoop,ih,marked_tower_refined_source_lower_ENTIRE_one_class,
      markedTowerRefinedSourceClsLoop,markedTowerRefinedSourceClsStep]

structure MarkedTowerRefinedSourceLowerEngine where
  engine : MarkedTowerRefinedSourceClassEngineCache
  lower : MarkedTowerRefinedSourceLowerStock

/-- A helper hit skips EVERY lower call; a miss executes the actual
class/composition/multinomial loops before storing the helper answer. -/
noncomputable def markedTowerRefinedSourceLowerClsCached (key : MarkedTowerRefinedSourceClsCacheKey)
    (cache : MarkedTowerRefinedSourceLowerEngine) :
    FiniteWeightedTable LayerRefinedProductionClassKey×MarkedTowerRefinedSourceLowerEngine :=
  match markedTowerSourceMemoFind key cache.engine.clsMemo with
  | some table => (table,cache)
  | none =>
    let run := markedTowerRefinedSourceLowerClsLoop key.2.1 key.2.2 key.1 [(([],0),1)] cache.lower
    (run.1,⟨{cache.engine with clsMemo:=markedTowerSourceMemoStore key run.1 cache.engine.clsMemo},run.2⟩)

theorem marked_tower_refined_source_lower_ENTIRE_cls_cached (key : MarkedTowerRefinedSourceClsCacheKey)
    (cache : MarkedTowerRefinedSourceLowerEngine) :
    let run := markedTowerRefinedSourceLowerClsCached key cache
    (run.1,run.2.engine)=markedTowerRefinedSourceClsCached key cache.engine := by
  unfold markedTowerRefinedSourceLowerClsCached markedTowerRefinedSourceClsCached
  cases found : markedTowerSourceMemoFind key cache.engine.clsMemo with
  | some table => rfl
  | none =>
    dsimp only
    rw [marked_tower_refined_source_lower_ENTIRE_cls_loop]
    rfl

/-- Hoisted comparison program. The literal repeated source-query
schedule below is proved equal in the ENTIRE lower state. -/
noncomputable def markedTowerRefinedSourceLowerBothCached (key : MarkedTowerRefinedSourceBothCacheKey)
    (cache : MarkedTowerRefinedSourceLowerEngine) :
    FiniteWeightedTable LayerRefinedProductionClassKey×MarkedTowerRefinedSourceLowerEngine :=
  match markedTowerSourceMemoFind key cache.engine.pairMemo with
  | some table => (table,cache)
  | none =>
    let previous := markedTowerRefinedSourceLowerClsCached (key.1,key.2.2.1,key.2.2.2.2.1) cache
    let older := markedTowerRefinedSourceLowerClsCached (key.2.1,key.2.2.1+key.2.2.2.1,key.2.2.2.2.2) previous.2
    let rows := weightedTableBind previous.1 (fun first =>
      weightedTablePushforward (fun second =>
        (markedTowerRefinedSourceSortClasses (markedTowerRefinedSourceClassMerge (first.1++second.1)),first.2+second.2)) older.1)
    let table := weightedTableRemoveZeros (markedTowerSourceOrderedCellLoop 1 rows [])
    (table,{older.2 with engine:={older.2.engine with pairMemo:=markedTowerSourceMemoStore key table older.2.engine.pairMemo}})

theorem marked_tower_refined_source_lower_ENTIRE_both_cached (key : MarkedTowerRefinedSourceBothCacheKey)
    (cache : MarkedTowerRefinedSourceLowerEngine) :
    let run := markedTowerRefinedSourceLowerBothCached key cache
    (run.1,run.2.engine)=markedTowerRefinedSourceBothCached key cache.engine := by
  unfold markedTowerRefinedSourceLowerBothCached markedTowerRefinedSourceBothCached
  cases found : markedTowerSourceMemoFind key cache.engine.pairMemo with
  | some table => rfl
  | none =>
    have previous := marked_tower_refined_source_lower_ENTIRE_cls_cached (key.1,key.2.2.1,key.2.2.2.2.1) cache
    have older := marked_tower_refined_source_lower_ENTIRE_cls_cached (key.2.1,key.2.2.1+key.2.2.2.1,key.2.2.2.2.2)
      (markedTowerRefinedSourceLowerClsCached (key.1,key.2.2.1,key.2.2.2.2.1) cache).2
    dsimp only at previous older ⊢
    have pv := congrArg Prod.fst previous
    have ps := congrArg Prod.snd previous
    have ov := congrArg Prod.fst older
    have os := congrArg Prod.snd older
    dsimp only at pv ps ov os
    rw [pv,ov,os,ps]


theorem marked_tower_refined_source_lower_ENTIRE_one_class_has_row (oldDegree total targets : Nat) (oldShot eligible : Bool) :
    ∃ row,row∈markedTowerRefinedSourceLiteralOneClass oldDegree total targets oldShot eligible := by
  let classes := markedTowerRefinedSourceDegreeCells targets oldShot eligible
  let cell : LayerRefinedProductionDegreeCell targets oldShot eligible := ⟨(⟨0,by omega⟩,false),by simp⟩
  have positive : 0<classes.elements.length := List.length_pos_of_mem (classes.complete cell)
  let parts := total::List.replicate (classes.elements.length-1) 0
  have member : parts∈numericWeakCompositions classes.elements.length total :=
    (numeric_weak_compositions_mem _ _ _).mpr ⟨by simp only [parts,List.length_cons,List.length_replicate]; omega,by simp [parts]⟩
  let row : NumericCompositionRow total classes := ⟨parts,member⟩
  unfold markedTowerRefinedSourceLiteralOneClass
  exact ⟨_,List.mem_map.mpr ⟨row,(numericCompositionRowListing total classes).complete row,rfl⟩⟩

theorem marked_tower_refined_source_lower_ENTIRE_cls_loop_has_row (targets : Nat) (eligible : Bool)
    (classes : LayerRefinedProductionClasses) (outs : FiniteWeightedTable LayerRefinedProductionClassKey)
    (nonempty : ∃ row,row∈outs) : ∃ row,row∈markedTowerRefinedSourceClsLoop targets eligible classes outs := by
  induction classes generalizing outs with
  | nil => exact nonempty
  | cons entry entries ih =>
    apply ih
    obtain ⟨current,currentMember⟩ := marked_tower_refined_source_lower_ENTIRE_one_class_has_row entry.1.1 entry.2 targets entry.1.2 eligible
    obtain ⟨previous,previousMember⟩ := nonempty
    exact ⟨_,List.mem_flatMap.mpr ⟨current,currentMember,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨previous,previousMember,rfl⟩,rfl⟩⟩⟩

theorem marked_tower_refined_source_lower_ENTIRE_cls_has_row (key : MarkedTowerRefinedSourceClsCacheKey) :
    ∃ row,row∈markedTowerRefinedSourceClsAnswer key :=
  marked_tower_refined_source_lower_ENTIRE_cls_loop_has_row _ _ _ _ ⟨_,List.mem_cons_self⟩

theorem marked_tower_refined_source_lower_ENTIRE_cls_hit (key : MarkedTowerRefinedSourceClsCacheKey)
    (cache : MarkedTowerRefinedSourceLowerEngine) (table : FiniteWeightedTable LayerRefinedProductionClassKey)
    (found : markedTowerSourceMemoFind key cache.engine.clsMemo=some table) :
    markedTowerRefinedSourceLowerClsCached key cache=(table,cache) := by
  simp only [markedTowerRefinedSourceLowerClsCached,found]

theorem marked_tower_refined_source_lower_ENTIRE_cls_stored (key : MarkedTowerRefinedSourceClsCacheKey)
    (cache : MarkedTowerRefinedSourceLowerEngine) :
    let run := markedTowerRefinedSourceLowerClsCached key cache
    markedTowerSourceMemoFind key run.2.engine.clsMemo=some run.1 := by
  have sim := marked_tower_refined_source_lower_ENTIRE_cls_cached key cache
  have value := congrArg Prod.fst sim
  have state := congrArg Prod.snd sim
  dsimp only at value state ⊢
  rw [value,state]
  exact marked_tower_refined_source_cls_ENTIRE_helper_stored key cache.engine

/-- Literal Python nesting: query the older _cls INSIDE EVERY previous
row. All repeated calls consume the immediately preceding lower state. -/
noncomputable def markedTowerRefinedSourceLowerBothRows (olderKey : MarkedTowerRefinedSourceClsCacheKey) :
    FiniteWeightedTable LayerRefinedProductionClassKey → MarkedTowerRefinedSourceLowerEngine →
      FiniteWeightedTable LayerRefinedProductionClassKey×MarkedTowerRefinedSourceLowerEngine
  | [],cache => ([],cache)
  | previous::rows,cache =>
    let older := markedTowerRefinedSourceLowerClsCached olderKey cache
    let here := weightedTableScale previous.2 (weightedTablePushforward (fun second =>
      (markedTowerRefinedSourceSortClasses (markedTowerRefinedSourceClassMerge (previous.1.1++second.1)),previous.1.2+second.2)) older.1)
    let rest := markedTowerRefinedSourceLowerBothRows olderKey rows older.2
    (here++rest.1,rest.2)

theorem marked_tower_refined_source_lower_ENTIRE_both_rows_hit (olderKey : MarkedTowerRefinedSourceClsCacheKey)
    (rows : FiniteWeightedTable LayerRefinedProductionClassKey) (cache : MarkedTowerRefinedSourceLowerEngine)
    (table : FiniteWeightedTable LayerRefinedProductionClassKey)
    (hit : markedTowerSourceMemoFind olderKey cache.engine.clsMemo=some table) :
    markedTowerRefinedSourceLowerBothRows olderKey rows cache=
      (weightedTableBind rows (fun first => weightedTablePushforward (fun second =>
        (markedTowerRefinedSourceSortClasses (markedTowerRefinedSourceClassMerge (first.1++second.1)),first.2+second.2)) table),cache) := by
  induction rows with
  | nil => rfl
  | cons previous rows ih =>
    simp only [markedTowerRefinedSourceLowerBothRows,marked_tower_refined_source_lower_ENTIRE_cls_hit olderKey cache table hit,
      ih,weightedTableBind,List.flatMap_cons]

theorem marked_tower_refined_source_lower_ENTIRE_both_rows_nonempty (olderKey : MarkedTowerRefinedSourceClsCacheKey)
    (rows : FiniteWeightedTable LayerRefinedProductionClassKey) (nonempty : ∃ row,row∈rows)
    (cache : MarkedTowerRefinedSourceLowerEngine) :
    markedTowerRefinedSourceLowerBothRows olderKey rows cache=
      let older := markedTowerRefinedSourceLowerClsCached olderKey cache
      (weightedTableBind rows (fun first => weightedTablePushforward (fun second =>
        (markedTowerRefinedSourceSortClasses (markedTowerRefinedSourceClassMerge (first.1++second.1)),first.2+second.2)) older.1),older.2) := by
  cases rows with
  | nil => obtain ⟨row,impossible⟩ := nonempty; cases impossible
  | cons first rows =>
    rw [markedTowerRefinedSourceLowerBothRows,marked_tower_refined_source_lower_ENTIRE_both_rows_hit _ _ _ _
      (marked_tower_refined_source_lower_ENTIRE_cls_stored olderKey cache)]
    rfl

noncomputable def markedTowerRefinedSourceLowerBothLiteralCached (key : MarkedTowerRefinedSourceBothCacheKey)
    (cache : MarkedTowerRefinedSourceLowerEngine) :
    FiniteWeightedTable LayerRefinedProductionClassKey×MarkedTowerRefinedSourceLowerEngine :=
  match markedTowerSourceMemoFind key cache.engine.pairMemo with
  | some table => (table,cache)
  | none =>
    let previous := markedTowerRefinedSourceLowerClsCached (key.1,key.2.2.1,key.2.2.2.2.1) cache
    let rows := markedTowerRefinedSourceLowerBothRows (key.2.1,key.2.2.1+key.2.2.2.1,key.2.2.2.2.2) previous.1 previous.2
    let table := weightedTableRemoveZeros (markedTowerSourceOrderedCellLoop 1 rows.1 [])
    (table,{rows.2 with engine:={rows.2.engine with pairMemo:=markedTowerSourceMemoStore key table rows.2.engine.pairMemo}})

/-- The actual repeated source calls equal the hoisted reference in
BOTH values and the ENTIRE lower state. Nonempty class output is derived,
not assumed, and repeated older queries are proved literal cache hits. -/
theorem marked_tower_refined_source_lower_ENTIRE_both_literal_schedule (key : MarkedTowerRefinedSourceBothCacheKey)
    (cache : MarkedTowerRefinedSourceLowerEngine) (valid : MarkedTowerRefinedSourceClassEngineModels cache.engine) :
    markedTowerRefinedSourceLowerBothLiteralCached key cache=markedTowerRefinedSourceLowerBothCached key cache := by
  unfold markedTowerRefinedSourceLowerBothLiteralCached markedTowerRefinedSourceLowerBothCached
  cases found : markedTowerSourceMemoFind key cache.engine.pairMemo with
  | some table => rfl
  | none =>
    have sim := marked_tower_refined_source_lower_ENTIRE_cls_cached (key.1,key.2.2.1,key.2.2.2.2.1) cache
    have info := marked_tower_refined_source_cls_ENTIRE_actual_helper_cache (key.1,key.2.2.1,key.2.2.2.2.1) cache.engine valid
    have value := (congrArg Prod.fst sim).trans info.1
    have nonempty : ∃ row,row∈(markedTowerRefinedSourceLowerClsCached (key.1,key.2.2.1,key.2.2.2.2.1) cache).1 := by
      rw [value]
      exact marked_tower_refined_source_lower_ENTIRE_cls_has_row _
    dsimp only
    rw [marked_tower_refined_source_lower_ENTIRE_both_rows_nonempty _ _ nonempty]

noncomputable def markedTowerRefinedSourceLowerJobLoop :
    FiniteWeightedTable MarkedTowerRefinedSourceExpandJob → FiniteWeightedTable MarkedTowerRefinedSourceExpandKey →
      MarkedTowerRefinedSourceLowerEngine → FiniteWeightedTable MarkedTowerRefinedSourceExpandKey×MarkedTowerRefinedSourceLowerEngine
  | [],prior,cache => (prior,cache)
  | job::jobs,prior,cache =>
    let helper := markedTowerRefinedSourceLowerBothLiteralCached job.1.2 cache
    let rows := weightedTableScale job.2 (weightedTablePushforward (markedTowerRefinedSourceExpandKey job.1.1) helper.1)
    markedTowerRefinedSourceLowerJobLoop jobs
      (markedTowerSourceOrderedCellLoop 1 (weightedTableRemoveZeros rows) prior) helper.2

theorem marked_tower_refined_source_lower_ENTIRE_job_loop
    (jobs : FiniteWeightedTable MarkedTowerRefinedSourceExpandJob) (prior : FiniteWeightedTable MarkedTowerRefinedSourceExpandKey)
    (cache : MarkedTowerRefinedSourceLowerEngine) (valid : MarkedTowerRefinedSourceClassEngineModels cache.engine) :
    let run := markedTowerRefinedSourceLowerJobLoop jobs prior cache
    (run.1,run.2.engine)=markedTowerRefinedSourceExpandCachedJobLoop jobs prior cache.engine := by
  induction jobs generalizing prior cache with
  | nil => rfl
  | cons job jobs ih =>
    have helper := marked_tower_refined_source_lower_ENTIRE_both_cached job.1.2 cache
    have source := marked_tower_refined_source_lower_ENTIRE_both_literal_schedule job.1.2 cache valid
    have value := congrArg Prod.fst helper
    have state := congrArg Prod.snd helper
    dsimp only at value state
    have models : MarkedTowerRefinedSourceClassEngineModels (markedTowerRefinedSourceLowerBothLiteralCached job.1.2 cache).2.engine := by
      rw [source,state]
      exact (marked_tower_refined_source_both_cls_ENTIRE_actual_helper_cache job.1.2 cache.engine valid).2
    dsimp only [markedTowerRefinedSourceLowerJobLoop]
    rw [ih _ _ models,source,value,state]
    rfl

theorem marked_tower_refined_source_lower_ENTIRE_old_jobs_append
    (first second : FiniteWeightedTable MarkedTowerRefinedSourceExpandJob)
    (prior : FiniteWeightedTable MarkedTowerRefinedSourceExpandKey) (cache : MarkedTowerRefinedSourceClassEngineCache) :
    markedTowerRefinedSourceExpandCachedJobLoop (first++second) prior cache=
      let run := markedTowerRefinedSourceExpandCachedJobLoop first prior cache
      markedTowerRefinedSourceExpandCachedJobLoop second run.1 run.2 := by
  induction first generalizing prior cache with
  | nil => rfl
  | cons job jobs ih => simpa only [List.cons_append,markedTowerRefinedSourceExpandCachedJobLoop] using ih _ _

noncomputable def markedTowerRefinedSourceLowerRowJobs (unplaced fresh : Nat)
    (pickedReturn : Bool) (previous older : LayerRefinedProductionClasses)
    (cone : LayerConePickerKey×Int) (row : NumericPopulationRow fresh layerOutgoingCellClasses) (multinomial : Nat) :
    FiniteWeightedTable MarkedTowerRefinedSourceExpandJob :=
  weightedTableScale (Binomial unplaced fresh)
    (weightedTableScale cone.2
      (weightedTableScale (AlternatingSign (layerFreshPacketPinned (fun code => (row.val code).val))*(multinomial : Int))
        (weightedTablePushforward (fun ret =>
          let counts : LayerFreshPacketCounts := fun code => (row.val code).val
          let summary := markedTowerRefinedSourceExpandSummary cone.1 counts ret
          (summary,(previous,older,summary.previousTargets,cone.1.2.1+layerFreshPacketPinned counts,
            summary.previousReturn,summary.olderReturn))) (layerReturnPickerTable pickedReturn))))

/-- Each composition's multinomial lookup is immediately followed by
its actual return/_both_cls jobs, before the next composition. -/
noncomputable def markedTowerRefinedSourceLowerFreshLoop (unplaced fresh : Nat) (pickedReturn : Bool)
    (previous older : LayerRefinedProductionClasses) (cone : LayerConePickerKey×Int) :
    List (NumericPopulationRow fresh layerOutgoingCellClasses) → FiniteWeightedTable MarkedTowerRefinedSourceExpandKey →
      MarkedTowerRefinedSourceLowerEngine → FiniteWeightedTable MarkedTowerRefinedSourceExpandKey×MarkedTowerRefinedSourceLowerEngine
  | [],prior,cache => (prior,cache)
  | row::rows,prior,cache =>
    let weight := markedTowerRefinedSourceLowerMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val cache.lower
    let run := markedTowerRefinedSourceLowerJobLoop
      (markedTowerRefinedSourceLowerRowJobs unplaced fresh pickedReturn previous older cone row weight.1)
      prior {cache with lower:=weight.2}
    markedTowerRefinedSourceLowerFreshLoop unplaced fresh pickedReturn previous older cone rows run.1 run.2

theorem marked_tower_refined_source_lower_ENTIRE_fresh_loop (unplaced fresh : Nat) (pickedReturn : Bool)
    (previous older : LayerRefinedProductionClasses) (cone : LayerConePickerKey×Int)
    (rows : List (NumericPopulationRow fresh layerOutgoingCellClasses))
    (prior : FiniteWeightedTable MarkedTowerRefinedSourceExpandKey) (cache : MarkedTowerRefinedSourceLowerEngine) (valid : MarkedTowerRefinedSourceClassEngineModels cache.engine) :
    let run := markedTowerRefinedSourceLowerFreshLoop unplaced fresh pickedReturn previous older cone rows prior cache
    (run.1,run.2.engine)=markedTowerRefinedSourceExpandCachedJobLoop
      (rows.flatMap (fun row => markedTowerRefinedSourceLowerRowJobs unplaced fresh pickedReturn previous older cone row
        (numericSequentialMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val))) prior cache.engine := by
  induction rows generalizing prior cache with
  | nil => rfl
  | cons row rows ih =>
    have helper := marked_tower_refined_source_lower_ENTIRE_job_loop
      (markedTowerRefinedSourceLowerRowJobs unplaced fresh pickedReturn previous older cone row
        (markedTowerRefinedSourceLowerMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val cache.lower).1)
      prior {cache with lower:=(markedTowerRefinedSourceLowerMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val cache.lower).2} valid
    have value := congrArg Prod.fst helper
    have state := congrArg Prod.snd helper
    dsimp only at value state
    have nextValid := Eq.mp (congrArg MarkedTowerRefinedSourceClassEngineModels state.symm)
      (marked_tower_refined_source_expand_ENTIRE_cached_job_loop _ prior cache.engine valid).2
    dsimp only [markedTowerRefinedSourceLowerFreshLoop]
    rw [ih _ _ nextValid,List.flatMap_cons,marked_tower_refined_source_lower_ENTIRE_old_jobs_append,
      value,state,marked_tower_refined_source_lower_ENTIRE_multinomial]

noncomputable def markedTowerRefinedSourceLowerConeLoop (unplaced fresh : Nat) (pickedReturn : Bool)
    (previous older : LayerRefinedProductionClasses) :
    FiniteWeightedTable LayerConePickerKey → FiniteWeightedTable MarkedTowerRefinedSourceExpandKey →
      MarkedTowerRefinedSourceLowerEngine → FiniteWeightedTable MarkedTowerRefinedSourceExpandKey×MarkedTowerRefinedSourceLowerEngine
  | [],prior,cache => (prior,cache)
  | cone::cones,prior,cache =>
    let comps := markedTowerRefinedSourceLowerCompositions fresh layerOutgoingCellClasses.elements.length cache.lower
    let rows := (markedTowerRefinedSourceLowerRows fresh layerOutgoingCellClasses comps.1
      (marked_tower_refined_source_lower_ENTIRE_compositions _ _ cache.lower)).map (numericCompositionPopulation fresh layerOutgoingCellClasses)
    let run := markedTowerRefinedSourceLowerFreshLoop unplaced fresh pickedReturn previous older cone rows prior {cache with lower:=comps.2}
    markedTowerRefinedSourceLowerConeLoop unplaced fresh pickedReturn previous older cones run.1 run.2

theorem marked_tower_refined_source_lower_ENTIRE_cone_loop (unplaced fresh : Nat) (pickedReturn : Bool)
    (previous older : LayerRefinedProductionClasses) (cones : FiniteWeightedTable LayerConePickerKey)
    (prior : FiniteWeightedTable MarkedTowerRefinedSourceExpandKey) (cache : MarkedTowerRefinedSourceLowerEngine) (valid : MarkedTowerRefinedSourceClassEngineModels cache.engine) :
    let run := markedTowerRefinedSourceLowerConeLoop unplaced fresh pickedReturn previous older cones prior cache
    (run.1,run.2.engine)=markedTowerRefinedSourceExpandCachedJobLoop
      (cones.flatMap (fun cone => (numericPopulationRowListing fresh layerOutgoingCellClasses).elements.flatMap
        (fun row => markedTowerRefinedSourceLowerRowJobs unplaced fresh pickedReturn previous older cone row
          (numericSequentialMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val)))) prior cache.engine := by
  induction cones generalizing prior cache with
  | nil => rfl
  | cons cone cones ih =>
    have helper := marked_tower_refined_source_lower_ENTIRE_fresh_loop unplaced fresh pickedReturn previous older cone
      (numericPopulationRowListing fresh layerOutgoingCellClasses).elements prior
      {cache with lower:=(markedTowerRefinedSourceLowerCompositions fresh layerOutgoingCellClasses.elements.length cache.lower).2} valid
    have value := congrArg Prod.fst helper
    have state := congrArg Prod.snd helper
    dsimp only at value state
    have nextValid := Eq.mp (congrArg MarkedTowerRefinedSourceClassEngineModels state.symm)
      (marked_tower_refined_source_expand_ENTIRE_cached_job_loop _ prior cache.engine valid).2
    simp only [numericPopulationRowListing] at value state nextValid
    dsimp only [markedTowerRefinedSourceLowerConeLoop]
    rw [marked_tower_refined_source_lower_ENTIRE_rows,ih _ _ nextValid,List.flatMap_cons,
      marked_tower_refined_source_lower_ENTIRE_old_jobs_append,value,state]
    rfl

/-- Actual nested lower-LRU execution. No prewarming or guessed job
stock: every nested source call consumes its immediately previous state. -/
noncomputable def markedTowerRefinedSourceLowerTransitions
    (plain single late unplaced fresh : Nat) (pickedReturn : Bool)
    (previous older : LayerRefinedProductionClasses) (cache : MarkedTowerRefinedSourceLowerEngine) :
    FiniteWeightedTable MarkedTowerRefinedSourceExpandKey×MarkedTowerRefinedSourceLowerEngine :=
  let regimes := markedTowerRefinedSourceLowerCones plain single late cache.lower
  let run := markedTowerRefinedSourceLowerConeLoop unplaced fresh pickedReturn previous older regimes.1 [] {cache with lower:=regimes.2}
  (weightedTableRemoveZeros run.1,run.2)

theorem marked_tower_refined_source_lower_ENTIRE_expand_jobs
    (plain single late unplaced fresh : Nat) (pickedReturn : Bool) (previous older : LayerRefinedProductionClasses) :
    (markedTowerRefinedSourceConeRegimes plain single late).flatMap (fun cone =>
      (numericPopulationRowListing fresh layerOutgoingCellClasses).elements.flatMap (fun row =>
        markedTowerRefinedSourceLowerRowJobs unplaced fresh pickedReturn previous older cone row
          (numericSequentialMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val)))=
      markedTowerRefinedSourceExpandJobs plain single late unplaced fresh pickedReturn previous older := by
  simp only [markedTowerRefinedSourceLowerRowJobs,markedTowerRefinedSourceExpandJobs,markedTowerRefinedSourceExpandFreshRows,
    weightedTableBind,weightedTableScale,weightedTablePushforward,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]

/-- Exact runtime helper state AND exact signed transition dictionary,
not just equality of its weighted total. Lower caches remain independent. -/
theorem marked_tower_refined_source_lower_ENTIRE_transitions
    (plain single late unplaced fresh : Nat) (pickedReturn : Bool)
    (previous older : LayerRefinedProductionClasses) (cache : MarkedTowerRefinedSourceLowerEngine) (valid : MarkedTowerRefinedSourceClassEngineModels cache.engine) :
    let run := markedTowerRefinedSourceLowerTransitions plain single late unplaced fresh pickedReturn previous older cache
    (run.1,run.2.engine)=markedTowerRefinedSourceExpandCachedTransitions plain single late unplaced fresh pickedReturn previous older cache.engine := by
  have helper := marked_tower_refined_source_lower_ENTIRE_cone_loop unplaced fresh pickedReturn previous older
    (markedTowerRefinedSourceLowerCones plain single late cache.lower).1 []
    {cache with lower:=(markedTowerRefinedSourceLowerCones plain single late cache.lower).2} valid
  have value := congrArg Prod.fst helper
  have state := congrArg Prod.snd helper
  dsimp only at value state
  dsimp only [markedTowerRefinedSourceLowerTransitions,markedTowerRefinedSourceExpandCachedTransitions]
  rw [value,state,marked_tower_refined_source_lower_ENTIRE_cones,marked_tower_refined_source_lower_ENTIRE_expand_jobs]


/-- Same genuine _dp memo and helper engine, plus independent lower
LRUs. Proof fields remain erased and no recursive oracle is introduced. -/
structure MarkedTowerRefinedSourceLowerRawContext where
  raw : MarkedTowerRefinedSourceRawContext
  lower : MarkedTowerRefinedSourceLowerStock

theorem marked_tower_refined_source_lower_ENTIRE_raw_context_eq
    (first second : MarkedTowerRefinedSourceRawContext) (memo : first.memo=second.memo) (engine : first.engine=second.engine) : first=second := by
  cases first
  cases second
  dsimp only at memo engine
  cases memo
  cases engine
  rfl

noncomputable def markedTowerRefinedSourceLowerRecordRequests {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (record : MarkedTowerRefinedSourceDPFedRecord cones focus cache) (context : MarkedTowerRefinedSourceLowerRawContext) :
    FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth cache)×MarkedTowerRefinedSourceLowerRawContext :=
  let chosen := record.val.val.1.1
  let fresh := record.val.val.2.val
  let pickedReturn := record.val.val.1.2
  let legal := layer_plain_cache_record_legal cones focus (layerRefinedProductionCachePlain cache) record.val
  if markedTowerRefinedSourceDPFirst cones cache then
    ([(layerRefinedProductionInitialChild cones focus ownerWidth cache valid chosen fresh pickedReturn legal,
      (Binomial cache.unplacedPhysical fresh : Int))],context)
  else
    let kinds := layerPlainProductionCacheConeKinds cones focus (layerRefinedProductionCachePlain cache) chosen
    let plain := layerConePickerKindCount .plain kinds
    let single := layerConePickerKindCount .single kinds
    let late := layerConePickerKindCount .late kinds
    let run := markedTowerRefinedSourceLowerTransitions plain single late cache.unplacedPhysical fresh pickedReturn
      (layerRefinedProductionPreviousClasses cache.previousPhysical) cache.olderPhysical ⟨context.raw.engine,context.lower⟩
    have simulation := marked_tower_refined_source_lower_ENTIRE_transitions plain single late cache.unplacedPhysical fresh pickedReturn
      (layerRefinedProductionPreviousClasses cache.previousPhysical) cache.olderPhysical ⟨context.raw.engine,context.lower⟩ context.raw.engineModels
    have helper := marked_tower_refined_source_expand_ENTIRE_actual_helper_execution plain single late cache.unplacedPhysical fresh pickedReturn
      (layerRefinedProductionPreviousClasses cache.previousPhysical) cache.olderPhysical context.raw.engine context.raw.engineModels
    have value : run.1=markedTowerRefinedSourceExpandTransitions plain single late cache.unplacedPhysical fresh pickedReturn
        (layerRefinedProductionPreviousClasses cache.previousPhysical) cache.olderPhysical := (congrArg Prod.fst simulation).trans helper.1
    have engineModels : MarkedTowerRefinedSourceClassEngineModels run.2.engine := by
      exact Eq.mp (congrArg MarkedTowerRefinedSourceClassEngineModels (congrArg Prod.snd simulation).symm) helper.2
    have childrenValid : WeightedTableKeyProperty (fun key => LayerRefinedProductionCacheValid cones focus ownerWidth
        (layerRefinedProductionCacheNext cache chosen fresh key.1 pickedReturn)) run.1 := by
      rw [value]
      exact marked_tower_refined_source_child_ENTIRE_expand_actual_successors_valid cones focus ownerWidth cache valid chosen fresh pickedReturn legal
    (markedTowerRefinedSourceRawAttachChildren cones focus ownerWidth cache chosen fresh pickedReturn legal run.1 childrenValid,
      ⟨{context.raw with engine:=run.2.engine,engineModels:=engineModels},run.2.lower⟩)

theorem marked_tower_refined_source_lower_ENTIRE_record_requests {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (record : MarkedTowerRefinedSourceDPFedRecord cones focus cache) (context : MarkedTowerRefinedSourceLowerRawContext) :
    let run := markedTowerRefinedSourceLowerRecordRequests cones focus ownerWidth cache valid record context
    (run.1,run.2.raw)=markedTowerRefinedSourceRawCachedRecordRequests cones focus ownerWidth cache valid record context.raw := by
  unfold markedTowerRefinedSourceLowerRecordRequests markedTowerRefinedSourceRawCachedRecordRequests
  dsimp only
  split
  · rfl
  · have simulation := marked_tower_refined_source_lower_ENTIRE_transitions
      (layerConePickerKindCount .plain (layerPlainProductionCacheConeKinds cones focus (layerRefinedProductionCachePlain cache) record.val.val.1.1))
      (layerConePickerKindCount .single (layerPlainProductionCacheConeKinds cones focus (layerRefinedProductionCachePlain cache) record.val.val.1.1))
      (layerConePickerKindCount .late (layerPlainProductionCacheConeKinds cones focus (layerRefinedProductionCachePlain cache) record.val.val.1.1))
      cache.unplacedPhysical record.val.val.2.val record.val.val.1.2
      (layerRefinedProductionPreviousClasses cache.previousPhysical) cache.olderPhysical ⟨context.raw.engine,context.lower⟩ context.raw.engineModels
    have value := congrArg Prod.fst simulation
    have state := congrArg Prod.snd simulation
    dsimp only at value state
    let kinds := layerPlainProductionCacheConeKinds cones focus (layerRefinedProductionCachePlain cache) record.val.val.1.1
    have helper := marked_tower_refined_source_expand_ENTIRE_actual_helper_execution
      (layerConePickerKindCount .plain kinds) (layerConePickerKindCount .single kinds) (layerConePickerKindCount .late kinds)
      cache.unplacedPhysical record.val.val.2.val record.val.val.1.2
      (layerRefinedProductionPreviousClasses cache.previousPhysical) cache.olderPhysical context.raw.engine context.raw.engineModels
    dsimp only
    apply Prod.ext
    · apply marked_tower_refined_source_memo_ENTIRE_attach_children_congr cones focus ownerWidth cache
        record.val.val.1.1 record.val.val.2.val record.val.val.1.2
        (layer_plain_cache_record_legal cones focus (layerRefinedProductionCachePlain cache) record.val)
      all_goals first | exact value | (
        try rw [value]
        rw [helper.1]
        exact marked_tower_refined_source_child_ENTIRE_expand_actual_successors_valid cones focus ownerWidth cache valid
          record.val.val.1.1 record.val.val.2.val record.val.val.1.2
          (layer_plain_cache_record_legal cones focus (layerRefinedProductionCachePlain cache) record.val))
    · exact marked_tower_refined_source_lower_ENTIRE_raw_context_eq _ _ rfl state

abbrev MarkedTowerRefinedSourceLowerRawQuery {C : Type} (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (parent : LayerRefinedProductionCacheData C) :=
  LayerRefinedProductionDescendingChild cones focus ownerWidth parent → MarkedTowerRefinedSourceLowerRawContext →
    FiniteWeightedTable MarkedTowerRefinedShapeCellKey×MarkedTowerRefinedSourceLowerRawContext

noncomputable def markedTowerRefinedSourceLowerChildLoop {C : Type} (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (parent : LayerRefinedProductionCacheData C) (query : MarkedTowerRefinedSourceLowerRawQuery cones focus ownerWidth parent) :
    FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth parent) →
      FiniteWeightedTable MarkedTowerRefinedShapeCellKey → MarkedTowerRefinedSourceLowerRawContext →
        FiniteWeightedTable MarkedTowerRefinedShapeCellKey×MarkedTowerRefinedSourceLowerRawContext
  | [],prior,context => (prior,context)
  | entry::entries,prior,context =>
    let run := query entry.1 context
    let rows := weightedTablePushforward (markedTowerRefinedSourceRawShift entry.1.val.2) run.1
    markedTowerRefinedSourceLowerChildLoop cones focus ownerWidth parent query entries
      (markedTowerSourceOrderedCellLoop entry.2 rows prior) run.2

noncomputable def markedTowerRefinedSourceLowerRecordLoop {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat) (parent : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth parent)
    (query : MarkedTowerRefinedSourceLowerRawQuery cones focus ownerWidth parent) :
    List (MarkedTowerRefinedSourceDPFedRecord cones focus parent) → FiniteWeightedTable MarkedTowerRefinedShapeCellKey →
      MarkedTowerRefinedSourceLowerRawContext → FiniteWeightedTable MarkedTowerRefinedShapeCellKey×MarkedTowerRefinedSourceLowerRawContext
  | [],prior,context => (prior,context)
  | record::records,prior,context =>
    let requests := markedTowerRefinedSourceLowerRecordRequests cones focus ownerWidth parent valid record context
    let run := markedTowerRefinedSourceLowerChildLoop cones focus ownerWidth parent query requests.1 prior requests.2
    markedTowerRefinedSourceLowerRecordLoop cones focus ownerWidth parent valid query records run.1 run.2

/-- Full recursive execution with actual lower helper calls at their
source sites. Hits skip miss bodies; helper and child states interleave. -/
noncomputable def markedTowerRefinedSourceLowerMemoEvaluate {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (context : MarkedTowerRefinedSourceLowerRawContext) :
    FiniteWeightedTable MarkedTowerRefinedShapeCellKey×MarkedTowerRefinedSourceLowerRawContext :=
  let key := layerRefinedProductionEncodeCache cones cache
  match markedTowerSourceMemoFind key context.raw.memo with
  | some table => (table,context)
  | none =>
    if layerPlainProductionCacheTerminalCheck cones (layerRefinedProductionCachePlain cache)=true then
      let table := markedTowerRefinedSourceRawTerminalTable cache
      (table,{context with raw:={context.raw with memo:=markedTowerSourceMemoStore key table context.raw.memo}})
    else
      let run := markedTowerRefinedSourceLowerRecordLoop cones focus ownerWidth cache valid
        (fun child childContext => markedTowerRefinedSourceLowerMemoEvaluate cones focus ownerWidth child.val.1 child.property.1 childContext)
        (markedTowerRefinedSourceDPRecordListing cones focus cache valid.positive).elements [] context
      (run.1,{run.2 with raw:={run.2.raw with memo:=markedTowerSourceMemoStore key run.1 run.2.raw.memo}})
termination_by layerRefinedProductionCacheRemaining cones cache
decreasing_by exact child.property.2


theorem marked_tower_refined_source_lower_ENTIRE_child_loop {C : Type}
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat) (parent : LayerRefinedProductionCacheData C)
    (query : MarkedTowerRefinedSourceLowerRawQuery cones focus ownerWidth parent)
    (reference : MarkedTowerRefinedSourceRawQuery cones focus ownerWidth parent)
    (correct : ∀ child context,let run := query child context; (run.1,run.2.raw)=reference child context.raw)
    (children : FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth parent))
    (prior : FiniteWeightedTable MarkedTowerRefinedShapeCellKey) (context : MarkedTowerRefinedSourceLowerRawContext) :
    let run := markedTowerRefinedSourceLowerChildLoop cones focus ownerWidth parent query children prior context
    (run.1,run.2.raw)=markedTowerRefinedSourceRawChildLoop cones focus ownerWidth parent reference children prior context.raw := by
  induction children generalizing prior context with
  | nil => rfl
  | cons entry entries ih =>
    have value := congrArg Prod.fst (correct entry.1 context)
    have state := congrArg Prod.snd (correct entry.1 context)
    dsimp only at value state
    simp only [markedTowerRefinedSourceLowerChildLoop,ih,markedTowerRefinedSourceRawChildLoop,value,state]

theorem marked_tower_refined_source_lower_ENTIRE_record_loop {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat) (parent : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth parent)
    (query : MarkedTowerRefinedSourceLowerRawQuery cones focus ownerWidth parent)
    (reference : MarkedTowerRefinedSourceRawQuery cones focus ownerWidth parent)
    (correct : ∀ child context,let run := query child context; (run.1,run.2.raw)=reference child context.raw)
    (records : List (MarkedTowerRefinedSourceDPFedRecord cones focus parent))
    (prior : FiniteWeightedTable MarkedTowerRefinedShapeCellKey) (context : MarkedTowerRefinedSourceLowerRawContext) :
    let run := markedTowerRefinedSourceLowerRecordLoop cones focus ownerWidth parent valid query records prior context
    (run.1,run.2.raw)=markedTowerRefinedSourceRawRecordLoop cones focus ownerWidth parent valid reference records prior context.raw := by
  induction records generalizing prior context with
  | nil => rfl
  | cons record records ih =>
    let requests := markedTowerRefinedSourceLowerRecordRequests cones focus ownerWidth parent valid record context
    have requested := marked_tower_refined_source_lower_ENTIRE_record_requests cones focus ownerWidth parent valid record context
    have rv := congrArg Prod.fst requested
    have rs := congrArg Prod.snd requested
    dsimp only at rv rs
    have children := marked_tower_refined_source_lower_ENTIRE_child_loop cones focus ownerWidth parent query reference correct requests.1 prior requests.2
    have cv := congrArg Prod.fst children
    have cs := congrArg Prod.snd children
    dsimp only [requests] at cv cs
    dsimp only [markedTowerRefinedSourceLowerRecordLoop]
    rw [ih,cv,cs,rv,rs]
    rfl

/-- ENTIRE exact raw value/native state erasure at every recursion
size, including arbitrary preexisting _dp entries. The new lower cache
execution is genuinely interleaved and its invariant is preserved. -/
theorem marked_tower_refined_source_lower_ENTIRE_memo_execution {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (context : MarkedTowerRefinedSourceLowerRawContext) :
    let run := markedTowerRefinedSourceLowerMemoEvaluate cones focus ownerWidth cache valid context
    (run.1,run.2.raw)=markedTowerRefinedSourceRawMemoEvaluate cones focus ownerWidth cache valid context.raw := by
  have all : ∀ remaining,∀ current (currentValid : LayerRefinedProductionCacheValid cones focus ownerWidth current),
      layerRefinedProductionCacheRemaining cones current=remaining → ∀ input,
      let run := markedTowerRefinedSourceLowerMemoEvaluate cones focus ownerWidth current currentValid input
      (run.1,run.2.raw)=markedTowerRefinedSourceRawMemoEvaluate cones focus ownerWidth current currentValid input.raw := by
    intro remaining
    induction remaining using Nat.strongRecOn with
    | ind remaining ih =>
      intro current currentValid same input
      rw [markedTowerRefinedSourceLowerMemoEvaluate,markedTowerRefinedSourceRawMemoEvaluate]
      dsimp only
      cases found : markedTowerSourceMemoFind (layerRefinedProductionEncodeCache cones current) input.raw.memo with
      | some table => rfl
      | none =>
        simp only
        split
        · rfl
        · have loop := marked_tower_refined_source_lower_ENTIRE_record_loop cones focus ownerWidth current currentValid
            (fun child childContext => markedTowerRefinedSourceLowerMemoEvaluate cones focus ownerWidth child.val.1 child.property.1 childContext)
            (fun child childContext => markedTowerRefinedSourceRawMemoEvaluate cones focus ownerWidth child.val.1 child.property.1 childContext)
            (fun child childContext => ih (layerRefinedProductionCacheRemaining cones child.val.1)
              (by have smaller := child.property.2; omega) child.val.1 child.property.1 rfl childContext)
            (markedTowerRefinedSourceDPRecordListing cones focus current currentValid.positive).elements [] input
          have value := congrArg Prod.fst loop
          have state := congrArg Prod.snd loop
          dsimp only at value state ⊢
          apply Prod.ext
          · exact value
          · apply marked_tower_refined_source_lower_ENTIRE_raw_context_eq
            · dsimp only
              rw [value,state]
            · dsimp only
              exact congrArg MarkedTowerRefinedSourceRawContext.engine state
  exact all (layerRefinedProductionCacheRemaining cones cache) cache valid rfl context


theorem marked_tower_refined_source_lower_ENTIRE_query_hit {K A : Type} {answer : K → A}
    (key : K) (cache : MarkedTowerRefinedSourceLowerLRU K A answer) (value : A)
    (found : markedTowerSourceMemoFind key cache.rows=some value) :
    markedTowerRefinedSourceLowerQuery key cache=(value,cache) := by
  simp only [markedTowerRefinedSourceLowerQuery,found]

theorem marked_tower_refined_source_lower_ENTIRE_query_stored {K A : Type} {answer : K → A}
    (key : K) (cache : MarkedTowerRefinedSourceLowerLRU K A answer) :
    let run := markedTowerRefinedSourceLowerQuery key cache
    markedTowerSourceMemoFind key run.2.rows=some run.1 := by
  unfold markedTowerRefinedSourceLowerQuery
  cases found : markedTowerSourceMemoFind key cache.rows with
  | some value => exact found
  | none => exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_refined_source_lower_ENTIRE_query_repeat {K A : Type} {answer : K → A}
    (key : K) (cache : MarkedTowerRefinedSourceLowerLRU K A answer) :
    let run := markedTowerRefinedSourceLowerQuery key cache
    markedTowerRefinedSourceLowerQuery key run.2=run :=
  marked_tower_refined_source_lower_ENTIRE_query_hit key _ _ (marked_tower_refined_source_lower_ENTIRE_query_stored key cache)

/-- The SAME lower-cache recursive execution has the exact raw source
array and retains complete _dp and shared-helper invariants. -/
theorem marked_tower_refined_source_lower_ENTIRE_memo_models {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (context : MarkedTowerRefinedSourceLowerRawContext)
    (models : MarkedTowerRefinedSourceRawMemoModels cones focus ownerWidth context.raw) :
    let run := markedTowerRefinedSourceLowerMemoEvaluate cones focus ownerWidth cache valid context
    run.1=markedTowerRefinedSourceRawEvaluate cones focus ownerWidth cache valid ∧
      MarkedTowerRefinedSourceRawMemoModels cones focus ownerWidth run.2.raw := by
  have sim := marked_tower_refined_source_lower_ENTIRE_memo_execution cones focus ownerWidth cache valid context
  have reference := marked_tower_refined_source_memo_ENTIRE_execution cones focus ownerWidth cache valid context.raw models
  have value := congrArg Prod.fst sim
  have state := congrArg Prod.snd sim
  dsimp only at value state ⊢
  exact ⟨value.trans reference.1,Eq.mp (congrArg (MarkedTowerRefinedSourceRawMemoModels cones focus ownerWidth) state.symm) reference.2⟩

/-- All original graph futures at EVERY complete key and minimum-exit
histogram, on the SAME raw run carrying the real lower helper LRUs. -/
theorem marked_tower_refined_source_lower_ENTIRE_original_graph_count {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a=some b))
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (context : MarkedTowerRefinedSourceLowerRawContext)
    (models : MarkedTowerRefinedSourceRawMemoModels cones focus ownerWidth context.raw)
    (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) :
    let run := markedTowerRefinedSourceLowerMemoEvaluate cones focus ownerWidth cache valid context
    weightedTableObservation run.1 (fun output => layerRefinedProductionOutputTest key histogram (markedTowerRefinedSourceRawLift cache output))=
      layerRefinedProductionCacheCompleteSpec cones focus acyclic ownerWidth cache key histogram ∧
      MarkedTowerRefinedSourceRawMemoModels cones focus ownerWidth run.2.raw := by
  have executed := marked_tower_refined_source_lower_ENTIRE_memo_models cones focus ownerWidth cache valid context models
  refine ⟨?_,executed.2⟩
  rw [executed.1]
  exact marked_tower_refined_source_raw_ENTIRE_original_graph_count cones focus acyclic ownerWidth cache valid key histogram

noncomputable def markedTowerRefinedSourceLowerRawCold : MarkedTowerRefinedSourceLowerRawContext :=
  ⟨markedTowerRefinedSourceRawContextCold,markedTowerRefinedSourceLowerStockCold⟩

/-- No supplied helper/cache oracle: the three modeled lower LRUs,
_cls/_pair helper dictionaries and local _dp memo start empty before the original all-order graph census. -/
theorem marked_tower_refined_source_lower_ENTIRE_cold_original_graph_count {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a=some b))
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) :
    let run := markedTowerRefinedSourceLowerMemoEvaluate cones focus ownerWidth cache valid markedTowerRefinedSourceLowerRawCold
    weightedTableObservation run.1 (fun output => layerRefinedProductionOutputTest key histogram (markedTowerRefinedSourceRawLift cache output))=
      layerRefinedProductionCacheCompleteSpec cones focus acyclic ownerWidth cache key histogram ∧
      MarkedTowerRefinedSourceRawMemoModels cones focus ownerWidth run.2.raw :=
  marked_tower_refined_source_lower_ENTIRE_original_graph_count cones focus acyclic ownerWidth cache valid _
    (marked_tower_refined_source_memo_ENTIRE_fresh_models cones focus ownerWidth _ _) key histogram

noncomputable def markedTowerRefinedSourceLowerMemoFocusDPTable {c : Nat} (focus : RootedFocusForest (Fin c))
    (physical : Nat) (present : Bool) (engine : MarkedTowerRefinedSourceClassEngineCache)
    (models : MarkedTowerRefinedSourceClassEngineModels engine) (lower : MarkedTowerRefinedSourceLowerStock) :
    FiniteWeightedTable MarkedTowerRefinedShapeCellKey×MarkedTowerRefinedSourceLowerRawContext :=
  markedTowerRefinedSourceLowerMemoEvaluate (finListing c) focus.val
    (layerRefinedProductionCacheRemaining (finListing c) (layerRefinedProductionRootCache (Fin c) physical present))
    (layerRefinedProductionRootCache (Fin c) physical present)
    (layer_refined_production_raw_root_valid (finListing c) focus.val physical present)
    ⟨markedTowerRefinedSourceRawContextFresh engine models,lower⟩

/-- The actual root _dp call on an arbitrary rooted focus forest keeps
ALL exact raw keys/zeros/order and every independent physical observation. -/
theorem marked_tower_refined_source_lower_ENTIRE_original_focus_DP_observation {c : Nat}
    (focus : RootedFocusForest (Fin c)) (physical : Nat) (present : Bool)
    (engine : MarkedTowerRefinedSourceClassEngineCache) (models : MarkedTowerRefinedSourceClassEngineModels engine)
    (lower : MarkedTowerRefinedSourceLowerStock) (observe : MarkedTowerRefinedShapeCellKey → Int) :
    let run := markedTowerRefinedSourceLowerMemoFocusDPTable focus physical present engine models lower
    run.1=markedTowerRefinedSourceRawFocusDPTable focus physical present ∧
      weightedTableObservation run.1 observe=weightedTableObservation (markedTowerRefinedSourceFocusDPTable focus physical present) observe := by
  have sim := marked_tower_refined_source_lower_ENTIRE_memo_execution (finListing c) focus.val
    (layerRefinedProductionCacheRemaining (finListing c) (layerRefinedProductionRootCache (Fin c) physical present))
    (layerRefinedProductionRootCache (Fin c) physical present) (layer_refined_production_raw_root_valid (finListing c) focus.val physical present)
    ⟨markedTowerRefinedSourceRawContextFresh engine models,lower⟩
  have value : (markedTowerRefinedSourceLowerMemoFocusDPTable focus physical present engine models lower).1=
      markedTowerRefinedSourceRawFocusDPTable focus physical present :=
    (congrArg Prod.fst sim).trans (marked_tower_refined_source_memo_ENTIRE_original_focus_DP_value focus physical present engine models)
  refine ⟨value,?_⟩
  rw [value]
  exact marked_tower_refined_source_raw_ENTIRE_original_focus_DP_observation focus physical present observe

/-- _dp hits return the literal cached array and skip ALL lower calls. -/
theorem marked_tower_refined_source_lower_ENTIRE_memo_hit {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (context : MarkedTowerRefinedSourceLowerRawContext) (table : FiniteWeightedTable MarkedTowerRefinedShapeCellKey)
    (found : markedTowerSourceMemoFind (layerRefinedProductionEncodeCache cones cache) context.raw.memo=some table) :
    markedTowerRefinedSourceLowerMemoEvaluate cones focus ownerWidth cache valid context=(table,context) := by
  rw [markedTowerRefinedSourceLowerMemoEvaluate,found]

theorem marked_tower_refined_source_lower_ENTIRE_memo_stored {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (context : MarkedTowerRefinedSourceLowerRawContext) :
    let run := markedTowerRefinedSourceLowerMemoEvaluate cones focus ownerWidth cache valid context
    markedTowerSourceMemoFind (layerRefinedProductionEncodeCache cones cache) run.2.raw.memo=some run.1 := by
  have sim := marked_tower_refined_source_lower_ENTIRE_memo_execution cones focus ownerWidth cache valid context
  have value := congrArg Prod.fst sim
  have state := congrArg Prod.snd sim
  dsimp only at value state ⊢
  rw [value,state]
  exact marked_tower_refined_source_memo_ENTIRE_returned_stored cones focus ownerWidth cache valid context.raw

theorem marked_tower_refined_source_lower_ENTIRE_memo_repeat {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (context : MarkedTowerRefinedSourceLowerRawContext) :
    let run := markedTowerRefinedSourceLowerMemoEvaluate cones focus ownerWidth cache valid context
    markedTowerRefinedSourceLowerMemoEvaluate cones focus ownerWidth cache valid run.2=run :=
  marked_tower_refined_source_lower_ENTIRE_memo_hit cones focus ownerWidth cache valid _ _
    (marked_tower_refined_source_lower_ENTIRE_memo_stored cones focus ownerWidth cache valid context)

end ReducibleFlow.Formal

-- FR613: five lower LRUs through native-reference shape/solve census; literal child population/order bridge and mismatch witness.
set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Global stock: the three recursive-DP helper LRUs plus the genuine
focus-data and mask LRUs. Shape generation/aut recursion are NOT replaced
with a cache of final pure native values; their literal bridge is open. -/
structure MarkedTowerRefinedSourceLowerShapeStock where
  scalar : MarkedTowerRefinedSourceLowerStock
  focusData : MarkedTowerRefinedSourceLowerLRU LayerFocusShapeCode (List Int×MarkedTowerRefinedSourceFourCounts)
    markedTowerRefinedSourceShapeFocusData
  masks : MarkedTowerRefinedSourceLowerLRU (Nat×Nat) (List Nat)
    (fun key => markedTowerRefinedSourceMasksOfSize key.1 key.2)

def markedTowerRefinedSourceLowerShapeStockCold : MarkedTowerRefinedSourceLowerShapeStock :=
  ⟨markedTowerRefinedSourceLowerStockCold,markedTowerRefinedSourceLowerCold _ _ _,markedTowerRefinedSourceLowerCold _ _ _⟩

noncomputable def markedTowerRefinedSourceLowerFocusData (code : LayerFocusShapeCode)
    (stock : MarkedTowerRefinedSourceLowerShapeStock) :
    (List Int×MarkedTowerRefinedSourceFourCounts)×MarkedTowerRefinedSourceLowerShapeStock :=
  let run := markedTowerRefinedSourceLowerQuery code stock.focusData
  (run.1,{stock with focusData:=run.2})

noncomputable def markedTowerRefinedSourceLowerMasks (n k : Nat) (stock : MarkedTowerRefinedSourceLowerShapeStock) :
    List Nat×MarkedTowerRefinedSourceLowerShapeStock :=
  let run := markedTowerRefinedSourceLowerQuery (n,k) stock.masks
  (run.1,{stock with masks:=run.2})

theorem marked_tower_refined_source_lower_shape_ENTIRE_focus_data (code : LayerFocusShapeCode)
    (stock : MarkedTowerRefinedSourceLowerShapeStock) :
    (markedTowerRefinedSourceLowerFocusData code stock).1=markedTowerRefinedSourceShapeFocusData code :=
  marked_tower_refined_source_lower_ENTIRE_query _ _

theorem marked_tower_refined_source_lower_shape_ENTIRE_masks (n k : Nat) (stock : MarkedTowerRefinedSourceLowerShapeStock) :
    (markedTowerRefinedSourceLowerMasks n k stock).1=markedTowerRefinedSourceMasksOfSize n k :=
  marked_tower_refined_source_lower_ENTIRE_query _ _

/-- The raw engine's lifetime is separate from all five global lower
LRUs. A fresh local memo per shape must retain every global helper row. -/
structure MarkedTowerRefinedSourceLowerShapeContext where
  raw : MarkedTowerRefinedSourceRawContext
  global : MarkedTowerRefinedSourceLowerShapeStock

noncomputable def markedTowerRefinedSourceLowerNativeShapeLoop (c physical : Nat) (present : Bool) :
    List (LayerFocusShapeGeneratedCode (c+1)) → MarkedTowerRefinedShapeGroups →
      MarkedTowerRefinedSourceLowerShapeContext → MarkedTowerRefinedShapeGroups×MarkedTowerRefinedSourceLowerShapeContext
  | [],prior,context => (prior,context)
  | code::codes,prior,context =>
    let focused := markedTowerRefinedSourceLowerFocusData code.val context.global
    let run := markedTowerRefinedSourceLowerMemoFocusDPTable (markedTowerRefinedSourceDFSForest code.val code.property)
      physical present context.raw.engine context.raw.engineModels focused.2.scalar
    let counts := focused.1.2
    let multiplier := (Factorial counts.1*Factorial counts.2.1*Factorial counts.2.2.1*Factorial counts.2.2.2)/
      layerFocusShapeAutomorphismWeight code.val
    let groups := markedTowerRefinedSourceOrderedGroupAdd counts (multiplier : Int) run.1 prior
    markedTowerRefinedSourceLowerNativeShapeLoop c physical present codes groups
      ⟨run.2.raw,{focused.2 with scalar:=run.2.lower}⟩

/-- Exact native-order shape engine simulation, including shared
helpers and fresh _dp memos. Native shape enumeration is the REFERENCE
order; this theorem does not assert it is Python's tuple-sorted order. -/
theorem marked_tower_refined_source_lower_shape_ENTIRE_native_loop (c physical : Nat) (present : Bool)
    (codes : List (LayerFocusShapeGeneratedCode (c+1))) (prior : MarkedTowerRefinedShapeGroups)
    (context : MarkedTowerRefinedSourceLowerShapeContext) :
    let run := markedTowerRefinedSourceLowerNativeShapeLoop c physical present codes prior context
    (run.1,run.2.raw)=markedTowerRefinedSourceRawOuterShapeLoop c physical present codes prior context.raw := by
  induction codes generalizing prior context with
  | nil => rfl
  | cons code codes ih =>
    have simulation := marked_tower_refined_source_lower_ENTIRE_memo_execution (finListing c)
      (markedTowerRefinedSourceDFSForest code.val code.property).val
      (layerRefinedProductionCacheRemaining (finListing c) (layerRefinedProductionRootCache (Fin c) physical present))
      (layerRefinedProductionRootCache (Fin c) physical present)
      (layer_refined_production_raw_root_valid (finListing c) (markedTowerRefinedSourceDFSForest code.val code.property).val physical present)
      ⟨markedTowerRefinedSourceRawContextFresh context.raw.engine context.raw.engineModels,
        (markedTowerRefinedSourceLowerFocusData code.val context.global).2.scalar⟩
    have value := congrArg Prod.fst simulation
    have state := congrArg Prod.snd simulation
    dsimp only at value state
    dsimp only [markedTowerRefinedSourceLowerNativeShapeLoop]
    rw [ih]
    dsimp only [markedTowerRefinedSourceLowerMemoFocusDPTable]
    rw [value,state,marked_tower_refined_source_lower_shape_ENTIRE_focus_data]
    rfl

noncomputable def markedTowerRefinedSourceLowerNativeGroupsEngine (key : MarkedTowerRefinedShapeCacheKey)
    (context : MarkedTowerRefinedSourceLowerShapeContext) :
    MarkedTowerRefinedShapeGroups×MarkedTowerRefinedSourceLowerShapeContext :=
  if key.1=0 then
    let run := markedTowerRefinedSourceLowerMemoFocusDPTable
      (markedTowerRefinedSourceDFSForest markedTowerRefinedSourceC0Shape.val markedTowerRefinedSourceC0Shape.property)
      (key.2.1-bitValue key.2.2) key.2.2 context.raw.engine context.raw.engineModels context.global.scalar
    ([((0,0,0,0),run.1)],⟨run.2.raw,{context.global with scalar:=run.2.lower}⟩)
  else markedTowerRefinedSourceLowerNativeShapeLoop key.1 (key.2.1-bitValue key.2.2) key.2.2
    (layerFocusShapeGeneratedCodeListing (key.1+1)).elements [] context

theorem marked_tower_refined_source_lower_shape_ENTIRE_native_groups_engine (key : MarkedTowerRefinedShapeCacheKey)
    (context : MarkedTowerRefinedSourceLowerShapeContext) :
    let run := markedTowerRefinedSourceLowerNativeGroupsEngine key context
    (run.1,run.2.raw)=markedTowerRefinedSourceRawOuterGroupsEngine key context.raw := by
  unfold markedTowerRefinedSourceLowerNativeGroupsEngine markedTowerRefinedSourceRawOuterGroupsEngine
  split
  · have simulation := marked_tower_refined_source_lower_ENTIRE_memo_execution (finListing 0)
      (markedTowerRefinedSourceDFSForest markedTowerRefinedSourceC0Shape.val markedTowerRefinedSourceC0Shape.property).val
      (layerRefinedProductionCacheRemaining (finListing 0) (layerRefinedProductionRootCache (Fin 0) (key.2.1-bitValue key.2.2) key.2.2))
      (layerRefinedProductionRootCache (Fin 0) (key.2.1-bitValue key.2.2) key.2.2)
      (layer_refined_production_raw_root_valid (finListing 0)
        (markedTowerRefinedSourceDFSForest markedTowerRefinedSourceC0Shape.val markedTowerRefinedSourceC0Shape.property).val
        (key.2.1-bitValue key.2.2) key.2.2)
      ⟨markedTowerRefinedSourceRawContextFresh context.raw.engine context.raw.engineModels,context.global.scalar⟩
    have value := congrArg Prod.fst simulation
    have state := congrArg Prod.snd simulation
    dsimp only at value state ⊢
    simp only [markedTowerRefinedSourceLowerMemoFocusDPTable,markedTowerRefinedSourceRawMemoFocusDPTable]
    rw [value,state]
  · exact marked_tower_refined_source_lower_shape_ENTIRE_native_loop _ _ _ _ [] context

/-- Genuine masks LRU query INSIDE each ordered group. The immediately
returned mask tuple controls all cell writes before the next group call. -/
noncomputable def markedTowerRefinedSourceLowerSolveLoop (c allowed : Nat) :
    MarkedTowerRefinedShapeGroups → FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey →
      MarkedTowerRefinedSourceLowerShapeStock →
        FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey×MarkedTowerRefinedSourceLowerShapeStock
  | [],prior,stock => (prior,stock)
  | group::groups,prior,stock =>
    let masks := markedTowerRefinedSourceLowerMasks c (group.1.2.2.1+group.1.2.2.2) stock
    let rows := masks.1.flatMap (markedTowerRefinedSourceIntegerMaskCell c allowed group)
    markedTowerRefinedSourceLowerSolveLoop c allowed groups (markedTowerSourceOrderedCellLoop 1 rows prior) masks.2

theorem marked_tower_refined_source_lower_shape_ENTIRE_solve_loop (c allowed : Nat) (groups : MarkedTowerRefinedShapeGroups)
    (prior : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey) (stock : MarkedTowerRefinedSourceLowerShapeStock) :
    (markedTowerRefinedSourceLowerSolveLoop c allowed groups prior stock).1=
      markedTowerSourceOrderedCellLoop 1 (markedTowerRefinedSourceCombinationSolveRows c allowed groups) prior := by
  induction groups generalizing prior stock with
  | nil => rfl
  | cons group groups ih =>
    simp only [markedTowerRefinedSourceLowerSolveLoop,ih,marked_tower_refined_source_lower_shape_ENTIRE_masks,
      markedTowerRefinedSourceCombinationSolveRows,List.flatMap_cons,marked_tower_source_cell_loop_ENTIRE_append]

noncomputable def markedTowerRefinedSourceLowerNativeSolveEngine (key : MarkedTowerAssemblyCacheKey)
    (context : MarkedTowerRefinedSourceLowerShapeContext) :
    FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey×MarkedTowerRefinedSourceLowerShapeContext :=
  let groups := markedTowerRefinedSourceLowerNativeGroupsEngine (key.1,key.2.1,key.2.2.2) context
  let solved := markedTowerRefinedSourceLowerSolveLoop key.1 key.2.2.1 groups.1 [] groups.2.global
  (solved.1,{groups.2 with global:=solved.2})

theorem marked_tower_refined_source_lower_shape_ENTIRE_native_solve_engine (key : MarkedTowerAssemblyCacheKey)
    (context : MarkedTowerRefinedSourceLowerShapeContext) :
    let run := markedTowerRefinedSourceLowerNativeSolveEngine key context
    (run.1,run.2.raw)=markedTowerRefinedSourceRawOuterSolveEngine key context.raw := by
  have groups := marked_tower_refined_source_lower_shape_ENTIRE_native_groups_engine (key.1,key.2.1,key.2.2.2) context
  have value := congrArg Prod.fst groups
  have state := congrArg Prod.snd groups
  dsimp only at value state
  dsimp only [markedTowerRefinedSourceLowerNativeSolveEngine,markedTowerRefinedSourceRawOuterSolveEngine]
  rw [marked_tower_refined_source_lower_shape_ENTIRE_solve_loop,value,state]
  rfl

/-- The SAME five-lower-LRU native-reference shape/solve execution has
the ENTIRE independent original physical assembly/escape census. Literal
Python shape order and recursive shape/aut LRUs remain separate gates. -/
theorem marked_tower_refined_source_lower_shape_ENTIRE_original_physical_census
    (c f allowed : Nat) (ret : Option (Fin f)) (context : MarkedTowerRefinedSourceLowerShapeContext)
    (observe : MarkedTowerRefinedAssemblyRawKey → Int) :
    weightedTableObservation (markedTowerRefinedSourceLowerNativeSolveEngine (c,f,allowed,ret.isSome) context).1 observe=
      ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.map
        (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements.map
          (fun escape => observe (markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape))).sum)).sum := by
  have value := congrArg Prod.fst (marked_tower_refined_source_lower_shape_ENTIRE_native_solve_engine (c,f,allowed,ret.isSome) context)
  dsimp only at value
  rw [value]
  exact marked_tower_refined_source_raw_outer_ENTIRE_original_physical_census c f allowed ret context.raw observe


noncomputable def markedTowerRefinedSourceLowerShapeContextCold : MarkedTowerRefinedSourceLowerShapeContext :=
  ⟨markedTowerRefinedSourceRawContextCold,markedTowerRefinedSourceLowerShapeStockCold⟩

theorem marked_tower_refined_source_lower_shape_ENTIRE_cold_original_physical_census
    (c f allowed : Nat) (ret : Option (Fin f)) (observe : MarkedTowerRefinedAssemblyRawKey → Int) :
    weightedTableObservation (markedTowerRefinedSourceLowerNativeSolveEngine (c,f,allowed,ret.isSome)
      markedTowerRefinedSourceLowerShapeContextCold).1 observe=
      ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.map
        (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements.map
          (fun escape => observe (markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape))).sum)).sum :=
  marked_tower_refined_source_lower_shape_ENTIRE_original_physical_census c f allowed ret _ observe

/-- The genuine c=0 group route skips BOTH focus-data and mask LRUs;
only its direct empty-focus DP may update the three scalar helper LRUs. -/
theorem marked_tower_refined_source_lower_shape_ENTIRE_C0_skips_focus_masks (f : Nat) (present : Bool)
    (context : MarkedTowerRefinedSourceLowerShapeContext) :
    let run := markedTowerRefinedSourceLowerNativeGroupsEngine (0,f,present) context
    run.2.global.focusData=context.global.focusData ∧ run.2.global.masks=context.global.masks := by
  exact ⟨rfl,rfl⟩

theorem marked_tower_refined_source_lower_shape_ENTIRE_solve_retains_independent (c allowed : Nat)
    (groups : MarkedTowerRefinedShapeGroups) (prior : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey)
    (stock : MarkedTowerRefinedSourceLowerShapeStock) :
    let run := markedTowerRefinedSourceLowerSolveLoop c allowed groups prior stock
    run.2.scalar=stock.scalar ∧ run.2.focusData=stock.focusData := by
  induction groups generalizing prior stock with
  | nil => exact ⟨rfl,rfl⟩
  | cons group groups ih =>
    dsimp only [markedTowerRefinedSourceLowerSolveLoop]
    exact ih _ _

theorem marked_tower_refined_source_lower_shape_ENTIRE_native_loop_retains_masks (c physical : Nat) (present : Bool)
    (codes : List (LayerFocusShapeGeneratedCode (c+1))) (prior : MarkedTowerRefinedShapeGroups)
    (context : MarkedTowerRefinedSourceLowerShapeContext) :
    (markedTowerRefinedSourceLowerNativeShapeLoop c physical present codes prior context).2.global.masks=context.global.masks := by
  induction codes generalizing prior context with
  | nil => rfl
  | cons code codes ih =>
    dsimp only [markedTowerRefinedSourceLowerNativeShapeLoop]
    exact ih _ _

/-- Literal remaining/start recursion in Python's rooted-shape helper,
written with the current suffix: choose its first child repeatedly,
then move to the next start, breaking if its size exceeds remaining.
This is deliberately separate from the native multiplicity enumerator. -/
def markedTowerRefinedSourceLiteralShapeChildren (remaining : Nat) (pool : List LayerFocusShapeCode) :
    List (List LayerFocusShapeCode) :=
  if remaining=0 then [[]] else
    match pool with
    | [] => []
    | child::later =>
      if layerFocusShapeSize child≤remaining then
        (markedTowerRefinedSourceLiteralShapeChildren (remaining-layerFocusShapeSize child) (child::later)).map (child:: ·)++
          markedTowerRefinedSourceLiteralShapeChildren remaining later
      else []
termination_by remaining+pool.length
decreasing_by
  all_goals simp_wf
  all_goals have positive := layer_focus_shape_size_positive child; omega

/-- All literal source child lists lie in the independent native
size-budget stock. This is soundness for every pool/budget, not an
assertion of equal source order or whole-generator completeness. -/
theorem marked_tower_refined_source_lower_shape_ENTIRE_literal_children_sound
    (remaining : Nat) (pool children : List LayerFocusShapeCode)
    (member : children∈markedTowerRefinedSourceLiteralShapeChildren remaining pool) :
    children∈layerFocusShapeChildMultisets pool remaining := by
  have all : ∀ fuel remaining pool, remaining+pool.length=fuel → ∀ children,
      children∈markedTowerRefinedSourceLiteralShapeChildren remaining pool →
      children∈layerFocusShapeChildMultisets pool remaining := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro remaining pool count children member
      rw [markedTowerRefinedSourceLiteralShapeChildren.eq_def] at member
      by_cases zero : remaining=0
      · rw [ite_eq_left zero] at member
        have empty := List.mem_singleton.mp member
        subst children
        subst remaining
        apply (layer_focus_shape_child_multisets_mem pool 0 []).mpr
        refine ⟨?_,rfl⟩
        clear count
        induction pool with
        | nil => rfl
        | cons child later tail => exact ⟨0,[],rfl,tail⟩
      · rw [ite_eq_right zero] at member
        cases pool with
        | nil => cases member
        | cons child later =>
          dsimp only at member
          by_cases fits : layerFocusShapeSize child≤remaining
          · rw [ite_eq_left fits] at member
            rcases List.mem_append.mp member with first | rest
            · obtain ⟨tail,tailMember,same⟩ := List.mem_map.mp first
              subst children
              have positive := layer_focus_shape_size_positive child
              have inside := ih (remaining-layerFocusShapeSize child+(child::later).length)
                (by simp only [List.length_cons] at count ⊢; omega)
                (remaining-layerFocusShapeSize child) (child::later) rfl tail tailMember
              obtain ⟨ordered,size⟩ := (layer_focus_shape_child_multisets_mem _ _ _).mp inside
              obtain ⟨n,finish,equal,finishOrdered⟩ := ordered
              apply (layer_focus_shape_child_multisets_mem _ _ _).mpr
              constructor
              · refine ⟨n+1,finish,?_,finishOrdered⟩
                rw [equal,List.replicate_succ]
                rfl
              · simp only [layerFocusShapeChildrenSize]
                omega
            · have inside := ih (remaining+later.length) (by simp only [List.length_cons] at count; omega)
                remaining later rfl children rest
              obtain ⟨ordered,size⟩ := (layer_focus_shape_child_multisets_mem _ _ _).mp inside
              exact (layer_focus_shape_child_multisets_mem _ _ _).mpr ⟨⟨0,children,rfl,ordered⟩,size⟩
          · rw [ite_eq_right fits] at member
            cases member
  exact all (remaining+pool.length) remaining pool rfl children member

/-- Diagnostic kernel witness: the native stock order cannot be
substituted for the literal source recursion even at the first two-shape
size. This is NOT a finite-order substitute for the missing all-order
normalization/recursive-LRU/source bridge. -/
theorem marked_tower_refined_source_lower_shape_native_literal_order_mismatch :
    let leaf := LayerFocusShapeCode.node []
    let stem := LayerFocusShapeCode.node [leaf]
    let star := LayerFocusShapeCode.node [leaf,leaf]
    let chain := LayerFocusShapeCode.node [stem]
    layerFocusShapeCodes 3=[chain,star] ∧
      (markedTowerRefinedSourceLiteralShapeChildren 2 [leaf,stem]).map LayerFocusShapeCode.node=[star,chain] ∧
      layerFocusShapeCodes 3≠(markedTowerRefinedSourceLiteralShapeChildren 2 [leaf,stem]).map LayerFocusShapeCode.node := by
  let leaf := LayerFocusShapeCode.node []
  let stem := LayerFocusShapeCode.node [leaf]
  let star := LayerFocusShapeCode.node [leaf,leaf]
  let chain := LayerFocusShapeCode.node [stem]
  have native : layerFocusShapeCodes 3=[chain,star] := by decide
  have source : (markedTowerRefinedSourceLiteralShapeChildren 2 [leaf,stem]).map LayerFocusShapeCode.node=[star,chain] := by
    simp [markedTowerRefinedSourceLiteralShapeChildren.eq_def,leaf,stem,star,chain,layerFocusShapeSize,layerFocusShapeChildrenSize]
  refine ⟨native,source,fun same => ?_⟩
  have different : [chain,star]≠[star,chain] := by decide
  exact different (native.symm.trans (same.trans source))


/-- Completeness of the literal start-index recursion on every pool
sorted by subtree size, as the actual source pool is after sorting. -/
theorem marked_tower_refined_source_lower_shape_ENTIRE_literal_children_complete
    (remaining : Nat) (pool children : List LayerFocusShapeCode)
    (sorted : pool.Pairwise (fun first second => layerFocusShapeSize first≤layerFocusShapeSize second))
    (member : children∈layerFocusShapeChildMultisets pool remaining) :
    children∈markedTowerRefinedSourceLiteralShapeChildren remaining pool := by
  have all : ∀ fuel remaining pool, remaining+pool.length=fuel →
      pool.Pairwise (fun first second => layerFocusShapeSize first≤layerFocusShapeSize second) → ∀ children,
      children∈layerFocusShapeChildMultisets pool remaining →
      children∈markedTowerRefinedSourceLiteralShapeChildren remaining pool := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro remaining pool count sorted children member
      have facts := (layer_focus_shape_child_multisets_mem pool remaining children).mp member
      rw [markedTowerRefinedSourceLiteralShapeChildren.eq_def]
      by_cases zero : remaining=0
      · rw [ite_eq_left zero]
        apply List.mem_singleton.mpr
        cases children with
        | nil => rfl
        | cons child later =>
          have positive := layer_focus_shape_size_positive child
          have size := facts.2
          simp only [layerFocusShapeChildrenSize] at size
          omega
      · rw [ite_eq_right zero]
        cases pool with
        | nil =>
          have empty := facts.1
          subst children
          have size := facts.2
          change 0=remaining at size
          omega
        | cons child later =>
          dsimp only
          have ordered := List.pairwise_cons.mp sorted
          by_cases fits : layerFocusShapeSize child≤remaining
          · rw [ite_eq_left fits]
            obtain ⟨n,finish,equal,finishOrdered⟩ := facts.1
            cases n with
            | zero =>
              simp only [List.replicate_zero,List.nil_append] at equal
              subst children
              apply List.mem_append_right
              apply ih (remaining+later.length) (by simp only [List.length_cons] at count; omega) remaining later rfl ordered.2
              exact (layer_focus_shape_child_multisets_mem _ _ _).mpr ⟨finishOrdered,facts.2⟩
            | succ n =>
              let tail := List.replicate n child++finish
              have shape : children=child::tail := by simpa only [List.replicate_succ,List.cons_append] using equal
              have tailSize : layerFocusShapeChildrenSize tail=remaining-layerFocusShapeSize child := by
                have size := facts.2
                rw [shape] at size
                simp only [layerFocusShapeChildrenSize] at size
                omega
              have tailMember : tail∈layerFocusShapeChildMultisets (child::later) (remaining-layerFocusShapeSize child) :=
                (layer_focus_shape_child_multisets_mem _ _ _).mpr ⟨⟨n,finish,rfl,finishOrdered⟩,tailSize⟩
              have positive := layer_focus_shape_size_positive child
              have recurse := ih (remaining-layerFocusShapeSize child+(child::later).length)
                (by simp only [List.length_cons] at count ⊢; omega)
                (remaining-layerFocusShapeSize child) (child::later) rfl sorted tail tailMember
              exact List.mem_append_left _ (List.mem_map.mpr ⟨tail,recurse,shape.symm⟩)
          · rw [ite_eq_right fits]
            exfalso
            cases children with
            | nil => have size := facts.2; change 0=remaining at size; omega
            | cons first rest =>
              have support := layer_focus_shape_pool_children_support (child::later) (first::rest) facts.1 first List.mem_cons_self
              have minimum : layerFocusShapeSize child≤layerFocusShapeSize first := by
                rcases List.mem_cons.mp support with equal | other
                · rw [equal]
                  exact Nat.le_refl _
                · exact ordered.1 first other
              have size := facts.2
              simp only [layerFocusShapeChildrenSize] at size
              omega
  exact all (remaining+pool.length) remaining pool rfl sorted children member

/-- Both literal/native population maps are identity on the ENTIRE
child list. Order is kept distinct and all source breaks are accounted for. -/
theorem marked_tower_refined_source_lower_shape_ENTIRE_literal_children_population
    (remaining : Nat) (pool children : List LayerFocusShapeCode)
    (sorted : pool.Pairwise (fun first second => layerFocusShapeSize first≤layerFocusShapeSize second)) :
    children∈markedTowerRefinedSourceLiteralShapeChildren remaining pool ↔ children∈layerFocusShapeChildMultisets pool remaining :=
  ⟨marked_tower_refined_source_lower_shape_ENTIRE_literal_children_sound remaining pool children,
    marked_tower_refined_source_lower_shape_ENTIRE_literal_children_complete remaining pool children sorted⟩

/-- Every literal source tuple occurs once. No finite-prefix check or
postprocessing deduplication supplies the multiplicity. -/
theorem marked_tower_refined_source_lower_shape_ENTIRE_literal_children_nodup
    (remaining : Nat) (pool : List LayerFocusShapeCode) (distinct : pool.Nodup) :
    (markedTowerRefinedSourceLiteralShapeChildren remaining pool).Nodup := by
  have all : ∀ fuel remaining pool, remaining+pool.length=fuel → pool.Nodup →
      (markedTowerRefinedSourceLiteralShapeChildren remaining pool).Nodup := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro remaining pool count distinct
      rw [markedTowerRefinedSourceLiteralShapeChildren.eq_def]
      by_cases zero : remaining=0
      · rw [ite_eq_left zero]
        exact List.nodup_cons.mpr ⟨by simp,List.nodup_nil⟩
      · rw [ite_eq_right zero]
        cases pool with
        | nil => exact List.nodup_nil
        | cons child later =>
          dsimp only
          by_cases fits : layerFocusShapeSize child≤remaining
          · rw [ite_eq_left fits]
            have positive := layer_focus_shape_size_positive child
            have left := ih (remaining-layerFocusShapeSize child+(child::later).length)
              (by simp only [List.length_cons] at count ⊢; omega)
              (remaining-layerFocusShapeSize child) (child::later) rfl distinct
            have right := ih (remaining+later.length) (by simp only [List.length_cons] at count; omega)
              remaining later rfl (List.nodup_cons.mp distinct).2
            apply List.nodup_append.mpr
            refine ⟨List.Pairwise.map (fun tail => child::tail)
              (fun _ _ different same => different (List.cons.inj same).2) left,right,?_⟩
            intro first firstMember second secondMember same
            obtain ⟨tail,_,shape⟩ := List.mem_map.mp firstMember
            have secondNative := marked_tower_refined_source_lower_shape_ENTIRE_literal_children_sound remaining later second secondMember
            have secondOrdered := ((layer_focus_shape_child_multisets_mem _ _ _).mp secondNative).1
            have contains : child∈second := by rw [←same,←shape]; exact List.mem_cons_self
            exact (List.nodup_cons.mp distinct).1 (layer_focus_shape_pool_children_support later second secondOrdered child contains)
          · rw [ite_eq_right fits]
            exact List.nodup_nil
  exact all (remaining+pool.length) remaining pool rfl distinct


/-- Exact all-order enumeration bridge for the SAME independent sorted
pool: literal recursion and native multiplicity enumeration differ only
by a proved permutation, with every multiplicity retained. -/
theorem marked_tower_refined_source_lower_shape_ENTIRE_literal_children_permutation
    (remaining : Nat) (pool : List LayerFocusShapeCode) (distinct : pool.Nodup)
    (sorted : pool.Pairwise (fun first second => layerFocusShapeSize first≤layerFocusShapeSize second)) :
    (markedTowerRefinedSourceLiteralShapeChildren remaining pool).Perm (layerFocusShapeChildMultisets pool remaining) :=
  (List.perm_ext_iff_of_nodup
    (marked_tower_refined_source_lower_shape_ENTIRE_literal_children_nodup remaining pool distinct)
    (layer_focus_shape_child_multisets_nodup pool distinct remaining)).mpr
      (fun children => marked_tower_refined_source_lower_shape_ENTIRE_literal_children_population remaining pool children sorted)

/-- The entire literal child-choice population has the independent
native count, without substituting native order or deduplicating output. -/
theorem marked_tower_refined_source_lower_shape_ENTIRE_literal_children_count
    (remaining : Nat) (pool : List LayerFocusShapeCode) (distinct : pool.Nodup)
    (sorted : pool.Pairwise (fun first second => layerFocusShapeSize first≤layerFocusShapeSize second)) :
    (markedTowerRefinedSourceLiteralShapeChildren remaining pool).length=(layerFocusShapeChildMultisets pool remaining).length :=
  (marked_tower_refined_source_lower_shape_ENTIRE_literal_children_permutation remaining pool distinct sorted).length_eq

def markedTowerRefinedSourceLiteralChildPopulationLabels (remaining : Nat) (pool : List LayerFocusShapeCode)
    (sorted : pool.Pairwise (fun first second => layerFocusShapeSize first≤layerFocusShapeSize second)) :
    LabelIso {children // children∈markedTowerRefinedSourceLiteralShapeChildren remaining pool}
      {children // children∈layerFocusShapeChildMultisets pool remaining} where
  forward children := ⟨children.val,marked_tower_refined_source_lower_shape_ENTIRE_literal_children_sound remaining pool children.val children.property⟩
  backward children := ⟨children.val,marked_tower_refined_source_lower_shape_ENTIRE_literal_children_complete remaining pool children.val sorted children.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

/-- EVERY cached focus-data coordinate is the actual DFS parent vector
and independent four physical populations used by the DP and multiplier. -/
theorem marked_tower_refined_source_lower_shape_ENTIRE_cached_focus_coordinates
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈layerFocusShapeCodes (c+1))
    (stock : MarkedTowerRefinedSourceLowerShapeStock) :
    (markedTowerRefinedSourceLowerFocusData code stock).1=
      (markedTowerRefinedSourceFocusParents (markedTowerRefinedSourceShapeFocus code generated),markedTowerRefinedSourceShapeCounts code) :=
  (marked_tower_refined_source_lower_shape_ENTIRE_focus_data code stock).trans
    (marked_tower_refined_source_DFS_ENTIRE_actual_focus_data code generated)

theorem marked_tower_refined_source_lower_shape_ENTIRE_focus_stored (code : LayerFocusShapeCode)
    (stock : MarkedTowerRefinedSourceLowerShapeStock) :
    let run := markedTowerRefinedSourceLowerFocusData code stock
    markedTowerSourceMemoFind code run.2.focusData.rows=some run.1 :=
  marked_tower_refined_source_lower_ENTIRE_query_stored _ _

theorem marked_tower_refined_source_lower_shape_ENTIRE_masks_stored (n k : Nat)
    (stock : MarkedTowerRefinedSourceLowerShapeStock) :
    let run := markedTowerRefinedSourceLowerMasks n k stock
    markedTowerSourceMemoFind (n,k) run.2.masks.rows=some run.1 :=
  marked_tower_refined_source_lower_ENTIRE_query_stored _ _

end ReducibleFlow.Formal

-- FR614: actual recursive tuple-shape LRU, sorted/tagged source word and BOTH whole rooted-tree population inverses/counts.
set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

mutual
/-- Literal Python tuple comparison: compare successive child tuples,
using the shorter tuple first when one is a prefix. -/
def markedTowerRefinedSourceTupleShapeLT : LayerFocusShapeCode → LayerFocusShapeCode → Bool
  | .node first,.node second => markedTowerRefinedSourceTupleChildrenLT first second

def markedTowerRefinedSourceTupleChildrenLT : List LayerFocusShapeCode → List LayerFocusShapeCode → Bool
  | [],[] => false
  | [],_::_ => true
  | _::_,[] => false
  | first::rest,second::other =>
    if first=second then markedTowerRefinedSourceTupleChildrenLT rest other
    else markedTowerRefinedSourceTupleShapeLT first second
end

theorem marked_tower_refined_source_tuple_shape_ENTIRE_irreflexive (first : LayerFocusShapeCode) :
    markedTowerRefinedSourceTupleShapeLT first first=false := by
  refine LayerFocusShapeCode.rec
    (motive_1:=fun code => markedTowerRefinedSourceTupleShapeLT code code=false)
    (motive_2:=fun codes => markedTowerRefinedSourceTupleChildrenLT codes codes=false)
    ?_ ?_ ?_ first
  · intro children ih; exact ih
  · rfl
  · intro child later first tail
    simpa only [markedTowerRefinedSourceTupleChildrenLT,ite_true] using tail

theorem marked_tower_refined_source_tuple_shape_ENTIRE_asymmetric (first second : LayerFocusShapeCode)
    (less : markedTowerRefinedSourceTupleShapeLT first second=true) :
    markedTowerRefinedSourceTupleShapeLT second first=false := by
  have all := LayerFocusShapeCode.rec
    (motive_1:=fun first => ∀ second,markedTowerRefinedSourceTupleShapeLT first second=true → markedTowerRefinedSourceTupleShapeLT second first=false)
    (motive_2:=fun first => ∀ second,markedTowerRefinedSourceTupleChildrenLT first second=true → markedTowerRefinedSourceTupleChildrenLT second first=false)
    (fun children ih second => by cases second with | node other => exact ih other)
    (fun second => by cases second <;> simp [markedTowerRefinedSourceTupleChildrenLT])
    (fun first rest firstIH tailIH second => by
      cases second with
      | nil => simp [markedTowerRefinedSourceTupleChildrenLT]
      | cons second other =>
        by_cases same : first=second
        · subst second
          simpa only [markedTowerRefinedSourceTupleChildrenLT,ite_true] using tailIH other
        · simpa only [markedTowerRefinedSourceTupleChildrenLT,ite_eq_right same,ite_eq_right (Ne.symm same)] using firstIH second)
    first
  exact all second less

theorem marked_tower_refined_source_tuple_shape_ENTIRE_trichotomy (first second : LayerFocusShapeCode) :
    markedTowerRefinedSourceTupleShapeLT first second=true ∨ first=second ∨ markedTowerRefinedSourceTupleShapeLT second first=true := by
  have all := LayerFocusShapeCode.rec
    (motive_1:=fun first => ∀ second,markedTowerRefinedSourceTupleShapeLT first second=true ∨ first=second ∨ markedTowerRefinedSourceTupleShapeLT second first=true)
    (motive_2:=fun first => ∀ second,markedTowerRefinedSourceTupleChildrenLT first second=true ∨ first=second ∨ markedTowerRefinedSourceTupleChildrenLT second first=true)
    (fun children ih second => by
      cases second with
      | node other => simpa only [markedTowerRefinedSourceTupleShapeLT,LayerFocusShapeCode.node.injEq] using ih other)
    (fun second => by cases second with | nil => exact Or.inr (Or.inl rfl) | cons _ _ => exact Or.inl rfl)
    (fun first rest firstIH tailIH second => by
      cases second with
      | nil => exact Or.inr (Or.inr rfl)
      | cons second other =>
        by_cases same : first=second
        · subst second
          rcases tailIH other with less | equal | greater
          · exact Or.inl (by simpa only [markedTowerRefinedSourceTupleChildrenLT,ite_true] using less)
          · exact Or.inr (Or.inl (congrArg (first:: ·) equal))
          · exact Or.inr (Or.inr (by simpa only [markedTowerRefinedSourceTupleChildrenLT,ite_true] using greater))
        · rcases firstIH second with less | equal | greater
          · exact Or.inl (by simpa only [markedTowerRefinedSourceTupleChildrenLT,ite_eq_right same] using less)
          · exact False.elim (same equal)
          · exact Or.inr (Or.inr (by simpa only [markedTowerRefinedSourceTupleChildrenLT,ite_eq_right (Ne.symm same)] using greater)))
    first
  exact all second

theorem marked_tower_refined_source_tuple_shape_ENTIRE_transitive (first second third : LayerFocusShapeCode)
    (ab : markedTowerRefinedSourceTupleShapeLT first second=true) (bc : markedTowerRefinedSourceTupleShapeLT second third=true) :
    markedTowerRefinedSourceTupleShapeLT first third=true := by
  have all := LayerFocusShapeCode.rec
    (motive_1:=fun first => ∀ second third,markedTowerRefinedSourceTupleShapeLT first second=true → markedTowerRefinedSourceTupleShapeLT second third=true → markedTowerRefinedSourceTupleShapeLT first third=true)
    (motive_2:=fun first => ∀ second third,markedTowerRefinedSourceTupleChildrenLT first second=true → markedTowerRefinedSourceTupleChildrenLT second third=true → markedTowerRefinedSourceTupleChildrenLT first third=true)
    (fun children ih second third => by cases second; cases third; exact ih _ _)
    (fun second third => by cases second <;> cases third <;> simp [markedTowerRefinedSourceTupleChildrenLT])
    (fun first rest firstIH tailIH second third => by
      cases second with
      | nil => simp [markedTowerRefinedSourceTupleChildrenLT]
      | cons second other =>
        cases third with
        | nil => simp [markedTowerRefinedSourceTupleChildrenLT]
        | cons third last =>
          intro ab bc
          by_cases firstSame : first=second
          · subst second
            simp only [markedTowerRefinedSourceTupleChildrenLT,ite_true] at ab
            by_cases lastSame : first=third
            · subst third
              simp only [markedTowerRefinedSourceTupleChildrenLT,ite_true] at bc ⊢
              exact tailIH other last ab bc
            · simpa only [markedTowerRefinedSourceTupleChildrenLT,ite_eq_right lastSame] using bc
          · simp only [markedTowerRefinedSourceTupleChildrenLT,ite_eq_right firstSame] at ab
            by_cases lastSame : second=third
            · subst third
              simpa only [markedTowerRefinedSourceTupleChildrenLT,ite_eq_right firstSame] using ab
            · simp only [markedTowerRefinedSourceTupleChildrenLT,ite_eq_right lastSame] at bc
              have ac := firstIH second third ab bc
              have different : first≠third := by
                intro equal
                subst third
                rw [marked_tower_refined_source_tuple_shape_ENTIRE_asymmetric first second ab] at bc
                cases bc
              simpa only [markedTowerRefinedSourceTupleChildrenLT,ite_eq_right different] using ac)
    first
  exact all second third ab bc

theorem marked_tower_refined_source_tuple_shape_ENTIRE_notLT_transitive (first second third : LayerFocusShapeCode)
    (ab : markedTowerRefinedSourceTupleShapeLT second first=false) (bc : markedTowerRefinedSourceTupleShapeLT third second=false) :
    markedTowerRefinedSourceTupleShapeLT third first=false := by
  cases value : markedTowerRefinedSourceTupleShapeLT third first with
  | false => rfl
  | true =>
    rcases marked_tower_refined_source_tuple_shape_ENTIRE_trichotomy third second with less | same | greater
    · rw [bc] at less; cases less
    · subst second; rw [ab] at value; cases value
    · have contradiction := marked_tower_refined_source_tuple_shape_ENTIRE_transitive second third first greater value
      rw [ab] at contradiction
      cases contradiction

/-- Actual smaller.sort(key=lambda z:(z[0],z[1])) comparison. -/
def markedTowerRefinedSourceTaggedShapeLE (first second : Nat×LayerFocusShapeCode) : Bool :=
  decide (first.1<second.1) ||
    (decide (first.1=second.1) && !markedTowerRefinedSourceTupleShapeLT second.2 first.2)

theorem marked_tower_refined_source_tagged_shape_ENTIRE_order_characterization (first second : Nat×LayerFocusShapeCode) :
    markedTowerRefinedSourceTaggedShapeLE first second=true ↔
      first.1≤second.1 ∧ (first.1=second.1 → markedTowerRefinedSourceTupleShapeLT second.2 first.2=false) := by
  simp only [markedTowerRefinedSourceTaggedShapeLE,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · rintro (less | ⟨same,ordered⟩)
    · exact ⟨by omega,fun equal => by omega⟩
    · exact ⟨by omega,fun _ => ordered⟩
  · rintro ⟨bounded,ordered⟩
    by_cases same : first.1=second.1
    · exact Or.inr ⟨same,ordered same⟩
    · exact Or.inl (by omega)

theorem marked_tower_refined_source_tagged_shape_ENTIRE_order_transitive (first second third : Nat×LayerFocusShapeCode)
    (ab : markedTowerRefinedSourceTaggedShapeLE first second=true) (bc : markedTowerRefinedSourceTaggedShapeLE second third=true) :
    markedTowerRefinedSourceTaggedShapeLE first third=true := by
  have firstInfo := (marked_tower_refined_source_tagged_shape_ENTIRE_order_characterization first second).mp ab
  have secondInfo := (marked_tower_refined_source_tagged_shape_ENTIRE_order_characterization second third).mp bc
  apply (marked_tower_refined_source_tagged_shape_ENTIRE_order_characterization first third).mpr
  refine ⟨Nat.le_trans firstInfo.1 secondInfo.1,?_⟩
  intro same
  have left : first.1=second.1 := by omega
  have right : second.1=third.1 := by omega
  exact marked_tower_refined_source_tuple_shape_ENTIRE_notLT_transitive first.2 second.2 third.2 (firstInfo.2 left) (secondInfo.2 right)

theorem marked_tower_refined_source_tagged_shape_ENTIRE_order_total (first second : Nat×LayerFocusShapeCode) :
    (markedTowerRefinedSourceTaggedShapeLE first second || markedTowerRefinedSourceTaggedShapeLE second first)=true := by
  rw [Bool.or_eq_true]
  by_cases smaller : first.1<second.1
  · exact Or.inl ((marked_tower_refined_source_tagged_shape_ENTIRE_order_characterization first second).mpr ⟨by omega,fun same => by omega⟩)
  · by_cases larger : second.1<first.1
    · exact Or.inr ((marked_tower_refined_source_tagged_shape_ENTIRE_order_characterization second first).mpr ⟨by omega,fun same => by omega⟩)
    · have same : first.1=second.1 := by omega
      cases order : markedTowerRefinedSourceTupleShapeLT second.2 first.2 with
      | false => exact Or.inl ((marked_tower_refined_source_tagged_shape_ENTIRE_order_characterization first second).mpr ⟨by omega,fun _ => order⟩)
      | true => exact Or.inr ((marked_tower_refined_source_tagged_shape_ENTIRE_order_characterization second first).mpr
          ⟨by omega,fun _ => marked_tower_refined_source_tuple_shape_ENTIRE_asymmetric second.2 first.2 order⟩)

theorem marked_tower_refined_source_tagged_shape_ENTIRE_order_antisymmetric (first second : Nat×LayerFocusShapeCode)
    (ab : markedTowerRefinedSourceTaggedShapeLE first second=true) (ba : markedTowerRefinedSourceTaggedShapeLE second first=true) : first=second := by
  have left := (marked_tower_refined_source_tagged_shape_ENTIRE_order_characterization first second).mp ab
  have right := (marked_tower_refined_source_tagged_shape_ENTIRE_order_characterization second first).mp ba
  have sizes : first.1=second.1 := by omega
  have shapes : first.2=second.2 := by
    rcases marked_tower_refined_source_tuple_shape_ENTIRE_trichotomy first.2 second.2 with less | equal | greater
    · rw [right.2 sizes.symm] at less; cases less
    · exact equal
    · rw [left.2 sizes] at greater; cases greater
  exact Prod.ext sizes shapes

theorem marked_tower_refined_source_tagged_shape_ENTIRE_sorted (rows : List (Nat×LayerFocusShapeCode)) :
    (rows.mergeSort markedTowerRefinedSourceTaggedShapeLE).Pairwise (fun a b => markedTowerRefinedSourceTaggedShapeLE a b=true) :=
  List.pairwise_mergeSort marked_tower_refined_source_tagged_shape_ENTIRE_order_transitive
    marked_tower_refined_source_tagged_shape_ENTIRE_order_total rows

/-- The unique full sorted tuple word, regardless of the implementation
of a finite stable sort: equal tagged keys are actual equal records. -/
theorem marked_tower_refined_source_tagged_shape_ENTIRE_sort_unique
    (rows sorted : List (Nat×LayerFocusShapeCode)) (permutation : sorted.Perm rows)
    (ordered : sorted.Pairwise (fun a b => markedTowerRefinedSourceTaggedShapeLE a b=true)) :
    sorted=rows.mergeSort markedTowerRefinedSourceTaggedShapeLE :=
  List.Perm.eq_of_pairwise (fun a b _ _ => marked_tower_refined_source_tagged_shape_ENTIRE_order_antisymmetric a b)
    ordered (marked_tower_refined_source_tagged_shape_ENTIRE_sorted rows)
    (permutation.trans (List.mergeSort_perm rows markedTowerRefinedSourceTaggedShapeLE).symm)

/-- Literal rooted-shape source word. The child selector is the proved
remaining/start recursion, not the native multiplicity-order generator. -/
def markedTowerRefinedSourceLiteralShapes : Nat → List LayerFocusShapeCode
  | 0 => []
  | 1 => [.node []]
  | bound+2 =>
    let smaller := (List.finRange (bound+1)).flatMap (fun size =>
      (markedTowerRefinedSourceLiteralShapes (size.val+1)).map (fun shape => (size.val+1,shape)))
    let pool := smaller.mergeSort markedTowerRefinedSourceTaggedShapeLE
    (markedTowerRefinedSourceLiteralShapeChildren (bound+1) (pool.map Prod.snd)).map LayerFocusShapeCode.node
termination_by n => n
decreasing_by omega

theorem marked_tower_refined_source_literal_shapes_zero : markedTowerRefinedSourceLiteralShapes 0=[] := by
  rw [markedTowerRefinedSourceLiteralShapes.eq_def]

theorem marked_tower_refined_source_literal_shapes_one : markedTowerRefinedSourceLiteralShapes 1=[.node []] := by
  rw [markedTowerRefinedSourceLiteralShapes.eq_def]

/-- Every literal output has its genuine physical tree size. This uses
actual remaining/start budgets and does not assume the native alphabet. -/
theorem marked_tower_refined_source_literal_shapes_ENTIRE_size
    (size : Nat) (code : LayerFocusShapeCode) (member : code∈markedTowerRefinedSourceLiteralShapes size) :
    layerFocusShapeSize code=size := by
  cases size with
  | zero => simp only [marked_tower_refined_source_literal_shapes_zero,List.not_mem_nil] at member
  | succ size =>
    cases size with
    | zero =>
      rw [marked_tower_refined_source_literal_shapes_one] at member
      have same := List.mem_singleton.mp member
      subst code
      rfl
    | succ bound =>
      rw [markedTowerRefinedSourceLiteralShapes.eq_def] at member
      obtain ⟨children,inside,same⟩ := List.mem_map.mp member
      subst code
      have native := marked_tower_refined_source_lower_shape_ENTIRE_literal_children_sound _ _ children inside
      have count := ((layer_focus_shape_child_multisets_mem _ _ children).mp native).2
      simp only [layerFocusShapeSize,count]
      omega

def markedTowerRefinedSourceLiteralSmallerShapes (bound : Nat) : List (Nat×LayerFocusShapeCode) :=
  (List.finRange bound).flatMap (fun size =>
    (markedTowerRefinedSourceLiteralShapes (size.val+1)).map (fun shape => (size.val+1,shape)))

def markedTowerRefinedSourceLiteralShapePool (bound : Nat) : List LayerFocusShapeCode :=
  ((markedTowerRefinedSourceLiteralSmallerShapes bound).mergeSort markedTowerRefinedSourceTaggedShapeLE).map Prod.snd

theorem marked_tower_refined_source_literal_shapes_ENTIRE_smaller_tags (bound : Nat) (row : Nat×LayerFocusShapeCode)
    (member : row∈markedTowerRefinedSourceLiteralSmallerShapes bound) : row.1=layerFocusShapeSize row.2 := by
  obtain ⟨size,_,inside⟩ := List.mem_flatMap.mp member
  obtain ⟨shape,shapeMember,same⟩ := List.mem_map.mp inside
  subst row
  exact (marked_tower_refined_source_literal_shapes_ENTIRE_size _ shape shapeMember).symm

theorem marked_tower_refined_source_literal_shapes_ENTIRE_sorted_tags (bound : Nat) (row : Nat×LayerFocusShapeCode)
    (member : row∈(markedTowerRefinedSourceLiteralSmallerShapes bound).mergeSort markedTowerRefinedSourceTaggedShapeLE) :
    row.1=layerFocusShapeSize row.2 :=
  marked_tower_refined_source_literal_shapes_ENTIRE_smaller_tags bound row ((List.mergeSort_perm _ _).mem_iff.mp member)

/-- The size-sorted source pool is DERIVED from its actual sorter and
recursive output sizes, discharging FR613's helper-level sorted premise. -/
theorem marked_tower_refined_source_literal_shapes_ENTIRE_pool_sorted (bound : Nat) :
    (markedTowerRefinedSourceLiteralShapePool bound).Pairwise (fun a b => layerFocusShapeSize a≤layerFocusShapeSize b) := by
  let rows := (markedTowerRefinedSourceLiteralSmallerShapes bound).mergeSort markedTowerRefinedSourceTaggedShapeLE
  have sorted := marked_tower_refined_source_tagged_shape_ENTIRE_sorted (markedTowerRefinedSourceLiteralSmallerShapes bound)
  have sizes := List.Pairwise.map Prod.fst (fun a b ordered =>
    ((marked_tower_refined_source_tagged_shape_ENTIRE_order_characterization a b).mp ordered).1) sorted
  have same : rows.map Prod.fst=(rows.map Prod.snd).map layerFocusShapeSize := by
    rw [List.map_map]
    exact List.map_congr_left (fun row member => marked_tower_refined_source_literal_shapes_ENTIRE_sorted_tags bound row member)
  rw [same] at sizes
  exact List.Pairwise.of_map layerFocusShapeSize (fun _ _ ordered => ordered) sizes

theorem marked_tower_refined_source_literal_shapes_ENTIRE_pool_distinct_from_smaller (bound : Nat)
    (distinct : (markedTowerRefinedSourceLiteralSmallerShapes bound).Nodup) :
    (markedTowerRefinedSourceLiteralShapePool bound).Nodup := by
  apply nodup_map_on ((List.mergeSort_perm _ _).nodup_iff.mpr distinct)
  intro first firstMember second secondMember same
  have firstTag := marked_tower_refined_source_literal_shapes_ENTIRE_sorted_tags bound first firstMember
  have secondTag := marked_tower_refined_source_literal_shapes_ENTIRE_sorted_tags bound second secondMember
  exact Prod.ext (firstTag.trans ((congrArg layerFocusShapeSize same).trans secondTag.symm)) same

theorem marked_tower_refined_source_literal_shapes_ENTIRE_smaller_distinct (width : Nat)
    (correct : ∀ index : Fin width,(markedTowerRefinedSourceLiteralShapes (index.val+1)).Nodup) :
    (markedTowerRefinedSourceLiteralSmallerShapes width).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro index _
    exact List.Pairwise.map (fun shape => (index.val+1,shape))
      (fun _ _ different same => different (congrArg Prod.snd same)) (correct index)
  · apply List.Pairwise.imp ?_ (finListing width).nodup
    intro first second different left leftMember right rightMember same
    obtain ⟨a,_,aShape⟩ := List.mem_map.mp leftMember
    obtain ⟨b,_,bShape⟩ := List.mem_map.mp rightMember
    have tags := congrArg Prod.fst (aShape.trans (same.trans bShape.symm))
    apply different
    apply Fin.ext
    dsimp only at tags
    omega

/-- Every complete literal source shape word is duplicate-free at ALL
sizes. No native code-order identity or source deduplication is assumed. -/
theorem marked_tower_refined_source_literal_shapes_ENTIRE_nodup (size : Nat) :
    (markedTowerRefinedSourceLiteralShapes size).Nodup := by
  induction size using Nat.strongRecOn with
  | ind size ih =>
    cases size with
    | zero => rw [marked_tower_refined_source_literal_shapes_zero]; exact List.nodup_nil
    | succ size =>
      cases size with
      | zero => rw [marked_tower_refined_source_literal_shapes_one]; exact List.nodup_cons.mpr ⟨by simp,List.nodup_nil⟩
      | succ bound =>
        have smallerDistinct := marked_tower_refined_source_literal_shapes_ENTIRE_smaller_distinct (bound+1)
          (fun index => ih (index.val+1) (by omega))
        have poolDistinct := marked_tower_refined_source_literal_shapes_ENTIRE_pool_distinct_from_smaller (bound+1) smallerDistinct
        have childrenDistinct := marked_tower_refined_source_lower_shape_ENTIRE_literal_children_nodup (bound+1)
          (markedTowerRefinedSourceLiteralShapePool (bound+1)) poolDistinct
        rw [markedTowerRefinedSourceLiteralShapes.eq_def]
        exact List.Pairwise.map LayerFocusShapeCode.node
          (fun _ _ different same => different (LayerFocusShapeCode.node.inj same)) childrenDistinct

/-- The WHOLE literal helper population bridge on its ACTUAL source
pool, with the sorted-pool premise discharged rather than supplied. -/
theorem marked_tower_refined_source_literal_shapes_ENTIRE_actual_child_population (bound : Nat) (children : List LayerFocusShapeCode) :
    children∈markedTowerRefinedSourceLiteralShapeChildren bound (markedTowerRefinedSourceLiteralShapePool bound) ↔
      children∈layerFocusShapeChildMultisets (markedTowerRefinedSourceLiteralShapePool bound) bound :=
  marked_tower_refined_source_lower_shape_ENTIRE_literal_children_population bound _ children
    (marked_tower_refined_source_literal_shapes_ENTIRE_pool_sorted bound)

abbrev MarkedTowerRefinedSourceLiteralShapeMemo := List (Nat×List LayerFocusShapeCode)

def MarkedTowerRefinedSourceLiteralShapeModels (cache : MarkedTowerRefinedSourceLiteralShapeMemo) : Prop :=
  MarkedTowerSourceMemoModels (fun size table => table=markedTowerRefinedSourceLiteralShapes size) cache

/-- Source sizes1..bound, in increasing order. A child's updated LRU
supplies its next sibling call; every returned tuple is tagged with the
ACTUAL loop size before the sort. -/
noncomputable def markedTowerRefinedSourceLiteralShapeGather {bound : Nat}
    (query : Fin bound → MarkedTowerRefinedSourceLiteralShapeMemo → List LayerFocusShapeCode×MarkedTowerRefinedSourceLiteralShapeMemo) :
    List (Fin bound) → MarkedTowerRefinedSourceLiteralShapeMemo →
      List (Nat×LayerFocusShapeCode)×MarkedTowerRefinedSourceLiteralShapeMemo
  | [],cache => ([],cache)
  | size::sizes,cache =>
    let first := query size cache
    let rest := markedTowerRefinedSourceLiteralShapeGather query sizes first.2
    (first.1.map (fun shape => (size.val+1,shape))++rest.1,rest.2)

/-- Real unbounded rooted-shape LRU. Misses recursively query all
smaller sizes, then sort/choose/store; hits skip this entire body. -/
noncomputable def markedTowerRefinedSourceLiteralShapesCached (size : Nat)
    (cache : MarkedTowerRefinedSourceLiteralShapeMemo) : List LayerFocusShapeCode×MarkedTowerRefinedSourceLiteralShapeMemo :=
  match markedTowerSourceMemoFind size cache with
  | some table => (table,cache)
  | none =>
    match size with
    | 0 => ([],markedTowerSourceMemoStore 0 [] cache)
    | 1 => ([.node []],markedTowerSourceMemoStore 1 [.node []] cache)
    | bound+2 =>
      let gathered := markedTowerRefinedSourceLiteralShapeGather
        (fun index current => markedTowerRefinedSourceLiteralShapesCached (index.val+1) current)
        (List.finRange (bound+1)) cache
      let pool := gathered.1.mergeSort markedTowerRefinedSourceTaggedShapeLE
      let table := (markedTowerRefinedSourceLiteralShapeChildren (bound+1) (pool.map Prod.snd)).map LayerFocusShapeCode.node
      (table,markedTowerSourceMemoStore (bound+2) table gathered.2)
termination_by size
decreasing_by omega

/-- Loop-local contract; whole recursion below discharges it by size
induction and derives the cold cache invariant. -/
theorem marked_tower_refined_source_literal_shapes_ENTIRE_gather {bound : Nat}
    (query : Fin bound → MarkedTowerRefinedSourceLiteralShapeMemo → List LayerFocusShapeCode×MarkedTowerRefinedSourceLiteralShapeMemo)
    (correct : ∀ index cache,MarkedTowerRefinedSourceLiteralShapeModels cache →
      (query index cache).1=markedTowerRefinedSourceLiteralShapes (index.val+1) ∧
      MarkedTowerRefinedSourceLiteralShapeModels (query index cache).2)
    (sizes : List (Fin bound)) (cache : MarkedTowerRefinedSourceLiteralShapeMemo)
    (models : MarkedTowerRefinedSourceLiteralShapeModels cache) :
    let run := markedTowerRefinedSourceLiteralShapeGather query sizes cache
    run.1=sizes.flatMap (fun size => (markedTowerRefinedSourceLiteralShapes (size.val+1)).map (fun shape => (size.val+1,shape))) ∧
      MarkedTowerRefinedSourceLiteralShapeModels run.2 := by
  induction sizes generalizing cache with
  | nil => exact ⟨rfl,models⟩
  | cons size sizes ih =>
    have first := correct size cache models
    have rest := ih (query size cache).2 first.2
    refine ⟨?_,rest.2⟩
    dsimp only [markedTowerRefinedSourceLiteralShapeGather]
    rw [first.1,rest.1]
    rfl

theorem marked_tower_refined_source_literal_shapes_ENTIRE_cache_execution
    (size : Nat) (cache : MarkedTowerRefinedSourceLiteralShapeMemo)
    (models : MarkedTowerRefinedSourceLiteralShapeModels cache) :
    let run := markedTowerRefinedSourceLiteralShapesCached size cache
    run.1=markedTowerRefinedSourceLiteralShapes size ∧ MarkedTowerRefinedSourceLiteralShapeModels run.2 := by
  induction size using Nat.strongRecOn generalizing cache with
  | ind size ih =>
    rw [markedTowerRefinedSourceLiteralShapesCached.eq_def]
    cases found : markedTowerSourceMemoFind size cache with
    | some table => exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ models table found,models⟩
    | none =>
      cases size with
      | zero => exact ⟨marked_tower_refined_source_literal_shapes_zero.symm,marked_tower_source_memo_ENTIRE_store _ _ _ _ models marked_tower_refined_source_literal_shapes_zero.symm⟩
      | succ size =>
        cases size with
        | zero => exact ⟨marked_tower_refined_source_literal_shapes_one.symm,marked_tower_source_memo_ENTIRE_store _ _ _ _ models marked_tower_refined_source_literal_shapes_one.symm⟩
        | succ bound =>
          have gathered := marked_tower_refined_source_literal_shapes_ENTIRE_gather
            (fun index current => markedTowerRefinedSourceLiteralShapesCached (index.val+1) current)
            (fun index current currentModels => ih (index.val+1) (by omega) current currentModels)
            (List.finRange (bound+1)) cache models
          have value :
              ((markedTowerRefinedSourceLiteralShapeChildren (bound+1)
                (((markedTowerRefinedSourceLiteralShapeGather
                  (fun index current => markedTowerRefinedSourceLiteralShapesCached (index.val+1) current)
                  (List.finRange (bound+1)) cache).1.mergeSort markedTowerRefinedSourceTaggedShapeLE).map Prod.snd)).map LayerFocusShapeCode.node)=
                markedTowerRefinedSourceLiteralShapes (bound+2) := by
            rw [gathered.1,markedTowerRefinedSourceLiteralShapes]
          exact ⟨value,marked_tower_source_memo_ENTIRE_store _ _ _ _ gathered.2 value⟩

theorem marked_tower_refined_source_literal_shapes_ENTIRE_cold_execution (size : Nat) :
    let run := markedTowerRefinedSourceLiteralShapesCached size []
    run.1=markedTowerRefinedSourceLiteralShapes size ∧ MarkedTowerRefinedSourceLiteralShapeModels run.2 :=
  marked_tower_refined_source_literal_shapes_ENTIRE_cache_execution size [] (marked_tower_source_memo_ENTIRE_empty _)


theorem marked_tower_refined_source_literal_shapes_ENTIRE_pool_nodup (bound : Nat) :
    (markedTowerRefinedSourceLiteralShapePool bound).Nodup :=
  marked_tower_refined_source_literal_shapes_ENTIRE_pool_distinct_from_smaller bound
    (marked_tower_refined_source_literal_shapes_ENTIRE_smaller_distinct bound
      (fun index => marked_tower_refined_source_literal_shapes_ENTIRE_nodup (index.val+1)))

theorem marked_tower_refined_source_literal_shapes_ENTIRE_succ_word (size : Nat) :
    markedTowerRefinedSourceLiteralShapes (size+1)=
      (markedTowerRefinedSourceLiteralShapeChildren size (markedTowerRefinedSourceLiteralShapePool size)).map LayerFocusShapeCode.node := by
  cases size with
  | zero => rw [marked_tower_refined_source_literal_shapes_one,markedTowerRefinedSourceLiteralShapeChildren.eq_def]; rfl
  | succ bound => rw [markedTowerRefinedSourceLiteralShapes.eq_def]; rfl

theorem marked_tower_refined_source_literal_shapes_ENTIRE_node_mem (size : Nat) (children : List LayerFocusShapeCode) :
    LayerFocusShapeCode.node children∈markedTowerRefinedSourceLiteralShapes (size+1) ↔
      LayerFocusShapePoolChildren (markedTowerRefinedSourceLiteralShapePool size) children ∧ layerFocusShapeChildrenSize children=size := by
  rw [marked_tower_refined_source_literal_shapes_ENTIRE_succ_word]
  constructor
  · intro member
    obtain ⟨actual,inside,same⟩ := List.mem_map.mp member
    have equal := LayerFocusShapeCode.node.inj same
    subst actual
    exact (layer_focus_shape_child_multisets_mem _ _ _).mp
      ((marked_tower_refined_source_literal_shapes_ENTIRE_actual_child_population size children).mp inside)
  · intro facts
    exact List.mem_map.mpr ⟨children,(marked_tower_refined_source_literal_shapes_ENTIRE_actual_child_population size children).mpr
      ((layer_focus_shape_child_multisets_mem _ _ _).mpr facts),rfl⟩

theorem marked_tower_refined_source_literal_shapes_ENTIRE_pool_mem (bound : Nat) (code : LayerFocusShapeCode) :
    code∈markedTowerRefinedSourceLiteralShapePool bound ↔
      code∈markedTowerRefinedSourceLiteralShapes (layerFocusShapeSize code) ∧ layerFocusShapeSize code≤bound := by
  constructor
  · intro member
    obtain ⟨row,rowMember,same⟩ := List.mem_map.mp member
    have raw := (List.mergeSort_perm _ _).mem_iff.mp rowMember
    obtain ⟨index,_,inside⟩ := List.mem_flatMap.mp raw
    obtain ⟨shape,generated,equal⟩ := List.mem_map.mp inside
    subst row
    dsimp only at same
    subst code
    have size := marked_tower_refined_source_literal_shapes_ENTIRE_size _ shape generated
    exact ⟨size ▸ generated,by have below := index.isLt; omega⟩
  · rintro ⟨generated,bounded⟩
    have positive := layer_focus_shape_size_positive code
    let index : Fin bound := ⟨layerFocusShapeSize code-1,by omega⟩
    have size : index.val+1=layerFocusShapeSize code := by dsimp only [index]; omega
    have raw : (layerFocusShapeSize code,code)∈markedTowerRefinedSourceLiteralSmallerShapes bound := by
      apply List.mem_flatMap.mpr
      refine ⟨index,List.mem_finRange _,List.mem_map.mpr ⟨code,?_,?_⟩⟩
      · rw [size]; exact generated
      · exact Prod.ext size rfl
    exact List.mem_map.mpr ⟨(layerFocusShapeSize code,code),(List.mergeSort_perm _ _).mem_iff.mpr raw,rfl⟩

theorem marked_tower_refined_source_literal_shapes_ENTIRE_generated_child (size : Nat) (children : List LayerFocusShapeCode)
    (generated : LayerFocusShapeCode.node children∈markedTowerRefinedSourceLiteralShapes (size+1))
    (child : LayerFocusShapeCode) (member : child∈children) :
    child∈markedTowerRefinedSourceLiteralShapes (layerFocusShapeSize child) ∧ layerFocusShapeSize child<size+1 := by
  have ordered := ((marked_tower_refined_source_literal_shapes_ENTIRE_node_mem size children).mp generated).1
  have inPool := layer_focus_shape_pool_children_support _ children ordered child member
  have facts := (marked_tower_refined_source_literal_shapes_ENTIRE_pool_mem size child).mp inPool
  exact ⟨facts.1,by omega⟩

/-- All literal source shapes represent distinct physical rooted-tree
isomorphism classes, despite their different native/source tuple names. -/
theorem marked_tower_refined_source_literal_shapes_ENTIRE_iso_unique_size (size : Nat) (first second : LayerFocusShapeCode)
    (firstGenerated : first ∈ markedTowerRefinedSourceLiteralShapes size) (secondGenerated : second ∈ markedTowerRefinedSourceLiteralShapes size)
    (iso : RootedParentTreeIso (layerFocusShapeTree first) (layerFocusShapeTree second)) : first = second := by
  have all : ∀ size (first second : LayerFocusShapeCode),
      first ∈ markedTowerRefinedSourceLiteralShapes size → second ∈ markedTowerRefinedSourceLiteralShapes size →
      RootedParentTreeIso (layerFocusShapeTree first) (layerFocusShapeTree second) → first = second := by
    intro size
    induction size using Nat.strongRecOn with
    | ind size ih =>
      intro first second firstGenerated secondGenerated iso
      cases size with
      | zero => simp only [marked_tower_refined_source_literal_shapes_zero, List.not_mem_nil] at firstGenerated
      | succ size =>
        cases first with
        | node firstChildren =>
          cases second with
          | node secondChildren =>
            let slots := layerFocusShapeChildSlotIso firstChildren secondChildren iso
            have sameChildren : ∀ index : Fin firstChildren.length,
                firstChildren[index.val] = secondChildren[(slots.forward index).val] := by
              intro index
              have firstChild := marked_tower_refined_source_literal_shapes_ENTIRE_generated_child size firstChildren firstGenerated
                firstChildren[index.val] (List.mem_of_getElem (h := index.isLt) rfl)
              have secondChild := marked_tower_refined_source_literal_shapes_ENTIRE_generated_child size secondChildren secondGenerated
                secondChildren[(slots.forward index).val]
                (List.mem_of_getElem (h := (slots.forward index).isLt) rfl)
              let childIso := layerFocusShapeIsomorphismChild firstChildren secondChildren iso index
              have sameSize := layer_focus_shape_tree_iso_size _ _ childIso
              exact ih (layerFocusShapeSize firstChildren[index.val]) firstChild.2 _ _ firstChild.1
                (by rw [sameSize]; exact secondChild.1) childIso
            have permutation := layer_focus_shape_child_slot_permutation firstChildren secondChildren slots sameChildren
            have firstOrdered := ((marked_tower_refined_source_literal_shapes_ENTIRE_node_mem size firstChildren).mp firstGenerated).1
            have secondOrdered := ((marked_tower_refined_source_literal_shapes_ENTIRE_node_mem size secondChildren).mp secondGenerated).1
            exact congrArg LayerFocusShapeCode.node (layer_focus_shape_pool_children_perm_unique
              (markedTowerRefinedSourceLiteralShapePool size) (marked_tower_refined_source_literal_shapes_ENTIRE_pool_nodup size) firstChildren secondChildren
              firstOrdered secondOrdered permutation)
  exact all size first second firstGenerated secondGenerated iso
universe literalShapeU
variable {V : Type literalShapeU} {h : V}

/-- EVERY independent finite rooted parent tree has an actual literal
source-generated representative with its full root/parent label bijection. -/
theorem marked_tower_refined_source_literal_shapes_ENTIRE_tree_complete (vertices : FiniteListing V) (tree : RootedParentTree V h) :
    ∃ code : LayerFocusShapeCode, code ∈ markedTowerRefinedSourceLiteralShapes vertices.elements.length ∧
      Nonempty (RootedParentTreeIso (layerFocusShapeTree code) tree) := by
  have all : ∀ size (V : Type literalShapeU) (vertices : FiniteListing V) (root : V) (tree : RootedParentTree V root),
      vertices.elements.length = size →
      ∃ code : LayerFocusShapeCode, code ∈ markedTowerRefinedSourceLiteralShapes size ∧
        Nonempty (RootedParentTreeIso (layerFocusShapeTree code) tree) := by
    intro size
    induction size using Nat.strongRecOn with
    | ind size ih =>
      intro V vertices root tree count
      let roots := childRootListing vertices tree root
      have childData : ∀ child : SiblingVertex tree root,
          ∃ code : LayerFocusShapeCode,
            code ∈ markedTowerRefinedSourceLiteralShapes (subtreeListing vertices tree child.val).elements.length ∧
              Nonempty (RootedParentTreeIso (layerFocusShapeTree code) (restrictParentTree tree child.val)) := by
        intro child
        have smaller := rooted_parent_tree_child_subtree_smaller vertices tree child
        exact ih (subtreeListing vertices tree child.val).elements.length (by omega)
          (SubtreeVertex tree child.val) (subtreeListing vertices tree child.val)
          (subtreeRoot tree child.val) (restrictParentTree tree child.val) rfl
      let chosen := fun child : SiblingVertex tree root => Classical.choose (childData child)
      have chosenGenerated : ∀ child : SiblingVertex tree root,
          chosen child ∈ markedTowerRefinedSourceLiteralShapes (subtreeListing vertices tree child.val).elements.length :=
        fun child => (Classical.choose_spec (childData child)).1
      let chosenIsos := fun child : SiblingVertex tree root =>
        Classical.choice (Classical.choose_spec (childData child)).2
      let children := roots.elements.map chosen
      let ordered := layerFocusShapeOrderChildren (markedTowerRefinedSourceLiteralShapePool (size - 1)) children
      have support : ∀ child, child ∈ children → child ∈ markedTowerRefinedSourceLiteralShapePool (size - 1) := by
        intro child member
        obtain ⟨actual, _, same⟩ := List.mem_map.mp member
        cases same
        have exactSize := marked_tower_refined_source_literal_shapes_ENTIRE_size _ _ (chosenGenerated actual)
        have smaller := rooted_parent_tree_child_subtree_smaller vertices tree actual
        apply (marked_tower_refined_source_literal_shapes_ENTIRE_pool_mem (size - 1) _).mpr
        constructor
        · rw [exactSize]
          exact chosenGenerated actual
        · omega
      let slots := layerFocusShapeWordTargetLabels ordered roots chosen
        (layer_focus_shape_order_children_permutation _ children support).symm
      have childIsos : ∀ index : Fin ordered.length,
          RootedParentTreeIso (layerFocusShapeTree ordered[index.val])
            (restrictParentTree tree (slots.val.forward index).val) := by
        intro index
        have same : chosen (slots.val.forward index) = ordered[index.val] := slots.property index
        have available : RootedParentTreeIso (layerFocusShapeTree (chosen (slots.val.forward index)))
            (restrictParentTree tree (slots.val.forward index).val) := chosenIsos (slots.val.forward index)
        exact Eq.mp (congrArg (fun code : LayerFocusShapeCode =>
          RootedParentTreeIso (layerFocusShapeTree code) (restrictParentTree tree (slots.val.forward index).val)) same)
          available
      let code := LayerFocusShapeCode.node ordered
      let iso := layerFocusShapeAssembleIso ordered vertices tree slots.val childIsos
      have exactSize : layerFocusShapeSize code = size := by
        have equal := bijection_listing_length (layerFocusShapeTreeVertexListing code) vertices
          iso.labels.forward iso.labels.backward iso.labels.left_inverse iso.labels.right_inverse
        rw [layer_focus_shape_tree_vertex_listing_length, count] at equal
        exact equal
      have positive : 0 < size := by
        have positive := finite_listing_positive vertices root
        omega
      have childrenSize : layerFocusShapeChildrenSize ordered = size - 1 := by
        change 1 + layerFocusShapeChildrenSize ordered = size at exactSize
        omega
      have generated : code ∈ markedTowerRefinedSourceLiteralShapes ((size - 1) + 1) :=
        (marked_tower_refined_source_literal_shapes_ENTIRE_node_mem (size - 1) ordered).mpr
          ⟨layer_focus_shape_order_children_ordered _ children, childrenSize⟩
      have recovered : (size - 1) + 1 = size := by omega
      exact ⟨code, recovered ▸ generated, ⟨iso⟩⟩
  exact all vertices.elements.length V vertices h tree rfl



abbrev MarkedTowerRefinedSourceLiteralShapeCode (size : Nat) :=
  {code : LayerFocusShapeCode // code∈markedTowerRefinedSourceLiteralShapes size}

def markedTowerRefinedSourceLiteralShapeListing (size : Nat) : FiniteListing (MarkedTowerRefinedSourceLiteralShapeCode size) where
  elements := (markedTowerRefinedSourceLiteralShapes size).attach
  nodup := by
    have mapped : ((markedTowerRefinedSourceLiteralShapes size).attach.map Subtype.val).Nodup := by
      rw [List.attach_map_subtype_val]
      exact marked_tower_refined_source_literal_shapes_ENTIRE_nodup size
    exact List.Pairwise.of_map Subtype.val (fun _ _ different same => different (congrArg Subtype.val same)) mapped
  complete := List.mem_attach _

theorem marked_tower_refined_source_literal_shapes_ENTIRE_to_native_exists (size : Nat)
    (code : MarkedTowerRefinedSourceLiteralShapeCode size) :
    ∃ target : LayerFocusShapeGeneratedCode size,Nonempty (RootedParentTreeIso (layerFocusShapeTree target.val) (layerFocusShapeTree code.val)) := by
  obtain ⟨target,generated,iso⟩ := layer_focus_shape_tree_complete (layerFocusShapeTreeVertexListing code.val) (layerFocusShapeTree code.val)
  rw [layer_focus_shape_tree_vertex_listing_length,marked_tower_refined_source_literal_shapes_ENTIRE_size size code.val code.property] at generated
  exact ⟨⟨target,generated⟩,iso⟩

theorem marked_tower_refined_source_literal_shapes_ENTIRE_from_native_exists (size : Nat)
    (code : LayerFocusShapeGeneratedCode size) :
    ∃ target : MarkedTowerRefinedSourceLiteralShapeCode size,Nonempty (RootedParentTreeIso (layerFocusShapeTree target.val) (layerFocusShapeTree code.val)) := by
  obtain ⟨target,generated,iso⟩ := marked_tower_refined_source_literal_shapes_ENTIRE_tree_complete
    (layerFocusShapeTreeVertexListing code.val) (layerFocusShapeTree code.val)
  rw [layer_focus_shape_tree_vertex_listing_length,layer_focus_shape_codes_size size code.val code.property] at generated
  exact ⟨⟨target,generated⟩,iso⟩

/-- Native normalization is recovered from the independent tree
classification, not defined as an inverse of the source enumerator. -/
noncomputable def markedTowerRefinedSourceLiteralShapeToNative {size : Nat}
    (code : MarkedTowerRefinedSourceLiteralShapeCode size) : LayerFocusShapeGeneratedCode size :=
  Classical.choose (marked_tower_refined_source_literal_shapes_ENTIRE_to_native_exists size code)

noncomputable def markedTowerRefinedSourceLiteralShapeToNativeIso {size : Nat}
    (code : MarkedTowerRefinedSourceLiteralShapeCode size) :
    RootedParentTreeIso (layerFocusShapeTree (markedTowerRefinedSourceLiteralShapeToNative code).val) (layerFocusShapeTree code.val) :=
  Classical.choice (Classical.choose_spec (marked_tower_refined_source_literal_shapes_ENTIRE_to_native_exists size code))

/-- The reverse chooses an independently source-generated physical
representative, and both inverse laws below derive from graph uniqueness. -/
noncomputable def markedTowerRefinedSourceNativeShapeToLiteral {size : Nat}
    (code : LayerFocusShapeGeneratedCode size) : MarkedTowerRefinedSourceLiteralShapeCode size :=
  Classical.choose (marked_tower_refined_source_literal_shapes_ENTIRE_from_native_exists size code)

noncomputable def markedTowerRefinedSourceNativeShapeToLiteralIso {size : Nat}
    (code : LayerFocusShapeGeneratedCode size) :
    RootedParentTreeIso (layerFocusShapeTree (markedTowerRefinedSourceNativeShapeToLiteral code).val) (layerFocusShapeTree code.val) :=
  Classical.choice (Classical.choose_spec (marked_tower_refined_source_literal_shapes_ENTIRE_from_native_exists size code))

theorem marked_tower_refined_source_literal_shapes_ENTIRE_source_inverse {size : Nat}
    (code : MarkedTowerRefinedSourceLiteralShapeCode size) :
    markedTowerRefinedSourceNativeShapeToLiteral (markedTowerRefinedSourceLiteralShapeToNative code)=code := by
  apply Subtype.ext
  exact marked_tower_refined_source_literal_shapes_ENTIRE_iso_unique_size size _ _
    (markedTowerRefinedSourceNativeShapeToLiteral (markedTowerRefinedSourceLiteralShapeToNative code)).property code.property
    ((markedTowerRefinedSourceNativeShapeToLiteralIso (markedTowerRefinedSourceLiteralShapeToNative code)).trans
      (markedTowerRefinedSourceLiteralShapeToNativeIso code))

theorem marked_tower_refined_source_literal_shapes_ENTIRE_native_inverse {size : Nat}
    (code : LayerFocusShapeGeneratedCode size) :
    markedTowerRefinedSourceLiteralShapeToNative (markedTowerRefinedSourceNativeShapeToLiteral code)=code := by
  apply Subtype.ext
  exact layer_focus_shape_generated_iso_unique_size size _ _
    (markedTowerRefinedSourceLiteralShapeToNative (markedTowerRefinedSourceNativeShapeToLiteral code)).property code.property
    ((markedTowerRefinedSourceLiteralShapeToNativeIso (markedTowerRefinedSourceNativeShapeToLiteral code)).trans
      (markedTowerRefinedSourceNativeShapeToLiteralIso code))

noncomputable def markedTowerRefinedSourceLiteralNativeShapeLabels (size : Nat) :
    LabelIso (MarkedTowerRefinedSourceLiteralShapeCode size) (LayerFocusShapeGeneratedCode size) where
  forward := markedTowerRefinedSourceLiteralShapeToNative
  backward := markedTowerRefinedSourceNativeShapeToLiteral
  left_inverse := marked_tower_refined_source_literal_shapes_ENTIRE_source_inverse
  right_inverse := marked_tower_refined_source_literal_shapes_ENTIRE_native_inverse

/-- All original independent rooted-tree classes occur exactly once
in the actual literal source generator. Both population inverses are
proved through full root/parent isomorphisms, not by equating code order. -/
theorem marked_tower_refined_source_literal_shapes_ENTIRE_native_population_count (size : Nat) :
    (markedTowerRefinedSourceLiteralShapes size).length=(layerFocusShapeCodes size).length := by
  have count := bijection_listing_length (markedTowerRefinedSourceLiteralShapeListing size) (layerFocusShapeGeneratedCodeListing size)
    markedTowerRefinedSourceLiteralShapeToNative markedTowerRefinedSourceNativeShapeToLiteral
    marked_tower_refined_source_literal_shapes_ENTIRE_source_inverse marked_tower_refined_source_literal_shapes_ENTIRE_native_inverse
  simpa only [markedTowerRefinedSourceLiteralShapeListing,layerFocusShapeGeneratedCodeListing,List.length_attach] using count

theorem marked_tower_refined_source_literal_shapes_ENTIRE_cache_hit (size : Nat) (cache : MarkedTowerRefinedSourceLiteralShapeMemo)
    (table : List LayerFocusShapeCode) (found : markedTowerSourceMemoFind size cache=some table) :
    markedTowerRefinedSourceLiteralShapesCached size cache=(table,cache) := by
  rw [markedTowerRefinedSourceLiteralShapesCached.eq_def,found]

theorem marked_tower_refined_source_literal_shapes_ENTIRE_cache_stored (size : Nat) (cache : MarkedTowerRefinedSourceLiteralShapeMemo) :
    let run := markedTowerRefinedSourceLiteralShapesCached size cache
    markedTowerSourceMemoFind size run.2=some run.1 := by
  rw [markedTowerRefinedSourceLiteralShapesCached.eq_def]
  cases found : markedTowerSourceMemoFind size cache with
  | some table => exact found
  | none =>
    cases size with
    | zero => exact marked_tower_source_memo_ENTIRE_stored_find _ _ _
    | succ size =>
      cases size with
      | zero => exact marked_tower_source_memo_ENTIRE_stored_find _ _ _
      | succ bound => exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_refined_source_literal_shapes_ENTIRE_cache_repeat (size : Nat) (cache : MarkedTowerRefinedSourceLiteralShapeMemo) :
    let run := markedTowerRefinedSourceLiteralShapesCached size cache
    markedTowerRefinedSourceLiteralShapesCached size run.2=run :=
  marked_tower_refined_source_literal_shapes_ENTIRE_cache_hit size _ _
    (marked_tower_refined_source_literal_shapes_ENTIRE_cache_stored size cache)

/-- The SAME recursively cached source word has the independent whole
rooted-tree count and graph normalization. No native alphabet/order or
warm-cache correctness oracle is supplied by the cold theorem below. -/
theorem marked_tower_refined_source_literal_shapes_ENTIRE_cached_population
    (size : Nat) (cache : MarkedTowerRefinedSourceLiteralShapeMemo) (models : MarkedTowerRefinedSourceLiteralShapeModels cache) :
    let run := markedTowerRefinedSourceLiteralShapesCached size cache
    run.1=markedTowerRefinedSourceLiteralShapes size ∧ run.1.Nodup ∧ run.1.length=(layerFocusShapeCodes size).length ∧
      MarkedTowerRefinedSourceLiteralShapeModels run.2 ∧
      ∀ code∈run.1,∃ target∈layerFocusShapeCodes size,
        Nonempty (RootedParentTreeIso (layerFocusShapeTree target) (layerFocusShapeTree code)) := by
  have executed := marked_tower_refined_source_literal_shapes_ENTIRE_cache_execution size cache models
  refine ⟨executed.1,?_,?_,executed.2,?_⟩
  · rw [executed.1]; exact marked_tower_refined_source_literal_shapes_ENTIRE_nodup size
  · rw [executed.1]; exact marked_tower_refined_source_literal_shapes_ENTIRE_native_population_count size
  · intro code member
    have sourceMember : code∈markedTowerRefinedSourceLiteralShapes size := executed.1 ▸ member
    obtain ⟨target,iso⟩ := marked_tower_refined_source_literal_shapes_ENTIRE_to_native_exists size ⟨code,sourceMember⟩
    exact ⟨target.val,target.property,iso⟩

theorem marked_tower_refined_source_literal_shapes_ENTIRE_cold_population (size : Nat) :
    let run := markedTowerRefinedSourceLiteralShapesCached size []
    run.1=markedTowerRefinedSourceLiteralShapes size ∧ run.1.Nodup ∧ run.1.length=(layerFocusShapeCodes size).length ∧
      MarkedTowerRefinedSourceLiteralShapeModels run.2 ∧
      ∀ code∈run.1,∃ target∈layerFocusShapeCodes size,
        Nonempty (RootedParentTreeIso (layerFocusShapeTree target) (layerFocusShapeTree code)) :=
  marked_tower_refined_source_literal_shapes_ENTIRE_cached_population size [] (marked_tower_source_memo_ENTIRE_empty _)


/-- Actual source records with their DERIVED size invariant. The proof
field is erased; guards below read the stored numeric tag, as Python does. -/
abbrev MarkedTowerRefinedSourceTaggedShape := {row : Nat×LayerFocusShapeCode // row.1=layerFocusShapeSize row.2}

def markedTowerRefinedSourceLiteralTaggedChildren (remaining : Nat) (pool : List MarkedTowerRefinedSourceTaggedShape) :
    List (List LayerFocusShapeCode) :=
  if remaining=0 then [[]] else
    match pool with
    | [] => []
    | child::later =>
      if child.val.1≤remaining then
        (markedTowerRefinedSourceLiteralTaggedChildren (remaining-child.val.1) (child::later)).map (child.val.2:: ·)++
          markedTowerRefinedSourceLiteralTaggedChildren remaining later
      else []
termination_by remaining+pool.length
decreasing_by
  all_goals simp_wf
  all_goals have positive : 0<child.val.1 := by rw [child.property]; exact layer_focus_shape_size_positive child.val.2
  all_goals omega

theorem marked_tower_refined_source_literal_shapes_ENTIRE_tagged_children
    (remaining : Nat) (pool : List MarkedTowerRefinedSourceTaggedShape) :
    markedTowerRefinedSourceLiteralTaggedChildren remaining pool=
      markedTowerRefinedSourceLiteralShapeChildren remaining (pool.map (fun row => row.val.2)) := by
  have all : ∀ fuel remaining pool,remaining+pool.length=fuel →
      markedTowerRefinedSourceLiteralTaggedChildren remaining pool=
        markedTowerRefinedSourceLiteralShapeChildren remaining (pool.map (fun row : MarkedTowerRefinedSourceTaggedShape => row.val.2)) := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro remaining pool count
      rw [markedTowerRefinedSourceLiteralTaggedChildren.eq_def,markedTowerRefinedSourceLiteralShapeChildren.eq_def]
      by_cases zero : remaining=0
      · rw [ite_eq_left zero,ite_eq_left zero]
      · rw [ite_eq_right zero,ite_eq_right zero]
        cases pool with
        | nil => rfl
        | cons child later =>
          simp only [List.map_cons]
          rw [child.property]
          by_cases fits : layerFocusShapeSize child.val.2≤remaining
          · rw [ite_eq_left fits,ite_eq_left fits]
            have positive := layer_focus_shape_size_positive child.val.2
            rw [ih (remaining-layerFocusShapeSize child.val.2+(child::later).length)
              (by simp only [List.length_cons] at count ⊢; omega)
              (remaining-layerFocusShapeSize child.val.2) (child::later) rfl,
              ih (remaining+later.length) (by simp only [List.length_cons] at count; omega) remaining later rfl]
            rfl
          · rw [ite_eq_right fits,ite_eq_right fits]
  exact all (remaining+pool.length) remaining pool rfl

def markedTowerRefinedSourceLiteralTaggedPool (bound : Nat) : List MarkedTowerRefinedSourceTaggedShape :=
  ((markedTowerRefinedSourceLiteralSmallerShapes bound).mergeSort markedTowerRefinedSourceTaggedShapeLE).attach.map
    (fun row => ⟨row.val,marked_tower_refined_source_literal_shapes_ENTIRE_sorted_tags bound row.val row.property⟩)

theorem marked_tower_refined_source_literal_shapes_ENTIRE_tagged_pool_projection (bound : Nat) :
    (markedTowerRefinedSourceLiteralTaggedPool bound).map (fun row => row.val.2)=markedTowerRefinedSourceLiteralShapePool bound := by
  have projected :
      (((markedTowerRefinedSourceLiteralSmallerShapes bound).mergeSort markedTowerRefinedSourceTaggedShapeLE).attach.map Subtype.val).map Prod.snd=
      ((markedTowerRefinedSourceLiteralSmallerShapes bound).mergeSort markedTowerRefinedSourceTaggedShapeLE).map Prod.snd := by
    rw [List.attach_map_subtype_val]
  simpa only [markedTowerRefinedSourceLiteralTaggedPool,markedTowerRefinedSourceLiteralShapePool,List.map_map,Function.comp_def] using projected

/-- The WHOLE source word uses its actual sz-tag comparisons. Neither
source pool sorting nor tag/physical-size agreement is an input premise. -/
theorem marked_tower_refined_source_literal_shapes_ENTIRE_stored_tag_word (size : Nat) :
    markedTowerRefinedSourceLiteralShapes (size+1)=
      (markedTowerRefinedSourceLiteralTaggedChildren size (markedTowerRefinedSourceLiteralTaggedPool size)).map LayerFocusShapeCode.node := by
  rw [marked_tower_refined_source_literal_shapes_ENTIRE_tagged_children,
    marked_tower_refined_source_literal_shapes_ENTIRE_tagged_pool_projection]
  exact marked_tower_refined_source_literal_shapes_ENTIRE_succ_word size


/-- EVERY weighted independent native shape class sum is transported by
BOTH proved population maps to the full literal source enumeration. Raw
source order is retained; no order identity is needed for this sum. -/
theorem marked_tower_refined_source_literal_shapes_ENTIRE_normalized_class_sum
    (size : Nat) (observe : LayerFocusShapeGeneratedCode size → Int) :
    ((markedTowerRefinedSourceLiteralShapeListing size).elements.map
      (fun code => observe (markedTowerRefinedSourceLiteralShapeToNative code))).sum=
      ((layerFocusShapeGeneratedCodeListing size).elements.map observe).sum := by
  have population := label_iso_listing_permutation (markedTowerRefinedSourceLiteralShapeListing size)
    (layerFocusShapeGeneratedCodeListing size) (markedTowerRefinedSourceLiteralNativeShapeLabels size)
  have weighted := population.map observe
  rw [List.map_map] at weighted
  exact permutation_sum_integer weighted

end ReducibleFlow.Formal

-- FR615: actual run-block recursive automorphism LRU and whole source-generated physical graph/normalized denominators.
set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Literal contiguous-child scan in _ff_shape_aut. A boundary emits
one recursive query with its full multiplicity, retaining source order. -/
def markedTowerRefinedSourceAutScan (child : LayerFocusShapeCode) (count : Nat) :
    List LayerFocusShapeCode → List (LayerFocusShapeCode×Nat)
  | [] => [(child,count)]
  | next::later =>
    if next=child then markedTowerRefinedSourceAutScan child (count+1) later
    else (child,count)::markedTowerRefinedSourceAutScan next 1 later

def markedTowerRefinedSourceAutRuns : List LayerFocusShapeCode → List (LayerFocusShapeCode×Nat)
  | [] => []
  | child::later => markedTowerRefinedSourceAutScan child 1 later

theorem marked_tower_refined_source_aut_ENTIRE_scan_support (child : LayerFocusShapeCode) (count : Nat)
    (later : List LayerFocusShapeCode) (row : LayerFocusShapeCode×Nat)
    (member : row∈markedTowerRefinedSourceAutScan child count later) : row.1=child ∨ row.1∈later := by
  induction later generalizing child count with
  | nil => have same := List.mem_singleton.mp member; subst row; exact Or.inl rfl
  | cons next later ih =>
    rw [markedTowerRefinedSourceAutScan] at member
    by_cases same : next=child
    · rw [ite_eq_left same] at member
      rcases ih child (count+1) member with equal | inside
      · exact Or.inl equal
      · exact Or.inr (List.mem_cons_of_mem next inside)
    · rw [ite_eq_right same] at member
      rcases List.mem_cons.mp member with equal | inside
      · subst row; exact Or.inl rfl
      · rcases ih next 1 inside with equal | inside
        · exact Or.inr (List.mem_cons.mpr (Or.inl equal))
        · exact Or.inr (List.mem_cons_of_mem next inside)

theorem marked_tower_refined_source_aut_ENTIRE_runs_support (children : List LayerFocusShapeCode)
    (row : LayerFocusShapeCode×Nat) (member : row∈markedTowerRefinedSourceAutRuns children) : row.1∈children := by
  cases children with
  | nil => cases member
  | cons child later =>
    exact List.mem_cons.mpr (marked_tower_refined_source_aut_ENTIRE_scan_support child 1 later row member)

theorem marked_tower_refined_source_aut_ENTIRE_child_smaller (children : List LayerFocusShapeCode)
    (row : LayerFocusShapeCode×Nat) (member : row∈markedTowerRefinedSourceAutRuns children) :
    layerFocusShapeSize row.1<layerFocusShapeSize (.node children) := by
  have inside := marked_tower_refined_source_aut_ENTIRE_runs_support children row member
  have below : layerFocusShapeSize row.1≤layerFocusShapeChildrenSize children := by
    rw [layer_focus_shape_children_size_sum]
    exact nat_member_le_list_sum (List.mem_map.mpr ⟨row.1,inside,rfl⟩)
  simp only [layerFocusShapeSize]
  omega

/-- Actual pure source run value on ALL raw tuples. It is not declared
to count graph automorphisms outside the derived canonical source stock. -/
def markedTowerRefinedSourceAutValue (code : LayerFocusShapeCode) : Nat :=
  match code with
  | .node children =>
    ((markedTowerRefinedSourceAutRuns children).attach.map (fun row =>
      markedTowerRefinedSourceAutValue row.val.1 ^ row.val.2 * Factorial row.val.2)).prod
termination_by layerFocusShapeSize code
decreasing_by exact marked_tower_refined_source_aut_ENTIRE_child_smaller children row.val row.property

abbrev MarkedTowerRefinedSourceAutMemo := List (LayerFocusShapeCode×Nat)

def MarkedTowerRefinedSourceAutModels (cache : MarkedTowerRefinedSourceAutMemo) : Prop :=
  MarkedTowerSourceMemoModels (fun code value => value=markedTowerRefinedSourceAutValue code) cache

noncomputable def markedTowerRefinedSourceAutRunLoop {children : List LayerFocusShapeCode}
    (query : {row // row∈markedTowerRefinedSourceAutRuns children} → MarkedTowerRefinedSourceAutMemo → Nat×MarkedTowerRefinedSourceAutMemo) :
    List {row // row∈markedTowerRefinedSourceAutRuns children} → MarkedTowerRefinedSourceAutMemo → Nat×MarkedTowerRefinedSourceAutMemo
  | [],cache => (1,cache)
  | row::rows,cache =>
    let child := query row cache
    let rest := markedTowerRefinedSourceAutRunLoop query rows child.2
    (child.1^row.val.2*Factorial row.val.2*rest.1,rest.2)

/-- Real source LRU miss queries every run's child recursively before
storing its parent; hits skip all descendant calls. -/
noncomputable def markedTowerRefinedSourceAutCached (code : LayerFocusShapeCode) (cache : MarkedTowerRefinedSourceAutMemo) :
    Nat×MarkedTowerRefinedSourceAutMemo :=
  match markedTowerSourceMemoFind code cache with
  | some value => (value,cache)
  | none =>
    match code with
    | .node children =>
      let run := markedTowerRefinedSourceAutRunLoop
        (fun row current => markedTowerRefinedSourceAutCached row.val.1 current)
        (markedTowerRefinedSourceAutRuns children).attach cache
      (run.1,markedTowerSourceMemoStore (.node children) run.1 run.2)
termination_by layerFocusShapeSize code
decreasing_by exact marked_tower_refined_source_aut_ENTIRE_child_smaller children row.val row.property

theorem marked_tower_refined_source_aut_ENTIRE_run_loop {children : List LayerFocusShapeCode}
    (query : {row // row∈markedTowerRefinedSourceAutRuns children} → MarkedTowerRefinedSourceAutMemo → Nat×MarkedTowerRefinedSourceAutMemo)
    (correct : ∀ row cache,MarkedTowerRefinedSourceAutModels cache →
      (query row cache).1=markedTowerRefinedSourceAutValue row.val.1 ∧ MarkedTowerRefinedSourceAutModels (query row cache).2)
    (rows : List {row // row∈markedTowerRefinedSourceAutRuns children}) (cache : MarkedTowerRefinedSourceAutMemo)
    (models : MarkedTowerRefinedSourceAutModels cache) :
    let run := markedTowerRefinedSourceAutRunLoop query rows cache
    run.1=(rows.map (fun row => markedTowerRefinedSourceAutValue row.val.1^row.val.2*Factorial row.val.2)).prod ∧
      MarkedTowerRefinedSourceAutModels run.2 := by
  induction rows generalizing cache with
  | nil => exact ⟨rfl,models⟩
  | cons row rows ih =>
    have first := correct row cache models
    have rest := ih (query row cache).2 first.2
    refine ⟨?_,rest.2⟩
    dsimp only [markedTowerRefinedSourceAutRunLoop]
    rw [first.1,rest.1]
    rfl

theorem marked_tower_refined_source_aut_ENTIRE_cache_execution (code : LayerFocusShapeCode)
    (cache : MarkedTowerRefinedSourceAutMemo) (models : MarkedTowerRefinedSourceAutModels cache) :
    let run := markedTowerRefinedSourceAutCached code cache
    run.1=markedTowerRefinedSourceAutValue code ∧ MarkedTowerRefinedSourceAutModels run.2 := by
  have all : ∀ size code,layerFocusShapeSize code=size → ∀ cache,MarkedTowerRefinedSourceAutModels cache →
      let run := markedTowerRefinedSourceAutCached code cache
      run.1=markedTowerRefinedSourceAutValue code ∧ MarkedTowerRefinedSourceAutModels run.2 := by
    intro size
    induction size using Nat.strongRecOn with
    | ind size ih =>
      intro code same cache models
      rw [markedTowerRefinedSourceAutCached.eq_def]
      cases found : markedTowerSourceMemoFind code cache with
      | some value => exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ models value found,models⟩
      | none =>
        cases code with
        | node children =>
          have loop := marked_tower_refined_source_aut_ENTIRE_run_loop
            (fun row current => markedTowerRefinedSourceAutCached row.val.1 current)
            (fun row current currentModels => ih (layerFocusShapeSize row.val.1)
              (by have smaller := marked_tower_refined_source_aut_ENTIRE_child_smaller children row.val row.property; omega)
              row.val.1 rfl current currentModels) (markedTowerRefinedSourceAutRuns children).attach cache models
          have value : (markedTowerRefinedSourceAutRunLoop
              (fun row current => markedTowerRefinedSourceAutCached row.val.1 current)
              (markedTowerRefinedSourceAutRuns children).attach cache).1=markedTowerRefinedSourceAutValue (.node children) := by
            rw [loop.1,markedTowerRefinedSourceAutValue.eq_def]
          exact ⟨value,marked_tower_source_memo_ENTIRE_store _ _ _ _ loop.2 value⟩
  exact all (layerFocusShapeSize code) code rfl cache models


theorem marked_tower_refined_source_aut_ENTIRE_scan_prefix (child : LayerFocusShapeCode) (count n : Nat)
    (later : List LayerFocusShapeCode) :
    markedTowerRefinedSourceAutScan child count (List.replicate n child++later)=markedTowerRefinedSourceAutScan child (count+n) later := by
  induction n generalizing count with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,markedTowerRefinedSourceAutScan,ite_true]
    rw [ih]
    congr 1
    omega

theorem marked_tower_refined_source_aut_ENTIRE_runs_prefix (child : LayerFocusShapeCode) (n : Nat)
    (later : List LayerFocusShapeCode) (absent : child∉later) :
    markedTowerRefinedSourceAutRuns (List.replicate (n+1) child++later)=
      (child,n+1)::markedTowerRefinedSourceAutRuns later := by
  simp only [List.replicate_succ,List.cons_append,markedTowerRefinedSourceAutRuns]
  rw [marked_tower_refined_source_aut_ENTIRE_scan_prefix]
  have count : 1+n=n+1 := by omega
  rw [count]
  cases later with
  | nil => rfl
  | cons next later =>
    have different : next≠child := fun same => absent (List.mem_cons.mpr (Or.inl same.symm))
    rw [markedTowerRefinedSourceAutScan,ite_eq_right different]

theorem marked_tower_refined_source_aut_ENTIRE_scan_keys (child : LayerFocusShapeCode) (count : Nat)
    (later : List LayerFocusShapeCode) (tag : LayerFocusShapeCode) :
    tag∈(markedTowerRefinedSourceAutScan child count later).map Prod.fst ↔ tag=child ∨ tag∈later := by
  induction later generalizing child count with
  | nil => simp [markedTowerRefinedSourceAutScan]
  | cons next later ih =>
    by_cases same : next=child
    · subst next
      simp [markedTowerRefinedSourceAutScan,ih]
    · simp [markedTowerRefinedSourceAutScan,same,ih]

theorem marked_tower_refined_source_aut_ENTIRE_runs_keys (children : List LayerFocusShapeCode) (tag : LayerFocusShapeCode) :
    tag∈(markedTowerRefinedSourceAutRuns children).map Prod.fst ↔ tag∈children := by
  cases children with
  | nil => rfl
  | cons child later => simpa only [markedTowerRefinedSourceAutRuns,List.mem_cons] using marked_tower_refined_source_aut_ENTIRE_scan_keys child 1 later tag

theorem marked_tower_refined_source_aut_ENTIRE_grouped_keys_unique
    (pool children : List LayerFocusShapeCode) (distinct : pool.Nodup) (ordered : LayerFocusShapePoolChildren pool children) :
    ((markedTowerRefinedSourceAutRuns children).map Prod.fst).Nodup := by
  induction pool generalizing children with
  | nil => change children=[] at ordered; subst children; exact List.nodup_nil
  | cons child pool ih =>
    obtain ⟨n,later,shape,laterOrdered⟩ := ordered
    have fresh := (List.nodup_cons.mp distinct).1
    have rest := ih later (List.nodup_cons.mp distinct).2 laterOrdered
    have absent : child∉later := fun member => fresh (layer_focus_shape_pool_children_support pool later laterOrdered child member)
    rw [shape]
    cases n with
    | zero => exact rest
    | succ n =>
      rw [marked_tower_refined_source_aut_ENTIRE_runs_prefix child n later absent]
      exact List.nodup_cons.mpr ⟨fun member => absent ((marked_tower_refined_source_aut_ENTIRE_runs_keys later child).mp member),rest⟩

theorem marked_tower_refined_source_aut_ENTIRE_scan_counts (child : LayerFocusShapeCode) (count : Nat)
    (later : List LayerFocusShapeCode) (tag : LayerFocusShapeCode) :
    ((markedTowerRefinedSourceAutScan child count later).map (fun row => if row.1=tag then row.2 else 0)).sum=
      (if child=tag then count else 0)+later.countP (fun code => decide (code=tag)) := by
  induction later generalizing child count with
  | nil => simp [markedTowerRefinedSourceAutScan]
  | cons next later ih =>
    by_cases same : next=child
    · subst next
      by_cases hit : child=tag <;> simp [markedTowerRefinedSourceAutScan,ih,hit,Nat.add_assoc,Nat.add_comm]
    · by_cases hit : next=tag
      · subst next
        simp [markedTowerRefinedSourceAutScan,same,ih,Ne.symm same,Nat.add_comm]
      · simp [markedTowerRefinedSourceAutScan,same,ih,hit]

theorem marked_tower_refined_source_aut_ENTIRE_runs_counts (children : List LayerFocusShapeCode) (tag : LayerFocusShapeCode) :
    ((markedTowerRefinedSourceAutRuns children).map (fun row => if row.1=tag then row.2 else 0)).sum=
      children.countP (fun code => decide (code=tag)) := by
  cases children with
  | nil => rfl
  | cons child later =>
    rw [markedTowerRefinedSourceAutRuns,marked_tower_refined_source_aut_ENTIRE_scan_counts]
    by_cases same : child=tag <;> simp [same,Nat.add_comm]

theorem marked_tower_refined_source_aut_ENTIRE_absent_sum (rows : List (LayerFocusShapeCode×Nat))
    (tag : LayerFocusShapeCode) (absent : tag∉rows.map Prod.fst) :
    (rows.map (fun row => if row.1=tag then row.2 else 0)).sum=0 := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have different : row.1≠tag := fun same => absent (List.mem_cons.mpr (Or.inl same.symm))
    have later : tag∉rows.map Prod.fst := fun member => absent (List.mem_cons_of_mem _ member)
    simp only [List.map_cons,List.sum_cons,ite_eq_right different,ih later,Nat.zero_add]

theorem marked_tower_refined_source_aut_ENTIRE_unique_sum_entry (rows : List (LayerFocusShapeCode×Nat))
    (distinct : (rows.map Prod.fst).Nodup) (row : LayerFocusShapeCode×Nat) (member : row∈rows) :
    (rows.map (fun current => if current.1=row.1 then current.2 else 0)).sum=row.2 := by
  induction rows with
  | nil => cases member
  | cons first rows ih =>
    rcases List.mem_cons.mp member with same | inside
    · subst row
      simp only [List.map_cons,List.sum_cons,ite_true]
      rw [marked_tower_refined_source_aut_ENTIRE_absent_sum rows first.1 (List.nodup_cons.mp distinct).1,Nat.add_zero]
    · have different : first.1≠row.1 := fun same =>
        (List.nodup_cons.mp distinct).1 (List.mem_map.mpr ⟨row,inside,same.symm⟩)
      simp only [List.map_cons,List.sum_cons,ite_eq_right different,Nat.zero_add]
      exact ih (List.nodup_cons.mp distinct).2 inside

theorem marked_tower_refined_source_aut_ENTIRE_run_multiplicity
    (pool children : List LayerFocusShapeCode) (distinct : pool.Nodup) (ordered : LayerFocusShapePoolChildren pool children)
    (row : LayerFocusShapeCode×Nat) (member : row∈markedTowerRefinedSourceAutRuns children) :
    row.2=children.countP (fun child => decide (child=row.1)) :=
  (marked_tower_refined_source_aut_ENTIRE_unique_sum_entry _
    (marked_tower_refined_source_aut_ENTIRE_grouped_keys_unique pool children distinct ordered) row member).symm.trans
      (marked_tower_refined_source_aut_ENTIRE_runs_counts children row.1)

theorem marked_tower_refined_source_aut_ENTIRE_grouped_factorials
    (pool children : List LayerFocusShapeCode) (distinct : pool.Nodup) (ordered : LayerFocusShapePoolChildren pool children) :
    ((markedTowerRefinedSourceAutRuns children).map (fun row => Factorial row.2)).prod=layerFocusShapeChildPermutationWeight children := by
  have keyPermutation : ((markedTowerRefinedSourceAutRuns children).map Prod.fst).Perm (layerFocusShapeDistinctChildren children) :=
    (List.perm_ext_iff_of_nodup
      (marked_tower_refined_source_aut_ENTIRE_grouped_keys_unique pool children distinct ordered)
      (layer_focus_shape_distinct_children_nodup children)).mpr (fun tag =>
        (marked_tower_refined_source_aut_ENTIRE_runs_keys children tag).trans
          (layer_focus_shape_distinct_children_mem children tag).symm)
  have weighted := keyPermutation.map (fun child => Factorial (children.countP (fun code => decide (code=child))))
  rw [List.map_map] at weighted
  have values : (markedTowerRefinedSourceAutRuns children).map (fun row => Factorial row.2)=
      (markedTowerRefinedSourceAutRuns children).map (fun row => Factorial (children.countP (fun code => decide (code=row.1)))) :=
    List.map_congr_left (fun row member => congrArg Factorial
      (marked_tower_refined_source_aut_ENTIRE_run_multiplicity pool children distinct ordered row member))
  rw [values]
  exact permutation_product_nat weighted

theorem marked_tower_refined_source_aut_ENTIRE_scan_powers (value : LayerFocusShapeCode → Nat)
    (child : LayerFocusShapeCode) (count : Nat) (later : List LayerFocusShapeCode) :
    ((markedTowerRefinedSourceAutScan child count later).map (fun row => value row.1^row.2)).prod=
      value child^count*(later.map value).prod := by
  induction later generalizing child count with
  | nil => simp [markedTowerRefinedSourceAutScan]
  | cons next later ih =>
    by_cases same : next=child
    · subst next
      simp [markedTowerRefinedSourceAutScan,ih,Nat.pow_succ,Nat.mul_assoc]
    · simp [markedTowerRefinedSourceAutScan,same,ih]

theorem marked_tower_refined_source_aut_ENTIRE_runs_powers (value : LayerFocusShapeCode → Nat)
    (children : List LayerFocusShapeCode) :
    ((markedTowerRefinedSourceAutRuns children).map (fun row => value row.1^row.2)).prod=(children.map value).prod := by
  cases children with
  | nil => rfl
  | cons child later => simpa only [markedTowerRefinedSourceAutRuns,Nat.pow_one,List.map_cons,List.prod_cons] using
      marked_tower_refined_source_aut_ENTIRE_scan_powers value child 1 later

theorem marked_tower_refined_source_aut_ENTIRE_product_split (rows : List (LayerFocusShapeCode×Nat)) (value : LayerFocusShapeCode → Nat) :
    (rows.map (fun row => value row.1^row.2*Factorial row.2)).prod=
      (rows.map (fun row => value row.1^row.2)).prod*(rows.map (fun row => Factorial row.2)).prod := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp only [List.map_cons,List.prod_cons,ih,Nat.mul_assoc,Nat.mul_left_comm]

theorem marked_tower_refined_source_aut_ENTIRE_node_value (children : List LayerFocusShapeCode) :
    markedTowerRefinedSourceAutValue (.node children)=
      ((markedTowerRefinedSourceAutRuns children).map (fun row => markedTowerRefinedSourceAutValue row.1^row.2*Factorial row.2)).prod := by
  rw [markedTowerRefinedSourceAutValue.eq_def]
  have same :
      ((markedTowerRefinedSourceAutRuns children).attach.map Subtype.val).map
        (fun row => markedTowerRefinedSourceAutValue row.1^row.2*Factorial row.2)=
      (markedTowerRefinedSourceAutRuns children).map (fun row => markedTowerRefinedSourceAutValue row.1^row.2*Factorial row.2) := by
    rw [List.attach_map_subtype_val]
  exact congrArg List.prod (by simpa only [List.map_map,Function.comp_def] using same)


theorem marked_tower_refined_source_aut_ENTIRE_node_iso_child_code (size : Nat) (children : List LayerFocusShapeCode)
    (generated : LayerFocusShapeCode.node children∈markedTowerRefinedSourceLiteralShapes (size+1))
    (data : LayerFocusShapeNodeIsoData children children) (index : Fin children.length) :
    children[(data.slots.forward index).val]=children[index.val] := by
  have first := marked_tower_refined_source_literal_shapes_ENTIRE_generated_child size children generated children[index.val]
    (List.mem_of_getElem (h:=index.isLt) rfl)
  have second := marked_tower_refined_source_literal_shapes_ENTIRE_generated_child size children generated children[(data.slots.forward index).val]
    (List.mem_of_getElem (h:=(data.slots.forward index).isLt) rfl)
  have sameSize := layer_focus_shape_tree_iso_size _ _ (data.children index)
  exact (marked_tower_refined_source_literal_shapes_ENTIRE_iso_unique_size (layerFocusShapeSize children[index.val]) _ _
    first.1 (by rw [sameSize]; exact second.1) (data.children index)).symm

noncomputable def markedTowerRefinedSourceAutCoordinatesOfData (size : Nat)
    (children : List LayerFocusShapeCode)
    (generated : LayerFocusShapeCode.node children ∈ markedTowerRefinedSourceLiteralShapes (size + 1))
    (data : LayerFocusShapeNodeIsoData children children) : LayerFocusShapeAutomorphismCoordinates children :=
  (⟨data.slots, marked_tower_refined_source_aut_ENTIRE_node_iso_child_code size children generated data⟩,
    fun index => layerFocusShapeIsoTargetCast (data.children index)
      (marked_tower_refined_source_aut_ENTIRE_node_iso_child_code size children generated data index))

theorem marked_tower_refined_source_aut_ENTIRE_data_coordinates (size : Nat)
    (children : List LayerFocusShapeCode)
    (generated : LayerFocusShapeCode.node children ∈ markedTowerRefinedSourceLiteralShapes (size + 1))
    (data : LayerFocusShapeNodeIsoData children children) :
    layerFocusShapeAutomorphismDataOfCoordinates children
      (markedTowerRefinedSourceAutCoordinatesOfData size children generated data) = data := by
  cases data with
  | mk slots childIsos =>
    have same : (fun index => layerFocusShapeIsoTargetCast
        (layerFocusShapeIsoTargetCast (childIsos index)
          (marked_tower_refined_source_aut_ENTIRE_node_iso_child_code size children generated ⟨slots, childIsos⟩ index))
        (marked_tower_refined_source_aut_ENTIRE_node_iso_child_code size children generated ⟨slots, childIsos⟩ index).symm) = childIsos := by
      funext index
      exact layer_focus_shape_iso_target_cast_inverse _ _
    exact congrArg (LayerFocusShapeNodeIsoData.mk slots) same

theorem marked_tower_refined_source_aut_ENTIRE_coordinates_data (size : Nat)
    (children : List LayerFocusShapeCode)
    (generated : LayerFocusShapeCode.node children ∈ markedTowerRefinedSourceLiteralShapes (size + 1))
    (coordinates : LayerFocusShapeAutomorphismCoordinates children) :
    markedTowerRefinedSourceAutCoordinatesOfData size children generated
      (layerFocusShapeAutomorphismDataOfCoordinates children coordinates) = coordinates := by
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · funext index
    change layerFocusShapeIsoTargetCast
      (layerFocusShapeIsoTargetCast (coordinates.snd index) (coordinates.fst.property index).symm)
        (marked_tower_refined_source_aut_ENTIRE_node_iso_child_code size children generated
          (layerFocusShapeAutomorphismDataOfCoordinates children coordinates) index) = coordinates.snd index
    exact layer_focus_shape_iso_target_cast_inverse _ (coordinates.fst.property index).symm

/-- Every actual automorphism of a generated node corresponds bijectively
to a permutation among equal child codes and independent child automorphisms.
Both inverse laws are proved for the literal whole-tree isomorphisms. -/
noncomputable def markedTowerRefinedSourceAutCoordinateLabels (size : Nat)
    (children : List LayerFocusShapeCode)
    (generated : LayerFocusShapeCode.node children ∈ markedTowerRefinedSourceLiteralShapes (size + 1)) :
    LabelIso (LayerFocusShapeTreeAutomorphism (.node children)) (LayerFocusShapeAutomorphismCoordinates children) :=
  (layerFocusShapeNodeIsomorphismLabels children children).trans {
    forward := markedTowerRefinedSourceAutCoordinatesOfData size children generated
    backward := layerFocusShapeAutomorphismDataOfCoordinates children
    left_inverse := marked_tower_refined_source_aut_ENTIRE_data_coordinates size children generated
    right_inverse := marked_tower_refined_source_aut_ENTIRE_coordinates_data size children generated }

/-- Actual source-child coordinates count ALL physical root/parent
preserving automorphisms: equal-code child permutations and independent
child graph automorphisms, with both coordinate inverses retained. -/
theorem marked_tower_refined_source_aut_ENTIRE_node_graph_count (size : Nat) (children : List LayerFocusShapeCode)
    (generated : LayerFocusShapeCode.node children ∈ markedTowerRefinedSourceLiteralShapes (size + 1)) :
    (layerFocusShapeTreeAutomorphismListing (.node children)).elements.length =
      layerFocusShapeChildPermutationWeight children *
        (children.map (fun child => (layerFocusShapeTreeAutomorphismListing child).elements.length)).prod := by
  let permutations := coloredPermutationListing (finListing children.length)
    (fun index => children[index.val])
  let choices := generalPiListing (finListing children.length)
    (fun index => layerFocusShapeTreeAutomorphismListing children[index.val])
  let coordinates := productListing permutations choices
  let labels := markedTowerRefinedSourceAutCoordinateLabels size children generated
  have counted := bijection_listing_length (layerFocusShapeTreeAutomorphismListing (.node children))
    coordinates labels.forward labels.backward labels.left_inverse labels.right_inverse
  have independent := cardinality_pi_general (finListing children.length)
    (fun index => ⟨layerFocusShapeTreeAutomorphismListing children[index.val]⟩) ⟨choices⟩
  rw [cardinality_from_listing _ choices] at independent
  have listingSizes : ∀ index : Fin children.length,
      finiteCardinality ⟨layerFocusShapeTreeAutomorphismListing children[index.val]⟩ =
        (layerFocusShapeTreeAutomorphismListing children[index.val]).elements.length :=
    fun index => cardinality_from_listing _ _
  have sameSizes : ((finListing children.length).elements.map (fun index =>
      finiteCardinality ⟨layerFocusShapeTreeAutomorphismListing children[index.val]⟩)) =
    ((finListing children.length).elements.map (fun index =>
      (layerFocusShapeTreeAutomorphismListing children[index.val]).elements.length)) := by
    apply List.map_congr_left
    intro index _
    exact listingSizes index
  rw [sameSizes] at independent
  have word : (finListing children.length).elements.map (fun index => children[index.val]) = children := by
    simp only [finListing, List.finRange, List.map_ofFn, Function.comp_def, List.ofFn_getElem]
  change choices.elements.length = ((finListing children.length).elements.map
    ((fun code => (layerFocusShapeTreeAutomorphismListing code).elements.length) ∘
      (fun index => children[index.val]))).prod at independent
  rw [← List.map_map, word] at independent
  exact counted.trans ((listProduct_length permutations.elements choices.elements).trans
    ((congrArg (fun count => count * choices.elements.length)
      (layer_focus_shape_child_permutation_weight children)).trans
        (congrArg (fun count => layerFocusShapeChildPermutationWeight children * count) independent)))

theorem marked_tower_refined_source_aut_ENTIRE_weight_graph_count (size : Nat) (code : LayerFocusShapeCode)
    (generated : code ∈ markedTowerRefinedSourceLiteralShapes size) :
    layerFocusShapeAutomorphismWeight code = (layerFocusShapeTreeAutomorphismListing code).elements.length := by
  have all : ∀ size (code : LayerFocusShapeCode), code ∈ markedTowerRefinedSourceLiteralShapes size →
      layerFocusShapeAutomorphismWeight code = (layerFocusShapeTreeAutomorphismListing code).elements.length := by
    intro size
    induction size using Nat.strongRecOn with
    | ind size ih =>
      intro code generated
      cases size with
      | zero => simp only [marked_tower_refined_source_literal_shapes_zero, List.not_mem_nil] at generated
      | succ size =>
        cases code with
        | node children =>
          rw [layerFocusShapeAutomorphismWeight, layer_focus_shape_child_automorphism_product,
            marked_tower_refined_source_aut_ENTIRE_node_graph_count size children generated]
          apply congrArg (fun count => layerFocusShapeChildPermutationWeight children * count)
          apply congrArg List.prod
          apply List.map_congr_left
          intro child member
          have smaller := marked_tower_refined_source_literal_shapes_ENTIRE_generated_child size children generated child member
          exact ih (layerFocusShapeSize child) smaller.2 child smaller.1
  exact all size code generated


/-- Actual run recursion equals the independent mathematical weight on
EVERY generated source tuple. Canonical runs and all child conditions
are derived from the actual source generator, not supplied grammar. -/
theorem marked_tower_refined_source_aut_ENTIRE_source_value_weight (size : Nat) (code : LayerFocusShapeCode)
    (generated : code∈markedTowerRefinedSourceLiteralShapes size) :
    markedTowerRefinedSourceAutValue code=layerFocusShapeAutomorphismWeight code := by
  have all : ∀ size code,code∈markedTowerRefinedSourceLiteralShapes size →
      markedTowerRefinedSourceAutValue code=layerFocusShapeAutomorphismWeight code := by
    intro size
    induction size using Nat.strongRecOn with
    | ind size ih =>
      intro code generated
      cases size with
      | zero => simp only [marked_tower_refined_source_literal_shapes_zero,List.not_mem_nil] at generated
      | succ size =>
        cases code with
        | node children =>
          have ordered := ((marked_tower_refined_source_literal_shapes_ENTIRE_node_mem size children).mp generated).1
          rw [marked_tower_refined_source_aut_ENTIRE_node_value,marked_tower_refined_source_aut_ENTIRE_product_split,
            marked_tower_refined_source_aut_ENTIRE_runs_powers,
            marked_tower_refined_source_aut_ENTIRE_grouped_factorials (markedTowerRefinedSourceLiteralShapePool size) children
              (marked_tower_refined_source_literal_shapes_ENTIRE_pool_nodup size) ordered,
            layerFocusShapeAutomorphismWeight,layer_focus_shape_child_automorphism_product]
          have childValues : children.map markedTowerRefinedSourceAutValue=children.map layerFocusShapeAutomorphismWeight := by
            apply List.map_congr_left
            intro child member
            have smaller := marked_tower_refined_source_literal_shapes_ENTIRE_generated_child size children generated child member
            exact ih (layerFocusShapeSize child) smaller.2 child smaller.1
          rw [childValues]
          exact Nat.mul_comm _ _
  exact all size code generated

/-- The SAME actual recursive LRU counts the WHOLE physical graph
automorphism group, with its complete updated model. -/
theorem marked_tower_refined_source_aut_ENTIRE_cached_graph_denominator (size : Nat) (code : LayerFocusShapeCode)
    (generated : code∈markedTowerRefinedSourceLiteralShapes size) (cache : MarkedTowerRefinedSourceAutMemo)
    (models : MarkedTowerRefinedSourceAutModels cache) :
    let run := markedTowerRefinedSourceAutCached code cache
    run.1=(layerFocusShapeTreeAutomorphismListing code).elements.length ∧ MarkedTowerRefinedSourceAutModels run.2 := by
  have execution := marked_tower_refined_source_aut_ENTIRE_cache_execution code cache models
  exact ⟨execution.1.trans ((marked_tower_refined_source_aut_ENTIRE_source_value_weight size code generated).trans
    (marked_tower_refined_source_aut_ENTIRE_weight_graph_count size code generated)),execution.2⟩


/-- Both physical automorphism maps are literal conjugations of their
root/parent-preserving label maps. Their inverse laws keep every vertex. -/
def markedTowerRefinedSourceAutConjugation {first second : LayerFocusShapeCode}
    (iso : RootedParentTreeIso (layerFocusShapeTree first) (layerFocusShapeTree second)) :
    LabelIso (LayerFocusShapeTreeAutomorphism first) (LayerFocusShapeTreeAutomorphism second) where
  forward automorphism := iso.symm.trans (automorphism.trans iso)
  backward automorphism := iso.trans (automorphism.trans iso.symm)
  left_inverse automorphism := by
    apply rooted_parent_tree_iso_ext
    intro vertex
    change iso.labels.backward (iso.labels.forward (automorphism.labels.forward
      (iso.labels.backward (iso.labels.forward vertex))))=automorphism.labels.forward vertex
    simp only [iso.labels.left_inverse]
  right_inverse automorphism := by
    apply rooted_parent_tree_iso_ext
    intro vertex
    change iso.labels.forward (iso.labels.backward (automorphism.labels.forward
      (iso.labels.forward (iso.labels.backward vertex))))=automorphism.labels.forward vertex
    simp only [iso.labels.right_inverse]

theorem marked_tower_refined_source_aut_ENTIRE_isomorphic_graph_counts {first second : LayerFocusShapeCode}
    (iso : RootedParentTreeIso (layerFocusShapeTree first) (layerFocusShapeTree second)) :
    (layerFocusShapeTreeAutomorphismListing first).elements.length=(layerFocusShapeTreeAutomorphismListing second).elements.length :=
  bijection_listing_length (layerFocusShapeTreeAutomorphismListing first) (layerFocusShapeTreeAutomorphismListing second)
    (markedTowerRefinedSourceAutConjugation iso).forward (markedTowerRefinedSourceAutConjugation iso).backward
    (markedTowerRefinedSourceAutConjugation iso).left_inverse (markedTowerRefinedSourceAutConjugation iso).right_inverse

/-- SAME actual recursive source-cache result equals the normalized
native graph denominator and is positive, with full cache preservation.
Literal source/native code identity is never assumed. -/
theorem marked_tower_refined_source_aut_ENTIRE_normalized_denominator {size : Nat}
    (code : MarkedTowerRefinedSourceLiteralShapeCode size) (cache : MarkedTowerRefinedSourceAutMemo)
    (models : MarkedTowerRefinedSourceAutModels cache) :
    let run := markedTowerRefinedSourceAutCached code.val cache
    run.1=layerFocusShapeAutomorphismWeight (markedTowerRefinedSourceLiteralShapeToNative code).val ∧
      0<run.1 ∧ MarkedTowerRefinedSourceAutModels run.2 := by
  have counted := marked_tower_refined_source_aut_ENTIRE_cached_graph_denominator size code.val code.property cache models
  have normalized := marked_tower_refined_source_aut_ENTIRE_isomorphic_graph_counts (markedTowerRefinedSourceLiteralShapeToNativeIso code)
  have weight := layer_focus_shape_automorphism_weight_generated size (markedTowerRefinedSourceLiteralShapeToNative code).val
    (markedTowerRefinedSourceLiteralShapeToNative code).property
  refine ⟨counted.1.trans (normalized.symm.trans weight.symm),?_,counted.2⟩
  rw [counted.1]
  exact finite_listing_positive (layerFocusShapeTreeAutomorphismListing code.val) (layerFocusShapeIdentityAutomorphism code.val)

theorem marked_tower_refined_source_aut_ENTIRE_cold_normalized_denominator {size : Nat}
    (code : MarkedTowerRefinedSourceLiteralShapeCode size) :
    let run := markedTowerRefinedSourceAutCached code.val []
    run.1=layerFocusShapeAutomorphismWeight (markedTowerRefinedSourceLiteralShapeToNative code).val ∧
      0<run.1 ∧ MarkedTowerRefinedSourceAutModels run.2 :=
  marked_tower_refined_source_aut_ENTIRE_normalized_denominator code [] (marked_tower_source_memo_ENTIRE_empty _)

theorem marked_tower_refined_source_aut_ENTIRE_cache_hit (code : LayerFocusShapeCode) (cache : MarkedTowerRefinedSourceAutMemo)
    (value : Nat) (found : markedTowerSourceMemoFind code cache=some value) :
    markedTowerRefinedSourceAutCached code cache=(value,cache) := by
  rw [markedTowerRefinedSourceAutCached.eq_def,found]

theorem marked_tower_refined_source_aut_ENTIRE_cache_stored (code : LayerFocusShapeCode) (cache : MarkedTowerRefinedSourceAutMemo) :
    let run := markedTowerRefinedSourceAutCached code cache
    markedTowerSourceMemoFind code run.2=some run.1 := by
  rw [markedTowerRefinedSourceAutCached.eq_def]
  cases found : markedTowerSourceMemoFind code cache with
  | some value => exact found
  | none => cases code with | node children => exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_refined_source_aut_ENTIRE_cache_repeat (code : LayerFocusShapeCode) (cache : MarkedTowerRefinedSourceAutMemo) :
    let run := markedTowerRefinedSourceAutCached code cache
    markedTowerRefinedSourceAutCached code run.2=run :=
  marked_tower_refined_source_aut_ENTIRE_cache_hit code _ _ (marked_tower_refined_source_aut_ENTIRE_cache_stored code cache)

/-- The actual recursive shape generator feeds the SAME source auto
API on EVERY returned code; source canonicality is DERIVED from its run.
Both complete cache models and the normalized graph denominator hold. -/
theorem marked_tower_refined_source_aut_ENTIRE_after_actual_shape_generator
    (size : Nat) (shapeCache : MarkedTowerRefinedSourceLiteralShapeMemo) (shapeModels : MarkedTowerRefinedSourceLiteralShapeModels shapeCache)
    (autoCache : MarkedTowerRefinedSourceAutMemo) (autoModels : MarkedTowerRefinedSourceAutModels autoCache) :
    let shapes := markedTowerRefinedSourceLiteralShapesCached size shapeCache
    MarkedTowerRefinedSourceLiteralShapeModels shapes.2 ∧ ∀ code∈shapes.1,
      let run := markedTowerRefinedSourceAutCached code autoCache
      run.1=(layerFocusShapeTreeAutomorphismListing code).elements.length ∧
        0<run.1 ∧ MarkedTowerRefinedSourceAutModels run.2 := by
  have generated := marked_tower_refined_source_literal_shapes_ENTIRE_cache_execution size shapeCache shapeModels
  refine ⟨generated.2,?_⟩
  intro code member
  have canonical : code∈markedTowerRefinedSourceLiteralShapes size := generated.1 ▸ member
  have counted := marked_tower_refined_source_aut_ENTIRE_cached_graph_denominator size code canonical autoCache autoModels
  refine ⟨counted.1,?_,counted.2⟩
  rw [counted.1]
  exact finite_listing_positive (layerFocusShapeTreeAutomorphismListing code) (layerFocusShapeIdentityAutomorphism code)

end ReducibleFlow.Formal

-- FR617: actual literal-source DFS/fpred/classes and seven-helper positive shape engine, full raw DP groups and all-order forest/Cayley census.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem marked_tower_refined_source_literal_DFS_ENTIRE_cone_population
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈markedTowerRefinedSourceLiteralShapes (c+1)) :
    (layerFocusShapeVertexListing code).elements.length=c := by
  rw [layer_focus_shape_vertex_listing_length,marked_tower_refined_source_literal_shapes_ENTIRE_size (c+1) code generated]
  omega

noncomputable def markedTowerRefinedSourceLiteralShapeLabels {c : Nat} (code : LayerFocusShapeCode)
    (generated : code∈markedTowerRefinedSourceLiteralShapes (c+1)) : LabelIso (LayerFocusShapeVertex code) (Fin c) :=
  equalSizeLabelIso (layerFocusShapeVertexListing code) (finListing c)
    ((marked_tower_refined_source_literal_DFS_ENTIRE_cone_population code generated).trans (fin_listing_length c).symm)

noncomputable def markedTowerRefinedSourceLiteralShapeFocus {c : Nat} (code : LayerFocusShapeCode)
    (generated : code∈markedTowerRefinedSourceLiteralShapes (c+1)) : RootedFocusForest (Fin c) :=
  transportForest (markedTowerRefinedSourceLiteralShapeLabels code generated) (layerFocusShapeForest code)

noncomputable def markedTowerRefinedSourceLiteralShapeDPTable {c : Nat} (code : LayerFocusShapeCode)
    (generated : code∈markedTowerRefinedSourceLiteralShapes (c+1)) (physical : Nat) (present : Bool) :
    FiniteWeightedTable ((Nat×Nat×Bool)×List (Nat×Bool)) :=
  markedTowerRefinedSourceFocusDPTable (markedTowerRefinedSourceLiteralShapeFocus code generated) physical present

theorem marked_tower_refined_source_literal_DFS_ENTIRE_complete_length
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈markedTowerRefinedSourceLiteralShapes (c+1)) :
    (markedTowerRefinedSourceDFSFocusRows code).length=c := by
  have lengths := congrArg List.length (marked_tower_refined_source_DFS_ENTIRE_complete_addresses code)
  have erased := congrArg List.length (marked_tower_refined_source_DFS_ENTIRE_complete_erasure code)
  simp only [List.length_map] at lengths erased
  rw [layer_focus_shape_nonroot_length,marked_tower_refined_source_literal_shapes_ENTIRE_size (c+1) code generated] at lengths
  omega

theorem marked_tower_refined_source_literal_DFS_ENTIRE_canonical_backward_address
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈markedTowerRefinedSourceLiteralShapes (c+1)) (i : Fin c) :
    (layerFocusShapeNonrootAddresses code)[i.val]?=
      some ((markedTowerRefinedSourceLiteralShapeLabels code generated).backward i).val := by
  let position : Fin (finListing c).elements.length := ⟨i.val,by simp [finListing]⟩
  have chosen : (listingLabelIso (finListing c)).backward position=i := by
    change (List.finRange c)[i.val]'(by simp)=i
    simp
  have forward := congrArg (listingLabelIso (finListing c)).forward chosen
  rw [(listingLabelIso (finListing c)).right_inverse] at forward
  have bound : i.val<(layerFocusShapeNonrootAddresses code).length := by
    rw [layer_focus_shape_nonroot_length,marked_tower_refined_source_literal_shapes_ENTIRE_size (c+1) code generated]
    omega
  unfold markedTowerRefinedSourceLiteralShapeLabels equalSizeLabelIso LabelIso.trans
  dsimp only [LabelIso.symm]
  rw [←forward]
  change (layerFocusShapeNonrootAddresses code)[i.val]?=
    some ((layerFocusShapeVertexListing code).elements[i.val]'_).val
  simp [layerFocusShapeVertexListing,List.getElem?_eq_getElem bound]

theorem marked_tower_refined_source_literal_DFS_ENTIRE_parent_coordinate
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈markedTowerRefinedSourceLiteralShapes (c+1)) (i : Fin c) :
    (markedTowerRefinedSourceDFSParents code)[i.val]?=
      some (match (markedTowerRefinedSourceLiteralShapeFocus code generated).val i with
        | none => -1 | some target => (target.val : Int)) := by
  let rows := markedTowerRefinedSourceDFSGhostFocusRows code
  let labels := markedTowerRefinedSourceLiteralShapeLabels code generated
  have size : rows.length=c := by
    have erased := congrArg List.length (marked_tower_refined_source_DFS_ENTIRE_complete_erasure code)
    simp only [List.length_map] at erased
    exact erased.trans (marked_tower_refined_source_literal_DFS_ENTIRE_complete_length code generated)
  have bound : i.val<rows.length := by rw [size]; exact i.isLt
  let row := rows[i.val]'bound
  have addressLookup : (rows.map Prod.fst)[i.val]?=some row.1 := by
    simp only [List.getElem?_map,List.getElem?_eq_getElem bound]
    rfl
  have address : row.1=(labels.backward i).val := by
    have actual := marked_tower_refined_source_DFS_ENTIRE_complete_addresses code
    have canonical := marked_tower_refined_source_literal_DFS_ENTIRE_canonical_backward_address code generated i
    change (rows.map Prod.fst)=_ at actual
    rw [actual] at addressLookup
    exact Option.some.inj (addressLookup.symm.trans canonical)
  have parentLookup : (markedTowerRefinedSourceDFSParents code)[i.val]?=some row.2.1 := by
    unfold markedTowerRefinedSourceDFSParents
    rw [←marked_tower_refined_source_DFS_ENTIRE_complete_erasure code,List.map_map]
    change (rows.map (fun row => row.2.1))[i.val]?=some row.2.1
    simp only [List.getElem?_map,List.getElem?_eq_getElem bound]
    rfl
  have member : row∈rows := by
    exact List.mem_iff_getElem.mpr ⟨i.val,bound,rfl⟩
  have linked := marked_tower_refined_source_DFS_ENTIRE_complete_linked code row member
  rcases linked with ⟨external,empty⟩ | ⟨index,parent,found⟩
  · have noParent : (layerFocusShapeForest code).val (labels.backward i)=none := by
      change layerFocusShapeFocusValue code (labels.backward i)=none
      have emptyActual : (labels.backward i).val.dropLast=[] := by rw [←address]; exact empty
      simp [layerFocusShapeFocusValue,emptyActual]
    have canonical : (markedTowerRefinedSourceLiteralShapeFocus code generated).val i=none := by
      change Option.map labels.forward ((layerFocusShapeForest code).val (labels.backward i))=none
      rw [noParent]
      rfl
    rw [canonical]
    exact parentLookup.trans (congrArg some external)
  · have indexBound : index<c := by
      have small := (List.getElem?_eq_some_iff.mp found).1
      change index<(rows.map Prod.fst).length at small
      simpa only [List.length_map,size] using small
    let target : Fin c := ⟨index,indexBound⟩
    have targetAddress : (labels.backward target).val=row.1.dropLast := by
      have actual := marked_tower_refined_source_DFS_ENTIRE_complete_addresses code
      change rows.map Prod.fst=_ at actual
      rw [actual] at found
      have canonical := marked_tower_refined_source_literal_DFS_ENTIRE_canonical_backward_address code generated target
      exact Option.some.inj (canonical.symm.trans found)
    have original : ForestArc (layerFocusShapeForest code) (labels.backward i) (labels.backward target) :=
      (layer_focus_shape_focus_some code _ _).mpr (by rw [←address,targetAddress])
    have canonical : (markedTowerRefinedSourceLiteralShapeFocus code generated).val i=some target :=
      (transported_focus_some_iff labels (layerFocusShapeForest code) i target).mpr original
    rw [canonical]
    exact parentLookup.trans (congrArg some parent)

theorem marked_tower_refined_source_literal_DFS_ENTIRE_parent_vector
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈markedTowerRefinedSourceLiteralShapes (c+1)) :
    markedTowerRefinedSourceDFSParents code=
      markedTowerRefinedSourceFocusParents (markedTowerRefinedSourceLiteralShapeFocus code generated) := by
  apply List.ext_getElem?
  intro j
  by_cases inside : j<c
  · rw [marked_tower_refined_source_literal_DFS_ENTIRE_parent_coordinate code generated ⟨j,inside⟩]
    simp only [markedTowerRefinedSourceFocusParents,List.getElem?_ofFn,dite_eq_left inside] <;> rfl
  · have size : (markedTowerRefinedSourceDFSParents code).length=c := by
      simp only [markedTowerRefinedSourceDFSParents,List.length_map,
        marked_tower_refined_source_literal_DFS_ENTIRE_complete_length code generated]
    rw [List.getElem?_eq_none (by omega)]
    simp [markedTowerRefinedSourceFocusParents,inside]

theorem marked_tower_refined_source_literal_DFS_ENTIRE_actual_parent_vector
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈markedTowerRefinedSourceLiteralShapes (c+1)) :
    (markedTowerRefinedSourceFocusDataArrays code).1=
      markedTowerRefinedSourceFocusParents (markedTowerRefinedSourceLiteralShapeFocus code generated) := by
  rw [marked_tower_refined_source_DFS_ENTIRE_actual_complete_arrays]
  exact marked_tower_refined_source_literal_DFS_ENTIRE_parent_vector code generated

theorem marked_tower_refined_source_literal_DFS_ENTIRE_actual_predecessor_arc
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈markedTowerRefinedSourceLiteralShapes (c+1)) (source target : Fin c) :
    (markedTowerRefinedSourcePredecessors (markedTowerRefinedSourceFocusDataArrays code).1 target.val).testBit source.val=true ↔
      ForestArc (markedTowerRefinedSourceLiteralShapeFocus code generated) source target := by
  rw [marked_tower_refined_source_literal_DFS_ENTIRE_actual_parent_vector code generated]
  exact marked_tower_refined_source_predecessors_ENTIRE_original_focus_arc _ source target

theorem marked_tower_refined_source_literal_DFS_ENTIRE_decoded_focus
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈markedTowerRefinedSourceLiteralShapes (c+1)) :
    markedTowerRefinedSourceDFSDecodedFocus c code=(markedTowerRefinedSourceLiteralShapeFocus code generated).val := by
  funext i
  unfold markedTowerRefinedSourceDFSDecodedFocus
  rw [marked_tower_refined_source_literal_DFS_ENTIRE_actual_parent_vector code generated]
  simp only [markedTowerRefinedSourceFocusParents,List.getElem?_ofFn,dite_eq_left i.isLt]
  cases found : (markedTowerRefinedSourceLiteralShapeFocus code generated).val i with
  | none => simp
  | some target => simp [target.isLt]

noncomputable def markedTowerRefinedSourceLiteralDFSForest {c : Nat} (code : LayerFocusShapeCode)
    (generated : code∈markedTowerRefinedSourceLiteralShapes (c+1)) : RootedFocusForest (Fin c) :=
  ⟨markedTowerRefinedSourceDFSDecodedFocus c code,by
    rw [marked_tower_refined_source_literal_DFS_ENTIRE_decoded_focus code generated]
    exact (markedTowerRefinedSourceLiteralShapeFocus code generated).property⟩

theorem marked_tower_refined_source_literal_DFS_ENTIRE_original_forest
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈markedTowerRefinedSourceLiteralShapes (c+1)) :
    markedTowerRefinedSourceLiteralDFSForest code generated=markedTowerRefinedSourceLiteralShapeFocus code generated :=
  Subtype.ext (marked_tower_refined_source_literal_DFS_ENTIRE_decoded_focus code generated)

theorem marked_tower_refined_source_literal_DFS_ENTIRE_whole_shape_DP
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈markedTowerRefinedSourceLiteralShapes (c+1)) (physical : Nat) (present : Bool) :
    markedTowerRefinedSourceFocusDPTable (markedTowerRefinedSourceLiteralDFSForest code generated) physical present=
      markedTowerRefinedSourceLiteralShapeDPTable code generated physical present := by
  rw [marked_tower_refined_source_literal_DFS_ENTIRE_original_forest]
  rfl




theorem marked_tower_refined_source_literal_DFS_ENTIRE_original_nonleaf_bit
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈markedTowerRefinedSourceLiteralShapes (c+1)) (target : Fin c) :
    ((markedTowerRefinedSourceFocusDataArrays code).2.2)[target.val]?=some true ↔
      FocusHasChild (markedTowerRefinedSourceLiteralShapeFocus code generated) target := by
  rw [marked_tower_refined_source_DFS_ENTIRE_actual_nonleaf_targets,
    marked_tower_refined_source_literal_DFS_ENTIRE_actual_parent_vector code generated]
  unfold markedTowerRefinedSourceFocusParents FocusHasChild ForestArc
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨source,same⟩
    cases found : (markedTowerRefinedSourceLiteralShapeFocus code generated).val source with
    | none => simp only [found] at same; omega
    | some parent =>
      simp only [found] at same
      have equal : parent=target := Fin.ext (by omega)
      exact ⟨source,found.trans (congrArg some equal)⟩
  · rintro ⟨source,found⟩
    exact ⟨source,by rw [found]⟩

theorem marked_tower_refined_source_literal_DFS_ENTIRE_original_root_bit
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈markedTowerRefinedSourceLiteralShapes (c+1)) (source : Fin c) :
    ((markedTowerRefinedSourceFocusDataArrays code).2.1)[source.val]?=some true ↔
      FocusIsUp (markedTowerRefinedSourceLiteralShapeFocus code generated) source := by
  rw [marked_tower_refined_source_DFS_ENTIRE_actual_root_flags,
    marked_tower_refined_source_literal_DFS_ENTIRE_actual_parent_vector code generated]
  unfold markedTowerRefinedSourceFocusParents FocusIsUp
  rw [List.getElem?_map,List.getElem?_ofFn,dite_eq_left source.isLt]
  cases found : (markedTowerRefinedSourceLiteralShapeFocus code generated).val source with
  | none => simp
  | some parent =>
    have different : (parent.val : Int)≠-1 := by omega
    simp [different]

theorem marked_tower_refined_source_literal_DFS_ENTIRE_actual_array_lengths
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈markedTowerRefinedSourceLiteralShapes (c+1)) :
    (markedTowerRefinedSourceFocusDataArrays code).1.length=c ∧
      (markedTowerRefinedSourceFocusDataArrays code).2.1.length=c ∧
      (markedTowerRefinedSourceFocusDataArrays code).2.2.length=c := by
  rw [marked_tower_refined_source_DFS_ENTIRE_actual_complete_arrays]
  simp [markedTowerRefinedSourceDFSArrays,marked_tower_refined_source_literal_DFS_ENTIRE_complete_length code generated]

theorem marked_tower_refined_source_literal_DFS_ENTIRE_actual_tag_vector
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈markedTowerRefinedSourceLiteralShapes (c+1)) :
    markedTowerRefinedSourceFocusDataTags code=
      (finListing c).elements.map (focusChartTag (markedTowerRefinedSourceLiteralShapeFocus code generated)) := by
  have sizes := marked_tower_refined_source_literal_DFS_ENTIRE_actual_array_lengths code generated
  apply List.ext_getElem
  · simp [markedTowerRefinedSourceFocusDataTags,sizes.2.1,sizes.2.2,finListing]
  · intro index leftBound rightBound
    have small : index<c := by simpa [finListing] using rightBound
    have rootBound : index<(markedTowerRefinedSourceFocusDataArrays code).2.1.length := by rw [sizes.2.1]; exact small
    have leafBound : index<(markedTowerRefinedSourceFocusDataArrays code).2.2.length := by rw [sizes.2.2]; exact small
    have root := marked_tower_refined_source_literal_DFS_ENTIRE_original_root_bit code generated ⟨index,small⟩
    have leaf := marked_tower_refined_source_literal_DFS_ENTIRE_original_nonleaf_bit code generated ⟨index,small⟩
    rw [List.getElem?_eq_getElem rootBound] at root
    rw [List.getElem?_eq_getElem leafBound] at leaf
    simp only [Option.some.injEq] at root leaf
    apply Option.some.inj
    rw [←List.getElem?_eq_getElem leftBound,←List.getElem?_eq_getElem rightBound]
    change (List.zip (markedTowerRefinedSourceFocusDataArrays code).2.1
      (markedTowerRefinedSourceFocusDataArrays code).2.2)[index]?=
      ((finListing c).elements.map (focusChartTag (markedTowerRefinedSourceLiteralShapeFocus code generated)))[index]?
    rw [List.getElem?_map]
    have nativeAt : (finListing c).elements[index]?=some (⟨index,small⟩ : Fin c) := by
      simp [finListing,List.finRange,small]
    rw [nativeAt]
    apply List.getElem?_zip_eq_some.mpr
    constructor
    · rw [List.getElem?_eq_getElem rootBound]
      apply congrArg some
      apply Bool.eq_iff_iff.mpr
      simpa only [focusChartTag,decide_eq_true_eq] using root
    · rw [List.getElem?_eq_getElem leafBound]
      apply congrArg some
      apply Bool.eq_iff_iff.mpr
      simpa only [focusChartTag,decide_eq_true_eq] using leaf

theorem marked_tower_refined_source_literal_DFS_ENTIRE_original_tag_stream
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈markedTowerRefinedSourceLiteralShapes (c+1)) :
    (markedTowerRefinedSourceFocusDataTags code).Perm
      ((layerFocusShapeVertexListing code).elements.map (layerFocusShapeClassTag code)) := by
  let labels := markedTowerRefinedSourceLiteralShapeLabels code generated
  have preimages : ((finListing c).elements.map labels.backward).Perm (layerFocusShapeVertexListing code).elements := by
    apply (List.perm_ext_iff_of_nodup
      (nodup_map_on (finListing c).nodup (fun a _ b _ same => label_iso_backward_injective labels same))
      (layerFocusShapeVertexListing code).nodup).mpr
    intro vertex
    simp [(layerFocusShapeVertexListing code).complete vertex,
      List.mem_map.mpr ⟨labels.forward vertex,(finListing c).complete _,labels.left_inverse vertex⟩]
  have tags : ∀ i,focusChartTag (markedTowerRefinedSourceLiteralShapeFocus code generated) i=
      layerFocusShapeClassTag code (labels.backward i) := by
    intro i
    rw [layer_focus_shape_class_tag]
    change focusChartTag (transportForest labels (layerFocusShapeForest code)) i=
      focusChartTag (layerFocusShapeForest code) (labels.backward i)
    have carried := transported_focus_chart_tag labels (layerFocusShapeForest code) (labels.backward i)
    simpa only [labels.right_inverse] using carried
  rw [marked_tower_refined_source_literal_DFS_ENTIRE_actual_tag_vector code generated]
  have same : (finListing c).elements.map (focusChartTag (markedTowerRefinedSourceLiteralShapeFocus code generated))=
      ((finListing c).elements.map labels.backward).map (layerFocusShapeClassTag code) := by
    simp only [List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro i _
    exact tags i
  rw [same]
  exact preimages.map _

theorem marked_tower_refined_source_literal_DFS_ENTIRE_actual_class_population
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈markedTowerRefinedSourceLiteralShapes (c+1)) (tag : Bool×Bool) :
    (markedTowerRefinedSourceFocusDataCountArray code)[markedTowerRefinedSourceClassIndex tag]?=
      some (layerFocusShapeClassPopulation code tag) := by
  have initial : [0,0,0,0]=(List.ofFn (fun _ : Fin 4 => (0 : Nat))) := rfl
  unfold markedTowerRefinedSourceFocusDataCountArray
  rw [initial]
  rw [marked_tower_refined_source_DFS_ENTIRE_counter_array_loop
    (markedTowerRefinedSourceFocusDataTags code) (fun _ : Nat => 0)]
  have bound := marked_tower_refined_source_DFS_ENTIRE_class_index_bound tag
  rw [List.getElem?_ofFn,dite_eq_left bound]
  rw [marked_tower_refined_source_DFS_ENTIRE_counter_population]
  simp only [Nat.zero_add]
  apply congrArg some
  have predicates : (fun other => decide (markedTowerRefinedSourceClassIndex tag=markedTowerRefinedSourceClassIndex other))=
      (fun other => decide (other=tag)) := by
    funext other
    apply Bool.eq_iff_iff.mpr
    simp [marked_tower_refined_source_DFS_ENTIRE_class_index_injective,eq_comm]
  rw [predicates]
  have perm := marked_tower_refined_source_literal_DFS_ENTIRE_original_tag_stream code generated
  have counted := (perm.filter (fun other => decide (other=tag))).length_eq
  unfold layerFocusShapeClassPopulation
  rw [List.filter_map,List.length_map] at counted
  exact counted

theorem marked_tower_refined_source_literal_DFS_ENTIRE_actual_four_counts
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈markedTowerRefinedSourceLiteralShapes (c+1)) :
    markedTowerRefinedSourceFocusDataCounts code=markedTowerRefinedSourceShapeCounts code := by
  have read (tag : Bool×Bool) := congrArg (fun value : Option Nat => value.getD 0)
    (marked_tower_refined_source_literal_DFS_ENTIRE_actual_class_population code generated tag)
  have a := read (false,false)
  have b := read (false,true)
  have d := read (true,false)
  have e := read (true,true)
  simp [markedTowerRefinedSourceClassIndex,bitValue] at a b d e
  exact Prod.ext a (Prod.ext b (Prod.ext d e))

theorem marked_tower_refined_source_literal_DFS_ENTIRE_actual_focus_data
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈markedTowerRefinedSourceLiteralShapes (c+1)) :
    markedTowerRefinedSourceShapeFocusData code=
      (markedTowerRefinedSourceFocusParents (markedTowerRefinedSourceLiteralShapeFocus code generated),
        markedTowerRefinedSourceShapeCounts code) :=
  Prod.ext (marked_tower_refined_source_literal_DFS_ENTIRE_actual_parent_vector code generated)
    (marked_tower_refined_source_literal_DFS_ENTIRE_actual_four_counts code generated)

/-- The two physical classes are preserved by every root/parent tree
isomorphism; this uses its actual restricted nonroot bijection. -/
theorem marked_tower_refined_source_literal_DFS_ENTIRE_isomorphic_class_population
    {first second : LayerFocusShapeCode}
    (iso : RootedParentTreeIso (layerFocusShapeTree first) (layerFocusShapeTree second))
    (tag : Bool×Bool) :
    layerFocusShapeClassPopulation first tag=layerFocusShapeClassPopulation second tag := by
  let labels := focusTreeIsoNonrootLabels (layerFocusShapeVertexListing first) (layerFocusShapeVertexListing second)
    (layerFocusShapeForest first) (layerFocusShapeForest second) iso
  have carried : transportForest labels (layerFocusShapeForest first)=layerFocusShapeForest second :=
    focus_tree_iso_transport_forest _ _ _ _ iso
  have compatible : ∀ vertex,focusChartTag (layerFocusShapeForest second) (labels.forward vertex)=
      focusChartTag (layerFocusShapeForest first) vertex := by
    intro vertex
    rw [←carried]
    exact transported_focus_chart_tag labels (layerFocusShapeForest first) vertex
  let fibers := tagFiberRelabelLabels (focusChartTag (layerFocusShapeForest first))
    (focusChartTag (layerFocusShapeForest second)) labels compatible tag
  rw [layer_focus_shape_class_population,layer_focus_shape_class_population]
  exact bijection_listing_length (tagFiberListing (layerFocusShapeVertexListing first)
    (focusChartTag (layerFocusShapeForest first)) tag) (tagFiberListing (layerFocusShapeVertexListing second)
    (focusChartTag (layerFocusShapeForest second)) tag)
    fibers.forward fibers.backward fibers.left_inverse fibers.right_inverse

/-- The actual four-slot source counter agrees with its normalized
native tree through a physical isomorphism, never through tuple equality. -/
theorem marked_tower_refined_source_literal_DFS_ENTIRE_normalized_counts
    {c : Nat} (code : MarkedTowerRefinedSourceLiteralShapeCode (c+1)) :
    markedTowerRefinedSourceFocusDataCounts code.val=
      markedTowerRefinedSourceShapeCounts (markedTowerRefinedSourceLiteralShapeToNative code).val := by
  rw [marked_tower_refined_source_literal_DFS_ENTIRE_actual_four_counts code.val code.property]
  have population (tag : Bool×Bool) :=
    marked_tower_refined_source_literal_DFS_ENTIRE_isomorphic_class_population
      (markedTowerRefinedSourceLiteralShapeToNativeIso code) tag
  exact Prod.ext (population (false,false)).symm (Prod.ext (population (false,true)).symm
    (Prod.ext (population (true,false)).symm (population (true,true)).symm))

/-- Explicit native-preorder to actual source-DFS coordinates. Its two
inverse maps retain every original nonroot vertex and root/parent pin. -/
noncomputable def markedTowerRefinedSourceLiteralNativeFocusLabels {c : Nat}
    (code : MarkedTowerRefinedSourceLiteralShapeCode (c+1)) : LabelIso (Fin c) (Fin c) :=
  (markedTowerRefinedSourceShapeLabels (markedTowerRefinedSourceLiteralShapeToNative code).val
    (markedTowerRefinedSourceLiteralShapeToNative code).property).symm.trans
      ((focusTreeIsoNonrootLabels
        (layerFocusShapeVertexListing (markedTowerRefinedSourceLiteralShapeToNative code).val)
        (layerFocusShapeVertexListing code.val)
        (layerFocusShapeForest (markedTowerRefinedSourceLiteralShapeToNative code).val)
        (layerFocusShapeForest code.val) (markedTowerRefinedSourceLiteralShapeToNativeIso code)).trans
          (markedTowerRefinedSourceLiteralShapeLabels code.val code.property))

theorem marked_tower_refined_source_literal_DFS_ENTIRE_normalized_forest
    {c : Nat} (code : MarkedTowerRefinedSourceLiteralShapeCode (c+1)) :
    transportForest (markedTowerRefinedSourceLiteralNativeFocusLabels code)
      (markedTowerRefinedSourceShapeFocus (markedTowerRefinedSourceLiteralShapeToNative code).val
        (markedTowerRefinedSourceLiteralShapeToNative code).property)=
      markedTowerRefinedSourceLiteralDFSForest code.val code.property := by
  rw [marked_tower_refined_source_literal_DFS_ENTIRE_original_forest]
  unfold markedTowerRefinedSourceLiteralNativeFocusLabels markedTowerRefinedSourceShapeFocus
    markedTowerRefinedSourceLiteralShapeFocus
  rw [transport_forest_composition,transport_forest_roundtrip,transport_forest_composition]
  exact congrArg (fun forest => transportForest
    (markedTowerRefinedSourceLiteralShapeLabels code.val code.property) forest)
      (focus_tree_iso_transport_forest _ _ _ _ (markedTowerRefinedSourceLiteralShapeToNativeIso code))

/-- Every signed complete-word observation of the real lower-LRU DP,
fed by actual source DFS coordinates, equals the normalized native tree
cell. Raw source cache arrays/order are retained rather than equated. -/
theorem marked_tower_refined_source_literal_DFS_ENTIRE_lower_DP_normalized_observation
    {c : Nat} (code : MarkedTowerRefinedSourceLiteralShapeCode (c+1))
    (physical : Nat) (present : Bool) (engine : MarkedTowerRefinedSourceClassEngineCache)
    (models : MarkedTowerRefinedSourceClassEngineModels engine) (lower : MarkedTowerRefinedSourceLowerStock)
    (observe : MarkedTowerRefinedShapeCellKey → Int) :
    let run := markedTowerRefinedSourceLowerMemoFocusDPTable
      (markedTowerRefinedSourceLiteralDFSForest code.val code.property) physical present engine models lower
    run.1=markedTowerRefinedSourceRawFocusDPTable
      (markedTowerRefinedSourceLiteralDFSForest code.val code.property) physical present ∧
      weightedTableObservation run.1 observe=
        weightedTableObservation (markedTowerRefinedSourceShapeDPTable
          (markedTowerRefinedSourceLiteralShapeToNative code).val
          (markedTowerRefinedSourceLiteralShapeToNative code).property physical present) observe := by
  have execution := marked_tower_refined_source_lower_ENTIRE_original_focus_DP_observation
    (markedTowerRefinedSourceLiteralDFSForest code.val code.property) physical present engine models lower observe
  refine ⟨execution.1,execution.2.trans ?_⟩
  exact (marked_tower_refined_native_ENTIRE_focus_DP_table_relabel
    (markedTowerRefinedSourceLiteralNativeFocusLabels code) _ _
    (marked_tower_refined_source_literal_DFS_ENTIRE_normalized_forest code) physical present observe).symm

/-- The actual global focus-data LRU returns these same source parents
and the physical native four-class key, on arbitrary cold or warm stock. -/
theorem marked_tower_refined_source_literal_DFS_ENTIRE_cached_focus_data
    {c : Nat} (code : MarkedTowerRefinedSourceLiteralShapeCode (c+1))
    (stock : MarkedTowerRefinedSourceLowerShapeStock) :
    (markedTowerRefinedSourceLowerFocusData code.val stock).1=
      (markedTowerRefinedSourceFocusParents (markedTowerRefinedSourceLiteralDFSForest code.val code.property),
        markedTowerRefinedSourceShapeCounts (markedTowerRefinedSourceLiteralShapeToNative code).val) := by
  rw [marked_tower_refined_source_lower_shape_ENTIRE_focus_data]
  rw [marked_tower_refined_source_literal_DFS_ENTIRE_actual_focus_data code.val code.property,
    marked_tower_refined_source_literal_DFS_ENTIRE_original_forest]
  apply Prod.ext
  · rfl
  · exact (marked_tower_refined_source_literal_DFS_ENTIRE_actual_four_counts code.val code.property).symm.trans
      (marked_tower_refined_source_literal_DFS_ENTIRE_normalized_counts code)

/-- BOTH numerical divmod assertions use the actual returned four-slot
counter and actual recursive source-aut cache, including all repeated
child subtrees. Positivity and exact division are consequences. -/
theorem marked_tower_refined_source_literal_DFS_ENTIRE_cached_multiplier
    {c : Nat} (code : MarkedTowerRefinedSourceLiteralShapeCode (c+1))
    (stock : MarkedTowerRefinedSourceLowerShapeStock) (autos : MarkedTowerRefinedSourceAutMemo)
    (models : MarkedTowerRefinedSourceAutModels autos) :
    let counts := (markedTowerRefinedSourceLowerFocusData code.val stock).1.2
    let numerator := Factorial counts.1*Factorial counts.2.1*Factorial counts.2.2.1*Factorial counts.2.2.2
    let run := markedTowerRefinedSourceAutCached code.val autos
    0<run.1 ∧ numerator % run.1=0 ∧
      numerator / run.1=layerFocusShapeNativeLabelMultiplicity (markedTowerRefinedSourceLiteralShapeToNative code).val ∧
      Factorial c % run.1=0 ∧ MarkedTowerRefinedSourceAutModels run.2 := by
  have counts := congrArg Prod.snd (marked_tower_refined_source_literal_DFS_ENTIRE_cached_focus_data code stock)
  have denominator := marked_tower_refined_source_aut_ENTIRE_normalized_denominator code autos models
  dsimp only
  rw [counts,denominator.1]
  have numerator : Factorial (markedTowerRefinedSourceShapeCounts (markedTowerRefinedSourceLiteralShapeToNative code).val).1*
      Factorial (markedTowerRefinedSourceShapeCounts (markedTowerRefinedSourceLiteralShapeToNative code).val).2.1*
      Factorial (markedTowerRefinedSourceShapeCounts (markedTowerRefinedSourceLiteralShapeToNative code).val).2.2.1*
      Factorial (markedTowerRefinedSourceShapeCounts (markedTowerRefinedSourceLiteralShapeToNative code).val).2.2.2=
        layerFocusShapeFactorialNumerator (markedTowerRefinedSourceLiteralShapeToNative code).val := by
    simp only [markedTowerRefinedSourceShapeCounts,layerFocusShapeFactorialNumerator,
      focusChartClassListing,productListing,listProduct,boolListing,List.flatMap_cons,List.flatMap_nil,
      List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.prod_cons,List.prod_nil,
      Nat.mul_one,Nat.mul_assoc]
  rw [numerator]
  have divided := marked_tower_refined_native_ENTIRE_shape_label_divmod (c+1)
    (markedTowerRefinedSourceLiteralShapeToNative code).val (markedTowerRefinedSourceLiteralShapeToNative code).property
  exact ⟨divided.1,divided.2.1,divided.2.2,Nat.mod_eq_zero_of_dvd
    (marked_tower_shape_ENTIRE_generated_uncolored_factorial_divisibility c
      (markedTowerRefinedSourceLiteralShapeToNative code).val (markedTowerRefinedSourceLiteralShapeToNative code).property),
      denominator.2.2⟩

/-- One actual positive-cone source shape iteration: global focus-data
LRU, fresh local DP with shared class/lower helpers, recursive aut query,
its second (now hit) nlabel query, and the complete grouped output row.
The argument belongs to the literal source population, not the native one. -/
noncomputable def markedTowerRefinedSourceLiteralShapeCell {c : Nat}
    (code : MarkedTowerRefinedSourceLiteralShapeCode (c+1)) (physical : Nat) (present : Bool)
    (context : MarkedTowerRefinedSourceLowerShapeContext) (autos : MarkedTowerRefinedSourceAutMemo) :
    (MarkedTowerRefinedSourceShapeGroupRow×Nat)×
      (MarkedTowerRefinedSourceLowerShapeContext×MarkedTowerRefinedSourceAutMemo) :=
  let focused := markedTowerRefinedSourceLowerFocusData code.val context.global
  let run := markedTowerRefinedSourceLowerMemoFocusDPTable
    (markedTowerRefinedSourceLiteralDFSForest code.val code.property) physical present
    context.raw.engine context.raw.engineModels focused.2.scalar
  let counts := focused.1.2
  let aut := markedTowerRefinedSourceAutCached code.val autos
  let numerator := Factorial counts.1*Factorial counts.2.1*Factorial counts.2.2.1*Factorial counts.2.2.2
  let repeated := markedTowerRefinedSourceAutCached code.val aut.2
  (((counts,((numerator/aut.1 : Nat),run.1)),Factorial c/repeated.1),
    (⟨run.2.raw,{focused.2 with scalar:=run.2.lower}⟩,repeated.2))

/-- The SAME executed source cell has the normalized physical key,
exact multiplier, entire raw DP table and every complete-word observation,
actual uncolored nlabel increment and valid returned aut cache. Its global
mask LRU is retained and the second aut lookup is a literal cache hit. -/
theorem marked_tower_refined_source_literal_DFS_ENTIRE_actual_shape_cell
    {c : Nat} (code : MarkedTowerRefinedSourceLiteralShapeCode (c+1)) (physical : Nat) (present : Bool)
    (context : MarkedTowerRefinedSourceLowerShapeContext) (autos : MarkedTowerRefinedSourceAutMemo)
    (models : MarkedTowerRefinedSourceAutModels autos) (observe : MarkedTowerRefinedShapeCellKey → Int) :
    let run := markedTowerRefinedSourceLiteralShapeCell code physical present context autos
    run.1.1.1=markedTowerRefinedSourceShapeCounts (markedTowerRefinedSourceLiteralShapeToNative code).val ∧
      run.1.1.2.1=(layerFocusShapeNativeLabelMultiplicity (markedTowerRefinedSourceLiteralShapeToNative code).val : Int) ∧
      run.1.1.2.2=markedTowerRefinedSourceRawFocusDPTable
        (markedTowerRefinedSourceLiteralDFSForest code.val code.property) physical present ∧
      weightedTableObservation run.1.1.2.2 observe=
        weightedTableObservation (markedTowerRefinedSourceShapeDPTable (markedTowerRefinedSourceLiteralShapeToNative code).val
          (markedTowerRefinedSourceLiteralShapeToNative code).property physical present) observe ∧
      run.1.2=Factorial c/layerFocusShapeAutomorphismWeight (markedTowerRefinedSourceLiteralShapeToNative code).val ∧
      MarkedTowerRefinedSourceAutModels run.2.2 ∧
      run.2.1.global.masks=context.global.masks ∧
      run.2.2=(markedTowerRefinedSourceAutCached code.val autos).2 := by
  have focused := marked_tower_refined_source_literal_DFS_ENTIRE_cached_focus_data code context.global
  have multiplier := marked_tower_refined_source_literal_DFS_ENTIRE_cached_multiplier code context.global autos models
  have denominator := marked_tower_refined_source_aut_ENTIRE_normalized_denominator code autos models
  have dp := marked_tower_refined_source_literal_DFS_ENTIRE_lower_DP_normalized_observation code physical present
    context.raw.engine context.raw.engineModels (markedTowerRefinedSourceLowerFocusData code.val context.global).2.scalar observe
  have repeated := marked_tower_refined_source_aut_ENTIRE_cache_repeat code.val autos
  dsimp only [markedTowerRefinedSourceLiteralShapeCell]
  rw [repeated]
  refine ⟨congrArg Prod.snd focused,?_,dp.1,dp.2,?_,denominator.2.2,rfl,rfl⟩
  · exact congrArg (fun n : Nat => (n : Int)) multiplier.2.2.1
  · rw [denominator.1]

/-- Pure value of the actual source iteration. Its raw table, code order
and recursive source-aut arithmetic remain literal source coordinates. -/
noncomputable def markedTowerRefinedSourceLiteralShapeRow {c : Nat}
    (code : MarkedTowerRefinedSourceLiteralShapeCode (c+1)) (physical : Nat) (present : Bool) :
    MarkedTowerRefinedSourceShapeGroupRow :=
  let counts := (markedTowerRefinedSourceShapeFocusData code.val).2
  (counts,(((Factorial counts.1*Factorial counts.2.1*Factorial counts.2.2.1*Factorial counts.2.2.2)/
    markedTowerRefinedSourceAutValue code.val : Nat),
      markedTowerRefinedSourceRawFocusDPTable (markedTowerRefinedSourceLiteralDFSForest code.val code.property) physical present))

theorem marked_tower_refined_source_literal_DFS_ENTIRE_cell_execution
    {c : Nat} (code : MarkedTowerRefinedSourceLiteralShapeCode (c+1)) (physical : Nat) (present : Bool)
    (context : MarkedTowerRefinedSourceLowerShapeContext) (autos : MarkedTowerRefinedSourceAutMemo)
    (models : MarkedTowerRefinedSourceAutModels autos) :
    let run := markedTowerRefinedSourceLiteralShapeCell code physical present context autos
    run.1=(markedTowerRefinedSourceLiteralShapeRow code physical present,Factorial c/markedTowerRefinedSourceAutValue code.val) ∧
      MarkedTowerRefinedSourceAutModels run.2.2 := by
  have focus := marked_tower_refined_source_lower_shape_ENTIRE_focus_data code.val context.global
  have dp := marked_tower_refined_source_literal_DFS_ENTIRE_lower_DP_normalized_observation code physical present
    context.raw.engine context.raw.engineModels (markedTowerRefinedSourceLowerFocusData code.val context.global).2.scalar (fun _ => 0)
  have aut := marked_tower_refined_source_aut_ENTIRE_cache_execution code.val autos models
  dsimp only [markedTowerRefinedSourceLiteralShapeCell,markedTowerRefinedSourceLiteralShapeRow]
  rw [marked_tower_refined_source_aut_ENTIRE_cache_repeat]
  constructor
  · rw [focus,dp.1,aut.1]
  · exact aut.2

/-- The real positive-cone source order and shared stocks; each shape
gets a fresh local DP memo. Dictionary insertion, zeros and all raw cell
streams are retained. No native list is used to execute the loop. -/
noncomputable def markedTowerRefinedSourceLiteralShapeLoop (c physical : Nat) (present : Bool) :
    List (MarkedTowerRefinedSourceLiteralShapeCode (c+1)) → MarkedTowerRefinedShapeGroups → Nat →
      MarkedTowerRefinedSourceLowerShapeContext → MarkedTowerRefinedSourceAutMemo →
        (MarkedTowerRefinedShapeGroups×Nat)×(MarkedTowerRefinedSourceLowerShapeContext×MarkedTowerRefinedSourceAutMemo)
  | [],prior,nlabel,context,autos => ((prior,nlabel),(context,autos))
  | code::codes,prior,nlabel,context,autos =>
    let run := markedTowerRefinedSourceLiteralShapeCell code physical present context autos
    let groups := markedTowerRefinedSourceOrderedGroupAdd run.1.1.1 run.1.1.2.1 run.1.1.2.2 prior
    markedTowerRefinedSourceLiteralShapeLoop c physical present codes groups (nlabel+run.1.2) run.2.1 run.2.2

/-- Exact whole-loop value/cache contract on EVERY source shape word,
including arbitrary prior groups and accumulator values. -/
theorem marked_tower_refined_source_literal_DFS_ENTIRE_loop_execution
    (c physical : Nat) (present : Bool) (codes : List (MarkedTowerRefinedSourceLiteralShapeCode (c+1)))
    (prior : MarkedTowerRefinedShapeGroups) (nlabel : Nat)
    (context : MarkedTowerRefinedSourceLowerShapeContext) (autos : MarkedTowerRefinedSourceAutMemo)
    (models : MarkedTowerRefinedSourceAutModels autos) :
    let run := markedTowerRefinedSourceLiteralShapeLoop c physical present codes prior nlabel context autos
    run.1.1=markedTowerRefinedSourceOrderedGroupLoop
      (codes.map (fun code => markedTowerRefinedSourceLiteralShapeRow code physical present)) prior ∧
      run.1.2=nlabel+(codes.map (fun code => Factorial c/markedTowerRefinedSourceAutValue code.val)).sum ∧
      MarkedTowerRefinedSourceAutModels run.2.2 := by
  induction codes generalizing prior nlabel context autos with
  | nil => exact ⟨rfl,by simp [markedTowerRefinedSourceLiteralShapeLoop],models⟩
  | cons code codes ih =>
    let cell := markedTowerRefinedSourceLiteralShapeCell code physical present context autos
    have first := marked_tower_refined_source_literal_DFS_ENTIRE_cell_execution code physical present context autos models
    have rest := ih (markedTowerRefinedSourceOrderedGroupAdd cell.1.1.1 cell.1.1.2.1 cell.1.1.2.2 prior)
      (nlabel+cell.1.2) cell.2.1 cell.2.2 first.2
    dsimp only [markedTowerRefinedSourceLiteralShapeLoop]
    refine ⟨rest.1.trans ?_,rest.2.1.trans ?_,rest.2.2⟩
    · change markedTowerRefinedSourceOrderedGroupLoop
        (codes.map (fun code => markedTowerRefinedSourceLiteralShapeRow code physical present))
          (markedTowerRefinedSourceOrderedGroupAdd cell.1.1.1 cell.1.1.2.1 cell.1.1.2.2 prior)=_
      have value := first.1
      change cell.1=_ at value
      rw [value]
      rfl
    · have value := congrArg Prod.snd first.1
      change cell.1.2=_ at value
      rw [value]
      simp only [List.map_cons,List.sum_cons,Nat.add_assoc]

theorem marked_tower_refined_source_literal_DFS_ENTIRE_normalized_aut_value
    {size : Nat} (code : MarkedTowerRefinedSourceLiteralShapeCode size) :
    markedTowerRefinedSourceAutValue code.val=layerFocusShapeAutomorphismWeight (markedTowerRefinedSourceLiteralShapeToNative code).val :=
  (marked_tower_refined_source_aut_ENTIRE_cache_execution code.val [] (marked_tower_source_memo_ENTIRE_empty _)).1.symm.trans
    (marked_tower_refined_source_aut_ENTIRE_cold_normalized_denominator code).1

/-- The complete actual-source nlabel sum counts ALL original forests;
the independent source/native population bijection handles the order change. -/
theorem marked_tower_refined_source_literal_DFS_ENTIRE_nlabel_original_forests (c : Nat) :
    ((markedTowerRefinedSourceLiteralShapeListing (c+1)).elements.map
      (fun code => Factorial c/markedTowerRefinedSourceAutValue code.val)).sum=
      (forestListing (finListing c)).elements.length := by
  have perm := label_iso_listing_permutation (markedTowerRefinedSourceLiteralShapeListing (c+1))
    (layerFocusShapeGeneratedCodeListing (c+1)) (markedTowerRefinedSourceLiteralNativeShapeLabels (c+1))
  have counted := permutation_sum_nat (perm.map (fun code => Factorial c/layerFocusShapeAutomorphismWeight code.val))
  rw [List.map_map] at counted
  have source : ((markedTowerRefinedSourceLiteralShapeListing (c+1)).elements.map
      (fun code => Factorial c/markedTowerRefinedSourceAutValue code.val))=
        (markedTowerRefinedSourceLiteralShapeListing (c+1)).elements.map
          (fun code => Factorial c/layerFocusShapeAutomorphismWeight (markedTowerRefinedSourceLiteralShapeToNative code).val) := by
    apply List.map_congr_left
    intro code _
    rw [marked_tower_refined_source_literal_DFS_ENTIRE_normalized_aut_value code]
  rw [source]
  refine counted.trans ?_
  change (((layerFocusShapeCodes (c+1)).attach).map
    (fun code => Factorial c/layerFocusShapeAutomorphismWeight code.val)).sum=_
  have attached := List.attach_map_val (l:=layerFocusShapeCodes (c+1))
    (f:=fun code : LayerFocusShapeCode => Factorial c/layerFocusShapeAutomorphismWeight code)
  exact (congrArg List.sum attached).trans (marked_tower_shape_ENTIRE_native_nlabel_original_forest_count c)

/-- The actual source-ordered loop, lower helper stocks and aut LRU
produce the full normalized grouped dictionary with all original physical
word observations and both dictionary uniqueness conditions. The nlabel
loop is the all-order original forest census, not a prefix comparison. -/
theorem marked_tower_refined_source_literal_DFS_ENTIRE_whole_positive_groups
    (c f : Nat) (present : Bool) (context : MarkedTowerRefinedSourceLowerShapeContext)
    (autos : MarkedTowerRefinedSourceAutMemo) (models : MarkedTowerRefinedSourceAutModels autos) :
    let run := markedTowerRefinedSourceLiteralShapeLoop c (f-bitValue present) present
      (markedTowerRefinedSourceLiteralShapeListing (c+1)).elements [] 0 context autos
    MarkedTowerRefinedShapeGroupsCorrect (c,f,present) run.1.1 ∧
      run.1.2=(forestListing (finListing c)).elements.length ∧
      MarkedTowerRefinedSourceAutModels run.2.2 := by
  have execution := marked_tower_refined_source_literal_DFS_ENTIRE_loop_execution c (f-bitValue present) present
    (markedTowerRefinedSourceLiteralShapeListing (c+1)).elements [] 0 context autos models
  refine ⟨?_,?_,execution.2.2⟩
  · rw [execution.1]
    have unique := marked_tower_refined_source_group_loop_ENTIRE_unique
      ((markedTowerRefinedSourceLiteralShapeListing (c+1)).elements.map
        (fun code => markedTowerRefinedSourceLiteralShapeRow code (f-bitValue present) present)) []
        List.nodup_nil (by intro group member; cases member)
    refine ⟨unique.1,unique.2,?_⟩
    intro observe
    rw [marked_tower_refined_source_group_loop_ENTIRE_observation]
    simp only [markedTowerRefinedShapeGroupsObservation,List.map_nil,List.sum_nil,Int.zero_add,List.map_map,Function.comp_def]
    let weight := fun code : LayerFocusShapeGeneratedCode (c+1) =>
      (layerFocusShapeNativeLabelMultiplicity code.val : Int)*
        weightedTableObservation (markedTowerRefinedSourceShapeDPTable code.val code.property (f-bitValue present) present)
          (fun key => observe (markedTowerRefinedSourceShapeCounts code.val,key))
    have rows : ((markedTowerRefinedSourceLiteralShapeListing (c+1)).elements.map
        (fun code => (markedTowerRefinedSourceLiteralShapeRow code (f-bitValue present) present).2.1*
          weightedTableObservation (markedTowerRefinedSourceLiteralShapeRow code (f-bitValue present) present).2.2
            (fun key => observe ((markedTowerRefinedSourceLiteralShapeRow code (f-bitValue present) present).1,key))))=
      (markedTowerRefinedSourceLiteralShapeListing (c+1)).elements.map
        (fun code => weight (markedTowerRefinedSourceLiteralShapeToNative code)) := by
      apply List.map_congr_left
      intro code _
      have first := marked_tower_refined_source_literal_DFS_ENTIRE_actual_shape_cell code (f-bitValue present) present
        context autos models (fun key => observe (markedTowerRefinedSourceShapeCounts
          (markedTowerRefinedSourceLiteralShapeToNative code).val,key))
      have exactValue := marked_tower_refined_source_literal_DFS_ENTIRE_cell_execution code (f-bitValue present) present context autos models
      dsimp only at first exactValue
      rw [exactValue.1] at first
      dsimp only at first
      rw [first.1,first.2.1,first.2.2.2.1]
    rw [rows,marked_tower_refined_source_literal_shapes_ENTIRE_normalized_class_sum]
    have native := marked_tower_refined_source_ordered_groups_ENTIRE_native_observation c f present observe
    rw [markedTowerRefinedSourceOrderedPositiveGroups,marked_tower_refined_source_group_loop_ENTIRE_observation,
      marked_tower_refined_source_ordered_groups_ENTIRE_actual_rows] at native
    simpa only [markedTowerRefinedShapeGroupsObservation,List.map_nil,List.sum_nil,Int.zero_add,List.map_map,Function.comp_def,weight] using native
  · rw [execution.2.1,Nat.zero_add,marked_tower_refined_source_literal_DFS_ENTIRE_nlabel_original_forests]

theorem marked_tower_refined_source_literal_DFS_ENTIRE_whole_positive_Cayley
    (c f : Nat) (positive : 0<c) (present : Bool) (context : MarkedTowerRefinedSourceLowerShapeContext)
    (autos : MarkedTowerRefinedSourceAutMemo) (models : MarkedTowerRefinedSourceAutModels autos) :
    (markedTowerRefinedSourceLiteralShapeLoop c (f-bitValue present) present
      (markedTowerRefinedSourceLiteralShapeListing (c+1)).elements [] 0 context autos).1.2=(c+1)^(c-1) :=
  (marked_tower_refined_source_literal_DFS_ENTIRE_whole_positive_groups c f present context autos models).2.1.trans
    (marked_tower_pruefer_ENTIRE_original_forest_Cayley_count c positive)

/-- Retype the ACTUAL returned source-generator word, erasing only its
proved membership field. This preserves every source position and cache. -/
noncomputable def markedTowerRefinedSourceLiteralReturnedCodes (size : Nat)
    (cache : MarkedTowerRefinedSourceLiteralShapeMemo) (models : MarkedTowerRefinedSourceLiteralShapeModels cache) :
    List (MarkedTowerRefinedSourceLiteralShapeCode size)×MarkedTowerRefinedSourceLiteralShapeMemo :=
  let run := markedTowerRefinedSourceLiteralShapesCached size cache
  (run.1.attach.map (fun code => ⟨code.val,by
    have equal := (marked_tower_refined_source_literal_shapes_ENTIRE_cache_execution size cache models).1
    rw [←equal]
    exact code.property⟩),run.2)

theorem marked_tower_refined_source_literal_DFS_ENTIRE_returned_codes
    (size : Nat) (cache : MarkedTowerRefinedSourceLiteralShapeMemo)
    (models : MarkedTowerRefinedSourceLiteralShapeModels cache) :
    let run := markedTowerRefinedSourceLiteralReturnedCodes size cache models
    run.1=(markedTowerRefinedSourceLiteralShapeListing size).elements ∧
      MarkedTowerRefinedSourceLiteralShapeModels run.2 ∧
      run.1.map Subtype.val=(markedTowerRefinedSourceLiteralShapesCached size cache).1 := by
  have generated := marked_tower_refined_source_literal_shapes_ENTIRE_cache_execution size cache models
  have erased : (markedTowerRefinedSourceLiteralReturnedCodes size cache models).1.map Subtype.val=
      (markedTowerRefinedSourceLiteralShapesCached size cache).1 := by
    dsimp only [markedTowerRefinedSourceLiteralReturnedCodes]
    rw [List.map_map]
    change ((markedTowerRefinedSourceLiteralShapesCached size cache).1.attach.map Subtype.val)=
      (markedTowerRefinedSourceLiteralShapesCached size cache).1
    exact List.attach_map_subtype_val _
  refine ⟨?_,generated.2,erased⟩
  apply (List.map_inj_right (f:=Subtype.val) (fun _ _ same => Subtype.ext same)).mp
  rw [erased,generated.1]
  change markedTowerRefinedSourceLiteralShapes size=
    (markedTowerRefinedSourceLiteralShapes size).attach.map Subtype.val
  exact (List.attach_map_subtype_val _).symm

/-- Actual source-generator LRU followed by its returned shape word,
the five global lower LRUs, and the recursive aut LRU: all SEVEN global
helper populations, plus a fresh local DP memo on every source shape. -/
noncomputable def markedTowerRefinedSourceLiteralCachedPositiveGroups (c f : Nat) (present : Bool)
    (context : MarkedTowerRefinedSourceLowerShapeContext) (autos : MarkedTowerRefinedSourceAutMemo)
    (shapes : MarkedTowerRefinedSourceLiteralShapeMemo) (models : MarkedTowerRefinedSourceLiteralShapeModels shapes) :
    (MarkedTowerRefinedShapeGroups×Nat)×
      ((MarkedTowerRefinedSourceLowerShapeContext×MarkedTowerRefinedSourceAutMemo)×MarkedTowerRefinedSourceLiteralShapeMemo) :=
  let generated := markedTowerRefinedSourceLiteralReturnedCodes (c+1) shapes models
  let run := markedTowerRefinedSourceLiteralShapeLoop c (f-bitValue present) present generated.1 [] 0 context autos
  (run.1,(run.2,generated.2))

/-- End-to-end positive source shape engine: actual seven-helper cache
schedule and literal DFS/fpred feed every complete raw DP word, and the
whole grouped dictionary satisfies its original physical count contract.
Both numerical assertions hold at ALL orders; every returned source cache
is modeled, with no native code/list premise or finite-prefix control. -/
theorem marked_tower_refined_source_literal_DFS_ENTIRE_cached_positive_engine
    (c f : Nat) (positive : 0<c) (present : Bool) (context : MarkedTowerRefinedSourceLowerShapeContext)
    (autos : MarkedTowerRefinedSourceAutMemo) (autModels : MarkedTowerRefinedSourceAutModels autos)
    (shapes : MarkedTowerRefinedSourceLiteralShapeMemo) (shapeModels : MarkedTowerRefinedSourceLiteralShapeModels shapes) :
    let run := markedTowerRefinedSourceLiteralCachedPositiveGroups c f present context autos shapes shapeModels
    MarkedTowerRefinedShapeGroupsCorrect (c,f,present) run.1.1 ∧
      run.1.2=(c+1)^(c-1) ∧ MarkedTowerRefinedSourceAutModels run.2.1.2 ∧
      MarkedTowerRefinedSourceLiteralShapeModels run.2.2 := by
  have generated := marked_tower_refined_source_literal_DFS_ENTIRE_returned_codes (c+1) shapes shapeModels
  have whole := marked_tower_refined_source_literal_DFS_ENTIRE_whole_positive_groups c f present context autos autModels
  have cayley := marked_tower_refined_source_literal_DFS_ENTIRE_whole_positive_Cayley c f positive present context autos autModels
  dsimp only [markedTowerRefinedSourceLiteralCachedPositiveGroups]
  rw [generated.1]
  exact ⟨whole.1,cayley,whole.2.2,generated.2.1⟩

end ReducibleFlow.Formal

-- FR618: actual all-order literal-source zero/positive groups, masks solve, seven global helpers and SAME-FF raw cache/physical census.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The seven global helper LRUs. Class-engine and local DP memos have
shorter lifetimes and are created on each genuine shape-group miss. -/
structure MarkedTowerRefinedSourceLiteralGlobalStock where
  lower : MarkedTowerRefinedSourceLowerShapeStock
  autos : MarkedTowerRefinedSourceAutMemo
  shapes : MarkedTowerRefinedSourceLiteralShapeMemo
  autModels : MarkedTowerRefinedSourceAutModels autos
  shapeModels : MarkedTowerRefinedSourceLiteralShapeModels shapes

noncomputable def markedTowerRefinedSourceLiteralGlobalCold : MarkedTowerRefinedSourceLiteralGlobalStock :=
  ⟨markedTowerRefinedSourceLowerShapeStockCold,[],[],
    marked_tower_source_memo_ENTIRE_empty _,marked_tower_source_memo_ENTIRE_empty _⟩

/-- Exact source-ordered group value, with the genuine direct empty-focus
branch. The source tuple list is used only in the positive-cone branch. -/
noncomputable def markedTowerRefinedSourceLiteralGroups (key : MarkedTowerRefinedShapeCacheKey) : MarkedTowerRefinedShapeGroups :=
  if key.1=0 then markedTowerRefinedSourceRawOuterGroupsSpec key
  else markedTowerRefinedSourceOrderedGroupLoop
    ((markedTowerRefinedSourceLiteralShapeListing (key.1+1)).elements.map
      (fun code => markedTowerRefinedSourceLiteralShapeRow code (key.2.1-bitValue key.2.2) key.2.2)) []

/-- Literal group-miss engine. Its class caches start cold ONCE per
engine and are shared across its actual source shape word; local DP memos
start fresh per shape. Only seven global helper LRUs survive the call. -/
noncomputable def markedTowerRefinedSourceLiteralGroupsEngine (key : MarkedTowerRefinedShapeCacheKey)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    MarkedTowerRefinedShapeGroups×MarkedTowerRefinedSourceLiteralGlobalStock :=
  let context : MarkedTowerRefinedSourceLowerShapeContext := ⟨markedTowerRefinedSourceRawContextCold,stock.lower⟩
  if zero : key.1=0 then
    let run := markedTowerRefinedSourceLowerNativeGroupsEngine key context
    (run.1,{stock with lower:=run.2.global})
  else
    let run := markedTowerRefinedSourceLiteralCachedPositiveGroups key.1 key.2.1 key.2.2 context stock.autos stock.shapes stock.shapeModels
    let valid := marked_tower_refined_source_literal_DFS_ENTIRE_cached_positive_engine key.1 key.2.1
      (by omega) key.2.2 context stock.autos stock.autModels stock.shapes stock.shapeModels
    (run.1.1,⟨run.2.1.1.global,run.2.1.2,run.2.2,valid.2.2.1,valid.2.2.2⟩)

/-- Warm global helpers affect execution/cache history, never the exact
ordered group value. No native/source code or order equality is used. -/
theorem marked_tower_refined_source_literal_solve_ENTIRE_groups_execution
    (key : MarkedTowerRefinedShapeCacheKey) (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    (markedTowerRefinedSourceLiteralGroupsEngine key stock).1=markedTowerRefinedSourceLiteralGroups key := by
  let context : MarkedTowerRefinedSourceLowerShapeContext := ⟨markedTowerRefinedSourceRawContextCold,stock.lower⟩
  by_cases zero : key.1=0
  · simp only [markedTowerRefinedSourceLiteralGroupsEngine,markedTowerRefinedSourceLiteralGroups,dite_eq_left zero,ite_eq_left zero]
    have value := congrArg Prod.fst (marked_tower_refined_source_lower_shape_ENTIRE_native_groups_engine key context)
    dsimp only at value
    exact value.trans (marked_tower_refined_source_raw_outer_ENTIRE_groups_engine key context.raw)
  · simp only [markedTowerRefinedSourceLiteralGroupsEngine,markedTowerRefinedSourceLiteralGroups,dite_eq_right zero,ite_eq_right zero]
    dsimp only [markedTowerRefinedSourceLiteralCachedPositiveGroups]
    rw [(marked_tower_refined_source_literal_DFS_ENTIRE_returned_codes (key.1+1) stock.shapes stock.shapeModels).1]
    exact (marked_tower_refined_source_literal_DFS_ENTIRE_loop_execution key.1 (key.2.1-bitValue key.2.2) key.2.2
      (markedTowerRefinedSourceLiteralShapeListing (key.1+1)).elements [] 0 context stock.autos stock.autModels).1

theorem marked_tower_refined_source_literal_solve_ENTIRE_groups_engine_correct
    (key : MarkedTowerRefinedShapeCacheKey) (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    MarkedTowerRefinedShapeGroupsCorrect key (markedTowerRefinedSourceLiteralGroupsEngine key stock).1 := by
  let context : MarkedTowerRefinedSourceLowerShapeContext := ⟨markedTowerRefinedSourceRawContextCold,stock.lower⟩
  by_cases zero : key.1=0
  · simp only [markedTowerRefinedSourceLiteralGroupsEngine,dite_eq_left zero]
    have value := congrArg Prod.fst (marked_tower_refined_source_lower_shape_ENTIRE_native_groups_engine key context)
    dsimp only at value
    rw [value,marked_tower_refined_source_raw_outer_ENTIRE_groups_engine,
      ←marked_tower_refined_source_raw_outer_ENTIRE_groups_spec]
    exact marked_tower_refined_source_raw_outer_ENTIRE_groups_correct key
  · simp only [markedTowerRefinedSourceLiteralGroupsEngine,dite_eq_right zero]
    exact (marked_tower_refined_source_literal_DFS_ENTIRE_cached_positive_engine key.1 key.2.1
      (by omega) key.2.2 context stock.autos stock.autModels stock.shapes stock.shapeModels).1

theorem marked_tower_refined_source_literal_solve_ENTIRE_groups_correct (key : MarkedTowerRefinedShapeCacheKey) :
    MarkedTowerRefinedShapeGroupsCorrect key (markedTowerRefinedSourceLiteralGroups key) := by
  rw [←marked_tower_refined_source_literal_solve_ENTIRE_groups_execution key markedTowerRefinedSourceLiteralGlobalCold]
  exact marked_tower_refined_source_literal_solve_ENTIRE_groups_engine_correct key _

/-- Empty-focus execution skips source generation, automorphism and
focus-data/mask global LRUs exactly as the original zero-cone branch. -/
theorem marked_tower_refined_source_literal_solve_ENTIRE_C0_retention (f : Nat) (present : Bool)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    let run := markedTowerRefinedSourceLiteralGroupsEngine (0,f,present) stock
    run.2.autos=stock.autos ∧ run.2.shapes=stock.shapes ∧
      run.2.lower.focusData=stock.lower.focusData ∧ run.2.lower.masks=stock.lower.masks := by
  exact ⟨rfl,rfl,rfl,rfl⟩

noncomputable def markedTowerRefinedSourceLiteralDPAnswer (key : MarkedTowerAssemblyCacheKey) :
    FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey :=
  markedTowerRefinedSourceOrderedSolve key.1 key.2.2.1
    (markedTowerRefinedSourceLiteralGroups (key.1,key.2.1,key.2.2.2))

/-- Actual returned source groups feed actual cached combination masks
and their cell writes. Every global helper cache is threaded forward. -/
noncomputable def markedTowerRefinedSourceLiteralSolveEngine (key : MarkedTowerAssemblyCacheKey)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey×MarkedTowerRefinedSourceLiteralGlobalStock :=
  let groups := markedTowerRefinedSourceLiteralGroupsEngine (key.1,key.2.1,key.2.2.2) stock
  let solved := markedTowerRefinedSourceLowerSolveLoop key.1 key.2.2.1 groups.1 [] groups.2.lower
  (solved.1,{groups.2 with lower:=solved.2})

theorem marked_tower_refined_source_literal_solve_ENTIRE_execution
    (key : MarkedTowerAssemblyCacheKey) (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    (markedTowerRefinedSourceLiteralSolveEngine key stock).1=markedTowerRefinedSourceLiteralDPAnswer key := by
  unfold markedTowerRefinedSourceLiteralSolveEngine
  rw [marked_tower_refined_source_lower_shape_ENTIRE_solve_loop,
    marked_tower_refined_source_literal_solve_ENTIRE_groups_execution]
  rfl

theorem marked_tower_refined_source_literal_solve_ENTIRE_DP_correct (key : MarkedTowerAssemblyCacheKey) :
    MarkedTowerRefinedAssemblyTableCorrect key (markedTowerRefinedSourceLiteralDPAnswer key) :=
  marked_tower_refined_source_ordered_solve_ENTIRE_native_dictionary key.1 key.2.1 key.2.2.1 key.2.2.2 _
    (marked_tower_refined_source_literal_solve_ENTIRE_groups_correct _)

/-- All actual graph/escape fibers and complete physical degree/return
words of the SAME literal source solve, at EVERY order and exit mask. -/
theorem marked_tower_refined_source_literal_solve_ENTIRE_original_physical_census
    (c f allowed : Nat) (ret : Option (Fin f)) (stock : MarkedTowerRefinedSourceLiteralGlobalStock)
    (observe : MarkedTowerRefinedAssemblyRawKey → Int) :
    weightedTableObservation (markedTowerRefinedSourceLiteralSolveEngine (c,f,allowed,ret.isSome) stock).1 observe=
      ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.map
        (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements.map
          (fun escape => observe (markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape))).sum)).sum := by
  rw [marked_tower_refined_source_literal_solve_ENTIRE_execution]
  exact (marked_tower_refined_source_literal_solve_ENTIRE_DP_correct _ observe).trans
    (marked_tower_refined_assembly_native_raw_ENTIRE_original_observation c f allowed ret observe)

/-- Exact dictionary key order and support of the real solve: first
source occurrence, every raw zero write, no compact-native substitution. -/
theorem marked_tower_refined_source_literal_solve_ENTIRE_dictionary
    (key : MarkedTowerAssemblyCacheKey) (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    let table := (markedTowerRefinedSourceLiteralSolveEngine key stock).1
    let rows := markedTowerRefinedSourceCombinationSolveRows key.1 key.2.2.1
      (markedTowerRefinedSourceLiteralGroups (key.1,key.2.1,key.2.2.2))
    (table.map Prod.fst).Nodup ∧ table.map Prod.fst=markedTowerSourceFirstKeys (rows.map Prod.fst) [] ∧
      ∀ output,output∈table.map Prod.fst ↔ output∈rows.map Prod.fst := by
  rw [marked_tower_refined_source_literal_solve_ENTIRE_execution]
  refine ⟨marked_tower_source_cell_loop_ENTIRE_unique _ _ [] List.nodup_nil,
    marked_tower_source_cell_loop_ENTIRE_ordered_keys _ _ [],?_⟩
  intro output
  unfold markedTowerRefinedSourceLiteralDPAnswer markedTowerRefinedSourceOrderedSolve
  rw [marked_tower_source_cell_loop_ENTIRE_key_support]
  simp only [List.map_nil,List.not_mem_nil,false_or]

/-- Original count models together with the exact literal-source group
and DP arrays in their actual two namespaces of the SAME FF dictionary. -/
def MarkedTowerRefinedSourceLiteralFFModels {K V : Type} (cache : MarkedTowerRefinedShapeFFContext K V) : Prop :=
  MarkedTowerRefinedShapeFFModels cache ∧
    MarkedTowerSourceMemoModels (fun key groups => groups=markedTowerRefinedSourceLiteralGroups key)
      (markedTowerNamespaceView markedTowerRefinedShapeFFGroupsSelect cache.dictionary) ∧
    MarkedTowerSourceMemoModels (fun key table => table=markedTowerRefinedSourceLiteralDPAnswer key)
      (markedTowerNamespaceView markedTowerRefinedShapeFFDPSelect cache.dictionary)

theorem marked_tower_refined_source_literal_solve_ENTIRE_cold_FF_models (K V : Type) :
    MarkedTowerRefinedSourceLiteralFFModels (markedTowerRefinedShapeFFColdContext K V) :=
  ⟨marked_tower_refined_shape_cache_ENTIRE_cold_models K V,
    marked_tower_source_memo_ENTIRE_empty _,marked_tower_source_memo_ENTIRE_empty _⟩

theorem marked_tower_refined_source_literal_solve_ENTIRE_group_store_models
    {K V : Type} (key : MarkedTowerRefinedShapeCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V)
    (valid : MarkedTowerRefinedSourceLiteralFFModels cache) (groups : MarkedTowerRefinedShapeGroups)
    (value : groups=markedTowerRefinedSourceLiteralGroups key) :
    MarkedTowerRefinedSourceLiteralFFModels (markedTowerRefinedShapeFFStoreGroups key groups cache) := by
  have assigned := marked_tower_refined_shape_cache_ENTIRE_groups_assignment key groups cache
  have correct : MarkedTowerRefinedShapeGroupsCorrect key groups := by
    rw [value]
    exact marked_tower_refined_source_literal_solve_ENTIRE_groups_correct key
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [assigned.1]; exact valid.1.1
  · rw [assigned.2.1]
    exact marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.1.2 correct
  · rw [assigned.2.1]
    exact marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.2.1 value
  · change MarkedTowerSourceMemoModels _
      (markedTowerRefinedShapeFFView (markedTowerRefinedShapeFFStoreGroups key groups cache)).assembly.dptree
    rw [assigned.1]
    exact valid.2.2

theorem marked_tower_refined_source_literal_solve_ENTIRE_DP_store_models
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V)
    (valid : MarkedTowerRefinedSourceLiteralFFModels cache) (table : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey)
    (value : table=markedTowerRefinedSourceLiteralDPAnswer key) :
    MarkedTowerRefinedSourceLiteralFFModels (markedTowerRefinedShapeFFStoreDP key table cache) := by
  have correct : MarkedTowerRefinedAssemblyTableCorrect key table := by
    rw [value]
    exact marked_tower_refined_source_literal_solve_ENTIRE_DP_correct key
  have assigned := marked_tower_refined_shape_cache_ENTIRE_DP_assignment key table cache
  have dpAssigned := marked_tower_namespace_ENTIRE_assignment markedTowerRefinedShapeFFDPSelect
    (fun entry => .prior (.dp entry.1 entry.2)) (fun _ => rfl) key table cache.dictionary
  change markedTowerNamespaceView markedTowerRefinedShapeFFDPSelect (markedTowerRefinedShapeFFStoreDP key table cache).dictionary=
    markedTowerSourceMemoStore key table (markedTowerNamespaceView markedTowerRefinedShapeFFDPSelect cache.dictionary) at dpAssigned
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [assigned.1]
    exact ⟨valid.1.1.1,valid.1.1.2.1,valid.1.1.2.2.1,
      marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.1.1.2.2.2 correct⟩
  · rw [assigned.2.1]; exact valid.1.2
  · rw [assigned.2.1]; exact valid.2.1
  · rw [dpAssigned]
    exact marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.2.2 value

/-- Actual dpshapes lookup in the flat FF array. Hits skip every helper;
misses execute the real source engine and store its exact raw dictionary. -/
noncomputable def markedTowerRefinedSourceLiteralGroupsCached {K V : Type} (key : MarkedTowerRefinedShapeCacheKey)
    (cache : MarkedTowerRefinedShapeFFContext K V) (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    MarkedTowerRefinedShapeGroups×(MarkedTowerRefinedShapeFFContext K V×MarkedTowerRefinedSourceLiteralGlobalStock) :=
  match markedTowerNamespaceFind markedTowerRefinedShapeFFGroupsSelect key cache.dictionary with
  | some groups => (groups,(cache,stock))
  | none =>
    let run := markedTowerRefinedSourceLiteralGroupsEngine key stock
    (run.1,(markedTowerRefinedShapeFFStoreGroups key run.1 cache,run.2))

theorem marked_tower_refined_source_literal_solve_ENTIRE_cached_groups
    {K V : Type} (key : MarkedTowerRefinedShapeCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (valid : MarkedTowerRefinedSourceLiteralFFModels cache) :
    let run := markedTowerRefinedSourceLiteralGroupsCached key cache stock
    run.1=markedTowerRefinedSourceLiteralGroups key ∧ MarkedTowerRefinedSourceLiteralFFModels run.2.1 ∧
      markedTowerRefinedShapeFFView run.2.1=markedTowerRefinedShapeFFView cache ∧
      markedTowerRefinedShapeFFForeignView run.2.1=markedTowerRefinedShapeFFForeignView cache := by
  have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedShapeFFGroupsSelect key cache.dictionary
  cases found : markedTowerNamespaceFind markedTowerRefinedShapeFFGroupsSelect key cache.dictionary with
  | some groups =>
    have value := marked_tower_source_memo_ENTIRE_find _ _ _ valid.2.1 groups (lookup.symm.trans found)
    simp only [markedTowerRefinedSourceLiteralGroupsCached,found]
    exact ⟨value,valid,trivial,trivial⟩
  | none =>
    have value := marked_tower_refined_source_literal_solve_ENTIRE_groups_execution key stock
    have assigned := marked_tower_refined_shape_cache_ENTIRE_groups_assignment key
      (markedTowerRefinedSourceLiteralGroupsEngine key stock).1 cache
    simp only [markedTowerRefinedSourceLiteralGroupsCached,found]
    exact ⟨value,marked_tower_refined_source_literal_solve_ENTIRE_group_store_models key cache valid _ value,
      assigned.1,assigned.2.2⟩

/-- Actual dptree lookup, then dpshapes lookup/miss, followed by the
returned groups' real masks-LRU loop and a DP store in the SAME FF array.
Every hit/miss branch retains the actual seven global helper stocks. -/
noncomputable def markedTowerRefinedSourceLiteralDPCached {K V : Type} (key : MarkedTowerAssemblyCacheKey)
    (cache : MarkedTowerRefinedShapeFFContext K V) (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey×
      (MarkedTowerRefinedShapeFFContext K V×MarkedTowerRefinedSourceLiteralGlobalStock) :=
  match markedTowerNamespaceFind markedTowerRefinedShapeFFDPSelect key cache.dictionary with
  | some table => (table,(cache,stock))
  | none =>
    let groups := markedTowerRefinedSourceLiteralGroupsCached (key.1,key.2.1,key.2.2.2) cache stock
    let solved := markedTowerRefinedSourceLowerSolveLoop key.1 key.2.2.1 groups.1 [] groups.2.2.lower
    (solved.1,(markedTowerRefinedShapeFFStoreDP key solved.1 groups.2.1,{groups.2.2 with lower:=solved.2}))

/-- The complete source representation and original count invariants
survive real warm/cold lookup, all seven-helper misses, group lookup and
actual mask/cell writes. Foreign/refinement populations stay independent. -/
theorem marked_tower_refined_source_literal_solve_ENTIRE_cached_DP
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (valid : MarkedTowerRefinedSourceLiteralFFModels cache) :
    let run := markedTowerRefinedSourceLiteralDPCached key cache stock
    run.1=markedTowerRefinedSourceLiteralDPAnswer key ∧ MarkedTowerRefinedSourceLiteralFFModels run.2.1 ∧
      markedTowerRefinedShapeFFForeignView run.2.1=markedTowerRefinedShapeFFForeignView cache := by
  have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedShapeFFDPSelect key cache.dictionary
  cases found : markedTowerNamespaceFind markedTowerRefinedShapeFFDPSelect key cache.dictionary with
  | some table =>
    have value := marked_tower_source_memo_ENTIRE_find _ _ _ valid.2.2 table (lookup.symm.trans found)
    simp only [markedTowerRefinedSourceLiteralDPCached,found]
    exact ⟨value,valid,trivial⟩
  | none =>
    let groups := markedTowerRefinedSourceLiteralGroupsCached (key.1,key.2.1,key.2.2.2) cache stock
    let solved := markedTowerRefinedSourceLowerSolveLoop key.1 key.2.2.1 groups.1 [] groups.2.2.lower
    have grouped := marked_tower_refined_source_literal_solve_ENTIRE_cached_groups (key.1,key.2.1,key.2.2.2) cache stock valid
    have value : solved.1=markedTowerRefinedSourceLiteralDPAnswer key := by
      dsimp only [solved]
      rw [marked_tower_refined_source_lower_shape_ENTIRE_solve_loop]
      rw [show groups.1=markedTowerRefinedSourceLiteralGroups (key.1,key.2.1,key.2.2.2) from grouped.1]
      rfl
    have assigned := marked_tower_refined_shape_cache_ENTIRE_DP_assignment key solved.1 groups.2.1
    simp only [markedTowerRefinedSourceLiteralDPCached,found]
    exact ⟨value,marked_tower_refined_source_literal_solve_ENTIRE_DP_store_models key groups.2.1 grouped.2.1 solved.1 value,
      assigned.2.2.trans grouped.2.2.2⟩

/-- End-to-end SAME run: exact literal-source raw dictionary, ALL
original physical assembly/escape/full-word coefficients, valid returned
native/source caches, and retained independent FF flag populations. -/
theorem marked_tower_refined_source_literal_solve_ENTIRE_cached_original_physical_census
    {K V : Type} (c f allowed : Nat) (ret : Option (Fin f)) (cache : MarkedTowerRefinedShapeFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (valid : MarkedTowerRefinedSourceLiteralFFModels cache)
    (observe : MarkedTowerRefinedAssemblyRawKey → Int) :
    let run := markedTowerRefinedSourceLiteralDPCached (c,f,allowed,ret.isSome) cache stock
    run.1=markedTowerRefinedSourceLiteralDPAnswer (c,f,allowed,ret.isSome) ∧
      weightedTableObservation run.1 observe=
        ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.map
          (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements.map
            (fun escape => observe (markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape))).sum)).sum ∧
      MarkedTowerRefinedSourceLiteralFFModels run.2.1 ∧
      markedTowerRefinedShapeFFForeignView run.2.1=markedTowerRefinedShapeFFForeignView cache := by
  have actual := marked_tower_refined_source_literal_solve_ENTIRE_cached_DP (c,f,allowed,ret.isSome) cache stock valid
  refine ⟨actual.1,?_,actual.2.1,actual.2.2⟩
  rw [actual.1]
  exact (marked_tower_refined_source_literal_solve_ENTIRE_DP_correct _ observe).trans
    (marked_tower_refined_assembly_native_raw_ENTIRE_original_observation c f allowed ret observe)

theorem marked_tower_refined_source_literal_solve_ENTIRE_cold_original_physical_census
    (K V : Type) (c f allowed : Nat) (ret : Option (Fin f)) (observe : MarkedTowerRefinedAssemblyRawKey → Int) :
    let run := markedTowerRefinedSourceLiteralDPCached (c,f,allowed,ret.isSome)
      (markedTowerRefinedShapeFFColdContext K V) markedTowerRefinedSourceLiteralGlobalCold
    run.1=markedTowerRefinedSourceLiteralDPAnswer (c,f,allowed,ret.isSome) ∧
      weightedTableObservation run.1 observe=
        ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.map
          (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements.map
            (fun escape => observe (markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape))).sum)).sum ∧
      MarkedTowerRefinedSourceLiteralFFModels run.2.1 ∧ markedTowerRefinedShapeFFForeignView run.2.1=[] :=
  marked_tower_refined_source_literal_solve_ENTIRE_cached_original_physical_census c f allowed ret _ _
    (marked_tower_refined_source_literal_solve_ENTIRE_cold_FF_models K V) observe

/-- Both cache hit routes skip all seven helpers, all local DP/class
engines and every global update; the entire input state is returned. -/
theorem marked_tower_refined_source_literal_solve_ENTIRE_groups_hit
    {K V : Type} (key : MarkedTowerRefinedShapeCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (groups : MarkedTowerRefinedShapeGroups)
    (hit : markedTowerNamespaceFind markedTowerRefinedShapeFFGroupsSelect key cache.dictionary=some groups) :
    markedTowerRefinedSourceLiteralGroupsCached key cache stock=(groups,(cache,stock)) := by
  simp only [markedTowerRefinedSourceLiteralGroupsCached,hit]

theorem marked_tower_refined_source_literal_solve_ENTIRE_DP_hit
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (table : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey)
    (hit : markedTowerNamespaceFind markedTowerRefinedShapeFFDPSelect key cache.dictionary=some table) :
    markedTowerRefinedSourceLiteralDPCached key cache stock=(table,(cache,stock)) := by
  simp only [markedTowerRefinedSourceLiteralDPCached,hit]

theorem marked_tower_refined_source_literal_solve_ENTIRE_groups_stored
    {K V : Type} (key : MarkedTowerRefinedShapeCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    let run := markedTowerRefinedSourceLiteralGroupsCached key cache stock
    markedTowerNamespaceFind markedTowerRefinedShapeFFGroupsSelect key run.2.1.dictionary=some run.1 := by
  cases hit : markedTowerNamespaceFind markedTowerRefinedShapeFFGroupsSelect key cache.dictionary with
  | some groups => simp only [markedTowerRefinedSourceLiteralGroupsCached,hit]
  | none =>
    simp only [markedTowerRefinedSourceLiteralGroupsCached,hit]
    let groups := (markedTowerRefinedSourceLiteralGroupsEngine key stock).1
    have assigned := (marked_tower_refined_shape_cache_ENTIRE_groups_assignment key groups cache).2.1
    have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedShapeFFGroupsSelect key
      (markedTowerRefinedShapeFFStoreGroups key groups cache).dictionary
    exact lookup.trans ((congrArg (markedTowerSourceMemoFind key) assigned).trans
      (marked_tower_source_memo_ENTIRE_stored_find _ _ _))

theorem marked_tower_refined_source_literal_solve_ENTIRE_DP_stored
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    let run := markedTowerRefinedSourceLiteralDPCached key cache stock
    markedTowerNamespaceFind markedTowerRefinedShapeFFDPSelect key run.2.1.dictionary=some run.1 := by
  cases hit : markedTowerNamespaceFind markedTowerRefinedShapeFFDPSelect key cache.dictionary with
  | some table => simp only [markedTowerRefinedSourceLiteralDPCached,hit]
  | none =>
    simp only [markedTowerRefinedSourceLiteralDPCached,hit]
    let grouped := markedTowerRefinedSourceLiteralGroupsCached (key.1,key.2.1,key.2.2.2) cache stock
    let table := (markedTowerRefinedSourceLowerSolveLoop key.1 key.2.2.1 grouped.1 [] grouped.2.2.lower).1
    have assigned := marked_tower_namespace_ENTIRE_assignment markedTowerRefinedShapeFFDPSelect
      (fun entry => .prior (.dp entry.1 entry.2)) (fun _ => rfl) key table grouped.2.1.dictionary
    change markedTowerNamespaceView markedTowerRefinedShapeFFDPSelect
      (markedTowerRefinedShapeFFStoreDP key table grouped.2.1).dictionary=
        markedTowerSourceMemoStore key table (markedTowerNamespaceView markedTowerRefinedShapeFFDPSelect grouped.2.1.dictionary) at assigned
    have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedShapeFFDPSelect key
      (markedTowerRefinedShapeFFStoreDP key table grouped.2.1).dictionary
    exact lookup.trans ((congrArg (markedTowerSourceMemoFind key) assigned).trans
      (marked_tower_source_memo_ENTIRE_stored_find _ _ _))

theorem marked_tower_refined_source_literal_solve_ENTIRE_groups_repeat
    {K V : Type} (key : MarkedTowerRefinedShapeCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    let run := markedTowerRefinedSourceLiteralGroupsCached key cache stock
    markedTowerRefinedSourceLiteralGroupsCached key run.2.1 run.2.2=(run.1,run.2) :=
  marked_tower_refined_source_literal_solve_ENTIRE_groups_hit key _ _ _
    (marked_tower_refined_source_literal_solve_ENTIRE_groups_stored key cache stock)

theorem marked_tower_refined_source_literal_solve_ENTIRE_DP_repeat
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    let run := markedTowerRefinedSourceLiteralDPCached key cache stock
    markedTowerRefinedSourceLiteralDPCached key run.2.1 run.2.2=(run.1,run.2) :=
  marked_tower_refined_source_literal_solve_ENTIRE_DP_hit key _ _ _
    (marked_tower_refined_source_literal_solve_ENTIRE_DP_stored key cache stock)

/-- The real cached result retains the entire source raw key schedule,
including all written zero coefficients, at EVERY valid warm state. -/
theorem marked_tower_refined_source_literal_solve_ENTIRE_cached_dictionary
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (valid : MarkedTowerRefinedSourceLiteralFFModels cache) :
    let table := (markedTowerRefinedSourceLiteralDPCached key cache stock).1
    let rows := markedTowerRefinedSourceCombinationSolveRows key.1 key.2.2.1
      (markedTowerRefinedSourceLiteralGroups (key.1,key.2.1,key.2.2.2))
    (table.map Prod.fst).Nodup ∧ table.map Prod.fst=markedTowerSourceFirstKeys (rows.map Prod.fst) [] ∧
      ∀ output,output∈table.map Prod.fst ↔ output∈rows.map Prod.fst := by
  rw [(marked_tower_refined_source_literal_solve_ENTIRE_cached_DP key cache stock valid).1,
    ←marked_tower_refined_source_literal_solve_ENTIRE_execution key stock]
  exact marked_tower_refined_source_literal_solve_ENTIRE_dictionary key stock

/-- The masks phase updates only its own global helper LRU after the
actual returned groups. Scalar/focus/aut/shape stocks remain independent. -/
theorem marked_tower_refined_source_literal_solve_ENTIRE_solve_retention
    (key : MarkedTowerAssemblyCacheKey) (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    let grouped := markedTowerRefinedSourceLiteralGroupsEngine (key.1,key.2.1,key.2.2.2) stock
    let run := markedTowerRefinedSourceLiteralSolveEngine key stock
    run.2.autos=grouped.2.autos ∧ run.2.shapes=grouped.2.shapes ∧
      run.2.lower.scalar=grouped.2.lower.scalar ∧ run.2.lower.focusData=grouped.2.lower.focusData := by
  have retained := marked_tower_refined_source_lower_shape_ENTIRE_solve_retains_independent key.1 key.2.2.1
    (markedTowerRefinedSourceLiteralGroupsEngine (key.1,key.2.1,key.2.2.2) stock).1 []
    (markedTowerRefinedSourceLiteralGroupsEngine (key.1,key.2.1,key.2.2.2) stock).2.lower
  exact ⟨rfl,rfl,retained.1,retained.2⟩

end ReducibleFlow.Formal

-- FR619: actual literal-source dasm, recursive physical level census and signed integer dlvl boundary, with seven-helper and FF cache threading.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem marked_tower_refined_source_literal_assembly_ENTIRE_store_models
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (table : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey)
    (cache : MarkedTowerRefinedShapeFFContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache)
    (correct : MarkedTowerRefinedAssemblyTableCorrect key table) :
    MarkedTowerRefinedSourceLiteralFFModels (markedTowerRefinedShapeFFStoreAssembly key table cache) := by
  have assigned := marked_tower_refined_shape_cache_ENTIRE_assembly_assignment key table cache
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [assigned.1]
    exact ⟨valid.1.1.1,valid.1.1.2.1,
      marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.1.1.2.2.1 correct,valid.1.1.2.2.2⟩
  · rw [assigned.2.1]; exact valid.1.2
  · rw [assigned.2.1]; exact valid.2.1
  · change MarkedTowerSourceMemoModels _
      (markedTowerRefinedShapeFFView (markedTowerRefinedShapeFFStoreAssembly key table cache)).assembly.dptree
    rw [assigned.1]
    exact valid.2.2

/-- Actual dasm wrapper consumes the SAME raw cached group/DP engine,
removing zero cells only at the original explicit comprehension. Archive
interpretation/getter correctness remains a separate mandatory gate. -/
noncomputable def markedTowerRefinedSourceLiteralAssemblyCached {K V : Type}
    (disk : MarkedTowerAssemblyCacheKey → Option (FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey))
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey×
      (MarkedTowerRefinedShapeFFContext K V×MarkedTowerRefinedSourceLiteralGlobalStock) :=
  match markedTowerNamespaceFind markedTowerRefinedShapeFFAssemblySelect key cache.dictionary with
  | some table => (table,(cache,stock))
  | none =>
    match disk key with
    | some table => (table,(markedTowerRefinedShapeFFStoreAssembly key table cache,stock))
    | none =>
      let run := markedTowerRefinedSourceLiteralDPCached key cache stock
      let table := weightedTableRemoveZeros run.1
      (table,(markedTowerRefinedShapeFFStoreAssembly key table run.2.1,run.2.2))

theorem marked_tower_refined_source_literal_assembly_ENTIRE_execution
    {K V : Type}
    (disk : MarkedTowerAssemblyCacheKey → Option (FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey))
    (diskCorrect : ∀ key table,disk key=some table → MarkedTowerRefinedAssemblyTableCorrect key table)
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (valid : MarkedTowerRefinedSourceLiteralFFModels cache) :
    let run := markedTowerRefinedSourceLiteralAssemblyCached disk key cache stock
    MarkedTowerRefinedAssemblyTableCorrect key run.1 ∧ MarkedTowerRefinedSourceLiteralFFModels run.2.1 ∧
      markedTowerRefinedShapeFFForeignView run.2.1=markedTowerRefinedShapeFFForeignView cache := by
  have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedShapeFFAssemblySelect key cache.dictionary
  cases found : markedTowerNamespaceFind markedTowerRefinedShapeFFAssemblySelect key cache.dictionary with
  | some table =>
    have correct := marked_tower_source_memo_ENTIRE_find _ _ _ valid.1.1.2.2.1 table (lookup.symm.trans found)
    simp only [markedTowerRefinedSourceLiteralAssemblyCached,found]
    exact ⟨correct,valid,trivial⟩
  | none =>
    cases external : disk key with
    | some table =>
      have correct := diskCorrect key table external
      simp only [markedTowerRefinedSourceLiteralAssemblyCached,found,external]
      exact ⟨correct,marked_tower_refined_source_literal_assembly_ENTIRE_store_models key table cache valid correct,
        (marked_tower_refined_shape_cache_ENTIRE_assembly_assignment key table cache).2.2⟩
    | none =>
      have run := marked_tower_refined_source_literal_solve_ENTIRE_cached_DP key cache stock valid
      let rows := weightedTableRemoveZeros (markedTowerRefinedSourceLiteralDPCached key cache stock).1
      have correct : MarkedTowerRefinedAssemblyTableCorrect key rows := by
        intro observe
        rw [weighted_table_remove_zeros_observation,run.1]
        exact marked_tower_refined_source_literal_solve_ENTIRE_DP_correct key observe
      simp only [markedTowerRefinedSourceLiteralAssemblyCached,found,external]
      exact ⟨correct,marked_tower_refined_source_literal_assembly_ENTIRE_store_models key rows _ run.2.1 correct,
        (marked_tower_refined_shape_cache_ENTIRE_assembly_assignment key rows _).2.2.trans run.2.2⟩

/-- No archive oracle is needed in the genuine source-computed cold
path. The ENTIRE raw recursive evaluator feeds groups, solve and dasm
in the SAME run, counting every original physical graph/full word. -/
theorem marked_tower_refined_source_literal_assembly_ENTIRE_cold_original_physical_census
    (K V : Type) (c f allowed : Nat) (ret : Option (Fin f)) (observe : MarkedTowerRefinedAssemblyRawKey → Int) :
    let run := markedTowerRefinedSourceLiteralAssemblyCached (fun _ => none) (c,f,allowed,ret.isSome)
      (markedTowerRefinedShapeFFColdContext K V) markedTowerRefinedSourceLiteralGlobalCold
    weightedTableObservation run.1 observe=
      ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.map
        (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements.map
          (fun escape => observe (markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape))).sum)).sum ∧
      MarkedTowerRefinedSourceLiteralFFModels run.2.1 ∧ markedTowerRefinedShapeFFForeignView run.2.1=[] := by
  have run := marked_tower_refined_source_literal_assembly_ENTIRE_execution (fun _ => none)
    (by intro _ _ absent; cases absent) (c,f,allowed,ret.isSome) (markedTowerRefinedShapeFFColdContext K V) markedTowerRefinedSourceLiteralGlobalCold
    (marked_tower_refined_source_literal_solve_ENTIRE_cold_FF_models K V)
  exact ⟨(run.1 observe).trans (marked_tower_refined_assembly_native_raw_ENTIRE_original_observation c f allowed ret observe),run.2⟩

/-- Recursive level calls carry the actual FF dictionary and all seven
global helper LRUs together. The level descriptor algorithms stay intact. -/
abbrev MarkedTowerRefinedSourceLiteralLevelContext (K V : Type) :=
  MarkedTowerRefinedShapeFFContext K V×MarkedTowerRefinedSourceLiteralGlobalStock

abbrev MarkedTowerRefinedSourceLiteralLevelQuery (K V : Type) := Nat → Nat → Nat → Bool →
  MarkedTowerRefinedSourceLiteralLevelContext K V →
    FiniteWeightedTable MarkedTowerRefinedLevelRawKey×MarkedTowerRefinedSourceLiteralLevelContext K V

theorem marked_tower_refined_source_literal_assembly_ENTIRE_level_store_models
    {K V : Type} (key : MarkedTowerLevelRawCacheKey) (table : FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (cache : MarkedTowerRefinedShapeFFContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache)
    (correct : MarkedTowerRefinedLevelTableCorrect key table) :
    MarkedTowerRefinedSourceLiteralFFModels (markedTowerRefinedShapeFFStoreLevel key table cache) := by
  have assigned := marked_tower_refined_shape_cache_ENTIRE_level_assignment key table cache
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [assigned.1]
    exact ⟨marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.1.1.1 correct,valid.1.1.2⟩
  · rw [assigned.2.1]; exact valid.1.2
  · rw [assigned.2.1]; exact valid.2.1
  · change MarkedTowerSourceMemoModels _
      (markedTowerRefinedShapeFFView (markedTowerRefinedShapeFFStoreLevel key table cache)).assembly.dptree
    rw [assigned.1]
    exact valid.2.2

theorem marked_tower_refined_source_literal_assembly_ENTIRE_mapped_store_models
    {K V : Type} (signature : LevelSlotSignature) (table : FiniteWeightedTable MarkedTowerRefinedMappedSlotKey)
    (cache : MarkedTowerRefinedShapeFFContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache)
    (correct : MarkedTowerRefinedMappedTableCorrect signature table) :
    MarkedTowerRefinedSourceLiteralFFModels
      {cache with mapped:=markedTowerSourceMemoStore signature table cache.mapped} :=
  ⟨⟨⟨valid.1.1.1,marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.1.1.2.1 correct,valid.1.1.2.2⟩,valid.1.2⟩,
    valid.2.1,valid.2.2⟩

/-- Each actual descriptor leaf calls the literal seven-helper dasm
engine on its own mask, then threads its returned context forward. -/
noncomputable def markedTowerRefinedSourceLiteralLevelAssemblyCached {K V : Type}
    (rows : List LevelSlotSignature) (size : Nat) (present : Bool)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) :
    FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey×MarkedTowerRefinedSourceLiteralLevelContext K V :=
  markedTowerRefinedSourceLiteralAssemblyCached (fun _ => none)
    (rows.length,size,(markedTowerLevelLiteralMaskPair rows).1,present) cache.1 cache.2

theorem marked_tower_refined_source_literal_assembly_ENTIRE_level_assembly
    {K V : Type} (rows : List LevelSlotSignature) (size : Nat) (present : Bool)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    let run := markedTowerRefinedSourceLiteralLevelAssemblyCached rows size present cache
    (∀ observe,weightedTableObservation run.1 observe=
      weightedTableObservation (markedTowerRefinedAssemblyNativeRawTable rows.length size
        (markedTowerLevelLiteralMaskPair rows).1 present) observe) ∧
      MarkedTowerRefinedSourceLiteralFFModels run.2.1 ∧
      markedTowerRefinedShapeFFForeignView run.2.1=markedTowerRefinedShapeFFForeignView cache.1 :=
  marked_tower_refined_source_literal_assembly_ENTIRE_execution (fun _ => none)
    (by intro _ _ absent; cases absent) _ cache.1 cache.2 valid

noncomputable def markedTowerRefinedSourceLiteralMappedCached {K V : Type}
    (query : MarkedTowerRefinedSourceLiteralLevelQuery K V) (signature : LevelSlotSignature)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) :
    FiniteWeightedTable MarkedTowerRefinedMappedSlotKey×MarkedTowerRefinedSourceLiteralLevelContext K V :=
  match markedTowerSourceMemoFind signature cache.1.mapped with
  | some table => (table,cache)
  | none =>
    let child := query (signature.size-1) (levelSlotRecursiveMarkBudget signature)
      (levelSlotRecursiveChildBudget signature) signature.absorbed cache
    let table := markedTowerRefinedMappedSlotRun signature.rootColor child.1
    (table,({child.2.1 with mapped:=markedTowerSourceMemoStore signature table child.2.1.mapped},child.2.2))

theorem marked_tower_refined_source_literal_assembly_ENTIRE_mapped_dictionary
    {K V : Type} (bound : Nat) (query : MarkedTowerRefinedSourceLiteralLevelQuery K V)
    (childCorrect : ∀ size,size<bound → ∀ mu chi present cache,
      MarkedTowerRefinedSourceLiteralFFModels cache.1 →
      MarkedTowerRefinedLevelTableCorrect (size,mu,chi,present) (query size mu chi present cache).1 ∧
      MarkedTowerRefinedSourceLiteralFFModels (query size mu chi present cache).2.1 ∧
      markedTowerRefinedShapeFFForeignView (query size mu chi present cache).2.1=markedTowerRefinedShapeFFForeignView cache.1)
    (signature : LevelSlotSignature) (smaller : signature.size-1<bound)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    let run := markedTowerRefinedSourceLiteralMappedCached query signature cache
    MarkedTowerRefinedMappedTableCorrect signature run.1 ∧
      MarkedTowerRefinedSourceLiteralFFModels run.2.1 ∧
      markedTowerRefinedShapeFFForeignView run.2.1=markedTowerRefinedShapeFFForeignView cache.1 := by
  cases found : markedTowerSourceMemoFind signature cache.1.mapped with
  | some table =>
    have hit := marked_tower_source_memo_ENTIRE_find _ _ _ valid.1.1.2.1 table found
    simp only [markedTowerRefinedSourceLiteralMappedCached,found]
    exact ⟨hit,valid,trivial⟩
  | none =>
    have child := childCorrect (signature.size-1) smaller (levelSlotRecursiveMarkBudget signature)
      (levelSlotRecursiveChildBudget signature) signature.absorbed cache valid
    have correct : MarkedTowerRefinedMappedTableCorrect signature
        (markedTowerRefinedMappedSlotRun signature.rootColor
          (query (signature.size-1) (levelSlotRecursiveMarkBudget signature)
            (levelSlotRecursiveChildBudget signature) signature.absorbed cache).1) :=
      marked_tower_source_table_coalesce_ENTIRE_permutation _ _ (child.1.flatMap_right _)
    simp only [markedTowerRefinedSourceLiteralMappedCached,found]
    exact ⟨correct,marked_tower_refined_source_literal_assembly_ENTIRE_mapped_store_models signature _ _ child.2.1 correct,
      child.2.2⟩

/-- Original descriptor DFS, recursion, mapped slots and source dasm
calls, retaining every row/multinomial/histogram operation. Fuel is chosen
from physical size; the final all-order theorem discharges its bound. -/
noncomputable def markedTowerRefinedSourceLiteralLevelFuel {K V : Type} : Nat → MarkedTowerRefinedSourceLiteralLevelQuery K V
  | 0,size,mu,chi,present,cache =>
    ((markedTowerNamespaceFind markedTowerRefinedShapeFFLevelSelect (size,mu,chi,present) cache.1.dictionary).getD [],cache)
  | fuel+1,size,mu,chi,present,cache =>
    match markedTowerNamespaceFind markedTowerRefinedShapeFFLevelSelect (size,mu,chi,present) cache.1.dictionary with
    | some table => (table,cache)
    | none =>
      let run := markedTowerRefinedCachedMiss
        (markedTowerRefinedSourceLiteralMappedCached (markedTowerRefinedSourceLiteralLevelFuel fuel))
        markedTowerRefinedSourceLiteralLevelAssemblyCached size mu chi present cache
      (run.1,(markedTowerRefinedShapeFFStoreLevel (size,mu,chi,present) run.1 run.2.1,run.2.2))

theorem marked_tower_refined_source_literal_assembly_ENTIRE_level_fuel_dictionary
    {K V : Type} (fuel size mu chi : Nat) (present : Bool) (enough : size<fuel)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    let run := markedTowerRefinedSourceLiteralLevelFuel fuel size mu chi present cache
    MarkedTowerRefinedLevelTableCorrect (size,mu,chi,present) run.1 ∧
      MarkedTowerRefinedSourceLiteralFFModels run.2.1 ∧
      markedTowerRefinedShapeFFForeignView run.2.1=markedTowerRefinedShapeFFForeignView cache.1 := by
  induction fuel generalizing size mu chi present cache with
  | zero => omega
  | succ fuel ih =>
    have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedShapeFFLevelSelect (size,mu,chi,present) cache.1.dictionary
    cases found : markedTowerNamespaceFind markedTowerRefinedShapeFFLevelSelect (size,mu,chi,present) cache.1.dictionary with
    | some table =>
      have hit := marked_tower_source_memo_ENTIRE_find _ _ _ valid.1.1.1 table (lookup.symm.trans found)
      simp only [markedTowerRefinedSourceLiteralLevelFuel,found]
      exact ⟨hit,valid,trivial⟩
    | none =>
      have smaller : ∀ child,child<size → ∀ m x returned (current : MarkedTowerRefinedSourceLiteralLevelContext K V),
          MarkedTowerRefinedSourceLiteralFFModels current.1 →
          MarkedTowerRefinedLevelTableCorrect (child,m,x,returned)
            (markedTowerRefinedSourceLiteralLevelFuel fuel child m x returned current).1 ∧
          MarkedTowerRefinedSourceLiteralFFModels (markedTowerRefinedSourceLiteralLevelFuel fuel child m x returned current).2.1 ∧
          markedTowerRefinedShapeFFForeignView (markedTowerRefinedSourceLiteralLevelFuel fuel child m x returned current).2.1=
            markedTowerRefinedShapeFFForeignView current.1 := by
        intro child small m x returned current models
        exact ih child m x returned (by omega) current models
      let models := fun current : MarkedTowerRefinedSourceLiteralLevelContext K V =>
        MarkedTowerRefinedSourceLiteralFFModels current.1 ∧
          markedTowerRefinedShapeFFForeignView current.1=markedTowerRefinedShapeFFForeignView cache.1
      have slots : ∀ signature,0<signature.size → signature.size-1<size → ∀ current,models current →
          (∀ observe,weightedTableObservation
            (markedTowerRefinedSourceLiteralMappedCached (markedTowerRefinedSourceLiteralLevelFuel fuel) signature current).1 observe=
            weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature) observe) ∧
          ((markedTowerRefinedSourceLiteralMappedCached (markedTowerRefinedSourceLiteralLevelFuel fuel) signature current).1=[] ↔
            markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature=[]) ∧
          models (markedTowerRefinedSourceLiteralMappedCached (markedTowerRefinedSourceLiteralLevelFuel fuel) signature current).2 := by
        intro signature _ small current good
        have run := marked_tower_refined_source_literal_assembly_ENTIRE_mapped_dictionary size
          (markedTowerRefinedSourceLiteralLevelFuel fuel) smaller signature small current good.1
        have callback := marked_tower_refined_mapped_dictionary_ENTIRE_callback signature _ run.1
        exact ⟨callback.1,callback.2,run.2.1,run.2.2.trans good.2⟩
      have assembly : ∀ rows n returned current,models current →
          (∀ observe,weightedTableObservation (markedTowerRefinedSourceLiteralLevelAssemblyCached rows n returned current).1 observe=
            weightedTableObservation (markedTowerRefinedAssemblyNativeRawTable rows.length n
              (markedTowerLevelLiteralMaskPair rows).1 returned) observe) ∧
          models (markedTowerRefinedSourceLiteralLevelAssemblyCached rows n returned current).2 := by
        intro rows n returned current good
        have run := marked_tower_refined_source_literal_assembly_ENTIRE_level_assembly rows n returned current good.1
        exact ⟨run.1,run.2.1,run.2.2.trans good.2⟩
      have miss := marked_tower_refined_cached_miss_ENTIRE_original_dictionary size models
        (markedTowerRefinedSourceLiteralMappedCached (markedTowerRefinedSourceLiteralLevelFuel fuel))
        markedTowerRefinedSourceLiteralLevelAssemblyCached slots assembly mu chi present cache ⟨valid,rfl⟩
      have assigned := marked_tower_refined_shape_cache_ENTIRE_level_assignment (size,mu,chi,present)
        (markedTowerRefinedCachedMiss (markedTowerRefinedSourceLiteralMappedCached (markedTowerRefinedSourceLiteralLevelFuel fuel))
          markedTowerRefinedSourceLiteralLevelAssemblyCached size mu chi present cache).1
        (markedTowerRefinedCachedMiss (markedTowerRefinedSourceLiteralMappedCached (markedTowerRefinedSourceLiteralLevelFuel fuel))
          markedTowerRefinedSourceLiteralLevelAssemblyCached size mu chi present cache).2.1
      simp only [markedTowerRefinedSourceLiteralLevelFuel,found]
      exact ⟨miss.1,marked_tower_refined_source_literal_assembly_ENTIRE_level_store_models _ _ _ miss.2.1 miss.1,
        assigned.2.2.trans miss.2.2⟩

noncomputable def markedTowerRefinedSourceLiteralLevelSource {K V : Type} (size mu chi : Nat) (present : Bool) :
    MarkedTowerRefinedSourceLiteralLevelContext K V →
      FiniteWeightedTable MarkedTowerRefinedLevelRawKey×MarkedTowerRefinedSourceLiteralLevelContext K V :=
  markedTowerRefinedSourceLiteralLevelFuel (size+1) size mu chi present

theorem marked_tower_refined_source_literal_assembly_ENTIRE_level_dictionary
    {K V : Type} (size mu chi : Nat) (present : Bool) (cache : MarkedTowerRefinedSourceLiteralLevelContext K V)
    (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    let run := markedTowerRefinedSourceLiteralLevelSource size mu chi present cache
    MarkedTowerRefinedLevelTableCorrect (size,mu,chi,present) run.1 ∧
      MarkedTowerRefinedSourceLiteralFFModels run.2.1 ∧
      markedTowerRefinedShapeFFForeignView run.2.1=markedTowerRefinedShapeFFForeignView cache.1 :=
  marked_tower_refined_source_literal_assembly_ENTIRE_level_fuel_dictionary (size+1) size mu chi present
    (Nat.lt_succ_self size) cache valid

universe literalLevelU

/-- Entire original level-graph/output fiber counted by THIS recursive
source execution, including arbitrary physical labels, marks, child pins,
returns and full histograms. No desired graph grammar is presumed. -/
theorem marked_tower_refined_source_literal_assembly_ENTIRE_level_original_physical_graph_count
    {C : Type literalLevelU} {K V : Type} {header : C} (vertices : FiniteListing C)
    {marks children : C → Prop} {ret : Option C} (colors : LevelSlotColorSpec header marks children ret)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1)
    (wanted : MarkedTowerRefinedLevelRawKey) :
    let run := markedTowerRefinedSourceLiteralLevelSource (vertices.elements.length-1)
      (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome cache
    weightedTableLookup run.1 wanted=
      (finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) ret)
        (fun graph => markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph=wanted)⟩ : Int) ∧
      MarkedTowerRefinedSourceLiteralFFModels run.2.1 ∧
      markedTowerRefinedShapeFFForeignView run.2.1=markedTowerRefinedShapeFFForeignView cache.1 := by
  have run := marked_tower_refined_source_literal_assembly_ENTIRE_level_dictionary (vertices.elements.length-1)
    (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome cache valid
  refine ⟨?_,run.2⟩
  have lookup : weightedTableLookup
      (markedTowerRefinedSourceLiteralLevelSource (vertices.elements.length-1)
        (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome cache).1 wanted=
      weightedTableLookup (markedTowerRefinedPrunedColdValue (vertices.elements.length-1)
        (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome) wanted := by
    unfold weightedTableLookup
    exact marked_tower_source_table_ENTIRE_permutation_observation _ _ run.1 _
  exact lookup.trans (marked_tower_refined_pruned_cold_value_ENTIRE_physical_graph_count vertices colors wanted)

/-- Actual signed FF entries keep their original integer dlvl keys;
negative-boundary rows and seven-helper source rows stay independent. -/
def MarkedTowerRefinedSourceLiteralSignedFFModels {K V : Type}
    (cache : MarkedTowerRefinedSourceRawSignedFFContext K V) : Prop :=
  MarkedTowerRefinedSourceLiteralFFModels cache ∧
    MarkedTowerSourceMemoModels (fun _ table => table=[])
      (markedTowerNamespaceView markedTowerRefinedSourceRawSignedInvalidSelect cache.dictionary)

abbrev MarkedTowerRefinedSourceLiteralSignedContext (K V : Type) :=
  MarkedTowerRefinedSourceRawSignedFFContext K V×MarkedTowerRefinedSourceLiteralGlobalStock

theorem marked_tower_refined_source_literal_assembly_ENTIRE_invalid_store_models {K V : Type}
    (key : MarkedTowerRefinedSourceRawSignedInvalidKey) (cache : MarkedTowerRefinedSourceRawSignedFFContext K V)
    (valid : MarkedTowerRefinedSourceLiteralSignedFFModels cache) :
    MarkedTowerRefinedSourceLiteralSignedFFModels (markedTowerRefinedSourceRawSignedInvalidStore key [] cache) := by
  have levels := marked_tower_refined_source_raw_signed_ENTIRE_invalid_store_other markedTowerRefinedShapeFFLevelSelect (fun _ _ => rfl) key [] cache
  have assembly := marked_tower_refined_source_raw_signed_ENTIRE_invalid_store_other markedTowerRefinedShapeFFAssemblySelect (fun _ _ => rfl) key [] cache
  have dp := marked_tower_refined_source_raw_signed_ENTIRE_invalid_store_other markedTowerRefinedShapeFFDPSelect (fun _ _ => rfl) key [] cache
  have groups := marked_tower_refined_source_raw_signed_ENTIRE_invalid_store_other markedTowerRefinedShapeFFGroupsSelect (fun _ _ => rfl) key [] cache
  have native : markedTowerRefinedShapeFFView (markedTowerRefinedSourceRawSignedInvalidStore key [] cache)=
      markedTowerRefinedShapeFFView cache := by
    unfold markedTowerRefinedShapeFFView
    rw [levels,assembly,dp]
    rfl
  refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,?_⟩
  · rw [native]; exact valid.1.1.1
  · rw [groups]; exact valid.1.1.2
  · rw [groups]; exact valid.1.2.1
  · rw [dp]; exact valid.1.2.2
  · have assigned := marked_tower_namespace_ENTIRE_assignment markedTowerRefinedSourceRawSignedInvalidSelect
      markedTowerRefinedSourceRawSignedInvalidBuild (fun _ => rfl) key [] cache.dictionary
    change MarkedTowerSourceMemoModels _ (markedTowerNamespaceView markedTowerRefinedSourceRawSignedInvalidSelect
      (markedTowerRefinedSourceRawSignedInvalidStore key [] cache).dictionary)
    unfold markedTowerRefinedSourceRawSignedInvalidStore
    rw [assigned]
    exact marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.2 rfl

theorem marked_tower_refined_source_literal_assembly_ENTIRE_invalid_cached {K V : Type}
    (key : MarkedTowerRefinedSourceRawSignedInvalidKey) (cache : MarkedTowerRefinedSourceRawSignedFFContext K V)
    (valid : MarkedTowerRefinedSourceLiteralSignedFFModels cache) :
    let run := markedTowerRefinedSourceRawSignedInvalidCached key cache
    run.1=[] ∧ MarkedTowerRefinedSourceLiteralSignedFFModels run.2 := by
  have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedSourceRawSignedInvalidSelect key cache.dictionary
  cases found : markedTowerNamespaceFind markedTowerRefinedSourceRawSignedInvalidSelect key cache.dictionary with
  | some table =>
    have correct := marked_tower_source_memo_ENTIRE_find _ _ _ valid.2 table (lookup.symm.trans found)
    simp only [markedTowerRefinedSourceRawSignedInvalidCached,found]
    exact ⟨correct,valid⟩
  | none =>
    simp only [markedTowerRefinedSourceRawSignedInvalidCached,found]
    exact ⟨trivial,marked_tower_refined_source_literal_assembly_ENTIRE_invalid_store_models key cache valid⟩

/-- Actual signed dispatch: only nonnegative arguments enter the
recursive source level. Negative keys retain all integer fields, store
empty rows at their original namespace and skip every source helper. -/
noncomputable def markedTowerRefinedSourceLiteralSignedLevelSource {K V : Type}
    (key : MarkedTowerRefinedSourceRawSignedLevelKey) (cache : MarkedTowerRefinedSourceLiteralSignedContext K V) :
    FiniteWeightedTable MarkedTowerRefinedLevelRawKey×MarkedTowerRefinedSourceLiteralSignedContext K V :=
  if nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative key then
    markedTowerRefinedSourceLiteralLevelSource key.1.toNat key.2.1.toNat key.2.2.1.toNat key.2.2.2 cache
  else
    let run := markedTowerRefinedSourceRawSignedInvalidCached ⟨key,nonnegative⟩ cache.1
    (run.1,(run.2,cache.2))

/-- The SAME signed execution preserves exact source FF and negative
boundary models; its nonnegative branch has the full original level
census and its negative branch is genuinely empty. -/
theorem marked_tower_refined_source_literal_assembly_ENTIRE_signed_level
    {K V : Type} (key : MarkedTowerRefinedSourceRawSignedLevelKey)
    (cache : MarkedTowerRefinedSourceLiteralSignedContext K V)
    (valid : MarkedTowerRefinedSourceLiteralSignedFFModels cache.1) :
    let run := markedTowerRefinedSourceLiteralSignedLevelSource key cache
    MarkedTowerRefinedSourceRawSignedLevelCorrect key run.1 ∧
      MarkedTowerRefinedSourceLiteralSignedFFModels run.2.1 := by
  unfold markedTowerRefinedSourceLiteralSignedLevelSource MarkedTowerRefinedSourceRawSignedLevelCorrect
  split
  · have called := marked_tower_refined_source_literal_assembly_ENTIRE_level_dictionary
      key.1.toNat key.2.1.toNat key.2.2.1.toNat key.2.2.2 cache valid.1
    refine ⟨called.1,called.2.1,?_⟩
    rw [marked_tower_refined_source_raw_signed_ENTIRE_negative_projection]
    change MarkedTowerSourceMemoModels _
      ((markedTowerRefinedShapeFFForeignView
        (markedTowerRefinedSourceLiteralLevelSource key.1.toNat key.2.1.toNat key.2.2.1.toNat key.2.2.2 cache).2.1).filterMap
          markedTowerRefinedSourceRawSignedInvalidRead)
    rw [called.2.2]
    change MarkedTowerSourceMemoModels _
      ((markedTowerNamespaceView markedTowerRefinedShapeFFForeignSelect cache.1.dictionary).filterMap
        markedTowerRefinedSourceRawSignedInvalidRead)
    rw [←marked_tower_refined_source_raw_signed_ENTIRE_negative_projection]
    exact valid.2
  · exact marked_tower_refined_source_literal_assembly_ENTIRE_invalid_cached _ cache.1 valid

theorem marked_tower_refined_source_literal_assembly_ENTIRE_cold_signed_models (K V : Type) :
    MarkedTowerRefinedSourceLiteralSignedFFModels
      (markedTowerRefinedShapeFFColdContext (Sum MarkedTowerRefinedSourceRawSignedInvalidKey K)
        (Sum (FiniteWeightedTable MarkedTowerRefinedLevelRawKey) V)) :=
  ⟨marked_tower_refined_source_literal_solve_ENTIRE_cold_FF_models _ _,marked_tower_source_memo_ENTIRE_empty _⟩

theorem marked_tower_refined_source_literal_assembly_ENTIRE_negative_helpers_untouched
    {K V : Type} (key : MarkedTowerRefinedSourceRawSignedLevelKey)
    (negative : ¬MarkedTowerRefinedSourceRawSignedNonnegative key)
    (cache : MarkedTowerRefinedSourceLiteralSignedContext K V) :
    (markedTowerRefinedSourceLiteralSignedLevelSource key cache).2.2=cache.2 := by
  simp only [markedTowerRefinedSourceLiteralSignedLevelSource,dite_eq_right negative]

/-- Genuine cold execution of the entire recursive source level counts
the original physical graph/output fiber without an archive premise. -/
theorem marked_tower_refined_source_literal_assembly_ENTIRE_cold_level_original_physical_graph_count
    {C : Type literalLevelU} (K V : Type) {header : C} (vertices : FiniteListing C)
    {marks children : C → Prop} {ret : Option C} (colors : LevelSlotColorSpec header marks children ret)
    (wanted : MarkedTowerRefinedLevelRawKey) :
    let run := markedTowerRefinedSourceLiteralLevelSource (vertices.elements.length-1)
      (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome
      (markedTowerRefinedShapeFFColdContext K V,markedTowerRefinedSourceLiteralGlobalCold)
    weightedTableLookup run.1 wanted=
      (finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) ret)
        (fun graph => markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph=wanted)⟩ : Int) ∧
      MarkedTowerRefinedSourceLiteralFFModels run.2.1 ∧ markedTowerRefinedShapeFFForeignView run.2.1=[] :=
  marked_tower_refined_source_literal_assembly_ENTIRE_level_original_physical_graph_count vertices colors _
    (marked_tower_refined_source_literal_solve_ENTIRE_cold_FF_models K V) wanted

/-- A dasm hit skips the entire recursive/generator/helper pipeline. -/
theorem marked_tower_refined_source_literal_assembly_ENTIRE_hit
    {K V : Type}
    (disk : MarkedTowerAssemblyCacheKey → Option (FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey))
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (table : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey)
    (hit : markedTowerNamespaceFind markedTowerRefinedShapeFFAssemblySelect key cache.dictionary=some table) :
    markedTowerRefinedSourceLiteralAssemblyCached disk key cache stock=(table,(cache,stock)) := by
  rw [markedTowerRefinedSourceLiteralAssemblyCached,hit]

theorem marked_tower_refined_source_literal_assembly_ENTIRE_stored
    {K V : Type}
    (disk : MarkedTowerAssemblyCacheKey → Option (FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey))
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    let run := markedTowerRefinedSourceLiteralAssemblyCached disk key cache stock
    markedTowerNamespaceFind markedTowerRefinedShapeFFAssemblySelect key run.2.1.dictionary=some run.1 := by
  rw [markedTowerRefinedSourceLiteralAssemblyCached]
  cases hit : markedTowerNamespaceFind markedTowerRefinedShapeFFAssemblySelect key cache.dictionary with
  | some table => exact hit
  | none =>
    cases external : disk key with
    | some table => exact marked_tower_refined_source_raw_outer_cache_ENTIRE_assembly_store_find _ _ _
    | none => exact marked_tower_refined_source_raw_outer_cache_ENTIRE_assembly_store_find _ _ _

theorem marked_tower_refined_source_literal_assembly_ENTIRE_repeat
    {K V : Type}
    (disk : MarkedTowerAssemblyCacheKey → Option (FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey))
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    let run := markedTowerRefinedSourceLiteralAssemblyCached disk key cache stock
    markedTowerRefinedSourceLiteralAssemblyCached disk key run.2.1 run.2.2=run :=
  marked_tower_refined_source_literal_assembly_ENTIRE_hit disk key _ _ _
    (marked_tower_refined_source_literal_assembly_ENTIRE_stored disk key cache stock)

/-- A level hit also skips every descriptor recursion and helper call,
returning the whole context unchanged, including all seven global LRUs. -/
theorem marked_tower_refined_source_literal_assembly_ENTIRE_level_fuel_hit
    {K V : Type} (fuel size mu chi : Nat) (present : Bool) (cache : MarkedTowerRefinedSourceLiteralLevelContext K V)
    (table : FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (hit : markedTowerNamespaceFind markedTowerRefinedShapeFFLevelSelect (size,mu,chi,present) cache.1.dictionary=some table) :
    markedTowerRefinedSourceLiteralLevelFuel fuel size mu chi present cache=(table,cache) := by
  cases fuel <;> simp only [markedTowerRefinedSourceLiteralLevelFuel,hit,Option.getD_some]

theorem marked_tower_refined_source_literal_assembly_ENTIRE_level_stored
    {K V : Type} (size mu chi : Nat) (present : Bool) (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) :
    let run := markedTowerRefinedSourceLiteralLevelSource size mu chi present cache
    markedTowerNamespaceFind markedTowerRefinedShapeFFLevelSelect (size,mu,chi,present) run.2.1.dictionary=some run.1 := by
  cases hit : markedTowerNamespaceFind markedTowerRefinedShapeFFLevelSelect (size,mu,chi,present) cache.1.dictionary with
  | some table => simp only [markedTowerRefinedSourceLiteralLevelSource,markedTowerRefinedSourceLiteralLevelFuel,hit]
  | none =>
    simp only [markedTowerRefinedSourceLiteralLevelSource,markedTowerRefinedSourceLiteralLevelFuel,hit]
    let run := markedTowerRefinedCachedMiss
      (markedTowerRefinedSourceLiteralMappedCached (markedTowerRefinedSourceLiteralLevelFuel size))
      markedTowerRefinedSourceLiteralLevelAssemblyCached size mu chi present cache
    have assigned := marked_tower_refined_shape_cache_ENTIRE_level_assignment (size,mu,chi,present) run.1 run.2.1
    have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedShapeFFLevelSelect (size,mu,chi,present)
      (markedTowerRefinedShapeFFStoreLevel (size,mu,chi,present) run.1 run.2.1).dictionary
    exact lookup.trans ((congrArg (fun state : MarkedTowerRefinedLevelCache => markedTowerSourceMemoFind (size,mu,chi,present) state.dlevelG)
      assigned.1).trans (marked_tower_source_memo_ENTIRE_stored_find _ _ _))

theorem marked_tower_refined_source_literal_assembly_ENTIRE_level_repeat
    {K V : Type} (size mu chi : Nat) (present : Bool) (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) :
    let run := markedTowerRefinedSourceLiteralLevelSource size mu chi present cache
    markedTowerRefinedSourceLiteralLevelSource size mu chi present run.2=(run.1,run.2) :=
  marked_tower_refined_source_literal_assembly_ENTIRE_level_fuel_hit (size+1) size mu chi present _ _
    (marked_tower_refined_source_literal_assembly_ENTIRE_level_stored size mu chi present cache)

end ReducibleFlow.Formal

-- FR620: actual literal-source M/signed-R and full-context physical consumers, R0 dual-key stores and seven-helper/TT invariants.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Positive level recursion retains the independent signed-boundary
population via the exact same foreign FF view. -/
theorem marked_tower_refined_source_literal_orbit_ENTIRE_signed_FF_retention
    {K V : Type} (before after : MarkedTowerRefinedSourceRawSignedFFContext K V)
    (valid : MarkedTowerRefinedSourceLiteralSignedFFModels before)
    (models : MarkedTowerRefinedSourceLiteralFFModels after)
    (foreign : markedTowerRefinedShapeFFForeignView after=markedTowerRefinedShapeFFForeignView before) :
    MarkedTowerRefinedSourceLiteralSignedFFModels after := by
  refine ⟨models,?_⟩
  rw [marked_tower_refined_source_raw_signed_ENTIRE_negative_projection]
  change MarkedTowerSourceMemoModels _
    ((markedTowerRefinedShapeFFForeignView after).filterMap markedTowerRefinedSourceRawSignedInvalidRead)
  rw [foreign]
  change MarkedTowerSourceMemoModels _
    ((markedTowerNamespaceView markedTowerRefinedShapeFFForeignSelect before.dictionary).filterMap
      markedTowerRefinedSourceRawSignedInvalidRead)
  rw [←marked_tower_refined_source_raw_signed_ENTIRE_negative_projection]
  exact valid.2

/-- Actual independent M/R LRUs, the signed R0 convention and literal
source FF dependency models. All are derived from genuine cold execution. -/
def MarkedTowerRefinedSourceLiteralOrbitModels {K V : Type}
    (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V) : Prop :=
  MarkedTowerSourceMemoModels MarkedTowerRefinedMOrbitTableCorrect cache.dM ∧
    MarkedTowerSourceMemoModels MarkedTowerRefinedSourceRawSignedRCorrect cache.dR ∧
      MarkedTowerRefinedSourceLiteralSignedFFModels cache.ff

noncomputable def markedTowerRefinedSourceLiteralMOrbitCached {K V : Type} (m j sig : Nat)
    (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V) (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    FiniteWeightedTable MarkedTowerRefinedMOrbitKey×
      (MarkedTowerRefinedSourceRawSignedOrbitContext K V×MarkedTowerRefinedSourceLiteralGlobalStock) :=
  match markedTowerSourceMemoFind (m,j,sig) cache.dM with
  | some table => (table,(cache,stock))
  | none =>
    let run := markedTowerRefinedSourceLiteralLevelSource m sig j true (cache.ff,stock)
    let table := markedTowerRefinedOrbitAggregate markedTowerRefinedMOrbitKey run.1
    (table,({cache with ff:=run.2.1,dM:=markedTowerSourceMemoStore (m,j,sig) table cache.dM},run.2.2))

/-- True signed m-1, including the actual R0 and negative FF key stores;
no runtime filtering or truncation is used to match a native model. -/
noncomputable def markedTowerRefinedSourceLiteralROrbitCached {K V : Type} (m j sig : Nat)
    (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V) (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    FiniteWeightedTable MarkedTowerRefinedROrbitKey×
      (MarkedTowerRefinedSourceRawSignedOrbitContext K V×MarkedTowerRefinedSourceLiteralGlobalStock) :=
  match markedTowerSourceMemoFind (m,j,sig) cache.dR with
  | some table => (table,(cache,stock))
  | none =>
    let run := markedTowerRefinedSourceLiteralSignedLevelSource ((m:Int)-1,(sig:Int),(j:Int),false) (cache.ff,stock)
    let table := markedTowerRefinedOrbitAggregate markedTowerRefinedROrbitKey run.1
    (table,({cache with ff:=run.2.1,dR:=markedTowerSourceMemoStore (m,j,sig) table cache.dR},run.2.2))

theorem marked_tower_refined_source_literal_orbit_ENTIRE_M_execution
    {K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (valid : MarkedTowerRefinedSourceLiteralOrbitModels cache) :
    let run := markedTowerRefinedSourceLiteralMOrbitCached m j sig cache stock
    MarkedTowerRefinedMOrbitTableCorrect (m,j,sig) run.1 ∧
      MarkedTowerRefinedSourceLiteralOrbitModels run.2.1 ∧ run.2.1.dR=cache.dR := by
  cases found : markedTowerSourceMemoFind (m,j,sig) cache.dM with
  | some table =>
    have hit := marked_tower_source_memo_ENTIRE_find _ _ _ valid.1 table found
    simp only [markedTowerRefinedSourceLiteralMOrbitCached,found]
    exact ⟨hit,valid,trivial⟩
  | none =>
    have run := marked_tower_refined_source_literal_assembly_ENTIRE_level_dictionary m sig j true (cache.ff,stock) valid.2.2.1
    have correct := marked_tower_refined_orbit_aggregate_ENTIRE_permutation markedTowerRefinedMOrbitKey _ _ run.1
    simp only [markedTowerRefinedSourceLiteralMOrbitCached,found]
    refine ⟨correct,⟨marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.1 correct,valid.2.1,?_⟩,trivial⟩
    exact marked_tower_refined_source_literal_orbit_ENTIRE_signed_FF_retention _ _ valid.2.2 run.2.1 run.2.2

theorem marked_tower_refined_source_literal_orbit_ENTIRE_R_execution
    {K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (valid : MarkedTowerRefinedSourceLiteralOrbitModels cache) :
    let run := markedTowerRefinedSourceLiteralROrbitCached m j sig cache stock
    MarkedTowerRefinedSourceRawSignedRCorrect (m,j,sig) run.1 ∧
      MarkedTowerRefinedSourceLiteralOrbitModels run.2.1 ∧ run.2.1.dM=cache.dM := by
  cases found : markedTowerSourceMemoFind (m,j,sig) cache.dR with
  | some table =>
    have hit := marked_tower_source_memo_ENTIRE_find _ _ _ valid.2.1 table found
    simp only [markedTowerRefinedSourceLiteralROrbitCached,found]
    exact ⟨hit,valid,trivial⟩
  | none =>
    let run := markedTowerRefinedSourceLiteralSignedLevelSource ((m:Int)-1,(sig:Int),(j:Int),false) (cache.ff,stock)
    have level := marked_tower_refined_source_literal_assembly_ENTIRE_signed_level
      ((m:Int)-1,(sig:Int),(j:Int),false) (cache.ff,stock) valid.2.2
    have correct : MarkedTowerRefinedSourceRawSignedRCorrect (m,j,sig)
        (markedTowerRefinedOrbitAggregate markedTowerRefinedROrbitKey run.1) := by
      unfold MarkedTowerRefinedSourceRawSignedRCorrect
      dsimp only
      by_cases zero : m=0
      · rw [ite_eq_left zero]
        have negative : ¬MarkedTowerRefinedSourceRawSignedNonnegative ((m:Int)-1,(sig:Int),(j:Int),false) := by
          rw [zero]
          unfold MarkedTowerRefinedSourceRawSignedNonnegative
          dsimp only
          omega
        have empty := level.1
        unfold MarkedTowerRefinedSourceRawSignedLevelCorrect at empty
        rw [ite_eq_right negative] at empty
        change run.1=[] at empty
        rw [empty]
        rfl
      · rw [ite_eq_right zero]
        have nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative ((m:Int)-1,(sig:Int),(j:Int),false) := by
          unfold MarkedTowerRefinedSourceRawSignedNonnegative
          dsimp only
          omega
        have source := level.1
        unfold MarkedTowerRefinedSourceRawSignedLevelCorrect at source
        rw [ite_eq_left nonnegative] at source
        have size : ((m:Int)-1).toNat=m-1 := by omega
        simp only [Int.toNat_natCast] at source
        rw [size] at source
        exact marked_tower_refined_orbit_aggregate_ENTIRE_permutation markedTowerRefinedROrbitKey _ _ source
    simp only [markedTowerRefinedSourceLiteralROrbitCached,found]
    exact ⟨correct,⟨valid.1,marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.2.1 correct,level.2⟩,trivial⟩

theorem marked_tower_refined_source_literal_orbit_ENTIRE_R0
    {K V : Type} (j sig : Nat) (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (valid : MarkedTowerRefinedSourceLiteralOrbitModels cache) :
    (markedTowerRefinedSourceLiteralROrbitCached 0 j sig cache stock).1=[] := by
  have run := (marked_tower_refined_source_literal_orbit_ENTIRE_R_execution 0 j sig cache stock valid).1
  simpa only [MarkedTowerRefinedSourceRawSignedRCorrect,ite_true] using run

theorem marked_tower_refined_source_literal_orbit_ENTIRE_cold_models (K V : Type) :
    MarkedTowerRefinedSourceLiteralOrbitModels
      (markedTowerRefinedShapeFFOrbitColdContext (Sum MarkedTowerRefinedSourceRawSignedInvalidKey K)
        (Sum (FiniteWeightedTable MarkedTowerRefinedLevelRawKey) V)) :=
  ⟨marked_tower_source_memo_ENTIRE_empty _,marked_tower_source_memo_ENTIRE_empty _,
    marked_tower_refined_source_literal_assembly_ENTIRE_cold_signed_models K V⟩

universe literalOrbitU

/-- ALL physical original M graphs and complete degree/child-word
consumers are counted by the SAME literal-source orbit execution. -/
theorem marked_tower_refined_source_literal_orbit_ENTIRE_M_original_physical_consumer
    {C : Type literalOrbitU} {K V : Type} {header returned : C} (vertices : FiniteListing C) {marks children : C → Prop}
    (colors : LevelSlotColorSpec header marks children (some returned)) (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (valid : MarkedTowerRefinedSourceLiteralOrbitModels cache)
    (observe : MarkedTowerRefinedMOrbitKey → Int) :
    let run := markedTowerRefinedSourceLiteralMOrbitCached (vertices.elements.length-1)
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache stock
    weightedTableObservation run.1 observe=
      ((levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) (some returned)).elements.map
        (fun graph => observe (markedTowerOriginalRefinedMOrbitKey vertices marks children graph))).sum ∧
      MarkedTowerRefinedSourceLiteralOrbitModels run.2.1 ∧ run.2.1.dR=cache.dR := by
  have source := marked_tower_refined_source_literal_orbit_ENTIRE_M_execution (vertices.elements.length-1)
    (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache stock valid
  refine ⟨?_,source.2⟩
  rw [marked_tower_source_table_ENTIRE_permutation_observation _ _ source.1 observe]
  rw [markedTowerRefinedMOrbitValue,marked_tower_refined_orbit_aggregate_ENTIRE_observation]
  change weightedTableObservation (markedTowerRefinedPrunedColdValue (vertices.elements.length-1)
    (selectionSize vertices.elements marks) (selectionSize vertices.elements children) (some returned).isSome)
    (fun key => observe (markedTowerRefinedMOrbitKey key))=_
  rw [marked_tower_refined_cold_ENTIRE_physical_observation vertices colors]
  exact congrArg List.sum (List.map_congr_left (fun graph _ =>
    congrArg observe (marked_tower_original_refined_M_ENTIRE_physical_coordinate vertices marks children graph)))

/-- Full original R graph census uses physical nonempty vertex stocks.
The separate m=0 source convention is proved above and retained in cache. -/
theorem marked_tower_refined_source_literal_orbit_ENTIRE_R_original_physical_consumer
    {C : Type literalOrbitU} {K V : Type} {header : C} (vertices : FiniteListing C) {marks children : C → Prop}
    (colors : LevelSlotColorSpec header marks children none) (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (valid : MarkedTowerRefinedSourceLiteralOrbitModels cache)
    (observe : MarkedTowerRefinedROrbitKey → Int) :
    let run := markedTowerRefinedSourceLiteralROrbitCached vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache stock
    weightedTableObservation run.1 observe=
      ((levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) none).elements.map
        (fun graph => observe (markedTowerOriginalRefinedROrbitKey vertices marks children graph))).sum ∧
      MarkedTowerRefinedSourceLiteralOrbitModels run.2.1 ∧ run.2.1.dM=cache.dM := by
  have source := marked_tower_refined_source_literal_orbit_ENTIRE_R_execution vertices.elements.length
    (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache stock valid
  refine ⟨?_,source.2⟩
  have correct := source.1
  have nonzero : vertices.elements.length≠0 := by have positive := finite_listing_positive vertices header; omega
  simp only [MarkedTowerRefinedSourceRawSignedRCorrect,ite_eq_right nonzero] at correct
  rw [marked_tower_source_table_ENTIRE_permutation_observation _ _ correct observe]
  rw [markedTowerRefinedROrbitValue,marked_tower_refined_orbit_aggregate_ENTIRE_observation]
  change weightedTableObservation (markedTowerRefinedPrunedColdValue (vertices.elements.length-1)
    (selectionSize vertices.elements marks) (selectionSize vertices.elements children) (none : Option C).isSome)
    (fun key => observe (markedTowerRefinedROrbitKey key))=_
  rw [marked_tower_refined_cold_ENTIRE_physical_observation vertices colors]
  exact congrArg List.sum (List.map_congr_left (fun graph _ =>
    congrArg observe (marked_tower_original_refined_R_ENTIRE_physical_coordinate vertices marks children graph)))

/-- This projection is used ONLY in the logical native invariant. Actual
R arrays, including their zero rows, remain unchanged in every runtime. -/
theorem marked_tower_refined_source_literal_orbit_ENTIRE_positive_R_models
    (rows : List (MarkedTowerRefinedOrbitQueryKey×FiniteWeightedTable MarkedTowerRefinedROrbitKey))
    (valid : MarkedTowerSourceMemoModels MarkedTowerRefinedSourceRawSignedRCorrect rows) :
    MarkedTowerSourceMemoModels MarkedTowerRefinedROrbitTableCorrect (markedTowerRefinedSourceRawPositiveRRows rows) := by
  refine ⟨valid.1.sublist (List.filter_sublist.map Prod.fst),?_⟩
  intro row member
  have nonzero : row.1.1≠0 := of_decide_eq_true (List.mem_filter.mp member).2
  have correct := valid.2 row (List.mem_filter.mp member).1
  unfold MarkedTowerRefinedSourceRawSignedRCorrect at correct
  rw [ite_eq_right nonzero] at correct
  exact correct

theorem marked_tower_refined_source_literal_orbit_ENTIRE_positive_core_models
    {K V : Type} (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V)
    (valid : MarkedTowerRefinedSourceLiteralOrbitModels cache) :
    MarkedTowerRefinedOrbitCacheModels
      (markedTowerRefinedShapeFFOrbitView {cache with dR:=markedTowerRefinedSourceRawPositiveRRows cache.dR}) :=
  ⟨valid.1,marked_tower_refined_source_literal_orbit_ENTIRE_positive_R_models _ valid.2.1,valid.2.2.1.1.1⟩

/-- Full actual source state: all independent FF/TT/helper count models,
the complete signed R array and literal-source group/DP representations.
The positive projection is logical; no source execution filters rows. -/
def MarkedTowerRefinedSourceLiteralFullModels {F G K V : Type}
    (cache : MarkedTowerRefinedSourceRawSignedFullContext F G K V) : Prop :=
  MarkedTowerRefinedShapeFullModels (markedTowerRefinedSourceRawWarmView cache) ∧
    MarkedTowerRefinedSourceLiteralOrbitModels cache.orbits

noncomputable def markedTowerRefinedSourceLiteralFullMQuery {F G K V : Type} (m j sig : Nat)
    (cache : MarkedTowerRefinedSourceRawSignedFullContext F G K V) (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :=
  let run := markedTowerRefinedSourceLiteralMOrbitCached m j sig cache.orbits stock
  (run.1,({cache with orbits:=run.2.1},run.2.2))

noncomputable def markedTowerRefinedSourceLiteralFullRQuery {F G K V : Type} (m j sig : Nat)
    (cache : MarkedTowerRefinedSourceRawSignedFullContext F G K V) (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :=
  let run := markedTowerRefinedSourceLiteralROrbitCached m j sig cache.orbits stock
  (run.1,({cache with orbits:=run.2.1},run.2.2))

/-- Actual M through all recursive source shape/level/helper calls keeps
the SAME full TT array and independent actual R population. -/
theorem marked_tower_refined_source_literal_orbit_ENTIRE_full_M_execution
    {F G K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedSourceRawSignedFullContext F G K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (valid : MarkedTowerRefinedSourceLiteralFullModels cache) :
    let run := markedTowerRefinedSourceLiteralFullMQuery m j sig cache stock
    MarkedTowerRefinedMOrbitTableCorrect (m,j,sig) run.1 ∧
      MarkedTowerRefinedSourceLiteralFullModels run.2.1 ∧ run.2.1.tt=cache.tt ∧ run.2.1.orbits.dR=cache.orbits.dR := by
  have run := marked_tower_refined_source_literal_orbit_ENTIRE_M_execution m j sig cache.orbits stock valid.2
  refine ⟨run.1,⟨?_,run.2.1⟩,rfl,run.2.2⟩
  exact ⟨⟨marked_tower_refined_source_literal_orbit_ENTIRE_positive_core_models _ run.2.1,
    valid.1.runtime.lift,valid.1.runtime.w,valid.1.runtime.options,valid.1.runtime.children⟩,
    valid.1.closed,valid.1.disk,run.2.1.2.2.1.1.2⟩

/-- Actual signed R, including R0, preserves the whole full-context
invariant and SAME TT/M arrays while threading the seven helper stocks. -/
theorem marked_tower_refined_source_literal_orbit_ENTIRE_full_R_execution
    {F G K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedSourceRawSignedFullContext F G K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (valid : MarkedTowerRefinedSourceLiteralFullModels cache) :
    let run := markedTowerRefinedSourceLiteralFullRQuery m j sig cache stock
    MarkedTowerRefinedSourceRawSignedRCorrect (m,j,sig) run.1 ∧
      MarkedTowerRefinedSourceLiteralFullModels run.2.1 ∧ run.2.1.tt=cache.tt ∧ run.2.1.orbits.dM=cache.orbits.dM := by
  have run := marked_tower_refined_source_literal_orbit_ENTIRE_R_execution m j sig cache.orbits stock valid.2
  refine ⟨run.1,⟨?_,run.2.1⟩,rfl,run.2.2⟩
  exact ⟨⟨marked_tower_refined_source_literal_orbit_ENTIRE_positive_core_models _ run.2.1,
    valid.1.runtime.lift,valid.1.runtime.w,valid.1.runtime.options,valid.1.runtime.children⟩,
    valid.1.closed,valid.1.disk,run.2.1.2.2.1.1.2⟩

theorem marked_tower_refined_source_literal_orbit_ENTIRE_full_cold_models (F G K V : Type) :
    MarkedTowerRefinedSourceLiteralFullModels
      (markedTowerRefinedShapeFullColdContext (Sum MarkedTowerRefinedSourceRawSignedInvalidKey F)
        (Sum (FiniteWeightedTable MarkedTowerRefinedLevelRawKey) G) K V) :=
  ⟨marked_tower_refined_shape_full_ENTIRE_cold_models _ _ K V,
    marked_tower_refined_source_literal_orbit_ENTIRE_cold_models F G⟩

/-- ENTIRE physical M consumer in the SAME actual full-context source
run, from recursive tuple-shaped DP through levels and orbit aggregation. -/
theorem marked_tower_refined_source_literal_orbit_ENTIRE_full_M_original_physical_consumer
    {C : Type literalOrbitU} {F G K V : Type} {header returned : C} (vertices : FiniteListing C)
    {marks children : C → Prop} (colors : LevelSlotColorSpec header marks children (some returned))
    (cache : MarkedTowerRefinedSourceRawSignedFullContext F G K V) (stock : MarkedTowerRefinedSourceLiteralGlobalStock)
    (valid : MarkedTowerRefinedSourceLiteralFullModels cache) (observe : MarkedTowerRefinedMOrbitKey → Int) :
    let run := markedTowerRefinedSourceLiteralFullMQuery (vertices.elements.length-1)
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache stock
    weightedTableObservation run.1 observe=
      ((levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) (some returned)).elements.map
        (fun graph => observe (markedTowerOriginalRefinedMOrbitKey vertices marks children graph))).sum ∧
      MarkedTowerRefinedSourceLiteralFullModels run.2.1 ∧ run.2.1.tt=cache.tt ∧ run.2.1.orbits.dR=cache.orbits.dR := by
  have counted := marked_tower_refined_source_literal_orbit_ENTIRE_M_original_physical_consumer vertices colors
    cache.orbits stock valid.2 observe
  have run := marked_tower_refined_source_literal_orbit_ENTIRE_full_M_execution (vertices.elements.length-1)
    (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache stock valid
  exact ⟨counted.1,run.2⟩

theorem marked_tower_refined_source_literal_orbit_ENTIRE_full_R_original_physical_consumer
    {C : Type literalOrbitU} {F G K V : Type} {header : C} (vertices : FiniteListing C)
    {marks children : C → Prop} (colors : LevelSlotColorSpec header marks children none)
    (cache : MarkedTowerRefinedSourceRawSignedFullContext F G K V) (stock : MarkedTowerRefinedSourceLiteralGlobalStock)
    (valid : MarkedTowerRefinedSourceLiteralFullModels cache) (observe : MarkedTowerRefinedROrbitKey → Int) :
    let run := markedTowerRefinedSourceLiteralFullRQuery vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache stock
    weightedTableObservation run.1 observe=
      ((levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) none).elements.map
        (fun graph => observe (markedTowerOriginalRefinedROrbitKey vertices marks children graph))).sum ∧
      MarkedTowerRefinedSourceLiteralFullModels run.2.1 ∧ run.2.1.tt=cache.tt ∧ run.2.1.orbits.dM=cache.orbits.dM := by
  have counted := marked_tower_refined_source_literal_orbit_ENTIRE_R_original_physical_consumer vertices colors
    cache.orbits stock valid.2 observe
  have run := marked_tower_refined_source_literal_orbit_ENTIRE_full_R_execution vertices.elements.length
    (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache stock valid
  exact ⟨counted.1,run.2⟩

/-- A genuine R0 MISS stores BOTH original keys, not just the scalar
empty value, and leaves every one of the seven helper LRUs untouched. -/
theorem marked_tower_refined_source_literal_orbit_ENTIRE_R0_miss_both_keys
    {K V : Type} (j sig : Nat) (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (valid : MarkedTowerRefinedSourceLiteralOrbitModels cache)
    (absent : markedTowerSourceMemoFind (0,j,sig) cache.dR=none) :
    let run := markedTowerRefinedSourceLiteralROrbitCached 0 j sig cache stock
    run.1=[] ∧ markedTowerSourceMemoFind (0,j,sig) run.2.1.dR=some [] ∧
      markedTowerRefinedSourceRawSignedLevelFind (-1,(sig:Int),(j:Int),false) run.2.1.ff=some [] ∧ run.2.2=stock := by
  have negative : ¬MarkedTowerRefinedSourceRawSignedNonnegative (-1,(sig:Int),(j:Int),false) := by
    unfold MarkedTowerRefinedSourceRawSignedNonnegative
    dsimp only
    omega
  have invalid := marked_tower_refined_source_literal_assembly_ENTIRE_invalid_cached
    ⟨(-1,(sig:Int),(j:Int),false),negative⟩ cache.ff valid.2.2
  have stored := marked_tower_refined_source_raw_signed_ENTIRE_invalid_stored
    ⟨(-1,(sig:Int),(j:Int),false),negative⟩ cache.ff
  dsimp only at invalid stored
  rw [invalid.1] at stored
  have zeroLevel : ((0:Nat):Int)-1=(-1:Int) := by decide
  simp only [markedTowerRefinedSourceLiteralROrbitCached,absent,
    markedTowerRefinedSourceLiteralSignedLevelSource,zeroLevel,dite_eq_right negative]
  rw [invalid.1]
  refine ⟨rfl,?_,?_,trivial⟩
  · exact marked_tower_source_memo_ENTIRE_stored_find _ _ _
  · unfold markedTowerRefinedSourceRawSignedLevelFind
    rw [dite_eq_right negative]
    exact stored

/-- Orbit hits return the actual array and preserve the entire input
context and seven global helper stocks, with no level evaluation. -/
theorem marked_tower_refined_source_literal_orbit_ENTIRE_M_hit
    {K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (table : FiniteWeightedTable MarkedTowerRefinedMOrbitKey)
    (hit : markedTowerSourceMemoFind (m,j,sig) cache.dM=some table) :
    markedTowerRefinedSourceLiteralMOrbitCached m j sig cache stock=(table,(cache,stock)) := by
  rw [markedTowerRefinedSourceLiteralMOrbitCached,hit]

theorem marked_tower_refined_source_literal_orbit_ENTIRE_R_hit
    {K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (table : FiniteWeightedTable MarkedTowerRefinedROrbitKey)
    (hit : markedTowerSourceMemoFind (m,j,sig) cache.dR=some table) :
    markedTowerRefinedSourceLiteralROrbitCached m j sig cache stock=(table,(cache,stock)) := by
  rw [markedTowerRefinedSourceLiteralROrbitCached,hit]

theorem marked_tower_refined_source_literal_orbit_ENTIRE_M_stored
    {K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    let run := markedTowerRefinedSourceLiteralMOrbitCached m j sig cache stock
    markedTowerSourceMemoFind (m,j,sig) run.2.1.dM=some run.1 := by
  cases hit : markedTowerSourceMemoFind (m,j,sig) cache.dM with
  | some table => simp only [markedTowerRefinedSourceLiteralMOrbitCached,hit]
  | none =>
    simp only [markedTowerRefinedSourceLiteralMOrbitCached,hit]
    exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_refined_source_literal_orbit_ENTIRE_R_stored
    {K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    let run := markedTowerRefinedSourceLiteralROrbitCached m j sig cache stock
    markedTowerSourceMemoFind (m,j,sig) run.2.1.dR=some run.1 := by
  cases hit : markedTowerSourceMemoFind (m,j,sig) cache.dR with
  | some table => simp only [markedTowerRefinedSourceLiteralROrbitCached,hit]
  | none =>
    simp only [markedTowerRefinedSourceLiteralROrbitCached,hit]
    exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_refined_source_literal_orbit_ENTIRE_M_repeat
    {K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    let run := markedTowerRefinedSourceLiteralMOrbitCached m j sig cache stock
    markedTowerRefinedSourceLiteralMOrbitCached m j sig run.2.1 run.2.2=(run.1,run.2) :=
  marked_tower_refined_source_literal_orbit_ENTIRE_M_hit m j sig _ _ _
    (marked_tower_refined_source_literal_orbit_ENTIRE_M_stored m j sig cache stock)

theorem marked_tower_refined_source_literal_orbit_ENTIRE_R_repeat
    {K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedSourceRawSignedOrbitContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    let run := markedTowerRefinedSourceLiteralROrbitCached m j sig cache stock
    markedTowerRefinedSourceLiteralROrbitCached m j sig run.2.1 run.2.2=(run.1,run.2) :=
  marked_tower_refined_source_literal_orbit_ENTIRE_R_hit m j sig _ _ _
    (marked_tower_refined_source_literal_orbit_ENTIRE_R_stored m j sig cache stock)

end ReducibleFlow.Formal

-- FR621: entire actual literal-source W with inherited FF/TT and seven-helper state, original graph fibers, M-only R-cache independence and cache laws.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual full FF/TT context extended with all seven global helper
LRUs. Inherited field updates retain helper state; actual M/R calls update
both parent state and helper stock explicitly. -/
structure MarkedTowerRefinedSourceLiteralCallerContext (F G K V : Type)
    extends toCache : MarkedTowerRefinedSourceRawSignedFullContext F G K V where
  helpers : MarkedTowerRefinedSourceLiteralGlobalStock

abbrev MarkedTowerRefinedSourceLiteralCallerWQuery (F G K V : Type) := Nat → Nat → Bool → Nat →
  MarkedTowerRefinedSourceLiteralCallerContext F G K V →
    FiniteWeightedTable MarkedTowerRefinedSourceSignature×MarkedTowerRefinedSourceLiteralCallerContext F G K V

def MarkedTowerRefinedSourceLiteralCallerModels {F G K V : Type}
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) : Prop :=
  MarkedTowerRefinedSourceLiteralFullModels cache.toCache

-- Explicit qualified declarations keep every command in the sole allowed namespace.
theorem MarkedTowerRefinedSourceLiteralCallerModels.runtime {F G K V : Type}
    {cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V}
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    MarkedTowerRefinedRuntimeCacheModels (markedTowerRefinedDegreeRuntimeView
      (markedTowerRefinedShapeFullView (markedTowerRefinedSourceRawWarmView cache.toCache))) := valid.1.runtime

theorem MarkedTowerRefinedSourceLiteralCallerModels.closed {F G K V : Type}
    {cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V}
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    MarkedTowerSourceMemoModels MarkedTowerRefinedPublicDegreeTableCorrect
      (markedTowerNamespaceView markedTowerRefinedDegreeClosedSelect cache.tt) := valid.1.closed

theorem MarkedTowerRefinedSourceLiteralCallerModels.disk {F G K V : Type}
    {cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V}
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    ∀ disk,markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect () cache.tt=some disk →
      MarkedTowerSourceMemoModels MarkedTowerRefinedPublicDegreeTableCorrect disk := valid.1.disk

theorem MarkedTowerRefinedSourceLiteralCallerModels.groups {F G K V : Type}
    {cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V}
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    MarkedTowerSourceMemoModels MarkedTowerRefinedShapeGroupsCorrect
      (markedTowerNamespaceView markedTowerRefinedShapeFFGroupsSelect cache.orbits.ff.dictionary) := valid.1.groups

noncomputable def markedTowerRefinedSourceLiteralCallerMQuery {F G K V : Type} (m j sig : Nat)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    FiniteWeightedTable MarkedTowerRefinedMOrbitKey×MarkedTowerRefinedSourceLiteralCallerContext F G K V :=
  let run := markedTowerRefinedSourceLiteralFullMQuery m j sig cache.toCache cache.helpers
  (run.1,{toCache:=run.2.1,helpers:=run.2.2})

theorem marked_tower_refined_source_literal_caller_ENTIRE_M_dictionary
    {F G K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    let run := markedTowerRefinedSourceLiteralCallerMQuery m j sig cache
    MarkedTowerRefinedMOrbitTableCorrect (m,j,sig) run.1 ∧
      MarkedTowerRefinedSourceLiteralCallerModels run.2 ∧ run.2.tt=cache.tt ∧ run.2.orbits.dR=cache.orbits.dR :=
  marked_tower_refined_source_literal_orbit_ENTIRE_full_M_execution m j sig cache.toCache cache.helpers valid

noncomputable def markedTowerRefinedSourceLiteralCallerCold (F G K V : Type) :
    MarkedTowerRefinedSourceLiteralCallerContext F G K V :=
  {toCache:=markedTowerRefinedShapeFullColdContext (Sum MarkedTowerRefinedSourceRawSignedInvalidKey F)
    (Sum (FiniteWeightedTable MarkedTowerRefinedLevelRawKey) G) K V,helpers:=markedTowerRefinedSourceLiteralGlobalCold}

theorem marked_tower_refined_source_literal_caller_ENTIRE_cold_models (F G K V : Type) :
    MarkedTowerRefinedSourceLiteralCallerModels (markedTowerRefinedSourceLiteralCallerCold F G K V) :=
  marked_tower_refined_source_literal_orbit_ENTIRE_full_cold_models F G K V

noncomputable def markedTowerRefinedSourceLiteralWholeStoreW {F G K V : Type} (key : MarkedTowerWCacheKey)
    (table : FiniteWeightedTable MarkedTowerRefinedSourceSignature) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :=
  {cache with tt := (markedTowerNamespaceStore markedTowerRefinedDegreeWSelect
    (fun entry => .wd entry.1 entry.2) key table cache.tt)}

noncomputable def markedTowerRefinedSourceLiteralWholeChildOptionAt {F G K V : Type} (targets depth : Nat) (flag : Bool)
    (entry : MarkedTowerRefinedSourceSignature × Int) (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedSourceLiteralCallerContext F G K V) :=
  let signature := entry.1
  let hp := signature.1.take depth
  let op := signature.2.1.take depth
  let ac := hp.sum+(op.map List.length).sum
  if decide (0<ac)=flag then
    let run := markedTowerRefinedLiftCached targets op
      (signature.1.getD depth 0) hp.sum (signature.2.1.getD depth []) cache.lift
    (weightedTableScale entry.2 (weightedTablePushforward
      (fun lifted => (hp,lifted.1,sortedMassList (signature.2.2++lifted.2)))
      (weightedTableRemoveZeros run.1)),{cache with lift := run.2})
  else ([],cache)

noncomputable def markedTowerRefinedSourceLiteralWholeChildOptions {F G K V : Type}
    (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) (row : MarkedTowerNumericChildRow)
    (depth : Nat) (input : Nat×Bool) (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedSourceLiteralCallerContext F G K V) :=
  let key := (row,depth,input)
  match markedTowerSourceMemoFind key cache.options with
  | some table => (table,cache)
  | none =>
    let sub := query row.1 row.2.1 row.2.2 (depth+1) cache
    let run := markedTowerLevelStateFlatMap (markedTowerRefinedSourceLiteralWholeChildOptionAt input.1 depth input.2) sub.1 sub.2
    let table := weightedTableCoalesce run.1
    (table,{run.2 with options := markedTowerSourceMemoStore key table run.2.options})

noncomputable def markedTowerRefinedSourceLiteralWholeRow {F G K V : Type}
    (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) (depth : Nat) (input : Nat×Bool)
    (state : MarkedTowerRefinedChildrenState) (row : MarkedTowerNumericChildRow)
    (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedChildrenState × (MarkedTowerRefinedSourceLiteralCallerContext F G K V) :=
  if state.2.2.1<row.1-row.2.1 then ([],cache) else
    let run := markedTowerRefinedSourceLiteralWholeChildOptions query row depth input cache
    let labels := markedTowerRefinedChildrenLabelFactor state.2.2.1 state.2.1 row
    (if labels=0 then [] else weightedTableScale (labels : Int)
      (weightedTablePushforward (markedTowerRefinedChildrenAdvance depth row state) run.1),run.2)

noncomputable def markedTowerRefinedSourceLiteralWholeTransition {F G K V : Type}
    (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) (depth : Nat) (input : Nat×Bool)
    (state : MarkedTowerRefinedChildrenState) : (MarkedTowerRefinedSourceLiteralCallerContext F G K V) →
    FiniteWeightedTable MarkedTowerRefinedChildrenState × (MarkedTowerRefinedSourceLiteralCallerContext F G K V) :=
  markedTowerLevelStateFlatMap (fun size =>
    markedTowerLevelStateFlatMap (fun marks =>
      markedTowerLevelStateFlatMap (fun em => markedTowerRefinedSourceLiteralWholeRow query depth input state (size,marks,em))
        boolListing.elements) (List.range' 1 (min state.2.1 size))) (List.range' 2 (state.1-1))

noncomputable def markedTowerRefinedSourceLiteralWholeStatesStep {F G K V : Type}
    (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) (depth : Nat) (input : Nat×Bool)
    (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedChildrenState × (MarkedTowerRefinedSourceLiteralCallerContext F G K V) :=
  let run := markedTowerLevelStateFlatMap (fun entry current =>
    let next := markedTowerRefinedSourceLiteralWholeTransition query depth input entry.1 current
    (weightedTableScale entry.2 next.1,next.2)) states cache
  (weightedTableCoalesce run.1,run.2)

noncomputable def markedTowerRefinedSourceLiteralWholeChildrenDP {F G K V : Type}
    (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) (depth : Nat) : List (Nat×Bool) →
    FiniteWeightedTable MarkedTowerRefinedChildrenState → (MarkedTowerRefinedSourceLiteralCallerContext F G K V) →
    FiniteWeightedTable MarkedTowerRefinedChildrenState × (MarkedTowerRefinedSourceLiteralCallerContext F G K V)
  | [],states,cache => (states,cache)
  | input::inputs,states,cache =>
    let run := markedTowerRefinedSourceLiteralWholeStatesStep query depth input states cache
    markedTowerRefinedSourceLiteralWholeChildrenDP query depth inputs run.1 run.2

noncomputable def markedTowerRefinedSourceLiteralWholeChildren {F G K V : Type}
    (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) (depth : Nat) (inputs : List (Nat×Bool))
    (size proper free : Nat) (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedSourceLiteralCallerContext F G K V) :=
  let key := (size,proper,inputs.length,depth,free,inputs)
  match markedTowerSourceMemoFind key cache.children with
  | some table => (table,cache)
  | none =>
    let run := markedTowerRefinedSourceLiteralWholeChildrenDP query depth inputs
      [((size,proper,free,markedTowerRefinedChildrenZero depth),1)] cache
    let table := markedTowerRefinedChildrenFinal run.1
    (table,{run.2 with children := markedTowerSourceMemoStore key table run.2.children})

noncomputable def markedTowerRefinedSourceLiteralWholeMItem {F G K V : Type}
    (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) (depth size proper free : Nat) (factor : Int)
    (entry : MarkedTowerRefinedMOrbitKey × Int) (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedSourceLiteralCallerContext F G K V) :=
  let run := markedTowerRefinedSourceLiteralWholeChildren query depth entry.1.2.1 size proper free cache
  (weightedTableScale entry.2 (weightedTableScale factor
    (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth entry.1)
      (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own) run.1))),run.2)


variable {F G K V : Type}

def MarkedTowerRefinedSourceLiteralWholeWQueryModels (parent : Nat) (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) : Prop :=
  ∀ size,size<parent → ∀ marks em depth,0<depth → ∀ cache,MarkedTowerRefinedSourceLiteralCallerModels cache →
    (∀ consume,weightedTableObservation (query size marks em depth cache).1 consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume) ∧
    MarkedTowerRefinedSourceLiteralCallerModels (query size marks em depth cache).2


theorem marked_tower_refined_source_literal_whole_child_option_ENTIRE_lift_cache
    (targets depth : Nat) (flag : Bool) (entry : MarkedTowerRefinedSourceSignature × Int)
    (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedSourceLiteralWholeChildOptionAt targets depth flag entry cache).1 consume=
      entry.2*weightedTableObservation (markedTowerRefinedChildOptionAt targets depth flag entry.1) consume ∧
    MarkedTowerRefinedSourceLiteralCallerModels (markedTowerRefinedSourceLiteralWholeChildOptionAt targets depth flag entry cache).2 := by
  unfold markedTowerRefinedSourceLiteralWholeChildOptionAt markedTowerRefinedChildOptionAt
  dsimp only
  split
  · have lifted := marked_tower_refined_lift_cached_ENTIRE_payload targets (entry.1.2.1.take depth)
      (entry.1.1.getD depth 0) (entry.1.1.take depth).sum (entry.1.2.1.getD depth []) cache.lift valid.runtime.lift
    exact ⟨by rw [weighted_table_scale_observation,lifted.1],
      ⟨⟨⟨valid.runtime.orbits,lifted.2,valid.runtime.w,valid.runtime.options,valid.runtime.children⟩,valid.closed,valid.disk,valid.groups⟩,valid.2⟩⟩
  · exact ⟨(Int.mul_zero _).symm,valid⟩


theorem marked_tower_refined_source_literal_whole_child_options_ENTIRE_execution
    (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedSourceLiteralWholeWQueryModels parent query)
    (row : MarkedTowerNumericChildRow) (smaller : row.1<parent) (depth : Nat) (input : Nat×Bool)
    (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedSourceLiteralWholeChildOptions query row depth input cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedChildrenRowOptions markedTowerNumericMixedEntryHierarchyGraphW depth row input) consume) ∧
    MarkedTowerRefinedSourceLiteralCallerModels (markedTowerRefinedSourceLiteralWholeChildOptions query row depth input cache).2 := by
  cases found : markedTowerSourceMemoFind (row,depth,input) cache.options with
  | some table =>
    simp only [markedTowerRefinedSourceLiteralWholeChildOptions,found]
    exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ valid.runtime.options table found,valid⟩
  | none =>
    let sub := query row.1 row.2.1 row.2.2 (depth+1) cache
    let run := markedTowerLevelStateFlatMap (markedTowerRefinedSourceLiteralWholeChildOptionAt input.1 depth input.2) sub.1 sub.2
    have called := callback row.1 smaller row.2.1 row.2.2 (depth+1) (by omega) cache valid
    have executed : ∀ consume,weightedTableObservation run.1 consume=
        weightedTableObservation
          (markedTowerRefinedChildrenRowOptions markedTowerNumericMixedEntryHierarchyGraphW depth row input) consume ∧
        MarkedTowerRefinedSourceLiteralCallerModels run.2 := by
      intro consume
      have loop := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedSourceLiteralCallerModels
        (markedTowerRefinedSourceLiteralWholeChildOptionAt input.1 depth input.2)
        (fun entry => weightedTableScale entry.2 (markedTowerRefinedChildOptionAt input.1 depth input.2 entry.1))
        consume sub.1 (fun entry _ current models =>
          (marked_tower_refined_source_literal_whole_child_option_ENTIRE_lift_cache input.1 depth input.2 entry current models consume).imp
            (fun h => h.trans (weighted_table_scale_observation _ _ _).symm) id) sub.2 called.2
      refine ⟨loop.1.trans ?_,loop.2⟩
      change weightedTableObservation
        (weightedTableBind sub.1 (markedTowerRefinedChildOptionAt input.1 depth input.2)) consume=_
      rw [weighted_table_bind_observation,called.1]
      exact (marked_tower_refined_child_options_ENTIRE_consumer input.1 depth input.2 _ consume).symm
    have tableCorrect : MarkedTowerRefinedChildOptionsRuntimeTableCorrect (row,depth,input)
        (weightedTableCoalesce run.1) := by
      intro consume
      rw [weighted_table_coalesce_observation]
      exact (executed consume).1
    have last := (executed (fun _ => 0)).2
    simp only [markedTowerRefinedSourceLiteralWholeChildOptions,found]
    exact ⟨tableCorrect,⟨⟨⟨last.runtime.orbits,last.runtime.lift,last.runtime.w,
      marked_tower_source_memo_ENTIRE_store _ _ _ _ last.runtime.options tableCorrect,last.runtime.children⟩,last.closed,last.disk,last.groups⟩,last.2⟩⟩


theorem marked_tower_refined_source_literal_whole_row_ENTIRE_execution
    (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedSourceLiteralWholeWQueryModels parent query)
    (depth : Nat) (input : Nat×Bool) (state : MarkedTowerRefinedChildrenState)
    (row : MarkedTowerNumericChildRow) (smaller : row.1<parent)
    (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedSourceLiteralWholeRow query depth input state row cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedChildrenRowTransition markedTowerNumericMixedEntryHierarchyGraphW depth input state row) consume) ∧
    MarkedTowerRefinedSourceLiteralCallerModels (markedTowerRefinedSourceLiteralWholeRow query depth input state row cache).2 := by
  unfold markedTowerRefinedSourceLiteralWholeRow markedTowerRefinedChildrenRowTransition
  split
  · exact ⟨fun _ => rfl,valid⟩
  · have run := marked_tower_refined_source_literal_whole_child_options_ENTIRE_execution
      query parent callback row smaller depth input cache valid
    refine ⟨?_,run.2⟩
    intro consume
    dsimp only
    split
    · rfl
    · rw [weighted_table_scale_observation,weighted_table_scale_observation,
        weighted_table_pushforward_observation,weighted_table_pushforward_observation,run.1]


theorem marked_tower_refined_source_literal_whole_row_ENTIRE_remaining_bound
    (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) (depth : Nat) (input : Nat×Bool)
    (state : MarkedTowerRefinedChildrenState) (row : MarkedTowerNumericChildRow)
    (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) :
    WeightedTableKeyProperty (fun next : MarkedTowerRefinedChildrenState => next.1≤state.1)
      (markedTowerRefinedSourceLiteralWholeRow query depth input state row cache).1 := by
  unfold markedTowerRefinedSourceLiteralWholeRow
  split
  · intro entry member; cases member
  · dsimp only
    split
    · intro entry member; cases member
    · intro entry member
      obtain ⟨scaled,inside,rfl⟩ := List.mem_map.mp member
      obtain ⟨original,_,rfl⟩ := List.mem_map.mp inside
      exact Nat.sub_le _ _


theorem marked_tower_refined_source_literal_whole_flatMap_ENTIRE_key_property
    {I Out : Type} (visit : I → (MarkedTowerRefinedSourceLiteralCallerContext F G K V) → FiniteWeightedTable Out × (MarkedTowerRefinedSourceLiteralCallerContext F G K V))
    (indices : List I) (allowed : Out → Prop)
    (correct : ∀ i∈indices,∀ cache,WeightedTableKeyProperty allowed (visit i cache).1)
    (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) :
    WeightedTableKeyProperty allowed (markedTowerLevelStateFlatMap visit indices cache).1 := by
  induction indices generalizing cache with
  | nil => intro entry member; cases member
  | cons i rest ih =>
    intro entry member
    rcases List.mem_append.mp member with first | later
    · exact correct i List.mem_cons_self cache entry first
    · exact ih (fun j included => correct j (List.mem_cons_of_mem _ included)) _ entry later


theorem marked_tower_refined_source_literal_whole_transition_ENTIRE_execution
    (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedSourceLiteralWholeWQueryModels parent query)
    (depth : Nat) (input : Nat×Bool) (state : MarkedTowerRefinedChildrenState) (smaller : state.1<parent)
    (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache)
    (consume : MarkedTowerRefinedChildrenState → Int) :
    weightedTableObservation (markedTowerRefinedSourceLiteralWholeTransition query depth input state cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedChildrenTransition markedTowerNumericMixedEntryHierarchyGraphW depth input state) consume ∧
    MarkedTowerRefinedSourceLiteralCallerModels (markedTowerRefinedSourceLiteralWholeTransition query depth input state cache).2 := by
  unfold markedTowerRefinedSourceLiteralWholeTransition markedTowerRefinedChildrenTransition
  apply marked_tower_refined_state_flatMap_ENTIRE_observation
  intro size member current models
  have small := marked_tower_native_ENTIRE_traversed_child_physical_size_smaller parent state.1 size smaller member
  apply marked_tower_refined_state_flatMap_ENTIRE_observation
  intro marks _ current models
  apply marked_tower_refined_state_flatMap_ENTIRE_observation
  intro em _ current models
  have row := marked_tower_refined_source_literal_whole_row_ENTIRE_execution query parent callback
    depth input state (size,marks,em) small current models
  exact ⟨row.1 consume,row.2⟩
  all_goals assumption


theorem marked_tower_refined_source_literal_whole_transition_ENTIRE_remaining_bound
    (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) (depth : Nat) (input : Nat×Bool)
    (state : MarkedTowerRefinedChildrenState) (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) :
    WeightedTableKeyProperty (fun next : MarkedTowerRefinedChildrenState => next.1≤state.1)
      (markedTowerRefinedSourceLiteralWholeTransition query depth input state cache).1 := by
  unfold markedTowerRefinedSourceLiteralWholeTransition
  apply marked_tower_refined_source_literal_whole_flatMap_ENTIRE_key_property
  intro size _ current
  apply marked_tower_refined_source_literal_whole_flatMap_ENTIRE_key_property
  intro marks _ current
  apply marked_tower_refined_source_literal_whole_flatMap_ENTIRE_key_property
  intro em _ current
  exact marked_tower_refined_source_literal_whole_row_ENTIRE_remaining_bound query depth input state (size,marks,em) current


theorem marked_tower_refined_source_literal_whole_states_step_ENTIRE_execution
    (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedSourceLiteralWholeWQueryModels parent query)
    (depth : Nat) (input : Nat×Bool) (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (bounded : WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent) states)
    (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedSourceLiteralWholeStatesStep query depth input states cache).1 consume=
      weightedTableObservation (weightedTableCoalesce (weightedTableBind states
        (markedTowerRefinedChildrenTransition markedTowerNumericMixedEntryHierarchyGraphW depth input))) consume) ∧
    MarkedTowerRefinedSourceLiteralCallerModels (markedTowerRefinedSourceLiteralWholeStatesStep query depth input states cache).2 := by
  have executed : ∀ consume,
      weightedTableObservation
        (markedTowerLevelStateFlatMap (fun entry current =>
          let next := markedTowerRefinedSourceLiteralWholeTransition query depth input entry.1 current
          (weightedTableScale entry.2 next.1,next.2)) states cache).1 consume=
        weightedTableObservation (weightedTableBind states
          (markedTowerRefinedChildrenTransition markedTowerNumericMixedEntryHierarchyGraphW depth input)) consume ∧
      MarkedTowerRefinedSourceLiteralCallerModels
        (markedTowerLevelStateFlatMap (fun entry current =>
          let next := markedTowerRefinedSourceLiteralWholeTransition query depth input entry.1 current
          (weightedTableScale entry.2 next.1,next.2)) states cache).2 := by
    intro consume
    apply marked_tower_refined_state_flatMap_ENTIRE_observation
    intro entry member current models
    have transitioned := marked_tower_refined_source_literal_whole_transition_ENTIRE_execution query parent callback depth input
      entry.1 (bounded entry member) current models consume
    exact ⟨by rw [weighted_table_scale_observation,weighted_table_scale_observation,transitioned.1],transitioned.2⟩
    all_goals assumption
  exact ⟨fun consume => by
    unfold markedTowerRefinedSourceLiteralWholeStatesStep
    rw [weighted_table_coalesce_observation,weighted_table_coalesce_observation]
    exact (executed consume).1,(executed (fun _ => 0)).2⟩


theorem marked_tower_refined_source_literal_whole_states_step_ENTIRE_remaining_bound
    (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) (parent depth : Nat) (input : Nat×Bool)
    (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (bounded : WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent) states)
    (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) :
    WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent)
      (markedTowerRefinedSourceLiteralWholeStatesStep query depth input states cache).1 := by
  unfold markedTowerRefinedSourceLiteralWholeStatesStep
  apply weighted_table_coalesce_key_property
  apply marked_tower_refined_source_literal_whole_flatMap_ENTIRE_key_property
  intro entry member current next inside
  change next∈weightedTableScale entry.2
    (markedTowerRefinedSourceLiteralWholeTransition query depth input entry.1 current).1 at inside
  unfold weightedTableScale at inside
  obtain ⟨original,originalMember,rfl⟩ := List.mem_map.mp inside
  have smaller := marked_tower_refined_source_literal_whole_transition_ENTIRE_remaining_bound query depth input entry.1 current original originalMember
  have before := bounded entry member
  exact Nat.lt_of_le_of_lt smaller before


theorem marked_tower_refined_source_literal_whole_children_DP_ENTIRE_execution
    (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedSourceLiteralWholeWQueryModels parent query)
    (depth : Nat) (inputs : List (Nat×Bool)) (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (bounded : WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent) states)
    (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedSourceLiteralWholeChildrenDP query depth inputs states cache).1 consume=
      weightedTableObservation (markedTowerRefinedChildrenDP
        markedTowerNumericMixedEntryHierarchyGraphW depth inputs states) consume) ∧
    MarkedTowerRefinedSourceLiteralCallerModels (markedTowerRefinedSourceLiteralWholeChildrenDP query depth inputs states cache).2 := by
  induction inputs generalizing states cache with
  | nil => exact ⟨fun _ => rfl,valid⟩
  | cons input inputs ih =>
    have step := marked_tower_refined_source_literal_whole_states_step_ENTIRE_execution query parent callback
      depth input states bounded cache valid
    have remain := marked_tower_refined_source_literal_whole_states_step_ENTIRE_remaining_bound query parent depth input states bounded cache
    have later := ih _ remain _ step.2
    refine ⟨?_,later.2⟩
    intro consume
    refine (later.1 consume).trans ?_
    rw [markedTowerRefinedChildrenDP,marked_tower_refined_children_DP_ENTIRE_derivation_quotient,
      marked_tower_refined_children_DP_ENTIRE_derivation_quotient]
    exact step.1 _


theorem marked_tower_refined_source_literal_whole_children_ENTIRE_execution
    (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedSourceLiteralWholeWQueryModels parent query)
    (depth : Nat) (inputs : List (Nat×Bool)) (size proper free : Nat) (smaller : size<parent)
    (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedSourceLiteralWholeChildren query depth inputs size proper free cache).1 consume=
      weightedTableObservation (markedTowerRefinedChildrenDictionary
        markedTowerNumericMixedEntryHierarchyGraphW depth inputs size proper free) consume) ∧
    MarkedTowerRefinedSourceLiteralCallerModels (markedTowerRefinedSourceLiteralWholeChildren query depth inputs size proper free cache).2 := by
  cases found : markedTowerSourceMemoFind (size,proper,inputs.length,depth,free,inputs) cache.children with
  | some table =>
    simp only [markedTowerRefinedSourceLiteralWholeChildren,found]
    exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ valid.runtime.children table found rfl,valid⟩
  | none =>
    have bounded : WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent)
        [((size,proper,free,markedTowerRefinedChildrenZero depth),1)] := by
      intro entry member
      have same := List.mem_singleton.mp member
      subst entry
      exact smaller
    have executed := marked_tower_refined_source_literal_whole_children_DP_ENTIRE_execution query parent callback depth inputs
      [((size,proper,free,markedTowerRefinedChildrenZero depth),1)] bounded cache valid
    let run := markedTowerRefinedSourceLiteralWholeChildrenDP query depth inputs
      [((size,proper,free,markedTowerRefinedChildrenZero depth),1)] cache
    have tableCorrect : MarkedTowerRefinedChildrenRuntimeTableCorrect
        (size,proper,inputs.length,depth,free,inputs) (markedTowerRefinedChildrenFinal run.1) := by
      intro _ consume
      rw [markedTowerRefinedChildrenDictionary,marked_tower_refined_children_final_ENTIRE_consumer,
        marked_tower_refined_children_final_ENTIRE_consumer,executed.1]
    simp only [markedTowerRefinedSourceLiteralWholeChildren,found]
    exact ⟨tableCorrect rfl,⟨⟨⟨executed.2.runtime.orbits,executed.2.runtime.lift,executed.2.runtime.w,executed.2.runtime.options,
      marked_tower_source_memo_ENTIRE_store _ _ _ _ executed.2.runtime.children tableCorrect⟩,executed.2.closed,executed.2.disk,executed.2.groups⟩,executed.2.2⟩⟩


theorem marked_tower_refined_source_literal_whole_M_item_ENTIRE_execution
    (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedSourceLiteralWholeWQueryModels parent query)
    (depth size proper free : Nat) (smaller : size<parent) (factor : Int)
    (entry : MarkedTowerRefinedMOrbitKey × Int)
    (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedSourceLiteralWholeMItem query depth size proper free factor entry cache).1 consume=
      weightedTableObservation (weightedTableScale entry.2 (weightedTableScale factor
        (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth entry.1)
          (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own)
            (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW
              depth entry.1.2.1 size proper free))))) consume ∧
    MarkedTowerRefinedSourceLiteralCallerModels
      (markedTowerRefinedSourceLiteralWholeMItem query depth size proper free factor entry cache).2 := by
  have run := marked_tower_refined_source_literal_whole_children_ENTIRE_execution query parent callback depth entry.1.2.1
    size proper free smaller cache valid
  refine ⟨?_,run.2⟩
  unfold markedTowerRefinedSourceLiteralWholeMItem
  simp only [weighted_table_scale_observation,weighted_table_bind_observation,weighted_table_pushforward_observation,run.1]

noncomputable def markedTowerRefinedSourceLiteralWholeWTmp {F G K V : Type}
    (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedSourceLiteralCallerContext F G K V) :=
  if MarkedTowerRefinedLiteralWGroupRejected size marks em sigma sing j then ([],cache) else
    let called := markedTowerRefinedSourceLiteralCallerMQuery (sing+sigma+j+1) j sigma cache
    let current := called.2
    let factor := markedTowerNumericWParentLabelFactor size marks em sigma sing
    if factor=0 then ([],current) else
      let run := markedTowerLevelStateFlatMap
        (markedTowerRefinedSourceLiteralWholeMItem query depth (size-1-sigma-sing)
          (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))) (factor : Int)) called.1 current
      (weightedTableCoalesce run.1,run.2)


noncomputable def markedTowerRefinedSourceLiteralWholeWDividedGroup {F G K V : Type}
    (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedSourceLiteralCallerContext F G K V) :=
  let run := markedTowerRefinedSourceLiteralWholeWTmp query size marks em sigma sing j depth cache
  (run.1.map (fun entry => (entry.1,entry.2/(Factorial j : Int))),run.2)


noncomputable def markedTowerRefinedSourceLiteralWholeWOut {F G K V : Type}
    (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) (size marks : Nat) (em : Bool)
    (depth : Nat) (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedSourceLiteralCallerContext F G K V) :=
  if marks≤size then
    if bitValue em≤marks then
      let run := markedTowerLevelStateFlatMap (fun sigma =>
        markedTowerLevelStateFlatMap (fun j =>
          markedTowerLevelStateFlatMap (fun sing =>
            markedTowerRefinedSourceLiteralWholeWDividedGroup query size marks em sigma sing j depth)
            (List.range size)) (List.range (marks-bitValue em+1))) (List.range (marks-bitValue em+1)) cache
      (weightedTableCoalesce run.1,run.2)
    else ([],cache)
  else ([],cache)


noncomputable def markedTowerRefinedSourceLiteralWholeWFuel {F G K V : Type} : Nat → (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)
  | 0,size,marks,em,depth,cache =>
    ((markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt).getD [],cache)
  | fuel+1,size,marks,em,depth,cache =>
    match markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt with
    | some table => (table,cache)
    | none =>
      let run := markedTowerRefinedSourceLiteralWholeWOut (markedTowerRefinedSourceLiteralWholeWFuel fuel) size marks em depth cache
      (run.1,markedTowerRefinedSourceLiteralWholeStoreW (size,marks,em,depth) run.1 run.2)


noncomputable def markedTowerRefinedSourceLiteralWholeW {F G K V : Type} : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V) :=
  fun size marks em depth => markedTowerRefinedSourceLiteralWholeWFuel (size+1) size marks em depth


theorem marked_tower_refined_source_literal_whole_W_tmp_ENTIRE_execution
    (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) (size marks : Nat) (em : Bool)
    (callback : MarkedTowerRefinedSourceLiteralWholeWQueryModels size query)
    (sigma sing j depth : Nat) (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V))
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedSourceLiteralWholeWTmp query size marks em sigma sing j depth cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedLiteralWTmp markedTowerNumericMixedEntryHierarchyGraphW size marks em sigma sing j depth
          markedTowerRefinedOrbitColdCache) consume) ∧
    MarkedTowerRefinedSourceLiteralCallerModels (markedTowerRefinedSourceLiteralWholeWTmp query size marks em sigma sing j depth cache).2 := by
  by_cases rejected : MarkedTowerRefinedLiteralWGroupRejected size marks em sigma sing j
  · simp only [markedTowerRefinedSourceLiteralWholeWTmp,ite_eq_left rejected,markedTowerRefinedLiteralWTmp,
      ite_eq_left (Or.inl rejected)]
    exact ⟨fun _ => trivial,valid⟩
  · have smaller : size-1-sigma-sing<size := by
      have positive : 0<size := by
        have notSmall : ¬size<1+sigma+sing+2*j := fun small => rejected (Or.inr (Or.inr (Or.inl small)))
        omega
      omega
    let called := markedTowerRefinedSourceLiteralCallerMQuery (sing+sigma+j+1) j sigma cache
    let current := called.2
    have queried := marked_tower_refined_source_literal_caller_ENTIRE_M_dictionary (sing+sigma+j+1) j sigma cache valid
    have models : MarkedTowerRefinedSourceLiteralCallerModels current := queried.2.1
    have native := marked_tower_refined_M_orbit_cached_ENTIRE_dictionary (sing+sigma+j+1) j sigma
      markedTowerRefinedOrbitColdCache marked_tower_refined_orbit_ENTIRE_cold_models
    have bridge : ∀ consume,weightedTableObservation called.1 consume=
        weightedTableObservation (markedTowerRefinedMOrbitCached (sing+sigma+j+1) j sigma
          markedTowerRefinedOrbitColdCache).1 consume :=
      marked_tower_source_table_ENTIRE_permutation_observation _ _ (queried.1.trans native.1.symm)
    by_cases factor : markedTowerNumericWParentLabelFactor size marks em sigma sing=0
    · simp only [markedTowerRefinedSourceLiteralWholeWTmp,ite_eq_right rejected,ite_eq_left factor,
        markedTowerRefinedLiteralWTmp,ite_eq_left (Or.inr factor)]
      exact ⟨fun _ => trivial,models⟩
    · let visit := markedTowerRefinedSourceLiteralWholeMItem query depth (size-1-sigma-sing)
        (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))
        (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)
      have executed : ∀ consume,
          weightedTableObservation (markedTowerLevelStateFlatMap visit called.1 current).1 consume=
            weightedTableObservation
              (weightedTableScale (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)
                (markedTowerRefinedMChildrenNumerator markedTowerNumericMixedEntryHierarchyGraphW
                  (sing+sigma+j+1) j sigma depth (size-1-sigma-sing)
                  (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))) markedTowerRefinedOrbitColdCache)) consume ∧
          MarkedTowerRefinedSourceLiteralCallerModels (markedTowerLevelStateFlatMap visit called.1 current).2 := by
        intro consume
        have loop := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedSourceLiteralCallerModels visit
          (fun entry => weightedTableScale entry.2
            (weightedTableScale (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)
              (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth entry.1)
                (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own)
                  (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW depth entry.1.2.1
                    (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))))))))
          consume called.1 (fun entry _ state stateValid =>
            marked_tower_refined_source_literal_whole_M_item_ENTIRE_execution query size callback depth _ _ _ smaller _ entry state stateValid consume)
          current models
        refine ⟨loop.1.trans ?_,loop.2⟩
        change weightedTableObservation (weightedTableBind called.1
          (fun key => weightedTableScale (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)
            (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth key)
              (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own)
                (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW depth key.2.1
                  (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))))))) consume=_
        rw [weighted_table_bind_observation,weighted_table_scale_observation,
          markedTowerRefinedMChildrenNumerator,weighted_table_coalesce_observation,weighted_table_bind_observation,bridge]
        simp only [weighted_table_scale_observation]
        unfold weightedTableObservation
        rw [←sum_map_mul_left_integer]
        apply congrArg List.sum
        apply List.map_congr_left
        intro entry _
        dsimp only
        ac_rfl
      have accepted : ¬(MarkedTowerRefinedLiteralWGroupRejected size marks em sigma sing j ∨
          markedTowerNumericWParentLabelFactor size marks em sigma sing=0) :=
        fun bad => bad.elim rejected factor
      refine ⟨?_,by
        simpa only [markedTowerRefinedSourceLiteralWholeWTmp,ite_eq_right rejected,ite_eq_right factor]
          using (executed (fun _ => 0)).2⟩
      intro consume
      simp only [markedTowerRefinedSourceLiteralWholeWTmp,ite_eq_right rejected,ite_eq_right factor,
        markedTowerRefinedLiteralWTmp,ite_eq_right accepted]
      rw [weighted_table_coalesce_observation,(executed consume).1,
        weighted_table_coalesce_observation,weighted_table_scale_observation]


theorem marked_tower_refined_source_literal_whole_W_tmp_ENTIRE_unique
    (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) :
    ((markedTowerRefinedSourceLiteralWholeWTmp query size marks em sigma sing j depth cache).1.map Prod.fst).Nodup := by
  unfold markedTowerRefinedSourceLiteralWholeWTmp
  split
  · exact List.nodup_nil
  · dsimp only
    split
    · exact List.nodup_nil
    · exact marked_tower_source_table_coalesce_ENTIRE_unique _


theorem marked_tower_refined_source_literal_whole_W_group_ENTIRE_execution
    (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) (size marks : Nat) (em : Bool)
    (callback : MarkedTowerRefinedSourceLiteralWholeWQueryModels size query)
    (sigma sing j depth : Nat) (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V))
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedSourceLiteralWholeWDividedGroup query size marks em sigma sing j depth cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedLiteralWDividedGroup markedTowerNumericMixedEntryHierarchyGraphW
          size marks em sigma sing j depth markedTowerRefinedOrbitColdCache) consume) ∧
    MarkedTowerRefinedSourceLiteralCallerModels
      (markedTowerRefinedSourceLiteralWholeWDividedGroup query size marks em sigma sing j depth cache).2 := by
  have tmp := marked_tower_refined_source_literal_whole_W_tmp_ENTIRE_execution query size marks em callback sigma sing j depth cache valid
  refine ⟨?_,tmp.2⟩
  intro consume
  unfold markedTowerRefinedSourceLiteralWholeWDividedGroup markedTowerRefinedLiteralWDividedGroup
  apply weighted_table_lookup_observation_ext
  intro wanted
  have referenceUnique : ((markedTowerRefinedLiteralWTmp markedTowerNumericMixedEntryHierarchyGraphW
      size marks em sigma sing j depth markedTowerRefinedOrbitColdCache).map Prod.fst).Nodup := by
    unfold markedTowerRefinedLiteralWTmp
    split
    · exact List.nodup_nil
    · exact marked_tower_source_table_coalesce_ENTIRE_unique _
  rw [marked_tower_source_table_ENTIRE_map_weights_lookup _
      (marked_tower_refined_source_literal_whole_W_tmp_ENTIRE_unique query size marks em sigma sing j depth cache)
      (fun weight => weight/(Factorial j : Int)) (Int.zero_ediv _) wanted,
    marked_tower_source_table_ENTIRE_map_weights_lookup _ referenceUnique
      (fun weight => weight/(Factorial j : Int)) (Int.zero_ediv _) wanted]
  exact congrArg (fun weight => weight/(Factorial j : Int)) (tmp.1 _)


theorem marked_tower_refined_source_literal_whole_W_out_ENTIRE_execution
    (query : (MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)) (size marks : Nat) (em : Bool)
    (callback : MarkedTowerRefinedSourceLiteralWholeWQueryModels size query)
    (depth : Nat) (positive : 0<depth)
    (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedSourceLiteralWholeWOut query size marks em depth cache).1 consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume) ∧
    MarkedTowerRefinedSourceLiteralCallerModels (markedTowerRefinedSourceLiteralWholeWOut query size marks em depth cache).2 := by
  by_cases within : marks≤size
  · by_cases marked : bitValue em≤marks
    · let run := markedTowerLevelStateFlatMap (fun sigma =>
        markedTowerLevelStateFlatMap (fun j =>
          markedTowerLevelStateFlatMap (fun sing =>
            markedTowerRefinedSourceLiteralWholeWDividedGroup query size marks em sigma sing j depth)
            (List.range size)) (List.range (marks-bitValue em+1))) (List.range (marks-bitValue em+1)) cache
      have executed : ∀ consume,weightedTableObservation run.1 consume=
          weightedTableObservation
            ((List.range (marks-bitValue em+1)).flatMap (fun sigma =>
              (List.range (marks-bitValue em+1)).flatMap (fun j =>
                (List.range size).flatMap (fun sing => markedTowerRefinedLiteralWDividedGroup
                  markedTowerNumericMixedEntryHierarchyGraphW size marks em sigma sing j depth
                    markedTowerRefinedOrbitColdCache)))) consume ∧
          MarkedTowerRefinedSourceLiteralCallerModels run.2 := by
        intro consume
        apply marked_tower_refined_state_flatMap_ENTIRE_observation
        intro sigma _ current models
        apply marked_tower_refined_state_flatMap_ENTIRE_observation
        intro j _ current models
        apply marked_tower_refined_state_flatMap_ENTIRE_observation
        intro sing _ current models
        have group := marked_tower_refined_source_literal_whole_W_group_ENTIRE_execution query size marks em callback
          sigma sing j depth current models
        exact ⟨group.1 consume,group.2⟩
        all_goals assumption
      have counted : ∀ consume,weightedTableObservation run.1 consume=
          weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume := by
        intro consume
        have original := marked_tower_refined_literal_W_ENTIRE_source_out_original_graph size marks em within
          depth positive markedTowerNumericMixedEntryHierarchyGraphW (fun _ _ _ _ _ _ _ => rfl)
          markedTowerRefinedOrbitColdCache marked_tower_refined_orbit_ENTIRE_cold_models consume
        rw [markedTowerRefinedLiteralWOut,ite_eq_left marked,weighted_table_coalesce_observation] at original
        exact (executed consume).1.trans original
      simp only [markedTowerRefinedSourceLiteralWholeWOut,ite_eq_left within,ite_eq_left marked]
      exact ⟨fun consume => (weighted_table_coalesce_observation _ consume).trans (counted consume),
        (executed (fun _ => 0)).2⟩
    · have invalid : ¬(bitValue em≤marks ∧ marks+bitValue (!em)≤size) := fun state => marked state.1
      simp only [markedTowerRefinedSourceLiteralWholeWOut,ite_eq_left within,ite_eq_right marked,
        markedTowerNumericMixedEntryHierarchyGraphW,ite_eq_right invalid]
      exact ⟨fun _ => trivial,valid⟩
  · have invalid : ¬(bitValue em≤marks ∧ marks+bitValue (!em)≤size) := by omega
    simp only [markedTowerRefinedSourceLiteralWholeWOut,ite_eq_right within,
      markedTowerNumericMixedEntryHierarchyGraphW,ite_eq_right invalid]
    exact ⟨fun _ => trivial,valid⟩

end ReducibleFlow.Formal
