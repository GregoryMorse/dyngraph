module
public import TowerOriginalIndependentPhysicalGraft
import all Init.Data.Int.Bitwise.Basic
import all Init.Data.Repr
public import DoubledTrees
public import TowerOriginalRawWholeSourceCallerPart01
import all TowerOriginalRawWholeSourceCallerPart01

@[expose] public section

set_option autoImplicit false


set_option autoImplicit false


-- FR610: all independent raw FF/TT rows and genuine signed level/R0 cache execution.
set_option autoImplicit false

-- FR611: actual signed-R0 warm whole-public graph census and cache-key retention.
set_option autoImplicit false

-- FR612: literal lower helper LRUs through the ENTIRE raw recursive DP and original graph census.
set_option autoImplicit false

-- FR613: five lower LRUs through native-reference shape/solve census; literal child population/order bridge and mismatch witness.
set_option autoImplicit false

-- FR614: actual recursive tuple-shape LRU, sorted/tagged source word and BOTH whole rooted-tree population inverses/counts.
set_option autoImplicit false

-- FR615: actual run-block recursive automorphism LRU and whole source-generated physical graph/normalized denominators.
set_option autoImplicit false

-- FR617: actual literal-source DFS/fpred/classes and seven-helper positive shape engine, full raw DP groups and all-order forest/Cayley census.

set_option autoImplicit false

-- FR618: actual all-order literal-source zero/positive groups, masks solve, seven global helpers and SAME-FF raw cache/physical census.

set_option autoImplicit false

-- FR619: actual literal-source dasm, recursive physical level census and signed integer dlvl boundary, with seven-helper and FF cache threading.

set_option autoImplicit false

-- FR620: actual literal-source M/signed-R and full-context physical consumers, R0 dual-key stores and seven-helper/TT invariants.

set_option autoImplicit false

-- FR621: entire actual literal-source W with inherited FF/TT and seven-helper state, original graph fibers, M-only R-cache independence and cache laws.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical


variable {F G K V : Type}


/-- Actual Wd assignment preserves all other TT populations and the entire
FF state, while deriving the new complete cache model from the stored value. -/
theorem marked_tower_refined_source_literal_whole_ENTIRE_W_assignment_models
    (key : MarkedTowerWCacheKey) (table : FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache)
    (correct : MarkedTowerRefinedWRuntimeTableCorrect key table) :
    MarkedTowerRefinedSourceLiteralCallerModels (markedTowerRefinedSourceLiteralWholeStoreW key table cache) ∧
      markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect (markedTowerRefinedSourceLiteralWholeStoreW key table cache).tt=
        markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect cache.tt ∧
      markedTowerRefinedShapeFFForeignView (markedTowerRefinedSourceLiteralWholeStoreW key table cache).orbits.ff=
        markedTowerRefinedShapeFFForeignView cache.orbits.ff := by
  let view := markedTowerRefinedShapeFullView (markedTowerRefinedSourceRawWarmView cache.toCache)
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
theorem marked_tower_refined_source_literal_whole_W_fuel_ENTIRE_execution
    (fuel size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth) (enough : size<fuel)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedSourceLiteralWholeWFuel fuel size marks em depth cache).1 consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume) ∧
      MarkedTowerRefinedSourceLiteralCallerModels (markedTowerRefinedSourceLiteralWholeWFuel fuel size marks em depth cache).2 := by
  induction fuel generalizing size marks em depth cache with
  | zero => omega
  | succ fuel ih =>
    have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt
    cases found : markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt with
    | some table =>
      have hit := marked_tower_source_memo_ENTIRE_find _ _ _ valid.runtime.w table (lookup.symm.trans found)
      simp only [markedTowerRefinedSourceLiteralWholeWFuel,found]
      exact ⟨hit positive,valid⟩
    | none =>
      have callback : MarkedTowerRefinedSourceLiteralWholeWQueryModels (F:=F) (G:=G) (K:=K) (V:=V) size (markedTowerRefinedSourceLiteralWholeWFuel fuel) := by
        intro child smaller childMarks childEntry childDepth childPositive current models
        exact ih child childMarks childEntry childDepth childPositive (by omega) current models
      have executed := marked_tower_refined_source_literal_whole_W_out_ENTIRE_execution (markedTowerRefinedSourceLiteralWholeWFuel fuel)
        size marks em callback depth positive cache valid
      have tableCorrect : MarkedTowerRefinedWRuntimeTableCorrect (size,marks,em,depth)
          (markedTowerRefinedSourceLiteralWholeWOut (markedTowerRefinedSourceLiteralWholeWFuel fuel) size marks em depth cache).1 :=
        fun _ => executed.1
      have stored := marked_tower_refined_source_literal_whole_ENTIRE_W_assignment_models (size,marks,em,depth) _ _ executed.2 tableCorrect
      simp only [markedTowerRefinedSourceLiteralWholeWFuel,found]
      exact ⟨executed.1,stored.1⟩

theorem marked_tower_refined_source_literal_whole_W_ENTIRE_execution
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedSourceLiteralWholeW size marks em depth cache).1 consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume) ∧
      MarkedTowerRefinedSourceLiteralCallerModels (markedTowerRefinedSourceLiteralWholeW size marks em depth cache).2 :=
  marked_tower_refined_source_literal_whole_W_fuel_ENTIRE_execution (size+1) size marks em depth positive (by omega) cache valid

theorem marked_tower_refined_source_literal_whole_W_ENTIRE_callback_models (parent : Nat) :
    MarkedTowerRefinedSourceLiteralWholeWQueryModels parent (markedTowerRefinedSourceLiteralWholeW (F:=F) (G:=G) (K:=K) (V:=V)) := by
  intro size _ marks em depth positive cache valid
  exact marked_tower_refined_source_literal_whole_W_ENTIRE_execution size marks em depth positive cache valid
theorem marked_tower_refined_source_literal_whole_W_ENTIRE_group_divmod
    (size marks : Nat) (em : Bool)
    (state : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (positive : 0<depth) (sigmaBound : sigma≤marks-bitValue em)
    (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache)
    (wanted : MarkedTowerRefinedSourceSignature) :
    (Factorial j : Int)*weightedTableLookup
      (markedTowerRefinedSourceLiteralWholeWDividedGroup markedTowerRefinedSourceLiteralWholeW size marks em sigma sing j depth cache).1 wanted=
      weightedTableLookup
        (markedTowerRefinedSourceLiteralWholeWTmp markedTowerRefinedSourceLiteralWholeW size marks em sigma sing j depth cache).1 wanted ∧
    weightedTableLookup
      (markedTowerRefinedSourceLiteralWholeWTmp markedTowerRefinedSourceLiteralWholeW size marks em sigma sing j depth cache).1 wanted % (Factorial j : Int)=0 := by
  have tmp := marked_tower_refined_source_literal_whole_W_tmp_ENTIRE_execution markedTowerRefinedSourceLiteralWholeW size marks em
    (marked_tower_refined_source_literal_whole_W_ENTIRE_callback_models _) sigma sing j depth cache valid
  have divisible : (Factorial j : Int)∣weightedTableLookup
      (markedTowerRefinedSourceLiteralWholeWTmp markedTowerRefinedSourceLiteralWholeW size marks em sigma sing j depth cache).1 wanted := by
    change (Factorial j : Int)∣weightedTableObservation _ (fun signature => if signature=wanted then 1 else 0)
    rw [tmp.1]
    exact marked_tower_refined_literal_W_ENTIRE_tmp_divisible size marks em state sigma sing j depth positive
      sigmaBound markedTowerNumericMixedEntryHierarchyGraphW (fun _ _ _ _ _ _ _ => rfl)
      markedTowerRefinedOrbitColdCache marked_tower_refined_orbit_ENTIRE_cold_models wanted
  constructor
  · unfold markedTowerRefinedSourceLiteralWholeWDividedGroup
    rw [marked_tower_source_table_ENTIRE_map_weights_lookup _
      (marked_tower_refined_source_literal_whole_W_tmp_ENTIRE_unique markedTowerRefinedSourceLiteralWholeW size marks em sigma sing j depth cache)
      (fun weight => weight/(Factorial j : Int)) (Int.zero_ediv _) wanted]
    exact Int.mul_ediv_cancel' divisible
  · obtain ⟨multiple,same⟩ := divisible
    rw [same]
    exact Int.mul_emod_right _ _


theorem marked_tower_refined_source_literal_whole_W_ENTIRE_original_graph_output_fiber
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache)
    (wanted : MarkedTowerRefinedSourceSignature) :
    weightedTableLookup (markedTowerRefinedSourceLiteralWholeW size marks em depth cache).1 wanted=
      if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
        ((if em then 1 else size-marks : Nat) : Int)*
          (finiteCardinality ⟨subtypeListing
            (markedTowerNumericHierarchyGraphDataListing (size,marks,em) depth)
            (fun data => markedTowerNumericHierarchyGraphDataSignature (size,marks,em) depth data=wanted)⟩ : Int)
      else 0 := by
  unfold weightedTableLookup
  rw [(marked_tower_refined_source_literal_whole_W_ENTIRE_execution size marks em depth positive cache valid).1]
  unfold markedTowerNumericMixedEntryHierarchyGraphW
  split
  · rw [weighted_table_scale_observation,
      marked_tower_numeric_hierarchy_ENTIRE_fixed_entry_graph_W_observation (size,marks,em) depth,
      finite_listing_indicator_count_integer]
  · rfl


/-- M evaluation reads its own LRU and level caches, never R rows.
This keeps the physical recurrence valid on actual R0-warmed states
without filtering runtime arrays or assuming a false native R0 model. -/
theorem marked_tower_refined_source_literal_whole_ENTIRE_M_value_ignores_R
    (m j sig : Nat) (cache : MarkedTowerRefinedOrbitCache)
    (rows : List (MarkedTowerRefinedOrbitQueryKey×FiniteWeightedTable MarkedTowerRefinedROrbitKey)) :
    (markedTowerRefinedMOrbitCached m j sig {cache with dR:=rows}).1=
      (markedTowerRefinedMOrbitCached m j sig cache).1 := by
  unfold markedTowerRefinedMOrbitCached
  cases found : markedTowerSourceMemoFind (m,j,sig) cache.dM <;> rfl

theorem marked_tower_refined_source_literal_whole_W_ENTIRE_actual_physical_graph_recurrence
    {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
    (different : fresh≠header) (unmarked : ¬marks fresh) (depth : Nat) (positive : 0<depth)
    (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth).elements.map
      (fun data => consume (markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data))).sum=
      markedTowerRefinedReturnedPrunedMObservation
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length depth
        (fun size count em level => (markedTowerRefinedSourceLiteralWholeW size count em level cache).1) (markedTowerRefinedShapeFFOrbitView cache.orbits) consume :=
by
  have original := (marked_tower_returned_ENTIRE_original_graph_cached_M_recurrence vertices header fresh marks
    different unmarked depth (fun size count em level => (markedTowerRefinedSourceLiteralWholeW size count em level cache).1)
    (fun child _ childMarks childEntry childDepth childPositive observe =>
      (marked_tower_refined_source_literal_whole_W_ENTIRE_execution child childMarks childEntry childDepth childPositive cache valid).1 observe)
    (markedTowerRefinedShapeFFOrbitView (markedTowerRefinedSourceRawWarmView cache.toCache).orbits) valid.runtime.orbits positive consume).trans
      (marked_tower_refined_returned_ENTIRE_cached_M_remaining_mark_pruning _ _ _ _ (markedTowerRefinedShapeFFOrbitView (markedTowerRefinedSourceRawWarmView cache.toCache).orbits) valid.runtime.orbits consume)
  refine original.trans ?_
  change markedTowerRefinedReturnedPrunedMObservation
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length depth
    (fun size count em level => (markedTowerRefinedSourceLiteralWholeW size count em level cache).1)
    {(markedTowerRefinedShapeFFOrbitView cache.orbits) with dR:=markedTowerRefinedSourceRawPositiveRRows cache.orbits.dR}
    consume=_
  simp only [markedTowerRefinedReturnedPrunedMObservation,markedTowerRefinedMChildrenNumerator,
    marked_tower_refined_source_literal_whole_ENTIRE_M_value_ignores_R]


theorem marked_tower_refined_source_literal_whole_W_ENTIRE_actual_physical_graph_output_fiber
    {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
    (different : fresh≠header) (unmarked : ¬marks fresh) (depth : Nat) (positive : 0<depth)
    (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache)
    (wanted : MarkedTowerRefinedSourceSignature) :
    markedTowerRefinedReturnedPrunedMObservation
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length depth
        (fun size count em level => (markedTowerRefinedSourceLiteralWholeW size count em level cache).1) (markedTowerRefinedShapeFFOrbitView cache.orbits)
        (fun signature => if signature=wanted then 1 else 0)=
      (finiteCardinality ⟨subtypeListing
        (markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth)
        (fun data => markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data=wanted)⟩ : Int) :=
  (marked_tower_refined_source_literal_whole_W_ENTIRE_actual_physical_graph_recurrence vertices header fresh marks
    different unmarked depth positive cache valid _).symm.trans (finite_listing_indicator_count_integer _ _)




theorem marked_tower_refined_source_literal_whole_W_ENTIRE_cold_original_output_fiber
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (wanted : MarkedTowerRefinedSourceSignature) :
    let run := markedTowerRefinedSourceLiteralWholeW size marks em depth (markedTowerRefinedSourceLiteralCallerCold F G K V)
    weightedTableLookup run.1 wanted=
      (if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
        ((if em then 1 else size-marks : Nat) : Int)*
          (finiteCardinality ⟨subtypeListing (markedTowerNumericHierarchyGraphDataListing (size,marks,em) depth)
            (fun data => markedTowerNumericHierarchyGraphDataSignature (size,marks,em) depth data=wanted)⟩ : Int)
       else 0) ∧ MarkedTowerRefinedSourceLiteralCallerModels run.2 :=
  ⟨marked_tower_refined_source_literal_whole_W_ENTIRE_original_graph_output_fiber size marks em depth positive
      (markedTowerRefinedSourceLiteralCallerCold F G K V) (marked_tower_refined_source_literal_caller_ENTIRE_cold_models F G K V) wanted,
    (marked_tower_refined_source_literal_whole_W_ENTIRE_execution size marks em depth positive
      (markedTowerRefinedSourceLiteralCallerCold F G K V) (marked_tower_refined_source_literal_caller_ENTIRE_cold_models F G K V)).2⟩

/-- A real Wd hit returns the complete stored table and skips every recursive
source DP, orbit, lift and child operation, even at zero recursion fuel. -/
theorem marked_tower_refined_source_literal_whole_W_fuel_ENTIRE_hit
    (fuel size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (table : FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (hit : markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt=some table) :
    markedTowerRefinedSourceLiteralWholeWFuel fuel size marks em depth cache=(table,cache) := by
  cases fuel <;> simp only [markedTowerRefinedSourceLiteralWholeWFuel,hit,Option.getD_some]

theorem marked_tower_refined_source_literal_whole_W_ENTIRE_stored
    (size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    let run := markedTowerRefinedSourceLiteralWholeW size marks em depth cache
    markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) run.2.tt=some run.1 := by
  cases hit : markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt with
  | some table => simp only [markedTowerRefinedSourceLiteralWholeW,markedTowerRefinedSourceLiteralWholeWFuel,hit]
  | none =>
    simp only [markedTowerRefinedSourceLiteralWholeW,markedTowerRefinedSourceLiteralWholeWFuel,hit]
    let run := markedTowerRefinedSourceLiteralWholeWOut (markedTowerRefinedSourceLiteralWholeWFuel size) size marks em depth cache
    have assigned := marked_tower_namespace_ENTIRE_assignment markedTowerRefinedDegreeWSelect
      (fun entry => MarkedTowerRefinedDegreeTTEntry.wd (K:=K) (V:=V) entry.1 entry.2) (fun _ => rfl)
      (size,marks,em,depth) run.1 run.2.tt
    have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedDegreeWSelect (size,marks,em,depth)
      (markedTowerRefinedSourceLiteralWholeStoreW (size,marks,em,depth) run.1 run.2).tt
    exact lookup.trans ((congrArg (markedTowerSourceMemoFind (size,marks,em,depth)) assigned).trans
      (marked_tower_source_memo_ENTIRE_stored_find _ _ _))

theorem marked_tower_refined_source_literal_whole_W_ENTIRE_repeat
    (size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    let run := markedTowerRefinedSourceLiteralWholeW size marks em depth cache
    markedTowerRefinedSourceLiteralWholeW size marks em depth run.2=(run.1,run.2) :=
  marked_tower_refined_source_literal_whole_W_fuel_ENTIRE_hit (size+1) size marks em depth _ _
    (marked_tower_refined_source_literal_whole_W_ENTIRE_stored size marks em depth cache)

/-- W TT assignment alone leaves the complete FF state and all seven
helper LRUs unchanged; all non-W TT entries are already covered by the
assignment-model theorem. -/
theorem marked_tower_refined_source_literal_whole_ENTIRE_W_store_helpers
    (key : MarkedTowerWCacheKey) (table : FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    (markedTowerRefinedSourceLiteralWholeStoreW key table cache).helpers=cache.helpers ∧
      (markedTowerRefinedSourceLiteralWholeStoreW key table cache).orbits=cache.orbits :=
  ⟨rfl,rfl⟩

end ReducibleFlow.Formal

-- FR622: exact reachable-budget source-W state refinement, unguarded actual W, signed R-child physical/source census and cache laws.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
variable {F G K V : Type}

/-- Equality of entire results/states is required only at mark budgets
that the actual child loops can issue. The final induction derives this
relation for the two concrete source/mathematical W evaluators. -/
def MarkedTowerRefinedSourceLiteralBudgetQueryAgreement
    (first second : MarkedTowerRefinedSourceLiteralCallerWQuery F G K V) : Prop :=
  ∀ size marks,marks≤size → ∀ em depth cache,first size marks em depth cache=second size marks em depth cache

/-- Direct extraction of the source min(proper,size) loop invariant. -/
theorem marked_tower_refined_source_literal_program_ENTIRE_issued_mark_budget
    (proper size marks : Nat) (issued : marks∈List.range' 1 (min proper size)) : marks≤size := by
  have bounds := List.mem_range'.mp issued
  have limit := Nat.min_le_right proper size
  omega

theorem marked_tower_refined_source_literal_program_ENTIRE_child_options_domain
    (first second : MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)
    (same : MarkedTowerRefinedSourceLiteralBudgetQueryAgreement first second)
    (row : MarkedTowerNumericChildRow) (within : row.2.1≤row.1) (depth : Nat) (input : Nat×Bool)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    markedTowerRefinedSourceLiteralWholeChildOptions first row depth input cache=
      markedTowerRefinedSourceLiteralWholeChildOptions second row depth input cache := by
  unfold markedTowerRefinedSourceLiteralWholeChildOptions
  cases found : markedTowerSourceMemoFind (row,depth,input) cache.options with
  | some table => simp only [found]
  | none => rw [same row.1 row.2.1 within row.2.2 (depth+1) cache]

theorem marked_tower_refined_source_literal_program_ENTIRE_row_domain
    (first second : MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)
    (same : MarkedTowerRefinedSourceLiteralBudgetQueryAgreement first second)
    (depth : Nat) (input : Nat×Bool) (state : MarkedTowerRefinedChildrenState)
    (row : MarkedTowerNumericChildRow) (within : row.2.1≤row.1)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    markedTowerRefinedSourceLiteralWholeRow first depth input state row cache=
      markedTowerRefinedSourceLiteralWholeRow second depth input state row cache := by
  unfold markedTowerRefinedSourceLiteralWholeRow
  split
  · rfl
  · rw [marked_tower_refined_source_literal_program_ENTIRE_child_options_domain first second same row within]

/-- Every actual transition issues admissible mark budgets, on arbitrary
states and caches. No graph grammar, source membership or budget oracle. -/
theorem marked_tower_refined_source_literal_program_ENTIRE_transition_domain
    (first second : MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)
    (same : MarkedTowerRefinedSourceLiteralBudgetQueryAgreement first second)
    (depth : Nat) (input : Nat×Bool) (state : MarkedTowerRefinedChildrenState)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    markedTowerRefinedSourceLiteralWholeTransition first depth input state cache=
      markedTowerRefinedSourceLiteralWholeTransition second depth input state cache := by
  unfold markedTowerRefinedSourceLiteralWholeTransition
  apply marked_tower_level_state_flatMap_ENTIRE_congr
  intro size _ current
  apply marked_tower_level_state_flatMap_ENTIRE_congr
  intro marks issued current
  have within := marked_tower_refined_source_literal_program_ENTIRE_issued_mark_budget state.2.1 size marks issued
  apply marked_tower_level_state_flatMap_ENTIRE_congr
  intro em _ current
  exact marked_tower_refined_source_literal_program_ENTIRE_row_domain first second same depth input state
    (size,marks,em) within current

theorem marked_tower_refined_source_literal_program_ENTIRE_states_domain
    (first second : MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)
    (same : MarkedTowerRefinedSourceLiteralBudgetQueryAgreement first second)
    (depth : Nat) (input : Nat×Bool) (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    markedTowerRefinedSourceLiteralWholeStatesStep first depth input states cache=
      markedTowerRefinedSourceLiteralWholeStatesStep second depth input states cache := by
  have loop := marked_tower_level_state_flatMap_ENTIRE_congr
    (fun entry current =>
      let next := markedTowerRefinedSourceLiteralWholeTransition first depth input entry.1 current
      (weightedTableScale entry.2 next.1,next.2))
    (fun entry current =>
      let next := markedTowerRefinedSourceLiteralWholeTransition second depth input entry.1 current
      (weightedTableScale entry.2 next.1,next.2)) states
    (fun entry _ current => by rw [marked_tower_refined_source_literal_program_ENTIRE_transition_domain first second same]) cache
  dsimp only [markedTowerRefinedSourceLiteralWholeStatesStep]
  rw [loop]

theorem marked_tower_refined_source_literal_program_ENTIRE_children_DP_domain
    (first second : MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)
    (same : MarkedTowerRefinedSourceLiteralBudgetQueryAgreement first second)
    (depth : Nat) (inputs : List (Nat×Bool)) (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    markedTowerRefinedSourceLiteralWholeChildrenDP first depth inputs states cache=
      markedTowerRefinedSourceLiteralWholeChildrenDP second depth inputs states cache := by
  induction inputs generalizing states cache with
  | nil => rfl
  | cons input inputs ih =>
    simp only [markedTowerRefinedSourceLiteralWholeChildrenDP]
    rw [marked_tower_refined_source_literal_program_ENTIRE_states_domain first second same]
    exact ih _ _

theorem marked_tower_refined_source_literal_program_ENTIRE_children_domain
    (first second : MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)
    (same : MarkedTowerRefinedSourceLiteralBudgetQueryAgreement first second)
    (depth : Nat) (inputs : List (Nat×Bool)) (size proper free : Nat)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    markedTowerRefinedSourceLiteralWholeChildren first depth inputs size proper free cache=
      markedTowerRefinedSourceLiteralWholeChildren second depth inputs size proper free cache := by
  unfold markedTowerRefinedSourceLiteralWholeChildren
  cases found : markedTowerSourceMemoFind (size,proper,inputs.length,depth,free,inputs) cache.children with
  | some table => simp only [found]
  | none => rw [marked_tower_refined_source_literal_program_ENTIRE_children_DP_domain first second same]

theorem marked_tower_refined_source_literal_program_ENTIRE_M_item_domain
    (first second : MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)
    (same : MarkedTowerRefinedSourceLiteralBudgetQueryAgreement first second)
    (depth size proper free : Nat) (factor : Int) (entry : MarkedTowerRefinedMOrbitKey×Int)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    markedTowerRefinedSourceLiteralWholeMItem first depth size proper free factor entry cache=
      markedTowerRefinedSourceLiteralWholeMItem second depth size proper free factor entry cache := by
  unfold markedTowerRefinedSourceLiteralWholeMItem
  rw [marked_tower_refined_source_literal_program_ENTIRE_children_domain first second same]

theorem marked_tower_refined_source_literal_program_ENTIRE_W_tmp_domain
    (first second : MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)
    (same : MarkedTowerRefinedSourceLiteralBudgetQueryAgreement first second)
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    markedTowerRefinedSourceLiteralWholeWTmp first size marks em sigma sing j depth cache=
      markedTowerRefinedSourceLiteralWholeWTmp second size marks em sigma sing j depth cache := by
  unfold markedTowerRefinedSourceLiteralWholeWTmp
  split
  · rfl
  · dsimp only
    split
    · rfl
    · have loop := marked_tower_level_state_flatMap_ENTIRE_congr
        (markedTowerRefinedSourceLiteralWholeMItem first depth (size-1-sigma-sing)
          (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))
          (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int))
        (markedTowerRefinedSourceLiteralWholeMItem second depth (size-1-sigma-sing)
          (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))
          (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int))
        (markedTowerRefinedSourceLiteralCallerMQuery (sing+sigma+j+1) j sigma cache).1
        (fun entry _ current => marked_tower_refined_source_literal_program_ENTIRE_M_item_domain first second same _ _ _ _ _ entry current)
        (markedTowerRefinedSourceLiteralCallerMQuery (sing+sigma+j+1) j sigma cache).2
      rw [loop]

theorem marked_tower_refined_source_literal_program_ENTIRE_W_group_domain
    (first second : MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)
    (same : MarkedTowerRefinedSourceLiteralBudgetQueryAgreement first second)
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    markedTowerRefinedSourceLiteralWholeWDividedGroup first size marks em sigma sing j depth cache=
      markedTowerRefinedSourceLiteralWholeWDividedGroup second size marks em sigma sing j depth cache := by
  unfold markedTowerRefinedSourceLiteralWholeWDividedGroup
  rw [marked_tower_refined_source_literal_program_ENTIRE_W_tmp_domain first second same]

theorem marked_tower_refined_source_literal_program_ENTIRE_W_out_domain
    (first second : MarkedTowerRefinedSourceLiteralCallerWQuery F G K V)
    (same : MarkedTowerRefinedSourceLiteralBudgetQueryAgreement first second)
    (size marks : Nat) (em : Bool) (depth : Nat)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    markedTowerRefinedSourceLiteralWholeWOut first size marks em depth cache=
      markedTowerRefinedSourceLiteralWholeWOut second size marks em depth cache := by
  unfold markedTowerRefinedSourceLiteralWholeWOut
  split
  · split
    · dsimp only
      have loop := marked_tower_level_state_flatMap_ENTIRE_congr
        (fun sigma => markedTowerLevelStateFlatMap (fun j => markedTowerLevelStateFlatMap
          (fun sing => markedTowerRefinedSourceLiteralWholeWDividedGroup first size marks em sigma sing j depth)
          (List.range size)) (List.range (marks-bitValue em+1)))
        (fun sigma => markedTowerLevelStateFlatMap (fun j => markedTowerLevelStateFlatMap
          (fun sing => markedTowerRefinedSourceLiteralWholeWDividedGroup second size marks em sigma sing j depth)
          (List.range size)) (List.range (marks-bitValue em+1))) (List.range (marks-bitValue em+1))
        (by
          intro sigma _ current
          apply marked_tower_level_state_flatMap_ENTIRE_congr
          intro j _ current
          apply marked_tower_level_state_flatMap_ENTIRE_congr
          intro sing _ current
          exact marked_tower_refined_source_literal_program_ENTIRE_W_group_domain first second same _ _ _ _ _ _ _ current) cache
      rw [loop]
    · rfl
  · rfl

/-- Literal Python W loop: no outer marks<=size test. The own-mark
condition encodes the genuinely empty signed range when em and marks=0. -/
noncomputable def markedTowerRefinedSourceLiteralProgramWOut
    (query : MarkedTowerRefinedSourceLiteralCallerWQuery F G K V) (size marks : Nat) (em : Bool)
    (depth : Nat) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature×MarkedTowerRefinedSourceLiteralCallerContext F G K V :=
  if bitValue em≤marks then
    let run := markedTowerLevelStateFlatMap (fun sigma =>
      markedTowerLevelStateFlatMap (fun j => markedTowerLevelStateFlatMap (fun sing =>
        markedTowerRefinedSourceLiteralWholeWDividedGroup query size marks em sigma sing j depth)
        (List.range size)) (List.range (marks-bitValue em+1))) (List.range (marks-bitValue em+1)) cache
    (weightedTableCoalesce run.1,run.2)
  else ([],cache)

theorem marked_tower_refined_source_literal_program_ENTIRE_W_out_guard_agreement
    (query : MarkedTowerRefinedSourceLiteralCallerWQuery F G K V) (size marks : Nat) (within : marks≤size)
    (em : Bool) (depth : Nat) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    markedTowerRefinedSourceLiteralProgramWOut query size marks em depth cache=
      markedTowerRefinedSourceLiteralWholeWOut query size marks em depth cache := by
  simp only [markedTowerRefinedSourceLiteralWholeWOut,ite_eq_left within,markedTowerRefinedSourceLiteralProgramWOut]

/-- Actual source W recursion and TT lookup/store use the unguarded
source outer loop. All helpers remain part of every recursive state. -/
noncomputable def markedTowerRefinedSourceLiteralProgramWFuel : Nat → MarkedTowerRefinedSourceLiteralCallerWQuery F G K V
  | 0,size,marks,em,depth,cache =>
    ((markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt).getD [],cache)
  | fuel+1,size,marks,em,depth,cache =>
    match markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt with
    | some table => (table,cache)
    | none =>
      let run := markedTowerRefinedSourceLiteralProgramWOut (markedTowerRefinedSourceLiteralProgramWFuel fuel) size marks em depth cache
      (run.1,markedTowerRefinedSourceLiteralWholeStoreW (size,marks,em,depth) run.1 run.2)

noncomputable def markedTowerRefinedSourceLiteralProgramW : MarkedTowerRefinedSourceLiteralCallerWQuery F G K V :=
  fun size marks em depth => markedTowerRefinedSourceLiteralProgramWFuel (size+1) size marks em depth

/-- Exact complete source/mathematical state equality on every admissible
W input, including arbitrary caches and arbitrary fuel. Child call budgets
are derived above from the actual loop, not an assumed tree grammar. -/
theorem marked_tower_refined_source_literal_program_ENTIRE_W_fuel_state_agreement
    (fuel size marks : Nat) (within : marks≤size) (em : Bool) (depth : Nat)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    markedTowerRefinedSourceLiteralProgramWFuel fuel size marks em depth cache=
      markedTowerRefinedSourceLiteralWholeWFuel fuel size marks em depth cache := by
  induction fuel generalizing size marks em depth cache with
  | zero => rfl
  | succ fuel ih =>
    cases found : markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt with
    | some table => simp only [markedTowerRefinedSourceLiteralProgramWFuel,markedTowerRefinedSourceLiteralWholeWFuel,found]
    | none =>
      have same : MarkedTowerRefinedSourceLiteralBudgetQueryAgreement
          (markedTowerRefinedSourceLiteralProgramWFuel fuel) (markedTowerRefinedSourceLiteralWholeWFuel fuel) :=
        fun sz mk bound flag level current => ih sz mk bound flag level current
      have out := (marked_tower_refined_source_literal_program_ENTIRE_W_out_guard_agreement
        (markedTowerRefinedSourceLiteralProgramWFuel fuel) size marks within em depth cache).trans
          (marked_tower_refined_source_literal_program_ENTIRE_W_out_domain _ _ same size marks em depth cache)
      simp only [markedTowerRefinedSourceLiteralProgramWFuel,markedTowerRefinedSourceLiteralWholeWFuel,found]
      rw [out]

theorem marked_tower_refined_source_literal_program_ENTIRE_W_state_agreement
    (size marks : Nat) (within : marks≤size) (em : Bool) (depth : Nat)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    markedTowerRefinedSourceLiteralProgramW size marks em depth cache=
      markedTowerRefinedSourceLiteralWholeW size marks em depth cache :=
  marked_tower_refined_source_literal_program_ENTIRE_W_fuel_state_agreement (size+1) size marks within em depth cache

/-- Whole actual child-source execution agrees in its table AND entire
state, on arbitrary parent budgets, because every issued W call was proved
admissible. This closes the source-budget bridge for recursive callers. -/
theorem marked_tower_refined_source_literal_program_ENTIRE_children_state_agreement
    (depth : Nat) (inputs : List (Nat×Bool)) (size proper free : Nat)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    markedTowerRefinedSourceLiteralWholeChildren markedTowerRefinedSourceLiteralProgramW depth inputs size proper free cache=
      markedTowerRefinedSourceLiteralWholeChildren markedTowerRefinedSourceLiteralWholeW depth inputs size proper free cache :=
  marked_tower_refined_source_literal_program_ENTIRE_children_domain _ _
    (fun sz mk bound flag level current => marked_tower_refined_source_literal_program_ENTIRE_W_state_agreement sz mk bound flag level current)
    depth inputs size proper free cache

/-- Every reachable source W result has the original all-order graph
dictionary and preserved full-cache invariant, by exact state agreement. -/
theorem marked_tower_refined_source_literal_program_ENTIRE_W_execution
    (size marks : Nat) (within : marks≤size) (em : Bool) (depth : Nat) (positive : 0<depth)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedSourceLiteralProgramW size marks em depth cache).1 consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume) ∧
      MarkedTowerRefinedSourceLiteralCallerModels (markedTowerRefinedSourceLiteralProgramW size marks em depth cache).2 := by
  rw [marked_tower_refined_source_literal_program_ENTIRE_W_state_agreement size marks within]
  exact marked_tower_refined_source_literal_whole_W_ENTIRE_execution size marks em depth positive cache valid

/-- Complete original child-source dictionary and whole cache state for
ACTUAL unguarded source W calls. All input domains follow from the loop;
there is no extra parent budget or grammar premise. -/
theorem marked_tower_refined_source_literal_program_ENTIRE_children_execution
    (depth : Nat) (inputs : List (Nat×Bool)) (size proper free : Nat)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedSourceLiteralWholeChildren markedTowerRefinedSourceLiteralProgramW depth inputs size proper free cache).1 consume=
      weightedTableObservation (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW
        depth inputs size proper free) consume) ∧
      MarkedTowerRefinedSourceLiteralCallerModels
        (markedTowerRefinedSourceLiteralWholeChildren markedTowerRefinedSourceLiteralProgramW depth inputs size proper free cache).2 := by
  rw [marked_tower_refined_source_literal_program_ENTIRE_children_state_agreement]
  exact marked_tower_refined_source_literal_whole_children_ENTIRE_execution markedTowerRefinedSourceLiteralWholeW (size+1)
    (marked_tower_refined_source_literal_whole_W_ENTIRE_callback_models _) depth inputs size proper free (by omega) cache valid

theorem marked_tower_refined_source_literal_program_ENTIRE_W_original_graph_output_fiber
    (size marks : Nat) (within : marks≤size) (em : Bool) (depth : Nat) (positive : 0<depth)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache)
    (wanted : MarkedTowerRefinedSourceSignature) :
    weightedTableLookup (markedTowerRefinedSourceLiteralProgramW size marks em depth cache).1 wanted=
      if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
        ((if em then 1 else size-marks : Nat) : Int)*
          (finiteCardinality ⟨subtypeListing (markedTowerNumericHierarchyGraphDataListing (size,marks,em) depth)
            (fun data => markedTowerNumericHierarchyGraphDataSignature (size,marks,em) depth data=wanted)⟩ : Int)
      else 0 := by
  rw [marked_tower_refined_source_literal_program_ENTIRE_W_state_agreement size marks within]
  exact marked_tower_refined_source_literal_whole_W_ENTIRE_original_graph_output_fiber size marks em depth positive cache valid wanted

noncomputable def markedTowerRefinedSourceLiteralCallerRQuery (m j sig : Nat)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    FiniteWeightedTable MarkedTowerRefinedROrbitKey×MarkedTowerRefinedSourceLiteralCallerContext F G K V :=
  let run := markedTowerRefinedSourceLiteralFullRQuery m j sig cache.toCache cache.helpers
  (run.1,{toCache:=run.2.1,helpers:=run.2.2})

theorem marked_tower_refined_source_literal_program_ENTIRE_R_dictionary
    (m j sig : Nat) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    let run := markedTowerRefinedSourceLiteralCallerRQuery m j sig cache
    MarkedTowerRefinedSourceRawSignedRCorrect (m,j,sig) run.1 ∧
      MarkedTowerRefinedSourceLiteralCallerModels run.2 ∧ run.2.tt=cache.tt ∧ run.2.orbits.dM=cache.orbits.dM :=
  marked_tower_refined_source_literal_orbit_ENTIRE_full_R_execution m j sig cache.toCache cache.helpers valid

noncomputable def markedTowerRefinedSourceLiteralProgramRItem {F G K V : Type} (size proper free : Nat) (factor : Int)
    (entry : MarkedTowerRefinedROrbitKey × Int) (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedSourceLiteralCallerContext F G K V) :=
  let run := markedTowerRefinedSourceLiteralWholeChildren markedTowerRefinedSourceLiteralProgramW 0
    (entry.1.1.map (fun target => (target,false))) size proper free cache
  (weightedTableScale entry.2 (weightedTableScale factor
    (weightedTablePushforward (markedTowerRefinedRootDegreeMerge entry.1.2) run.1)),run.2)


noncomputable def markedTowerRefinedSourceLiteralProgramRChildrenNumerator {F G K V : Type}
    (m J sigma size proper free : Nat) (factor : Nat) (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedSourceLiteralCallerContext F G K V) :=
  let called := markedTowerRefinedSourceLiteralCallerRQuery m J sigma cache
  let current := called.2
  if factor=0 then ([],current) else
    let run := markedTowerLevelStateFlatMap (markedTowerRefinedSourceLiteralProgramRItem size proper free (factor : Int)) called.1 current
    (weightedTableCoalesce run.1,run.2)


theorem marked_tower_refined_source_literal_program_R_item_ENTIRE_execution
    (size proper free : Nat) (factor : Int) (entry : MarkedTowerRefinedROrbitKey × Int)
    (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedSourceLiteralProgramRItem size proper free factor entry cache).1 consume=
      weightedTableObservation (weightedTableScale entry.2 (weightedTableScale factor
        (weightedTablePushforward (markedTowerRefinedRootDegreeMerge entry.1.2)
          (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW 0
            (entry.1.1.map (fun target => (target,false))) size proper free)))) consume ∧
    MarkedTowerRefinedSourceLiteralCallerModels (markedTowerRefinedSourceLiteralProgramRItem size proper free factor entry cache).2 := by
  have run := marked_tower_refined_source_literal_program_ENTIRE_children_execution 0
    (entry.1.1.map (fun target => (target,false))) size proper free cache valid
  exact ⟨by
    unfold markedTowerRefinedSourceLiteralProgramRItem
    simp only [weighted_table_scale_observation,weighted_table_pushforward_observation,run.1],run.2⟩


theorem marked_tower_refined_source_literal_program_R_children_numerator_ENTIRE_positive_execution
    (m J sigma size proper free factor : Nat) (positive : 0<m) (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V))
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedSourceLiteralProgramRChildrenNumerator m J sigma size proper free factor cache).1 consume=
      (factor : Int)*weightedTableObservation
        (markedTowerRefinedRChildrenNumerator markedTowerNumericMixedEntryHierarchyGraphW
          m J sigma size proper free markedTowerRefinedOrbitColdCache) consume) ∧
    MarkedTowerRefinedSourceLiteralCallerModels
      (markedTowerRefinedSourceLiteralProgramRChildrenNumerator m J sigma size proper free factor cache).2 := by
  let called := markedTowerRefinedSourceLiteralCallerRQuery m J sigma cache
  let current := called.2
  have queried := marked_tower_refined_source_literal_program_ENTIRE_R_dictionary m J sigma cache valid
  have correct := queried.1
  unfold MarkedTowerRefinedSourceRawSignedRCorrect at correct
  rw [ite_eq_right (Nat.ne_of_gt positive)] at correct
  have models : MarkedTowerRefinedSourceLiteralCallerModels current := queried.2.1
  have native := marked_tower_refined_R_orbit_cached_ENTIRE_dictionary m J sigma
    markedTowerRefinedOrbitColdCache marked_tower_refined_orbit_ENTIRE_cold_models
  have bridge : ∀ consume,weightedTableObservation called.1 consume=
      weightedTableObservation (markedTowerRefinedROrbitCached m J sigma markedTowerRefinedOrbitColdCache).1 consume :=
    marked_tower_source_table_ENTIRE_permutation_observation _ _ (correct.trans native.1.symm)
  by_cases zero : factor=0
  · simp only [markedTowerRefinedSourceLiteralProgramRChildrenNumerator,zero,ite_true,Int.natCast_zero,Int.zero_mul]
    exact ⟨fun _ => by trivial,models⟩
  · let visit := markedTowerRefinedSourceLiteralProgramRItem (F:=F) (G:=G) (K:=K) (V:=V) size proper free (factor : Int)
    have loop : ∀ consume,weightedTableObservation
        (markedTowerLevelStateFlatMap visit called.1 current).1 consume=
        (factor : Int)*weightedTableObservation (markedTowerRefinedRChildrenNumerator
          markedTowerNumericMixedEntryHierarchyGraphW m J sigma size proper free markedTowerRefinedOrbitColdCache) consume ∧
        MarkedTowerRefinedSourceLiteralCallerModels (markedTowerLevelStateFlatMap visit called.1 current).2 := by
      intro consume
      have run := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedSourceLiteralCallerModels visit
        (fun entry => weightedTableScale entry.2 (weightedTableScale (factor : Int)
          (weightedTablePushforward (markedTowerRefinedRootDegreeMerge entry.1.2)
            (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW 0
              (entry.1.1.map (fun target => (target,false))) size proper free))))
        consume called.1 (fun entry _ state stateValid =>
          marked_tower_refined_source_literal_program_R_item_ENTIRE_execution size proper free (factor : Int) entry state stateValid consume)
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
    simp only [markedTowerRefinedSourceLiteralProgramRChildrenNumerator,ite_eq_right zero]
    exact ⟨fun consume => (weighted_table_coalesce_observation _ consume).trans (loop consume).1,
      (loop (fun _ => 0)).2⟩


/-- Actual all-m source R contribution: the genuine zero order is empty,
while positive orders have the original full physical numerator. Cache
effects remain the actual source effects in BOTH branches. -/
theorem marked_tower_refined_source_literal_program_R_children_numerator_ENTIRE_execution
    (m J sigma size proper free factor : Nat) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedSourceLiteralProgramRChildrenNumerator m J sigma size proper free factor cache).1 consume=
      if m=0 then 0 else (factor:Int)*weightedTableObservation
        (markedTowerRefinedRChildrenNumerator markedTowerNumericMixedEntryHierarchyGraphW
          m J sigma size proper free markedTowerRefinedOrbitColdCache) consume) ∧
      MarkedTowerRefinedSourceLiteralCallerModels
        (markedTowerRefinedSourceLiteralProgramRChildrenNumerator m J sigma size proper free factor cache).2 := by
  by_cases zero : m=0
  · subst m
    have queried := marked_tower_refined_source_literal_program_ENTIRE_R_dictionary 0 J sigma cache valid
    have empty : (markedTowerRefinedSourceLiteralCallerRQuery 0 J sigma cache).1=[] := by
      simpa only [MarkedTowerRefinedSourceRawSignedRCorrect,ite_true] using queried.1
    dsimp only [markedTowerRefinedSourceLiteralProgramRChildrenNumerator]
    rw [empty]
    split <;> exact ⟨fun _ => rfl,queried.2.1⟩
  · have positive : 0<m := by omega
    simpa only [ite_eq_right zero] using
      marked_tower_refined_source_literal_program_R_children_numerator_ENTIRE_positive_execution
        m J sigma size proper free factor positive cache valid

universe literalProgramGraphU

/-- Actual unguarded source W calls, source signed R and seven-helper
state count EVERY original physical outer graph/free-word consumer. -/
theorem marked_tower_refined_source_literal_program_R_children_numerator_ENTIRE_physical_consumer
    {C : Type literalProgramGraphU} {h : C} (vertices : FiniteListing C) {marks children : C → Prop}
    (colors : LevelSlotColorSpec h marks children none)
    (size proper free factor : Nat) (exhaust : size=free+proper)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedSourceLiteralProgramRChildrenNumerator vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) size proper free factor cache).1 consume=
      (factor:Int)*
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) none).elements.map (fun graph =>
        weightedTableObservation
          (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW 0
            (markedTowerFlatRefinedChildWord vertices graph.val h children none) size proper free)
          (fun child => consume (sortedMassList
            (((markedTowerFlatRefinedFreeWord vertices graph.val h (fun a => marks a ∨ children a) none).map Prod.fst)++child.2.2))))).sum := by
  have positive := finite_listing_positive vertices h
  rw [(marked_tower_refined_source_literal_program_R_children_numerator_ENTIRE_positive_execution _ _ _ _ _ _ _ positive cache valid).1,
    marked_tower_refined_R_children_numerator_ENTIRE_physical_consumer vertices colors size proper free exhaust
      _ markedTowerRefinedOrbitColdCache marked_tower_refined_orbit_ENTIRE_cold_models consume]

/-- Full original independent graph-source census for the SAME actual
R/children/W execution, including all label factors and child choices. -/
theorem marked_tower_refined_source_literal_program_R_children_numerator_ENTIRE_original_graph_source_census
    {C : Type literalProgramGraphU} {h : C} (vertices : FiniteListing C) {marks children : C → Prop}
    (colors : LevelSlotColorSpec h marks children none)
    (size proper free factor : Nat) (exhaust : size=free+proper)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedSourceLiteralProgramRChildrenNumerator vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) size proper free factor cache).1 consume=
      (factor:Int)*
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) none).elements.map (fun graph =>
        ((markedTowerNumericWChildRowIteration
          (markedTowerFlatRefinedChildWord vertices graph.val h children none).length size proper).map (fun rows =>
          (markedTowerRefinedOrderedGraphChildrenLabelFactor rows free proper:Int)*
            markedTowerRefinedOrderedGraphChildrenSourceObservation 0 rows
              (markedTowerFlatRefinedChildWord vertices graph.val h children none) (markedTowerRefinedChildrenZero 0)
              (fun child => consume (sortedMassList
                (((markedTowerFlatRefinedFreeWord vertices graph.val h (fun a => marks a ∨ children a) none).map Prod.fst)++child.2.2))))).sum)).sum ∧
    MarkedTowerRefinedSourceLiteralCallerModels (markedTowerRefinedSourceLiteralProgramRChildrenNumerator vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) size proper free factor cache).2 := by
  refine ⟨?_,(marked_tower_refined_source_literal_program_R_children_numerator_ENTIRE_execution _ _ _ _ _ _ _ cache valid).2⟩
  rw [marked_tower_refined_source_literal_program_R_children_numerator_ENTIRE_physical_consumer vertices colors size proper free factor exhaust cache valid consume]
  apply congrArg (fun total : Int => (factor:Int)*total)
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  exact marked_tower_refined_children_DP_ENTIRE_original_graph_source_census _ _ _ _ _ _

theorem marked_tower_refined_source_literal_program_W_fuel_ENTIRE_hit
    (fuel size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (table : FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (hit : markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt=some table) :
    markedTowerRefinedSourceLiteralProgramWFuel fuel size marks em depth cache=(table,cache) := by
  cases fuel <;> simp only [markedTowerRefinedSourceLiteralProgramWFuel,hit,Option.getD_some]

theorem marked_tower_refined_source_literal_program_W_ENTIRE_stored
    (size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    let run := markedTowerRefinedSourceLiteralProgramW size marks em depth cache
    markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) run.2.tt=some run.1 := by
  cases hit : markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt with
  | some table => simp only [markedTowerRefinedSourceLiteralProgramW,markedTowerRefinedSourceLiteralProgramWFuel,hit]
  | none =>
    simp only [markedTowerRefinedSourceLiteralProgramW,markedTowerRefinedSourceLiteralProgramWFuel,hit]
    let run := markedTowerRefinedSourceLiteralProgramWOut (markedTowerRefinedSourceLiteralProgramWFuel size) size marks em depth cache
    have assigned := marked_tower_namespace_ENTIRE_assignment markedTowerRefinedDegreeWSelect
      (fun entry => MarkedTowerRefinedDegreeTTEntry.wd (K:=K) (V:=V) entry.1 entry.2) (fun _ => rfl)
      (size,marks,em,depth) run.1 run.2.tt
    have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedDegreeWSelect (size,marks,em,depth)
      (markedTowerRefinedSourceLiteralWholeStoreW (size,marks,em,depth) run.1 run.2).tt
    exact lookup.trans ((congrArg (markedTowerSourceMemoFind (size,marks,em,depth)) assigned).trans
      (marked_tower_source_memo_ENTIRE_stored_find _ _ _))

theorem marked_tower_refined_source_literal_program_W_ENTIRE_repeat
    (size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    let run := markedTowerRefinedSourceLiteralProgramW size marks em depth cache
    markedTowerRefinedSourceLiteralProgramW size marks em depth run.2=(run.1,run.2) :=
  marked_tower_refined_source_literal_program_W_fuel_ENTIRE_hit (size+1) size marks em depth _ _
    (marked_tower_refined_source_literal_program_W_ENTIRE_stored size marks em depth cache)

end ReducibleFlow.Formal

-- FR623: actual source root/public execution, derived positive R orders, scheduled J! assertions, complete original graph census and full helper-bearing cache contracts.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
variable {F G K V : Type}

noncomputable def markedTowerRootSourceLiteralProgramRowsGroupNumerator {F G K V : Type}
    (plain proper sigma j sing : Nat) (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedSourceLiteralCallerContext F G K V) :=
  if proper-sigma<j then ([],cache) else
    if plain+proper-sigma-sing<2*j then ([],cache) else
      markedTowerRefinedSourceLiteralProgramRChildrenNumerator (1+sigma+sing+j) j sigma
        (plain+proper-sigma-sing) (proper-sigma) (plain-sing) (Binomial plain sing*Binomial proper sigma) cache


noncomputable def markedTowerRootSourceLiteralProgramRowsDividedGroup {F G K V : Type}
    (plain proper sigma j sing : Nat) (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedSourceLiteralCallerContext F G K V) :=
  let run := markedTowerRootSourceLiteralProgramRowsGroupNumerator plain proper sigma j sing cache
  ((weightedTableCoalesce run.1).map (fun entry => (entry.1,entry.2/(Factorial j : Int))),run.2)


noncomputable def markedTowerRootSourceLiteralProgramRowsFlat {F G K V : Type}
    (plain proper : Nat) (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedSourceLiteralCallerContext F G K V) :=
  let run := markedTowerRefinedSourceLiteralCallerRQuery (plain+proper+1) 0 proper cache
  (weightedTablePushforward Prod.snd run.1,run.2)


noncomputable def markedTowerRootSourceLiteralProgramRowsPositive {F G K V : Type}
    (plain proper : Nat) (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedSourceLiteralCallerContext F G K V) :=
  markedTowerLevelStateFlatMap (fun row : Nat×Nat×Nat =>
    markedTowerRootSourceLiteralProgramRowsDividedGroup plain proper row.1 row.2.1 row.2.2)
    (markedTowerRootSourceGroups plain proper) cache


noncomputable def markedTowerRootSourceLiteralProgramRowsMiss {F G K V : Type}
    (plain proper : Nat) (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedSourceLiteralCallerContext F G K V) :=
  let flat := markedTowerRootSourceLiteralProgramRowsFlat plain proper cache
  let nonflat := markedTowerRootSourceLiteralProgramRowsPositive plain proper flat.2
  (weightedTableCompact (flat.1++nonflat.1),nonflat.2)


/-- The two source root branches issue strictly positive R orders. -/
theorem marked_tower_refined_source_literal_program_root_ENTIRE_issued_R_positive
    (plain proper sigma sing j : Nat) : 0<plain+proper+1 ∧ 0<1+sigma+sing+j := by omega

/-- Values agree with the protected full original evaluator; the actual
source runs its own helper-bearing cache and preserves its models. -/
theorem marked_tower_refined_source_literal_program_root_ENTIRE_group_numerator
    (plain proper sigma j sing : Nat)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRootSourceLiteralProgramRowsGroupNumerator plain proper sigma j sing cache).1 consume=
      weightedTableObservation (markedTowerRootSourceRawWholeRowsGroupNumerator plain proper sigma j sing
        (markedTowerRefinedShapeFullColdContext F G K V)).1 consume ∧
      MarkedTowerRefinedSourceLiteralCallerModels (markedTowerRootSourceLiteralProgramRowsGroupNumerator plain proper sigma j sing cache).2 := by
  unfold markedTowerRootSourceLiteralProgramRowsGroupNumerator markedTowerRootSourceRawWholeRowsGroupNumerator
  by_cases marks : proper-sigma<j
  · simp only [ite_eq_left marks];exact ⟨trivial,valid⟩
  · simp only [ite_eq_right marks]
    by_cases size : plain+proper-sigma-sing<2*j
    · simp only [ite_eq_left size];exact ⟨trivial,valid⟩
    · simp only [ite_eq_right size]
      have actual := marked_tower_refined_source_literal_program_R_children_numerator_ENTIRE_positive_execution
        (1+sigma+sing+j) j sigma (plain+proper-sigma-sing) (proper-sigma) (plain-sing)
        (Binomial plain sing*Binomial proper sigma) (by omega) cache valid
      have original := marked_tower_refined_source_raw_whole_R_children_numerator_ENTIRE_execution
        (1+sigma+sing+j) j sigma (plain+proper-sigma-sing) (proper-sigma) (plain-sing)
        (Binomial plain sing*Binomial proper sigma) (markedTowerRefinedShapeFullColdContext F G K V)
        (marked_tower_refined_source_raw_recursive_full_ENTIRE_cold_models F G K V)
      exact ⟨(actual.1 consume).trans (original.1 consume).symm,actual.2⟩

theorem marked_tower_refined_source_literal_program_root_ENTIRE_flat
    (plain proper : Nat) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRootSourceLiteralProgramRowsFlat plain proper cache).1 consume=
      weightedTableObservation (markedTowerRefinedRootFlatDegreeBoundary (plain+proper+1) proper markedTowerRefinedOrbitColdCache).1 consume ∧
      MarkedTowerRefinedSourceLiteralCallerModels (markedTowerRootSourceLiteralProgramRowsFlat plain proper cache).2 := by
  have run := marked_tower_refined_source_literal_program_ENTIRE_R_dictionary (plain+proper+1) 0 proper cache valid
  have correct := run.1
  unfold MarkedTowerRefinedSourceRawSignedRCorrect at correct
  rw [ite_eq_right (show plain+proper+1≠0 by omega)] at correct
  have native := marked_tower_refined_R_orbit_cached_ENTIRE_dictionary (plain+proper+1) 0 proper
    markedTowerRefinedOrbitColdCache marked_tower_refined_orbit_ENTIRE_cold_models
  refine ⟨?_,run.2.1⟩
  unfold markedTowerRootSourceLiteralProgramRowsFlat markedTowerRefinedRootFlatDegreeBoundary
  simp only [weighted_table_pushforward_observation]
  exact marked_tower_source_table_ENTIRE_permutation_observation _ _ (correct.trans native.1.symm) _

theorem marked_tower_refined_source_literal_program_root_ENTIRE_group_divisible
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (sigma j sing : Nat)
    (sigmaBound : sigma≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (arityBound : j≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    (Factorial j : Int)∣weightedTableObservation
      (markedTowerRootSourceLiteralProgramRowsGroupNumerator plain proper sigma j sing cache).1 consume := by
  dsimp only
  rw [(marked_tower_refined_source_literal_program_root_ENTIRE_group_numerator _ _ sigma j sing cache valid consume).1]
  exact marked_tower_root_R_ENTIRE_source_raw_whole_rows_full_group_divisible vertices header marks sigma j sing
    sigmaBound arityBound (markedTowerRefinedShapeFullColdContext F G K V)
    (marked_tower_refined_source_raw_recursive_full_ENTIRE_cold_models F G K V) consume

theorem marked_tower_refined_source_literal_program_root_ENTIRE_divided_group
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (sigma j sing : Nat)
    (sigmaBound : sigma≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (arityBound : j≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRootSourceLiteralProgramRowsDividedGroup plain proper sigma j sing cache
    weightedTableObservation run.1 consume=
      markedTowerRootSourceGuardedGroupObservation plain proper sigma j sing markedTowerRefinedOrbitColdCache consume ∧
      MarkedTowerRefinedSourceLiteralCallerModels run.2 := by
  dsimp only
  have bridge := marked_tower_refined_source_literal_program_root_ENTIRE_group_numerator
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma j sing cache valid consume
  have original := marked_tower_root_R_ENTIRE_source_raw_whole_guarded_rows_full_group_observation
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma j sing sigmaBound
    (markedTowerRefinedShapeFullColdContext F G K V)
    (marked_tower_refined_source_raw_recursive_full_ENTIRE_cold_models F G K V) consume
  refine ⟨?_,bridge.2⟩
  unfold markedTowerRootSourceLiteralProgramRowsDividedGroup
  rw [marked_tower_refined_ENTIRE_exact_quotient_observation _
    (marked_tower_source_table_coalesce_ENTIRE_unique _) _
    (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (factorial_positive _)))
    (fun key => by
      unfold weightedTableLookup
      rw [weighted_table_coalesce_observation]
      exact marked_tower_refined_source_literal_program_root_ENTIRE_group_divisible vertices header marks sigma j sing
        sigmaBound arityBound cache valid _) consume,weighted_table_coalesce_observation,bridge.1]
  exact original.1

theorem marked_tower_refined_source_literal_program_root_ENTIRE_positive
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache)
    (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRootSourceLiteralProgramRowsPositive plain proper cache
    weightedTableObservation run.1 consume=
      markedTowerRootSourceGuardedPositiveObservation plain proper markedTowerRefinedOrbitColdCache consume ∧
      MarkedTowerRefinedSourceLiteralCallerModels run.2 := by
  dsimp only
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  let groups := markedTowerRootSourceGroups plain proper
  let visit := fun row : Nat×Nat×Nat =>
    markedTowerRootSourceLiteralProgramRowsDividedGroup (F:=F) (G:=G) (K:=K) (V:=V) plain proper row.1 row.2.1 row.2.2
  let reference := markedTowerRefinedSourceLiteralCallerCold F G K V
  have referenceValid := marked_tower_refined_source_literal_caller_ENTIRE_cold_models F G K V
  have correct : ∀ row∈groups,∀ state,MarkedTowerRefinedSourceLiteralCallerModels state →
      weightedTableObservation (visit row state).1 consume=
        weightedTableObservation (visit row reference).1 consume ∧
        MarkedTowerRefinedSourceLiteralCallerModels (visit row state).2 := by
    intro row member state stateValid
    have bounds := marked_tower_root_R_ENTIRE_source_group_bounds plain proper row member
    have first := marked_tower_refined_source_literal_program_root_ENTIRE_divided_group vertices header marks row.1 row.2.1 row.2.2
      bounds.1 bounds.2.2.1 state stateValid consume
    have second := marked_tower_refined_source_literal_program_root_ENTIRE_divided_group vertices header marks row.1 row.2.1 row.2.2
      bounds.1 bounds.2.2.1 reference referenceValid consume
    exact ⟨first.1.trans second.1.symm,first.2⟩
  have run := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedSourceLiteralCallerModels visit
    (fun row => (visit row reference).1) consume groups correct cache valid
  refine ⟨run.1.trans ?_,run.2⟩
  rw [weighted_table_ENTIRE_flat_map_observation]
  calc
    _=(groups.map (fun row => markedTowerRootSourceGuardedGroupObservation plain proper
        row.1 row.2.1 row.2.2 markedTowerRefinedOrbitColdCache consume)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro row member
      have bounds := marked_tower_root_R_ENTIRE_source_group_bounds plain proper row member
      exact (marked_tower_refined_source_literal_program_root_ENTIRE_divided_group vertices header marks row.1 row.2.1 row.2.2
        bounds.1 bounds.2.2.1 reference referenceValid consume).1
    _=markedTowerRootSourceGuardedPositiveObservation plain proper markedTowerRefinedOrbitColdCache consume := by
      simp only [groups,markedTowerRootSourceGroups,flat_map_weight_sum_integer,
        List.map_map,Function.comp_def,markedTowerRootSourceGuardedPositiveObservation]


theorem marked_tower_refined_source_literal_program_root_ENTIRE_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache)
    (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRootSourceLiteralProgramRowsMiss plain proper cache
    weightedTableObservation run.1 consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val))).sum ∧
      MarkedTowerRefinedSourceLiteralCallerModels run.2 := by
  dsimp only
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  have flat := marked_tower_refined_source_literal_program_root_ENTIRE_flat plain proper cache valid consume
  have nonflat := marked_tower_refined_source_literal_program_root_ENTIRE_positive vertices header marks
    (markedTowerRootSourceLiteralProgramRowsFlat plain proper cache).2 flat.2 consume
  refine ⟨?_,nonflat.2⟩
  unfold markedTowerRootSourceLiteralProgramRowsMiss
  rw [weighted_table_compact_observation,weighted_table_observation_append,flat.1,nonflat.1]
  exact (marked_tower_root_R_ENTIRE_flat_first_guarded_source_original_graph_census vertices header marks markedTowerRefinedOrbitColdCache
    marked_tower_refined_orbit_ENTIRE_cold_models consume).symm


theorem marked_tower_refined_source_literal_program_root_ENTIRE_original_output_fiber
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache)
    (wanted : List Nat) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    weightedTableLookup (markedTowerRootSourceLiteralProgramRowsMiss plain proper cache).1 wanted=
      (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
        (fun graph => markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val=wanted)⟩ : Int) :=
  (marked_tower_refined_source_literal_program_root_ENTIRE_original_graph_census vertices header marks cache valid _).1.trans
    (finite_listing_indicator_count_integer _ _)


theorem marked_tower_refined_source_literal_program_root_ENTIRE_group_divmod
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (sigma j sing : Nat)
    (sigmaBound : sigma≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (arityBound : j≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache)
    (wanted : List Nat) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let numerator := weightedTableLookup (markedTowerRootSourceLiteralProgramRowsGroupNumerator plain proper sigma j sing cache).1 wanted
    (Factorial j : Int)*weightedTableLookup
      (markedTowerRootSourceLiteralProgramRowsDividedGroup plain proper sigma j sing cache).1 wanted=numerator ∧
      numerator%(Factorial j : Int)=0 := by
  dsimp only
  have divisible := marked_tower_refined_source_literal_program_root_ENTIRE_group_divisible vertices header marks sigma j sing
    sigmaBound arityBound cache valid (fun word => if word=wanted then 1 else 0)
  change (Factorial j : Int)∣weightedTableLookup _ wanted at divisible
  constructor
  · unfold markedTowerRootSourceLiteralProgramRowsDividedGroup
    rw [marked_tower_source_table_ENTIRE_map_weights_lookup _
      (marked_tower_source_table_coalesce_ENTIRE_unique _) (fun weight => weight/(Factorial j : Int)) (Int.zero_ediv _) wanted]
    unfold weightedTableLookup
    rw [weighted_table_coalesce_observation]
    exact Int.mul_ediv_cancel' divisible
  · obtain ⟨multiple,same⟩ := divisible
    rw [same]
    exact Int.mul_emod_right _ _


theorem marked_tower_refined_source_literal_program_root_ENTIRE_cache_models
    (plain proper : Nat) (cache : (MarkedTowerRefinedSourceLiteralCallerContext F G K V)) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    MarkedTowerRefinedSourceLiteralCallerModels (markedTowerRootSourceLiteralProgramRowsMiss plain proper cache).2 := by
  have flat := marked_tower_refined_source_literal_program_root_ENTIRE_flat plain proper cache valid (fun _ => 0)
  have loop := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedSourceLiteralCallerModels
    (fun row : Nat×Nat×Nat => markedTowerRootSourceLiteralProgramRowsDividedGroup plain proper row.1 row.2.1 row.2.2)
    (fun _ => []) (fun _ => 0) (markedTowerRootSourceGroups plain proper)
    (by
      intro row member state stateValid
      have bound := marked_tower_root_R_ENTIRE_source_group_bounds plain proper row member
      refine ⟨?_,?_⟩
      · simp [weightedTableObservation,sum_map_zero_integer]
      · exact (marked_tower_refined_source_literal_program_root_ENTIRE_group_numerator
          plain proper row.1 row.2.1 row.2.2 state stateValid (fun _ => 0)).2)
    (markedTowerRootSourceLiteralProgramRowsFlat plain proper cache).2 flat.2
  exact loop.2

/-- Literal state selector for an already loaded disk or the actual absent-file
case. JSON/path/tuple/int parsing remains a separate source gate. -/
noncomputable def markedTowerRefinedSourceLiteralProgramStoreClosed {F G K V : Type}
    (key : Int×Int) (table : FiniteWeightedTable (List Int)) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    MarkedTowerRefinedSourceLiteralCallerContext F G K V :=
  {cache with tt := (markedTowerNamespaceStore markedTowerRefinedDegreeClosedSelect
    (fun entry => .closed entry.1 entry.2) key table cache.tt)}

noncomputable def markedTowerRefinedSourceLiteralProgramDiskLoad {F G K V : Type} (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    MarkedTowerDegreeDisk×MarkedTowerRefinedSourceLiteralCallerContext F G K V :=
  match markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect () cache.tt with
  | some disk => (disk,cache)
  | none => ([],{cache with tt := (markedTowerNamespaceStore markedTowerRefinedDegreeDiskSelect
      (fun entry => .disk entry.2) () [] cache.tt)})

noncomputable def markedTowerRefinedSourceLiteralProgramPublicDegreeMiss {F G K V : Type} (n s : Int)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    FiniteWeightedTable (List Int)×MarkedTowerRefinedSourceLiteralCallerContext F G K V :=
  let run := markedTowerRootSourceLiteralProgramRowsMiss (n-s).toNat (s-1).toNat cache
  (weightedTablePushforward (fun word => word.map Int.ofNat) run.1,run.2)


noncomputable def markedTowerRefinedSourceLiteralProgramPublicDegreeQuery {F G K V : Type} (n s : Int)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    Except (Int×Int) (FiniteWeightedTable (List Int))×MarkedTowerRefinedSourceLiteralCallerContext F G K V :=
  if s-1<1 ∨ n<s then (.error (n,s),cache) else
    match markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt with
    | some table => (.ok (markedTowerRefinedDegreeTableCopy table),cache)
    | none =>
      let loaded := markedTowerRefinedSourceLiteralProgramDiskLoad cache
      match markedTowerSourceMemoFind (n,s) loaded.1 with
      | some table => (.ok (markedTowerRefinedDegreeTableCopy table),{loaded.2 with tt := (
          markedTowerNamespaceStore markedTowerRefinedDegreeClosedSelect (fun entry => .closed entry.1 entry.2)
            (n,s) table loaded.2.tt)})
      | none =>
        let run := markedTowerRefinedSourceLiteralProgramPublicDegreeMiss n s loaded.2
        (.ok (markedTowerRefinedDegreeTableCopy run.1),{run.2 with tt := (
          markedTowerNamespaceStore markedTowerRefinedDegreeClosedSelect (fun entry => .closed entry.1 entry.2)
            (n,s) run.1 run.2.tt)})


theorem marked_tower_refined_source_literal_program_public_ENTIRE_closed_store_models
    (key : Int×Int) (table : FiniteWeightedTable (List Int)) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) (correct : MarkedTowerRefinedPublicDegreeTableCorrect key table) :
    MarkedTowerRefinedSourceLiteralCallerModels (markedTowerRefinedSourceLiteralProgramStoreClosed key table cache) := by
  have core := marked_tower_refined_public_degree_ENTIRE_closed_store_models key table
    (markedTowerRefinedShapeFullView (markedTowerRefinedSourceRawWarmView cache.toCache))
    (marked_tower_refined_shape_full_ENTIRE_core_models _ valid.1) correct
  exact ⟨⟨core.runtime,core.closed,core.disk,valid.groups⟩,valid.2⟩

theorem marked_tower_refined_source_literal_program_public_ENTIRE_closed_stored
    (key : Int×Int) (table : FiniteWeightedTable (List Int)) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect key
      (markedTowerRefinedSourceLiteralProgramStoreClosed key table cache).tt=some table :=
  (marked_tower_refined_public_degree_ENTIRE_closed_assignment key table
    (markedTowerRefinedShapeFullView cache.toCache)).2.2.2

theorem marked_tower_refined_source_literal_program_public_ENTIRE_disk_load_models
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    let run := markedTowerRefinedSourceLiteralProgramDiskLoad cache
    MarkedTowerSourceMemoModels MarkedTowerRefinedPublicDegreeTableCorrect run.1 ∧
      MarkedTowerRefinedSourceLiteralCallerModels run.2 := by
  have actual :
      (markedTowerRefinedSourceLiteralProgramDiskLoad cache).1=
        (markedTowerRefinedDegreeDiskLoad (markedTowerRefinedShapeFullView (markedTowerRefinedSourceRawWarmView cache.toCache))).1 ∧
      markedTowerRefinedShapeFullView (markedTowerRefinedSourceRawWarmView
        (markedTowerRefinedSourceLiteralProgramDiskLoad cache).2.toCache)=
        (markedTowerRefinedDegreeDiskLoad (markedTowerRefinedShapeFullView (markedTowerRefinedSourceRawWarmView cache.toCache))).2 ∧
      (markedTowerRefinedSourceLiteralProgramDiskLoad cache).2.orbits=cache.orbits := by
    unfold markedTowerRefinedSourceLiteralProgramDiskLoad markedTowerRefinedDegreeDiskLoad
    dsimp only [markedTowerRefinedShapeFullView,markedTowerRefinedSourceRawWarmView]
    cases markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect () cache.tt <;> exact ⟨rfl,rfl,rfl⟩
  have reference := marked_tower_refined_public_degree_ENTIRE_disk_load
    (markedTowerRefinedShapeFullView (markedTowerRefinedSourceRawWarmView cache.toCache))
    (marked_tower_refined_shape_full_ENTIRE_core_models _ valid.1)
  have core : MarkedTowerRefinedDegreeContextModels
      (markedTowerRefinedShapeFullView (markedTowerRefinedSourceRawWarmView
        (markedTowerRefinedSourceLiteralProgramDiskLoad cache).2.toCache)) := by
    rw [actual.2.1]
    exact reference.2.2.2.2
  refine ⟨actual.1.symm ▸ reference.2.2.2.1,⟨⟨core.runtime,core.closed,core.disk,?_⟩,?_⟩⟩
  · change MarkedTowerSourceMemoModels MarkedTowerRefinedShapeGroupsCorrect
      (markedTowerNamespaceView markedTowerRefinedShapeFFGroupsSelect
        (markedTowerRefinedSourceLiteralProgramDiskLoad cache).2.orbits.ff.dictionary)
    rw [actual.2.2]
    exact valid.groups
  · change MarkedTowerRefinedSourceLiteralOrbitModels (markedTowerRefinedSourceLiteralProgramDiskLoad cache).2.orbits
    rw [actual.2.2]
    exact valid.2

/-- The computed public fallback now executes source DP rows, full W/root
loops and every actual FF/TT cache update. Its contract ranges over ALL
original physical populations and arbitrary signed output-word consumers. -/
theorem marked_tower_refined_source_literal_program_public_ENTIRE_miss_original_contract
    (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    MarkedTowerRefinedPublicDegreeTableCorrect (n,s) (markedTowerRefinedSourceLiteralProgramPublicDegreeMiss n s cache).1 ∧
      MarkedTowerRefinedSourceLiteralCallerModels (markedTowerRefinedSourceLiteralProgramPublicDegreeMiss n s cache).2 := by
  constructor
  · constructor
    · have unique : (((markedTowerRootSourceLiteralProgramRowsMiss (n-s).toNat (s-1).toNat cache).1).map Prod.fst).Nodup :=
        marked_tower_source_table_compact_ENTIRE_unique _
      have mapped := nodup_map_on unique (fun a _ b _ (same : a.map Int.ofNat=b.map Int.ofNat) => by
        have recovered := congrArg (List.map Int.toNat) same
        simp only [List.map_map] at recovered
        change a.map (fun n => n)=b.map (fun n => n) at recovered
        simpa only [List.map_id'] using recovered)
      simpa only [markedTowerRefinedSourceLiteralProgramPublicDegreeMiss,weightedTablePushforward,List.map_map,Function.comp_def] using mapped
    · intro C vertices header marks sizeEq marksEq consume
      have total := marked_tower_original_root_ENTIRE_proper_color_total vertices header marks
      have plain : (n-s).toNat=(markedTowerNumericProperColorPool vertices header marks false).elements.length := by
        dsimp only at sizeEq marksEq; omega
      have proper : (s-1).toNat=(markedTowerNumericProperColorPool vertices header marks true).elements.length := by
        dsimp only at marksEq; omega
      unfold markedTowerRefinedSourceLiteralProgramPublicDegreeMiss
      rw [weighted_table_pushforward_observation,plain,proper]
      exact (marked_tower_refined_source_literal_program_root_ENTIRE_original_graph_census vertices header marks
        cache valid (fun word => consume (word.map Int.ofNat))).1
  · exact marked_tower_refined_source_literal_program_root_ENTIRE_cache_models _ _ cache valid

theorem marked_tower_refined_source_literal_program_public_ENTIRE_invalid
    (n s : Int) (invalid : s-1<1 ∨ n<s) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    markedTowerRefinedSourceLiteralProgramPublicDegreeQuery n s cache=(.error (n,s),cache) := by
  simp only [markedTowerRefinedSourceLiteralProgramPublicDegreeQuery,ite_eq_left invalid]


theorem marked_tower_refined_source_literal_program_public_ENTIRE_closed_hit
    (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (table : FiniteWeightedTable (List Int))
    (found : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt=some table) :
    markedTowerRefinedSourceLiteralProgramPublicDegreeQuery n s cache=(.ok table,cache) := by
  simp only [markedTowerRefinedSourceLiteralProgramPublicDegreeQuery,ite_eq_right guard,found,
    marked_tower_refined_public_degree_ENTIRE_copy_content]


theorem marked_tower_refined_source_literal_program_public_ENTIRE_disk_hit
    (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (absent : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt=none)
    (table : FiniteWeightedTable (List Int))
    (found : markedTowerSourceMemoFind (n,s) (markedTowerRefinedSourceLiteralProgramDiskLoad cache).1=some table) :
    markedTowerRefinedSourceLiteralProgramPublicDegreeQuery n s cache=
      (.ok table,markedTowerRefinedSourceLiteralProgramStoreClosed (n,s) table (markedTowerRefinedSourceLiteralProgramDiskLoad cache).2) := by
  simp only [markedTowerRefinedSourceLiteralProgramPublicDegreeQuery,ite_eq_right guard,absent,found,
    marked_tower_refined_public_degree_ENTIRE_copy_content,markedTowerRefinedSourceLiteralProgramStoreClosed]


theorem marked_tower_refined_source_literal_program_public_ENTIRE_miss_route
    (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (absent : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt=none)
    (diskAbsent : markedTowerSourceMemoFind (n,s) (markedTowerRefinedSourceLiteralProgramDiskLoad cache).1=none) :
    markedTowerRefinedSourceLiteralProgramPublicDegreeQuery n s cache=
      let run := markedTowerRefinedSourceLiteralProgramPublicDegreeMiss n s (markedTowerRefinedSourceLiteralProgramDiskLoad cache).2
      (.ok run.1,markedTowerRefinedSourceLiteralProgramStoreClosed (n,s) run.1 run.2) := by
  simp only [markedTowerRefinedSourceLiteralProgramPublicDegreeQuery,ite_eq_right guard,absent,diskAbsent,
    marked_tower_refined_public_degree_ENTIRE_copy_content,markedTowerRefinedSourceLiteralProgramStoreClosed]


/-- Every valid signed public call returns its exact original-graph table,
retains all complete cache models and stores precisely that table at degclosed.
The computed fallback executes grouped source DP rows through all W/root loops. -/
theorem marked_tower_refined_source_literal_program_public_ENTIRE_valid_execution
    (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    let run := markedTowerRefinedSourceLiteralProgramPublicDegreeQuery n s cache
    ∃ table,run.1=.ok table ∧ MarkedTowerRefinedPublicDegreeTableCorrect (n,s) table ∧
      MarkedTowerRefinedSourceLiteralCallerModels run.2 ∧
      markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) run.2.tt=some table := by
  dsimp only
  cases found : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt with
  | some table =>
    rw [marked_tower_refined_source_literal_program_public_ENTIRE_closed_hit n s guard cache table found]
    refine ⟨table,rfl,?_,valid,found⟩
    apply marked_tower_source_memo_ENTIRE_find _ (n,s) _ valid.closed table
    exact (marked_tower_namespace_ENTIRE_lookup _ _ _).symm.trans found
  | none =>
    have loaded := marked_tower_refined_source_literal_program_public_ENTIRE_disk_load_models cache valid
    cases diskFound : markedTowerSourceMemoFind (n,s) (markedTowerRefinedSourceLiteralProgramDiskLoad cache).1 with
    | some table =>
      rw [marked_tower_refined_source_literal_program_public_ENTIRE_disk_hit n s guard cache found table diskFound]
      have correct := marked_tower_source_memo_ENTIRE_find _ (n,s) _ loaded.1 table diskFound
      exact ⟨table,rfl,correct,
        marked_tower_refined_source_literal_program_public_ENTIRE_closed_store_models _ _ _ loaded.2 correct,
        marked_tower_refined_source_literal_program_public_ENTIRE_closed_stored _ _ _⟩
    | none =>
      rw [marked_tower_refined_source_literal_program_public_ENTIRE_miss_route n s guard cache found diskFound]
      have run := marked_tower_refined_source_literal_program_public_ENTIRE_miss_original_contract n s guard
        (markedTowerRefinedSourceLiteralProgramDiskLoad cache).2 loaded.2
      exact ⟨_,rfl,run.1,
        marked_tower_refined_source_literal_program_public_ENTIRE_closed_store_models _ _ _ run.2 run.1,
        marked_tower_refined_source_literal_program_public_ENTIRE_closed_stored _ _ _⟩

/-- Repeated source public calls return the stored copy and the SAME complete
actual FF/TT state, skipping disk loading and all graph/DP recomputation. -/
theorem marked_tower_refined_source_literal_program_public_ENTIRE_query_repeat
    (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    let run := markedTowerRefinedSourceLiteralProgramPublicDegreeQuery n s cache
    ∃ table,run.1=.ok table ∧ markedTowerRefinedSourceLiteralProgramPublicDegreeQuery n s run.2=(.ok table,run.2) := by
  obtain ⟨table,result,_,_,found⟩ := marked_tower_refined_source_literal_program_public_ENTIRE_valid_execution n s guard cache valid
  exact ⟨table,result,marked_tower_refined_source_literal_program_public_ENTIRE_closed_hit n s guard _ table found⟩

/-- The signed public source interface counts EVERY original labeled graph
and entire hierarchy-inflatable degree word at EVERY physical order. -/
theorem marked_tower_refined_source_literal_program_public_ENTIRE_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache)
    (consume : List Int → Int) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedSourceLiteralProgramPublicDegreeQuery vertices.elements.length (proper+1) cache
    ∃ table,run.1=.ok table ∧ (table.map Prod.fst).Nodup ∧ weightedTableObservation table consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume ((markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat))).sum ∧
      MarkedTowerRefinedSourceLiteralCallerModels run.2 := by
  dsimp only
  have total := marked_tower_original_root_ENTIRE_proper_color_total vertices header marks
  have guard : ¬(((markedTowerNumericProperColorPool vertices header marks true).elements.length+1 : Int)-1<1 ∨
      (vertices.elements.length : Int)<(markedTowerNumericProperColorPool vertices header marks true).elements.length+1) := by omega
  obtain ⟨table,result,correct,models,_⟩ := marked_tower_refined_source_literal_program_public_ENTIRE_valid_execution
    vertices.elements.length ((markedTowerNumericProperColorPool vertices header marks true).elements.length+1) guard cache valid
  exact ⟨table,result,correct.1,correct.2 C vertices header marks rfl rfl consume,models⟩

/-- Every signed word, including absent negative coordinates, has its actual
original graph-fiber cardinality. No finite-prefix output bound is supplied. -/
theorem marked_tower_refined_source_literal_program_public_ENTIRE_original_output_fiber
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache)
    (wanted : List Int) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedSourceLiteralProgramPublicDegreeQuery vertices.elements.length (proper+1) cache
    ∃ table,run.1=.ok table ∧ weightedTableLookup table wanted=
      (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
        (fun graph => (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat=wanted)⟩ : Int) ∧
      MarkedTowerRefinedSourceLiteralCallerModels run.2 := by
  obtain ⟨table,result,_,counted,models⟩ := marked_tower_refined_source_literal_program_public_ENTIRE_original_graph_census
    vertices header marks positive cache valid (fun word => if word=wanted then 1 else 0)
  exact ⟨table,result,counted.trans (finite_listing_indicator_count_integer _ _),models⟩

/-- Cold source execution derives every warm-cache assumption from the empty
actual FF/TT state. Actual archive decoding/I/O is a separate required gate. -/
theorem marked_tower_refined_source_literal_program_public_ENTIRE_cold_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (consume : List Int → Int) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedSourceLiteralProgramPublicDegreeQuery vertices.elements.length (proper+1)
      (markedTowerRefinedSourceLiteralCallerCold F G K V)
    ∃ table,run.1=.ok table ∧ (table.map Prod.fst).Nodup ∧ weightedTableObservation table consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume ((markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat))).sum ∧
      MarkedTowerRefinedSourceLiteralCallerModels run.2 :=
  marked_tower_refined_source_literal_program_public_ENTIRE_original_graph_census vertices header marks positive
    (markedTowerRefinedSourceLiteralCallerCold F G K V) (marked_tower_refined_source_literal_caller_ENTIRE_cold_models F G K V) consume

/-- ALL original root graphs, including zero proper marks and the one-header
boundary, start from empty actual FF/TT state with no warm cache premise. -/
theorem marked_tower_refined_source_literal_program_root_ENTIRE_cold_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRootSourceLiteralProgramRowsMiss plain proper (markedTowerRefinedSourceLiteralCallerCold F G K V)
    weightedTableObservation run.1 consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val))).sum ∧
      MarkedTowerRefinedSourceLiteralCallerModels run.2 :=
  marked_tower_refined_source_literal_program_root_ENTIRE_original_graph_census vertices header marks
    (markedTowerRefinedSourceLiteralCallerCold F G K V) (marked_tower_refined_source_literal_caller_ENTIRE_cold_models F G K V) consume

theorem marked_tower_refined_source_literal_program_public_ENTIRE_cold_original_output_fiber
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length) (wanted : List Int) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedSourceLiteralProgramPublicDegreeQuery vertices.elements.length (proper+1)
      (markedTowerRefinedSourceLiteralCallerCold F G K V)
    ∃ table,run.1=.ok table ∧ weightedTableLookup table wanted=
      (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
        (fun graph => (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat=wanted)⟩ : Int) ∧
      MarkedTowerRefinedSourceLiteralCallerModels run.2 :=
  marked_tower_refined_source_literal_program_public_ENTIRE_original_output_fiber vertices header marks positive
    (markedTowerRefinedSourceLiteralCallerCold F G K V) (marked_tower_refined_source_literal_caller_ENTIRE_cold_models F G K V) wanted


/-- Every actually scheduled positive root row has the exact source J!
quotient and zero remainder, with bounds derived from the loop itself. -/
theorem marked_tower_refined_source_literal_program_root_ENTIRE_issued_group_divmod
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (row : Nat×Nat×Nat)
    (issued : row∈markedTowerRootSourceGroups
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) (wanted : List Nat) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let numerator := weightedTableLookup
      (markedTowerRootSourceLiteralProgramRowsGroupNumerator plain proper row.1 row.2.1 row.2.2 cache).1 wanted
    (Factorial row.2.1 : Int)*weightedTableLookup
      (markedTowerRootSourceLiteralProgramRowsDividedGroup plain proper row.1 row.2.1 row.2.2 cache).1 wanted=numerator ∧
      numerator%(Factorial row.2.1 : Int)=0 := by
  have bounds := marked_tower_root_R_ENTIRE_source_group_bounds _ _ row issued
  exact marked_tower_refined_source_literal_program_root_ENTIRE_group_divmod vertices header marks
    row.1 row.2.1 row.2.2 bounds.1 bounds.2.2.1 cache valid wanted

/-- A closed result store preserves every independent FF, helper and child
stock literally; no positive-R projection runs in the source execution. -/
theorem marked_tower_refined_source_literal_program_public_ENTIRE_closed_store_independent_state
    (key : Int×Int) (table : FiniteWeightedTable (List Int)) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    let run := markedTowerRefinedSourceLiteralProgramStoreClosed key table cache
    run.orbits=cache.orbits ∧ run.helpers=cache.helpers ∧ run.lift=cache.lift ∧
      run.options=cache.options ∧ run.children=cache.children := ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- An existing-disk hit or absent-file initialization skips all mathematical
helpers and retains every independent FF and child stock. -/
theorem marked_tower_refined_source_literal_program_public_ENTIRE_disk_load_independent_state
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    let run := (markedTowerRefinedSourceLiteralProgramDiskLoad cache).2
    run.orbits=cache.orbits ∧ run.helpers=cache.helpers ∧ run.lift=cache.lift ∧
      run.options=cache.options ∧ run.children=cache.children := by
  unfold markedTowerRefinedSourceLiteralProgramDiskLoad
  cases markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect () cache.tt <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end ReducibleFlow.Formal

-- FR624: actual W/root divmod assertion loops, zero-label M-state retention, inherited-fuel source budgets and entire checked miss-body correspondence.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
variable {F G K V : Type}

/-- Only the mark budgets actually issuable by the source child ranges
are required. The concrete fuel evaluator discharges this contract below. -/
def MarkedTowerRefinedSourceLiteralBudgetWQueryModels (parent : Nat)
    (query : MarkedTowerRefinedSourceLiteralCallerWQuery F G K V) : Prop :=
  ∀ size,size<parent → ∀ marks,marks≤size → ∀ em depth,0<depth →
    ∀ cache,MarkedTowerRefinedSourceLiteralCallerModels cache →
      (∀ consume,weightedTableObservation (query size marks em depth cache).1 consume=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume) ∧
      MarkedTowerRefinedSourceLiteralCallerModels (query size marks em depth cache).2

/-- Every adequate source fuel has the full original graph result and
actual state invariant, without any runtime budget guard or R filter. -/
theorem marked_tower_refined_source_literal_program_W_fuel_ENTIRE_execution
    (fuel size marks : Nat) (within : marks≤size) (em : Bool) (depth : Nat)
    (positive : 0<depth) (enough : size<fuel)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedSourceLiteralProgramWFuel fuel size marks em depth cache).1 consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume) ∧
      MarkedTowerRefinedSourceLiteralCallerModels (markedTowerRefinedSourceLiteralProgramWFuel fuel size marks em depth cache).2 := by
  rw [marked_tower_refined_source_literal_program_ENTIRE_W_fuel_state_agreement fuel size marks within]
  exact marked_tower_refined_source_literal_whole_W_fuel_ENTIRE_execution fuel size marks em depth positive enough cache valid

theorem marked_tower_refined_source_literal_program_W_fuel_ENTIRE_budget_callback
    (parent fuel : Nat) (enough : parent≤fuel) :
    MarkedTowerRefinedSourceLiteralBudgetWQueryModels parent
      (markedTowerRefinedSourceLiteralProgramWFuel (F:=F) (G:=G) (K:=K) (V:=V) fuel) := by
  intro size smaller marks within em depth positive cache valid
  exact marked_tower_refined_source_literal_program_W_fuel_ENTIRE_execution fuel size marks within em depth positive (by omega) cache valid

theorem marked_tower_refined_source_literal_program_W_ENTIRE_budget_callback (parent : Nat) :
    MarkedTowerRefinedSourceLiteralBudgetWQueryModels parent
      (markedTowerRefinedSourceLiteralProgramW (F:=F) (G:=G) (K:=K) (V:=V)) := by
  intro size _ marks within em depth positive cache valid
  exact marked_tower_refined_source_literal_program_ENTIRE_W_execution size marks within em depth positive cache valid

/-- Exact source numerator semantics need correctness only on issued child
budgets. Completion at other budgets is a proof-local device and never runs
in the actual source; the ENTIRE state is transported by actual loop bounds. -/
theorem marked_tower_refined_source_literal_program_W_tmp_ENTIRE_budget_execution
    (query : MarkedTowerRefinedSourceLiteralCallerWQuery F G K V) (size marks : Nat) (em : Bool)
    (callback : MarkedTowerRefinedSourceLiteralBudgetWQueryModels size query)
    (sigma sing j depth : Nat) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedSourceLiteralWholeWTmp query size marks em sigma sing j depth cache).1 consume=
      weightedTableObservation (markedTowerRefinedLiteralWTmp markedTowerNumericMixedEntryHierarchyGraphW
        size marks em sigma sing j depth markedTowerRefinedOrbitColdCache) consume) ∧
      MarkedTowerRefinedSourceLiteralCallerModels
        (markedTowerRefinedSourceLiteralWholeWTmp query size marks em sigma sing j depth cache).2 := by
  let completed : MarkedTowerRefinedSourceLiteralCallerWQuery F G K V := fun sz mk flag level current =>
    if mk≤sz then query sz mk flag level current else markedTowerRefinedSourceLiteralWholeW sz mk flag level current
  have full : MarkedTowerRefinedSourceLiteralWholeWQueryModels size completed := by
    intro child smaller childMarks flag level positive current models
    dsimp only [completed]
    split
    · rename_i within
      exact callback child smaller childMarks within flag level positive current models
    · exact marked_tower_refined_source_literal_whole_W_ENTIRE_execution child childMarks flag level positive current models
  have same : MarkedTowerRefinedSourceLiteralBudgetQueryAgreement query completed := by
    intro child childMarks within flag level current
    dsimp only [completed]
    rw [ite_eq_left within]
  rw [marked_tower_refined_source_literal_program_ENTIRE_W_tmp_domain query completed same]
  exact marked_tower_refined_source_literal_whole_W_tmp_ENTIRE_execution completed size marks em full sigma sing j depth cache valid

/-- The zero-label branch retains the actual M query state. Rejecting a
row still precedes that query, precisely as in the source. -/
theorem marked_tower_refined_source_literal_program_W_tmp_ENTIRE_zero_factor_order
    (query : MarkedTowerRefinedSourceLiteralCallerWQuery F G K V) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (zero : markedTowerNumericWParentLabelFactor size marks em sigma sing=0)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    markedTowerRefinedSourceLiteralWholeWTmp query size marks em sigma sing j depth cache=
      if MarkedTowerRefinedLiteralWGroupRejected size marks em sigma sing j then ([],cache)
      else ([],(markedTowerRefinedSourceLiteralCallerMQuery (sing+sigma+j+1) j sigma cache).2) := by
  simp only [markedTowerRefinedSourceLiteralWholeWTmp,zero,ite_true]

/-- Impossible unmarked-entry boundary: the full source numerator is empty,
while its M-query side effects survive exactly when the row is not rejected. -/
theorem marked_tower_refined_source_literal_program_W_tmp_ENTIRE_unmarked_boundary
    (query : MarkedTowerRefinedSourceLiteralCallerWQuery F G K V) (size sigma sing j depth : Nat)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    markedTowerRefinedSourceLiteralWholeWTmp query size size false sigma sing j depth cache=
      if MarkedTowerRefinedLiteralWGroupRejected size size false sigma sing j then ([],cache)
      else ([],(markedTowerRefinedSourceLiteralCallerMQuery (sing+sigma+j+1) j sigma cache).2) := by
  apply marked_tower_refined_source_literal_program_W_tmp_ENTIRE_zero_factor_order
  unfold markedTowerNumericWParentLabelFactor
  simp only [Nat.sub_self,Bool.not_false,bitValue]
  rw [binomial_above 0 (sing+1) (by omega),Nat.zero_mul,Nat.zero_mul]

/-- EVERY actual W group has exact J! division, including the zero-label
boundary. Its only budget hypotheses are derived from actual source ranges;
no physical-body or desired-grammar premise is supplied. -/
theorem marked_tower_refined_source_literal_program_W_group_ENTIRE_budget_divmod
    (query : MarkedTowerRefinedSourceLiteralCallerWQuery F G K V) (size marks : Nat)
    (within : marks≤size) (em : Bool) (own : bitValue em≤marks)
    (callback : MarkedTowerRefinedSourceLiteralBudgetWQueryModels size query)
    (sigma sing j depth : Nat) (positive : 0<depth) (sigmaBound : sigma≤marks-bitValue em)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) (wanted : MarkedTowerRefinedSourceSignature) :
    (Factorial j : Int)*weightedTableLookup
      (markedTowerRefinedSourceLiteralWholeWDividedGroup query size marks em sigma sing j depth cache).1 wanted=
      weightedTableLookup (markedTowerRefinedSourceLiteralWholeWTmp query size marks em sigma sing j depth cache).1 wanted ∧
    weightedTableLookup (markedTowerRefinedSourceLiteralWholeWTmp query size marks em sigma sing j depth cache).1 wanted % (Factorial j : Int)=0 := by
  have divisible : (Factorial j : Int)∣weightedTableLookup
      (markedTowerRefinedSourceLiteralWholeWTmp query size marks em sigma sing j depth cache).1 wanted := by
    by_cases state : bitValue em≤marks ∧ marks+bitValue (!em)≤size
    · have tmp := marked_tower_refined_source_literal_program_W_tmp_ENTIRE_budget_execution query size marks em callback sigma sing j depth cache valid
      change (Factorial j : Int)∣weightedTableObservation _ (fun signature => if signature=wanted then 1 else 0)
      rw [tmp.1]
      exact marked_tower_refined_literal_W_ENTIRE_tmp_divisible size marks em state sigma sing j depth positive sigmaBound
        markedTowerNumericMixedEntryHierarchyGraphW (fun _ _ _ _ _ _ _ => rfl)
        markedTowerRefinedOrbitColdCache marked_tower_refined_orbit_ENTIRE_cold_models wanted
    · cases em with
      | true => exact False.elim (state ⟨own,by simpa only [Bool.not_true,bitValue,Nat.add_zero] using within⟩)
      | false =>
        have same : marks=size := by simp only [Bool.not_false,bitValue] at state;omega
        subst marks
        rw [marked_tower_refined_source_literal_program_W_tmp_ENTIRE_unmarked_boundary]
        split <;> exact ⟨0,rfl⟩
  constructor
  · unfold markedTowerRefinedSourceLiteralWholeWDividedGroup
    rw [marked_tower_source_table_ENTIRE_map_weights_lookup _
      (marked_tower_refined_source_literal_whole_W_tmp_ENTIRE_unique query size marks em sigma sing j depth cache)
      (fun weight => weight/(Factorial j : Int)) (Int.zero_ediv _) wanted]
    exact Int.mul_ediv_cancel' divisible
  · obtain ⟨multiple,same⟩ := divisible
    rw [same]
    exact Int.mul_emod_right _ _

/-- All actually scheduled W groups of the inherited-fuel source evaluator
satisfy its divmod assertion. Child correctness is derived from adequate fuel. -/
theorem marked_tower_refined_source_literal_program_W_fuel_ENTIRE_issued_group_divmod
    (fuel size marks : Nat) (enough : size≤fuel) (within : marks≤size) (em : Bool) (own : bitValue em≤marks)
    (sigma sing j depth : Nat) (positive : 0<depth)
    (issued : sigma∈List.range (marks-bitValue em+1) ∧ j∈List.range (marks-bitValue em+1) ∧ sing∈List.range size)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) (wanted : MarkedTowerRefinedSourceSignature) :
    (Factorial j : Int)*weightedTableLookup
      (markedTowerRefinedSourceLiteralWholeWDividedGroup (markedTowerRefinedSourceLiteralProgramWFuel fuel)
        size marks em sigma sing j depth cache).1 wanted=
      weightedTableLookup (markedTowerRefinedSourceLiteralWholeWTmp (markedTowerRefinedSourceLiteralProgramWFuel fuel)
        size marks em sigma sing j depth cache).1 wanted ∧
    weightedTableLookup (markedTowerRefinedSourceLiteralWholeWTmp (markedTowerRefinedSourceLiteralProgramWFuel fuel)
      size marks em sigma sing j depth cache).1 wanted % (Factorial j : Int)=0 := by
  exact marked_tower_refined_source_literal_program_W_group_ENTIRE_budget_divmod _ size marks within em own
    (marked_tower_refined_source_literal_program_W_fuel_ENTIRE_budget_callback size fuel enough)
    sigma sing j depth positive (by have bound := List.mem_range.mp issued.1;omega) cache valid wanted

/-- Literal per-dictionary-row source divmod and assertion. Keys, insertion
order and zero quotients are retained. Failure reports the offending row. -/
def markedTowerRefinedSourceLiteralDivmodRows {A : Type} (divisor : Int) :
    FiniteWeightedTable A → Except (A×Int) (FiniteWeightedTable A)
  | [] => .ok []
  | entry::rows =>
    let quotient := entry.2/divisor
    let remainder := entry.2%divisor
    if remainder=0 then
      match markedTowerRefinedSourceLiteralDivmodRows divisor rows with
      | .ok rest => .ok ((entry.1,quotient)::rest)
      | .error bad => .error bad
    else .error entry

/-- The assertion loop yields exactly the literal quotient map whenever
EVERY written source row has remainder zero. No prefix bound or row is lost. -/
theorem marked_tower_refined_source_literal_divmod_rows_ENTIRE_success
    {A : Type} (divisor : Int) (rows : FiniteWeightedTable A)
    (exactRows : ∀ entry∈rows,entry.2%divisor=0) :
    markedTowerRefinedSourceLiteralDivmodRows divisor rows=
      .ok (rows.map (fun entry => (entry.1,entry.2/divisor))) := by
  induction rows with
  | nil => rfl
  | cons entry rows ih =>
    have head := exactRows entry List.mem_cons_self
    have tail : ∀ item∈rows,item.2%divisor=0 := fun item inside => exactRows item (List.mem_cons_of_mem _ inside)
    simp only [markedTowerRefinedSourceLiteralDivmodRows,head,ite_true,ih tail,List.map_cons]

noncomputable def markedTowerRefinedSourceLiteralProgramWCheckedGroup
    (query : MarkedTowerRefinedSourceLiteralCallerWQuery F G K V) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    Except (MarkedTowerRefinedSourceSignature×Int) (FiniteWeightedTable MarkedTowerRefinedSourceSignature)×
      MarkedTowerRefinedSourceLiteralCallerContext F G K V :=
  let run := markedTowerRefinedSourceLiteralWholeWTmp query size marks em sigma sing j depth cache
  (markedTowerRefinedSourceLiteralDivmodRows (Factorial j : Int) run.1,run.2)

/-- Actual W numerator rows pass EVERY source assertion; quotient keys,
zero entries, order and the complete actual cache state are unchanged. -/
theorem marked_tower_refined_source_literal_program_W_group_ENTIRE_checked_execution
    (query : MarkedTowerRefinedSourceLiteralCallerWQuery F G K V) (size marks : Nat)
    (within : marks≤size) (em : Bool) (own : bitValue em≤marks)
    (callback : MarkedTowerRefinedSourceLiteralBudgetWQueryModels size query)
    (sigma sing j depth : Nat) (positive : 0<depth) (sigmaBound : sigma≤marks-bitValue em)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    markedTowerRefinedSourceLiteralProgramWCheckedGroup query size marks em sigma sing j depth cache=
      let run := markedTowerRefinedSourceLiteralWholeWDividedGroup query size marks em sigma sing j depth cache
      (.ok run.1,run.2) := by
  have unique := marked_tower_refined_source_literal_whole_W_tmp_ENTIRE_unique query size marks em sigma sing j depth cache
  have exactRows : ∀ entry∈(markedTowerRefinedSourceLiteralWholeWTmp query size marks em sigma sing j depth cache).1,
      entry.2%(Factorial j : Int)=0 := by
    intro entry member
    have remainder := (marked_tower_refined_source_literal_program_W_group_ENTIRE_budget_divmod
      query size marks within em own callback sigma sing j depth positive sigmaBound cache valid entry.1).2
    have coefficient := marked_tower_source_table_ENTIRE_entry_lookup _ unique entry member
    rw [coefficient] at remainder
    exact remainder
  simp only [markedTowerRefinedSourceLiteralProgramWCheckedGroup,markedTowerRefinedSourceLiteralWholeWDividedGroup,
    marked_tower_refined_source_literal_divmod_rows_ENTIRE_success _ _ exactRows]

/-- Checked execution of each ACTUAL inherited-fuel W source group. All
bounds used by the numeric proof follow from the source schedule and fuel. -/
theorem marked_tower_refined_source_literal_program_W_fuel_ENTIRE_issued_group_checked
    (fuel size marks : Nat) (enough : size≤fuel) (within : marks≤size) (em : Bool) (own : bitValue em≤marks)
    (sigma sing j depth : Nat) (positive : 0<depth)
    (issued : sigma∈List.range (marks-bitValue em+1) ∧ j∈List.range (marks-bitValue em+1) ∧ sing∈List.range size)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    markedTowerRefinedSourceLiteralProgramWCheckedGroup (markedTowerRefinedSourceLiteralProgramWFuel fuel)
      size marks em sigma sing j depth cache=
      let run := markedTowerRefinedSourceLiteralWholeWDividedGroup (markedTowerRefinedSourceLiteralProgramWFuel fuel)
        size marks em sigma sing j depth cache
      (.ok run.1,run.2) := by
  exact marked_tower_refined_source_literal_program_W_group_ENTIRE_checked_execution _ size marks within em own
    (marked_tower_refined_source_literal_program_W_fuel_ENTIRE_budget_callback size fuel enough)
    sigma sing j depth positive (by have bound := List.mem_range.mp issued.1;omega) cache valid

/-- ProgramW(size) runs the inner query ProgramWFuel(size), exactly as
written in its actual miss clause; each of its source assertion rows succeeds. -/
theorem marked_tower_refined_source_literal_program_W_ENTIRE_issued_group_checked
    (size marks : Nat) (within : marks≤size) (em : Bool) (own : bitValue em≤marks)
    (sigma sing j depth : Nat) (positive : 0<depth)
    (issued : sigma∈List.range (marks-bitValue em+1) ∧ j∈List.range (marks-bitValue em+1) ∧ sing∈List.range size)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    markedTowerRefinedSourceLiteralProgramWCheckedGroup (markedTowerRefinedSourceLiteralProgramWFuel size)
      size marks em sigma sing j depth cache=
      let run := markedTowerRefinedSourceLiteralWholeWDividedGroup (markedTowerRefinedSourceLiteralProgramWFuel size)
        size marks em sigma sing j depth cache
      (.ok run.1,run.2) :=
  marked_tower_refined_source_literal_program_W_fuel_ENTIRE_issued_group_checked size size marks (Nat.le_refl _) within em own
    sigma sing j depth positive issued cache valid

noncomputable def markedTowerRootSourceLiteralProgramRowsCheckedGroup
    (plain proper sigma j sing : Nat) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    Except (List Nat×Int) (FiniteWeightedTable (List Nat))×MarkedTowerRefinedSourceLiteralCallerContext F G K V :=
  let run := markedTowerRootSourceLiteralProgramRowsGroupNumerator plain proper sigma j sing cache
  (markedTowerRefinedSourceLiteralDivmodRows (Factorial j : Int) (weightedTableCoalesce run.1),run.2)

/-- The actual ROOT row assertion loop likewise succeeds, preserving the
complete dictionary representation and helper-bearing execution state. -/
theorem marked_tower_refined_source_literal_program_root_ENTIRE_issued_group_checked
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (row : Nat×Nat×Nat)
    (issued : row∈markedTowerRootSourceGroups
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    markedTowerRootSourceLiteralProgramRowsCheckedGroup plain proper row.1 row.2.1 row.2.2 cache=
      let run := markedTowerRootSourceLiteralProgramRowsDividedGroup plain proper row.1 row.2.1 row.2.2 cache
      (.ok run.1,run.2) := by
  dsimp only
  let table := (markedTowerRootSourceLiteralProgramRowsGroupNumerator
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length row.1 row.2.1 row.2.2 cache).1
  have exactRows : ∀ entry∈weightedTableCoalesce table,entry.2%(Factorial row.2.1 : Int)=0 := by
    intro entry member
    have remainder := (marked_tower_refined_source_literal_program_root_ENTIRE_issued_group_divmod
      vertices header marks row issued cache valid entry.1).2
    have coefficient := marked_tower_source_table_ENTIRE_entry_lookup _ (marked_tower_source_table_coalesce_ENTIRE_unique table) entry member
    unfold weightedTableLookup at coefficient
    rw [weighted_table_coalesce_observation] at coefficient
    change weightedTableLookup table entry.1=entry.2 at coefficient
    change weightedTableLookup table entry.1%(Factorial row.2.1 : Int)=0 at remainder
    rw [coefficient] at remainder
    exact remainder
  let run := markedTowerRootSourceLiteralProgramRowsGroupNumerator
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length row.1 row.2.1 row.2.2 cache
  exact congrArg (fun answer => (answer,run.2))
    (marked_tower_refined_source_literal_divmod_rows_ENTIRE_success _ _ exactRows)

/-- The real child loop derives ALL bounds used above, including positive
depth and sufficient inherited fuel. It does not assume a graph grammar. -/
theorem marked_tower_refined_source_literal_program_ENTIRE_issued_child_W_domain
    (parent fuel depth : Nat) (enough : parent≤fuel)
    (state : MarkedTowerRefinedChildrenState) (remaining : state.1<parent)
    (size marks : Nat) (sizeIssued : size∈List.range' 2 (state.1-1))
    (marksIssued : marks∈List.range' 1 (min state.2.1 size)) :
    size<parent ∧ marks≤size ∧ 0<depth+1 ∧ size<fuel := by
  have small := marked_tower_native_ENTIRE_traversed_child_physical_size_smaller parent state.1 size remaining sizeIssued
  have within := marked_tower_refined_source_literal_program_ENTIRE_issued_mark_budget state.2.1 size marks marksIssued
  exact ⟨small,within,by omega,by omega⟩

/-- Actual inherited-fuel W calls at EVERY source child option have the
whole original graph table and actual complete-state invariant. Their domain,
positive depth and termination bounds are derived from the real loop indices. -/
theorem marked_tower_refined_source_literal_program_W_fuel_ENTIRE_issued_child_execution
    (parent fuel depth : Nat) (enough : parent≤fuel)
    (state : MarkedTowerRefinedChildrenState) (remaining : state.1<parent)
    (size marks : Nat) (sizeIssued : size∈List.range' 2 (state.1-1))
    (marksIssued : marks∈List.range' 1 (min state.2.1 size)) (em : Bool)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedSourceLiteralProgramWFuel fuel size marks em (depth+1) cache).1 consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em (depth+1)) consume) ∧
      MarkedTowerRefinedSourceLiteralCallerModels
        (markedTowerRefinedSourceLiteralProgramWFuel fuel size marks em (depth+1) cache).2 := by
  have bounds := marked_tower_refined_source_literal_program_ENTIRE_issued_child_W_domain parent fuel depth enough state remaining size marks sizeIssued marksIssued
  exact marked_tower_refined_source_literal_program_W_fuel_ENTIRE_execution fuel size marks bounds.2.1 em (depth+1)
    bounds.2.2.1 bounds.2.2.2 cache valid

/-- The source's ordered loop with explicit assertion failure propagation.
On success its accumulation and actual helper-state schedule are unchanged. -/
noncomputable def markedTowerRefinedSourceLiteralCheckedStateFlatMap {I Out Error : Type}
    (visit : I → MarkedTowerRefinedSourceLiteralCallerContext F G K V →
      Except Error (FiniteWeightedTable Out)×MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    List I → MarkedTowerRefinedSourceLiteralCallerContext F G K V →
      Except Error (FiniteWeightedTable Out)×MarkedTowerRefinedSourceLiteralCallerContext F G K V
  | [],cache => (.ok [],cache)
  | i::indices,cache =>
    let first := visit i cache
    match first.1 with
    | .error bad => (.error bad,first.2)
    | .ok table =>
      let later := markedTowerRefinedSourceLiteralCheckedStateFlatMap visit indices first.2
      match later.1 with
      | .error bad => (.error bad,later.2)
      | .ok rest => (.ok (table++rest),later.2)

/-- Entire ordered source loop, retaining all keys/zeros/state, with no
assertion failure whenever each visited group has its proved contract. -/
theorem marked_tower_refined_source_literal_checked_flatMap_ENTIRE_success
    {I Out Error : Type}
    (checked : I → MarkedTowerRefinedSourceLiteralCallerContext F G K V →
      Except Error (FiniteWeightedTable Out)×MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (visit : I → MarkedTowerRefinedSourceLiteralCallerContext F G K V →
      FiniteWeightedTable Out×MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (indices : List I)
    (correct : ∀ i∈indices,∀ current,MarkedTowerRefinedSourceLiteralCallerModels current →
      checked i current=(.ok (visit i current).1,(visit i current).2) ∧
        MarkedTowerRefinedSourceLiteralCallerModels (visit i current).2)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    markedTowerRefinedSourceLiteralCheckedStateFlatMap checked indices cache=
      (let run := markedTowerLevelStateFlatMap visit indices cache
      (.ok run.1,run.2)) ∧
      MarkedTowerRefinedSourceLiteralCallerModels (markedTowerLevelStateFlatMap visit indices cache).2 := by
  induction indices generalizing cache with
  | nil => exact ⟨rfl,valid⟩
  | cons i indices ih =>
    have first := correct i List.mem_cons_self cache valid
    have later := ih (fun j member => correct j (List.mem_cons_of_mem _ member)) (visit i cache).2 first.2
    constructor
    · simp only [markedTowerRefinedSourceLiteralCheckedStateFlatMap,markedTowerLevelStateFlatMap,first.1,later.1]
    · exact later.2

noncomputable def markedTowerRefinedSourceLiteralProgramWOutChecked
    (query : MarkedTowerRefinedSourceLiteralCallerWQuery F G K V) (size marks : Nat) (em : Bool)
    (depth : Nat) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    Except (MarkedTowerRefinedSourceSignature×Int) (FiniteWeightedTable MarkedTowerRefinedSourceSignature)×
      MarkedTowerRefinedSourceLiteralCallerContext F G K V :=
  if bitValue em≤marks then
    let run := markedTowerRefinedSourceLiteralCheckedStateFlatMap (fun sigma =>
      markedTowerRefinedSourceLiteralCheckedStateFlatMap (fun j =>
        markedTowerRefinedSourceLiteralCheckedStateFlatMap
          (fun sing => markedTowerRefinedSourceLiteralProgramWCheckedGroup query size marks em sigma sing j depth)
          (List.range size)) (List.range (marks-bitValue em+1))) (List.range (marks-bitValue em+1)) cache
    match run.1 with
    | .error bad => (.error bad,run.2)
    | .ok table => (.ok (weightedTableCoalesce table),run.2)
  else (.ok [],cache)

/-- The ENTIRE actual three-loop W miss body executes every written divmod
assertion successfully and yields its exact original dictionary AND state. -/
theorem marked_tower_refined_source_literal_program_W_out_ENTIRE_checked_execution
    (query : MarkedTowerRefinedSourceLiteralCallerWQuery F G K V) (size marks : Nat)
    (within : marks≤size) (em : Bool)
    (callback : MarkedTowerRefinedSourceLiteralBudgetWQueryModels size query)
    (depth : Nat) (positive : 0<depth) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    markedTowerRefinedSourceLiteralProgramWOutChecked query size marks em depth cache=
      (let run := markedTowerRefinedSourceLiteralProgramWOut query size marks em depth cache
      (.ok run.1,run.2)) ∧
      MarkedTowerRefinedSourceLiteralCallerModels (markedTowerRefinedSourceLiteralProgramWOut query size marks em depth cache).2 := by
  by_cases own : bitValue em≤marks
  · let checked := fun sigma => markedTowerRefinedSourceLiteralCheckedStateFlatMap (fun j =>
      markedTowerRefinedSourceLiteralCheckedStateFlatMap
        (fun sing => markedTowerRefinedSourceLiteralProgramWCheckedGroup query size marks em sigma sing j depth)
        (List.range size)) (List.range (marks-bitValue em+1))
    let visit := fun sigma => markedTowerLevelStateFlatMap (fun j => markedTowerLevelStateFlatMap
      (fun sing => markedTowerRefinedSourceLiteralWholeWDividedGroup query size marks em sigma sing j depth)
      (List.range size)) (List.range (marks-bitValue em+1))
    have correct : ∀ sigma∈List.range (marks-bitValue em+1),∀ current,
        MarkedTowerRefinedSourceLiteralCallerModels current →
        checked sigma current=(.ok (visit sigma current).1,(visit sigma current).2) ∧
          MarkedTowerRefinedSourceLiteralCallerModels (visit sigma current).2 := by
      intro sigma issued current models
      have bound : sigma≤marks-bitValue em := by have h := List.mem_range.mp issued;omega
      apply marked_tower_refined_source_literal_checked_flatMap_ENTIRE_success
      intro j _ state stateValid
      apply marked_tower_refined_source_literal_checked_flatMap_ENTIRE_success
      intro sing _ next nextValid
      exact ⟨marked_tower_refined_source_literal_program_W_group_ENTIRE_checked_execution query size marks within em own callback
        sigma sing j depth positive bound next nextValid,
        (marked_tower_refined_source_literal_program_W_tmp_ENTIRE_budget_execution query size marks em callback
          sigma sing j depth next nextValid).2⟩
      all_goals assumption
    have loop := marked_tower_refined_source_literal_checked_flatMap_ENTIRE_success checked visit
      (List.range (marks-bitValue em+1)) correct cache valid
    constructor
    · simp only [markedTowerRefinedSourceLiteralProgramWOutChecked,markedTowerRefinedSourceLiteralProgramWOut,ite_eq_left own]
      change (match (markedTowerRefinedSourceLiteralCheckedStateFlatMap checked (List.range (marks-bitValue em+1)) cache).1 with
        | .error bad => ((Except.error bad : Except (MarkedTowerRefinedSourceSignature×Int) (FiniteWeightedTable MarkedTowerRefinedSourceSignature)),(markedTowerRefinedSourceLiteralCheckedStateFlatMap checked (List.range (marks-bitValue em+1)) cache).2)
        | .ok table => ((Except.ok (weightedTableCoalesce table) : Except (MarkedTowerRefinedSourceSignature×Int) (FiniteWeightedTable MarkedTowerRefinedSourceSignature)),(markedTowerRefinedSourceLiteralCheckedStateFlatMap checked (List.range (marks-bitValue em+1)) cache).2))=_
      rw [loop.1]
    · simpa only [markedTowerRefinedSourceLiteralProgramWOut,ite_eq_left own] using loop.2
  · simp only [markedTowerRefinedSourceLiteralProgramWOutChecked,markedTowerRefinedSourceLiteralProgramWOut,ite_eq_right own]
    exact ⟨trivial,valid⟩

/-- This is the exact body called by ProgramWFuel(fuel+1) after a Wd miss.
All nested source group assertions succeed for every adequate physical fuel. -/
theorem marked_tower_refined_source_literal_program_W_fuel_ENTIRE_checked_miss_body
    (fuel size marks : Nat) (enough : size≤fuel) (within : marks≤size) (em : Bool)
    (depth : Nat) (positive : 0<depth) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    markedTowerRefinedSourceLiteralProgramWOutChecked (markedTowerRefinedSourceLiteralProgramWFuel fuel)
      size marks em depth cache=
      (let run := markedTowerRefinedSourceLiteralProgramWOut (markedTowerRefinedSourceLiteralProgramWFuel fuel)
        size marks em depth cache
      (.ok run.1,run.2)) ∧ MarkedTowerRefinedSourceLiteralCallerModels
        (markedTowerRefinedSourceLiteralProgramWOut (markedTowerRefinedSourceLiteralProgramWFuel fuel) size marks em depth cache).2 :=
  marked_tower_refined_source_literal_program_W_out_ENTIRE_checked_execution _ size marks within em
    (marked_tower_refined_source_literal_program_W_fuel_ENTIRE_budget_callback size fuel enough) depth positive cache valid

/-- Every ordered positive root group passes its assertion loop; the whole
source root loop retains the same dictionary, insertion order and actual state. -/
theorem marked_tower_refined_source_literal_program_root_ENTIRE_positive_checked_execution
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    markedTowerRefinedSourceLiteralCheckedStateFlatMap
      (fun row : Nat×Nat×Nat => markedTowerRootSourceLiteralProgramRowsCheckedGroup plain proper row.1 row.2.1 row.2.2)
      (markedTowerRootSourceGroups plain proper) cache=
      (let run := markedTowerRootSourceLiteralProgramRowsPositive plain proper cache
      (.ok run.1,run.2)) ∧ MarkedTowerRefinedSourceLiteralCallerModels
        (markedTowerRootSourceLiteralProgramRowsPositive plain proper cache).2 := by
  dsimp only
  apply marked_tower_refined_source_literal_checked_flatMap_ENTIRE_success
  intro row issued current models
  exact ⟨marked_tower_refined_source_literal_program_root_ENTIRE_issued_group_checked vertices header marks row issued current models,
    (marked_tower_refined_source_literal_program_root_ENTIRE_group_numerator _ _ row.1 row.2.1 row.2.2 current models (fun _ => 0)).2⟩
  all_goals assumption

end ReducibleFlow.Formal

-- FR625: BOTH complete refined named-graph permutation fibers, genuine distinct-order multiplicity and actual source M whole-coefficient division with full q/free data.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Complete finite child-slot tag fibers, including repeated tags. -/
theorem marked_tower_refined_named_word_ENTIRE_fiber_size {A : Type} [BEq A] [LawfulBEq A] {n : Nat}
    (word : Fin n → A) (tag : A) :
    (tagFiberListing (finListing n) word tag).elements.length=(List.ofFn word).count tag := by
  have counted := List.countP_map (p := fun s => decide (s=tag))
    (f := word) (l := (finListing n).elements)
  have predicates : (fun s : A => s==tag)=(fun s => decide (s=tag)) := by
    funext s
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq,decide_eq_true_eq])
  have first : (List.ofFn word).count tag=
      ((finListing n).elements.filter (fun i => decide (word i=tag))).length := by
    simpa only [List.count_eq_countP,predicates,List.countP_eq_length_filter,
      finListing,List.finRange,List.map_ofFn,Function.comp_def] using counted
  change (subtypeListing (finListing n) (fun i => word i=tag)).elements.length=_
  rw [selection_size_listing]
  exact first.symm

noncomputable def markedTowerRefinedNamedWordLabels {A : Type} {n : Nat}
    (first second : Fin n → A) (same : (List.ofFn first).Perm (List.ofFn second)) : LabelIso (Fin n) (Fin n) :=
  (tagFiberCoordinates first).trans ((fiberwiseLabelIso (fun tag =>
    equalSizeLabelIso (tagFiberListing (finListing n) first tag) (tagFiberListing (finListing n) second tag)
      ((marked_tower_refined_named_word_ENTIRE_fiber_size first tag).trans
        ((same.count_eq tag).trans (marked_tower_refined_named_word_ENTIRE_fiber_size second tag).symm)))).trans
          (tagFiberCoordinates second).symm)

theorem marked_tower_refined_named_word_labels_ENTIRE_forward {A : Type} {n : Nat}
    (first second : Fin n → A) (same : (List.ofFn first).Perm (List.ofFn second)) (i : Fin n) :
    second ((markedTowerRefinedNamedWordLabels first second same).forward i)=first i :=
  ((equalSizeLabelIso (tagFiberListing (finListing n) first (first i))
    (tagFiberListing (finListing n) second (first i))
    ((marked_tower_refined_named_word_ENTIRE_fiber_size first (first i)).trans
      ((same.count_eq (first i)).trans (marked_tower_refined_named_word_ENTIRE_fiber_size second (first i)).symm))).forward ⟨i,rfl⟩).property

theorem marked_tower_refined_named_word_labels_ENTIRE_backward {A : Type} {n : Nat}
    (first second : Fin n → A) (same : (List.ofFn first).Perm (List.ofFn second)) (i : Fin n) :
    first ((markedTowerRefinedNamedWordLabels first second same).backward i)=second i := by
  have pushed := marked_tower_refined_named_word_labels_ENTIRE_forward first second same
    ((markedTowerRefinedNamedWordLabels first second same).backward i)
  rw [(markedTowerRefinedNamedWordLabels first second same).right_inverse] at pushed
  exact pushed.symm

/-- Physical ordered nonreturn target degrees and return bits. The source
M target tuples retain BOTH coordinates; no sorted orbit is substituted. -/
noncomputable def markedTowerRefinedCanonicalNamedTargets (size marks children : Nat) (present : Bool)
    (graph : LevelCanonicalChildWordGraph size marks children present) : Fin children → Nat×Bool :=
  fun i => (levelActualNonReturnDegree (levelNumericInputListing size marks children present) graph.val
    (levelNumericInputReturn size marks children present) (levelNumericChildVertex size marks children present i),
    levelActualReturnShot graph.val (levelNumericInputReturn size marks children present)
      (levelNumericChildVertex size marks children present i))

/-- Child permutations preserve the ENTIRE original refined key, including
hard return shooters, entry degree and every free degree/return pair. -/
theorem marked_tower_refined_canonical_child_ENTIRE_full_key_push
    (size marks children : Nat) (present : Bool) (labels : LabelIso (Fin children) (Fin children))
    (graph : LevelCanonicalChildWordGraph size marks children present) :
    markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children present)
      LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children present)
      ((levelCanonicalChildGraphLabels size marks children present labels).forward graph)=
    markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children present)
      LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children present) graph := by
  exact marked_tower_original_refined_key_ENTIRE_relabel
    (levelNumericInputListing size marks children present) (levelNumericInputListing size marks children present)
    (levelCanonicalChildPermutation size marks children present labels)
    (levelNumericInputEntry size marks children present) (levelNumericInputEntry size marks children present)
    LevelNumericInputMark LevelNumericInputChild LevelNumericInputMark LevelNumericInputChild
    (levelNumericInputReturn size marks children present) (levelNumericInputReturn size marks children present)
    (level_canonical_child_permutation_entry size marks children present labels)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (level_canonical_child_permutation_return size marks children present labels) graph

theorem marked_tower_refined_canonical_named_targets_ENTIRE_push
    (size marks children : Nat) (present : Bool) (labels : LabelIso (Fin children) (Fin children))
    (graph : LevelCanonicalChildWordGraph size marks children present) (i : Fin children) :
    markedTowerRefinedCanonicalNamedTargets size marks children present
      ((levelCanonicalChildGraphLabels size marks children present labels).forward graph) (labels.forward i)=
      markedTowerRefinedCanonicalNamedTargets size marks children present graph i := by
  let palette := levelCanonicalChildPermutation size marks children present labels
  let iso := transportedRelationIso palette graph.val
  have degree := level_actual_nonreturn_degree_iso (levelNumericInputListing size marks children present)
    (levelNumericInputListing size marks children present) iso (levelNumericInputReturn size marks children present)
    (levelNumericChildVertex size marks children present i)
  have shot := level_actual_return_shot_iso iso (levelNumericInputReturn size marks children present)
    (levelNumericChildVertex size marks children present i)
  change levelActualNonReturnDegree (levelNumericInputListing size marks children present)
    ((levelCanonicalChildGraphLabels size marks children present labels).forward graph).val
    ((levelNumericInputReturn size marks children present).map palette.forward)
    (palette.forward (levelNumericChildVertex size marks children present i))=_ at degree
  change levelActualReturnShot ((levelCanonicalChildGraphLabels size marks children present labels).forward graph).val
    ((levelNumericInputReturn size marks children present).map palette.forward)
    (palette.forward (levelNumericChildVertex size marks children present i))=_ at shot
  rw [level_canonical_child_permutation_return,level_canonical_child_permutation_child] at degree shot
  exact Prod.ext degree shot

section RefinedNamedPermutationFibers
variable {A : Type} (size marks children : Nat) (present : Bool)
local notation "Graphs" => LevelCanonicalChildWordGraph size marks children present
local notation "targets" => markedTowerRefinedCanonicalNamedTargets size marks children present
local notation "rawKey" => markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children present)
  LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children present)

abbrev MarkedTowerRefinedCanonicalNamedFiber (project : MarkedTowerRefinedLevelRawKey → A)
    (word : Fin children → Nat×Bool) (wanted : A) :=
  {graph : Graphs // targets graph=word ∧ project (rawKey graph)=wanted}

noncomputable def markedTowerRefinedCanonicalNamedFiberListing (project : MarkedTowerRefinedLevelRawKey → A)
    (word : Fin children → Nat×Bool) (wanted : A) :
    FiniteListing (MarkedTowerRefinedCanonicalNamedFiber size marks children present project word wanted) :=
  subtypeListing (levelMarkedFlatGraphListing (levelNumericInputListing size marks children present)
    (levelNumericInputEntry size marks children present) (fun a => LevelNumericInputMark a ∨ LevelNumericInputChild a)
    (levelNumericInputReturn size marks children present)) _

/-- The genuine graph permutation selects an arbitrary named target word,
retaining all other refined data. Repeated tags use explicit slot bijections. -/
theorem marked_tower_refined_named_targets_ENTIRE_permutation_selection
    (first second : Fin children → Nat×Bool) (same : (List.ofFn first).Perm (List.ofFn second)) (graph : Graphs) :
    targets graph=first ↔ targets ((levelCanonicalChildGraphLabels size marks children present
      (markedTowerRefinedNamedWordLabels first second same)).forward graph)=second := by
  let labels := markedTowerRefinedNamedWordLabels first second same
  constructor
  · intro selected
    funext i
    have pushed := marked_tower_refined_canonical_named_targets_ENTIRE_push size marks children present labels graph (labels.backward i)
    rw [labels.right_inverse,selected] at pushed
    exact pushed.trans (marked_tower_refined_named_word_labels_ENTIRE_backward first second same i)
  · intro selected
    funext i
    have pushed := marked_tower_refined_canonical_named_targets_ENTIRE_push size marks children present labels graph i
    rw [selected] at pushed
    exact pushed.symm.trans (marked_tower_refined_named_word_labels_ENTIRE_forward first second same i)

/-- BOTH entire original graph-fiber maps retain every projected refined
coordinate: in particular hard q and the full free-degree/return multiset. -/
noncomputable def markedTowerRefinedCanonicalNamedFiberPermutationLabels
    (project : MarkedTowerRefinedLevelRawKey → A) (first second : Fin children → Nat×Bool)
    (same : (List.ofFn first).Perm (List.ofFn second)) (wanted : A) :
    LabelIso (MarkedTowerRefinedCanonicalNamedFiber size marks children present project first wanted)
      (MarkedTowerRefinedCanonicalNamedFiber size marks children present project second wanted) := by
  let labels := markedTowerRefinedNamedWordLabels first second same
  let graphs := levelCanonicalChildGraphLabels size marks children present labels
  have key : ∀ graph,project (rawKey (graphs.forward graph))=project (rawKey graph) :=
    fun graph => congrArg project (marked_tower_refined_canonical_child_ENTIRE_full_key_push size marks children present labels graph)
  exact {
    forward := fun graph => ⟨graphs.forward graph.val,
      (marked_tower_refined_named_targets_ENTIRE_permutation_selection size marks children present first second same graph.val).mp graph.property.1,
      (key graph.val).trans graph.property.2⟩
    backward := fun graph => ⟨graphs.backward graph.val,
      (marked_tower_refined_named_targets_ENTIRE_permutation_selection size marks children present first second same
        (graphs.backward graph.val)).mpr ((congrArg targets (graphs.right_inverse graph.val)).trans graph.property.1),
      (key (graphs.backward graph.val)).symm.trans
        ((congrArg (fun original => project (rawKey original)) (graphs.right_inverse graph.val)).trans graph.property.2)⟩
    left_inverse := fun graph => Subtype.ext (graphs.left_inverse graph.val)
    right_inverse := fun graph => Subtype.ext (graphs.right_inverse graph.val) }

noncomputable def markedTowerRefinedCanonicalNamedCoefficient (project : MarkedTowerRefinedLevelRawKey → A)
    (word : Fin children → Nat×Bool) (wanted : A) : Nat :=
  finiteCardinality ⟨markedTowerRefinedCanonicalNamedFiberListing size marks children present project word wanted⟩

theorem marked_tower_refined_named_coefficient_ENTIRE_permutation
    (project : MarkedTowerRefinedLevelRawKey → A) (first second : Fin children → Nat×Bool)
    (same : (List.ofFn first).Perm (List.ofFn second)) (wanted : A) :
    markedTowerRefinedCanonicalNamedCoefficient size marks children present project first wanted=
      markedTowerRefinedCanonicalNamedCoefficient size marks children present project second wanted := by
  let labels := markedTowerRefinedCanonicalNamedFiberPermutationLabels size marks children present project first second same wanted
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

abbrev MarkedTowerRefinedCanonicalNamedOrbitFiber (project : MarkedTowerRefinedLevelRawKey → A)
    (word : Fin children → Nat×Bool) (wanted : A) :=
  {graph : Graphs // (List.ofFn (targets graph)).Perm (List.ofFn word) ∧ project (rawKey graph)=wanted}

noncomputable def markedTowerRefinedCanonicalNamedOrbitFiberListing (project : MarkedTowerRefinedLevelRawKey → A)
    (word : Fin children → Nat×Bool) (wanted : A) :
    FiniteListing (MarkedTowerRefinedCanonicalNamedOrbitFiber size marks children present project word wanted) :=
  subtypeListing (levelMarkedFlatGraphListing (levelNumericInputListing size marks children present)
    (levelNumericInputEntry size marks children present) (fun a => LevelNumericInputMark a ∨ LevelNumericInputChild a)
    (levelNumericInputReturn size marks children present)) _

end RefinedNamedPermutationFibers

/-- Decode a genuine distinct-permutation word at the original child slots. -/
def markedTowerRefinedPermutationFunction {A : Type} {n : Nat} (word : Fin n → A)
    (candidate : {xs : List A // xs.Perm (List.ofFn word)}) : Fin n → A :=
  fun i => candidate.val[i.val]'(by have size := candidate.property.length_eq;rw [List.length_ofFn] at size;omega)

theorem marked_tower_refined_permutation_function_ENTIRE_word {A : Type} {n : Nat} (word : Fin n → A)
    (candidate : {xs : List A // xs.Perm (List.ofFn word)}) :
    List.ofFn (markedTowerRefinedPermutationFunction word candidate)=candidate.val := by
  apply List.ext_getElem
  · simp only [List.length_ofFn];exact (candidate.property.length_eq.trans List.length_ofFn).symm
  · intro i hi hj
    simp only [markedTowerRefinedPermutationFunction,List.getElem_ofFn]

theorem marked_tower_refined_permutation_function_ENTIRE_ofFn {A : Type} {n : Nat} (word other : Fin n → A)
    (same : (List.ofFn other).Perm (List.ofFn word)) :
    markedTowerRefinedPermutationFunction word ⟨List.ofFn other,same⟩=other := by
  funext i
  simp only [markedTowerRefinedPermutationFunction,List.getElem_ofFn]

section RefinedNamedOrbitPartition
variable {A : Type} (size marks children : Nat) (present : Bool)
local notation "Graphs" => LevelCanonicalChildWordGraph size marks children present
local notation "targets" => markedTowerRefinedCanonicalNamedTargets size marks children present
local notation "rawKey" => markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children present)
  LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children present)

/-- BOTH whole graph/orbit-indexed named-fiber maps. The permutation set is
complete and duplicate-free, and the physical child slots stay fixed. -/
noncomputable def markedTowerRefinedCanonicalNamedOrbitPartitionLabels
    (project : MarkedTowerRefinedLevelRawKey → A) (word : Fin children → Nat×Bool) (wanted : A) :
    LabelIso (MarkedTowerRefinedCanonicalNamedOrbitFiber size marks children present project word wanted)
      (Sigma (fun candidate : {xs : List (Nat×Bool) // xs.Perm (List.ofFn word)} =>
        MarkedTowerRefinedCanonicalNamedFiber size marks children present project
          (markedTowerRefinedPermutationFunction word candidate) wanted)) := by
  let tag := fun graph : MarkedTowerRefinedCanonicalNamedOrbitFiber size marks children present project word wanted =>
    (⟨List.ofFn (targets graph.val),graph.property.1⟩ : {xs : List (Nat×Bool) // xs.Perm (List.ofFn word)})
  let fibers := fun candidate : {xs : List (Nat×Bool) // xs.Perm (List.ofFn word)} =>
    ({forward := fun graph : TagFiber tag candidate =>
        ⟨graph.val.val,by
          funext i
          have words := (congrArg Subtype.val graph.property).trans
            (marked_tower_refined_permutation_function_ENTIRE_word word candidate).symm
          have positionValue := congrArg (fun xs : List (Nat×Bool) => xs[i.val]?) words
          change (List.ofFn (targets graph.val.val))[i.val]?=
            (List.ofFn (markedTowerRefinedPermutationFunction word candidate))[i.val]? at positionValue
          simpa only [List.getElem?_ofFn,i.isLt,dite_true,Option.some.injEq] using positionValue,
          graph.val.property.2⟩,
      backward := fun graph : MarkedTowerRefinedCanonicalNamedFiber size marks children present project
          (markedTowerRefinedPermutationFunction word candidate) wanted =>
        ⟨⟨graph.val,by
            have same := (congrArg List.ofFn graph.property.1).trans
              (marked_tower_refined_permutation_function_ENTIRE_word word candidate)
            exact same ▸ candidate.property,
          graph.property.2⟩,Subtype.ext ((congrArg List.ofFn graph.property.1).trans
            (marked_tower_refined_permutation_function_ENTIRE_word word candidate))⟩,
      left_inverse := fun graph => Subtype.ext (Subtype.ext rfl),
      right_inverse := fun graph => Subtype.ext rfl} :
      LabelIso (TagFiber tag candidate) (MarkedTowerRefinedCanonicalNamedFiber size marks children present project
        (markedTowerRefinedPermutationFunction word candidate) wanted))
  exact (tagFiberCoordinates tag).trans (fiberwiseLabelIso fibers)

/-- Exact WHOLE orbit coefficient, derived from BOTH physical graph maps:
number of DISTINCT target orders times each complete refined named fiber. -/
theorem marked_tower_refined_named_orbit_ENTIRE_multiplicity
    (project : MarkedTowerRefinedLevelRawKey → A) (word : Fin children → Nat×Bool) (wanted : A) :
    finiteCardinality ⟨markedTowerRefinedCanonicalNamedOrbitFiberListing size marks children present project word wanted⟩=
      (markedTowerSourceWordPermutations (List.ofFn word)).length*
        markedTowerRefinedCanonicalNamedCoefficient size marks children present project word wanted := by
  let labels := markedTowerRefinedCanonicalNamedOrbitPartitionLabels size marks children present project word wanted
  let words := markedTowerSourcePermutationListing (List.ofFn word)
  let families := fun candidate : {xs : List (Nat×Bool) // xs.Perm (List.ofFn word)} =>
    (⟨markedTowerRefinedCanonicalNamedFiberListing size marks children present project
      (markedTowerRefinedPermutationFunction word candidate) wanted⟩ : Nonempty (FiniteListing
        (MarkedTowerRefinedCanonicalNamedFiber size marks children present project
          (markedTowerRefinedPermutationFunction word candidate) wanted)))
  let indexed := sigmaListing words (fun candidate => markedTowerRefinedCanonicalNamedFiberListing size marks children present project
    (markedTowerRefinedPermutationFunction word candidate) wanted)
  have split := cardinality_bijection
    ⟨markedTowerRefinedCanonicalNamedOrbitFiberListing size marks children present project word wanted⟩
    ⟨indexed⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  have counted := cardinality_sigma words families ⟨indexed⟩
  have constant : ∀ candidate : {xs : List (Nat×Bool) // xs.Perm (List.ofFn word)},
      finiteCardinality (families candidate)=markedTowerRefinedCanonicalNamedCoefficient size marks children present project word wanted := by
    intro candidate
    exact marked_tower_refined_named_coefficient_ENTIRE_permutation size marks children present project
      (markedTowerRefinedPermutationFunction word candidate) word
      ((marked_tower_refined_permutation_function_ENTIRE_word word candidate) ▸ candidate.property) wanted
  rw [split,counted]
  rw [congrArg List.sum (List.map_congr_left (fun candidate _ => constant candidate)),sum_map_constant]
  simp only [words,markedTowerSourcePermutationListing,List.length_map,List.length_attach]

end RefinedNamedOrbitPartition
/-- Literal canonical child labels, with no reordering of the physical slots. -/
def markedTowerRefinedCanonicalChildRosterLabels (size marks children : Nat) (present : Bool) :
    LabelIso (Fin children) {v : LevelNumericInputVertex size marks children present // LevelNumericInputChild v} where
  forward := fun i => ⟨levelNumericChildVertex size marks children present i,rfl⟩
  backward := by
    rintro ⟨⟨color,i⟩,child⟩
    change color=.inr (some true) at child
    cases child
    exact i
  left_inverse := fun _ => rfl
  right_inverse := by
    rintro ⟨⟨color,i⟩,child⟩
    change color=.inr (some true) at child
    cases child
    rfl

/-- The actual refined source child-key field is EXACTLY the sorted
physical ordered nonreturn degree/return word used by the fiber maps. -/
theorem marked_tower_refined_canonical_ENTIRE_sorted_targets
    (size marks children : Nat) (present : Bool)
    (graph : LevelCanonicalChildWordGraph size marks children present) :
    (markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children present)
      LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children present) graph).2.2.1=
      (List.ofFn (markedTowerRefinedCanonicalNamedTargets size marks children present graph)).mergeSort markedTowerLevelRawChildLE := by
  rw [marked_tower_original_flat_ENTIRE_refined_physical_key]
  change markedTowerFlatRefinedChildWord _ graph.val _ _ _=_
  apply marked_tower_level_raw_child_words_ENTIRE_equal
  · exact List.pairwise_mergeSort marked_tower_level_raw_child_order_ENTIRE_transitive marked_tower_level_raw_child_order_ENTIRE_total _
  · exact List.pairwise_mergeSort marked_tower_level_raw_child_order_ENTIRE_transitive marked_tower_level_raw_child_order_ENTIRE_total _
  · intro tag
    rw [marked_tower_flat_refined_child_word_ENTIRE_count,(List.mergeSort_perm _ _).count_eq]
    let listing := levelNumericInputListing size marks children present
    let h := levelNumericInputEntry size marks children present
    let physical := fun a : LevelNumericInputVertex size marks children present =>
      (levelActualNonReturnDegree listing graph.val (levelNumericInputReturn size marks children present) a,
        levelActualReturnShot graph.val (levelNumericInputReturn size marks children present) a)=tag
    have indexed : (List.ofFn (markedTowerRefinedCanonicalNamedTargets size marks children present graph)).count tag=
        selectionSize (finListing children).elements (fun i => markedTowerRefinedCanonicalNamedTargets size marks children present graph i=tag) :=
      (marked_tower_refined_named_word_ENTIRE_fiber_size _ tag).symm.trans (selection_size_listing _ _)
    have relabeled := selection_size_marked_relabel (finListing children) (subtypeListing listing LevelNumericInputChild)
      (markedTowerRefinedCanonicalChildRosterLabels size marks children present)
      (fun i => markedTowerRefinedCanonicalNamedTargets size marks children present graph i=tag)
      (fun a => physical a.val) (fun _ => Iff.rfl)
    have restricted := contained_selection_size listing (S:=LevelNumericInputChild)
      (P:=fun a => LevelNumericInputChild a ∧ a≠h ∧ physical a) (fun _ selected => selected.1)
    have predicates : subsetRestriction LevelNumericInputChild (fun a => LevelNumericInputChild a ∧ a≠h ∧ physical a)=
        (fun a : {v : LevelNumericInputVertex size marks children present // LevelNumericInputChild v} => physical a.val) := by
      funext a
      apply propext
      exact ⟨fun selected => selected.2.2,fun selected =>
        ⟨a.property,(levelNumericInputColorSpec size marks children present).childNonroot _ a.property,selected⟩⟩
    rw [predicates] at restricted
    exact ((indexed.trans relabeled).trans restricted).symm

/-- The exact source acc dictionary before distinct-target permutation
expansion. The independent payload keeps every non-target refined field. -/
noncomputable def markedTowerRefinedSourceLiteralNamedAccumulator {A : Type} [DecidableEq A]
    (project : MarkedTowerRefinedLevelRawKey → A) (table : FiniteWeightedTable MarkedTowerRefinedLevelRawKey) :
    FiniteWeightedTable (A×List (Nat×Bool)) :=
  weightedTableCoalesce (weightedTablePushforward (fun key => (project key,key.2.2.1)) table)

/-- Actual level-source observation on the genuine canonical physical
profile, with all source FF and seven-helper effects retained. -/
theorem marked_tower_refined_source_literal_named_ENTIRE_level_physical_observation
    {K V : Type} (size marks children : Nat) (present : Bool) (guard : marks+children+bitValue present≤size)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1)
    (observe : MarkedTowerRefinedLevelRawKey → Int) :
    weightedTableObservation (markedTowerRefinedSourceLiteralLevelSource size marks children present cache).1 observe=
      ((levelMarkedFlatGraphListing (levelNumericInputListing size marks children present)
        (levelNumericInputEntry size marks children present) (fun a => LevelNumericInputMark a ∨ LevelNumericInputChild a)
        (levelNumericInputReturn size marks children present)).elements.map (fun graph =>
          observe (markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children present)
            LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children present) graph))).sum := by
  let listing := levelNumericInputListing size marks children present
  let h := levelNumericInputEntry size marks children present
  let ret := levelNumericInputReturn size marks children present
  have same : ∀ key,weightedTableLookup (markedTowerRefinedSourceLiteralLevelSource size marks children present cache).1 key=
      weightedTableLookup (markedTowerRefinedOriginalKeyStock (h:=h) listing LevelNumericInputMark LevelNumericInputChild ret) key := by
    intro key
    have counted := (marked_tower_refined_source_literal_assembly_ENTIRE_level_original_physical_graph_count listing
      (levelNumericInputColorSpec size marks children present) cache valid key).1
    have actual : weightedTableLookup (markedTowerRefinedSourceLiteralLevelSource size marks children present cache).1 key=
        (finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h
          (fun a => LevelNumericInputMark a ∨ LevelNumericInputChild a) ret)
          (fun graph => markedTowerOriginalRefinedLevelRawKey listing LevelNumericInputMark LevelNumericInputChild ret graph=key)⟩ : Int) := by
      simpa only [listing,h,ret,level_numeric_input_parent_size size marks children present guard,
        level_numeric_input_mark_count,level_numeric_input_child_count,level_numeric_input_return_flag,Nat.add_sub_cancel] using counted
    exact actual.trans (marked_tower_refined_original_stock_ENTIRE_full_fiber listing LevelNumericInputMark LevelNumericInputChild ret key).symm
  rw [weighted_table_lookup_observation_ext _ _ same]
  exact marked_tower_refined_original_stock_ENTIRE_observation listing LevelNumericInputMark LevelNumericInputChild ret observe

theorem marked_tower_refined_source_literal_named_accumulator_ENTIRE_lookup
    {A : Type} [DecidableEq A] (project : MarkedTowerRefinedLevelRawKey → A)
    (table : FiniteWeightedTable MarkedTowerRefinedLevelRawKey) (wanted : A) (word : List (Nat×Bool)) :
    weightedTableLookup (markedTowerRefinedSourceLiteralNamedAccumulator project table) (wanted,word)=
      weightedTableObservation table (fun key => if (project key,key.2.2.1)=(wanted,word) then 1 else 0) := by
  unfold weightedTableLookup markedTowerRefinedSourceLiteralNamedAccumulator
  rw [weighted_table_coalesce_observation,weighted_table_pushforward_observation]

/-- Literal sorted-key selection iff the genuine ordered physical word is
in the complete permutation orbit; all independent payload fields are retained. -/
theorem marked_tower_refined_canonical_named_ENTIRE_orbit_key_iff
    {A : Type} (size marks children : Nat) (present : Bool)
    (project : MarkedTowerRefinedLevelRawKey → A) (word : Fin children → Nat×Bool) (wanted : A)
    (graph : LevelCanonicalChildWordGraph size marks children present) :
    ((project (markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children present)
        LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children present) graph),
      (markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children present)
        LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children present) graph).2.2.1)=
        (wanted,(List.ofFn word).mergeSort markedTowerLevelRawChildLE)) ↔
      (List.ofFn (markedTowerRefinedCanonicalNamedTargets size marks children present graph)).Perm (List.ofFn word) ∧
        project (markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children present)
          LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children present) graph)=wanted := by
  rw [Prod.mk.injEq,marked_tower_refined_canonical_ENTIRE_sorted_targets,
    marked_tower_source_child_sort_ENTIRE_permutation]
  exact and_comm

/-- Independent original graph census for the complete sorted-key selection. -/
theorem marked_tower_refined_canonical_named_ENTIRE_orbit_indicator_count
    {A : Type} [DecidableEq A] (size marks children : Nat) (present : Bool)
    (project : MarkedTowerRefinedLevelRawKey → A) (word : Fin children → Nat×Bool) (wanted : A) :
    ((levelMarkedFlatGraphListing (levelNumericInputListing size marks children present)
      (levelNumericInputEntry size marks children present) (fun a => LevelNumericInputMark a ∨ LevelNumericInputChild a)
      (levelNumericInputReturn size marks children present)).elements.map (fun graph =>
        if (project (markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children present)
            LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children present) graph),
          (markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children present)
            LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children present) graph).2.2.1)=
            (wanted,(List.ofFn word).mergeSort markedTowerLevelRawChildLE) then (1:Int) else 0)).sum=
      (finiteCardinality ⟨markedTowerRefinedCanonicalNamedOrbitFiberListing size marks children present project word wanted⟩ : Int) := by
  let listing := levelMarkedFlatGraphListing (levelNumericInputListing size marks children present)
    (levelNumericInputEntry size marks children present) (fun a => LevelNumericInputMark a ∨ LevelNumericInputChild a)
    (levelNumericInputReturn size marks children present)
  let selected := fun graph : LevelCanonicalChildWordGraph size marks children present =>
    (List.ofFn (markedTowerRefinedCanonicalNamedTargets size marks children present graph)).Perm (List.ofFn word) ∧
      project (markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children present)
        LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children present) graph)=wanted
  let source := fun graph : LevelCanonicalChildWordGraph size marks children present =>
    if (project (markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children present)
        LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children present) graph),
      (markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children present)
        LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children present) graph).2.2.1)=
        (wanted,(List.ofFn word).mergeSort markedTowerLevelRawChildLE) then (1:Int) else 0
  have point : ∀ graph,source graph=(if selected graph then (1:Int) else 0) := by
    intro graph
    have same := marked_tower_refined_canonical_named_ENTIRE_orbit_key_iff size marks children present project word wanted graph
    dsimp only [source]
    by_cases chosen : selected graph
    · rw [ite_eq_left (same.mpr chosen),ite_eq_left chosen]
    · rw [ite_eq_right (fun h => chosen (same.mp h)),ite_eq_right chosen]
  have sums : (listing.elements.map source).sum=(listing.elements.map (fun graph => if selected graph then (1:Int) else 0)).sum :=
    congrArg List.sum (List.map_congr_left (fun graph _ => point graph))
  exact sums.trans (finite_listing_indicator_count_integer listing selected)

/-- The WHOLE literal source accumulator coefficient equals the genuine
physical permutation orbit, including every original free/return coordinate. -/
theorem marked_tower_refined_source_literal_named_accumulator_ENTIRE_orbit_count
    {A K V : Type} [DecidableEq A] (size marks children : Nat) (present : Bool) (guard : marks+children+bitValue present≤size)
    (project : MarkedTowerRefinedLevelRawKey → A) (word : Fin children → Nat×Bool) (wanted : A)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    weightedTableLookup (markedTowerRefinedSourceLiteralNamedAccumulator project
      (markedTowerRefinedSourceLiteralLevelSource size marks children present cache).1)
      (wanted,(List.ofFn word).mergeSort markedTowerLevelRawChildLE)=
      (finiteCardinality ⟨markedTowerRefinedCanonicalNamedOrbitFiberListing size marks children present project word wanted⟩ : Int) := by
  rw [marked_tower_refined_source_literal_named_accumulator_ENTIRE_lookup,
    marked_tower_refined_source_literal_named_ENTIRE_level_physical_observation size marks children present guard cache valid]
  exact marked_tower_refined_canonical_named_ENTIRE_orbit_indicator_count size marks children present project word wanted

/-- End-to-end SOURCE numerator/multiplicity identity for every full refined
payload. Equal target-order fibers were proved by BOTH physical graph maps. -/
theorem marked_tower_refined_source_literal_named_accumulator_ENTIRE_multiplicity
    {A K V : Type} [DecidableEq A] (size marks children : Nat) (present : Bool) (guard : marks+children+bitValue present≤size)
    (project : MarkedTowerRefinedLevelRawKey → A) (word : Fin children → Nat×Bool) (wanted : A)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    weightedTableLookup (markedTowerRefinedSourceLiteralNamedAccumulator project
      (markedTowerRefinedSourceLiteralLevelSource size marks children present cache).1)
      (wanted,(List.ofFn word).mergeSort markedTowerLevelRawChildLE)=
      ((markedTowerSourceWordPermutations (List.ofFn word)).length : Int)*
        (markedTowerRefinedCanonicalNamedCoefficient size marks children present project word wanted : Int) := by
  rw [marked_tower_refined_source_literal_named_accumulator_ENTIRE_orbit_count size marks children present guard project word wanted cache valid,
    marked_tower_refined_named_orbit_ENTIRE_multiplicity,Int.natCast_mul]

/-- Exact distinct-target division counts the ENTIRE original named graph
fiber and satisfies the literal source divmod assertion, for arbitrary cache
state and all physical orders. It is not just a total-M count. -/
theorem marked_tower_refined_source_literal_named_accumulator_ENTIRE_divmod
    {A K V : Type} [DecidableEq A] (size marks children : Nat) (present : Bool) (guard : marks+children+bitValue present≤size)
    (project : MarkedTowerRefinedLevelRawKey → A) (word : Fin children → Nat×Bool) (wanted : A)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    let numerator := weightedTableLookup (markedTowerRefinedSourceLiteralNamedAccumulator project
      (markedTowerRefinedSourceLiteralLevelSource size marks children present cache).1)
      (wanted,(List.ofFn word).mergeSort markedTowerLevelRawChildLE)
    let divisor : Int := (markedTowerSourceWordPermutations (List.ofFn word)).length
    numerator/divisor=(markedTowerRefinedCanonicalNamedCoefficient size marks children present project word wanted : Int) ∧
      numerator%divisor=0 ∧ MarkedTowerRefinedSourceLiteralFFModels
        (markedTowerRefinedSourceLiteralLevelSource size marks children present cache).2.1 ∧
      markedTowerRefinedShapeFFForeignView (markedTowerRefinedSourceLiteralLevelSource size marks children present cache).2.1=
        markedTowerRefinedShapeFFForeignView cache.1 := by
  dsimp only
  rw [marked_tower_refined_source_literal_named_accumulator_ENTIRE_multiplicity size marks children present guard project word wanted cache valid]
  have positive := marked_tower_source_word_permutations_ENTIRE_positive (List.ofFn word)
  have nonzero : ((markedTowerSourceWordPermutations (List.ofFn word)).length : Int)≠0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt positive)
  have run := marked_tower_refined_source_literal_assembly_ENTIRE_level_dictionary size marks children present cache valid
  exact ⟨Int.mul_ediv_cancel_left _ nonzero,Int.mul_emod_right _ _,run.2⟩

/-- Literal _ffd_M_table acc key: unlike the orbit helper it does not add
a target sort; the level-source key order was derived physically above. -/
def markedTowerRefinedSourceLiteralMTableAccumulatorKey (key : MarkedTowerRefinedLevelRawKey) :
    MarkedTowerRefinedMOrbitKey := (key.2.2.2.1+bitValue key.2.1,key.2.2.1,key.2.2.2.2)

noncomputable def markedTowerRefinedSourceLiteralMTableAccumulator
    (table : FiniteWeightedTable MarkedTowerRefinedLevelRawKey) : FiniteWeightedTable MarkedTowerRefinedMOrbitKey :=
  markedTowerRefinedOrbitAggregate markedTowerRefinedSourceLiteralMTableAccumulatorKey table

/-- Both independent non-target populations of the refined M table. -/
def markedTowerRefinedSourceLiteralMNamedPayload (key : MarkedTowerRefinedLevelRawKey) : Nat×List (Nat×Bool) :=
  (key.2.2.2.1+bitValue key.2.1,key.2.2.2.2)

theorem marked_tower_refined_source_literal_M_accumulator_ENTIRE_rebracket_lookup
    (table : FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (q : Nat) (word free : List (Nat×Bool)) :
    weightedTableLookup (markedTowerRefinedSourceLiteralMTableAccumulator table) (q,word,free)=
      weightedTableLookup (markedTowerRefinedSourceLiteralNamedAccumulator markedTowerRefinedSourceLiteralMNamedPayload table)
        ((q,free),word) := by
  unfold weightedTableLookup markedTowerRefinedSourceLiteralMTableAccumulator markedTowerRefinedOrbitAggregate
    markedTowerRefinedSourceLiteralNamedAccumulator
  rw [weighted_table_coalesce_observation,weighted_table_pushforward_observation,
    weighted_table_coalesce_observation,weighted_table_pushforward_observation]
  apply weighted_table_observation_congr
  intro key
  simp only [markedTowerRefinedSourceLiteralMTableAccumulatorKey,markedTowerRefinedSourceLiteralMNamedPayload,
    Prod.mk.injEq,and_assoc,and_comm]

/-- ENTIRE original refined M fiber, not its total-M marginal: literal
source accumulation and distinct-target division retain q, every named child
and the full free-degree/return multiset at every physical order. -/
theorem marked_tower_refined_source_literal_M_accumulator_ENTIRE_named_divmod
    {K V : Type} (m J sig : Nat) (guard : sig+J+1≤m)
    (q : Nat) (word : Fin J → Nat×Bool) (free : List (Nat×Bool))
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    let run := markedTowerRefinedSourceLiteralLevelSource m sig J true cache
    let numerator := weightedTableLookup (markedTowerRefinedSourceLiteralMTableAccumulator run.1)
      (q,(List.ofFn word).mergeSort markedTowerLevelRawChildLE,free)
    let divisor : Int := (markedTowerSourceWordPermutations (List.ofFn word)).length
    numerator/divisor=(markedTowerRefinedCanonicalNamedCoefficient m sig J true
      markedTowerRefinedSourceLiteralMNamedPayload word (q,free) : Int) ∧ numerator%divisor=0 ∧
      MarkedTowerRefinedSourceLiteralFFModels run.2.1 ∧
      markedTowerRefinedShapeFFForeignView run.2.1=markedTowerRefinedShapeFFForeignView cache.1 := by
  dsimp only
  rw [marked_tower_refined_source_literal_M_accumulator_ENTIRE_rebracket_lookup]
  exact marked_tower_refined_source_literal_named_accumulator_ENTIRE_divmod m sig J true guard
    markedTowerRefinedSourceLiteralMNamedPayload word (q,free) cache valid

/-- Actual source-issued M order derives its full profile guard; no new
alphabet premise is supplied to obtain the complete refined quotient. -/
theorem marked_tower_refined_source_literal_M_accumulator_ENTIRE_issued_named_divmod
    {K V : Type} (sigma sing J q : Nat) (word : Fin J → Nat×Bool) (free : List (Nat×Bool))
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    let run := markedTowerRefinedSourceLiteralLevelSource (1+sigma+sing+J) sigma J true cache
    let numerator := weightedTableLookup (markedTowerRefinedSourceLiteralMTableAccumulator run.1)
      (q,(List.ofFn word).mergeSort markedTowerLevelRawChildLE,free)
    let divisor : Int := (markedTowerSourceWordPermutations (List.ofFn word)).length
    numerator/divisor=(markedTowerRefinedCanonicalNamedCoefficient (1+sigma+sing+J) sigma J true
      markedTowerRefinedSourceLiteralMNamedPayload word (q,free) : Int) ∧ numerator%divisor=0 ∧
      MarkedTowerRefinedSourceLiteralFFModels run.2.1 ∧
      markedTowerRefinedShapeFFForeignView run.2.1=markedTowerRefinedShapeFFForeignView cache.1 :=
  marked_tower_refined_source_literal_M_accumulator_ENTIRE_named_divmod (1+sigma+sing+J) J sigma (by omega)
    q word free cache valid

end ReducibleFlow.Formal

-- FR627: actual complete ordered M emission, derived physical row image/target inventory, every raw graph fiber and exact whole-source assertion/state correspondence.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- EVERY actual source level row has a genuine original physical graph.
Positive unique coefficients establish support; no alphabet is supplied. -/
theorem marked_tower_refined_source_literal_level_ENTIRE_row_graph_image
    {K V : Type} (size marks children : Nat) (present : Bool) (guard : marks+children+bitValue present≤size)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    ∀ row∈(markedTowerRefinedSourceLiteralLevelSource size marks children present cache).1,
      ∃ graph : LevelCanonicalChildWordGraph size marks children present,
        markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children present)
          LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children present) graph=row.1 := by
  have run := marked_tower_refined_source_literal_assembly_ENTIRE_level_dictionary size marks children present cache valid
  have cold := marked_tower_refined_pruned_cold_value_ENTIRE_dictionary size marks children present guard
  have unique := ((run.1.map Prod.fst).nodup_iff).mpr cold.2.1
  intro row member
  have positive := cold.1 row (run.1.mem_iff.mp member)
  have coefficient := marked_tower_source_table_ENTIRE_entry_lookup
    (markedTowerRefinedSourceLiteralLevelSource size marks children present cache).1 unique row member
  let observe : MarkedTowerRefinedLevelRawKey → Int := fun key => if key=row.1 then 1 else 0
  have observation := marked_tower_refined_source_literal_named_ENTIRE_level_physical_observation size marks children present guard cache valid observe
  have observed : weightedTableObservation (markedTowerRefinedSourceLiteralLevelSource size marks children present cache).1 observe=row.2 := by
    calc
      _=weightedTableLookup (markedTowerRefinedSourceLiteralLevelSource size marks children present cache).1 row.1 := by
        unfold weightedTableLookup
        apply weighted_table_observation_congr
        intro key
        dsimp only [observe]
        by_cases same : key=row.1
        · simp only [ite_eq_left same]
        · simp only [ite_eq_right same]
      _=row.2 := coefficient
  by_cases existsGraph : ∃ graph : LevelCanonicalChildWordGraph size marks children present,
      markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children present)
        LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children present) graph=row.1
  · exact existsGraph
  · have zero : ((levelMarkedFlatGraphListing (levelNumericInputListing size marks children present)
        (levelNumericInputEntry size marks children present) (fun a => LevelNumericInputMark a ∨ LevelNumericInputChild a)
        (levelNumericInputReturn size marks children present)).elements.map (fun graph =>
          observe (markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children present)
            LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children present) graph))).sum=0 := by
      rw [congrArg List.sum (List.map_congr_left (fun graph _ => show observe _=0 from ite_eq_right (fun same => existsGraph ⟨graph,same⟩)))]
      exact sum_map_zero_integer _
    rw [observed,zero] at observation
    omega

/-- Every acc key retains a physical graph with the SAME full payload
and literal target-word field, even after dictionary collision coalescing. -/
theorem marked_tower_refined_source_literal_named_accumulator_ENTIRE_key_graph_image
    {A K V : Type} [DecidableEq A] (size marks children : Nat) (present : Bool)
    (guard : marks+children+bitValue present≤size) (project : MarkedTowerRefinedLevelRawKey → A)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    WeightedTableKeyProperty (fun key : A×List (Nat×Bool) =>
      ∃ graph : LevelCanonicalChildWordGraph size marks children present,
        (project (markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children present)
            LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children present) graph),
          (markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children present)
            LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children present) graph).2.2.1)=key)
      (markedTowerRefinedSourceLiteralNamedAccumulator project
        (markedTowerRefinedSourceLiteralLevelSource size marks children present cache).1) := by
  unfold markedTowerRefinedSourceLiteralNamedAccumulator
  apply weighted_table_coalesce_key_property
  apply weighted_table_pushforward_key_property
  intro row member
  obtain ⟨graph,same⟩ := marked_tower_refined_source_literal_level_ENTIRE_row_graph_image size marks children present guard cache valid row member
  exact ⟨graph,congrArg (fun key : MarkedTowerRefinedLevelRawKey => (project key,key.2.2.1)) same⟩

/-- Source acc target sorting and exact physical child length are derived,
not assumed in the permutation emission loop. -/
theorem marked_tower_refined_source_literal_named_accumulator_ENTIRE_target_inventory
    {A K V : Type} [DecidableEq A] (size marks children : Nat) (present : Bool)
    (guard : marks+children+bitValue present≤size) (project : MarkedTowerRefinedLevelRawKey → A)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    ∀ row∈markedTowerRefinedSourceLiteralNamedAccumulator project
      (markedTowerRefinedSourceLiteralLevelSource size marks children present cache).1,
      row.1.2.mergeSort markedTowerLevelRawChildLE=row.1.2 ∧ row.1.2.length=children := by
  intro row member
  obtain ⟨graph,same⟩ := marked_tower_refined_source_literal_named_accumulator_ENTIRE_key_graph_image size marks children present guard project cache valid row member
  have targets := congrArg Prod.snd same
  rw [marked_tower_refined_canonical_ENTIRE_sorted_targets] at targets
  rw [←targets]
  exact ⟨marked_tower_refined_word_sort_ENTIRE_idempotent _,by simp only [List.length_mergeSort,List.length_ofFn]⟩

/-- Literal sorted key for a payload and complete target word. -/
def markedTowerRefinedSourceLiteralNamedSortedKey {A : Type} (key : A×List (Nat×Bool)) : A×List (Nat×Bool) :=
  (key.1,key.2.mergeSort markedTowerLevelRawChildLE)

/-- Actual distinct-permutation expansion of complete source acc rows.
Each whole coefficient is divided once and all dictionary keys are retained. -/
noncomputable def markedTowerRefinedSourceLiteralNamedExpand {A : Type} [DecidableEq A]
    (acc : FiniteWeightedTable (A×List (Nat×Bool))) : FiniteWeightedTable (A×List (Nat×Bool)) :=
  weightedTableCoalesce (acc.flatMap (fun row =>
    (markedTowerSourceWordPermutations row.1.2).map (fun word =>
      ((row.1.1,word),row.2/(markedTowerSourceWordPermutations row.1.2).length))))

theorem marked_tower_refined_source_literal_named_expand_ENTIRE_lookup
    {A : Type} [DecidableEq A] (acc : FiniteWeightedTable (A×List (Nat×Bool)))
    (unique : (acc.map Prod.fst).Nodup)
    (sorted : ∀ row ∈ acc,row.1.2.mergeSort markedTowerLevelRawChildLE=row.1.2)
    (wanted : (A×List (Nat×Bool))) :
    weightedTableLookup (markedTowerRefinedSourceLiteralNamedExpand acc) wanted=
      weightedTableLookup acc (markedTowerRefinedSourceLiteralNamedSortedKey wanted)/
        (markedTowerSourceWordPermutations wanted.2).length := by
  rw [markedTowerRefinedSourceLiteralNamedExpand]
  change weightedTableObservation (weightedTableCoalesce _) _=_
  rw [weighted_table_coalesce_observation]
  change weightedTableLookup (acc.flatMap _) wanted=_
  rw [marked_tower_source_table_ENTIRE_flatMap_lookup]
  have rowLookup : ∀ row ∈ acc,
      weightedTableLookup ((markedTowerSourceWordPermutations row.1.2).map (fun word =>
        ((row.1.1,word),row.2/(markedTowerSourceWordPermutations row.1.2).length))) wanted=
      (row.2/(markedTowerSourceWordPermutations wanted.2).length)*
        (if row.1=markedTowerRefinedSourceLiteralNamedSortedKey wanted then 1 else 0) := by
    intro row inside
    by_cases same : row.1=markedTowerRefinedSourceLiteralNamedSortedKey wanted
    · have coordinates := congrArg (fun k : (A×List (Nat×Bool)) => k.1) same
      change row.1.1=wanted.1 at coordinates
      have words := congrArg Prod.snd same
      have perm : row.1.2.Perm wanted.2 := words ▸ List.mergeSort_perm wanted.2 _
      have counts := marked_tower_source_word_permutations_ENTIRE_permutation_length perm
      have member := (marked_tower_source_word_permutations_ENTIRE_member row.1.2 wanted.2).mpr perm.symm
      rw [ite_eq_left same,Int.mul_one]
      unfold weightedTableLookup weightedTableObservation
      simp only [List.map_map,Function.comp_def]
      rw [counts]
      have point : ∀ word : List (Nat×Bool),
          row.2/(markedTowerSourceWordPermutations wanted.2).length*
            (if (row.1.1,word)=wanted then 1 else 0)=
          if word=wanted.2 then row.2/(markedTowerSourceWordPermutations wanted.2).length else 0 := by
        intro word
        rw [coordinates]
        by_cases equal : word=wanted.2
        · simp [equal]
        · have pair : (wanted.1,word)≠wanted := fun h => equal (congrArg Prod.snd h)
          simp [equal,pair]
      rw [congrArg List.sum (List.map_congr_left (fun word _ => point word))]
      exact sum_map_single_integer (uniqueList_nodup _) wanted.2 member _
    · rw [ite_eq_right same,Int.mul_zero]
      unfold weightedTableLookup weightedTableObservation
      simp only [List.map_map,Function.comp_def]
      have zero : ∀ word ∈ markedTowerSourceWordPermutations row.1.2,
          row.2/(markedTowerSourceWordPermutations row.1.2).length*
            (if (row.1.1,word)=wanted then 1 else 0)=0 := by
        intro word member
        have different : (row.1.1,word)≠wanted := by
          intro pair
          have perm := (marked_tower_source_word_permutations_ENTIRE_member row.1.2 word).mp member
          have second : row.1.2.mergeSort markedTowerLevelRawChildLE=wanted.2.mergeSort markedTowerLevelRawChildLE :=
            (marked_tower_source_child_sort_ENTIRE_permutation _ _).mpr
              (perm.symm.trans (congrArg Prod.snd pair ▸ List.Perm.refl word))
          apply same
          apply Prod.ext
          · change row.1.1=wanted.1
            have coordinate := congrArg (fun k : (A×List (Nat×Bool)) => k.1) pair
            exact coordinate
          · exact (sorted row inside).symm.trans second
        simp only [ite_eq_right different,Int.mul_zero]
      rw [congrArg List.sum (List.map_congr_left zero),sum_map_zero_integer]
  rw [congrArg List.sum (List.map_congr_left rowLookup)]
  have mapped := marked_tower_source_table_ENTIRE_map_weights_lookup acc unique
    (fun v => v/(markedTowerSourceWordPermutations wanted.2).length) (Int.zero_ediv _) (markedTowerRefinedSourceLiteralNamedSortedKey wanted)
  unfold weightedTableLookup weightedTableObservation at mapped
  simp only [List.map_map,Function.comp_def] at mapped
  exact mapped

/-- EVERY written acc coefficient has zero remainder at its OWN complete
permutation divisor. The physical key, target word and length are recovered. -/
theorem marked_tower_refined_source_literal_named_accumulator_ENTIRE_row_remainders
    {A K V : Type} [DecidableEq A] (size marks children : Nat) (present : Bool)
    (guard : marks+children+bitValue present≤size) (project : MarkedTowerRefinedLevelRawKey → A)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    ∀ row∈markedTowerRefinedSourceLiteralNamedAccumulator project
      (markedTowerRefinedSourceLiteralLevelSource size marks children present cache).1,
      row.2%((markedTowerSourceWordPermutations row.1.2).length : Int)=0 := by
  intro row member
  obtain ⟨graph,same⟩ := marked_tower_refined_source_literal_named_accumulator_ENTIRE_key_graph_image
    size marks children present guard project cache valid row member
  let word := markedTowerRefinedCanonicalNamedTargets size marks children present graph
  have targets : (List.ofFn word).mergeSort markedTowerLevelRawChildLE=row.1.2 :=
    (marked_tower_refined_canonical_ENTIRE_sorted_targets size marks children present graph).symm.trans (congrArg Prod.snd same)
  have keys : (row.1.1,(List.ofFn word).mergeSort markedTowerLevelRawChildLE)=row.1 := Prod.ext rfl targets
  have divide := marked_tower_refined_source_literal_named_accumulator_ENTIRE_divmod size marks children present guard
    project word row.1.1 cache valid
  dsimp only at divide
  let acc := markedTowerRefinedSourceLiteralNamedAccumulator project
    (markedTowerRefinedSourceLiteralLevelSource size marks children present cache).1
  have unique : (acc.map Prod.fst).Nodup := marked_tower_source_table_coalesce_ENTIRE_unique _
  have coefficient := marked_tower_source_table_ENTIRE_entry_lookup acc unique row member
  rw [keys] at divide
  rw [coefficient] at divide
  have counts : (markedTowerSourceWordPermutations row.1.2).length=(markedTowerSourceWordPermutations (List.ofFn word)).length := by
    rw [←targets]
    exact marked_tower_source_word_permutations_ENTIRE_permutation_length (List.mergeSort_perm _ _)
  rw [counts]
  exact divide.2.1

/-- Source group checking uses its own complete distinct-permutation divisor
at each acc row and propagates the first failed assertion. -/
noncomputable def markedTowerRefinedSourceLiteralNamedCheckedRows {A : Type} :
    FiniteWeightedTable (A×List (Nat×Bool)) → Except ((A×List (Nat×Bool))×Int) (FiniteWeightedTable (A×List (Nat×Bool)))
  | [] => .ok []
  | row::rows =>
    let divisor : Int := (markedTowerSourceWordPermutations row.1.2).length
    if row.2%divisor=0 then
      match markedTowerRefinedSourceLiteralNamedCheckedRows rows with
      | .error bad => .error bad
      | .ok rest => .ok (((markedTowerSourceWordPermutations row.1.2).map
          (fun word => ((row.1.1,word),row.2/divisor)))++rest)
    else .error row

noncomputable def markedTowerRefinedSourceLiteralNamedCheckedExpand {A : Type} [DecidableEq A]
    (acc : FiniteWeightedTable (A×List (Nat×Bool))) : Except ((A×List (Nat×Bool))×Int) (FiniteWeightedTable (A×List (Nat×Bool))) :=
  match markedTowerRefinedSourceLiteralNamedCheckedRows acc with
  | .error bad => .error bad
  | .ok table => .ok (weightedTableCoalesce table)

theorem marked_tower_refined_source_literal_named_checked_rows_ENTIRE_success
    {A : Type} (acc : FiniteWeightedTable (A×List (Nat×Bool)))
    (exactRows : ∀ row∈acc,row.2%((markedTowerSourceWordPermutations row.1.2).length : Int)=0) :
    markedTowerRefinedSourceLiteralNamedCheckedRows acc=.ok (acc.flatMap (fun row =>
      (markedTowerSourceWordPermutations row.1.2).map (fun word =>
        ((row.1.1,word),row.2/(markedTowerSourceWordPermutations row.1.2).length)))) := by
  induction acc with
  | nil => rfl
  | cons row rows ih =>
    have head := exactRows row List.mem_cons_self
    have tail := ih (fun entry inside => exactRows entry (List.mem_cons_of_mem _ inside))
    simp only [markedTowerRefinedSourceLiteralNamedCheckedRows,head,ite_true,tail,List.flatMap_cons]

/-- The ENTIRE source emission/assertion loop succeeds with the same keys,
zero entries and dictionary updates. No candidate permutation is omitted. -/
theorem marked_tower_refined_source_literal_named_expand_ENTIRE_checked_source
    {A K V : Type} [DecidableEq A] (size marks children : Nat) (present : Bool)
    (guard : marks+children+bitValue present≤size) (project : MarkedTowerRefinedLevelRawKey → A)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    let acc := markedTowerRefinedSourceLiteralNamedAccumulator project
      (markedTowerRefinedSourceLiteralLevelSource size marks children present cache).1
    markedTowerRefinedSourceLiteralNamedCheckedExpand acc=.ok (markedTowerRefinedSourceLiteralNamedExpand acc) := by
  dsimp only
  unfold markedTowerRefinedSourceLiteralNamedCheckedExpand markedTowerRefinedSourceLiteralNamedExpand
  rw [marked_tower_refined_source_literal_named_checked_rows_ENTIRE_success _
    (marked_tower_refined_source_literal_named_accumulator_ENTIRE_row_remainders size marks children present guard project cache valid)]

/-- Actual ordered-table miss: one literal level call, then whole acc-row
permutation expansion. It never calls or writes either orbit-table LRU. -/
noncomputable def markedTowerRefinedSourceLiteralNamedTableMiss {A K V : Type} [DecidableEq A]
    (size marks children : Nat) (present : Bool) (project : MarkedTowerRefinedLevelRawKey → A)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) :
    FiniteWeightedTable (A×List (Nat×Bool))×MarkedTowerRefinedSourceLiteralLevelContext K V :=
  let run := markedTowerRefinedSourceLiteralLevelSource size marks children present cache
  (markedTowerRefinedSourceLiteralNamedExpand (markedTowerRefinedSourceLiteralNamedAccumulator project run.1),run.2)

/-- Every complete named physical target word has its original graph fiber
in the ACTUAL whole emitted dictionary, retaining every independent payload. -/
theorem marked_tower_refined_source_literal_named_table_ENTIRE_typed_graph_fiber
    {A K V : Type} [DecidableEq A] (size marks children : Nat) (present : Bool)
    (guard : marks+children+bitValue present≤size) (project : MarkedTowerRefinedLevelRawKey → A)
    (word : Fin children → Nat×Bool) (wanted : A)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    weightedTableLookup (markedTowerRefinedSourceLiteralNamedTableMiss size marks children present project cache).1
      (wanted,List.ofFn word)=(markedTowerRefinedCanonicalNamedCoefficient size marks children present project word wanted : Int) := by
  let acc := markedTowerRefinedSourceLiteralNamedAccumulator project
    (markedTowerRefinedSourceLiteralLevelSource size marks children present cache).1
  have unique : (acc.map Prod.fst).Nodup := marked_tower_source_table_coalesce_ENTIRE_unique _
  have sorted : ∀ row∈acc,row.1.2.mergeSort markedTowerLevelRawChildLE=row.1.2 :=
    fun row member => (marked_tower_refined_source_literal_named_accumulator_ENTIRE_target_inventory
      size marks children present guard project cache valid row member).1
  change weightedTableLookup (markedTowerRefinedSourceLiteralNamedExpand acc) (wanted,List.ofFn word)=_
  rw [marked_tower_refined_source_literal_named_expand_ENTIRE_lookup acc unique sorted (wanted,List.ofFn word)]
  exact (marked_tower_refined_source_literal_named_accumulator_ENTIRE_divmod size marks children present guard project word wanted cache valid).1

/-- The actual emission loop derives the exact child length at EVERY output
key, including rows whose quotient is zero. -/
theorem marked_tower_refined_source_literal_named_table_ENTIRE_output_length
    {A K V : Type} [DecidableEq A] (size marks children : Nat) (present : Bool)
    (guard : marks+children+bitValue present≤size) (project : MarkedTowerRefinedLevelRawKey → A)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    WeightedTableKeyProperty (fun key : A×List (Nat×Bool) => key.2.length=children)
      (markedTowerRefinedSourceLiteralNamedTableMiss size marks children present project cache).1 := by
  unfold markedTowerRefinedSourceLiteralNamedTableMiss markedTowerRefinedSourceLiteralNamedExpand
  apply weighted_table_coalesce_key_property
  intro entry member
  obtain ⟨row,inside,emitted⟩ := List.mem_flatMap.mp member
  obtain ⟨word,permuted,rfl⟩ := List.mem_map.mp emitted
  have same := (marked_tower_source_word_permutations_ENTIRE_member row.1.2 word).mp permuted
  exact same.length_eq.trans (marked_tower_refined_source_literal_named_accumulator_ENTIRE_target_inventory
    size marks children present guard project cache valid row inside).2

theorem marked_tower_refined_named_word_ENTIRE_ofFn_injective {A : Type} {n : Nat}
    (first second : Fin n → A) (same : List.ofFn first=List.ofFn second) : first=second := by
  funext i
  have positionValue := congrArg (fun xs : List A => xs[i.val]?) same
  simpa only [List.getElem?_ofFn,i.isLt,dite_true,Option.some.injEq] using positionValue

/-- Decode the actual raw tuple after its length has been DERIVED. -/
def markedTowerRefinedRawNamedWordFunction {n : Nat} (word : List (Nat×Bool)) (size : word.length=n) : Fin n → Nat×Bool :=
  fun i => word[i.val]'(by omega)

theorem marked_tower_refined_raw_named_word_ENTIRE_decode {n : Nat} (word : List (Nat×Bool)) (size : word.length=n) :
    List.ofFn (markedTowerRefinedRawNamedWordFunction word size)=word := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using size.symm
  · intro i hi hj
    simp only [markedTowerRefinedRawNamedWordFunction,List.getElem_ofFn]

/-- Original graph count for ANY raw ordered target tuple, including absent
keys, impossible degrees, wrong lengths and arbitrary refined payloads. -/
noncomputable def markedTowerRefinedCanonicalRawNamedCoefficient {A : Type}
    (size marks children : Nat) (present : Bool) (project : MarkedTowerRefinedLevelRawKey → A)
    (word : List (Nat×Bool)) (wanted : A) : Nat :=
  finiteCardinality ⟨subtypeListing
    (levelMarkedFlatGraphListing (levelNumericInputListing size marks children present)
      (levelNumericInputEntry size marks children present) (fun a => LevelNumericInputMark a ∨ LevelNumericInputChild a)
      (levelNumericInputReturn size marks children present))
    (fun graph => List.ofFn (markedTowerRefinedCanonicalNamedTargets size marks children present graph)=word ∧
      project (markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children present)
        LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children present) graph)=wanted)⟩

/-- BOTH raw-tuple/named-function graph-fiber maps retain the complete graph. -/
theorem marked_tower_refined_canonical_raw_named_ENTIRE_typed_coefficient
    {A : Type} (size marks children : Nat) (present : Bool) (project : MarkedTowerRefinedLevelRawKey → A)
    (word : Fin children → Nat×Bool) (wanted : A) :
    markedTowerRefinedCanonicalRawNamedCoefficient size marks children present project (List.ofFn word) wanted=
      markedTowerRefinedCanonicalNamedCoefficient size marks children present project word wanted := by
  let original := levelMarkedFlatGraphListing (levelNumericInputListing size marks children present)
    (levelNumericInputEntry size marks children present) (fun a => LevelNumericInputMark a ∨ LevelNumericInputChild a)
    (levelNumericInputReturn size marks children present)
  let selected := fun graph : LevelCanonicalChildWordGraph size marks children present =>
    List.ofFn (markedTowerRefinedCanonicalNamedTargets size marks children present graph)=List.ofFn word ∧
      project (markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children present)
        LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children present) graph)=wanted
  let labels : LabelIso {graph : LevelCanonicalChildWordGraph size marks children present // selected graph}
      (MarkedTowerRefinedCanonicalNamedFiber size marks children present project word wanted) := {
    forward := fun graph => ⟨graph.val,marked_tower_refined_named_word_ENTIRE_ofFn_injective _ _ graph.property.1,graph.property.2⟩
    backward := fun graph => ⟨graph.val,congrArg List.ofFn graph.property.1,graph.property.2⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  exact cardinality_bijection ⟨subtypeListing original selected⟩
    ⟨markedTowerRefinedCanonicalNamedFiberListing size marks children present project word wanted⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse

/-- A wrong raw target length has no original graph; no finite-prefix test
or default-zero model is used. -/
theorem marked_tower_refined_canonical_raw_named_ENTIRE_wrong_length
    {A : Type} (size marks children : Nat) (present : Bool) (project : MarkedTowerRefinedLevelRawKey → A)
    (word : List (Nat×Bool)) (wrong : word.length≠children) (wanted : A) :
    markedTowerRefinedCanonicalRawNamedCoefficient size marks children present project word wanted=0 := by
  let selected := subtypeListing
    (levelMarkedFlatGraphListing (levelNumericInputListing size marks children present)
      (levelNumericInputEntry size marks children present) (fun a => LevelNumericInputMark a ∨ LevelNumericInputChild a)
      (levelNumericInputReturn size marks children present))
    (fun graph => List.ofFn (markedTowerRefinedCanonicalNamedTargets size marks children present graph)=word ∧
      project (markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children present)
        LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children present) graph)=wanted)
  have empty : selected.elements=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro graph _
    have lengths := congrArg List.length graph.property.1
    rw [List.length_ofFn] at lengths
    exact wrong lengths.symm
  change finiteCardinality ⟨selected⟩=0
  rw [cardinality_from_listing _ selected,empty]
  rfl

/-- Whole source output fibers for EVERY raw tuple, not just a supplied
well-formed named alphabet. Wrong-length keys are derived absent. -/
theorem marked_tower_refined_source_literal_named_table_ENTIRE_raw_graph_fiber
    {A K V : Type} [DecidableEq A] (size marks children : Nat) (present : Bool)
    (guard : marks+children+bitValue present≤size) (project : MarkedTowerRefinedLevelRawKey → A)
    (word : List (Nat×Bool)) (wanted : A)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    weightedTableLookup (markedTowerRefinedSourceLiteralNamedTableMiss size marks children present project cache).1
      (wanted,word)=(markedTowerRefinedCanonicalRawNamedCoefficient size marks children present project word wanted : Int) := by
  by_cases length : word.length=children
  · let typed := markedTowerRefinedRawNamedWordFunction word length
    have decoded : List.ofFn typed=word := marked_tower_refined_raw_named_word_ENTIRE_decode word length
    rw [←decoded,marked_tower_refined_canonical_raw_named_ENTIRE_typed_coefficient]
    exact marked_tower_refined_source_literal_named_table_ENTIRE_typed_graph_fiber size marks children present guard project typed wanted cache valid
  · have absent : (wanted,word)∉((markedTowerRefinedSourceLiteralNamedTableMiss size marks children present project cache).1.map Prod.fst) := by
      intro member
      obtain ⟨entry,inside,same⟩ := List.mem_map.mp member
      have size := marked_tower_refined_source_literal_named_table_ENTIRE_output_length size marks children present guard project cache valid entry inside
      exact length ((congrArg (fun key : A×List (Nat×Bool) => key.2.length) same).symm.trans size)
    rw [marked_tower_source_table_ENTIRE_absent_lookup _ _ absent,
      marked_tower_refined_canonical_raw_named_ENTIRE_wrong_length size marks children present project word length wanted,Int.natCast_zero]

/-- Complete actual ordered emission, every original raw graph fiber, all
assertions and the actual FF/seven-helper source state in one interface. -/
theorem marked_tower_refined_source_literal_named_table_ENTIRE_execution
    {A K V : Type} [DecidableEq A] (size marks children : Nat) (present : Bool)
    (guard : marks+children+bitValue present≤size) (project : MarkedTowerRefinedLevelRawKey → A)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    let run := markedTowerRefinedSourceLiteralNamedTableMiss size marks children present project cache
    (run.1.map Prod.fst).Nodup ∧
      (∀ word wanted,weightedTableLookup run.1 (wanted,word)=
        (markedTowerRefinedCanonicalRawNamedCoefficient size marks children present project word wanted : Int)) ∧
      MarkedTowerRefinedSourceLiteralFFModels run.2.1 ∧
      markedTowerRefinedShapeFFForeignView run.2.1=markedTowerRefinedShapeFFForeignView cache.1 ∧
      markedTowerRefinedSourceLiteralNamedCheckedExpand (markedTowerRefinedSourceLiteralNamedAccumulator project
        (markedTowerRefinedSourceLiteralLevelSource size marks children present cache).1)=.ok run.1 := by
  have run := marked_tower_refined_source_literal_assembly_ENTIRE_level_dictionary size marks children present cache valid
  exact ⟨marked_tower_source_table_coalesce_ENTIRE_unique _,
    fun word wanted => marked_tower_refined_source_literal_named_table_ENTIRE_raw_graph_fiber size marks children present guard project word wanted cache valid,
    run.2.1,run.2.2,marked_tower_refined_source_literal_named_expand_ENTIRE_checked_source size marks children present guard project cache valid⟩

/-- Injective key encoding commutes with the literal first-occurrence
source dictionary update, including zero weights and insertion order. -/
theorem marked_tower_refined_source_key_ENTIRE_insert_transport
    {A B : Type} [DecidableEq A] [DecidableEq B] (mapping : A → B)
    (injective : ∀ a b,mapping a=mapping b → a=b) (added : A×Int) (table : FiniteWeightedTable A) :
    weightedTablePushforward mapping (weightedTableInsert added table)=
      weightedTableInsert (mapping added.1,added.2) (weightedTablePushforward mapping table) := by
  induction table with
  | nil => rfl
  | cons head tail ih =>
    by_cases same : head.1=added.1
    · simp only [weightedTableInsert,weightedTablePushforward,List.map_cons,same,ite_true]
    · have different : mapping head.1≠mapping added.1 := fun equal => same (injective _ _ equal)
      simp only [weightedTableInsert,ite_eq_right same,weightedTablePushforward,List.map_cons,ite_eq_right different]
      exact congrArg (List.cons (mapping head.1,head.2)) ih

theorem marked_tower_refined_source_key_ENTIRE_coalesce_transport
    {A B : Type} [DecidableEq A] [DecidableEq B] (mapping : A → B)
    (injective : ∀ a b,mapping a=mapping b → a=b) (table : FiniteWeightedTable A) :
    weightedTablePushforward mapping (weightedTableCoalesce table)=
      weightedTableCoalesce (weightedTablePushforward mapping table) := by
  induction table with
  | nil => rfl
  | cons head tail ih =>
    change weightedTablePushforward mapping (weightedTableInsert head (weightedTableCoalesce tail))=
      weightedTableInsert (mapping head.1,head.2) (weightedTableCoalesce (weightedTablePushforward mapping tail))
    rw [marked_tower_refined_source_key_ENTIRE_insert_transport mapping injective,ih]

def markedTowerRefinedSourceLiteralMNamedKeyLabels :
    LabelIso ((Nat×List (Nat×Bool))×List (Nat×Bool)) MarkedTowerRefinedMOrbitKey where
  forward := fun key => (key.1.1,key.2,key.1.2)
  backward := fun key => ((key.1,key.2.2),key.2.1)
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

/-- The literal M acc dictionary is exactly the complete payload/target
dictionary under BOTH key coordinates, preserving row order and zeros. -/
theorem marked_tower_refined_source_literal_M_accumulator_ENTIRE_key_transport
    (table : FiniteWeightedTable MarkedTowerRefinedLevelRawKey) :
    weightedTablePushforward markedTowerRefinedSourceLiteralMNamedKeyLabels.forward
      (markedTowerRefinedSourceLiteralNamedAccumulator markedTowerRefinedSourceLiteralMNamedPayload table)=
      markedTowerRefinedSourceLiteralMTableAccumulator table := by
  unfold markedTowerRefinedSourceLiteralNamedAccumulator markedTowerRefinedSourceLiteralMTableAccumulator markedTowerRefinedOrbitAggregate
  rw [marked_tower_refined_source_key_ENTIRE_coalesce_transport _ (fun _ _ same => label_iso_injective markedTowerRefinedSourceLiteralMNamedKeyLabels same)]
  simp only [weightedTablePushforward,List.map_map,Function.comp_def,markedTowerRefinedSourceLiteralMNamedKeyLabels,
    markedTowerRefinedSourceLiteralMNamedPayload,markedTowerRefinedSourceLiteralMTableAccumulatorKey]

/-- Literal _ffd_M_table emission: divide each WHOLE acc coefficient by
its distinct target-order count, then perform every additive output update. -/
noncomputable def markedTowerRefinedSourceLiteralMTableExpand (acc : FiniteWeightedTable MarkedTowerRefinedMOrbitKey) :
    FiniteWeightedTable MarkedTowerRefinedMOrbitKey :=
  weightedTableCoalesce (acc.flatMap (fun row =>
    (markedTowerSourceWordPermutations row.1.2.1).map (fun word =>
      ((row.1.1,word,row.1.2.2),row.2/(markedTowerSourceWordPermutations row.1.2.1).length))))

theorem marked_tower_refined_source_literal_M_expand_ENTIRE_key_transport
    (acc : FiniteWeightedTable ((Nat×List (Nat×Bool))×List (Nat×Bool))) :
    weightedTablePushforward markedTowerRefinedSourceLiteralMNamedKeyLabels.forward
      (markedTowerRefinedSourceLiteralNamedExpand acc)=
      markedTowerRefinedSourceLiteralMTableExpand
        (weightedTablePushforward markedTowerRefinedSourceLiteralMNamedKeyLabels.forward acc) := by
  unfold markedTowerRefinedSourceLiteralNamedExpand markedTowerRefinedSourceLiteralMTableExpand
  rw [marked_tower_refined_source_key_ENTIRE_coalesce_transport _ (fun _ _ same => label_iso_injective markedTowerRefinedSourceLiteralMNamedKeyLabels same)]
  unfold weightedTablePushforward
  rw [List.map_flatMap,List.flatMap_map]
  simp only [List.map_map,Function.comp_def,markedTowerRefinedSourceLiteralMNamedKeyLabels]

/-- Actual ordered M miss executes literal level recursion directly.
The independent M/R orbit LRUs do not participate in this call. -/
noncomputable def markedTowerRefinedSourceLiteralMTableMiss {K V : Type} (m J sig : Nat)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) :
    FiniteWeightedTable MarkedTowerRefinedMOrbitKey×MarkedTowerRefinedSourceLiteralLevelContext K V :=
  let run := markedTowerRefinedSourceLiteralLevelSource m sig J true cache
  (markedTowerRefinedSourceLiteralMTableExpand (markedTowerRefinedSourceLiteralMTableAccumulator run.1),run.2)

/-- Exact SOURCE loop/state correspondence, including the full dictionary
representation, not only equality of summed observations. -/
theorem marked_tower_refined_source_literal_M_table_ENTIRE_key_transport
    {K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) :
    markedTowerRefinedSourceLiteralMTableMiss m J sig cache=
      let run := markedTowerRefinedSourceLiteralNamedTableMiss m sig J true markedTowerRefinedSourceLiteralMNamedPayload cache
      (weightedTablePushforward markedTowerRefinedSourceLiteralMNamedKeyLabels.forward run.1,run.2) := by
  simp only [markedTowerRefinedSourceLiteralMTableMiss,markedTowerRefinedSourceLiteralNamedTableMiss]
  rw [←marked_tower_refined_source_literal_M_accumulator_ENTIRE_key_transport,
    ←marked_tower_refined_source_literal_M_expand_ENTIRE_key_transport]

theorem marked_tower_refined_source_literal_M_table_ENTIRE_key_lookup
    (table : FiniteWeightedTable ((Nat×List (Nat×Bool))×List (Nat×Bool)))
    (q : Nat) (word free : List (Nat×Bool)) :
    weightedTableLookup (weightedTablePushforward markedTowerRefinedSourceLiteralMNamedKeyLabels.forward table) (q,word,free)=
      weightedTableLookup table ((q,free),word) := by
  unfold weightedTableLookup
  rw [weighted_table_pushforward_observation]
  apply weighted_table_observation_congr
  rintro ⟨⟨hard,own⟩,targets⟩
  simp only [markedTowerRefinedSourceLiteralMNamedKeyLabels,Prod.mk.injEq,and_left_comm,and_comm]

/-- Every raw ordered refined M key has its ENTIRE original graph count,
with full q/free data and no target-length or degree support premise. -/
theorem marked_tower_refined_source_literal_M_table_ENTIRE_raw_graph_fiber
    {K V : Type} (m J sig : Nat) (guard : sig+J+1≤m)
    (q : Nat) (word free : List (Nat×Bool))
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    weightedTableLookup (markedTowerRefinedSourceLiteralMTableMiss m J sig cache).1 (q,word,free)=
      (markedTowerRefinedCanonicalRawNamedCoefficient m sig J true markedTowerRefinedSourceLiteralMNamedPayload word (q,free) : Int) := by
  rw [marked_tower_refined_source_literal_M_table_ENTIRE_key_transport]
  exact (marked_tower_refined_source_literal_M_table_ENTIRE_key_lookup _ q word free).trans
    (marked_tower_refined_source_literal_named_table_ENTIRE_raw_graph_fiber m sig J true guard
      markedTowerRefinedSourceLiteralMNamedPayload word (q,free) cache valid)

/-- Impossible numeric M profiles execute their literal source cache path
and return the empty table; no clamped physical profile is counted. -/
theorem marked_tower_refined_source_literal_M_table_ENTIRE_invalid_empty
    {K V : Type} (m J sig : Nat) (invalid : ¬sig+J+1≤m)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    (markedTowerRefinedSourceLiteralMTableMiss m J sig cache).1=[] := by
  have run := marked_tower_refined_source_literal_assembly_ENTIRE_level_dictionary m sig J true cache valid
  have lengths := run.1.length_eq
  rw [marked_tower_refined_pruned_cold_value_ENTIRE_invalid m sig J true invalid,List.length_nil] at lengths
  have empty := List.length_eq_zero_iff.mp lengths
  simp only [markedTowerRefinedSourceLiteralMTableMiss,empty,markedTowerRefinedSourceLiteralMTableAccumulator,
    markedTowerRefinedOrbitAggregate,weightedTablePushforward,List.map_nil,weightedTableCoalesce,
    markedTowerRefinedSourceLiteralMTableExpand,List.flatMap_nil]

/-- Full actual M table execution for ALL numeric inputs and ALL raw keys:
whole graph fibers, literal invalid-profile behavior and complete source state. -/
theorem marked_tower_refined_source_literal_M_table_ENTIRE_execution
    {K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralLevelContext K V)
    (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    let run := markedTowerRefinedSourceLiteralMTableMiss m J sig cache
    (run.1.map Prod.fst).Nodup ∧
      (∀ q word free,weightedTableLookup run.1 (q,word,free)=
        if sig+J+1≤m then (markedTowerRefinedCanonicalRawNamedCoefficient m sig J true
          markedTowerRefinedSourceLiteralMNamedPayload word (q,free) : Int) else 0) ∧
      MarkedTowerRefinedSourceLiteralFFModels run.2.1 ∧
      markedTowerRefinedShapeFFForeignView run.2.1=markedTowerRefinedShapeFFForeignView cache.1 := by
  have run := marked_tower_refined_source_literal_assembly_ENTIRE_level_dictionary m sig J true cache valid
  refine ⟨marked_tower_source_table_coalesce_ENTIRE_unique _,?_,run.2⟩
  intro q word free
  by_cases guard : sig+J+1≤m
  · rw [ite_eq_left guard]
    exact marked_tower_refined_source_literal_M_table_ENTIRE_raw_graph_fiber m J sig guard q word free cache valid
  · rw [ite_eq_right guard,marked_tower_refined_source_literal_M_table_ENTIRE_invalid_empty m J sig guard cache valid]
    rfl

/-- Every ACTUAL M acc row passes its distinct-target divisor assertion.
The statement covers all numeric inputs, including literal empty profiles. -/
theorem marked_tower_refined_source_literal_M_table_ENTIRE_acc_row_remainders
    {K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralLevelContext K V)
    (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    ∀ row∈markedTowerRefinedSourceLiteralMTableAccumulator
      (markedTowerRefinedSourceLiteralLevelSource m sig J true cache).1,
      row.2%((markedTowerSourceWordPermutations row.1.2.1).length : Int)=0 := by
  by_cases guard : sig+J+1≤m
  · intro row member
    rw [←marked_tower_refined_source_literal_M_accumulator_ENTIRE_key_transport] at member
    obtain ⟨original,inside,rfl⟩ := List.mem_map.mp member
    exact marked_tower_refined_source_literal_named_accumulator_ENTIRE_row_remainders m sig J true guard
      markedTowerRefinedSourceLiteralMNamedPayload cache valid original inside
  · have run := marked_tower_refined_source_literal_assembly_ENTIRE_level_dictionary m sig J true cache valid
    have lengths := run.1.length_eq
    rw [marked_tower_refined_pruned_cold_value_ENTIRE_invalid m sig J true guard,List.length_nil] at lengths
    have empty := List.length_eq_zero_iff.mp lengths
    simp only [empty,markedTowerRefinedSourceLiteralMTableAccumulator,markedTowerRefinedOrbitAggregate,
      weightedTablePushforward,List.map_nil,weightedTableCoalesce]
    intro row member
    cases member

/-- The concrete source M assertion loop emits literal (q,tgs,fm) keys
with the exact whole-row quotient and complete permutation set. -/
noncomputable def markedTowerRefinedSourceLiteralMTableCheckedRows :
    FiniteWeightedTable MarkedTowerRefinedMOrbitKey →
      Except (MarkedTowerRefinedMOrbitKey×Int) (FiniteWeightedTable MarkedTowerRefinedMOrbitKey)
  | [] => .ok []
  | row::rows =>
    let divisor : Int := (markedTowerSourceWordPermutations row.1.2.1).length
    if row.2%divisor=0 then
      match markedTowerRefinedSourceLiteralMTableCheckedRows rows with
      | .error bad => .error bad
      | .ok rest => .ok (((markedTowerSourceWordPermutations row.1.2.1).map
        (fun word => ((row.1.1,word,row.1.2.2),row.2/divisor)))++rest)
    else .error row

noncomputable def markedTowerRefinedSourceLiteralMTableCheckedExpand
    (acc : FiniteWeightedTable MarkedTowerRefinedMOrbitKey) :
    Except (MarkedTowerRefinedMOrbitKey×Int) (FiniteWeightedTable MarkedTowerRefinedMOrbitKey) :=
  match markedTowerRefinedSourceLiteralMTableCheckedRows acc with
  | .error bad => .error bad
  | .ok table => .ok (weightedTableCoalesce table)

theorem marked_tower_refined_source_literal_M_table_checked_rows_ENTIRE_success
    (acc : FiniteWeightedTable MarkedTowerRefinedMOrbitKey)
    (exactRows : ∀ row∈acc,row.2%((markedTowerSourceWordPermutations row.1.2.1).length : Int)=0) :
    markedTowerRefinedSourceLiteralMTableCheckedRows acc=.ok (acc.flatMap (fun row =>
      (markedTowerSourceWordPermutations row.1.2.1).map (fun word =>
        ((row.1.1,word,row.1.2.2),row.2/(markedTowerSourceWordPermutations row.1.2.1).length)))) := by
  induction acc with
  | nil => rfl
  | cons row rows ih =>
    have head := exactRows row List.mem_cons_self
    have tail := ih (fun entry inside => exactRows entry (List.mem_cons_of_mem _ inside))
    simp only [markedTowerRefinedSourceLiteralMTableCheckedRows,head,ite_true,tail,List.flatMap_cons]

/-- End-to-end ACTUAL M miss: complete named graph fibers at every raw key,
literal assertion-loop success and preserved FF/seven-helper execution state. -/
theorem marked_tower_refined_source_literal_M_table_ENTIRE_checked_execution
    {K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralLevelContext K V)
    (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    let run := markedTowerRefinedSourceLiteralMTableMiss m J sig cache
    (run.1.map Prod.fst).Nodup ∧
      (∀ q word free,weightedTableLookup run.1 (q,word,free)=
        if sig+J+1≤m then (markedTowerRefinedCanonicalRawNamedCoefficient m sig J true
          markedTowerRefinedSourceLiteralMNamedPayload word (q,free) : Int) else 0) ∧
      MarkedTowerRefinedSourceLiteralFFModels run.2.1 ∧
      markedTowerRefinedShapeFFForeignView run.2.1=markedTowerRefinedShapeFFForeignView cache.1 ∧
      markedTowerRefinedSourceLiteralMTableCheckedExpand
        (markedTowerRefinedSourceLiteralMTableAccumulator (markedTowerRefinedSourceLiteralLevelSource m sig J true cache).1)=.ok run.1 := by
  have run := marked_tower_refined_source_literal_M_table_ENTIRE_execution m J sig cache valid
  refine ⟨run.1,run.2.1,run.2.2.1,run.2.2.2,?_⟩
  simp only [markedTowerRefinedSourceLiteralMTableCheckedExpand,markedTowerRefinedSourceLiteralMTableMiss,
    marked_tower_refined_source_literal_M_table_checked_rows_ENTIRE_success _
      (marked_tower_refined_source_literal_M_table_ENTIRE_acc_row_remainders m J sig cache valid),
    markedTowerRefinedSourceLiteralMTableExpand]

end ReducibleFlow.Formal

-- FR628: positive original named-M stock, exact native/source dictionary, independent ordered-M LRU and complete inherited caller/foreign-state contracts.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Original ordered refined M coordinate, read on the actual graph. -/
noncomputable def markedTowerOriginalRefinedMNamedKey (m J sig : Nat)
    (graph : LevelCanonicalChildWordGraph m sig J true) : MarkedTowerRefinedMOrbitKey :=
  let payload := markedTowerRefinedSourceLiteralMNamedPayload
    (markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing m sig J true)
      LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn m sig J true) graph)
  (payload.1,List.ofFn (markedTowerRefinedCanonicalNamedTargets m sig J true graph),payload.2)

/-- Independent native ordered-M stock: every ORIGINAL graph once, with
unit weight, grouped by its physical named target word and full payload. -/
noncomputable def markedTowerRefinedOriginalMNamedStock (m J sig : Nat) : FiniteWeightedTable MarkedTowerRefinedMOrbitKey :=
  if sig+J+1≤m then
    weightedTableCoalesce ((levelMarkedFlatGraphListing (levelNumericInputListing m sig J true)
      (levelNumericInputEntry m sig J true) (fun a => LevelNumericInputMark a ∨ LevelNumericInputChild a)
      (levelNumericInputReturn m sig J true)).elements.map (fun graph => (markedTowerOriginalRefinedMNamedKey m J sig graph,1)))
  else []

theorem marked_tower_refined_original_M_named_stock_ENTIRE_unique (m J sig : Nat) :
    ((markedTowerRefinedOriginalMNamedStock m J sig).map Prod.fst).Nodup := by
  unfold markedTowerRefinedOriginalMNamedStock
  split
  · exact marked_tower_source_table_coalesce_ENTIRE_unique _
  · exact List.nodup_nil

theorem marked_tower_refined_original_M_named_stock_ENTIRE_positive (m J sig : Nat) :
    ∀ row∈markedTowerRefinedOriginalMNamedStock m J sig,0<row.2 := by
  unfold markedTowerRefinedOriginalMNamedStock
  split
  · apply marked_tower_source_table_coalesce_ENTIRE_positive
    intro row member
    obtain ⟨graph,_,rfl⟩ := List.mem_map.mp member
    exact Int.zero_lt_one
  · intro row member;cases member

/-- Complete key coordinates for the independent graph stock. -/
theorem marked_tower_refined_M_named_key_ENTIRE_selection
    (payload : Nat×List (Nat×Bool)) (targets word free : List (Nat×Bool)) (q : Nat) :
    (payload.1,targets,payload.2)=(q,word,free) ↔ targets=word ∧ payload=(q,free) := by
  rcases payload with ⟨hard,own⟩
  simp only [Prod.mk.injEq,and_left_comm]

/-- Generic original-graph stock lookup, with no evaluator reduction in
its indicator/count argument. -/
theorem marked_tower_refined_M_named_unit_stock_ENTIRE_lookup
    {G : Type} (listing : FiniteListing G) (payload : G → Nat×List (Nat×Bool))
    (targets : G → List (Nat×Bool)) (q : Nat) (word free : List (Nat×Bool)) :
    weightedTableLookup (weightedTableCoalesce (listing.elements.map
      (fun graph => (( (payload graph).1,targets graph,(payload graph).2),1)))) (q,word,free)=
      (finiteCardinality ⟨subtypeListing listing (fun graph => targets graph=word ∧ payload graph=(q,free))⟩ : Int) := by
  rw [weightedTableLookup,weighted_table_coalesce_observation]
  simp only [weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul]
  have point : ∀ graph : G,
      (if ((payload graph).1,targets graph,(payload graph).2)=(q,word,free) then (1:Int) else 0)=
        (if targets graph=word ∧ payload graph=(q,free) then (1:Int) else 0) := by
    intro graph
    have same := marked_tower_refined_M_named_key_ENTIRE_selection (payload graph) (targets graph) word free q
    by_cases selected : targets graph=word ∧ payload graph=(q,free)
    · rw [ite_eq_left (same.mpr selected),ite_eq_left selected]
    · rw [ite_eq_right (fun h => selected (same.mp h)),ite_eq_right selected]
  exact (congrArg List.sum (List.map_congr_left (l:=listing.elements) (fun graph _ => point graph))).trans
    (finite_listing_indicator_count_integer listing (fun graph => targets graph=word ∧ payload graph=(q,free)))

/-- Every key of the independent graph stock has its full raw named fiber. -/
theorem marked_tower_refined_original_M_named_stock_ENTIRE_lookup
    (m J sig q : Nat) (word free : List (Nat×Bool)) :
    weightedTableLookup (markedTowerRefinedOriginalMNamedStock m J sig) (q,word,free)=
      if sig+J+1≤m then (markedTowerRefinedCanonicalRawNamedCoefficient m sig J true
        markedTowerRefinedSourceLiteralMNamedPayload word (q,free) : Int) else 0 := by
  by_cases guard : sig+J+1≤m
  · simp only [markedTowerRefinedOriginalMNamedStock,ite_eq_left guard]
    exact marked_tower_refined_M_named_unit_stock_ENTIRE_lookup
      (levelMarkedFlatGraphListing (levelNumericInputListing m sig J true) (levelNumericInputEntry m sig J true)
        (fun a => LevelNumericInputMark a ∨ LevelNumericInputChild a) (levelNumericInputReturn m sig J true))
      (fun graph => markedTowerRefinedSourceLiteralMNamedPayload (markedTowerOriginalRefinedLevelRawKey
        (levelNumericInputListing m sig J true) LevelNumericInputMark LevelNumericInputChild
        (levelNumericInputReturn m sig J true) graph))
      (fun graph => List.ofFn (markedTowerRefinedCanonicalNamedTargets m sig J true graph)) q word free
  · simp only [markedTowerRefinedOriginalMNamedStock,ite_eq_right guard,weightedTableLookup,weightedTableObservation,List.map_nil,List.sum_nil]

/-- Literal acc rows are positive because every source level row is positive. -/
theorem marked_tower_refined_source_literal_M_accumulator_ENTIRE_positive
    {K V : Type} (m J sig : Nat) (guard : sig+J+1≤m)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    ∀ row∈markedTowerRefinedSourceLiteralMTableAccumulator (markedTowerRefinedSourceLiteralLevelSource m sig J true cache).1,0<row.2 := by
  have source := marked_tower_refined_source_literal_assembly_ENTIRE_level_dictionary m sig J true cache valid
  have cold := marked_tower_refined_pruned_cold_value_ENTIRE_dictionary m sig J true guard
  unfold markedTowerRefinedSourceLiteralMTableAccumulator markedTowerRefinedOrbitAggregate
  apply marked_tower_source_table_coalesce_ENTIRE_positive
  intro row member
  obtain ⟨entry,inside,rfl⟩ := List.mem_map.mp member
  exact cold.1 entry (source.1.mem_iff.mp inside)

/-- Every actual emitted M quotient is positive: positivity and exact
whole-row division are proved BEFORE interpreting a warm cache as native. -/
theorem marked_tower_refined_source_literal_M_table_ENTIRE_positive
    {K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralLevelContext K V)
    (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    ∀ row∈(markedTowerRefinedSourceLiteralMTableMiss m J sig cache).1,0<row.2 := by
  by_cases guard : sig+J+1≤m
  · unfold markedTowerRefinedSourceLiteralMTableMiss markedTowerRefinedSourceLiteralMTableExpand
    apply marked_tower_source_table_coalesce_ENTIRE_positive
    intro row member
    obtain ⟨acc,inside,emitted⟩ := List.mem_flatMap.mp member
    obtain ⟨word,_,rfl⟩ := List.mem_map.mp emitted
    have positive := marked_tower_refined_source_literal_M_accumulator_ENTIRE_positive m J sig guard cache valid acc inside
    have exactRow := marked_tower_refined_source_literal_M_table_ENTIRE_acc_row_remainders m J sig cache valid acc inside
    exact Int.ediv_pos_of_pos_of_dvd positive (Int.natCast_nonneg _) (Int.dvd_of_emod_eq_zero exactRow)
  · rw [marked_tower_refined_source_literal_M_table_ENTIRE_invalid_empty m J sig guard cache valid]
    intro row member;cases member

/-- Complete native/source representation equality includes every original
named graph key and full weight, not merely aggregate numerical values. -/
theorem marked_tower_refined_source_literal_M_table_ENTIRE_native_permutation
    {K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralLevelContext K V)
    (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    (markedTowerRefinedSourceLiteralMTableMiss m J sig cache).1.Perm (markedTowerRefinedOriginalMNamedStock m J sig) := by
  have source := marked_tower_refined_source_literal_M_table_ENTIRE_execution m J sig cache valid
  apply marked_tower_refined_table_ENTIRE_normalized_permutation _ _ source.1
    (marked_tower_refined_original_M_named_stock_ENTIRE_unique m J sig)
  · intro row member
    exact Int.ne_of_gt (marked_tower_refined_source_literal_M_table_ENTIRE_positive m J sig cache valid row member)
  · intro row member
    exact Int.ne_of_gt (marked_tower_refined_original_M_named_stock_ENTIRE_positive m J sig row member)
  · rintro ⟨q,word,free⟩
    exact (source.2.1 q word free).trans (marked_tower_refined_original_M_named_stock_ENTIRE_lookup m J sig q word free).symm

/-- The ordered M cache is modeled by the COMPLETE independent graph stock. -/
def MarkedTowerRefinedSourceLiteralOrderedMTableCorrect (key : MarkedTowerRefinedOrbitQueryKey)
    (table : FiniteWeightedTable MarkedTowerRefinedMOrbitKey) : Prop :=
  table.Perm (markedTowerRefinedOriginalMNamedStock key.1 key.2.1 key.2.2)

/-- Ordered M and ordered R are independent LRUs, separate from BOTH orbit
arrays in the inherited caller. M execution retains the entire R stock. -/
structure MarkedTowerRefinedSourceLiteralOrderedMRStock where
  mTables : List (MarkedTowerRefinedOrbitQueryKey×FiniteWeightedTable MarkedTowerRefinedMOrbitKey)
  rTables : List (MarkedTowerRefinedOrbitQueryKey×FiniteWeightedTable MarkedTowerRefinedROrbitKey)

structure MarkedTowerRefinedSourceLiteralOrderedCallerContext (F G K V : Type) where
  caller : MarkedTowerRefinedSourceLiteralCallerContext F G K V
  ordered : MarkedTowerRefinedSourceLiteralOrderedMRStock

/-- This is the M contract. Ordered-R correctness is a separate required
interface; its actual rows are retained without assuming them empty. -/
def MarkedTowerRefinedSourceLiteralOrderedMCallerModels {F G K V : Type}
    (cache : MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V) : Prop :=
  MarkedTowerRefinedSourceLiteralCallerModels cache.caller ∧
    MarkedTowerSourceMemoModels MarkedTowerRefinedSourceLiteralOrderedMTableCorrect cache.ordered.mTables

noncomputable def markedTowerRefinedSourceLiteralOrderedCallerCold (F G K V : Type) :
    MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V :=
  ⟨markedTowerRefinedSourceLiteralCallerCold F G K V,⟨[],[]⟩⟩

theorem marked_tower_refined_source_literal_ordered_M_ENTIRE_cold_models (F G K V : Type) :
    MarkedTowerRefinedSourceLiteralOrderedMCallerModels (markedTowerRefinedSourceLiteralOrderedCallerCold F G K V) :=
  ⟨marked_tower_refined_source_literal_caller_ENTIRE_cold_models F G K V,
    marked_tower_source_memo_ENTIRE_empty MarkedTowerRefinedSourceLiteralOrderedMTableCorrect⟩

/-- Actual ordered-M miss, lifted into the SAME caller. Only its literal
FF cache and seven global helpers are replaced by their actual returned state. -/
noncomputable def markedTowerRefinedSourceLiteralOrderedMCallerMiss {F G K V : Type}
    (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    FiniteWeightedTable MarkedTowerRefinedMOrbitKey×MarkedTowerRefinedSourceLiteralCallerContext F G K V :=
  let run := markedTowerRefinedSourceLiteralMTableMiss m J sig (cache.orbits.ff,cache.helpers)
  (run.1,{cache with orbits:={cache.orbits with ff:=run.2.1},helpers:=run.2.2})

/-- Full original M graph stock and FULL inherited caller models survive
actual level recursion, including signed FF boundaries and independent R0. -/
theorem marked_tower_refined_source_literal_ordered_M_ENTIRE_caller_miss
    {F G K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    let run := markedTowerRefinedSourceLiteralOrderedMCallerMiss m J sig cache
    MarkedTowerRefinedSourceLiteralOrderedMTableCorrect (m,J,sig) run.1 ∧
      MarkedTowerRefinedSourceLiteralCallerModels run.2 := by
  let run := markedTowerRefinedSourceLiteralMTableMiss m J sig (cache.orbits.ff,cache.helpers)
  have orbits := valid.2
  have source := marked_tower_refined_source_literal_M_table_ENTIRE_execution m J sig (cache.orbits.ff,cache.helpers) orbits.2.2.1
  have native := marked_tower_refined_source_literal_M_table_ENTIRE_native_permutation m J sig (cache.orbits.ff,cache.helpers) orbits.2.2.1
  have signed := marked_tower_refined_source_literal_orbit_ENTIRE_signed_FF_retention cache.orbits.ff run.2.1
    orbits.2.2 source.2.2.1 source.2.2.2
  have next : MarkedTowerRefinedSourceLiteralOrbitModels {cache.orbits with ff:=run.2.1} :=
    ⟨orbits.1,orbits.2.1,signed⟩
  refine ⟨native,⟨?_,next⟩⟩
  exact ⟨⟨marked_tower_refined_source_literal_orbit_ENTIRE_positive_core_models _ next,
    valid.1.runtime.lift,valid.1.runtime.w,valid.1.runtime.options,valid.1.runtime.children⟩,
    valid.1.closed,valid.1.disk,next.2.2.1.1.2⟩

noncomputable def markedTowerRefinedSourceLiteralOrderedMQuery {F G K V : Type}
    (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V) :
    FiniteWeightedTable MarkedTowerRefinedMOrbitKey×MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V :=
  match markedTowerSourceMemoFind (m,J,sig) cache.ordered.mTables with
  | some table => (table,cache)
  | none =>
    let run := markedTowerRefinedSourceLiteralOrderedMCallerMiss m J sig cache.caller
    (run.1,{caller:=run.2,ordered:={cache.ordered with mTables:=markedTowerSourceMemoStore (m,J,sig) run.1 cache.ordered.mTables}})

/-- ENTIRE actual independent M LRU query: correct original named stock and
all inherited FF/TT/seven-helper models, for every numeric order/profile. -/
theorem marked_tower_refined_source_literal_ordered_M_ENTIRE_execution
    {F G K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralOrderedMCallerModels cache) :
    let run := markedTowerRefinedSourceLiteralOrderedMQuery m J sig cache
    MarkedTowerRefinedSourceLiteralOrderedMTableCorrect (m,J,sig) run.1 ∧
      MarkedTowerRefinedSourceLiteralOrderedMCallerModels run.2 := by
  cases found : markedTowerSourceMemoFind (m,J,sig) cache.ordered.mTables with
  | some table =>
    have hit := marked_tower_source_memo_ENTIRE_find MarkedTowerRefinedSourceLiteralOrderedMTableCorrect
      (m,J,sig) cache.ordered.mTables valid.2 table found
    simp only [markedTowerRefinedSourceLiteralOrderedMQuery,found]
    exact ⟨hit,valid⟩
  | none =>
    have run := marked_tower_refined_source_literal_ordered_M_ENTIRE_caller_miss m J sig cache.caller valid.1
    simp only [markedTowerRefinedSourceLiteralOrderedMQuery,found]
    exact ⟨run.1,run.2,marked_tower_source_memo_ENTIRE_store MarkedTowerRefinedSourceLiteralOrderedMTableCorrect
      (m,J,sig) _ _ valid.2 run.1⟩

/-- The actual M LRU never aliases any R table or either orbit population,
and it preserves every unrelated inherited mathematical cache literally. -/
theorem marked_tower_refined_source_literal_ordered_M_ENTIRE_independent_state
    {F G K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V) :
    let run := (markedTowerRefinedSourceLiteralOrderedMQuery m J sig cache).2
    run.ordered.rTables=cache.ordered.rTables ∧ run.caller.tt=cache.caller.tt ∧
      run.caller.orbits.dM=cache.caller.orbits.dM ∧ run.caller.orbits.dR=cache.caller.orbits.dR ∧
      run.caller.lift=cache.caller.lift ∧ run.caller.options=cache.caller.options ∧ run.caller.children=cache.caller.children := by
  unfold markedTowerRefinedSourceLiteralOrderedMQuery
  cases markedTowerSourceMemoFind (m,J,sig) cache.ordered.mTables <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A real independent ordered-M hit skips ALL literal level recursion,
FF writes, global helpers, opposite LRUs and inherited caller operations. -/
theorem marked_tower_refined_source_literal_ordered_M_ENTIRE_hit
    {F G K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V)
    (table : FiniteWeightedTable MarkedTowerRefinedMOrbitKey)
    (hit : markedTowerSourceMemoFind (m,J,sig) cache.ordered.mTables=some table) :
    markedTowerRefinedSourceLiteralOrderedMQuery m J sig cache=(table,cache) := by
  simp only [markedTowerRefinedSourceLiteralOrderedMQuery,hit]

theorem marked_tower_refined_source_literal_ordered_M_ENTIRE_stored
    {F G K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V) :
    let run := markedTowerRefinedSourceLiteralOrderedMQuery m J sig cache
    markedTowerSourceMemoFind (m,J,sig) run.2.ordered.mTables=some run.1 := by
  cases found : markedTowerSourceMemoFind (m,J,sig) cache.ordered.mTables with
  | some table => simp only [markedTowerRefinedSourceLiteralOrderedMQuery,found]
  | none =>
    simp only [markedTowerRefinedSourceLiteralOrderedMQuery,found]
    exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_refined_source_literal_ordered_M_ENTIRE_repeat
    {F G K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V) :
    let run := markedTowerRefinedSourceLiteralOrderedMQuery m J sig cache
    markedTowerRefinedSourceLiteralOrderedMQuery m J sig run.2=(run.1,run.2) :=
  marked_tower_refined_source_literal_ordered_M_ENTIRE_hit m J sig _ _
    (marked_tower_refined_source_literal_ordered_M_ENTIRE_stored m J sig cache)

/-- Warm/cold independent ordered-M caches count EVERY original raw named
fiber, including impossible keys, with the actual entire caller invariant. -/
theorem marked_tower_refined_source_literal_ordered_M_ENTIRE_raw_graph_fiber
    {F G K V : Type} (m J sig q : Nat) (word free : List (Nat×Bool))
    (cache : MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralOrderedMCallerModels cache) :
    weightedTableLookup (markedTowerRefinedSourceLiteralOrderedMQuery m J sig cache).1 (q,word,free)=
      if sig+J+1≤m then (markedTowerRefinedCanonicalRawNamedCoefficient m sig J true
        markedTowerRefinedSourceLiteralMNamedPayload word (q,free) : Int) else 0 := by
  have run := marked_tower_refined_source_literal_ordered_M_ENTIRE_execution m J sig cache valid
  have same := marked_tower_source_table_ENTIRE_permutation_observation
    (markedTowerRefinedSourceLiteralOrderedMQuery m J sig cache).1 (markedTowerRefinedOriginalMNamedStock m J sig)
    run.1 (fun key => if key=(q,word,free) then 1 else 0)
  exact same.trans (marked_tower_refined_original_M_named_stock_ENTIRE_lookup m J sig q word free)

/-- Every actual foreign FF row, including signed negative-boundary keys
and independent flags, is retained by the ordered M query. -/
theorem marked_tower_refined_source_literal_ordered_M_ENTIRE_FF_foreign_retention
    {F G K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralOrderedMCallerModels cache) :
    markedTowerRefinedShapeFFForeignView (markedTowerRefinedSourceLiteralOrderedMQuery m J sig cache).2.caller.orbits.ff=
      markedTowerRefinedShapeFFForeignView cache.caller.orbits.ff := by
  cases found : markedTowerSourceMemoFind (m,J,sig) cache.ordered.mTables with
  | some table => simp only [markedTowerRefinedSourceLiteralOrderedMQuery,found]
  | none =>
    have run := marked_tower_refined_source_literal_M_table_ENTIRE_execution m J sig
      (cache.caller.orbits.ff,cache.caller.helpers) valid.1.2.2.2.1
    simpa only [markedTowerRefinedSourceLiteralOrderedMQuery,found,markedTowerRefinedSourceLiteralOrderedMCallerMiss] using run.2.2.2

/-- All signed consumers of the native ordered-M graph stock count every
ORIGINAL graph exactly once, retaining the entire named key. -/
theorem marked_tower_refined_original_M_named_stock_ENTIRE_physical_consumer
    (m J sig : Nat) (consume : MarkedTowerRefinedMOrbitKey → Int) :
    weightedTableObservation (markedTowerRefinedOriginalMNamedStock m J sig) consume=
      if sig+J+1≤m then
        ((levelMarkedFlatGraphListing (levelNumericInputListing m sig J true)
          (levelNumericInputEntry m sig J true) (fun a => LevelNumericInputMark a ∨ LevelNumericInputChild a)
          (levelNumericInputReturn m sig J true)).elements.map
            (fun graph => consume (markedTowerOriginalRefinedMNamedKey m J sig graph))).sum else 0 := by
  unfold markedTowerRefinedOriginalMNamedStock
  split
  · rw [weighted_table_coalesce_observation]
    simp only [weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul]
  · rfl

/-- END-TO-END actual independent ordered-M cache and inherited caller:
EVERY original graph/full named consumer, exact stored result and cache models. -/
theorem marked_tower_refined_source_literal_ordered_M_ENTIRE_physical_consumer
    {F G K V : Type} (m J sig : Nat) (consume : MarkedTowerRefinedMOrbitKey → Int)
    (cache : MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralOrderedMCallerModels cache) :
    let run := markedTowerRefinedSourceLiteralOrderedMQuery m J sig cache
    weightedTableObservation run.1 consume=
      (if sig+J+1≤m then
        ((levelMarkedFlatGraphListing (levelNumericInputListing m sig J true)
          (levelNumericInputEntry m sig J true) (fun a => LevelNumericInputMark a ∨ LevelNumericInputChild a)
          (levelNumericInputReturn m sig J true)).elements.map
            (fun graph => consume (markedTowerOriginalRefinedMNamedKey m J sig graph))).sum else 0) ∧
      MarkedTowerRefinedSourceLiteralOrderedMCallerModels run.2 ∧
      markedTowerSourceMemoFind (m,J,sig) run.2.ordered.mTables=some run.1 := by
  have run := marked_tower_refined_source_literal_ordered_M_ENTIRE_execution m J sig cache valid
  exact ⟨(marked_tower_source_table_ENTIRE_permutation_observation _ _ run.1 consume).trans
    (marked_tower_refined_original_M_named_stock_ENTIRE_physical_consumer m J sig consume),run.2,
    marked_tower_refined_source_literal_ordered_M_ENTIRE_stored m J sig cache⟩

/-- The actual cold source state derives the complete cache invariant and
all original graph consumers at every order, with no supplied cache oracle. -/
theorem marked_tower_refined_source_literal_ordered_M_ENTIRE_cold_physical_consumer
    (F G K V : Type) (m J sig : Nat) (consume : MarkedTowerRefinedMOrbitKey → Int) :
    let run := markedTowerRefinedSourceLiteralOrderedMQuery m J sig
      (markedTowerRefinedSourceLiteralOrderedCallerCold F G K V)
    weightedTableObservation run.1 consume=
      (if sig+J+1≤m then
        ((levelMarkedFlatGraphListing (levelNumericInputListing m sig J true)
          (levelNumericInputEntry m sig J true) (fun a => LevelNumericInputMark a ∨ LevelNumericInputChild a)
          (levelNumericInputReturn m sig J true)).elements.map
            (fun graph => consume (markedTowerOriginalRefinedMNamedKey m J sig graph))).sum else 0) ∧
      MarkedTowerRefinedSourceLiteralOrderedMCallerModels run.2 ∧
      markedTowerSourceMemoFind (m,J,sig) run.2.ordered.mTables=some run.1 :=
  marked_tower_refined_source_literal_ordered_M_ENTIRE_physical_consumer m J sig consume _
    (marked_tower_refined_source_literal_ordered_M_ENTIRE_cold_models F G K V)

end ReducibleFlow.Formal


/-! FR629: actual scalar ordered R source, signed boundary and strict joint ordered caller. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual root payload retains the entire own-free scalar degree word. -/
def markedTowerRefinedSourceLiteralRNamedPayload (key : MarkedTowerRefinedLevelRawKey) : List Nat :=
  key.2.2.2.2.map Prod.fst

/-- Scalar root dictionary coordinates lift injectively to paired targets.
The inverse is used only on this image. -/
def markedTowerRefinedSourceLiteralRKeyLift (key : MarkedTowerRefinedROrbitKey) : List Nat×List (Nat×Bool) :=
  (key.2,key.1.map (fun degree => (degree,false)))

theorem marked_tower_refined_source_literal_R_key_ENTIRE_lift_injective
    (a b : MarkedTowerRefinedROrbitKey)
    (same : markedTowerRefinedSourceLiteralRKeyLift a=markedTowerRefinedSourceLiteralRKeyLift b) : a=b := by
  have targets := congrArg (fun key : List Nat×List (Nat×Bool) => key.2.map Prod.fst) same
  have payload := congrArg Prod.fst same
  simp only [markedTowerRefinedSourceLiteralRKeyLift,List.map_map,Function.comp_def] at targets payload
  change a.1.map id=b.1.map id at targets
  exact Prod.ext (by simpa only [List.map_id] using targets) payload

/-- Literal root acc performs the scalar projection and target sort BEFORE
its own distinct-permutation division. -/
noncomputable def markedTowerRefinedSourceLiteralRTableAccumulator
    (table : FiniteWeightedTable MarkedTowerRefinedLevelRawKey) : FiniteWeightedTable MarkedTowerRefinedROrbitKey :=
  markedTowerRefinedOrbitAggregate markedTowerRefinedROrbitKey table

def markedTowerRefinedSourceLiteralRSortedKey (key : MarkedTowerRefinedROrbitKey) : MarkedTowerRefinedROrbitKey :=
  (sortedMassList key.1,key.2)

noncomputable def markedTowerRefinedSourceLiteralRTableExpand (acc : FiniteWeightedTable MarkedTowerRefinedROrbitKey) :
    FiniteWeightedTable MarkedTowerRefinedROrbitKey :=
  weightedTableCoalesce (acc.flatMap (fun row =>
    (markedTowerSourceWordPermutations row.1.1).map (fun word =>
      ((word,row.1.2),row.2/(markedTowerSourceWordPermutations row.1.1).length))))

theorem marked_tower_refined_source_literal_R_expand_ENTIRE_lookup
    (acc : FiniteWeightedTable MarkedTowerRefinedROrbitKey)
    (unique : (acc.map Prod.fst).Nodup)
    (sorted : ∀ row ∈ acc,row.1.1.mergeSort (fun a b : Nat => decide (a≤b))=row.1.1)
    (wanted : MarkedTowerRefinedROrbitKey) :
    weightedTableLookup (markedTowerRefinedSourceLiteralRTableExpand acc) wanted=
      weightedTableLookup acc (markedTowerRefinedSourceLiteralRSortedKey wanted)/
        (markedTowerSourceWordPermutations wanted.1).length := by
  rw [markedTowerRefinedSourceLiteralRTableExpand]
  change weightedTableObservation (weightedTableCoalesce _) _=_
  rw [weighted_table_coalesce_observation]
  change weightedTableLookup (acc.flatMap _) wanted=_
  rw [marked_tower_source_table_ENTIRE_flatMap_lookup]
  have rowLookup : ∀ row ∈ acc,
      weightedTableLookup ((markedTowerSourceWordPermutations row.1.1).map (fun word =>
        ((word,row.1.2),row.2/(markedTowerSourceWordPermutations row.1.1).length))) wanted=
      (row.2/(markedTowerSourceWordPermutations wanted.1).length)*
        (if row.1=markedTowerRefinedSourceLiteralRSortedKey wanted then 1 else 0) := by
    intro row inside
    by_cases same : row.1=markedTowerRefinedSourceLiteralRSortedKey wanted
    · have coordinates := congrArg (fun k : MarkedTowerRefinedROrbitKey => k.2) same
      change row.1.2=wanted.2 at coordinates
      have words := congrArg Prod.fst same
      have perm : row.1.1.Perm wanted.1 := words ▸ List.mergeSort_perm wanted.1 _
      have counts := marked_tower_source_word_permutations_ENTIRE_permutation_length perm
      have member := (marked_tower_source_word_permutations_ENTIRE_member row.1.1 wanted.1).mpr perm.symm
      rw [ite_eq_left same,Int.mul_one]
      unfold weightedTableLookup weightedTableObservation
      simp only [List.map_map,Function.comp_def]
      rw [counts]
      have point : ∀ word : List Nat,
          row.2/(markedTowerSourceWordPermutations wanted.1).length*
            (if (word,row.1.2)=wanted then 1 else 0)=
          if word=wanted.1 then row.2/(markedTowerSourceWordPermutations wanted.1).length else 0 := by
        intro word
        rw [coordinates]
        by_cases equal : word=wanted.1
        · simp [equal]
        · have pair : (word,wanted.2)≠wanted := fun h => equal (congrArg Prod.fst h)
          simp [equal,pair]
      rw [congrArg List.sum (List.map_congr_left (fun word _ => point word))]
      exact sum_map_single_integer (uniqueList_nodup _) wanted.1 member _
    · rw [ite_eq_right same,Int.mul_zero]
      unfold weightedTableLookup weightedTableObservation
      simp only [List.map_map,Function.comp_def]
      have zero : ∀ word ∈ markedTowerSourceWordPermutations row.1.1,
          row.2/(markedTowerSourceWordPermutations row.1.1).length*
            (if (word,row.1.2)=wanted then 1 else 0)=0 := by
        intro word member
        have different : (word,row.1.2)≠wanted := by
          intro pair
          have perm := (marked_tower_source_word_permutations_ENTIRE_member row.1.1 word).mp member
          have second : row.1.1.mergeSort (fun a b : Nat => decide (a≤b))=wanted.1.mergeSort (fun a b : Nat => decide (a≤b)) :=
            sorted_mass_permutation_equal
              (perm.symm.trans (congrArg Prod.fst pair ▸ List.Perm.refl word))
          apply same
          apply Prod.ext
          · exact (sorted row inside).symm.trans second
          · change row.1.2=wanted.2
            have coordinate := congrArg (fun k : MarkedTowerRefinedROrbitKey => k.2) pair
            exact coordinate

        simp only [ite_eq_right different,Int.mul_zero]
      rw [congrArg List.sum (List.map_congr_left zero),sum_map_zero_integer]
  rw [congrArg List.sum (List.map_congr_left rowLookup)]
  have mapped := marked_tower_source_table_ENTIRE_map_weights_lookup acc unique
    (fun v => v/(markedTowerSourceWordPermutations wanted.1).length) (Int.zero_ediv _) (markedTowerRefinedSourceLiteralRSortedKey wanted)
  unfold weightedTableLookup weightedTableObservation at mapped
  simp only [List.map_map,Function.comp_def] at mapped
  exact mapped



/-- All actual root rows satisfy the original no-return assertions. -/
theorem marked_tower_refined_source_literal_R_level_ENTIRE_assertions
    {K V : Type} (size marks children : Nat) (guard : marks+children≤size)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    ∀ row∈(markedTowerRefinedSourceLiteralLevelSource size marks children false cache).1,
      MarkedTowerRefinedRootAssertions row.1 := by
  intro row member
  obtain ⟨graph,same⟩ := marked_tower_refined_source_literal_level_ENTIRE_row_graph_image
    size marks children false guard cache valid row member
  rw [←same]
  exact marked_tower_original_refined_R_ENTIRE_assertions _ _ _ graph

/-- On every actual root graph the scalar sorted target word restores the
whole paired word. This is support derived from the original graph. -/
theorem marked_tower_refined_source_literal_R_graph_ENTIRE_scalar_restore
    (size marks children : Nat) (graph : LevelCanonicalChildWordGraph size marks children false) :
    markedTowerRefinedSourceLiteralRKeyLift (markedTowerRefinedROrbitKey
      (markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children false)
        LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children false) graph))=
    (markedTowerRefinedSourceLiteralRNamedPayload
      (markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children false)
        LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children false) graph),
      (markedTowerOriginalRefinedLevelRawKey (levelNumericInputListing size marks children false)
        LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size marks children false) graph).2.2.1) := by
  apply Prod.ext
  · rfl
  · rw [marked_tower_original_flat_ENTIRE_refined_physical_key]
    exact marked_tower_actual_root_R_ENTIRE_physical_input_exact _ _ _ graph

/-- Exact acc dictionary transport, including rows, zeros and insertion
order. False flags are derived on every actual source row. -/
theorem marked_tower_refined_source_literal_R_accumulator_ENTIRE_key_transport
    {K V : Type} (size marks children : Nat) (guard : marks+children≤size)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    weightedTablePushforward markedTowerRefinedSourceLiteralRKeyLift
      (markedTowerRefinedSourceLiteralRTableAccumulator
        (markedTowerRefinedSourceLiteralLevelSource size marks children false cache).1)=
      markedTowerRefinedSourceLiteralNamedAccumulator markedTowerRefinedSourceLiteralRNamedPayload
        (markedTowerRefinedSourceLiteralLevelSource size marks children false cache).1 := by
  unfold markedTowerRefinedSourceLiteralRTableAccumulator markedTowerRefinedOrbitAggregate
  rw [marked_tower_refined_source_key_ENTIRE_coalesce_transport _ marked_tower_refined_source_literal_R_key_ENTIRE_lift_injective]
  unfold markedTowerRefinedSourceLiteralNamedAccumulator
  apply congrArg weightedTableCoalesce
  unfold weightedTablePushforward
  rw [List.map_map]
  apply List.map_congr_left
  intro row member
  obtain ⟨graph,same⟩ := marked_tower_refined_source_literal_level_ENTIRE_row_graph_image
    size marks children false guard cache valid row member
  apply Prod.ext
  · dsimp only [Function.comp_def]
    rw [←same]
    exact marked_tower_refined_source_literal_R_graph_ENTIRE_scalar_restore size marks children graph
  · rfl

/-- Injective encoding preserves each complete dictionary lookup. -/
theorem marked_tower_refined_source_key_ENTIRE_pushforward_lookup
    {A B : Type} [DecidableEq A] [DecidableEq B] (mapping : A → B)
    (injective : ∀ a b,mapping a=mapping b → a=b) (table : FiniteWeightedTable A) (wanted : A) :
    weightedTableLookup (weightedTablePushforward mapping table) (mapping wanted)=weightedTableLookup table wanted := by
  unfold weightedTableLookup
  rw [weighted_table_pushforward_observation]
  apply weighted_table_observation_congr
  intro key
  by_cases same : key=wanted
  · simp only [same,ite_true]
  · simp only [ite_eq_right same,ite_eq_right (fun h => same (injective _ _ h))]

/-- Scalar permutation divisors equal the complete paired divisors through
BOTH finite permutation maps, retaining repeated target values. -/
theorem marked_tower_refined_source_literal_R_word_ENTIRE_permutation_count (word : List Nat) :
    (markedTowerSourceWordPermutations (word.map (fun degree => (degree,false)))).length=
      (markedTowerSourceWordPermutations word).length :=
  marked_tower_source_word_permutations_ENTIRE_map_length word (fun degree => (degree,false)) Prod.fst (fun _ => rfl)


theorem marked_tower_refined_source_literal_R_accumulator_ENTIRE_sorted
    (table : FiniteWeightedTable MarkedTowerRefinedLevelRawKey) :
    ∀ row∈markedTowerRefinedSourceLiteralRTableAccumulator table,
      sortedMassList row.1.1=row.1.1 := by
  change WeightedTableKeyProperty (fun key : MarkedTowerRefinedROrbitKey => sortedMassList key.1=key.1) _
  unfold markedTowerRefinedSourceLiteralRTableAccumulator markedTowerRefinedOrbitAggregate
  apply weighted_table_coalesce_key_property
  apply weighted_table_pushforward_key_property
  intro row member
  exact sorted_mass_permutation_equal (sorted_mass_list_permutation _)

/-- EVERY scalar acc row has its own exact whole-row divisor. -/
theorem marked_tower_refined_source_literal_R_accumulator_ENTIRE_row_remainders
    {K V : Type} (size marks children : Nat) (guard : marks+children≤size)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    ∀ row∈markedTowerRefinedSourceLiteralRTableAccumulator
      (markedTowerRefinedSourceLiteralLevelSource size marks children false cache).1,
      row.2%((markedTowerSourceWordPermutations row.1.1).length : Int)=0 := by
  intro row member
  have lifted : (markedTowerRefinedSourceLiteralRKeyLift row.1,row.2)∈
      markedTowerRefinedSourceLiteralNamedAccumulator markedTowerRefinedSourceLiteralRNamedPayload
        (markedTowerRefinedSourceLiteralLevelSource size marks children false cache).1 := by
    rw [←marked_tower_refined_source_literal_R_accumulator_ENTIRE_key_transport size marks children guard cache valid]
    exact List.mem_map.mpr ⟨row,member,rfl⟩
  have remainder := marked_tower_refined_source_literal_named_accumulator_ENTIRE_row_remainders
    size marks children false guard markedTowerRefinedSourceLiteralRNamedPayload cache valid _ lifted
  change row.2%((markedTowerSourceWordPermutations (row.1.1.map (fun degree => (degree,false)))).length : Int)=0 at remainder
  rwa [marked_tower_refined_source_literal_R_word_ENTIRE_permutation_count] at remainder

/-- Every raw scalar output key has the corresponding COMPLETE original
paired-target graph fiber. Wrong lengths and impossible degrees are included. -/
theorem marked_tower_refined_source_literal_R_expand_ENTIRE_raw_graph_fiber
    {K V : Type} (size marks children : Nat) (guard : marks+children≤size) (word free : List Nat)
    (cache : MarkedTowerRefinedSourceLiteralLevelContext K V) (valid : MarkedTowerRefinedSourceLiteralFFModels cache.1) :
    weightedTableLookup (markedTowerRefinedSourceLiteralRTableExpand
      (markedTowerRefinedSourceLiteralRTableAccumulator
        (markedTowerRefinedSourceLiteralLevelSource size marks children false cache).1)) (word,free)=
      (markedTowerRefinedCanonicalRawNamedCoefficient size marks children false markedTowerRefinedSourceLiteralRNamedPayload
        (word.map (fun degree => (degree,false))) free : Int) := by
  let table := (markedTowerRefinedSourceLiteralLevelSource size marks children false cache).1
  let acc := markedTowerRefinedSourceLiteralRTableAccumulator table
  let paired := markedTowerRefinedSourceLiteralNamedAccumulator markedTowerRefinedSourceLiteralRNamedPayload table
  have unique : (acc.map Prod.fst).Nodup := marked_tower_source_table_coalesce_ENTIRE_unique _
  have sorted : ∀ row∈acc,row.1.1.mergeSort (fun a b : Nat => decide (a≤b))=row.1.1 :=
    marked_tower_refined_source_literal_R_accumulator_ENTIRE_sorted table
  have pairedUnique : (paired.map Prod.fst).Nodup := marked_tower_source_table_coalesce_ENTIRE_unique _
  have pairedSorted : ∀ row∈paired,row.1.2.mergeSort markedTowerLevelRawChildLE=row.1.2 :=
    fun row member => (marked_tower_refined_source_literal_named_accumulator_ENTIRE_target_inventory
      size marks children false guard markedTowerRefinedSourceLiteralRNamedPayload cache valid row member).1
  have transport : weightedTablePushforward markedTowerRefinedSourceLiteralRKeyLift acc=paired :=
    marked_tower_refined_source_literal_R_accumulator_ENTIRE_key_transport size marks children guard cache valid
  have lookup := marked_tower_refined_source_key_ENTIRE_pushforward_lookup
    markedTowerRefinedSourceLiteralRKeyLift marked_tower_refined_source_literal_R_key_ENTIRE_lift_injective acc
    (sortedMassList word,free)
  rw [transport] at lookup
  have keys : markedTowerRefinedSourceLiteralRKeyLift (sortedMassList word,free)=
      markedTowerRefinedSourceLiteralNamedSortedKey (free,word.map (fun degree => (degree,false))) := by
    apply Prod.ext
    · rfl
    · exact marked_tower_actual_root_R_ENTIRE_false_input_sort word
  rw [keys] at lookup
  have named := marked_tower_refined_source_literal_named_expand_ENTIRE_lookup paired pairedUnique pairedSorted
    (free,word.map (fun degree => (degree,false)))
  rw [marked_tower_refined_source_literal_R_word_ENTIRE_permutation_count,lookup] at named
  exact (marked_tower_refined_source_literal_R_expand_ENTIRE_lookup acc unique sorted (word,free)).trans
    (named.symm.trans (marked_tower_refined_source_literal_named_table_ENTIRE_raw_graph_fiber
      size marks children false guard markedTowerRefinedSourceLiteralRNamedPayload
        (word.map (fun degree => (degree,false))) free cache valid))

/-- The literal ordered R call uses the SIGNED predecessor, including -1.
No natural-zero substitution changes its source cache effects. -/
noncomputable def markedTowerRefinedSourceLiteralRTableMiss {K V : Type} (m J sig : Nat)
    (cache : MarkedTowerRefinedSourceLiteralSignedContext K V) :
    FiniteWeightedTable MarkedTowerRefinedROrbitKey×MarkedTowerRefinedSourceLiteralSignedContext K V :=
  let run := markedTowerRefinedSourceLiteralSignedLevelSource ((m:Int)-1,(sig:Int),(J:Int),false) cache
  (markedTowerRefinedSourceLiteralRTableExpand (markedTowerRefinedSourceLiteralRTableAccumulator run.1),run.2)

theorem marked_tower_refined_source_literal_R_table_ENTIRE_positive_dispatch
    {K V : Type} (m J sig : Nat) (positive : 0<m) (cache : MarkedTowerRefinedSourceLiteralSignedContext K V) :
    markedTowerRefinedSourceLiteralSignedLevelSource ((m:Int)-1,(sig:Int),(J:Int),false) cache=
      markedTowerRefinedSourceLiteralLevelSource (m-1) sig J false cache := by
  have nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative ((m:Int)-1,(sig:Int),(J:Int),false) := by
    unfold MarkedTowerRefinedSourceRawSignedNonnegative
    dsimp only
    omega
  have size : ((m:Int)-1).toNat=m-1 := by omega
  simp only [markedTowerRefinedSourceLiteralSignedLevelSource,dite_eq_left nonnegative,size,Int.toNat_natCast]

/-- The true negative root boundary returns empty after its signed FF call. -/
theorem marked_tower_refined_source_literal_R_table_ENTIRE_zero_level
    {K V : Type} (J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralSignedContext K V)
    (valid : MarkedTowerRefinedSourceLiteralSignedFFModels cache.1) :
    (markedTowerRefinedSourceLiteralSignedLevelSource (-1,(sig:Int),(J:Int),false) cache).1=[] := by
  have negative : ¬MarkedTowerRefinedSourceRawSignedNonnegative (-1,(sig:Int),(J:Int),false) := by
    unfold MarkedTowerRefinedSourceRawSignedNonnegative
    dsimp only
    omega
  have source := (marked_tower_refined_source_literal_assembly_ENTIRE_signed_level
    (-1,(sig:Int),(J:Int),false) cache valid).1
  simpa only [MarkedTowerRefinedSourceRawSignedLevelCorrect,ite_eq_right negative] using source


/-- Invalid root profiles execute the actual source path and return no level
rows, including the genuinely signed negative zero-order path. -/
theorem marked_tower_refined_source_literal_R_table_ENTIRE_invalid_level
    {K V : Type} (m J sig : Nat) (invalid : ¬(0<m ∧ sig+J≤m-1))
    (cache : MarkedTowerRefinedSourceLiteralSignedContext K V)
    (valid : MarkedTowerRefinedSourceLiteralSignedFFModels cache.1) :
    (markedTowerRefinedSourceLiteralSignedLevelSource ((m:Int)-1,(sig:Int),(J:Int),false) cache).1=[] := by
  by_cases zero : m=0
  · subst m
    exact marked_tower_refined_source_literal_R_table_ENTIRE_zero_level J sig cache valid
  · have positive : 0<m := Nat.pos_of_ne_zero zero
    have guard : ¬sig+J+bitValue false≤m-1 := by simpa only [bitValue,Nat.add_zero] using (fun h => invalid ⟨positive,h⟩)
    rw [marked_tower_refined_source_literal_R_table_ENTIRE_positive_dispatch m J sig positive]
    have source := marked_tower_refined_source_literal_assembly_ENTIRE_level_dictionary (m-1) sig J false cache valid.1
    have lengths := source.1.length_eq
    rw [marked_tower_refined_pruned_cold_value_ENTIRE_invalid (m-1) sig J false guard,List.length_nil] at lengths
    exact List.length_eq_zero_iff.mp lengths

theorem marked_tower_refined_source_literal_R_table_ENTIRE_invalid_empty
    {K V : Type} (m J sig : Nat) (invalid : ¬(0<m ∧ sig+J≤m-1))
    (cache : MarkedTowerRefinedSourceLiteralSignedContext K V)
    (valid : MarkedTowerRefinedSourceLiteralSignedFFModels cache.1) :
    (markedTowerRefinedSourceLiteralRTableMiss m J sig cache).1=[] := by
  simp only [markedTowerRefinedSourceLiteralRTableMiss,
    marked_tower_refined_source_literal_R_table_ENTIRE_invalid_level m J sig invalid cache valid,
    markedTowerRefinedSourceLiteralRTableAccumulator,markedTowerRefinedOrbitAggregate,weightedTablePushforward,
    List.map_nil,weightedTableCoalesce,markedTowerRefinedSourceLiteralRTableExpand,List.flatMap_nil]

/-- Whole literal R table: ALL scalar words and full free words, genuine
invalid behavior and the same signed FF/seven-helper state. -/
theorem marked_tower_refined_source_literal_R_table_ENTIRE_execution
    {K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralSignedContext K V)
    (valid : MarkedTowerRefinedSourceLiteralSignedFFModels cache.1) :
    let run := markedTowerRefinedSourceLiteralRTableMiss m J sig cache
    (run.1.map Prod.fst).Nodup ∧
      (∀ word free,weightedTableLookup run.1 (word,free)=
        if 0<m ∧ sig+J≤m-1 then (markedTowerRefinedCanonicalRawNamedCoefficient (m-1) sig J false
          markedTowerRefinedSourceLiteralRNamedPayload (word.map (fun degree => (degree,false))) free : Int) else 0) ∧
      MarkedTowerRefinedSourceLiteralSignedFFModels run.2.1 := by
  have source := marked_tower_refined_source_literal_assembly_ENTIRE_signed_level
    ((m:Int)-1,(sig:Int),(J:Int),false) cache valid
  refine ⟨marked_tower_source_table_coalesce_ENTIRE_unique _,?_,source.2⟩
  intro word free
  by_cases guard : 0<m ∧ sig+J≤m-1
  · rw [ite_eq_left guard]
    change weightedTableLookup (markedTowerRefinedSourceLiteralRTableExpand
      (markedTowerRefinedSourceLiteralRTableAccumulator
        (markedTowerRefinedSourceLiteralSignedLevelSource ((m:Int)-1,(sig:Int),(J:Int),false) cache).1)) (word,free)=_
    rw [marked_tower_refined_source_literal_R_table_ENTIRE_positive_dispatch m J sig guard.1]
    exact marked_tower_refined_source_literal_R_expand_ENTIRE_raw_graph_fiber (m-1) sig J guard.2 word free cache valid.1
  · rw [ite_eq_right guard,marked_tower_refined_source_literal_R_table_ENTIRE_invalid_empty m J sig guard cache valid]
    rfl

/-- Complete signed source rows pass the original no-return assertions. -/
theorem marked_tower_refined_source_literal_R_table_ENTIRE_level_assertions
    {K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralSignedContext K V)
    (valid : MarkedTowerRefinedSourceLiteralSignedFFModels cache.1) :
    ∀ row∈(markedTowerRefinedSourceLiteralSignedLevelSource ((m:Int)-1,(sig:Int),(J:Int),false) cache).1,
      MarkedTowerRefinedRootAssertions row.1 := by
  by_cases guard : 0<m ∧ sig+J≤m-1
  · rw [marked_tower_refined_source_literal_R_table_ENTIRE_positive_dispatch m J sig guard.1]
    exact marked_tower_refined_source_literal_R_level_ENTIRE_assertions (m-1) sig J guard.2 cache valid.1
  · rw [marked_tower_refined_source_literal_R_table_ENTIRE_invalid_level m J sig guard cache valid]
    intro row member;cases member

theorem marked_tower_refined_source_literal_R_table_ENTIRE_acc_row_remainders
    {K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralSignedContext K V)
    (valid : MarkedTowerRefinedSourceLiteralSignedFFModels cache.1) :
    ∀ row∈markedTowerRefinedSourceLiteralRTableAccumulator
      (markedTowerRefinedSourceLiteralSignedLevelSource ((m:Int)-1,(sig:Int),(J:Int),false) cache).1,
      row.2%((markedTowerSourceWordPermutations row.1.1).length : Int)=0 := by
  by_cases guard : 0<m ∧ sig+J≤m-1
  · rw [marked_tower_refined_source_literal_R_table_ENTIRE_positive_dispatch m J sig guard.1]
    exact marked_tower_refined_source_literal_R_accumulator_ENTIRE_row_remainders (m-1) sig J guard.2 cache valid.1
  · rw [marked_tower_refined_source_literal_R_table_ENTIRE_invalid_level m J sig guard cache valid]
    intro row member;cases member

/-- Actual physical root target flags vanish before scalar projection. -/
theorem marked_tower_refined_original_R_named_ENTIRE_target_restore
    (size marks children : Nat) (graph : LevelCanonicalChildWordGraph size marks children false) :
    ((List.ofFn (markedTowerRefinedCanonicalNamedTargets size marks children false graph)).map Prod.fst).map
      (fun degree => (degree,false))=List.ofFn (markedTowerRefinedCanonicalNamedTargets size marks children false graph) := by
  rw [List.map_map,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  rfl

noncomputable def markedTowerOriginalRefinedRNamedKey (m J sig : Nat)
    (graph : LevelCanonicalChildWordGraph (m-1) sig J false) : MarkedTowerRefinedROrbitKey :=
  ((List.ofFn (markedTowerRefinedCanonicalNamedTargets (m-1) sig J false graph)).map Prod.fst,
    markedTowerRefinedSourceLiteralRNamedPayload (markedTowerOriginalRefinedLevelRawKey
      (levelNumericInputListing (m-1) sig J false) LevelNumericInputMark LevelNumericInputChild
      (levelNumericInputReturn (m-1) sig J false) graph))

/-- Independent complete original-graph stock; no source inverse defines it. -/
noncomputable def markedTowerRefinedOriginalRNamedStock (m J sig : Nat) : FiniteWeightedTable MarkedTowerRefinedROrbitKey :=
  if 0<m ∧ sig+J≤m-1 then weightedTableCoalesce
    ((levelMarkedFlatGraphListing (levelNumericInputListing (m-1) sig J false)
      (levelNumericInputEntry (m-1) sig J false) (fun a => LevelNumericInputMark a ∨ LevelNumericInputChild a)
      (levelNumericInputReturn (m-1) sig J false)).elements.map
        (fun graph => (markedTowerOriginalRefinedRNamedKey m J sig graph,1))) else []

theorem marked_tower_refined_original_R_named_stock_ENTIRE_unique (m J sig : Nat) :
    ((markedTowerRefinedOriginalRNamedStock m J sig).map Prod.fst).Nodup := by
  unfold markedTowerRefinedOriginalRNamedStock
  split
  · exact marked_tower_source_table_coalesce_ENTIRE_unique _
  · exact List.nodup_nil

theorem marked_tower_refined_original_R_named_stock_ENTIRE_positive (m J sig : Nat) :
    ∀ row∈markedTowerRefinedOriginalRNamedStock m J sig,0<row.2 := by
  unfold markedTowerRefinedOriginalRNamedStock
  split
  · apply marked_tower_source_table_coalesce_ENTIRE_positive
    intro row member
    obtain ⟨graph,_,rfl⟩ := List.mem_map.mp member
    exact Int.zero_lt_one
  · intro row member;cases member

/-- Scalar equality recovers paired equality on the proved false-tag image. -/
theorem marked_tower_refined_R_named_key_ENTIRE_selection
    (targets : List (Nat×Bool)) (restore : (targets.map Prod.fst).map (fun degree => (degree,false))=targets)
    (payload word free : List Nat) :
    (targets.map Prod.fst,payload)=(word,free) ↔ targets=word.map (fun degree => (degree,false)) ∧ payload=free := by
  have scalar : targets.map Prod.fst=word ↔ targets=word.map (fun degree => (degree,false)) := by
    constructor
    · intro same
      exact restore.symm.trans (congrArg (List.map (fun degree => (degree,false))) same)
    · intro same
      have projected := congrArg (List.map Prod.fst) same
      simp only [List.map_map,Function.comp_def] at projected
      change targets.map Prod.fst=word.map id at projected
      simpa only [List.map_id] using projected
  rw [Prod.mk.injEq]
  exact and_congr scalar Iff.rfl

/-- Generic unit graph stock lookup avoids reducing physical graph/evaluator
terms in the key decision argument. -/
theorem marked_tower_refined_R_named_unit_stock_ENTIRE_lookup
    {G : Type} (listing : FiniteListing G) (payload : G → List Nat) (targets : G → List (Nat×Bool))
    (restore : ∀ graph,(targets graph |>.map Prod.fst).map (fun degree => (degree,false))=targets graph)
    (word free : List Nat) :
    weightedTableLookup (weightedTableCoalesce (listing.elements.map
      (fun graph => (( (targets graph).map Prod.fst,payload graph),1)))) (word,free)=
      (finiteCardinality ⟨subtypeListing listing (fun graph => targets graph=word.map (fun degree => (degree,false)) ∧ payload graph=free)⟩ : Int) := by
  rw [weightedTableLookup,weighted_table_coalesce_observation]
  simp only [weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul]
  have point : ∀ graph : G,
      (if ((targets graph).map Prod.fst,payload graph)=(word,free) then (1:Int) else 0)=
        (if targets graph=word.map (fun degree => (degree,false)) ∧ payload graph=free then (1:Int) else 0) := by
    intro graph
    have same := marked_tower_refined_R_named_key_ENTIRE_selection (targets graph) (restore graph) (payload graph) word free
    by_cases selected : targets graph=word.map (fun degree => (degree,false)) ∧ payload graph=free
    · rw [ite_eq_left (same.mpr selected),ite_eq_left selected]
    · rw [ite_eq_right (fun h => selected (same.mp h)),ite_eq_right selected]
  exact (congrArg List.sum (List.map_congr_left (l:=listing.elements) (fun graph _ => point graph))).trans
    (finite_listing_indicator_count_integer listing (fun graph => targets graph=word.map (fun degree => (degree,false)) ∧ payload graph=free))

theorem marked_tower_refined_original_R_named_stock_ENTIRE_lookup
    (m J sig : Nat) (word free : List Nat) :
    weightedTableLookup (markedTowerRefinedOriginalRNamedStock m J sig) (word,free)=
      if 0<m ∧ sig+J≤m-1 then (markedTowerRefinedCanonicalRawNamedCoefficient (m-1) sig J false
        markedTowerRefinedSourceLiteralRNamedPayload (word.map (fun degree => (degree,false))) free : Int) else 0 := by
  by_cases guard : 0<m ∧ sig+J≤m-1
  · simp only [markedTowerRefinedOriginalRNamedStock,ite_eq_left guard]
    exact marked_tower_refined_R_named_unit_stock_ENTIRE_lookup
      (levelMarkedFlatGraphListing (levelNumericInputListing (m-1) sig J false) (levelNumericInputEntry (m-1) sig J false)
        (fun a => LevelNumericInputMark a ∨ LevelNumericInputChild a) (levelNumericInputReturn (m-1) sig J false))
      (fun graph => markedTowerRefinedSourceLiteralRNamedPayload (markedTowerOriginalRefinedLevelRawKey
        (levelNumericInputListing (m-1) sig J false) LevelNumericInputMark LevelNumericInputChild
        (levelNumericInputReturn (m-1) sig J false) graph))
      (fun graph => List.ofFn (markedTowerRefinedCanonicalNamedTargets (m-1) sig J false graph))
      (marked_tower_refined_original_R_named_ENTIRE_target_restore (m-1) sig J) word free
  · simp only [markedTowerRefinedOriginalRNamedStock,ite_eq_right guard,weightedTableLookup,weightedTableObservation,List.map_nil,List.sum_nil]


theorem marked_tower_refined_source_literal_R_table_ENTIRE_positive
    {K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralSignedContext K V)
    (valid : MarkedTowerRefinedSourceLiteralSignedFFModels cache.1) :
    ∀ row∈(markedTowerRefinedSourceLiteralRTableMiss m J sig cache).1,0<row.2 := by
  by_cases guard : 0<m ∧ sig+J≤m-1
  · have source := marked_tower_refined_source_literal_assembly_ENTIRE_level_dictionary (m-1) sig J false cache valid.1
    have cold := marked_tower_refined_pruned_cold_value_ENTIRE_dictionary (m-1) sig J false guard.2
    have positive : ∀ row∈markedTowerRefinedSourceLiteralRTableAccumulator
        (markedTowerRefinedSourceLiteralLevelSource (m-1) sig J false cache).1,0<row.2 := by
      unfold markedTowerRefinedSourceLiteralRTableAccumulator markedTowerRefinedOrbitAggregate
      apply marked_tower_source_table_coalesce_ENTIRE_positive
      intro row member
      obtain ⟨entry,inside,rfl⟩ := List.mem_map.mp member
      exact cold.1 entry (source.1.mem_iff.mp inside)
    unfold markedTowerRefinedSourceLiteralRTableMiss
    rw [marked_tower_refined_source_literal_R_table_ENTIRE_positive_dispatch m J sig guard.1]
    unfold markedTowerRefinedSourceLiteralRTableExpand
    apply marked_tower_source_table_coalesce_ENTIRE_positive
    intro row member
    obtain ⟨acc,inside,emitted⟩ := List.mem_flatMap.mp member
    obtain ⟨word,_,rfl⟩ := List.mem_map.mp emitted
    have exactRow := marked_tower_refined_source_literal_R_accumulator_ENTIRE_row_remainders
      (m-1) sig J guard.2 cache valid.1 acc inside
    exact Int.ediv_pos_of_pos_of_dvd (positive acc inside) (Int.natCast_nonneg _) (Int.dvd_of_emod_eq_zero exactRow)
  · rw [marked_tower_refined_source_literal_R_table_ENTIRE_invalid_empty m J sig guard cache valid]
    intro row member;cases member

/-- ENTIRE native/source dictionary correspondence, retaining every actual
original graph key and positive weight before allowing warm R caches. -/
theorem marked_tower_refined_source_literal_R_table_ENTIRE_native_permutation
    {K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralSignedContext K V)
    (valid : MarkedTowerRefinedSourceLiteralSignedFFModels cache.1) :
    (markedTowerRefinedSourceLiteralRTableMiss m J sig cache).1.Perm (markedTowerRefinedOriginalRNamedStock m J sig) := by
  have source := marked_tower_refined_source_literal_R_table_ENTIRE_execution m J sig cache valid
  apply marked_tower_refined_table_ENTIRE_normalized_permutation _ _ source.1
    (marked_tower_refined_original_R_named_stock_ENTIRE_unique m J sig)
  · intro row member
    exact Int.ne_of_gt (marked_tower_refined_source_literal_R_table_ENTIRE_positive m J sig cache valid row member)
  · intro row member
    exact Int.ne_of_gt (marked_tower_refined_original_R_named_stock_ENTIRE_positive m J sig row member)
  · rintro ⟨word,free⟩
    exact (source.2.1 word free).trans (marked_tower_refined_original_R_named_stock_ENTIRE_lookup m J sig word free).symm

/-- Actual scalar R assertion/emission loop. -/
noncomputable def markedTowerRefinedSourceLiteralRTableCheckedRows :
    FiniteWeightedTable MarkedTowerRefinedROrbitKey → Except (MarkedTowerRefinedROrbitKey×Int) (FiniteWeightedTable MarkedTowerRefinedROrbitKey)
  | [] => .ok []
  | row::rows =>
    let divisor : Int := (markedTowerSourceWordPermutations row.1.1).length
    if row.2%divisor=0 then
      match markedTowerRefinedSourceLiteralRTableCheckedRows rows with
      | .error bad => .error bad
      | .ok rest => .ok (((markedTowerSourceWordPermutations row.1.1).map
          (fun word => ((word,row.1.2),row.2/divisor)))++rest)
    else .error row

noncomputable def markedTowerRefinedSourceLiteralRTableCheckedExpand
    (acc : FiniteWeightedTable MarkedTowerRefinedROrbitKey) :
    Except (MarkedTowerRefinedROrbitKey×Int) (FiniteWeightedTable MarkedTowerRefinedROrbitKey) :=
  match markedTowerRefinedSourceLiteralRTableCheckedRows acc with
  | .error bad => .error bad
  | .ok table => .ok (weightedTableCoalesce table)

theorem marked_tower_refined_source_literal_R_checked_rows_ENTIRE_success
    (acc : FiniteWeightedTable MarkedTowerRefinedROrbitKey)
    (exactRows : ∀ row∈acc,row.2%((markedTowerSourceWordPermutations row.1.1).length : Int)=0) :
    markedTowerRefinedSourceLiteralRTableCheckedRows acc=.ok (acc.flatMap (fun row =>
      (markedTowerSourceWordPermutations row.1.1).map (fun word =>
        ((word,row.1.2),row.2/(markedTowerSourceWordPermutations row.1.1).length)))) := by
  induction acc with
  | nil => rfl
  | cons row rows ih =>
    have head := exactRows row List.mem_cons_self
    have tail := ih (fun entry inside => exactRows entry (List.mem_cons_of_mem _ inside))
    simp only [markedTowerRefinedSourceLiteralRTableCheckedRows,head,ite_true,tail,List.flatMap_cons]

/-- Whole original R source: actual no-return assertions, every scalar
permutation assertion, native graph dictionary and signed source state. -/
theorem marked_tower_refined_source_literal_R_table_ENTIRE_checked_execution
    {K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralSignedContext K V)
    (valid : MarkedTowerRefinedSourceLiteralSignedFFModels cache.1) :
    let level := markedTowerRefinedSourceLiteralSignedLevelSource ((m:Int)-1,(sig:Int),(J:Int),false) cache
    let run := markedTowerRefinedSourceLiteralRTableMiss m J sig cache
    (∀ row∈level.1,MarkedTowerRefinedRootAssertions row.1) ∧
      markedTowerRefinedSourceLiteralRTableCheckedExpand (markedTowerRefinedSourceLiteralRTableAccumulator level.1)=.ok run.1 ∧
      run.1.Perm (markedTowerRefinedOriginalRNamedStock m J sig) ∧
      MarkedTowerRefinedSourceLiteralSignedFFModels run.2.1 := by
  refine ⟨marked_tower_refined_source_literal_R_table_ENTIRE_level_assertions m J sig cache valid,?_,
    marked_tower_refined_source_literal_R_table_ENTIRE_native_permutation m J sig cache valid,
    (marked_tower_refined_source_literal_R_table_ENTIRE_execution m J sig cache valid).2.2⟩
  unfold markedTowerRefinedSourceLiteralRTableCheckedExpand markedTowerRefinedSourceLiteralRTableMiss
    markedTowerRefinedSourceLiteralRTableExpand
  rw [marked_tower_refined_source_literal_R_checked_rows_ENTIRE_success _
    (marked_tower_refined_source_literal_R_table_ENTIRE_acc_row_remainders m J sig cache valid)]

def MarkedTowerRefinedSourceLiteralOrderedRTableCorrect (key : MarkedTowerRefinedOrbitQueryKey)
    (table : FiniteWeightedTable MarkedTowerRefinedROrbitKey) : Prop :=
  table.Perm (markedTowerRefinedOriginalRNamedStock key.1 key.2.1 key.2.2)

/-- All independent ordered and orbit caches are certified in the SAME
actual caller; no runtime projection is applied to any array. -/
def MarkedTowerRefinedSourceLiteralOrderedCallerModels {F G K V : Type}
    (cache : MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V) : Prop :=
  MarkedTowerRefinedSourceLiteralOrderedMCallerModels cache ∧
    MarkedTowerSourceMemoModels MarkedTowerRefinedSourceLiteralOrderedRTableCorrect cache.ordered.rTables

theorem marked_tower_refined_source_literal_ordered_ENTIRE_cold_models (F G K V : Type) :
    MarkedTowerRefinedSourceLiteralOrderedCallerModels (markedTowerRefinedSourceLiteralOrderedCallerCold F G K V) :=
  ⟨marked_tower_refined_source_literal_ordered_M_ENTIRE_cold_models F G K V,
    marked_tower_source_memo_ENTIRE_empty MarkedTowerRefinedSourceLiteralOrderedRTableCorrect⟩

noncomputable def markedTowerRefinedSourceLiteralOrderedRCallerMiss {F G K V : Type}
    (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) :
    FiniteWeightedTable MarkedTowerRefinedROrbitKey×MarkedTowerRefinedSourceLiteralCallerContext F G K V :=
  let run := markedTowerRefinedSourceLiteralRTableMiss m J sig (cache.orbits.ff,cache.helpers)
  (run.1,{cache with orbits:={cache.orbits with ff:=run.2.1},helpers:=run.2.2})

theorem marked_tower_refined_source_literal_ordered_R_ENTIRE_caller_miss
    {F G K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralCallerModels cache) :
    let run := markedTowerRefinedSourceLiteralOrderedRCallerMiss m J sig cache
    MarkedTowerRefinedSourceLiteralOrderedRTableCorrect (m,J,sig) run.1 ∧
      MarkedTowerRefinedSourceLiteralCallerModels run.2 := by
  let run := markedTowerRefinedSourceLiteralRTableMiss m J sig (cache.orbits.ff,cache.helpers)
  have orbits := valid.2
  have source := marked_tower_refined_source_literal_R_table_ENTIRE_execution m J sig (cache.orbits.ff,cache.helpers) orbits.2.2
  have native := marked_tower_refined_source_literal_R_table_ENTIRE_native_permutation m J sig (cache.orbits.ff,cache.helpers) orbits.2.2
  have next : MarkedTowerRefinedSourceLiteralOrbitModels {cache.orbits with ff:=run.2.1} :=
    ⟨orbits.1,orbits.2.1,source.2.2⟩
  refine ⟨native,⟨?_,next⟩⟩
  exact ⟨⟨marked_tower_refined_source_literal_orbit_ENTIRE_positive_core_models _ next,
    valid.1.runtime.lift,valid.1.runtime.w,valid.1.runtime.options,valid.1.runtime.children⟩,
    valid.1.closed,valid.1.disk,next.2.2.1.1.2⟩

/-- Literal independent ordered R LRU, using the actual signed source miss.
Neither orbit cache nor the ordered M stock is consulted or updated. -/
noncomputable def markedTowerRefinedSourceLiteralOrderedRQuery {F G K V : Type}
    (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V) :
    FiniteWeightedTable MarkedTowerRefinedROrbitKey×MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V :=
  match markedTowerSourceMemoFind (m,J,sig) cache.ordered.rTables with
  | some table => (table,cache)
  | none =>
    let run := markedTowerRefinedSourceLiteralOrderedRCallerMiss m J sig cache.caller
    (run.1,{caller:=run.2,ordered:={cache.ordered with rTables:=markedTowerSourceMemoStore (m,J,sig) run.1 cache.ordered.rTables}})

/-- M queries preserve the full strict R model, using literal opposite-cache
retention established on the actual execution. -/
theorem marked_tower_refined_source_literal_ordered_M_ENTIRE_joint_execution
    {F G K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralOrderedCallerModels cache) :
    let run := markedTowerRefinedSourceLiteralOrderedMQuery m J sig cache
    MarkedTowerRefinedSourceLiteralOrderedMTableCorrect (m,J,sig) run.1 ∧
      MarkedTowerRefinedSourceLiteralOrderedCallerModels run.2 := by
  have source := marked_tower_refined_source_literal_ordered_M_ENTIRE_execution m J sig cache valid.1
  refine ⟨source.1,source.2,?_⟩
  rw [(marked_tower_refined_source_literal_ordered_M_ENTIRE_independent_state m J sig cache).1]
  exact valid.2

/-- The entire actual R LRU query preserves BOTH strict native ordered cache
models and every inherited caller model, including true signed R0. -/
theorem marked_tower_refined_source_literal_ordered_R_ENTIRE_execution
    {F G K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralOrderedCallerModels cache) :
    let run := markedTowerRefinedSourceLiteralOrderedRQuery m J sig cache
    MarkedTowerRefinedSourceLiteralOrderedRTableCorrect (m,J,sig) run.1 ∧
      MarkedTowerRefinedSourceLiteralOrderedCallerModels run.2 := by
  cases found : markedTowerSourceMemoFind (m,J,sig) cache.ordered.rTables with
  | some table =>
    have hit := marked_tower_source_memo_ENTIRE_find MarkedTowerRefinedSourceLiteralOrderedRTableCorrect
      (m,J,sig) cache.ordered.rTables valid.2 table found
    simp only [markedTowerRefinedSourceLiteralOrderedRQuery,found]
    exact ⟨hit,valid⟩
  | none =>
    have run := marked_tower_refined_source_literal_ordered_R_ENTIRE_caller_miss m J sig cache.caller valid.1.1
    simp only [markedTowerRefinedSourceLiteralOrderedRQuery,found]
    exact ⟨run.1,⟨run.2,valid.1.2⟩,marked_tower_source_memo_ENTIRE_store MarkedTowerRefinedSourceLiteralOrderedRTableCorrect
      (m,J,sig) _ _ valid.2 run.1⟩

theorem marked_tower_refined_source_literal_ordered_R_ENTIRE_independent_state
    {F G K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V) :
    let run := (markedTowerRefinedSourceLiteralOrderedRQuery m J sig cache).2
    run.ordered.mTables=cache.ordered.mTables ∧ run.caller.tt=cache.caller.tt ∧
      run.caller.orbits.dM=cache.caller.orbits.dM ∧ run.caller.orbits.dR=cache.caller.orbits.dR ∧
      run.caller.lift=cache.caller.lift ∧ run.caller.options=cache.caller.options ∧ run.caller.children=cache.caller.children := by
  unfold markedTowerRefinedSourceLiteralOrderedRQuery
  cases markedTowerSourceMemoFind (m,J,sig) cache.ordered.rTables <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A real independent ordered-R hit skips ALL literal level recursion,
FF writes, global helpers, opposite LRUs and inherited caller operations. -/
theorem marked_tower_refined_source_literal_ordered_R_ENTIRE_hit
    {F G K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V)
    (table : FiniteWeightedTable MarkedTowerRefinedROrbitKey)
    (hit : markedTowerSourceMemoFind (m,J,sig) cache.ordered.rTables=some table) :
    markedTowerRefinedSourceLiteralOrderedRQuery m J sig cache=(table,cache) := by
  simp only [markedTowerRefinedSourceLiteralOrderedRQuery,hit]

theorem marked_tower_refined_source_literal_ordered_R_ENTIRE_stored
    {F G K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V) :
    let run := markedTowerRefinedSourceLiteralOrderedRQuery m J sig cache
    markedTowerSourceMemoFind (m,J,sig) run.2.ordered.rTables=some run.1 := by
  cases found : markedTowerSourceMemoFind (m,J,sig) cache.ordered.rTables with
  | some table => simp only [markedTowerRefinedSourceLiteralOrderedRQuery,found]
  | none =>
    simp only [markedTowerRefinedSourceLiteralOrderedRQuery,found]
    exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_refined_source_literal_ordered_R_ENTIRE_repeat
    {F G K V : Type} (m J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V) :
    let run := markedTowerRefinedSourceLiteralOrderedRQuery m J sig cache
    markedTowerRefinedSourceLiteralOrderedRQuery m J sig run.2=(run.1,run.2) :=
  marked_tower_refined_source_literal_ordered_R_ENTIRE_hit m J sig _ _
    (marked_tower_refined_source_literal_ordered_R_ENTIRE_stored m J sig cache)


/-- Every raw scalar R key counts its original graph fiber through the
actual joint ordered/orbit caller invariant. -/
theorem marked_tower_refined_source_literal_ordered_R_ENTIRE_raw_graph_fiber
    {F G K V : Type} (m J sig : Nat) (word free : List Nat)
    (cache : MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralOrderedCallerModels cache) :
    weightedTableLookup (markedTowerRefinedSourceLiteralOrderedRQuery m J sig cache).1 (word,free)=
      if 0<m ∧ sig+J≤m-1 then (markedTowerRefinedCanonicalRawNamedCoefficient (m-1) sig J false
        markedTowerRefinedSourceLiteralRNamedPayload (word.map (fun degree => (degree,false))) free : Int) else 0 := by
  have run := marked_tower_refined_source_literal_ordered_R_ENTIRE_execution m J sig cache valid
  have same := marked_tower_source_table_ENTIRE_permutation_observation
    (markedTowerRefinedSourceLiteralOrderedRQuery m J sig cache).1 (markedTowerRefinedOriginalRNamedStock m J sig)
    run.1 (fun key => if key=(word,free) then 1 else 0)
  exact same.trans (marked_tower_refined_original_R_named_stock_ENTIRE_lookup m J sig word free)

theorem marked_tower_refined_original_R_named_stock_ENTIRE_physical_consumer
    (m J sig : Nat) (consume : MarkedTowerRefinedROrbitKey → Int) :
    weightedTableObservation (markedTowerRefinedOriginalRNamedStock m J sig) consume=
      if 0<m ∧ sig+J≤m-1 then
        ((levelMarkedFlatGraphListing (levelNumericInputListing (m-1) sig J false)
          (levelNumericInputEntry (m-1) sig J false) (fun a => LevelNumericInputMark a ∨ LevelNumericInputChild a)
          (levelNumericInputReturn (m-1) sig J false)).elements.map
            (fun graph => consume (markedTowerOriginalRefinedRNamedKey m J sig graph))).sum else 0 := by
  unfold markedTowerRefinedOriginalRNamedStock
  split
  · rw [weighted_table_coalesce_observation]
    simp only [weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul]
  · rfl

/-- END-TO-END actual independent ordered R source/cache: every original
graph consumer, the exact own-cache store and the full joint caller model. -/
theorem marked_tower_refined_source_literal_ordered_R_ENTIRE_physical_consumer
    {F G K V : Type} (m J sig : Nat) (consume : MarkedTowerRefinedROrbitKey → Int)
    (cache : MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralOrderedCallerModels cache) :
    let run := markedTowerRefinedSourceLiteralOrderedRQuery m J sig cache
    weightedTableObservation run.1 consume=
      (if 0<m ∧ sig+J≤m-1 then
        ((levelMarkedFlatGraphListing (levelNumericInputListing (m-1) sig J false)
          (levelNumericInputEntry (m-1) sig J false) (fun a => LevelNumericInputMark a ∨ LevelNumericInputChild a)
          (levelNumericInputReturn (m-1) sig J false)).elements.map
            (fun graph => consume (markedTowerOriginalRefinedRNamedKey m J sig graph))).sum else 0) ∧
      MarkedTowerRefinedSourceLiteralOrderedCallerModels run.2 ∧
      markedTowerSourceMemoFind (m,J,sig) run.2.ordered.rTables=some run.1 := by
  have run := marked_tower_refined_source_literal_ordered_R_ENTIRE_execution m J sig cache valid
  exact ⟨(marked_tower_source_table_ENTIRE_permutation_observation _ _ run.1 consume).trans
    (marked_tower_refined_original_R_named_stock_ENTIRE_physical_consumer m J sig consume),run.2,
    marked_tower_refined_source_literal_ordered_R_ENTIRE_stored m J sig cache⟩

theorem marked_tower_refined_source_literal_ordered_R_ENTIRE_cold_physical_consumer
    (F G K V : Type) (m J sig : Nat) (consume : MarkedTowerRefinedROrbitKey → Int) :
    let run := markedTowerRefinedSourceLiteralOrderedRQuery m J sig
      (markedTowerRefinedSourceLiteralOrderedCallerCold F G K V)
    weightedTableObservation run.1 consume=
      (if 0<m ∧ sig+J≤m-1 then
        ((levelMarkedFlatGraphListing (levelNumericInputListing (m-1) sig J false)
          (levelNumericInputEntry (m-1) sig J false) (fun a => LevelNumericInputMark a ∨ LevelNumericInputChild a)
          (levelNumericInputReturn (m-1) sig J false)).elements.map
            (fun graph => consume (markedTowerOriginalRefinedRNamedKey m J sig graph))).sum else 0) ∧
      MarkedTowerRefinedSourceLiteralOrderedCallerModels run.2 ∧
      markedTowerSourceMemoFind (m,J,sig) run.2.ordered.rTables=some run.1 :=
  marked_tower_refined_source_literal_ordered_R_ENTIRE_physical_consumer m J sig consume _
    (marked_tower_refined_source_literal_ordered_ENTIRE_cold_models F G K V)

/-- Strict native M consumers retain the complete joint R model too. -/
theorem marked_tower_refined_source_literal_ordered_M_ENTIRE_joint_physical_consumer
    {F G K V : Type} (m J sig : Nat) (consume : MarkedTowerRefinedMOrbitKey → Int)
    (cache : MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralOrderedCallerModels cache) :
    let run := markedTowerRefinedSourceLiteralOrderedMQuery m J sig cache
    weightedTableObservation run.1 consume=
      (if sig+J+1≤m then
        ((levelMarkedFlatGraphListing (levelNumericInputListing m sig J true)
          (levelNumericInputEntry m sig J true) (fun a => LevelNumericInputMark a ∨ LevelNumericInputChild a)
          (levelNumericInputReturn m sig J true)).elements.map
            (fun graph => consume (markedTowerOriginalRefinedMNamedKey m J sig graph))).sum else 0) ∧
      MarkedTowerRefinedSourceLiteralOrderedCallerModels run.2 ∧
      markedTowerSourceMemoFind (m,J,sig) run.2.ordered.mTables=some run.1 := by
  have counted := marked_tower_refined_source_literal_ordered_M_ENTIRE_physical_consumer m J sig consume cache valid.1
  exact ⟨counted.1,(marked_tower_refined_source_literal_ordered_M_ENTIRE_joint_execution m J sig cache valid).2,counted.2.2⟩

/-- Positive R execution retains every foreign FF row. The separate zero
case instead keeps its actual negative-key store. -/
theorem marked_tower_refined_source_literal_R_table_ENTIRE_positive_FF_foreign_retention
    {K V : Type} (m J sig : Nat) (positive : 0<m)
    (cache : MarkedTowerRefinedSourceLiteralSignedContext K V)
    (valid : MarkedTowerRefinedSourceLiteralSignedFFModels cache.1) :
    markedTowerRefinedShapeFFForeignView (markedTowerRefinedSourceLiteralRTableMiss m J sig cache).2.1=
      markedTowerRefinedShapeFFForeignView cache.1 := by
  change markedTowerRefinedShapeFFForeignView
    (markedTowerRefinedSourceLiteralSignedLevelSource ((m:Int)-1,(sig:Int),(J:Int),false) cache).2.1=_
  rw [marked_tower_refined_source_literal_R_table_ENTIRE_positive_dispatch m J sig positive]
  exact (marked_tower_refined_source_literal_assembly_ENTIRE_level_dictionary (m-1) sig J false cache valid.1).2.2

/-- The actual R0 miss leaves all seven helpers untouched and stores its
original negative FF key; this is independent of both orbit arrays. -/
theorem marked_tower_refined_source_literal_R_table_ENTIRE_zero_state
    {K V : Type} (J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralSignedContext K V)
    (valid : MarkedTowerRefinedSourceLiteralSignedFFModels cache.1) :
    let run := markedTowerRefinedSourceLiteralRTableMiss 0 J sig cache
    run.1=[] ∧ markedTowerRefinedSourceRawSignedLevelFind (-1,(sig:Int),(J:Int),false) run.2.1=some [] ∧ run.2.2=cache.2 := by
  have negative : ¬MarkedTowerRefinedSourceRawSignedNonnegative (-1,(sig:Int),(J:Int),false) := by
    unfold MarkedTowerRefinedSourceRawSignedNonnegative
    dsimp only
    omega
  have invalid := marked_tower_refined_source_literal_assembly_ENTIRE_invalid_cached
    ⟨(-1,(sig:Int),(J:Int),false),negative⟩ cache.1 valid
  have stored := marked_tower_refined_source_raw_signed_ENTIRE_invalid_stored
    ⟨(-1,(sig:Int),(J:Int),false),negative⟩ cache.1
  dsimp only at invalid stored
  rw [invalid.1] at stored
  have zeroLevel : ((0:Nat):Int)-1=(-1:Int) := by decide
  simp only [markedTowerRefinedSourceLiteralRTableMiss,markedTowerRefinedSourceLiteralSignedLevelSource,
    zeroLevel,dite_eq_right negative]
  rw [invalid.1]
  refine ⟨rfl,?_,trivial⟩
  unfold markedTowerRefinedSourceRawSignedLevelFind
  rw [dite_eq_right negative]
  exact stored

/-- On a genuine ordered R0 miss BOTH original cache keys are installed,
with ordered M, BOTH orbit arrays and unrelated caller stocks retained. -/
theorem marked_tower_refined_source_literal_ordered_R_ENTIRE_zero_miss_both_keys
    {F G K V : Type} (J sig : Nat) (cache : MarkedTowerRefinedSourceLiteralOrderedCallerContext F G K V)
    (valid : MarkedTowerRefinedSourceLiteralOrderedCallerModels cache)
    (absent : markedTowerSourceMemoFind (0,J,sig) cache.ordered.rTables=none) :
    let run := markedTowerRefinedSourceLiteralOrderedRQuery 0 J sig cache
    run.1=[] ∧ markedTowerSourceMemoFind (0,J,sig) run.2.ordered.rTables=some [] ∧
      markedTowerRefinedSourceRawSignedLevelFind (-1,(sig:Int),(J:Int),false) run.2.caller.orbits.ff=some [] ∧
      run.2.caller.helpers=cache.caller.helpers := by
  have zero := marked_tower_refined_source_literal_R_table_ENTIRE_zero_state J sig
    (cache.caller.orbits.ff,cache.caller.helpers) valid.1.1.2.2.2
  dsimp only at zero
  simp only [markedTowerRefinedSourceLiteralOrderedRQuery,absent,markedTowerRefinedSourceLiteralOrderedRCallerMiss]
  rw [zero.1]
  exact ⟨rfl,marked_tower_source_memo_ENTIRE_stored_find _ _ _,zero.2.1,zero.2.2⟩

end ReducibleFlow.Formal


/-! FR630: literal unrefined class kernels, local caches and original physical transition. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Literal zero/positive cell weight in the unrefined source branch. -/
def markedTowerPlainSourceCellWeight (targets : Nat) (old : Bool) (cell : Bool×Bool) : Nat :=
  if old then 2^targets else if cell.1 then 2^targets-1 else 1

theorem marked_tower_plain_source_cls_ENTIRE_cell_weight
    (targets : Nat) (old eligible : Bool) (cell : LayerPlainProductionCell targets old eligible) :
    markedTowerPlainSourceCellWeight targets old cell.val=layerNumericPlainCellCoefficient targets old eligible cell.val := by
  have member := (layer_plain_production_cells_support targets old eligible cell.val).mpr cell.property
  rcases cell with ⟨⟨positive,returns⟩,allowed⟩
  cases targets <;> cases old <;> cases eligible <;> cases positive <;> cases returns <;>
    simp_all [markedTowerPlainSourceCellWeight,layerNumericPlainCellCoefficient,layerPlainProductionCells]

def markedTowerPlainSourceClassInsert (tag : Bool) (count : Nat) : List (Bool×Nat) → List (Bool×Nat)
  | [] => [(tag,count)]
  | row::rows => if row.1=tag then (tag,row.2+count)::rows else row::markedTowerPlainSourceClassInsert tag count rows

theorem marked_tower_plain_source_cls_ENTIRE_insert_lookup
    (tag wanted : Bool) (count : Nat) (classes : List (Bool×Nat)) :
    layerPlainProductionClassLookup (markedTowerPlainSourceClassInsert tag count classes) wanted=
      layerPlainProductionClassLookup classes wanted+(if tag=wanted then count else 0) := by
  induction classes with
  | nil => simp [markedTowerPlainSourceClassInsert,layerPlainProductionClassLookup]
  | cons row rows ih =>
    by_cases same : row.1=tag
    · simp only [markedTowerPlainSourceClassInsert,ite_eq_left same,layerPlainProductionClassLookup,List.map_cons,List.sum_cons]
      by_cases hit : tag=wanted <;> simp [same,hit,Nat.add_assoc,Nat.add_comm]
    · simp only [markedTowerPlainSourceClassInsert,ite_eq_right same,layerPlainProductionClassLookup,List.map_cons,List.sum_cons] at *
      rw [ih,Nat.add_assoc]

structure MarkedTowerPlainSourceClassRowState where
  weight : Nat
  shots : Nat
  classes : List (Bool×Nat)

def markedTowerPlainSourceClassRowStep (targets : Nat) (old : Bool)
    (state : MarkedTowerPlainSourceClassRowState) (entry : (Bool×Bool)×Nat) : MarkedTowerPlainSourceClassRowState :=
  if entry.2=0 then state else
    ⟨state.weight*markedTowerPlainSourceCellWeight targets old entry.1^entry.2,
      state.shots+bitValue entry.1.2*entry.2,
      markedTowerPlainSourceClassInsert entry.1.1 entry.2 state.classes⟩

def markedTowerPlainSourceClassRowLoop (targets : Nat) (old : Bool) :
    List ((Bool×Bool)×Nat) → MarkedTowerPlainSourceClassRowState → MarkedTowerPlainSourceClassRowState
  | [],state => state
  | entry::entries,state => markedTowerPlainSourceClassRowLoop targets old entries
      (markedTowerPlainSourceClassRowStep targets old state entry)

theorem marked_tower_plain_source_cls_ENTIRE_zip_weight
    (targets : Nat) (old : Bool) (entries : List ((Bool×Bool)×Nat)) (state : MarkedTowerPlainSourceClassRowState) :
    (markedTowerPlainSourceClassRowLoop targets old entries state).weight=
      state.weight*(entries.map (fun entry => markedTowerPlainSourceCellWeight targets old entry.1^entry.2)).prod := by
  induction entries generalizing state with
  | nil => simp [markedTowerPlainSourceClassRowLoop]
  | cons entry entries ih =>
    rw [markedTowerPlainSourceClassRowLoop,ih]
    by_cases zero : entry.2=0 <;> simp [markedTowerPlainSourceClassRowStep,zero,Nat.mul_assoc]

theorem marked_tower_plain_source_cls_ENTIRE_zip_shots
    (targets : Nat) (old : Bool) (entries : List ((Bool×Bool)×Nat)) (state : MarkedTowerPlainSourceClassRowState) :
    (markedTowerPlainSourceClassRowLoop targets old entries state).shots=
      state.shots+(entries.map (fun entry => bitValue entry.1.2*entry.2)).sum := by
  induction entries generalizing state with
  | nil => simp [markedTowerPlainSourceClassRowLoop]
  | cons entry entries ih =>
    rw [markedTowerPlainSourceClassRowLoop,ih]
    by_cases zero : entry.2=0 <;> simp [markedTowerPlainSourceClassRowStep,zero,Nat.add_assoc]

theorem marked_tower_plain_source_cls_ENTIRE_zip_classes
    (targets : Nat) (old : Bool) (entries : List ((Bool×Bool)×Nat)) (state : MarkedTowerPlainSourceClassRowState) (positive : Bool) :
    layerPlainProductionClassLookup (markedTowerPlainSourceClassRowLoop targets old entries state).classes positive=
      layerPlainProductionClassLookup state.classes positive+
        (entries.map (fun entry => if entry.1.1=positive then entry.2 else 0)).sum := by
  induction entries generalizing state with
  | nil => simp [markedTowerPlainSourceClassRowLoop]
  | cons entry entries ih =>
    rw [markedTowerPlainSourceClassRowLoop,ih]
    by_cases zero : entry.2=0
    · simp [markedTowerPlainSourceClassRowStep,zero]
    · simp only [markedTowerPlainSourceClassRowStep,ite_eq_right zero,
        marked_tower_plain_source_cls_ENTIRE_insert_lookup,List.map_cons,List.sum_cons,Nat.add_assoc]

/-- The actual weak-composition stream and zip(cells,cnt) loop. The newcl
list retains the source insertion order and all collisions across return bits. -/
noncomputable def markedTowerPlainSourceLiteralOneClass (total targets : Nat) (old eligible : Bool) :
    FiniteWeightedTable LayerPlainProductionClassKey :=
  (numericCompositionRowListing total (layerPlainProductionCellListing targets old eligible)).elements.map (fun parts =>
    let run := markedTowerPlainSourceClassRowLoop targets old
      ((layerPlainProductionCells targets old eligible).zip parts.val)
      ⟨numericSequentialMultinomial total parts.val,0,[]⟩
    ((run.classes,run.shots),(run.weight : Int)))

noncomputable def markedTowerPlainSourceExecutedClassRow (total targets : Nat) (old eligible : Bool)
    (row : LayerPlainPrunedRow total targets old eligible) : LayerPlainProductionClassKey×Int :=
  let entries := (layerPlainProductionCellListing targets old eligible).elements.map
    (fun cell => (cell.val,(row.val cell).val))
  let run := markedTowerPlainSourceClassRowLoop targets old entries
    ⟨numericSequentialMultinomial total (numericPopulationParts total (layerPlainProductionCellListing targets old eligible) row).val,0,[]⟩
  ((run.classes,run.shots),(run.weight : Int))

theorem marked_tower_plain_source_cls_ENTIRE_row_entries_zip
    (total targets : Nat) (old eligible : Bool) (row : LayerPlainPrunedRow total targets old eligible) :
    (layerPlainProductionCellListing targets old eligible).elements.map (fun cell => (cell.val,(row.val cell).val))=
      (layerPlainProductionCells targets old eligible).zip
        (numericPopulationParts total (layerPlainProductionCellListing targets old eligible) row).val := by
  rw [←layer_plain_production_cell_listing_values targets old eligible]
  change _ = ((layerPlainProductionCellListing targets old eligible).elements.map Subtype.val).zip
    ((layerPlainProductionCellListing targets old eligible).elements.map (fun cell => (row.val cell).val))
  exact List.zip_map' |>.symm

theorem marked_tower_plain_source_cls_ENTIRE_literal_rows
    (total targets : Nat) (old eligible : Bool) :
    markedTowerPlainSourceLiteralOneClass total targets old eligible=
      (numericPopulationRowListing total (layerPlainProductionCellListing targets old eligible)).elements.map
        (markedTowerPlainSourceExecutedClassRow total targets old eligible) := by
  simp only [markedTowerPlainSourceLiteralOneClass,numericPopulationRowListing,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro parts _
  have original := congrArg Subtype.val (numeric_composition_population_inverse total
    (layerPlainProductionCellListing targets old eligible) parts)
  simp only [markedTowerPlainSourceExecutedClassRow,marked_tower_plain_source_cls_ENTIRE_row_entries_zip,original]

/-- Joint plain population readout, with all return increments retained. -/
abbrev MarkedTowerPlainPopulationObservation := (Bool → Nat)×Nat

def markedTowerPlainSourceInterpret (key : LayerPlainProductionClassKey) : MarkedTowerPlainPopulationObservation :=
  (layerPlainProductionClassLookup key.1,key.2)

def markedTowerPlainPopulationAdd (a b : MarkedTowerPlainPopulationObservation) : MarkedTowerPlainPopulationObservation :=
  (fun positive => a.1 positive+b.1 positive,a.2+b.2)

def markedTowerPlainSourceJoin (a b : LayerPlainProductionClassKey) : LayerPlainProductionClassKey :=
  (a.1++b.1,a.2+b.2)

theorem marked_tower_plain_source_cls_ENTIRE_join_interpretation (a b : LayerPlainProductionClassKey) :
    markedTowerPlainSourceInterpret (markedTowerPlainSourceJoin a b)=
      markedTowerPlainPopulationAdd (markedTowerPlainSourceInterpret a) (markedTowerPlainSourceInterpret b) := by
  apply Prod.ext
  · funext positive;exact layer_plain_production_class_lookup_append _ _ _
  · rfl

def markedTowerPlainSourceNativeRowObservation (total targets : Nat) (old eligible : Bool)
    (row : LayerPlainPrunedRow total targets old eligible) : MarkedTowerPlainPopulationObservation :=
  (fun positive => (layerPlainPrunedVector total targets old eligible row (positive,false)).val+
      (layerPlainPrunedVector total targets old eligible row (positive,true)).val,
    (layerPlainPrunedVector total targets old eligible row (false,true)).val+
      (layerPlainPrunedVector total targets old eligible row (true,true)).val)


theorem marked_tower_plain_source_cls_ENTIRE_row_sum
    (total targets : Nat) (old eligible : Bool) (row : LayerPlainPrunedRow total targets old eligible)
    (observe : Bool×Bool → Nat) :
    ((layerPlainProductionCellListing targets old eligible).elements.map
      (fun cell => (row.val cell).val*observe cell.val)).sum=
      (layerOutgoingCellClasses.elements.map (fun cell =>
        (layerPlainPrunedVector total targets old eligible row cell).val*observe cell)).sum := by
  rw [layer_plain_pruned_parts_sum targets old eligible
    (fun cell => (layerPlainPrunedVector total targets old eligible row cell).val*observe cell)
    (by intro cell absent;rw [layer_plain_pruned_vector_zero total targets old eligible row cell absent,Nat.zero_mul])]
  rw [←layer_plain_production_cell_listing_values targets old eligible,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro cell _
  dsimp only [Function.comp_def]
  rw [layer_plain_pruned_vector_at]

theorem marked_tower_plain_source_cls_ENTIRE_executed_row_weight
    (total targets : Nat) (old eligible : Bool) (row : LayerPlainPrunedRow total targets old eligible) :
    (markedTowerPlainSourceExecutedClassRow total targets old eligible row).2=
      (layerPlainPrunedRowCoefficient total targets old eligible row : Int) := by
  unfold markedTowerPlainSourceExecutedClassRow
  dsimp only
  rw [marked_tower_plain_source_cls_ENTIRE_zip_weight]
  simp only [List.map_map,Function.comp_def]
  apply congrArg Int.ofNat
  apply congrArg (fun product : Nat => numericSequentialMultinomial total
    (numericPopulationParts total (layerPlainProductionCellListing targets old eligible) row).val*product)
  apply congrArg List.prod
  apply List.map_congr_left
  intro cell _
  rw [marked_tower_plain_source_cls_ENTIRE_cell_weight]

theorem marked_tower_plain_source_cls_ENTIRE_executed_row_observation
    (total targets : Nat) (old eligible : Bool) (row : LayerPlainPrunedRow total targets old eligible) :
    markedTowerPlainSourceInterpret (markedTowerPlainSourceExecutedClassRow total targets old eligible row).1=
      markedTowerPlainSourceNativeRowObservation total targets old eligible row := by
  apply Prod.ext
  · funext positive
    change layerPlainProductionClassLookup (markedTowerPlainSourceClassRowLoop targets old _ _).classes positive=_
    rw [marked_tower_plain_source_cls_ENTIRE_zip_classes]
    simp only [layerPlainProductionClassLookup,List.map_nil,List.sum_nil,Nat.zero_add,List.map_map,Function.comp_def]
    have counted := marked_tower_plain_source_cls_ENTIRE_row_sum total targets old eligible row
      (fun cell => if cell.1=positive then 1 else 0)
    have point : ∀ cell : LayerPlainProductionCell targets old eligible,
        (if cell.val.1=positive then (row.val cell).val else 0)=
          (row.val cell).val*(if cell.val.1=positive then 1 else 0) := by
      intro cell;by_cases same : cell.val.1=positive <;> simp [same]
    rw [congrArg List.sum (List.map_congr_left (fun cell _ => point cell)),counted]
    cases positive <;> simp [markedTowerPlainSourceNativeRowObservation,layerOutgoingCellClasses,productListing,listProduct,boolListing]
  · change (markedTowerPlainSourceClassRowLoop targets old _ _).shots=_
    rw [marked_tower_plain_source_cls_ENTIRE_zip_shots]
    simp only [Nat.zero_add,List.map_map,Function.comp_def]
    have counted := marked_tower_plain_source_cls_ENTIRE_row_sum total targets old eligible row
      (fun cell => bitValue cell.2)
    have reversed : ((layerPlainProductionCellListing targets old eligible).elements.map
        (fun cell => bitValue cell.val.2*(row.val cell).val)).sum=
        ((layerPlainProductionCellListing targets old eligible).elements.map
          (fun cell => (row.val cell).val*bitValue cell.val.2)).sum := by
      apply congrArg List.sum;apply List.map_congr_left;intro cell _;exact Nat.mul_comm _ _
    rw [reversed,counted]
    simp [markedTowerPlainSourceNativeRowObservation,layerOutgoingCellClasses,productListing,listProduct,boolListing,bitValue]

/-- Complete literal single-class loop equals the independent native
population-row count for every joint outgoing-class/return observation. -/
theorem marked_tower_plain_source_cls_ENTIRE_one_class_observation
    (total targets : Nat) (old eligible : Bool) (observe : MarkedTowerPlainPopulationObservation → Int) :
    weightedTableObservation (markedTowerPlainSourceLiteralOneClass total targets old eligible)
      (fun key => observe (markedTowerPlainSourceInterpret key))=
      ((numericPopulationRowListing total (layerPlainProductionCellListing targets old eligible)).elements.map
        (fun row => (layerPlainPrunedRowCoefficient total targets old eligible row : Int)*
          observe (markedTowerPlainSourceNativeRowObservation total targets old eligible row))).sum := by
  rw [marked_tower_plain_source_cls_ENTIRE_literal_rows]
  simp only [weightedTableObservation,List.map_map,Function.comp_def,
    marked_tower_plain_source_cls_ENTIRE_executed_row_weight,marked_tower_plain_source_cls_ENTIRE_executed_row_observation]

noncomputable def markedTowerPlainSourceClsStep (targets : Nat) (eligible : Bool)
    (entry : Bool×Nat) (outs : FiniteWeightedTable LayerPlainProductionClassKey) : FiniteWeightedTable LayerPlainProductionClassKey :=
  weightedTableBind (markedTowerPlainSourceLiteralOneClass entry.2 targets entry.1 eligible)
    (fun current => weightedTablePushforward (fun previous => markedTowerPlainSourceJoin previous current) outs)

noncomputable def markedTowerPlainSourceClsLoop (targets : Nat) (eligible : Bool) :
    List (Bool×Nat) → FiniteWeightedTable LayerPlainProductionClassKey → FiniteWeightedTable LayerPlainProductionClassKey
  | [],outs => outs
  | entry::entries,outs => markedTowerPlainSourceClsLoop targets eligible entries (markedTowerPlainSourceClsStep targets eligible entry outs)

noncomputable def markedTowerPlainSourceCls (targets : Nat) (eligible : Bool) (classes : List (Bool×Nat)) :
    FiniteWeightedTable LayerPlainProductionClassKey :=
  markedTowerPlainSourceClsLoop targets eligible classes [(([],0),1)]


theorem marked_tower_plain_source_cls_ENTIRE_raw_composition_rows
    (total targets : Nat) (old eligible : Bool) :
    markedTowerPlainSourceLiteralOneClass total targets old eligible=
      (numericWeakCompositions (layerPlainProductionCells targets old eligible).length total).map (fun parts =>
        let run := markedTowerPlainSourceClassRowLoop targets old
          ((layerPlainProductionCells targets old eligible).zip parts)
          ⟨numericSequentialMultinomial total parts,0,[]⟩
        ((run.classes,run.shots),(run.weight : Int))) := by
  have size := congrArg List.length (layer_plain_production_cell_listing_values targets old eligible)
  simp only [List.length_map] at size
  let write : List Nat → LayerPlainProductionClassKey×Int := fun parts =>
    let run := markedTowerPlainSourceClassRowLoop targets old ((layerPlainProductionCells targets old eligible).zip parts)
      ⟨numericSequentialMultinomial total parts,0,[]⟩
    ((run.classes,run.shots),(run.weight : Int))
  change ((numericWeakCompositions (layerPlainProductionCellListing targets old eligible).elements.length total).attach.map
    (fun parts => write parts.val))=(numericWeakCompositions (layerPlainProductionCells targets old eligible).length total).map write
  exact (List.attach_map_val (f:=write)).trans
    (congrArg (List.map write) (congrArg (fun n => numericWeakCompositions n total) size))

theorem marked_tower_plain_source_cls_ENTIRE_zero_class
    (targets : Nat) (old eligible : Bool) :
    markedTowerPlainSourceLiteralOneClass 0 targets old eligible=[(([],0),1)] := by
  rw [marked_tower_plain_source_cls_ENTIRE_raw_composition_rows]
  cases targets <;> cases old <;> cases eligible <;>
    simp [layerPlainProductionCells,numericWeakCompositions,
      markedTowerPlainSourceClassRowLoop,markedTowerPlainSourceClassRowStep,numericSequentialMultinomial,binomial_zero_column]

theorem marked_tower_plain_source_cls_ENTIRE_zero_step
    (targets : Nat) (eligible old : Bool) (outs : FiniteWeightedTable LayerPlainProductionClassKey) :
    markedTowerPlainSourceClsStep targets eligible (old,0) outs=outs := by
  rw [markedTowerPlainSourceClsStep,marked_tower_plain_source_cls_ENTIRE_zero_class]
  simp only [weightedTableBind,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    weightedTableScale,weightedTablePushforward,List.map_map,Function.comp_def,Int.one_mul]
  calc
    _=outs.map id := List.map_congr_left (by
      rintro ⟨⟨classes,shots⟩,weight⟩ _
      simp only [markedTowerPlainSourceJoin,List.append_nil,Nat.add_zero,id_eq])
    _=outs := List.map_id outs

/-- The actual sparse old-class list can omit zero populations without
changing the literal source output, including its unmerged newcl tuples. -/
theorem marked_tower_plain_source_cls_ENTIRE_canonical_two_steps
    (populations : Bool → Nat) (targets : Nat) (eligible : Bool) :
    markedTowerPlainSourceCls targets eligible (layerPlainProductionClassList populations)=
      markedTowerPlainSourceClsStep targets eligible (true,populations true)
        (markedTowerPlainSourceClsStep targets eligible (false,populations false) [(([],0),1)]) := by
  unfold markedTowerPlainSourceCls layerPlainProductionClassList
  by_cases zero : populations false=0 <;> by_cases one : populations true=0 <;>
    simp only [zero,one,ite_true,ite_false,List.nil_append,List.singleton_append,
      markedTowerPlainSourceClsLoop,marked_tower_plain_source_cls_ENTIRE_zero_step]

/-- BOTH native Boolean-row coordinates; no choice of representative or
source inverse defines this map. -/
def markedTowerPlainSourceTwoRowLabels (populations : Bool → Nat) (targets : Nat) (eligible : Bool) :
    LabelIso (LayerPlainProductionClassRows populations targets eligible)
      (LayerPlainPrunedRow (populations false) targets false eligible×LayerPlainPrunedRow (populations true) targets true eligible) where
  forward rows := (rows false,rows true)
  backward pair := fun positive => match positive with | false => pair.1 | true => pair.2
  left_inverse := by intro rows;funext positive;cases positive <;> rfl
  right_inverse := fun _ => rfl


theorem marked_tower_plain_source_cls_ENTIRE_add_zero (population : MarkedTowerPlainPopulationObservation) :
    markedTowerPlainPopulationAdd (markedTowerPlainSourceInterpret ([],0)) population=population := by
  apply Prod.ext
  · funext positive;simp [markedTowerPlainPopulationAdd,markedTowerPlainSourceInterpret,layerPlainProductionClassLookup]
  · simp [markedTowerPlainPopulationAdd,markedTowerPlainSourceInterpret]

theorem marked_tower_plain_source_cls_ENTIRE_step_observation
    (targets : Nat) (eligible : Bool) (entry : Bool×Nat)
    (outs : FiniteWeightedTable LayerPlainProductionClassKey) (observe : MarkedTowerPlainPopulationObservation → Int) :
    weightedTableObservation (markedTowerPlainSourceClsStep targets eligible entry outs)
      (fun key => observe (markedTowerPlainSourceInterpret key))=
      weightedTableObservation outs (fun previous =>
        ((numericPopulationRowListing entry.2 (layerPlainProductionCellListing targets entry.1 eligible)).elements.map
          (fun row => (layerPlainPrunedRowCoefficient entry.2 targets entry.1 eligible row : Int)*
            observe (markedTowerPlainPopulationAdd (markedTowerPlainSourceInterpret previous)
              (markedTowerPlainSourceNativeRowObservation entry.2 targets entry.1 eligible row)))).sum) := by
  rw [markedTowerPlainSourceClsStep,weighted_table_bind_observation]
  simp only [weighted_table_pushforward_observation,marked_tower_plain_source_cls_ENTIRE_join_interpretation]
  rw [marked_tower_refined_source_terminal_ENTIRE_observation_exchange]
  apply weighted_table_observation_congr
  intro previous
  exact marked_tower_plain_source_cls_ENTIRE_one_class_observation entry.2 targets entry.1 eligible
    (fun current => observe (markedTowerPlainPopulationAdd (markedTowerPlainSourceInterpret previous) current))

theorem marked_tower_plain_source_cls_ENTIRE_native_row_output
    (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (rows : LayerPlainProductionClassRows populations targets eligible) :
    markedTowerPlainSourceInterpret (layerPlainProductionClassOutputKey populations targets eligible rows)=
      markedTowerPlainPopulationAdd
        (markedTowerPlainSourceNativeRowObservation (populations false) targets false eligible (rows false))
        (markedTowerPlainSourceNativeRowObservation (populations true) targets true eligible (rows true)) := by
  apply Prod.ext
  · funext positive
    change layerPlainProductionClassLookup (layerPlainProductionClassList _) positive=_
    rw [layer_plain_production_class_lookup]
    simp only [layerPlainProductionClassOutput,layerPlainProductionClassRowCount,
      markedTowerPlainSourceNativeRowObservation,markedTowerPlainPopulationAdd,Nat.add_assoc]
  · simp only [markedTowerPlainSourceInterpret,layerPlainProductionClassOutputKey,
      layerPlainProductionClassReturnIncrement,layerPlainProductionClassRowCount,
      markedTowerPlainSourceNativeRowObservation,markedTowerPlainPopulationAdd,Nat.add_assoc]

/-- The literal sparse _cls stream and native Boolean class compiler agree
for EVERY joint signed continuation, including both zero-count boundaries. -/
theorem marked_tower_plain_source_cls_ENTIRE_native_observation
    (populations : Bool → Nat) (targets : Nat) (eligible : Bool) (observe : MarkedTowerPlainPopulationObservation → Int) :
    weightedTableObservation (markedTowerPlainSourceCls targets eligible (layerPlainProductionClassList populations))
      (fun key => observe (markedTowerPlainSourceInterpret key))=
      weightedTableObservation (layerPlainProductionClassTable populations targets eligible)
        (fun key => observe (markedTowerPlainSourceInterpret key)) := by
  rw [marked_tower_plain_source_cls_ENTIRE_canonical_two_steps,
    marked_tower_plain_source_cls_ENTIRE_step_observation]
  have first := marked_tower_plain_source_cls_ENTIRE_step_observation targets eligible (false,populations false)
    [(([],0),1)] (fun previous =>
      ((numericPopulationRowListing (populations true) (layerPlainProductionCellListing targets true eligible)).elements.map
        (fun row => (layerPlainPrunedRowCoefficient (populations true) targets true eligible row : Int)*
          observe (markedTowerPlainPopulationAdd previous
            (markedTowerPlainSourceNativeRowObservation (populations true) targets true eligible row)))).sum)
  rw [first]
  conv =>
    lhs
    simp only [weightedTableObservation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.one_mul,
      Int.add_zero,marked_tower_plain_source_cls_ENTIRE_add_zero]
  rw [layer_plain_production_class_table_observation]
  have moved := weighted_sum_relabel_integer (layerPlainProductionClassRowsListing populations targets eligible)
    (productListing (numericPopulationRowListing (populations false) (layerPlainProductionCellListing targets false eligible))
      (numericPopulationRowListing (populations true) (layerPlainProductionCellListing targets true eligible)))
    (markedTowerPlainSourceTwoRowLabels populations targets eligible)
    (fun rows => (layerPlainProductionClassCoefficient populations targets eligible rows : Int)*
      observe (markedTowerPlainSourceInterpret (layerPlainProductionClassOutputKey populations targets eligible rows)))
    (fun pair => (layerPlainPrunedRowCoefficient (populations false) targets false eligible pair.1 : Int)*
      (layerPlainPrunedRowCoefficient (populations true) targets true eligible pair.2 : Int)*
      observe (markedTowerPlainPopulationAdd
        (markedTowerPlainSourceNativeRowObservation (populations false) targets false eligible pair.1)
        (markedTowerPlainSourceNativeRowObservation (populations true) targets true eligible pair.2))) (by
      intro rows
      rw [marked_tower_plain_source_cls_ENTIRE_native_row_output]
      simp only [layerPlainProductionClassCoefficient,boolListing,List.map_cons,List.map_nil,List.prod_cons,
        List.prod_nil,Nat.mul_one,Int.natCast_mul,markedTowerPlainSourceTwoRowLabels])
  rw [moved,weighted_product_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro previous _
  rw [←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro current _
  exact Int.mul_assoc _ _ _ |>.symm


def markedTowerPlainPopulationKey (population : MarkedTowerPlainPopulationObservation) : LayerPlainProductionClassKey :=
  (layerPlainProductionClassList population.1,population.2)

theorem marked_tower_plain_source_both_ENTIRE_key_observation (previous older : LayerPlainProductionClassKey) :
    layerPlainProductionBothClassKey previous older=
      markedTowerPlainPopulationKey (markedTowerPlainPopulationAdd
        (markedTowerPlainSourceInterpret previous) (markedTowerPlainSourceInterpret older)) := rfl

/-- Actual inner _cls streams feed _both_cls. Equal merged keys are added
in first-occurrence source order; only final zero rows are filtered. -/
noncomputable def markedTowerPlainSourceBoth (previous older : List (Bool×Nat))
    (tU tNP : Nat) (previousReturn olderReturn : Bool) : FiniteWeightedTable LayerPlainProductionClassKey :=
  weightedTableRemoveZeros (markedTowerSourceOrderedCellLoop 1
    (weightedTableBind (markedTowerPlainSourceCls tU previousReturn previous) (fun first =>
      weightedTablePushforward (layerPlainProductionBothClassKey first)
        (markedTowerPlainSourceCls (tU+tNP) olderReturn older))) [])

theorem marked_tower_plain_native_both_ENTIRE_nested_tables
    (previous older : Bool → Nat) (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool)
    (observe : LayerPlainProductionClassKey → Int) :
    weightedTableObservation (layerPlainProductionBothTable previous older previousTargets olderTargets previousReturn olderReturn) observe=
      weightedTableObservation (layerPlainProductionClassTable previous previousTargets previousReturn) (fun first =>
        weightedTableObservation (layerPlainProductionClassTable older olderTargets olderReturn)
          (fun second => observe (layerPlainProductionBothClassKey first second))) := by
  rw [layer_plain_production_both_table_nested,layer_plain_production_class_table_observation]
  apply congrArg List.sum
  apply List.map_congr_left
  intro first _
  rw [layer_plain_production_class_table_observation,←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro second _
  rw [Int.natCast_mul,Int.mul_assoc]

/-- ENTIRE unrefined _both_cls loop: all input populations, every signed
joint output consumer, correct zero/positive cells and actual return sums. -/
theorem marked_tower_plain_source_both_ENTIRE_native_observation
    (previous older : Bool → Nat) (tU tNP : Nat) (previousReturn olderReturn : Bool)
    (observe : LayerPlainProductionClassKey → Int) :
    weightedTableObservation (markedTowerPlainSourceBoth (layerPlainProductionClassList previous)
      (layerPlainProductionClassList older) tU tNP previousReturn olderReturn) observe=
      weightedTableObservation (layerPlainProductionBothTable previous older tU (tU+tNP) previousReturn olderReturn) observe := by
  unfold markedTowerPlainSourceBoth
  rw [weighted_table_remove_zeros_observation,marked_tower_source_cell_loop_ENTIRE_observation]
  simp only [weightedTableObservation,List.map_nil,List.sum_nil,Int.zero_add,Int.one_mul]
  change weightedTableObservation (weightedTableBind _ _) observe=_
  rw [weighted_table_bind_observation]
  simp only [weighted_table_pushforward_observation,marked_tower_plain_source_both_ENTIRE_key_observation]
  have first := marked_tower_plain_source_cls_ENTIRE_native_observation previous tU previousReturn
    (fun population => weightedTableObservation (markedTowerPlainSourceCls (tU+tNP) olderReturn (layerPlainProductionClassList older))
      (fun second => observe (markedTowerPlainPopulationKey (markedTowerPlainPopulationAdd population (markedTowerPlainSourceInterpret second)))))
  rw [first]
  have second : ∀ key : LayerPlainProductionClassKey,
      weightedTableObservation (markedTowerPlainSourceCls (tU+tNP) olderReturn (layerPlainProductionClassList older))
        (fun other => observe (markedTowerPlainPopulationKey (markedTowerPlainPopulationAdd (markedTowerPlainSourceInterpret key)
          (markedTowerPlainSourceInterpret other))))=
      weightedTableObservation (layerPlainProductionClassTable older (tU+tNP) olderReturn)
        (fun other => observe (markedTowerPlainPopulationKey (markedTowerPlainPopulationAdd (markedTowerPlainSourceInterpret key)
          (markedTowerPlainSourceInterpret other)))) := by
    intro key
    exact marked_tower_plain_source_cls_ENTIRE_native_observation older (tU+tNP) olderReturn
      (fun population => observe (markedTowerPlainPopulationKey (markedTowerPlainPopulationAdd (markedTowerPlainSourceInterpret key) population)))
  have combined := weighted_table_observation_congr (layerPlainProductionClassTable previous tU previousReturn) _ _ second
  exact combined.trans (marked_tower_plain_native_both_ENTIRE_nested_tables previous older tU (tU+tNP) previousReturn olderReturn observe).symm

/-- The source kernel joins the actual independent physical row transition
used in the original plain graph evaluator. The source alphabet is derived. -/
theorem marked_tower_plain_source_both_ENTIRE_actual_physical_rows
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations)
    (summary : LayerPlainRegimeSummary) (tNP : Nat) (targets : summary.olderTargets=summary.previousTargets+tNP)
    (observe : LayerPlainProductionClassKey → Int) :
    weightedTableObservation (markedTowerPlainSourceBoth
      (layerPlainProductionClassList (fun positive => if positive then 0 else
        (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)).previousPhysical))
      (layerPlainProductionClassList (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)).olderPhysical)
      summary.previousTargets tNP summary.previousReturn summary.olderReturn) observe=
      ((layerPlainRawMatrixListing frees plan selected.val old).elements.map (fun matrix =>
        (layerPlainRawMatrixWeight frees plan selected.val old summary matrix : Int)*
          observe (layerPlainProductionClassList (layerPlainProductionOlderCounts (fun source cell => (matrix source cell).val)),
            layerNumericPlainRawReturnIncrement (fun source cell => (matrix source cell).val)))).sum := by
  rw [marked_tower_plain_source_both_ENTIRE_native_observation,←targets]
  exact (layer_plain_actual_raw_both_table_observation frees plan selected old valid guard summary observe).symm


/-- The source packet determines BOTH target budgets. No target-binding
premise is supplied when joining the actual physical transition. -/
theorem marked_tower_plain_source_both_ENTIRE_packet_physical_rows
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations)
    (cone : LayerConePickerKey) (fresh : LayerFreshPacketCounts) (previousReturn olderReturn : Bool) (returnDirect : Nat)
    (observe : LayerPlainProductionClassKey → Int) :
    weightedTableObservation (markedTowerPlainSourceBoth
      (layerPlainProductionClassList (fun positive => if positive then 0 else
        (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)).previousPhysical))
      (layerPlainProductionClassList (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)).olderPhysical)
      (layerPlainProductionPacketUnrestricted cone fresh) (layerPlainProductionPacketPinned cone fresh)
      previousReturn olderReturn) observe=
      ((layerPlainRawMatrixListing frees plan selected.val old).elements.map (fun matrix =>
        (layerPlainRawMatrixWeight frees plan selected.val old
          (layerPlainPacketSummary cone fresh previousReturn olderReturn returnDirect) matrix : Int)*
          observe (layerPlainProductionClassList (layerPlainProductionOlderCounts (fun source cell => (matrix source cell).val)),
            layerNumericPlainRawReturnIncrement (fun source cell => (matrix source cell).val)))).sum := by
  have targets := layer_plain_packet_production_targets cone fresh previousReturn olderReturn returnDirect
  exact marked_tower_plain_source_both_ENTIRE_actual_physical_rows frees plan selected old valid guard
    (layerPlainPacketSummary cone fresh previousReturn olderReturn returnDirect)
    (layerPlainProductionPacketPinned cone fresh) (by rw [targets.1];exact targets.2) observe

abbrev MarkedTowerPlainSourceClassMemoKey := List (Bool×Nat)×Nat×Bool
abbrev MarkedTowerPlainSourceBothMemoKey := (List (Bool×Nat)×List (Bool×Nat))×(Nat×Nat)×(Bool×Bool)

noncomputable def markedTowerPlainSourceClassAnswer (key : MarkedTowerPlainSourceClassMemoKey) :
    FiniteWeightedTable LayerPlainProductionClassKey := markedTowerPlainSourceCls key.2.1 key.2.2 key.1

noncomputable def markedTowerPlainSourceBothAnswer (key : MarkedTowerPlainSourceBothMemoKey) :
    FiniteWeightedTable LayerPlainProductionClassKey := markedTowerPlainSourceBoth key.1.1 key.1.2
      key.2.1.1 key.2.1.2 key.2.2.1 key.2.2.2

/-- Local _FFDP class-engine caches, distinct from local recursion memos
and from every global helper/FF cache. -/
structure MarkedTowerPlainSourceClassContext where
  classes : List (MarkedTowerPlainSourceClassMemoKey×FiniteWeightedTable LayerPlainProductionClassKey)
  pairs : List (MarkedTowerPlainSourceBothMemoKey×FiniteWeightedTable LayerPlainProductionClassKey)

def MarkedTowerPlainSourceClassModels (cache : MarkedTowerPlainSourceClassContext) : Prop :=
  MarkedTowerSourceMemoModels (fun key value => value=markedTowerPlainSourceClassAnswer key) cache.classes ∧
    MarkedTowerSourceMemoModels (fun key value => value=markedTowerPlainSourceBothAnswer key) cache.pairs

def markedTowerPlainSourceClassCold : MarkedTowerPlainSourceClassContext := ⟨[],[]⟩

theorem marked_tower_plain_source_class_cache_ENTIRE_cold :
    MarkedTowerPlainSourceClassModels markedTowerPlainSourceClassCold :=
  ⟨marked_tower_source_memo_ENTIRE_empty _,marked_tower_source_memo_ENTIRE_empty _⟩

noncomputable def markedTowerPlainSourceClassQuery (key : MarkedTowerPlainSourceClassMemoKey)
    (cache : MarkedTowerPlainSourceClassContext) : FiniteWeightedTable LayerPlainProductionClassKey×MarkedTowerPlainSourceClassContext :=
  match markedTowerSourceMemoFind key cache.classes with
  | some value => (value,cache)
  | none =>
    let value := markedTowerPlainSourceClassAnswer key
    (value,{cache with classes:=markedTowerSourceMemoStore key value cache.classes})

theorem marked_tower_plain_source_class_cache_ENTIRE_execution
    (key : MarkedTowerPlainSourceClassMemoKey) (cache : MarkedTowerPlainSourceClassContext)
    (valid : MarkedTowerPlainSourceClassModels cache) :
    let run := markedTowerPlainSourceClassQuery key cache
    run.1=markedTowerPlainSourceClassAnswer key ∧ MarkedTowerPlainSourceClassModels run.2 ∧ run.2.pairs=cache.pairs := by
  cases found : markedTowerSourceMemoFind key cache.classes with
  | some value =>
    have correct := marked_tower_source_memo_ENTIRE_find _ key cache.classes valid.1 value found
    simp only [markedTowerPlainSourceClassQuery,found]
    exact ⟨correct,valid,trivial⟩
  | none =>
    simp only [markedTowerPlainSourceClassQuery,found]
    exact ⟨trivial,⟨marked_tower_source_memo_ENTIRE_store _ key _ _ valid.1 rfl,valid.2⟩,trivial⟩

/-- Actual pair-cache miss shares class memo entries across previous then
older populations, using the returned first state for the second lookup. -/
noncomputable def markedTowerPlainSourceBothQuery (key : MarkedTowerPlainSourceBothMemoKey)
    (cache : MarkedTowerPlainSourceClassContext) : FiniteWeightedTable LayerPlainProductionClassKey×MarkedTowerPlainSourceClassContext :=
  match markedTowerSourceMemoFind key cache.pairs with
  | some value => (value,cache)
  | none =>
    let previous := markedTowerPlainSourceClassQuery (key.1.1,key.2.1.1,key.2.2.1) cache
    let older := markedTowerPlainSourceClassQuery (key.1.2,key.2.1.1+key.2.1.2,key.2.2.2) previous.2
    let value := weightedTableRemoveZeros (markedTowerSourceOrderedCellLoop 1
      (weightedTableBind previous.1 (fun first => weightedTablePushforward (layerPlainProductionBothClassKey first) older.1)) [])
    (value,{older.2 with pairs:=markedTowerSourceMemoStore key value older.2.pairs})

/-- All local hit/miss branches preserve exact raw source representations,
including unmerged _cls lists and the ordered final _both_cls dictionary. -/
theorem marked_tower_plain_source_both_cache_ENTIRE_execution
    (key : MarkedTowerPlainSourceBothMemoKey) (cache : MarkedTowerPlainSourceClassContext)
    (valid : MarkedTowerPlainSourceClassModels cache) :
    let run := markedTowerPlainSourceBothQuery key cache
    run.1=markedTowerPlainSourceBothAnswer key ∧ MarkedTowerPlainSourceClassModels run.2 := by
  cases found : markedTowerSourceMemoFind key cache.pairs with
  | some value =>
    have correct := marked_tower_source_memo_ENTIRE_find _ key cache.pairs valid.2 value found
    simp only [markedTowerPlainSourceBothQuery,found]
    exact ⟨correct,valid⟩
  | none =>
    have previous := marked_tower_plain_source_class_cache_ENTIRE_execution (key.1.1,key.2.1.1,key.2.2.1) cache valid
    have older := marked_tower_plain_source_class_cache_ENTIRE_execution (key.1.2,key.2.1.1+key.2.1.2,key.2.2.2)
      (markedTowerPlainSourceClassQuery (key.1.1,key.2.1.1,key.2.2.1) cache).2 previous.2.1
    have value : weightedTableRemoveZeros (markedTowerSourceOrderedCellLoop 1
        (weightedTableBind (markedTowerPlainSourceClassQuery (key.1.1,key.2.1.1,key.2.2.1) cache).1
          (fun first => weightedTablePushforward (layerPlainProductionBothClassKey first)
            (markedTowerPlainSourceClassQuery (key.1.2,key.2.1.1+key.2.1.2,key.2.2.2)
              (markedTowerPlainSourceClassQuery (key.1.1,key.2.1.1,key.2.2.1) cache).2).1)) [])=
        markedTowerPlainSourceBothAnswer key := by
      rw [previous.1,older.1]
      rfl
    simp only [markedTowerPlainSourceBothQuery,found]
    exact ⟨value,older.2.1.1,marked_tower_source_memo_ENTIRE_store _ _ _ _ older.2.1.2 value⟩

theorem marked_tower_plain_source_both_cache_ENTIRE_hit
    (key : MarkedTowerPlainSourceBothMemoKey) (cache : MarkedTowerPlainSourceClassContext)
    (value : FiniteWeightedTable LayerPlainProductionClassKey) (hit : markedTowerSourceMemoFind key cache.pairs=some value) :
    markedTowerPlainSourceBothQuery key cache=(value,cache) := by
  simp only [markedTowerPlainSourceBothQuery,hit]

theorem marked_tower_plain_source_both_cache_ENTIRE_stored
    (key : MarkedTowerPlainSourceBothMemoKey) (cache : MarkedTowerPlainSourceClassContext) :
    let run := markedTowerPlainSourceBothQuery key cache
    markedTowerSourceMemoFind key run.2.pairs=some run.1 := by
  cases found : markedTowerSourceMemoFind key cache.pairs with
  | some value => simp only [markedTowerPlainSourceBothQuery,found]
  | none => simp only [markedTowerPlainSourceBothQuery,found];exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_plain_source_both_cache_ENTIRE_repeat
    (key : MarkedTowerPlainSourceBothMemoKey) (cache : MarkedTowerPlainSourceClassContext) :
    let run := markedTowerPlainSourceBothQuery key cache
    markedTowerPlainSourceBothQuery key run.2=(run.1,run.2) :=
  marked_tower_plain_source_both_cache_ENTIRE_hit key _ _ (marked_tower_plain_source_both_cache_ENTIRE_stored key cache)

/-- Native unrefined class observations hold at every warm/cold local
pair lookup; source execution, not a supplied table oracle, establishes misses. -/
theorem marked_tower_plain_source_both_cache_ENTIRE_native_observation
    (previous older : Bool → Nat) (tU tNP : Nat) (previousReturn olderReturn : Bool)
    (cache : MarkedTowerPlainSourceClassContext) (valid : MarkedTowerPlainSourceClassModels cache)
    (observe : LayerPlainProductionClassKey → Int) :
    let run := markedTowerPlainSourceBothQuery ((layerPlainProductionClassList previous,layerPlainProductionClassList older),
      (tU,tNP),(previousReturn,olderReturn)) cache
    weightedTableObservation run.1 observe=
      weightedTableObservation (layerPlainProductionBothTable previous older tU (tU+tNP) previousReturn olderReturn) observe ∧
      MarkedTowerPlainSourceClassModels run.2 := by
  have source := marked_tower_plain_source_both_cache_ENTIRE_execution
    ((layerPlainProductionClassList previous,layerPlainProductionClassList older),(tU,tNP),(previousReturn,olderReturn)) cache valid
  refine ⟨?_,source.2⟩
  rw [source.1]
  exact marked_tower_plain_source_both_ENTIRE_native_observation previous older tU tNP previousReturn olderReturn observe


theorem marked_tower_plain_source_class_cache_ENTIRE_hit
    (key : MarkedTowerPlainSourceClassMemoKey) (cache : MarkedTowerPlainSourceClassContext)
    (value : FiniteWeightedTable LayerPlainProductionClassKey) (hit : markedTowerSourceMemoFind key cache.classes=some value) :
    markedTowerPlainSourceClassQuery key cache=(value,cache) := by
  simp only [markedTowerPlainSourceClassQuery,hit]

theorem marked_tower_plain_source_class_cache_ENTIRE_stored
    (key : MarkedTowerPlainSourceClassMemoKey) (cache : MarkedTowerPlainSourceClassContext) :
    let run := markedTowerPlainSourceClassQuery key cache
    markedTowerSourceMemoFind key run.2.classes=some run.1 := by
  cases found : markedTowerSourceMemoFind key cache.classes with
  | some value => simp only [markedTowerPlainSourceClassQuery,found]
  | none => simp only [markedTowerPlainSourceClassQuery,found];exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_plain_source_class_cache_ENTIRE_repeat
    (key : MarkedTowerPlainSourceClassMemoKey) (cache : MarkedTowerPlainSourceClassContext) :
    let run := markedTowerPlainSourceClassQuery key cache
    markedTowerPlainSourceClassQuery key run.2=(run.1,run.2) :=
  marked_tower_plain_source_class_cache_ENTIRE_hit key _ _ (marked_tower_plain_source_class_cache_ENTIRE_stored key cache)

/-- END-TO-END local unrefined pair-cache execution and EVERY original
physical matrix output consumer. Packet target budgets are derived. -/
theorem marked_tower_plain_source_both_cache_ENTIRE_packet_physical_rows
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations)
    (cone : LayerConePickerKey) (fresh : LayerFreshPacketCounts) (previousReturn olderReturn : Bool) (returnDirect : Nat)
    (cache : MarkedTowerPlainSourceClassContext) (models : MarkedTowerPlainSourceClassModels cache)
    (observe : LayerPlainProductionClassKey → Int) :
    let original := layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)
    let key : MarkedTowerPlainSourceBothMemoKey :=
      ((layerPlainProductionClassList (fun positive => if positive then 0 else original.previousPhysical),
        layerPlainProductionClassList original.olderPhysical),
        (layerPlainProductionPacketUnrestricted cone fresh,layerPlainProductionPacketPinned cone fresh),
        (previousReturn,olderReturn))
    let run := markedTowerPlainSourceBothQuery key cache
    weightedTableObservation run.1 observe=
      ((layerPlainRawMatrixListing frees plan selected.val old).elements.map (fun matrix =>
        (layerPlainRawMatrixWeight frees plan selected.val old
          (layerPlainPacketSummary cone fresh previousReturn olderReturn returnDirect) matrix : Int)*
          observe (layerPlainProductionClassList (layerPlainProductionOlderCounts (fun source cell => (matrix source cell).val)),
            layerNumericPlainRawReturnIncrement (fun source cell => (matrix source cell).val)))).sum ∧
      MarkedTowerPlainSourceClassModels run.2 ∧ markedTowerSourceMemoFind key run.2.pairs=some run.1 := by
  dsimp only
  let original := layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)
  let key : MarkedTowerPlainSourceBothMemoKey :=
    ((layerPlainProductionClassList (fun positive => if positive then 0 else original.previousPhysical),
      layerPlainProductionClassList original.olderPhysical),
      (layerPlainProductionPacketUnrestricted cone fresh,layerPlainProductionPacketPinned cone fresh),
      (previousReturn,olderReturn))
  have run := marked_tower_plain_source_both_cache_ENTIRE_execution key cache models
  refine ⟨?_,run.2,marked_tower_plain_source_both_cache_ENTIRE_stored _ cache⟩
  rw [run.1]
  exact marked_tower_plain_source_both_ENTIRE_packet_physical_rows frees plan selected old valid guard
    cone fresh previousReturn olderReturn returnDirect observe

/-- Genuine cold local caches derive their own invariant and count all
original physical matrix fibers, with no supplied cache-correctness premise. -/
theorem marked_tower_plain_source_both_cache_ENTIRE_cold_packet_physical_rows
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations)
    (cone : LayerConePickerKey) (fresh : LayerFreshPacketCounts) (previousReturn olderReturn : Bool) (returnDirect : Nat)
    (observe : LayerPlainProductionClassKey → Int) :
    let original := layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)
    let key : MarkedTowerPlainSourceBothMemoKey :=
      ((layerPlainProductionClassList (fun positive => if positive then 0 else original.previousPhysical),
        layerPlainProductionClassList original.olderPhysical),
        (layerPlainProductionPacketUnrestricted cone fresh,layerPlainProductionPacketPinned cone fresh),
        (previousReturn,olderReturn))
    let run := markedTowerPlainSourceBothQuery key markedTowerPlainSourceClassCold
    weightedTableObservation run.1 observe=
      ((layerPlainRawMatrixListing frees plan selected.val old).elements.map (fun matrix =>
        (layerPlainRawMatrixWeight frees plan selected.val old
          (layerPlainPacketSummary cone fresh previousReturn olderReturn returnDirect) matrix : Int)*
          observe (layerPlainProductionClassList (layerPlainProductionOlderCounts (fun source cell => (matrix source cell).val)),
            layerNumericPlainRawReturnIncrement (fun source cell => (matrix source cell).val)))).sum ∧
      MarkedTowerPlainSourceClassModels run.2 ∧ markedTowerSourceMemoFind key run.2.pairs=some run.1 :=
  marked_tower_plain_source_both_cache_ENTIRE_packet_physical_rows frees plan selected old valid guard
    cone fresh previousReturn olderReturn returnDirect markedTowerPlainSourceClassCold
    marked_tower_plain_source_class_cache_ENTIRE_cold observe


/-- Every actual merged class output is canonical, with no caller-supplied
class-list premise. This also covers arbitrary noncanonical input lists. -/
theorem marked_tower_plain_source_both_ENTIRE_output_classes
    (previous older : List (Bool×Nat)) (tU tNP : Nat) (previousReturn olderReturn : Bool) :
    WeightedTableKeyProperty (fun key : LayerPlainProductionClassKey =>
      ∃ counts : Bool → Nat,key.1=layerPlainProductionClassList counts)
      (markedTowerPlainSourceBoth previous older tU tNP previousReturn olderReturn) := by
  unfold markedTowerPlainSourceBoth
  apply weighted_table_remove_zeros_key_property
  apply marked_tower_source_cell_loop_ENTIRE_key_property
  · apply weighted_table_bind_key_property
    intro first member
    apply weighted_table_pushforward_key_property
    intro second inside
    exact ⟨fun positive => layerPlainProductionClassLookup first.1.1 positive+
      layerPlainProductionClassLookup second.1.1 positive,rfl⟩
  · intro row member;cases member

/-- The complete source-derived two-class alphabet is retained by actual
local cache queries: positive counts, distinct keys and at most two rows. -/
theorem marked_tower_plain_source_both_cache_ENTIRE_output_alphabet
    (key : MarkedTowerPlainSourceBothMemoKey) (cache : MarkedTowerPlainSourceClassContext)
    (valid : MarkedTowerPlainSourceClassModels cache) :
    ∀ row∈(markedTowerPlainSourceBothQuery key cache).1,
      (row.1.1.map Prod.fst).Nodup ∧ row.1.1.length≤2 ∧ ∀ entry∈row.1.1,0<entry.2 := by
  rw [(marked_tower_plain_source_both_cache_ENTIRE_execution key cache valid).1]
  intro row member
  obtain ⟨counts,same⟩ := marked_tower_plain_source_both_ENTIRE_output_classes
    key.1.1 key.1.2 key.2.1.1 key.2.1.2 key.2.2.1 key.2.2.2 row member
  rw [same]
  exact ⟨layer_plain_production_class_keys_nodup counts,layer_plain_production_class_list_length counts,
    fun entry inside => layer_plain_production_class_entries_positive counts entry inside⟩

end ReducibleFlow.Formal


/-! FR631: plain source helper interleaving, full transition dictionary and parametric record operator. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Plain class rows consult the SAME global multinomial LRU before the
actual Boolean zip loop, retaining all returned helper state. -/
noncomputable def markedTowerPlainSourceLowerOneClassRow (total targets : Nat) (old eligible : Bool)
    (parts : NumericCompositionRow total (layerPlainProductionCellListing targets old eligible))
    (stock : MarkedTowerRefinedSourceLowerStock) :
    (LayerPlainProductionClassKey×Int)×MarkedTowerRefinedSourceLowerStock :=
  let weight := markedTowerRefinedSourceLowerMultinomial total parts.val stock
  let row := markedTowerPlainSourceClassRowLoop targets old
    ((layerPlainProductionCells targets old eligible).zip parts.val) ⟨weight.1,0,[]⟩
  (((row.classes,row.shots),(row.weight : Int)),weight.2)

noncomputable def markedTowerPlainSourceLowerOneClass (total targets : Nat) (old eligible : Bool)
    (stock : MarkedTowerRefinedSourceLowerStock) :
    FiniteWeightedTable LayerPlainProductionClassKey×MarkedTowerRefinedSourceLowerStock :=
  let comps := markedTowerRefinedSourceLowerCompositions total (layerPlainProductionCellListing targets old eligible).elements.length stock
  let rows := markedTowerRefinedSourceLowerRows total (layerPlainProductionCellListing targets old eligible) comps.1
    (marked_tower_refined_source_lower_ENTIRE_compositions _ _ stock)
  markedTowerRefinedSourceLowerMap (markedTowerPlainSourceLowerOneClassRow total targets old eligible) rows comps.2

theorem marked_tower_plain_source_lower_ENTIRE_one_class (total targets : Nat) (old eligible : Bool)
    (stock : MarkedTowerRefinedSourceLowerStock) :
    (markedTowerPlainSourceLowerOneClass total targets old eligible stock).1=markedTowerPlainSourceLiteralOneClass total targets old eligible := by
  let answer := fun parts : NumericCompositionRow total (layerPlainProductionCellListing targets old eligible) =>
    let row := markedTowerPlainSourceClassRowLoop targets old ((layerPlainProductionCells targets old eligible).zip parts.val)
      ⟨numericSequentialMultinomial total parts.val,0,[]⟩
    ((row.classes,row.shots),(row.weight : Int))
  have correct : ∀ parts cache,(markedTowerPlainSourceLowerOneClassRow total targets old eligible parts cache).1=answer parts := by
    intro parts cache
    dsimp only [markedTowerPlainSourceLowerOneClassRow,answer]
    rw [marked_tower_refined_source_lower_ENTIRE_multinomial]
  unfold markedTowerPlainSourceLowerOneClass
  rw [marked_tower_refined_source_lower_ENTIRE_map _ answer correct,marked_tower_refined_source_lower_ENTIRE_rows]
  rfl

noncomputable def markedTowerPlainSourceLowerClsLoop (targets : Nat) (eligible : Bool) :
    List (Bool×Nat) → FiniteWeightedTable LayerPlainProductionClassKey → MarkedTowerRefinedSourceLowerStock →
      FiniteWeightedTable LayerPlainProductionClassKey×MarkedTowerRefinedSourceLowerStock
  | [],outs,stock => (outs,stock)
  | entry::entries,outs,stock =>
    let current := markedTowerPlainSourceLowerOneClass entry.2 targets entry.1 eligible stock
    let next := weightedTableBind current.1 (fun item => weightedTablePushforward (fun previous => markedTowerPlainSourceJoin previous item) outs)
    markedTowerPlainSourceLowerClsLoop targets eligible entries next current.2

theorem marked_tower_plain_source_lower_ENTIRE_cls_loop
    (targets : Nat) (eligible : Bool) (classes : List (Bool×Nat)) (outs : FiniteWeightedTable LayerPlainProductionClassKey)
    (stock : MarkedTowerRefinedSourceLowerStock) :
    (markedTowerPlainSourceLowerClsLoop targets eligible classes outs stock).1=markedTowerPlainSourceClsLoop targets eligible classes outs := by
  induction classes generalizing outs stock with
  | nil => rfl
  | cons entry entries ih =>
    simp only [markedTowerPlainSourceLowerClsLoop,ih,marked_tower_plain_source_lower_ENTIRE_one_class,
      markedTowerPlainSourceClsLoop,markedTowerPlainSourceClsStep]

/-- Local class/pair memos belong to an unrefined engine. The global
arithmetic LRUs survive engine and per-shape recursion-memo lifetimes. -/
structure MarkedTowerPlainSourceLowerEngine where
  engine : MarkedTowerPlainSourceClassContext
  lower : MarkedTowerRefinedSourceLowerStock

noncomputable def markedTowerPlainSourceLowerClassQuery (key : MarkedTowerPlainSourceClassMemoKey)
    (cache : MarkedTowerPlainSourceLowerEngine) : FiniteWeightedTable LayerPlainProductionClassKey×MarkedTowerPlainSourceLowerEngine :=
  match markedTowerSourceMemoFind key cache.engine.classes with
  | some table => (table,cache)
  | none =>
    let run := markedTowerPlainSourceLowerClsLoop key.2.1 key.2.2 key.1 [(([],0),1)] cache.lower
    (run.1,⟨{cache.engine with classes:=markedTowerSourceMemoStore key run.1 cache.engine.classes},run.2⟩)

theorem marked_tower_plain_source_lower_ENTIRE_class_query
    (key : MarkedTowerPlainSourceClassMemoKey) (cache : MarkedTowerPlainSourceLowerEngine) :
    let run := markedTowerPlainSourceLowerClassQuery key cache
    (run.1,run.2.engine)=markedTowerPlainSourceClassQuery key cache.engine := by
  unfold markedTowerPlainSourceLowerClassQuery markedTowerPlainSourceClassQuery
  cases found : markedTowerSourceMemoFind key cache.engine.classes with
  | some table => rfl
  | none =>
    dsimp only
    rw [marked_tower_plain_source_lower_ENTIRE_cls_loop]
    rfl

theorem marked_tower_plain_source_lower_ENTIRE_class_hit
    (key : MarkedTowerPlainSourceClassMemoKey) (cache : MarkedTowerPlainSourceLowerEngine)
    (table : FiniteWeightedTable LayerPlainProductionClassKey) (hit : markedTowerSourceMemoFind key cache.engine.classes=some table) :
    markedTowerPlainSourceLowerClassQuery key cache=(table,cache) := by
  simp only [markedTowerPlainSourceLowerClassQuery,hit]

theorem marked_tower_plain_source_lower_ENTIRE_class_stored
    (key : MarkedTowerPlainSourceClassMemoKey) (cache : MarkedTowerPlainSourceLowerEngine) :
    let run := markedTowerPlainSourceLowerClassQuery key cache
    markedTowerSourceMemoFind key run.2.engine.classes=some run.1 := by
  have sim := marked_tower_plain_source_lower_ENTIRE_class_query key cache
  have values := congrArg Prod.fst sim
  have state := congrArg Prod.snd sim
  dsimp only at values state ⊢
  rw [state,values]
  exact marked_tower_plain_source_class_cache_ENTIRE_stored key cache.engine

/-- Every single-class source composition stream has a genuine row. -/
theorem marked_tower_plain_source_lower_ENTIRE_one_class_has_row (total targets : Nat) (old eligible : Bool) :
    ∃ row,row∈markedTowerPlainSourceLiteralOneClass total targets old eligible := by
  rw [marked_tower_plain_source_cls_ENTIRE_literal_rows]
  let row := layerPlainPrunedRowFallback total targets old eligible
  exact ⟨markedTowerPlainSourceExecutedClassRow total targets old eligible row,
    List.mem_map.mpr ⟨row,(numericPopulationRowListing total (layerPlainProductionCellListing targets old eligible)).complete row,rfl⟩⟩

theorem marked_tower_plain_source_lower_ENTIRE_cls_loop_has_row
    (targets : Nat) (eligible : Bool) (classes : List (Bool×Nat)) (outs : FiniteWeightedTable LayerPlainProductionClassKey)
    (nonempty : ∃ row,row∈outs) : ∃ row,row∈markedTowerPlainSourceClsLoop targets eligible classes outs := by
  induction classes generalizing outs with
  | nil => exact nonempty
  | cons entry entries ih =>
    apply ih
    obtain ⟨previous,inside⟩ := nonempty
    obtain ⟨current,member⟩ := marked_tower_plain_source_lower_ENTIRE_one_class_has_row entry.2 targets entry.1 eligible
    refine ⟨(markedTowerPlainSourceJoin previous.1 current.1,current.2*previous.2),?_⟩
    unfold markedTowerPlainSourceClsStep weightedTableBind weightedTableScale weightedTablePushforward
    exact List.mem_flatMap.mpr ⟨current,member,List.mem_map.mpr
      ⟨(markedTowerPlainSourceJoin previous.1 current.1,previous.2),List.mem_map.mpr ⟨previous,inside,rfl⟩,rfl⟩⟩

theorem marked_tower_plain_source_lower_ENTIRE_cls_has_row (key : MarkedTowerPlainSourceClassMemoKey) :
    ∃ row,row∈markedTowerPlainSourceClassAnswer key :=
  marked_tower_plain_source_lower_ENTIRE_cls_loop_has_row key.2.1 key.2.2 key.1 [(([],0),1)] ⟨(([],0),1),by simp⟩

/-- Hoisted reference; the literal nested schedule below is identified
with it in the ENTIRE lower state, not just in scalar output. -/
noncomputable def markedTowerPlainSourceLowerBothQuery (key : MarkedTowerPlainSourceBothMemoKey)
    (cache : MarkedTowerPlainSourceLowerEngine) : FiniteWeightedTable LayerPlainProductionClassKey×MarkedTowerPlainSourceLowerEngine :=
  match markedTowerSourceMemoFind key cache.engine.pairs with
  | some table => (table,cache)
  | none =>
    let previous := markedTowerPlainSourceLowerClassQuery (key.1.1,key.2.1.1,key.2.2.1) cache
    let older := markedTowerPlainSourceLowerClassQuery (key.1.2,key.2.1.1+key.2.1.2,key.2.2.2) previous.2
    let table := weightedTableRemoveZeros (markedTowerSourceOrderedCellLoop 1
      (weightedTableBind previous.1 (fun first => weightedTablePushforward (layerPlainProductionBothClassKey first) older.1)) [])
    (table,{older.2 with engine:={older.2.engine with pairs:=markedTowerSourceMemoStore key table older.2.engine.pairs}})

theorem marked_tower_plain_source_lower_ENTIRE_both_query
    (key : MarkedTowerPlainSourceBothMemoKey) (cache : MarkedTowerPlainSourceLowerEngine) :
    let run := markedTowerPlainSourceLowerBothQuery key cache
    (run.1,run.2.engine)=markedTowerPlainSourceBothQuery key cache.engine := by
  unfold markedTowerPlainSourceLowerBothQuery markedTowerPlainSourceBothQuery
  cases found : markedTowerSourceMemoFind key cache.engine.pairs with
  | some table => rfl
  | none =>
    have previous := marked_tower_plain_source_lower_ENTIRE_class_query (key.1.1,key.2.1.1,key.2.2.1) cache
    have older := marked_tower_plain_source_lower_ENTIRE_class_query (key.1.2,key.2.1.1+key.2.1.2,key.2.2.2)
      (markedTowerPlainSourceLowerClassQuery (key.1.1,key.2.1.1,key.2.2.1) cache).2
    have pv := congrArg Prod.fst previous
    have ps := congrArg Prod.snd previous
    have ov := congrArg Prod.fst older
    have os := congrArg Prod.snd older
    dsimp only at pv ps ov os ⊢
    rw [pv,ov,os,ps]

/-- The older query occurs inside EVERY previous source row. -/
noncomputable def markedTowerPlainSourceLowerBothRows (olderKey : MarkedTowerPlainSourceClassMemoKey) :
    FiniteWeightedTable LayerPlainProductionClassKey → MarkedTowerPlainSourceLowerEngine →
      FiniteWeightedTable LayerPlainProductionClassKey×MarkedTowerPlainSourceLowerEngine
  | [],cache => ([],cache)
  | previous::rows,cache =>
    let older := markedTowerPlainSourceLowerClassQuery olderKey cache
    let here := weightedTableScale previous.2 (weightedTablePushforward (layerPlainProductionBothClassKey previous.1) older.1)
    let rest := markedTowerPlainSourceLowerBothRows olderKey rows older.2
    (here++rest.1,rest.2)

theorem marked_tower_plain_source_lower_ENTIRE_both_rows_hit
    (olderKey : MarkedTowerPlainSourceClassMemoKey) (rows : FiniteWeightedTable LayerPlainProductionClassKey)
    (cache : MarkedTowerPlainSourceLowerEngine) (table : FiniteWeightedTable LayerPlainProductionClassKey)
    (hit : markedTowerSourceMemoFind olderKey cache.engine.classes=some table) :
    markedTowerPlainSourceLowerBothRows olderKey rows cache=
      (weightedTableBind rows (fun first => weightedTablePushforward (layerPlainProductionBothClassKey first) table),cache) := by
  induction rows with
  | nil => rfl
  | cons previous rows ih =>
    simp only [markedTowerPlainSourceLowerBothRows,marked_tower_plain_source_lower_ENTIRE_class_hit olderKey cache table hit,
      ih,weightedTableBind,List.flatMap_cons]

theorem marked_tower_plain_source_lower_ENTIRE_both_rows_nonempty
    (olderKey : MarkedTowerPlainSourceClassMemoKey) (rows : FiniteWeightedTable LayerPlainProductionClassKey)
    (nonempty : ∃ row,row∈rows) (cache : MarkedTowerPlainSourceLowerEngine) :
    markedTowerPlainSourceLowerBothRows olderKey rows cache=
      let older := markedTowerPlainSourceLowerClassQuery olderKey cache
      (weightedTableBind rows (fun first => weightedTablePushforward (layerPlainProductionBothClassKey first) older.1),older.2) := by
  cases rows with
  | nil => obtain ⟨row,impossible⟩ := nonempty;cases impossible
  | cons first rows =>
    rw [markedTowerPlainSourceLowerBothRows,marked_tower_plain_source_lower_ENTIRE_both_rows_hit _ _ _ _
      (marked_tower_plain_source_lower_ENTIRE_class_stored olderKey cache)]
    rfl

noncomputable def markedTowerPlainSourceLowerBothLiteralQuery (key : MarkedTowerPlainSourceBothMemoKey)
    (cache : MarkedTowerPlainSourceLowerEngine) : FiniteWeightedTable LayerPlainProductionClassKey×MarkedTowerPlainSourceLowerEngine :=
  match markedTowerSourceMemoFind key cache.engine.pairs with
  | some table => (table,cache)
  | none =>
    let previous := markedTowerPlainSourceLowerClassQuery (key.1.1,key.2.1.1,key.2.2.1) cache
    let rows := markedTowerPlainSourceLowerBothRows (key.1.2,key.2.1.1+key.2.1.2,key.2.2.2) previous.1 previous.2
    let table := weightedTableRemoveZeros (markedTowerSourceOrderedCellLoop 1 rows.1 [])
    (table,{rows.2 with engine:={rows.2.engine with pairs:=markedTowerSourceMemoStore key table rows.2.engine.pairs}})

theorem marked_tower_plain_source_lower_ENTIRE_literal_both_schedule
    (key : MarkedTowerPlainSourceBothMemoKey) (cache : MarkedTowerPlainSourceLowerEngine)
    (valid : MarkedTowerPlainSourceClassModels cache.engine) :
    markedTowerPlainSourceLowerBothLiteralQuery key cache=markedTowerPlainSourceLowerBothQuery key cache := by
  unfold markedTowerPlainSourceLowerBothLiteralQuery markedTowerPlainSourceLowerBothQuery
  cases found : markedTowerSourceMemoFind key cache.engine.pairs with
  | some table => rfl
  | none =>
    have sim := marked_tower_plain_source_lower_ENTIRE_class_query (key.1.1,key.2.1.1,key.2.2.1) cache
    have info := marked_tower_plain_source_class_cache_ENTIRE_execution (key.1.1,key.2.1.1,key.2.2.1) cache.engine valid
    have value := (congrArg Prod.fst sim).trans info.1
    have nonempty : ∃ row,row∈(markedTowerPlainSourceLowerClassQuery (key.1.1,key.2.1.1,key.2.2.1) cache).1 := by
      rw [value]
      exact marked_tower_plain_source_lower_ENTIRE_cls_has_row _
    simp only [marked_tower_plain_source_lower_ENTIRE_both_rows_nonempty _ _ nonempty]


theorem marked_tower_plain_source_lower_ENTIRE_literal_both_execution
    (key : MarkedTowerPlainSourceBothMemoKey) (cache : MarkedTowerPlainSourceLowerEngine)
    (valid : MarkedTowerPlainSourceClassModels cache.engine) :
    let run := markedTowerPlainSourceLowerBothLiteralQuery key cache
    run.1=markedTowerPlainSourceBothAnswer key ∧ MarkedTowerPlainSourceClassModels run.2.engine := by
  rw [marked_tower_plain_source_lower_ENTIRE_literal_both_schedule key cache valid]
  have sim := marked_tower_plain_source_lower_ENTIRE_both_query key cache
  have value := congrArg Prod.fst sim
  have state := congrArg Prod.snd sim
  dsimp only at value state ⊢
  rw [value,state]
  exact marked_tower_plain_source_both_cache_ENTIRE_execution key cache.engine valid

abbrev MarkedTowerPlainSourceExpandKey := List (Bool×Nat)×Nat×Nat×Bool
abbrev MarkedTowerPlainSourceExpandJob := LayerPlainRegimeSummary×MarkedTowerPlainSourceBothMemoKey

def markedTowerPlainSourceExpandKey (summary : LayerPlainRegimeSummary) (outcome : LayerPlainProductionClassKey) :
    MarkedTowerPlainSourceExpandKey := (outcome.1,outcome.2,summary.direct,summary.returnDirect != 0)

/-- Cone, composition, return, then full pair-class key order is literal.
The outer binomial chooses the actual fresh physical source labels. -/
noncomputable def markedTowerPlainSourceExpandJobs
    (plain single late unplaced fresh : Nat) (pickedReturn : Bool) (previous older : List (Bool×Nat)) :
    FiniteWeightedTable MarkedTowerPlainSourceExpandJob :=
  weightedTableScale (Binomial unplaced fresh)
    (weightedTableBind (markedTowerRefinedSourceConeRegimes plain single late) (fun cone =>
      weightedTableBind (markedTowerRefinedSourceExpandFreshRows fresh) (fun row =>
        weightedTablePushforward (fun ret =>
          let counts : LayerFreshPacketCounts := fun code => (row.val code).val
          let summary := markedTowerRefinedSourceExpandSummary cone counts ret
          (summary,((previous,older),(summary.previousTargets,cone.2.1+layerFreshPacketPinned counts),
            (summary.previousReturn,summary.olderReturn)))) (layerReturnPickerTable pickedReturn))))

noncomputable def markedTowerPlainSourceExpandJobRows (job : MarkedTowerPlainSourceExpandJob) :
    FiniteWeightedTable MarkedTowerPlainSourceExpandKey :=
  weightedTablePushforward (markedTowerPlainSourceExpandKey job.1) (markedTowerPlainSourceBothAnswer job.2)

noncomputable def markedTowerPlainSourceExpandRawRows
    (plain single late unplaced fresh : Nat) (pickedReturn : Bool) (previous older : List (Bool×Nat)) :
    FiniteWeightedTable MarkedTowerPlainSourceExpandKey :=
  weightedTableBind (markedTowerPlainSourceExpandJobs plain single late unplaced fresh pickedReturn previous older)
    markedTowerPlainSourceExpandJobRows

noncomputable def markedTowerPlainSourceExpandAccumulator
    (plain single late unplaced fresh : Nat) (pickedReturn : Bool) (previous older : List (Bool×Nat)) :
    FiniteWeightedTable MarkedTowerPlainSourceExpandKey :=
  markedTowerSourceOrderedCellLoop 1 (weightedTableRemoveZeros
    (markedTowerPlainSourceExpandRawRows plain single late unplaced fresh pickedReturn previous older)) []

noncomputable def markedTowerPlainSourceExpandTransitions
    (plain single late unplaced fresh : Nat) (pickedReturn : Bool) (previous older : List (Bool×Nat)) :
    FiniteWeightedTable MarkedTowerPlainSourceExpandKey :=
  weightedTableRemoveZeros (markedTowerPlainSourceExpandAccumulator plain single late unplaced fresh pickedReturn previous older)

theorem marked_tower_plain_source_expand_ENTIRE_transition_observation
    (plain single late unplaced fresh : Nat) (pickedReturn : Bool) (previous older : List (Bool×Nat))
    (observe : MarkedTowerPlainSourceExpandKey → Int) :
    weightedTableObservation (markedTowerPlainSourceExpandTransitions plain single late unplaced fresh pickedReturn previous older) observe=
      weightedTableObservation (markedTowerPlainSourceExpandRawRows plain single late unplaced fresh pickedReturn previous older) observe := by
  rw [markedTowerPlainSourceExpandTransitions,weighted_table_remove_zeros_observation,markedTowerPlainSourceExpandAccumulator,
    marked_tower_source_cell_loop_ENTIRE_observation,weighted_table_remove_zeros_observation]
  exact Int.zero_add _ |>.trans (Int.one_mul _)

theorem marked_tower_plain_source_expand_ENTIRE_numeric_incoming_observation
    (plain single late unplaced fresh : Nat) (pickedReturn : Bool) (previous older : Bool → Nat)
    (observe : MarkedTowerPlainSourceExpandKey → Int) :
    weightedTableObservation (markedTowerPlainSourceExpandTransitions plain single late unplaced fresh pickedReturn
      (layerPlainProductionClassList previous) (layerPlainProductionClassList older)) observe=
      (Binomial unplaced fresh : Int)*weightedTableObservation (layerPlainProductionFreshRowTable fresh)
        (fun row => layerNumericPacketTransition plain single late pickedReturn (fun code => (row.val code).val)
          (fun summary => weightedTableObservation
            (layerPlainProductionBothTable previous older summary.previousTargets summary.olderTargets
              summary.previousReturn summary.olderReturn)
            (fun outcome => observe (markedTowerPlainSourceExpandKey summary outcome)))) := by
  rw [marked_tower_plain_source_expand_ENTIRE_transition_observation,markedTowerPlainSourceExpandRawRows,
    weighted_table_bind_observation,markedTowerPlainSourceExpandJobs,weighted_table_scale_observation,
    weighted_table_bind_observation,marked_tower_refined_source_expand_ENTIRE_cone_regimes_observation]
  apply congrArg (fun total => (Binomial unplaced fresh : Int)*total)
  simp only [weighted_table_bind_observation,weighted_table_pushforward_observation,
    markedTowerPlainSourceExpandJobRows,markedTowerPlainSourceBothAnswer]
  rw [weighted_table_observation_exchange,marked_tower_refined_source_expand_ENTIRE_fresh_row_observation]
  apply weighted_table_observation_congr
  intro row
  unfold layerNumericPacketTransition
  rw [←marked_tower_source_table_ENTIRE_observation_mul_left]
  apply weighted_table_observation_congr
  intro cone
  rw [←marked_tower_source_table_ENTIRE_observation_mul_left]
  apply weighted_table_observation_congr
  intro ret
  have width := marked_tower_refined_source_expand_ENTIRE_older_target_width cone ret (fun code => (row.val code).val)
  rw [marked_tower_plain_source_both_ENTIRE_native_observation]
  rw [←width]
  rfl

noncomputable def markedTowerPlainSourceExpandCachedJobLoop :
    FiniteWeightedTable MarkedTowerPlainSourceExpandJob → FiniteWeightedTable MarkedTowerPlainSourceExpandKey →
      MarkedTowerPlainSourceClassContext →
        FiniteWeightedTable MarkedTowerPlainSourceExpandKey×MarkedTowerPlainSourceClassContext
  | [],prior,cache => (prior,cache)
  | job::jobs,prior,cache =>
    let helper := markedTowerPlainSourceBothQuery job.1.2 cache
    let rows := weightedTableScale job.2 (weightedTablePushforward (markedTowerPlainSourceExpandKey job.1.1) helper.1)
    markedTowerPlainSourceExpandCachedJobLoop jobs
      (markedTowerSourceOrderedCellLoop 1 (weightedTableRemoveZeros rows) prior) helper.2

theorem marked_tower_plain_source_expand_ENTIRE_cached_job_loop
    (jobs : FiniteWeightedTable MarkedTowerPlainSourceExpandJob) (prior : FiniteWeightedTable MarkedTowerPlainSourceExpandKey)
    (cache : MarkedTowerPlainSourceClassContext) (valid : MarkedTowerPlainSourceClassModels cache) :
    let run := markedTowerPlainSourceExpandCachedJobLoop jobs prior cache
    run.1=markedTowerSourceOrderedCellLoop 1 (weightedTableRemoveZeros
        (weightedTableBind jobs markedTowerPlainSourceExpandJobRows)) prior ∧
      MarkedTowerPlainSourceClassModels run.2 := by
  induction jobs generalizing prior cache with
  | nil => exact ⟨rfl,valid⟩
  | cons job jobs ih =>
    have helper := marked_tower_plain_source_both_cache_ENTIRE_execution job.1.2 cache valid
    have next := ih
      (markedTowerSourceOrderedCellLoop 1 (weightedTableRemoveZeros (weightedTableScale job.2
        (weightedTablePushforward (markedTowerPlainSourceExpandKey job.1.1)
          (markedTowerPlainSourceBothQuery job.1.2 cache).1))) prior)
      (markedTowerPlainSourceBothQuery job.1.2 cache).2 helper.2
    refine ⟨next.1.trans ?_,next.2⟩
    rw [helper.1]
    change _=markedTowerSourceOrderedCellLoop 1 (weightedTableRemoveZeros
      (weightedTableScale job.2 (markedTowerPlainSourceExpandJobRows job.1)++
        weightedTableBind jobs markedTowerPlainSourceExpandJobRows)) prior
    rw [marked_tower_source_table_ENTIRE_remove_zeros_append,marked_tower_source_cell_loop_ENTIRE_append]
    rfl

noncomputable def markedTowerPlainSourceExpandCachedTransitions
    (plain single late unplaced fresh : Nat) (pickedReturn : Bool)
    (previous older : List (Bool×Nat)) (cache : MarkedTowerPlainSourceClassContext) :
    FiniteWeightedTable MarkedTowerPlainSourceExpandKey×MarkedTowerPlainSourceClassContext :=
  let run := markedTowerPlainSourceExpandCachedJobLoop
    (markedTowerPlainSourceExpandJobs plain single late unplaced fresh pickedReturn previous older) [] cache
  (weightedTableRemoveZeros run.1,run.2)

/-- The SAME actual helper-cache run produces the ENTIRE concrete
signed transition dictionary, including its source order. -/
theorem marked_tower_plain_source_expand_ENTIRE_actual_helper_execution
    (plain single late unplaced fresh : Nat) (pickedReturn : Bool)
    (previous older : List (Bool×Nat)) (cache : MarkedTowerPlainSourceClassContext)
    (valid : MarkedTowerPlainSourceClassModels cache) :
    let run := markedTowerPlainSourceExpandCachedTransitions plain single late unplaced fresh pickedReturn previous older cache
    run.1=markedTowerPlainSourceExpandTransitions plain single late unplaced fresh pickedReturn previous older ∧
      MarkedTowerPlainSourceClassModels run.2 := by
  have result := marked_tower_plain_source_expand_ENTIRE_cached_job_loop
    (markedTowerPlainSourceExpandJobs plain single late unplaced fresh pickedReturn previous older) [] cache valid
  exact ⟨congrArg weightedTableRemoveZeros result.1,result.2⟩

theorem marked_tower_plain_source_expand_ENTIRE_transition_dictionary
    (plain single late unplaced fresh : Nat) (pickedReturn : Bool) (previous older : List (Bool×Nat)) :
    ((markedTowerPlainSourceExpandTransitions plain single late unplaced fresh pickedReturn previous older).map Prod.fst).Nodup ∧
      (markedTowerPlainSourceExpandAccumulator plain single late unplaced fresh pickedReturn previous older).map Prod.fst=
        markedTowerSourceFirstKeys
          ((weightedTableRemoveZeros (markedTowerPlainSourceExpandRawRows plain single late unplaced fresh pickedReturn previous older)).map Prod.fst) [] ∧
      ∀ row∈markedTowerPlainSourceExpandTransitions plain single late unplaced fresh pickedReturn previous older,row.2≠0 :=
  ⟨marked_tower_source_table_remove_zeros_ENTIRE_unique _
    (marked_tower_source_cell_loop_ENTIRE_unique _ _ [] List.nodup_nil),
    marked_tower_source_cell_loop_ENTIRE_ordered_keys _ _ [],
    marked_tower_source_table_remove_zeros_ENTIRE_nonzero _⟩

theorem marked_tower_plain_source_expand_ENTIRE_transition_exact_support
    (plain single late unplaced fresh : Nat) (pickedReturn : Bool) (previous older : List (Bool×Nat))
    (key : MarkedTowerPlainSourceExpandKey) :
    key∈(markedTowerPlainSourceExpandTransitions plain single late unplaced fresh pickedReturn previous older).map Prod.fst ↔
      weightedTableLookup (markedTowerPlainSourceExpandRawRows plain single late unplaced fresh pickedReturn previous older) key≠0 := by
  rw [marked_tower_source_table_ENTIRE_nonzero_key_support _
    (marked_tower_plain_source_expand_ENTIRE_transition_dictionary plain single late unplaced fresh pickedReturn previous older).1
    (marked_tower_plain_source_expand_ENTIRE_transition_dictionary plain single late unplaced fresh pickedReturn previous older).2.2]
  change weightedTableObservation _ (fun candidate => if candidate=key then 1 else 0)≠0 ↔ _
  rw [marked_tower_plain_source_expand_ENTIRE_transition_observation]
  rfl

noncomputable def markedTowerPlainSourceLowerJobLoop :
    FiniteWeightedTable MarkedTowerPlainSourceExpandJob → FiniteWeightedTable MarkedTowerPlainSourceExpandKey →
      MarkedTowerPlainSourceLowerEngine → FiniteWeightedTable MarkedTowerPlainSourceExpandKey×MarkedTowerPlainSourceLowerEngine
  | [],prior,cache => (prior,cache)
  | job::jobs,prior,cache =>
    let helper := markedTowerPlainSourceLowerBothLiteralQuery job.1.2 cache
    let rows := weightedTableScale job.2 (weightedTablePushforward (markedTowerPlainSourceExpandKey job.1.1) helper.1)
    markedTowerPlainSourceLowerJobLoop jobs
      (markedTowerSourceOrderedCellLoop 1 (weightedTableRemoveZeros rows) prior) helper.2

theorem marked_tower_plain_source_lower_ENTIRE_job_loop
    (jobs : FiniteWeightedTable MarkedTowerPlainSourceExpandJob) (prior : FiniteWeightedTable MarkedTowerPlainSourceExpandKey)
    (cache : MarkedTowerPlainSourceLowerEngine) (valid : MarkedTowerPlainSourceClassModels cache.engine) :
    let run := markedTowerPlainSourceLowerJobLoop jobs prior cache
    (run.1,run.2.engine)=markedTowerPlainSourceExpandCachedJobLoop jobs prior cache.engine := by
  induction jobs generalizing prior cache with
  | nil => rfl
  | cons job jobs ih =>
    have helper := marked_tower_plain_source_lower_ENTIRE_both_query job.1.2 cache
    have source := marked_tower_plain_source_lower_ENTIRE_literal_both_schedule job.1.2 cache valid
    have value := congrArg Prod.fst helper
    have state := congrArg Prod.snd helper
    dsimp only at value state
    have models : MarkedTowerPlainSourceClassModels (markedTowerPlainSourceLowerBothLiteralQuery job.1.2 cache).2.engine := by
      rw [source,state]
      exact (marked_tower_plain_source_both_cache_ENTIRE_execution job.1.2 cache.engine valid).2
    dsimp only [markedTowerPlainSourceLowerJobLoop]
    rw [ih _ _ models,source,value,state]
    rfl

theorem marked_tower_plain_source_lower_ENTIRE_old_jobs_append
    (first second : FiniteWeightedTable MarkedTowerPlainSourceExpandJob)
    (prior : FiniteWeightedTable MarkedTowerPlainSourceExpandKey) (cache : MarkedTowerPlainSourceClassContext) :
    markedTowerPlainSourceExpandCachedJobLoop (first++second) prior cache=
      let run := markedTowerPlainSourceExpandCachedJobLoop first prior cache
      markedTowerPlainSourceExpandCachedJobLoop second run.1 run.2 := by
  induction first generalizing prior cache with
  | nil => rfl
  | cons job jobs ih => simpa only [List.cons_append,markedTowerPlainSourceExpandCachedJobLoop] using ih _ _

noncomputable def markedTowerPlainSourceLowerRowJobs (unplaced fresh : Nat)
    (pickedReturn : Bool) (previous older : List (Bool×Nat))
    (cone : LayerConePickerKey×Int) (row : NumericPopulationRow fresh layerOutgoingCellClasses) (multinomial : Nat) :
    FiniteWeightedTable MarkedTowerPlainSourceExpandJob :=
  weightedTableScale (Binomial unplaced fresh)
    (weightedTableScale cone.2
      (weightedTableScale (AlternatingSign (layerFreshPacketPinned (fun code => (row.val code).val))*(multinomial : Int))
        (weightedTablePushforward (fun ret =>
          let counts : LayerFreshPacketCounts := fun code => (row.val code).val
          let summary := markedTowerRefinedSourceExpandSummary cone.1 counts ret
          (summary,((previous,older),(summary.previousTargets,cone.1.2.1+layerFreshPacketPinned counts),
            (summary.previousReturn,summary.olderReturn)))) (layerReturnPickerTable pickedReturn))))

/-- Each composition's multinomial lookup is immediately followed by
its actual return/_both_cls jobs, before the next composition. -/
noncomputable def markedTowerPlainSourceLowerFreshLoop (unplaced fresh : Nat) (pickedReturn : Bool)
    (previous older : List (Bool×Nat)) (cone : LayerConePickerKey×Int) :
    List (NumericPopulationRow fresh layerOutgoingCellClasses) → FiniteWeightedTable MarkedTowerPlainSourceExpandKey →
      MarkedTowerPlainSourceLowerEngine → FiniteWeightedTable MarkedTowerPlainSourceExpandKey×MarkedTowerPlainSourceLowerEngine
  | [],prior,cache => (prior,cache)
  | row::rows,prior,cache =>
    let weight := markedTowerRefinedSourceLowerMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val cache.lower
    let run := markedTowerPlainSourceLowerJobLoop
      (markedTowerPlainSourceLowerRowJobs unplaced fresh pickedReturn previous older cone row weight.1)
      prior {cache with lower:=weight.2}
    markedTowerPlainSourceLowerFreshLoop unplaced fresh pickedReturn previous older cone rows run.1 run.2

theorem marked_tower_plain_source_lower_ENTIRE_fresh_loop (unplaced fresh : Nat) (pickedReturn : Bool)
    (previous older : List (Bool×Nat)) (cone : LayerConePickerKey×Int)
    (rows : List (NumericPopulationRow fresh layerOutgoingCellClasses))
    (prior : FiniteWeightedTable MarkedTowerPlainSourceExpandKey) (cache : MarkedTowerPlainSourceLowerEngine) (valid : MarkedTowerPlainSourceClassModels cache.engine) :
    let run := markedTowerPlainSourceLowerFreshLoop unplaced fresh pickedReturn previous older cone rows prior cache
    (run.1,run.2.engine)=markedTowerPlainSourceExpandCachedJobLoop
      (rows.flatMap (fun row => markedTowerPlainSourceLowerRowJobs unplaced fresh pickedReturn previous older cone row
        (numericSequentialMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val))) prior cache.engine := by
  induction rows generalizing prior cache with
  | nil => rfl
  | cons row rows ih =>
    have helper := marked_tower_plain_source_lower_ENTIRE_job_loop
      (markedTowerPlainSourceLowerRowJobs unplaced fresh pickedReturn previous older cone row
        (markedTowerRefinedSourceLowerMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val cache.lower).1)
      prior {cache with lower:=(markedTowerRefinedSourceLowerMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val cache.lower).2} valid
    have value := congrArg Prod.fst helper
    have state := congrArg Prod.snd helper
    dsimp only at value state
    have nextValid := Eq.mp (congrArg MarkedTowerPlainSourceClassModels state.symm)
      (marked_tower_plain_source_expand_ENTIRE_cached_job_loop _ prior cache.engine valid).2
    dsimp only [markedTowerPlainSourceLowerFreshLoop]
    rw [ih _ _ nextValid,List.flatMap_cons,marked_tower_plain_source_lower_ENTIRE_old_jobs_append,
      value,state,marked_tower_refined_source_lower_ENTIRE_multinomial]

noncomputable def markedTowerPlainSourceLowerConeLoop (unplaced fresh : Nat) (pickedReturn : Bool)
    (previous older : List (Bool×Nat)) :
    FiniteWeightedTable LayerConePickerKey → FiniteWeightedTable MarkedTowerPlainSourceExpandKey →
      MarkedTowerPlainSourceLowerEngine → FiniteWeightedTable MarkedTowerPlainSourceExpandKey×MarkedTowerPlainSourceLowerEngine
  | [],prior,cache => (prior,cache)
  | cone::cones,prior,cache =>
    let comps := markedTowerRefinedSourceLowerCompositions fresh layerOutgoingCellClasses.elements.length cache.lower
    let rows := (markedTowerRefinedSourceLowerRows fresh layerOutgoingCellClasses comps.1
      (marked_tower_refined_source_lower_ENTIRE_compositions _ _ cache.lower)).map (numericCompositionPopulation fresh layerOutgoingCellClasses)
    let run := markedTowerPlainSourceLowerFreshLoop unplaced fresh pickedReturn previous older cone rows prior {cache with lower:=comps.2}
    markedTowerPlainSourceLowerConeLoop unplaced fresh pickedReturn previous older cones run.1 run.2

theorem marked_tower_plain_source_lower_ENTIRE_cone_loop (unplaced fresh : Nat) (pickedReturn : Bool)
    (previous older : List (Bool×Nat)) (cones : FiniteWeightedTable LayerConePickerKey)
    (prior : FiniteWeightedTable MarkedTowerPlainSourceExpandKey) (cache : MarkedTowerPlainSourceLowerEngine) (valid : MarkedTowerPlainSourceClassModels cache.engine) :
    let run := markedTowerPlainSourceLowerConeLoop unplaced fresh pickedReturn previous older cones prior cache
    (run.1,run.2.engine)=markedTowerPlainSourceExpandCachedJobLoop
      (cones.flatMap (fun cone => (numericPopulationRowListing fresh layerOutgoingCellClasses).elements.flatMap
        (fun row => markedTowerPlainSourceLowerRowJobs unplaced fresh pickedReturn previous older cone row
          (numericSequentialMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val)))) prior cache.engine := by
  induction cones generalizing prior cache with
  | nil => rfl
  | cons cone cones ih =>
    have helper := marked_tower_plain_source_lower_ENTIRE_fresh_loop unplaced fresh pickedReturn previous older cone
      (numericPopulationRowListing fresh layerOutgoingCellClasses).elements prior
      {cache with lower:=(markedTowerRefinedSourceLowerCompositions fresh layerOutgoingCellClasses.elements.length cache.lower).2} valid
    have value := congrArg Prod.fst helper
    have state := congrArg Prod.snd helper
    dsimp only at value state
    have nextValid := Eq.mp (congrArg MarkedTowerPlainSourceClassModels state.symm)
      (marked_tower_plain_source_expand_ENTIRE_cached_job_loop _ prior cache.engine valid).2
    simp only [numericPopulationRowListing] at value state nextValid
    dsimp only [markedTowerPlainSourceLowerConeLoop]
    rw [marked_tower_refined_source_lower_ENTIRE_rows,ih _ _ nextValid,List.flatMap_cons,
      marked_tower_plain_source_lower_ENTIRE_old_jobs_append,value,state]
    rfl

/-- Actual nested lower-LRU execution. No prewarming or guessed job
stock: every nested source call consumes its immediately previous state. -/
noncomputable def markedTowerPlainSourceLowerTransitions
    (plain single late unplaced fresh : Nat) (pickedReturn : Bool)
    (previous older : List (Bool×Nat)) (cache : MarkedTowerPlainSourceLowerEngine) :
    FiniteWeightedTable MarkedTowerPlainSourceExpandKey×MarkedTowerPlainSourceLowerEngine :=
  let regimes := markedTowerRefinedSourceLowerCones plain single late cache.lower
  let run := markedTowerPlainSourceLowerConeLoop unplaced fresh pickedReturn previous older regimes.1 [] {cache with lower:=regimes.2}
  (weightedTableRemoveZeros run.1,run.2)

theorem marked_tower_plain_source_lower_ENTIRE_expand_jobs
    (plain single late unplaced fresh : Nat) (pickedReturn : Bool) (previous older : List (Bool×Nat)) :
    (markedTowerRefinedSourceConeRegimes plain single late).flatMap (fun cone =>
      (numericPopulationRowListing fresh layerOutgoingCellClasses).elements.flatMap (fun row =>
        markedTowerPlainSourceLowerRowJobs unplaced fresh pickedReturn previous older cone row
          (numericSequentialMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val)))=
      markedTowerPlainSourceExpandJobs plain single late unplaced fresh pickedReturn previous older := by
  simp only [markedTowerPlainSourceLowerRowJobs,markedTowerPlainSourceExpandJobs,markedTowerRefinedSourceExpandFreshRows,
    weightedTableBind,weightedTableScale,weightedTablePushforward,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]

/-- Exact runtime helper state AND exact signed transition dictionary,
not just equality of its weighted total. Lower caches remain independent. -/
theorem marked_tower_plain_source_lower_ENTIRE_transitions
    (plain single late unplaced fresh : Nat) (pickedReturn : Bool)
    (previous older : List (Bool×Nat)) (cache : MarkedTowerPlainSourceLowerEngine) (valid : MarkedTowerPlainSourceClassModels cache.engine) :
    let run := markedTowerPlainSourceLowerTransitions plain single late unplaced fresh pickedReturn previous older cache
    (run.1,run.2.engine)=markedTowerPlainSourceExpandCachedTransitions plain single late unplaced fresh pickedReturn previous older cache.engine := by
  have helper := marked_tower_plain_source_lower_ENTIRE_cone_loop unplaced fresh pickedReturn previous older
    (markedTowerRefinedSourceLowerCones plain single late cache.lower).1 []
    {cache with lower:=(markedTowerRefinedSourceLowerCones plain single late cache.lower).2} valid
  have value := congrArg Prod.fst helper
  have state := congrArg Prod.snd helper
  dsimp only at value state
  dsimp only [markedTowerPlainSourceLowerTransitions,markedTowerPlainSourceExpandCachedTransitions]
  rw [value,state,marked_tower_refined_source_lower_ENTIRE_cones,marked_tower_plain_source_lower_ENTIRE_expand_jobs]




/-- The SAME interleaved lower-LRU run yields every original numeric
incoming consumer and retains the complete local class/pair invariant. -/
theorem marked_tower_plain_source_lower_ENTIRE_native_incoming
    (plain single late unplaced fresh : Nat) (pickedReturn : Bool) (previous older : Bool → Nat)
    (cache : MarkedTowerPlainSourceLowerEngine) (valid : MarkedTowerPlainSourceClassModels cache.engine)
    (observe : MarkedTowerPlainSourceExpandKey → Int) :
    let run := markedTowerPlainSourceLowerTransitions plain single late unplaced fresh pickedReturn
      (layerPlainProductionClassList previous) (layerPlainProductionClassList older) cache
    weightedTableObservation run.1 observe=
      (Binomial unplaced fresh : Int)*weightedTableObservation (layerPlainProductionFreshRowTable fresh)
        (fun row => layerNumericPacketTransition plain single late pickedReturn (fun code => (row.val code).val)
          (fun summary => weightedTableObservation
            (layerPlainProductionBothTable previous older summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn)
            (fun outcome => observe (markedTowerPlainSourceExpandKey summary outcome)))) ∧
      MarkedTowerPlainSourceClassModels run.2.engine := by
  have sim := marked_tower_plain_source_lower_ENTIRE_transitions plain single late unplaced fresh pickedReturn
    (layerPlainProductionClassList previous) (layerPlainProductionClassList older) cache valid
  have exactRun := marked_tower_plain_source_expand_ENTIRE_actual_helper_execution plain single late unplaced fresh pickedReturn
    (layerPlainProductionClassList previous) (layerPlainProductionClassList older) cache.engine valid
  have value := (congrArg Prod.fst sim).trans exactRun.1
  have state := congrArg Prod.snd sim
  dsimp only at value state ⊢
  rw [value,state]
  exact ⟨marked_tower_plain_source_expand_ENTIRE_numeric_incoming_observation plain single late unplaced fresh pickedReturn previous older observe,exactRun.2⟩

/-- Literal source recursion key retains BOTH physical class words,
ordered masks, unplaced count and return status. -/
structure MarkedTowerPlainSourceCacheKey where
  previousMask : List Bool
  olderMask : List Bool
  previousClasses : List (Bool×Nat)
  olderClasses : List (Bool×Nat)
  unplaced : Nat
  returnStatus : Nat
  deriving DecidableEq

def markedTowerPlainSourceEncodeCache {C : Type} (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : MarkedTowerPlainSourceCacheKey :=
  ⟨cones.elements.map cache.previousCones,cones.elements.map cache.olderCones,
    layerPlainProductionClassList (fun positive => if positive then 0 else cache.previousPhysical),
    layerPlainProductionClassList cache.olderPhysical,cache.unplacedPhysical,cache.returnStatus⟩

def markedTowerPlainSourceExpandChildRequest {C : Type} (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (key : MarkedTowerPlainSourceExpandKey) : MarkedTowerPlainSourceCacheKey :=
  ⟨cones.elements.map chosen,cones.elements.map (fun c => cache.previousCones c || cache.olderCones c),
    if fresh=0 then [] else [(false,fresh)],key.1,cache.unplacedPhysical-fresh,
    if pickedReturn || decide (cache.returnStatus=2) then 2 else cache.returnStatus⟩

theorem marked_tower_plain_source_expand_ENTIRE_child_coordinates
    {C : Type} (cones : FiniteListing C) (cache : LayerPlainProductionCacheData C) (chosen : C → Bool)
    (fresh : Nat) (pickedReturn : Bool) (key : MarkedTowerPlainSourceExpandKey)
    (canonical : key.1=layerPlainProductionClassList (layerPlainProductionClassLookup key.1)) :
    markedTowerPlainSourceExpandChildRequest cones cache chosen fresh pickedReturn key=
      markedTowerPlainSourceEncodeCache cones (layerPlainProductionCacheNext cache chosen fresh
        (layerPlainProductionClassLookup key.1) pickedReturn) := by
  unfold markedTowerPlainSourceExpandChildRequest markedTowerPlainSourceEncodeCache layerPlainProductionCacheNext
  congr 1
  · simp [layerPlainProductionClassList]
  · cases pickedReturn <;> simp only [Bool.false_or,Bool.true_or,Bool.false_eq_true,ite_eq_left]
    by_cases done : cache.returnStatus=2 <;> simp [done]

/-- The actual helper output derives the canonical child-class word.
No desired class alphabet is given to the source transition loop. -/
theorem marked_tower_plain_source_expand_ENTIRE_transition_class_word
    (plain single late unplaced fresh : Nat) (pickedReturn : Bool) (previous older : List (Bool×Nat)) :
    WeightedTableKeyProperty (fun key : MarkedTowerPlainSourceExpandKey =>
      key.1=layerPlainProductionClassList (layerPlainProductionClassLookup key.1))
      (markedTowerPlainSourceExpandTransitions plain single late unplaced fresh pickedReturn previous older) := by
  unfold markedTowerPlainSourceExpandTransitions markedTowerPlainSourceExpandAccumulator
  apply weighted_table_remove_zeros_key_property
  apply marked_tower_source_cell_loop_ENTIRE_key_property
  · apply weighted_table_remove_zeros_key_property
    unfold markedTowerPlainSourceExpandRawRows
    apply weighted_table_bind_key_property
    intro job member
    unfold markedTowerPlainSourceExpandJobRows
    apply weighted_table_pushforward_key_property
    intro row inside
    obtain ⟨counts,same⟩ := marked_tower_plain_source_both_ENTIRE_output_classes
      job.1.2.1.1 job.1.2.1.2 job.1.2.2.1.1 job.1.2.2.1.2 job.1.2.2.2.1 job.1.2.2.2.2 row inside
    change row.1.1=layerPlainProductionClassList (layerPlainProductionClassLookup row.1.1)
    rw [same]
    congr 1
    funext positive
    exact (layer_plain_production_class_lookup counts positive).symm
  · intro row member;cases member

/-- Every actual emitted child request has the exact native next-cache
coordinates; canonicalization is discharged from actual source output. -/
theorem marked_tower_plain_source_lower_ENTIRE_child_coordinates
    {C : Type} (cones : FiniteListing C) (parent : LayerPlainProductionCacheData C) (chosen : C → Bool)
    (plain single late fresh : Nat) (pickedReturn : Bool) (previous older : List (Bool×Nat))
    (cache : MarkedTowerPlainSourceLowerEngine) (valid : MarkedTowerPlainSourceClassModels cache.engine) :
    ∀ row∈(markedTowerPlainSourceLowerTransitions plain single late parent.unplacedPhysical fresh pickedReturn previous older cache).1,
      markedTowerPlainSourceExpandChildRequest cones parent chosen fresh pickedReturn row.1=
        markedTowerPlainSourceEncodeCache cones (layerPlainProductionCacheNext parent chosen fresh
          (layerPlainProductionClassLookup row.1.1) pickedReturn) := by
  have sim := marked_tower_plain_source_lower_ENTIRE_transitions plain single late parent.unplacedPhysical fresh pickedReturn previous older cache valid
  have source := marked_tower_plain_source_expand_ENTIRE_actual_helper_execution plain single late parent.unplacedPhysical fresh pickedReturn previous older cache.engine valid
  have value := (congrArg Prod.fst sim).trans source.1
  dsimp only at value
  rw [value]
  intro row member
  exact marked_tower_plain_source_expand_ENTIRE_child_coordinates cones parent chosen fresh pickedReturn row.1
    (marked_tower_plain_source_expand_ENTIRE_transition_class_word plain single late parent.unplacedPhysical fresh pickedReturn previous older row member)

def markedTowerPlainSourceExpandOutputKey (key : MarkedTowerPlainSourceExpandKey) (output : Nat×Nat×Bool) : Nat×Nat×Bool :=
  layerPlainKeyShift (key.2.2.1,key.2.1,key.2.2.2) output

theorem marked_tower_plain_source_expand_ENTIRE_output_coordinates
    (key : MarkedTowerPlainSourceExpandKey) (output : Nat×Nat×Bool) :
    markedTowerPlainSourceExpandOutputKey key output=
      (output.1+key.2.2.1,output.2.1+key.2.1,output.2.2 || key.2.2.2) := by
  simp only [markedTowerPlainSourceExpandOutputKey,layerPlainKeyShift,Nat.add_comm,Bool.or_comm]

/-- The surviving transition dictionary is queried in order; every child
output row is retained before the additive writes, including zero rows. -/
noncomputable def markedTowerPlainSourceExpandOutputRows {C : Type} (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (transitions : FiniteWeightedTable MarkedTowerPlainSourceExpandKey)
    (rec : MarkedTowerPlainSourceCacheKey → FiniteWeightedTable (Nat×Nat×Bool)) : FiniteWeightedTable (Nat×Nat×Bool) :=
  weightedTableBind transitions (fun key => weightedTablePushforward (markedTowerPlainSourceExpandOutputKey key)
    (rec (markedTowerPlainSourceExpandChildRequest cones cache chosen fresh pickedReturn key)))

noncomputable def markedTowerPlainSourceExpandWrite {C : Type} (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (transitions : FiniteWeightedTable MarkedTowerPlainSourceExpandKey)
    (rec : MarkedTowerPlainSourceCacheKey → FiniteWeightedTable (Nat×Nat×Bool))
    (prior : FiniteWeightedTable (Nat×Nat×Bool)) : FiniteWeightedTable (Nat×Nat×Bool) :=
  markedTowerSourceOrderedCellLoop 1
    (markedTowerPlainSourceExpandOutputRows cones cache chosen fresh pickedReturn transitions rec) prior


/-- All seven global helper stocks are carried by the actual plain
transition run. Only the three arithmetic LRUs are replaced. -/
structure MarkedTowerPlainSourceGlobalEngine where
  engine : MarkedTowerPlainSourceClassContext
  helpers : MarkedTowerRefinedSourceLiteralGlobalStock

noncomputable def markedTowerPlainSourceGlobalTransitions
    (plain single late unplaced fresh : Nat) (pickedReturn : Bool) (previous older : List (Bool×Nat))
    (cache : MarkedTowerPlainSourceGlobalEngine) : FiniteWeightedTable MarkedTowerPlainSourceExpandKey×MarkedTowerPlainSourceGlobalEngine :=
  let run := markedTowerPlainSourceLowerTransitions plain single late unplaced fresh pickedReturn previous older
    ⟨cache.engine,cache.helpers.lower.scalar⟩
  (run.1,⟨run.2.engine,{cache.helpers with lower:={cache.helpers.lower with scalar:=run.2.lower}}⟩)

theorem marked_tower_plain_source_global_ENTIRE_helper_retention
    (plain single late unplaced fresh : Nat) (pickedReturn : Bool) (previous older : List (Bool×Nat))
    (cache : MarkedTowerPlainSourceGlobalEngine) :
    let run := (markedTowerPlainSourceGlobalTransitions plain single late unplaced fresh pickedReturn previous older cache).2
    run.helpers.autos=cache.helpers.autos ∧ run.helpers.shapes=cache.helpers.shapes ∧
      run.helpers.lower.focusData=cache.helpers.lower.focusData ∧ run.helpers.lower.masks=cache.helpers.lower.masks :=
  ⟨rfl,rfl,rfl,rfl⟩

noncomputable def markedTowerPlainSourceGlobalCold (helpers : MarkedTowerRefinedSourceLiteralGlobalStock) :
    MarkedTowerPlainSourceGlobalEngine := ⟨markedTowerPlainSourceClassCold,helpers⟩

/-- Exact concrete transition rows and local models for the SAME seven-
helper execution, valid for arbitrary warm global helper populations. -/
theorem marked_tower_plain_source_global_ENTIRE_execution
    (plain single late unplaced fresh : Nat) (pickedReturn : Bool) (previous older : List (Bool×Nat))
    (cache : MarkedTowerPlainSourceGlobalEngine) (valid : MarkedTowerPlainSourceClassModels cache.engine) :
    let run := markedTowerPlainSourceGlobalTransitions plain single late unplaced fresh pickedReturn previous older cache
    run.1=markedTowerPlainSourceExpandTransitions plain single late unplaced fresh pickedReturn previous older ∧
      MarkedTowerPlainSourceClassModels run.2.engine := by
  have sim := marked_tower_plain_source_lower_ENTIRE_transitions plain single late unplaced fresh pickedReturn previous older
    ⟨cache.engine,cache.helpers.lower.scalar⟩ valid
  have source := marked_tower_plain_source_expand_ENTIRE_actual_helper_execution plain single late unplaced fresh pickedReturn previous older cache.engine valid
  have value := (congrArg Prod.fst sim).trans source.1
  have state := congrArg Prod.snd sim
  dsimp only at state
  refine ⟨value,?_⟩
  change MarkedTowerPlainSourceClassModels (markedTowerPlainSourceLowerTransitions plain single late unplaced fresh pickedReturn
    previous older ⟨cache.engine,cache.helpers.lower.scalar⟩).2.engine
  rw [state]
  exact source.2

/-- Whole parametric _expand output operator: actual helper phase, every
supplied callee row, exact offsets and additive writes. Callee state is separate. -/
theorem marked_tower_plain_source_global_ENTIRE_expand_write
    {C : Type} (cones : FiniteListing C) (parent : LayerPlainProductionCacheData C) (chosen : C → Bool)
    (plain single late fresh : Nat) (pickedReturn : Bool) (previous older : Bool → Nat)
    (cache : MarkedTowerPlainSourceGlobalEngine) (valid : MarkedTowerPlainSourceClassModels cache.engine)
    (rec : MarkedTowerPlainSourceCacheKey → FiniteWeightedTable (Nat×Nat×Bool))
    (prior : FiniteWeightedTable (Nat×Nat×Bool)) (consume : Nat×Nat×Bool → Int) :
    let run := markedTowerPlainSourceGlobalTransitions plain single late parent.unplacedPhysical fresh pickedReturn
      (layerPlainProductionClassList previous) (layerPlainProductionClassList older) cache
    weightedTableObservation (markedTowerPlainSourceExpandWrite cones parent chosen fresh pickedReturn run.1 rec prior) consume=
      weightedTableObservation prior consume+
        (Binomial parent.unplacedPhysical fresh : Int)*weightedTableObservation (layerPlainProductionFreshRowTable fresh)
          (fun row => layerNumericPacketTransition plain single late pickedReturn (fun code => (row.val code).val)
            (fun summary => weightedTableObservation
              (layerPlainProductionBothTable previous older summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn)
              (fun outcome => weightedTableObservation
                (rec (markedTowerPlainSourceExpandChildRequest cones parent chosen fresh pickedReturn
                  (markedTowerPlainSourceExpandKey summary outcome)))
                (fun output => consume (markedTowerPlainSourceExpandOutputKey
                  (markedTowerPlainSourceExpandKey summary outcome) output))))) ∧
      MarkedTowerPlainSourceClassModels run.2.engine := by
  have source := marked_tower_plain_source_global_ENTIRE_execution plain single late parent.unplacedPhysical fresh pickedReturn
    (layerPlainProductionClassList previous) (layerPlainProductionClassList older) cache valid
  refine ⟨?_,source.2⟩
  unfold markedTowerPlainSourceExpandWrite
  rw [marked_tower_source_cell_loop_ENTIRE_observation,Int.one_mul]
  unfold markedTowerPlainSourceExpandOutputRows
  rw [weighted_table_bind_observation]
  simp only [weighted_table_pushforward_observation]
  rw [source.1]
  exact congrArg (fun value => weightedTableObservation prior consume+value)
    (marked_tower_plain_source_expand_ENTIRE_numeric_incoming_observation plain single late parent.unplacedPhysical fresh pickedReturn
      previous older (fun key => weightedTableObservation (rec (markedTowerPlainSourceExpandChildRequest cones parent chosen fresh pickedReturn key))
        (fun output => consume (markedTowerPlainSourceExpandOutputKey key output))))

/-- Cold local class caches derive correctness from execution while all
seven shared global helpers may already be warm. The callee remains explicit. -/
theorem marked_tower_plain_source_global_ENTIRE_cold_expand_write
    {C : Type} (cones : FiniteListing C) (parent : LayerPlainProductionCacheData C) (chosen : C → Bool)
    (plain single late fresh : Nat) (pickedReturn : Bool) (previous older : Bool → Nat)
    (helpers : MarkedTowerRefinedSourceLiteralGlobalStock)
    (rec : MarkedTowerPlainSourceCacheKey → FiniteWeightedTable (Nat×Nat×Bool))
    (prior : FiniteWeightedTable (Nat×Nat×Bool)) (consume : Nat×Nat×Bool → Int) :
    let run := markedTowerPlainSourceGlobalTransitions plain single late parent.unplacedPhysical fresh pickedReturn
      (layerPlainProductionClassList previous) (layerPlainProductionClassList older) (markedTowerPlainSourceGlobalCold helpers)
    weightedTableObservation (markedTowerPlainSourceExpandWrite cones parent chosen fresh pickedReturn run.1 rec prior) consume=
      weightedTableObservation prior consume+
        (Binomial parent.unplacedPhysical fresh : Int)*weightedTableObservation (layerPlainProductionFreshRowTable fresh)
          (fun row => layerNumericPacketTransition plain single late pickedReturn (fun code => (row.val code).val)
            (fun summary => weightedTableObservation
              (layerPlainProductionBothTable previous older summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn)
              (fun outcome => weightedTableObservation
                (rec (markedTowerPlainSourceExpandChildRequest cones parent chosen fresh pickedReturn
                  (markedTowerPlainSourceExpandKey summary outcome)))
                (fun output => consume (markedTowerPlainSourceExpandOutputKey
                  (markedTowerPlainSourceExpandKey summary outcome) output))))) ∧
      MarkedTowerPlainSourceClassModels run.2.engine :=
  marked_tower_plain_source_global_ENTIRE_expand_write cones parent chosen plain single late fresh pickedReturn previous older
    (markedTowerPlainSourceGlobalCold helpers) marked_tower_plain_source_class_cache_ENTIRE_cold rec prior consume

def markedTowerPlainSourceExpandConeKind {C : Type} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (target : C) : LayerConePickerKind :=
  let predecessors := cones.elements.filter (fun a => decide (focus a=some target))
  if predecessors.any cache.previousCones then
    if predecessors.length=1 then .single else .plain
  else .late

theorem marked_tower_plain_source_expand_ENTIRE_actual_cone_classification {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (target : C) :
    markedTowerPlainSourceExpandConeKind cones focus cache target=
      layerPlainProductionCacheConeKind cones focus cache target := by
  have previous : (cones.elements.filter (fun a => decide (focus a=some target))).any cache.previousCones=
      layerPlainProductionForcedPreviousCheck cones focus cache target := by
    simp only [List.any_filter,layerPlainProductionForcedPreviousCheck]
  have singleton := marked_tower_refined_source_expand_ENTIRE_singleton_predecessor_count cones focus target
  unfold markedTowerPlainSourceExpandConeKind layerPlainProductionCacheConeKind
  dsimp only
  rw [previous]
  simp only [singleton]

def markedTowerPlainSourceExpandActualKinds {C : Type} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) : List LayerConePickerKind :=
  (cones.elements.filter chosen).map (markedTowerPlainSourceExpandConeKind cones focus cache)

theorem marked_tower_plain_source_expand_ENTIRE_actual_kind_counts {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) :
    markedTowerPlainSourceExpandActualKinds cones focus cache chosen=
      layerPlainProductionCacheConeKinds cones focus cache chosen := by
  unfold markedTowerPlainSourceExpandActualKinds layerPlainProductionCacheConeKinds
  apply List.map_congr_left
  intro target _
  exact marked_tower_plain_source_expand_ENTIRE_actual_cone_classification cones focus cache target


/-- Actual record execution derives the three cone-regime populations
from the original focus predecessors and selected/previous masks. -/
noncomputable def markedTowerPlainSourceExpandAtRecord {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (parent : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (rec : MarkedTowerPlainSourceCacheKey → FiniteWeightedTable (Nat×Nat×Bool))
    (prior : FiniteWeightedTable (Nat×Nat×Bool)) (cache : MarkedTowerPlainSourceGlobalEngine) :
    FiniteWeightedTable (Nat×Nat×Bool)×MarkedTowerPlainSourceGlobalEngine :=
  let kinds := markedTowerPlainSourceExpandActualKinds cones focus parent chosen
  let transitions := markedTowerPlainSourceGlobalTransitions (layerConePickerKindCount .plain kinds)
    (layerConePickerKindCount .single kinds) (layerConePickerKindCount .late kinds) parent.unplacedPhysical fresh pickedReturn
    (layerPlainProductionClassList (fun positive => if positive then 0 else parent.previousPhysical))
    (layerPlainProductionClassList parent.olderPhysical) cache
  (markedTowerPlainSourceExpandWrite cones parent chosen fresh pickedReturn transitions.1 rec prior,transitions.2)

/-- Actual unrefined _expand helper phase and parametric record operator:
all seven helper stocks, native incoming/class census, full recursive request
and output writes. Recursive callee/memo state remains a required join. -/
theorem marked_tower_plain_source_expand_ENTIRE_actual_record_execution
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) (parent : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (rec : MarkedTowerPlainSourceCacheKey → FiniteWeightedTable (Nat×Nat×Bool))
    (prior : FiniteWeightedTable (Nat×Nat×Bool)) (cache : MarkedTowerPlainSourceGlobalEngine)
    (valid : MarkedTowerPlainSourceClassModels cache.engine) (consume : Nat×Nat×Bool → Int) :
    let run := markedTowerPlainSourceExpandAtRecord cones focus parent chosen fresh pickedReturn rec prior cache
    weightedTableObservation run.1 consume=weightedTableObservation prior consume+
      (Binomial parent.unplacedPhysical fresh : Int)*layerPlainProductionCacheIncoming cones focus parent chosen fresh pickedReturn
        (fun summary => weightedTableObservation (layerPlainProductionBothCacheTable parent summary)
          (fun outcome => weightedTableObservation
            (rec (markedTowerPlainSourceExpandChildRequest cones parent chosen fresh pickedReturn
              (markedTowerPlainSourceExpandKey summary outcome)))
            (fun output => consume (markedTowerPlainSourceExpandOutputKey
              (markedTowerPlainSourceExpandKey summary outcome) output)))) ∧
      MarkedTowerPlainSourceClassModels run.2.engine := by
  let kinds := markedTowerPlainSourceExpandActualKinds cones focus parent chosen
  have source := marked_tower_plain_source_global_ENTIRE_expand_write cones parent chosen
    (layerConePickerKindCount .plain kinds) (layerConePickerKindCount .single kinds) (layerConePickerKindCount .late kinds)
    fresh pickedReturn (fun positive => if positive then 0 else parent.previousPhysical) parent.olderPhysical cache valid rec prior consume
  refine ⟨source.1.trans ?_,source.2⟩
  have kindValues := marked_tower_plain_source_expand_ENTIRE_actual_kind_counts cones focus parent chosen
  change kinds=layerPlainProductionCacheConeKinds cones focus parent chosen at kindValues
  simp only [kindValues,layerPlainProductionCacheIncoming,layerPlainProductionBothCacheTable,
    layerPlainProductionFreshRowTable,weightedTableObservation,List.map_map,Function.comp_def]

end ReducibleFlow.Formal


/-! FR632: literal plain recursive value, every raw output word and source/native cache coordinates. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The actual canonical Boolean source word is empty exactly when BOTH
physical class populations vanish; no positivity premise is supplied. -/
theorem marked_tower_plain_source_dp_ENTIRE_class_list_empty (counts : Bool → Nat) :
    layerPlainProductionClassList counts=[] ↔ counts false=0 ∧ counts true=0 := by
  by_cases zero : counts false=0 <;> by_cases one : counts true=0 <;>
    simp [layerPlainProductionClassList,zero,one]

def markedTowerPlainSourceDPFirst {C : Type} (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : Bool :=
  cones.elements.all (fun c => decide (cache.previousCones c=false ∧ cache.olderCones c=false)) &&
    decide (cache.previousPhysical=0 ∧ layerPlainProductionClassList cache.olderPhysical=[] ∧ cache.returnStatus≠2)

theorem marked_tower_plain_source_dp_ENTIRE_first_iff {C : Type} (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) :
    markedTowerPlainSourceDPFirst cones cache=true ↔
      (∀ c,cache.previousCones c=false ∧ cache.olderCones c=false) ∧
        cache.previousPhysical=0 ∧ layerPlainProductionClassList cache.olderPhysical=[] ∧ cache.returnStatus≠2 := by
  simp only [markedTowerPlainSourceDPFirst,Bool.and_eq_true,decide_eq_true_eq,layer_plain_production_all_true]

theorem marked_tower_plain_source_dp_ENTIRE_first_native {C : Type} (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) :
    markedTowerPlainSourceDPFirst cones cache=layerPlainProductionCacheFirstCheck cones cache := by
  apply Bool.eq_iff_iff.mpr
  rw [marked_tower_plain_source_dp_ENTIRE_first_iff,layer_plain_cache_first_check_iff,
    marked_tower_plain_source_dp_ENTIRE_class_list_empty]
  simp only [LayerPlainProductionCacheFirst,and_assoc]

def markedTowerPlainSourceDPNoPrevious {C : Type} (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : Bool :=
  !markedTowerPlainSourceDPFirst cones cache && decide (cache.previousPhysical=0)

def markedTowerPlainSourceDPCandidateCheck {C : Type} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (target : C) : Bool :=
  decide (cache.previousCones target=false ∧ cache.olderCones target=false) &&
    (cones.elements.all (fun a => decide (focus a=some target → cache.previousCones a=true ∨ cache.olderCones a=true)) &&
      (!markedTowerPlainSourceDPNoPrevious cones cache ||
        layerPlainProductionForcedPreviousCheck cones focus cache target))

theorem marked_tower_plain_source_dp_ENTIRE_candidate_iff {C : Type} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (target : C) :
    markedTowerPlainSourceDPCandidateCheck cones focus cache target=true ↔
      (cache.previousCones target=false ∧ cache.olderCones target=false) ∧
        (∀ a,focus a=some target → cache.previousCones a=true ∨ cache.olderCones a=true) ∧
          (markedTowerPlainSourceDPNoPrevious cones cache=true →
            layerPlainProductionForcedPreviousCheck cones focus cache target=true) := by
  cases shape : markedTowerPlainSourceDPNoPrevious cones cache <;>
    simp only [markedTowerPlainSourceDPCandidateCheck,shape,Bool.and_eq_true,decide_eq_true_eq,
      layer_plain_production_all_true,Bool.not_false,Bool.not_true,Bool.true_or,Bool.false_or,Bool.false_eq_true,true_implies,
      false_implies,and_true]

/-- Exactly the ordered source cands scan, including its no-prev-free
filter, over the original independent cone/focus/mask stocks. -/
def markedTowerPlainSourceDPCandidates {C : Type} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) : List C :=
  cones.elements.filter (markedTowerPlainSourceDPCandidateCheck cones focus cache)

theorem marked_tower_plain_source_dp_ENTIRE_candidate_member {C : Type} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (target : C) :
    target∈markedTowerPlainSourceDPCandidates cones focus cache ↔
      markedTowerPlainSourceDPCandidateCheck cones focus cache target=true := by
  simp only [markedTowerPlainSourceDPCandidates,List.mem_filter,and_iff_right (cones.complete target)]

def markedTowerPlainSourceDPFreshMax {C : Type} (cones : FiniteListing C) (cache : LayerPlainProductionCacheData C) : Nat :=
  if markedTowerPlainSourceDPNoPrevious cones cache then 0 else cache.unplacedPhysical

theorem marked_tower_plain_source_dp_ENTIRE_fresh_max_bound {C : Type}
    (cones : FiniteListing C) (cache : LayerPlainProductionCacheData C) :
    markedTowerPlainSourceDPFreshMax cones cache≤cache.unplacedPhysical := by
  cases shape : markedTowerPlainSourceDPNoPrevious cones cache <;> simp [markedTowerPlainSourceDPFreshMax,shape]

/-- Literal (0,1) or (0,) pr tuple. False precedes true. -/
def markedTowerPlainSourceDPReturnBits {C : Type} (cones : FiniteListing C) (cache : LayerPlainProductionCacheData C) : List Bool :=
  if cache.returnStatus=1 ∧ markedTowerPlainSourceDPNoPrevious cones cache=false then [false,true] else [false]

theorem marked_tower_plain_source_dp_ENTIRE_return_member {C : Type} (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) (pickedReturn : Bool) :
    pickedReturn∈markedTowerPlainSourceDPReturnBits cones cache ↔
      pickedReturn=false ∨ (pickedReturn=true ∧ cache.returnStatus=1 ∧ markedTowerPlainSourceDPNoPrevious cones cache=false) := by
  cases pickedReturn <;> by_cases pending : cache.returnStatus=1 ∧ markedTowerPlainSourceDPNoPrevious cones cache=false <;>
    simp [markedTowerPlainSourceDPReturnBits,pending]

def markedTowerPlainSourceDPWordListing {C : Type} [DecidableEq C] (candidates : List C) (unique : candidates.Nodup) :
    FiniteListing (MarkedTowerRefinedSourceDPCandidateWord candidates) where
  elements := (finListing (2^candidates.length)).elements.map (markedTowerRefinedSourceDPMaskLabels candidates unique).forward
  nodup := nodup_map_on (finListing _).nodup
    (fun _ _ _ _ same => label_iso_injective (markedTowerRefinedSourceDPMaskLabels candidates unique) same)
  complete word := List.mem_map.mpr ⟨(markedTowerRefinedSourceDPMaskLabels candidates unique).backward word,
    (finListing _).complete _,(markedTowerRefinedSourceDPMaskLabels candidates unique).right_inverse word⟩

abbrev MarkedTowerPlainSourceDPReturnChoice {C : Type} (cones : FiniteListing C) (cache : LayerPlainProductionCacheData C) :=
  {bit : Bool // bit∈markedTowerPlainSourceDPReturnBits cones cache}

def markedTowerPlainSourceDPReturnListing {C : Type} (cones : FiniteListing C) (cache : LayerPlainProductionCacheData C) :
    FiniteListing (MarkedTowerPlainSourceDPReturnChoice cones cache) :=
  computableSubtypeListing boolListing _

theorem marked_tower_plain_source_dp_ENTIRE_return_order {C : Type} (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) :
    (markedTowerPlainSourceDPReturnListing cones cache).elements.map Subtype.val=markedTowerPlainSourceDPReturnBits cones cache := by
  rw [markedTowerPlainSourceDPReturnListing,computable_subtype_listing_values]
  by_cases pending : cache.returnStatus=1 ∧ markedTowerPlainSourceDPNoPrevious cones cache=false <;>
    simp [markedTowerPlainSourceDPReturnBits,pending,boolListing]

abbrev MarkedTowerPlainSourceDPRecordCell {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (cache : LayerPlainProductionCacheData C) :=
  MarkedTowerRefinedSourceDPCandidateWord (markedTowerPlainSourceDPCandidates cones focus cache) ×
    (Fin (markedTowerPlainSourceDPFreshMax cones cache+1)×MarkedTowerPlainSourceDPReturnChoice cones cache)

def markedTowerPlainSourceDPRecordCells {C : Type} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) :
    FiniteListing (MarkedTowerPlainSourceDPRecordCell cones focus cache) :=
  productListing
    (markedTowerPlainSourceDPWordListing (markedTowerPlainSourceDPCandidates cones focus cache) (cones.nodup.filter _))
    (productListing (finListing (markedTowerPlainSourceDPFreshMax cones cache+1)) (markedTowerPlainSourceDPReturnListing cones cache))

def markedTowerPlainSourceDPRecordCellKey {C : Type} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (cell : MarkedTowerPlainSourceDPRecordCell cones focus cache) :
    LayerPlainProductionRawRecord cache :=
  ((cell.1.val,cell.2.2.val),⟨cell.2.1.val,Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ cell.2.1.isLt)
    (marked_tower_plain_source_dp_ENTIRE_fresh_max_bound cones cache))⟩)

/-- The source's complete scbits, then kf, then pr rectangle, with its
actual mask/fresh/return restrictions. Empty records are skipped later. -/
def markedTowerPlainSourceDPRawRecords {C : Type} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) :
    List (LayerPlainProductionRawRecord cache) :=
  (markedTowerPlainSourceDPRecordCells cones focus cache).elements.map (markedTowerPlainSourceDPRecordCellKey cones focus cache)

theorem marked_tower_plain_source_dp_ENTIRE_raw_record_unique {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (cache : LayerPlainProductionCacheData C) :
    (markedTowerPlainSourceDPRawRecords cones focus cache).Nodup := by
  apply nodup_map_on (markedTowerPlainSourceDPRecordCells cones focus cache).nodup
  intro first _ second _ same
  exact Prod.ext (Subtype.ext (congrArg (fun row => row.1.1) same))
    (Prod.ext (Fin.ext (congrArg (fun row => row.2.val) same)) (Subtype.ext (congrArg (fun row => row.1.2) same)))

theorem marked_tower_plain_source_dp_ENTIRE_raw_record_member {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRawRecord cache) :
    record∈markedTowerPlainSourceDPRawRecords cones focus cache ↔
      (∀ c,record.1.1 c=true → c∈markedTowerPlainSourceDPCandidates cones focus cache) ∧
        record.2.val≤markedTowerPlainSourceDPFreshMax cones cache ∧ record.1.2∈markedTowerPlainSourceDPReturnBits cones cache := by
  constructor
  · intro member
    obtain ⟨cell,_,same⟩ := List.mem_map.mp member
    subst record
    exact ⟨cell.1.property,Nat.le_of_lt_succ cell.2.1.isLt,cell.2.2.property⟩
  · rintro ⟨supported,bound,allowed⟩
    let cell : MarkedTowerPlainSourceDPRecordCell cones focus cache :=
      (⟨record.1.1,supported⟩,⟨record.2.val,Nat.lt_succ_of_le bound⟩,⟨record.1.2,allowed⟩)
    exact List.mem_map.mpr ⟨cell,(markedTowerPlainSourceDPRecordCells cones focus cache).complete cell,
      Prod.ext (Prod.ext rfl rfl) (Fin.ext rfl)⟩

def markedTowerPlainSourceDPNonemptyCheck {C : Type} (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) (record : LayerPlainProductionRawRecord cache) : Bool :=
  cones.elements.any record.1.1 || (record.1.2 || decide (0<record.2.val))

/-- Actual initial `any(fpred[j] for j in S)` rejection. -/
def markedTowerPlainSourceDPInitialCheck {C : Type} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRawRecord cache) : Bool :=
  if markedTowerPlainSourceDPFirst cones cache then
    cones.elements.all (fun target => !record.1.1 target || cones.elements.all (fun a => decide (focus a≠some target)))
  else true

theorem marked_tower_plain_source_dp_ENTIRE_initial_skip_derived {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRawRecord cache)
    (member : record∈markedTowerPlainSourceDPRawRecords cones focus cache) :
    markedTowerPlainSourceDPInitialCheck cones focus cache record=true := by
  unfold markedTowerPlainSourceDPInitialCheck
  split
  · rename_i first
    have masks := (marked_tower_plain_source_dp_ENTIRE_first_iff cones cache).mp first |>.1
    have supported := (marked_tower_plain_source_dp_ENTIRE_raw_record_member cones focus cache record).mp member |>.1
    apply (layer_plain_production_all_true cones _).mpr
    intro target
    cases chosen : record.1.1 target with
    | false => simp
    | true =>
      have candidate := (marked_tower_plain_source_dp_ENTIRE_candidate_iff cones focus cache target).mp
        ((marked_tower_plain_source_dp_ENTIRE_candidate_member cones focus cache target).mp (supported target chosen))
      simp only [Bool.not_true,Bool.false_or]
      apply (layer_plain_production_all_true cones _).mpr
      intro a
      apply decide_eq_true
      intro edge
      have placed := candidate.2.1 a edge
      obtain ⟨previous,older⟩ := masks a
      simp only [previous,older,Bool.false_eq_true,or_self] at placed
  · rfl

def markedTowerPlainSourceDPRecords {C : Type} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) :
    List (LayerPlainProductionRawRecord cache) :=
  (markedTowerPlainSourceDPRawRecords cones focus cache).filter (fun record =>
    markedTowerPlainSourceDPNonemptyCheck cones cache record && markedTowerPlainSourceDPInitialCheck cones focus cache record)

theorem marked_tower_plain_source_dp_ENTIRE_nonempty_iff {C : Type} (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) (record : LayerPlainProductionRawRecord cache) :
    markedTowerPlainSourceDPNonemptyCheck cones cache record=true ↔
      (∃ c,record.1.1 c=true) ∨ record.1.2=true ∨ 0<record.2.val := by
  simp only [markedTowerPlainSourceDPNonemptyCheck,Bool.or_eq_true,layer_plain_production_any_true,decide_eq_true_eq]

theorem marked_tower_plain_source_dp_ENTIRE_fed_iff {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRawRecord cache) :
    layerPlainProductionFedRecordCheck cones focus cache record=true ↔
      markedTowerPlainSourceDPNoPrevious cones cache=false ∨
        layerPlainProductionUnfedRecordCheck cones focus cache record=true := by
  unfold layerPlainProductionFedRecordCheck
  rw [←marked_tower_plain_source_dp_ENTIRE_first_native cones cache]
  change (_ || decide (0<cache.previousPhysical) || _)=true ↔ _
  by_cases zero : cache.previousPhysical=0
  · cases first : markedTowerPlainSourceDPFirst cones cache <;>
      simp [markedTowerPlainSourceDPNoPrevious,zero,first]
  · have pos : 0<cache.previousPhysical := by omega
    simp [markedTowerPlainSourceDPNoPrevious,zero,pos]

/-- ENTIRE literal source schedule is exactly the protected fed legal
record population, with source scbits/kf/pr order independently fixed
above. The initial focus skip is derived, not supplied as a grammar. -/
theorem marked_tower_plain_source_dp_ENTIRE_records_exact_member {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRawRecord cache) :
    record∈markedTowerPlainSourceDPRecords cones focus cache ↔
      layerPlainProductionRecordCheck cones focus cache record=true ∧
        layerPlainProductionFedRecordCheck cones focus cache record=true := by
  constructor
  · intro member
    obtain ⟨rawMember,accepted⟩ := List.mem_filter.mp member
    have raw := (marked_tower_plain_source_dp_ENTIRE_raw_record_member cones focus cache record).mp rawMember
    have nonempty := (marked_tower_plain_source_dp_ENTIRE_nonempty_iff cones cache record).mp (Bool.and_eq_true_iff.mp accepted).1
    have candidates : ∀ c,record.1.1 c=true →
        (cache.previousCones c=false ∧ cache.olderCones c=false) ∧
          (∀ a,focus a=some c → cache.previousCones a=true ∨ cache.olderCones a=true) ∧
            (markedTowerPlainSourceDPNoPrevious cones cache=true →
              layerPlainProductionForcedPreviousCheck cones focus cache c=true) := by
      intro c chosen
      exact (marked_tower_plain_source_dp_ENTIRE_candidate_iff cones focus cache c).mp
        ((marked_tower_plain_source_dp_ENTIRE_candidate_member cones focus cache c).mp (raw.1 c chosen))
    have returns := (marked_tower_plain_source_dp_ENTIRE_return_member cones cache record.1.2).mp raw.2.2
    constructor
    · apply (layer_plain_production_selection_check_iff cones focus cache _ _ _).mpr
      refine ⟨fun c chosen => (candidates c chosen).1,fun a c edge chosen => (candidates c chosen).2.1 a edge,
        ?_,Nat.le_trans raw.2.1 (marked_tower_plain_source_dp_ENTIRE_fresh_max_bound cones cache),nonempty⟩
      intro picked
      rcases returns with absent | present
      · rw [absent] at picked; cases picked
      · exact present.2.1
    · apply (marked_tower_plain_source_dp_ENTIRE_fed_iff cones focus cache record).mpr
      cases none : markedTowerPlainSourceDPNoPrevious cones cache with
      | false => exact Or.inl rfl
      | true =>
        apply Or.inr
        apply (layer_plain_unfed_record_check_iff cones focus cache record).mpr
        have fresh : record.2.val=0 := by
          have bound : record.2.val≤0 := by simpa [markedTowerPlainSourceDPFreshMax,none] using raw.2.1
          omega
        have absent : record.1.2=false := by
          rcases returns with absent | present
          · exact absent
          · rw [none] at present; cases present.2.2
        exact ⟨fresh,absent,fun c chosen => (candidates c chosen).2.2 none⟩
  · rintro ⟨checked,fed⟩
    have legal := (layer_plain_production_selection_check_iff cones focus cache
      record.1.1 record.2.val record.1.2).mp checked
    have restricted : markedTowerPlainSourceDPNoPrevious cones cache=true → record.2.val=0 ∧ record.1.2=false ∧
        ∀ c,record.1.1 c=true → layerPlainProductionForcedPreviousCheck cones focus cache c=true := by
      intro none
      have decoded := (marked_tower_plain_source_dp_ENTIRE_fed_iff cones focus cache record).mp fed
      rcases decoded with falseNone | unfed
      · rw [none] at falseNone; cases falseNone
      · exact (layer_plain_unfed_record_check_iff cones focus cache record).mp unfed
    have rawMember : record∈markedTowerPlainSourceDPRawRecords cones focus cache := by
      apply (marked_tower_plain_source_dp_ENTIRE_raw_record_member cones focus cache record).mpr
      refine ⟨?_,?_,?_⟩
      · intro c chosen
        apply (marked_tower_plain_source_dp_ENTIRE_candidate_member cones focus cache c).mpr
        apply (marked_tower_plain_source_dp_ENTIRE_candidate_iff cones focus cache c).mpr
        exact ⟨legal.conesUnplaced c chosen,fun a edge => legal.conesReady a c edge chosen,
          fun none => (restricted none).2.2 c chosen⟩
      · cases none : markedTowerPlainSourceDPNoPrevious cones cache with
        | false =>
          have bound : record.2.val≤cache.unplacedPhysical := legal.freshBound
          simpa [markedTowerPlainSourceDPFreshMax,none] using bound
        | true => simp [markedTowerPlainSourceDPFreshMax,none,(restricted none).1]
      · apply (marked_tower_plain_source_dp_ENTIRE_return_member cones cache record.1.2).mpr
        cases picked : record.1.2 with
        | false => exact Or.inl rfl
        | true =>
          refine Or.inr ⟨rfl,legal.returnPending picked,?_⟩
          cases none : markedTowerPlainSourceDPNoPrevious cones cache with
          | false => rfl
          | true => have absent := (restricted none).2.1; rw [picked] at absent; cases absent
    apply List.mem_filter.mpr
    exact ⟨rawMember,Bool.and_eq_true_iff.mpr
      ⟨(marked_tower_plain_source_dp_ENTIRE_nonempty_iff cones cache record).mpr legal.nonempty,
        marked_tower_plain_source_dp_ENTIRE_initial_skip_derived cones focus cache record rawMember⟩⟩

/-- Literal source nesting, including ascending integer mask order,
ascending fresh count and false-before-true return order. -/
theorem marked_tower_plain_source_dp_ENTIRE_raw_record_loop_order {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (cache : LayerPlainProductionCacheData C) :
    markedTowerPlainSourceDPRawRecords cones focus cache=
      (finListing (2^(markedTowerPlainSourceDPCandidates cones focus cache).length)).elements.flatMap (fun mask =>
        (finListing (markedTowerPlainSourceDPFreshMax cones cache+1)).elements.flatMap (fun fresh =>
          (markedTowerPlainSourceDPReturnBits cones cache).map (fun pickedReturn =>
            ((markedTowerRefinedSourceDPMask (markedTowerPlainSourceDPCandidates cones focus cache) mask,pickedReturn),
              (⟨fresh.val,Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ fresh.isLt)
                (marked_tower_plain_source_dp_ENTIRE_fresh_max_bound cones cache))⟩ : Fin (cache.unplacedPhysical+1)))))) := by
  unfold markedTowerPlainSourceDPRawRecords markedTowerPlainSourceDPRecordCells markedTowerPlainSourceDPWordListing
    productListing listProduct
  simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,
    markedTowerPlainSourceDPRecordCellKey,markedTowerRefinedSourceDPMaskLabels]
  apply congrArg (fun masks => (finListing (2^(markedTowerPlainSourceDPCandidates cones focus cache).length)).elements.flatMap masks)
  funext mask
  apply congrArg (fun counts => (finListing (markedTowerPlainSourceDPFreshMax cones cache+1)).elements.flatMap counts)
  funext fresh
  have returns := congrArg (List.map (fun pickedReturn =>
    ((markedTowerRefinedSourceDPMask (markedTowerPlainSourceDPCandidates cones focus cache) mask,pickedReturn),
      (⟨fresh.val,Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ fresh.isLt)
        (marked_tower_plain_source_dp_ENTIRE_fresh_max_bound cones cache))⟩ : Fin (cache.unplacedPhysical+1)))))
    (marked_tower_plain_source_dp_ENTIRE_return_order cones cache)
  simpa only [List.map_map,Function.comp_def,layerRefinedProductionCachePlain] using returns

abbrev MarkedTowerPlainSourceDPFedRecord {C : Type} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) :=
  {record : LayerPlainProductionRecord cones focus cache //
    layerPlainProductionFedRecordCheck cones focus cache record.val=true}

def markedTowerPlainSourceDPNativeFedListing {C : Type} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) :
    FiniteListing (MarkedTowerPlainSourceDPFedRecord cones focus cache) :=
  computableSubtypeListing (layerPlainProductionRecordListing cones focus cache) _

/-- Attach the independently proved legality/fed facts to the ENTIRE
literal source schedule, retaining its exact order and multiplicity. -/
def markedTowerPlainSourceDPRecordListing {C : Type} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) :
    FiniteListing (MarkedTowerPlainSourceDPFedRecord cones focus cache) where
  elements := (markedTowerPlainSourceDPRecords cones focus cache).attach.map (fun record =>
    ⟨⟨record.val,((marked_tower_plain_source_dp_ENTIRE_records_exact_member cones focus cache record.val).mp record.property).1⟩,
      ((marked_tower_plain_source_dp_ENTIRE_records_exact_member cones focus cache record.val).mp record.property).2⟩)
  nodup := by
    have unique := (marked_tower_plain_source_dp_ENTIRE_raw_record_unique cones focus cache).filter
      (fun record => markedTowerPlainSourceDPNonemptyCheck cones cache record && markedTowerPlainSourceDPInitialCheck cones focus cache record)
    have attached : (markedTowerPlainSourceDPRecords cones focus cache).attach.Nodup := by
      have mapped : ((markedTowerPlainSourceDPRecords cones focus cache).attach.map Subtype.val).Nodup := by
        rw [List.attach_map_subtype_val]
        exact unique
      exact List.Pairwise.of_map Subtype.val (fun _ _ different same => different (congrArg Subtype.val same)) mapped
    apply nodup_map_on attached
    intro first _ second _ same
    exact Subtype.ext (congrArg (fun record : MarkedTowerPlainSourceDPFedRecord cones focus cache => record.val.val) same)
  complete record := by
    have member := (marked_tower_plain_source_dp_ENTIRE_records_exact_member cones focus cache record.val.val).mpr
      ⟨record.val.property,record.property⟩
    exact List.mem_map.mpr ⟨⟨record.val.val,member⟩,List.mem_attach _ _,Subtype.ext (Subtype.ext rfl)⟩

theorem marked_tower_plain_source_dp_ENTIRE_records_native_permutation {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (cache : LayerPlainProductionCacheData C) :
    (markedTowerPlainSourceDPRecordListing cones focus cache).elements.Perm
      (markedTowerPlainSourceDPNativeFedListing cones focus cache).elements := by
  apply (List.perm_ext_iff_of_nodup (markedTowerPlainSourceDPRecordListing cones focus cache).nodup
    (markedTowerPlainSourceDPNativeFedListing cones focus cache).nodup).mpr
  intro record
  exact ⟨fun _ => (markedTowerPlainSourceDPNativeFedListing cones focus cache).complete record,
    fun _ => (markedTowerPlainSourceDPRecordListing cones focus cache).complete record⟩


def markedTowerPlainSourceDPSelectedCones {C : Type} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) : List C :=
  (markedTowerPlainSourceDPCandidates cones focus cache).filter chosen

theorem marked_tower_plain_source_dp_ENTIRE_selected_cone_roster {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRawRecord cache)
    (member : record∈markedTowerPlainSourceDPRawRecords cones focus cache) :
    markedTowerPlainSourceDPSelectedCones cones focus cache record.1.1=cones.elements.filter record.1.1 := by
  have supported := (marked_tower_plain_source_dp_ENTIRE_raw_record_member cones focus cache record).mp member |>.1
  unfold markedTowerPlainSourceDPSelectedCones markedTowerPlainSourceDPCandidates
  rw [List.filter_filter]
  apply List.filter_congr
  intro c _
  cases chosen : record.1.1 c with
  | false => simp
  | true =>
    have candidate := (marked_tower_plain_source_dp_ENTIRE_candidate_member cones focus cache c).mp (supported c chosen)
    simp only [candidate,Bool.and_true]

/-- First-layer source dd=len(S)+kf+pr, actual fresh previous cohort
and empty older classes are exactly the genuine native initial child. -/
theorem marked_tower_plain_source_dp_ENTIRE_initial_child_coordinates {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRawRecord cache)
    (member : record∈markedTowerPlainSourceDPRawRecords cones focus cache) :
    layerPlainProductionInitialTransition cones cache record.1.1 record.2.val record.1.2=
      (layerPlainProductionCacheNext cache record.1.1 record.2.val (fun _ => 0) record.1.2,
        ((markedTowerPlainSourceDPSelectedCones cones focus cache record.1.1).length+record.2.val+bitValue record.1.2,0,record.1.2)) := by
  rw [marked_tower_plain_source_dp_ENTIRE_selected_cone_roster cones focus cache record member]
  cases record.1.2 <;> rfl


/-- Actual transition dictionary fields determine a genuine strictly
smaller plain child; legality is derived from the source selection record. -/
def markedTowerPlainSourceExpandChild {C : Type} (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn)
    (key : MarkedTowerPlainSourceExpandKey) : LayerPlainProductionDescendingChild cones focus cache :=
  ⟨(layerPlainProductionCacheNext cache chosen fresh (layerPlainProductionClassLookup key.1) pickedReturn,
      (key.2.2.1,key.2.1,key.2.2.2)),
    layer_plain_cache_next_valid focus cache valid chosen fresh (layerPlainProductionClassLookup key.1) pickedReturn legal,
    layer_plain_cache_next_decreases cones focus cache chosen fresh (layerPlainProductionClassLookup key.1) pickedReturn legal⟩

noncomputable def markedTowerPlainSourceExpandChildren {C : Type} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn) :
    FiniteWeightedTable (LayerPlainProductionDescendingChild cones focus cache) :=
  let kinds := markedTowerPlainSourceExpandActualKinds cones focus cache chosen
  weightedTablePushforward (markedTowerPlainSourceExpandChild cones focus cache valid chosen fresh pickedReturn legal)
    (markedTowerPlainSourceExpandTransitions (layerConePickerKindCount .plain kinds) (layerConePickerKindCount .single kinds)
      (layerConePickerKindCount .late kinds) cache.unplacedPhysical fresh pickedReturn
      (layerPlainProductionClassList (fun positive => if positive then 0 else cache.previousPhysical))
      (layerPlainProductionClassList cache.olderPhysical))

/-- The complete actual source transition schedule has the native plain
incoming/class continuation, for EVERY child lookup and raw output key. -/
theorem marked_tower_plain_source_dp_ENTIRE_expand_child_observation
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn)
    (lookup : LayerPlainProductionLookup focus) (key : Nat×Nat×Bool) :
    weightedTableObservation (markedTowerPlainSourceExpandChildren cones focus cache valid chosen fresh pickedReturn legal)
      (layerPlainProductionChildObservation cones focus cache lookup key)=
      (Binomial cache.unplacedPhysical fresh : Int)*layerPlainProductionCacheIncoming cones focus cache chosen fresh pickedReturn
        (fun summary => layerPlainProductionClassLookupStep cones focus cache valid chosen fresh pickedReturn legal summary lookup key) := by
  unfold markedTowerPlainSourceExpandChildren
  rw [weighted_table_pushforward_observation,marked_tower_plain_source_expand_ENTIRE_numeric_incoming_observation,
    marked_tower_plain_source_expand_ENTIRE_actual_kind_counts]
  simp only [layerPlainProductionCacheIncoming,layerPlainProductionFreshRowTable,weightedTableObservation,List.map_map,Function.comp_def]
  rfl

noncomputable def markedTowerPlainSourceDPRecordChildren {C : Type} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (record : MarkedTowerPlainSourceDPFedRecord cones focus cache) :
    FiniteWeightedTable (LayerPlainProductionDescendingChild cones focus cache) :=
  let chosen := record.val.val.1.1
  let fresh := record.val.val.2.val
  let pickedReturn := record.val.val.1.2
  let legal := layer_plain_cache_record_legal cones focus cache record.val
  if markedTowerPlainSourceDPFirst cones cache then
    [(layerPlainProductionInitialChild cones focus cache valid chosen fresh pickedReturn legal,
      (Binomial cache.unplacedPhysical fresh : Int))]
  else markedTowerPlainSourceExpandChildren cones focus cache valid chosen fresh pickedReturn legal

theorem marked_tower_plain_source_dp_ENTIRE_each_record_observation
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (record : MarkedTowerPlainSourceDPFedRecord cones focus cache) (lookup : LayerPlainProductionLookup focus) (key : Nat×Nat×Bool) :
    weightedTableObservation (markedTowerPlainSourceDPRecordChildren cones focus cache valid record)
      (layerPlainProductionChildObservation cones focus cache lookup key)=
      (Binomial cache.unplacedPhysical record.val.val.2.val : Int)*
        layerPlainProductionRecordLookupStep cones focus cache valid record.val lookup key := by
  unfold markedTowerPlainSourceDPRecordChildren layerPlainProductionRecordLookupStep
  dsimp only
  rw [marked_tower_plain_source_dp_ENTIRE_first_native]
  split
  · simp only [weightedTableObservation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
    rfl
  · exact marked_tower_plain_source_dp_ENTIRE_expand_child_observation cones focus cache valid
      record.val.val.1.1 record.val.val.2.val record.val.val.1.2 _ lookup key

noncomputable def markedTowerPlainSourceDPChildren {C : Type} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) :
    FiniteWeightedTable (LayerPlainProductionDescendingChild cones focus cache) :=
  (markedTowerPlainSourceDPRecordListing cones focus cache).elements.flatMap
    (markedTowerPlainSourceDPRecordChildren cones focus cache valid)

/-- Every source mask/fresh/return branch and all its actual child requests
agree with the independent pruned native continuation at every order. -/
theorem marked_tower_plain_source_dp_ENTIRE_children_observation
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (lookup : LayerPlainProductionLookup focus) (key : Nat×Nat×Bool) :
    weightedTableObservation (markedTowerPlainSourceDPChildren cones focus cache valid)
      (layerPlainProductionChildObservation cones focus cache lookup key)=
      layerPlainProductionPrunedLookupStep cones focus cache valid lookup key := by
  let value := fun record : LayerPlainProductionRecord cones focus cache =>
    (Binomial cache.unplacedPhysical record.val.2.val : Int)*layerPlainProductionRecordLookupStep cones focus cache valid record lookup key
  have each := congrArg List.sum (List.map_congr_left
    (l := (markedTowerPlainSourceDPRecordListing cones focus cache).elements)
    (fun record _ => marked_tower_plain_source_dp_ENTIRE_each_record_observation cones focus cache valid record lookup key))
  have order := permutation_sum_integer ((marked_tower_plain_source_dp_ENTIRE_records_native_permutation cones focus cache).map
    (fun record => value record.val))
  have values := congrArg (fun records : List (LayerPlainProductionRecord cones focus cache) => (records.map value).sum)
    (computable_subtype_listing_values (layerPlainProductionRecordListing cones focus cache)
      (fun record => layerPlainProductionFedRecordCheck cones focus cache record.val=true))
  simp only [List.map_map,Function.comp_def] at values
  have filtered := marked_tower_refined_source_dp_ENTIRE_filtered_record_sum
    (layerPlainProductionRecordListing cones focus cache).elements
    (fun record => decide (layerPlainProductionFedRecordCheck cones focus cache record.val=true)) value
  simp only [decide_eq_true_eq] at filtered
  rw [markedTowerPlainSourceDPChildren,weighted_table_flatmap_observation]
  exact each.trans (order.trans (values.trans filtered))


/-- Literal terminal mask/unplaced/pending-return predicate. -/
def markedTowerPlainSourceDPTerminal {C : Type} (cones : FiniteListing C) (cache : LayerPlainProductionCacheData C) : Bool :=
  cones.elements.all (fun c => cache.previousCones c || cache.olderCones c) &&
    decide (cache.unplacedPhysical=0 ∧ cache.returnStatus≠1)

theorem marked_tower_plain_source_dp_ENTIRE_terminal_native
    {C : Type} (cones : FiniteListing C) (cache : LayerPlainProductionCacheData C) :
    markedTowerPlainSourceDPTerminal cones cache=layerPlainProductionCacheTerminalCheck cones cache := rfl

/-- No nonempty selection survives at a true source terminal state. -/
theorem marked_tower_plain_source_dp_ENTIRE_terminal_records_empty
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (terminal : markedTowerPlainSourceDPTerminal cones cache=true) : markedTowerPlainSourceDPRecords cones focus cache=[] := by
  have done := (layer_plain_cache_terminal_check_iff cones cache).mp terminal
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro record member
  have checked := ((marked_tower_plain_source_dp_ENTIRE_records_exact_member cones focus cache record).mp member).1
  have legal := (layer_plain_production_selection_check_iff cones focus cache record.1.1 record.2.val record.1.2).mp checked
  rcases legal.nonempty with selected | returns | fresh
  · obtain ⟨c,chosen⟩ := selected
    have absent := legal.conesUnplaced c chosen
    rcases done.1 c with previous | older
    · rw [previous] at absent;cases absent.1
    · rw [older] at absent;cases absent.2
  · exact done.2.2 (legal.returnPending returns)
  · have bound := legal.freshBound
    have zero := done.2.1
    omega

theorem marked_tower_plain_source_dp_ENTIRE_terminal_children_empty
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (terminal : markedTowerPlainSourceDPTerminal cones cache=true) : markedTowerPlainSourceDPChildren cones focus cache valid=[] := by
  have empty := marked_tower_plain_source_dp_ENTIRE_terminal_records_empty cones focus cache terminal
  unfold markedTowerPlainSourceDPChildren
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro row member
  obtain ⟨record,_,inside⟩ := List.mem_flatMap.mp member
  have present := (marked_tower_plain_source_dp_ENTIRE_records_exact_member cones focus cache record.val.val).mpr
    ⟨record.val.property,record.property⟩
  rw [empty] at present
  cases present

/-- Unbudgeted strict-decreasing SOURCE recurrence. It retains zero result
cells and actual record/transition ordering; no compact native table defines it. -/
noncomputable def markedTowerPlainSourceRawTripleEvaluate {C : Type} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) :
    FiniteWeightedTable (Nat×Nat×Bool) :=
  if markedTowerPlainSourceDPTerminal cones cache then [((0,0,false),((2^cache.olderPhysical true : Nat):Int))]
  else markedTowerSourceOrderedCellLoop 1
    (weightedTableBind (markedTowerPlainSourceDPChildren cones focus cache valid) (fun child =>
      weightedTablePushforward (layerPlainKeyShift child.val.2)
        (markedTowerPlainSourceRawTripleEvaluate cones focus child.val.1 child.property.1))) []
termination_by layerPlainProductionCacheRemaining cones cache
decreasing_by exact child.property.2

/-- Native graph recurrence read through the actual source request stream.
Every recursive source child was proved strictly smaller. -/
theorem marked_tower_plain_source_dp_ENTIRE_native_recurrence
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a=some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) (key : Nat×Nat×Bool) :
    layerPlainProductionRecursiveLookup cones focus cache valid key=layerPlainProductionZeroLookup cones cache key+
      weightedTableObservation (markedTowerPlainSourceDPChildren cones focus cache valid)
        (layerPlainProductionChildObservation cones focus cache (layerPlainProductionRecursiveLookup cones focus) key) := by
  rw [layer_plain_recursive_lookup_recurrence cones focus acyclic,marked_tower_plain_source_dp_ENTIRE_children_observation]

/-- ENTIRE raw source dictionary lookup, including absent and impossible
keys, equals the independent native evaluator at every recursion depth. -/
theorem marked_tower_plain_source_raw_ENTIRE_triple_lookup
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a=some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) (key : Nat×Nat×Bool) :
    weightedTableLookup (markedTowerPlainSourceRawTripleEvaluate cones focus cache valid) key=
      layerPlainProductionRecursiveLookup cones focus cache valid key := by
  have all : ∀ n current (currentValid : LayerPlainProductionCacheValid focus current),
      layerPlainProductionCacheRemaining cones current=n → ∀ leaf,
        weightedTableLookup (markedTowerPlainSourceRawTripleEvaluate cones focus current currentValid) leaf=
          layerPlainProductionRecursiveLookup cones focus current currentValid leaf := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro current currentValid size leaf
      rw [marked_tower_plain_source_dp_ENTIRE_native_recurrence cones focus acyclic]
      rw [markedTowerPlainSourceRawTripleEvaluate]
      by_cases terminal : markedTowerPlainSourceDPTerminal cones current=true
      · rw [ite_eq_left terminal,marked_tower_plain_source_dp_ENTIRE_terminal_children_empty cones focus current currentValid terminal]
        have native : layerPlainProductionCacheTerminalCheck cones current=true := terminal
        simp only [layerPlainProductionZeroLookup,ite_eq_left native,weightedTableObservation,List.map_nil,List.sum_nil,Int.add_zero]
        rfl
      · rw [ite_eq_right terminal]
        have native : ¬layerPlainProductionCacheTerminalCheck cones current=true := terminal
        rw [layerPlainProductionZeroLookup,ite_eq_right native,Int.zero_add]
        unfold weightedTableLookup
        rw [marked_tower_source_cell_loop_ENTIRE_observation]
        simp only [weightedTableObservation,List.map_nil,List.sum_nil,Int.zero_add,Int.one_mul]
        change weightedTableLookup (weightedTableBind _ _) leaf=_
        rw [weighted_table_bind_lookup]
        apply weighted_table_observation_congr
        intro child
        rw [layer_plain_table_shift_lookup]
        apply layer_plain_shift_lookup_congr
        intro childKey
        exact ih (layerPlainProductionCacheRemaining cones child.val.1) (by have smaller := child.property.2;omega)
          child.val.1 child.property.1 rfl childKey
  exact all (layerPlainProductionCacheRemaining cones cache) cache valid rfl key


/-- Injective key encoding preserves the entire additive source loop,
including its insertion order and zero entries. -/
theorem marked_tower_plain_source_key_ENTIRE_cell_loop_transport
    {A B : Type} [DecidableEq A] [DecidableEq B] (mapping : A → B)
    (injective : ∀ a b,mapping a=mapping b → a=b) (mul : Int) (rows prior : FiniteWeightedTable A) :
    weightedTablePushforward mapping (markedTowerSourceOrderedCellLoop mul rows prior)=
      markedTowerSourceOrderedCellLoop mul (weightedTablePushforward mapping rows) (weightedTablePushforward mapping prior) := by
  induction rows generalizing prior with
  | nil => rfl
  | cons row rows ih =>
    rw [markedTowerSourceOrderedCellLoop,ih,marked_tower_refined_source_key_ENTIRE_insert_transport mapping injective]
    rfl

theorem marked_tower_plain_source_key_ENTIRE_bind_transport
    {A B D : Type} (mapping : B → D) (table : FiniteWeightedTable A) (branch : A → FiniteWeightedTable B) :
    weightedTablePushforward mapping (weightedTableBind table branch)=
      weightedTableBind table (fun key => weightedTablePushforward mapping (branch key)) := by
  unfold weightedTablePushforward weightedTableBind weightedTableScale
  rw [List.map_flatMap]
  simp only [List.map_map,Function.comp_def]

def markedTowerPlainSourceEmptyOutput (key : Nat×Nat×Bool) : MarkedTowerRefinedShapeCellKey := (key,[])

theorem marked_tower_plain_source_raw_ENTIRE_empty_output_injective
    (a b : Nat×Nat×Bool) (same : markedTowerPlainSourceEmptyOutput a=markedTowerPlainSourceEmptyOutput b) : a=b :=
  congrArg Prod.fst same

/-- Literal unrefined terminal row: BOTH raw physical class words
supply nh and the ms tuple is empty. -/
def markedTowerPlainSourceDPTerminalTable (key : MarkedTowerPlainSourceCacheKey) :
    FiniteWeightedTable MarkedTowerRefinedShapeCellKey :=
  [(((0,0,false),[]),(2^(layerPlainProductionClassLookup key.previousClasses true+
    layerPlainProductionClassLookup key.olderClasses true) : Nat))]

/-- The zero-positive previous cohort is derived from the encoded source
fresh word. Its terminal exponent is the actual older-positive population. -/
theorem marked_tower_plain_source_dp_ENTIRE_terminal_word_coordinates {C : Type}
    (cones : FiniteListing C) (cache : LayerPlainProductionCacheData C) :
    markedTowerPlainSourceDPTerminalTable (markedTowerPlainSourceEncodeCache cones cache)=
      [(((0,0,false),[]),((2^cache.olderPhysical true : Nat):Int))] := by
  simp [markedTowerPlainSourceDPTerminalTable,markedTowerPlainSourceEncodeCache,layer_plain_production_class_lookup]

/-- Faithful raw _dp word representation. The terminal branch creates
ONLY the empty ms tuple; every recursive output carries its child's ms. -/
noncomputable def markedTowerPlainSourceRawEvaluate {C : Type} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) :
    FiniteWeightedTable MarkedTowerRefinedShapeCellKey :=
  if markedTowerPlainSourceDPTerminal cones cache then markedTowerPlainSourceDPTerminalTable (markedTowerPlainSourceEncodeCache cones cache)
  else markedTowerSourceOrderedCellLoop 1
    (weightedTableBind (markedTowerPlainSourceDPChildren cones focus cache valid) (fun child =>
      weightedTablePushforward (markedTowerRefinedSourceRawShift child.val.2)
        (markedTowerPlainSourceRawEvaluate cones focus child.val.1 child.property.1))) []
termination_by layerPlainProductionCacheRemaining cones cache
decreasing_by exact child.property.2

/-- Actual raw source output is the exact empty-ms lift of its scalar
source recurrence, including every row, zero entry and insertion order. -/
theorem marked_tower_plain_source_raw_ENTIRE_empty_word_dictionary
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) :
    markedTowerPlainSourceRawEvaluate cones focus cache valid=
      weightedTablePushforward markedTowerPlainSourceEmptyOutput (markedTowerPlainSourceRawTripleEvaluate cones focus cache valid) := by
  have all : ∀ n current (currentValid : LayerPlainProductionCacheValid focus current),
      layerPlainProductionCacheRemaining cones current=n →
      markedTowerPlainSourceRawEvaluate cones focus current currentValid=
        weightedTablePushforward markedTowerPlainSourceEmptyOutput (markedTowerPlainSourceRawTripleEvaluate cones focus current currentValid) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro current currentValid size
      rw [markedTowerPlainSourceRawEvaluate,markedTowerPlainSourceRawTripleEvaluate]
      by_cases terminal : markedTowerPlainSourceDPTerminal cones current=true
      · rw [ite_eq_left terminal,ite_eq_left terminal,marked_tower_plain_source_dp_ENTIRE_terminal_word_coordinates];rfl
      · rw [ite_eq_right terminal,ite_eq_right terminal,
          marked_tower_plain_source_key_ENTIRE_cell_loop_transport markedTowerPlainSourceEmptyOutput
            marked_tower_plain_source_raw_ENTIRE_empty_output_injective]
        change markedTowerSourceOrderedCellLoop 1 _ []=markedTowerSourceOrderedCellLoop 1 _ []
        apply congrArg (fun rows => markedTowerSourceOrderedCellLoop 1 rows [])
        rw [marked_tower_plain_source_key_ENTIRE_bind_transport]
        apply congrArg (weightedTableBind (markedTowerPlainSourceDPChildren cones focus current currentValid))
        funext child
        rw [ih (layerPlainProductionCacheRemaining cones child.val.1) (by have smaller := child.property.2;omega)
          child.val.1 child.property.1 rfl]
        simp only [weightedTablePushforward,List.map_map,Function.comp_def]
        rfl
  exact all (layerPlainProductionCacheRemaining cones cache) cache valid rfl

theorem marked_tower_plain_source_raw_ENTIRE_empty_lift_lookup
    (table : FiniteWeightedTable (Nat×Nat×Bool)) (key : Nat×Nat×Bool) (word : List (Nat×Bool)) :
    weightedTableLookup (weightedTablePushforward markedTowerPlainSourceEmptyOutput table) (key,word)=
      if word=[] then weightedTableLookup table key else 0 := by
  by_cases empty : word=[]
  · subst word
    simp only [ite_true,weightedTableLookup,weighted_table_pushforward_observation]
    apply weighted_table_observation_congr
    intro candidate
    by_cases same : candidate=key <;> simp [markedTowerPlainSourceEmptyOutput,same]
  · rw [ite_eq_right empty]
    unfold weightedTableLookup
    rw [weighted_table_pushforward_observation]
    unfold weightedTableObservation
    have point : ∀ entry : (Nat×Nat×Bool)×Int,
        entry.2*(if markedTowerPlainSourceEmptyOutput entry.1=(key,word) then 1 else 0)=0 := by
      intro entry
      have different : markedTowerPlainSourceEmptyOutput entry.1≠(key,word) := by
        intro same;exact empty (congrArg Prod.snd same).symm
      simp only [ite_eq_right different,Int.mul_zero]
    rw [congrArg List.sum (List.map_congr_left (fun entry _ => point entry)),sum_map_zero_integer]

/-- ENTIRE actual raw-word lookup: every possible ms word is handled.
The empty-word law is derived by recursion, not an assumed output alphabet. -/
theorem marked_tower_plain_source_raw_ENTIRE_lookup
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a=some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (key : Nat×Nat×Bool) (word : List (Nat×Bool)) :
    weightedTableLookup (markedTowerPlainSourceRawEvaluate cones focus cache valid) (key,word)=
      if word=[] then layerPlainProductionRecursiveLookup cones focus cache valid key else 0 := by
  rw [marked_tower_plain_source_raw_ENTIRE_empty_word_dictionary,marked_tower_plain_source_raw_ENTIRE_empty_lift_lookup,
    marked_tower_plain_source_raw_ENTIRE_triple_lookup cones focus acyclic]

noncomputable def markedTowerPlainSourceRawFocusDPTable {C : Type} [DecidableEq C] (cones : FiniteListing C)
    (focus : RootedFocusForest C) (physical : Nat) (present : Bool) : FiniteWeightedTable MarkedTowerRefinedShapeCellKey :=
  markedTowerPlainSourceRawEvaluate cones focus.val (layerPlainProductionRootCache C physical present)
    (layer_plain_raw_root_cache_valid focus.val physical present)

/-- ALL original fixed-focus assembly counts are the raw source getter,
with arbitrary actual free/return populations and full raw output words. -/
theorem marked_tower_plain_source_raw_ENTIRE_original_focus_getter
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F)
    (focus : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c,¬allowed c → ∃ a,focus.val a=some c) (key : Nat×Nat×Bool) (word : List (Nat×Bool)) :
    weightedTableLookup (markedTowerPlainSourceRawFocusDPTable cones focus
      (frees.elements.length-bitValue ret.isSome) ret.isSome) (key,word)=
      if word=[] then fixedFocusAssemblyPlainTable cones frees focus allowed ret key else 0 := by
  rw [markedTowerPlainSourceRawFocusDPTable,marked_tower_plain_source_raw_ENTIRE_lookup cones focus.val focus.property]
  have original := layer_plain_raw_root_fixed_focus_table cones frees focus allowed ret portals key
  change layerPlainProductionRootLookup cones focus.val (frees.elements.length-bitValue ret.isSome) ret.isSome key=_ at original
  by_cases empty : word=[]
  · rw [ite_eq_left empty,ite_eq_left empty]
    exact original
  · simp only [ite_eq_right empty]


/-- In the all-allowed focus kernel the original graph getter has no
portal premise; every cone/free/actual return population remains explicit. -/
theorem marked_tower_plain_source_raw_ENTIRE_all_allowed_original_focus_getter
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F)
    (focus : RootedFocusForest C) (ret : Option F) (key : Nat×Nat×Bool) (word : List (Nat×Bool)) :
    weightedTableLookup (markedTowerPlainSourceRawFocusDPTable cones focus
      (frees.elements.length-bitValue ret.isSome) ret.isSome) (key,word)=
      if word=[] then fixedFocusAssemblyPlainTable cones frees focus (fun _ => True) ret key else 0 :=
  marked_tower_plain_source_raw_ENTIRE_original_focus_getter cones frees focus (fun _ => True) ret
    (fun _ impossible => False.elim (impossible trivial)) key word

/-- Native dictionary equality is observational, while the literal
source's exact zero-retaining order is protected by the empty-word law. -/
theorem marked_tower_plain_source_raw_ENTIRE_native_observation
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a=some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (consume : MarkedTowerRefinedShapeCellKey → Int) :
    weightedTableObservation (markedTowerPlainSourceRawEvaluate cones focus cache valid) consume=
      weightedTableObservation (layerPlainProductionRecursiveTable cones focus cache valid)
        (fun key => consume (markedTowerPlainSourceEmptyOutput key)) := by
  have lookups : ∀ raw : MarkedTowerRefinedShapeCellKey,
      weightedTableLookup (markedTowerPlainSourceRawEvaluate cones focus cache valid) raw=
        weightedTableLookup (weightedTablePushforward markedTowerPlainSourceEmptyOutput
          (layerPlainProductionRecursiveTable cones focus cache valid)) raw := by
    rintro ⟨key,word⟩
    rw [marked_tower_plain_source_raw_ENTIRE_lookup cones focus acyclic,
      marked_tower_plain_source_raw_ENTIRE_empty_lift_lookup,layer_plain_recursive_table_lookup cones focus acyclic]
  have result := weighted_table_lookup_observation_ext _ _ lookups consume
  rw [weighted_table_pushforward_observation] at result
  exact result

/-- Full native key coordinates extracted from the two literal source
class words. Zero-count classes are never guessed from a single total. -/
def markedTowerPlainSourceToNativeKey (key : MarkedTowerPlainSourceCacheKey) : LayerPlainProductionCacheKey :=
  ⟨key.previousMask,key.olderMask,layerPlainProductionClassLookup key.previousClasses false,
    layerPlainProductionClassLookup key.olderClasses false,layerPlainProductionClassLookup key.olderClasses true,
    key.unplaced,key.returnStatus⟩

def markedTowerPlainSourceFromNativeKey (key : LayerPlainProductionCacheKey) : MarkedTowerPlainSourceCacheKey :=
  ⟨key.previousMask,key.olderMask,layerPlainProductionClassList (fun positive => if positive then 0 else key.previousPhysical),
    layerPlainProductionClassList (fun positive => if positive then key.olderPositive else key.olderZero),key.unplacedPhysical,key.returnStatus⟩

theorem marked_tower_plain_source_key_ENTIRE_to_native_encode {C : Type} (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) :
    markedTowerPlainSourceToNativeKey (markedTowerPlainSourceEncodeCache cones cache)=layerPlainProductionEncodeCache cones cache := by
  simp only [markedTowerPlainSourceToNativeKey,markedTowerPlainSourceEncodeCache,layerPlainProductionEncodeCache,
    layer_plain_production_class_lookup,Bool.false_eq_true,ite_false]

theorem marked_tower_plain_source_key_ENTIRE_from_native_encode {C : Type} (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) :
    markedTowerPlainSourceFromNativeKey (layerPlainProductionEncodeCache cones cache)=markedTowerPlainSourceEncodeCache cones cache := by
  unfold markedTowerPlainSourceFromNativeKey layerPlainProductionEncodeCache markedTowerPlainSourceEncodeCache
  congr 2
  funext positive
  cases positive <;> rfl

theorem marked_tower_plain_source_key_ENTIRE_native_inverse (key : LayerPlainProductionCacheKey) :
    markedTowerPlainSourceToNativeKey (markedTowerPlainSourceFromNativeKey key)=key := by
  cases key
  simp [markedTowerPlainSourceToNativeKey,markedTowerPlainSourceFromNativeKey,layer_plain_production_class_lookup]

theorem marked_tower_plain_source_key_ENTIRE_encoded_source_inverse {C : Type} (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) :
    markedTowerPlainSourceFromNativeKey (markedTowerPlainSourceToNativeKey (markedTowerPlainSourceEncodeCache cones cache))=
      markedTowerPlainSourceEncodeCache cones cache := by
  rw [marked_tower_plain_source_key_ENTIRE_to_native_encode,marked_tower_plain_source_key_ENTIRE_from_native_encode]

/-- A literal source memo-key hit reflects the ENTIRE original native
state: both masks, both class populations, physical depletion and rstat. -/
theorem marked_tower_plain_source_key_ENTIRE_encode_injective {C : Type} (cones : FiniteListing C)
    (first second : LayerPlainProductionCacheData C)
    (same : markedTowerPlainSourceEncodeCache cones first=markedTowerPlainSourceEncodeCache cones second) : first=second := by
  apply layer_plain_encode_cache_injective cones first second
  rw [←marked_tower_plain_source_key_ENTIRE_to_native_encode cones first,
    ←marked_tower_plain_source_key_ENTIRE_to_native_encode cones second]
  exact congrArg markedTowerPlainSourceToNativeKey same

/-- Literal initial recursive request, with raw fresh word and empty
older word, rather than a supplied recursive-cache grammar. -/
def markedTowerPlainSourceDPInitialRequest {C : Type} (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) : MarkedTowerPlainSourceCacheKey :=
  ⟨cones.elements.map chosen,cones.elements.map (fun c => cache.previousCones c || cache.olderCones c),
    if fresh=0 then [] else [(false,fresh)],[],cache.unplacedPhysical-fresh,if pickedReturn then 2 else cache.returnStatus⟩

theorem marked_tower_plain_source_dp_ENTIRE_initial_request_coordinates {C : Type} (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) :
    markedTowerPlainSourceDPInitialRequest cones cache chosen fresh pickedReturn=
      markedTowerPlainSourceEncodeCache cones (layerPlainProductionInitialTransition cones cache chosen fresh pickedReturn).1 := by
  unfold markedTowerPlainSourceDPInitialRequest markedTowerPlainSourceEncodeCache layerPlainProductionInitialTransition layerPlainProductionCacheNext
  congr 1 <;> simp [layerPlainProductionClassList]


/-- The genuine initial _dp call has empty previous/older physical words,
zero masks, the full physical free stock and the literal pending-return flag. -/
theorem marked_tower_plain_source_dp_ENTIRE_root_key_coordinates
    {C : Type} (cones : FiniteListing C) (physical : Nat) (present : Bool) :
    markedTowerPlainSourceEncodeCache cones (layerPlainProductionRootCache C physical present)=
      ⟨cones.elements.map (fun _ => false),cones.elements.map (fun _ => false),[],[],physical,if present then 1 else 0⟩ := by
  simp [markedTowerPlainSourceEncodeCache,layerPlainProductionRootCache,layerPlainProductionClassList]

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Per-shape raw recursion memo, shared class/pair engine and all seven
persistent helper stocks. Only the local memo is reset on a new shape. -/
structure MarkedTowerPlainSourceRawContext where
  memo : List (MarkedTowerPlainSourceCacheKey×FiniteWeightedTable MarkedTowerRefinedShapeCellKey)
  global : MarkedTowerPlainSourceGlobalEngine
  engineModels : MarkedTowerPlainSourceClassModels global.engine

def MarkedTowerPlainSourceRawMemoModels {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (context : MarkedTowerPlainSourceRawContext) : Prop :=
  MarkedTowerSourceMemoModels (fun key table =>
    key.previousMask.length=cones.elements.length ∧ key.olderMask.length=cones.elements.length ∧
      ∀ cache (valid : LayerPlainProductionCacheValid focus cache),markedTowerPlainSourceEncodeCache cones cache=key →
        table=markedTowerPlainSourceRawEvaluate cones focus cache valid) context.memo

/-- ONE source record's genuine helper phase. Its children execute next,
before the following record is allowed to consult any shared helper. -/
noncomputable def markedTowerPlainSourceRawCachedRecordRequests {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (record : MarkedTowerPlainSourceDPFedRecord cones focus cache)
    (context : MarkedTowerPlainSourceRawContext) :
    FiniteWeightedTable (LayerPlainProductionDescendingChild cones focus cache)×MarkedTowerPlainSourceRawContext :=
  let chosen := record.val.val.1.1
  let fresh := record.val.val.2.val
  let pickedReturn := record.val.val.1.2
  let legal := layer_plain_cache_record_legal cones focus cache record.val
  if markedTowerPlainSourceDPFirst cones cache then
    ([(layerPlainProductionInitialChild cones focus cache valid chosen fresh pickedReturn legal,
      (Binomial cache.unplacedPhysical fresh : Int))],context)
  else
    let kinds := markedTowerPlainSourceExpandActualKinds cones focus cache chosen
    let run := markedTowerPlainSourceGlobalTransitions
      (layerConePickerKindCount .plain kinds) (layerConePickerKindCount .single kinds) (layerConePickerKindCount .late kinds)
      cache.unplacedPhysical fresh pickedReturn (layerPlainProductionClassList (fun positive => if positive then 0 else cache.previousPhysical))
      (layerPlainProductionClassList cache.olderPhysical) context.global
    have helper := marked_tower_plain_source_global_ENTIRE_execution
      (layerConePickerKindCount .plain kinds) (layerConePickerKindCount .single kinds) (layerConePickerKindCount .late kinds)
      cache.unplacedPhysical fresh pickedReturn (layerPlainProductionClassList (fun positive => if positive then 0 else cache.previousPhysical))
      (layerPlainProductionClassList cache.olderPhysical) context.global context.engineModels
    (weightedTablePushforward (markedTowerPlainSourceExpandChild cones focus cache valid chosen fresh pickedReturn legal) run.1,
      {context with global:=run.2,engineModels:=helper.2})

theorem marked_tower_plain_source_memo_ENTIRE_cached_record_requests {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (record : MarkedTowerPlainSourceDPFedRecord cones focus cache)
    (context : MarkedTowerPlainSourceRawContext) :
    let run := markedTowerPlainSourceRawCachedRecordRequests cones focus cache valid record context
    run.1=markedTowerPlainSourceDPRecordChildren cones focus cache valid record ∧ run.2.memo=context.memo := by
  unfold markedTowerPlainSourceRawCachedRecordRequests markedTowerPlainSourceDPRecordChildren
  dsimp only
  split
  · exact ⟨rfl,rfl⟩
  · let chosen := record.val.val.1.1
    let fresh := record.val.val.2.val
    let pickedReturn := record.val.val.1.2
    let kinds := markedTowerPlainSourceExpandActualKinds cones focus cache chosen
    have helper := marked_tower_plain_source_global_ENTIRE_execution
      (layerConePickerKindCount .plain kinds) (layerConePickerKindCount .single kinds) (layerConePickerKindCount .late kinds)
      cache.unplacedPhysical fresh pickedReturn (layerPlainProductionClassList (fun positive => if positive then 0 else cache.previousPhysical))
      (layerPlainProductionClassList cache.olderPhysical) context.global context.engineModels
    refine ⟨?_,rfl⟩
    rw [helper.1]
    rfl

abbrev MarkedTowerPlainSourceRawQuery {C : Type} (cones : FiniteListing C) (focus : C → Option C)
    (parent : LayerPlainProductionCacheData C) :=
  LayerPlainProductionDescendingChild cones focus parent → MarkedTowerPlainSourceRawContext →
    FiniteWeightedTable MarkedTowerRefinedShapeCellKey×MarkedTowerPlainSourceRawContext

/-- Actual sequential rec calls and _add_result writes. A returned
child's updated local memo AND shared helper engine feed its sibling. -/
noncomputable def markedTowerPlainSourceRawChildLoop {C : Type} (cones : FiniteListing C) (focus : C → Option C)
    (parent : LayerPlainProductionCacheData C) (query : MarkedTowerPlainSourceRawQuery cones focus parent) :
    FiniteWeightedTable (LayerPlainProductionDescendingChild cones focus parent) →
      FiniteWeightedTable MarkedTowerRefinedShapeCellKey → MarkedTowerPlainSourceRawContext →
        FiniteWeightedTable MarkedTowerRefinedShapeCellKey×MarkedTowerPlainSourceRawContext
  | [],prior,context => (prior,context)
  | entry::entries,prior,context =>
    let run := query entry.1 context
    let rows := weightedTablePushforward (markedTowerRefinedSourceRawShift entry.1.val.2) run.1
    markedTowerPlainSourceRawChildLoop cones focus parent query entries
      (markedTowerSourceOrderedCellLoop entry.2 rows prior) run.2

/-- Literal record interleaving: THIS record's helper calls, all its
recursive child calls/writes, then NEXT record using their updated engine. -/
noncomputable def markedTowerPlainSourceRawRecordLoop {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (parent : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus parent)
    (query : MarkedTowerPlainSourceRawQuery cones focus parent) :
    List (MarkedTowerPlainSourceDPFedRecord cones focus parent) → FiniteWeightedTable MarkedTowerRefinedShapeCellKey →
      MarkedTowerPlainSourceRawContext → FiniteWeightedTable MarkedTowerRefinedShapeCellKey×MarkedTowerPlainSourceRawContext
  | [],prior,context => (prior,context)
  | record::records,prior,context =>
    let requests := markedTowerPlainSourceRawCachedRecordRequests cones focus parent valid record context
    let run := markedTowerPlainSourceRawChildLoop cones focus parent query requests.1 prior requests.2
    markedTowerPlainSourceRawRecordLoop cones focus parent valid query records run.1 run.2

/-- ENTIRE literal raw _dp memo execution. Helper queries and child
queries are interleaved by source records; hits return exact stored raw
dictionaries, and every miss stores the raw result INCLUDING zero keys. -/
noncomputable def markedTowerPlainSourceRawMemoEvaluate {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (context : MarkedTowerPlainSourceRawContext) : FiniteWeightedTable MarkedTowerRefinedShapeCellKey×MarkedTowerPlainSourceRawContext :=
  let key := markedTowerPlainSourceEncodeCache cones cache
  match markedTowerSourceMemoFind key context.memo with
  | some table => (table,context)
  | none =>
    if markedTowerPlainSourceDPTerminal cones cache=true then
      let table := markedTowerPlainSourceDPTerminalTable (markedTowerPlainSourceEncodeCache cones cache)
      (table,{context with memo:=markedTowerSourceMemoStore key table context.memo})
    else
      let run := markedTowerPlainSourceRawRecordLoop cones focus cache valid
        (fun child childContext => markedTowerPlainSourceRawMemoEvaluate cones focus child.val.1 child.property.1 childContext)
        (markedTowerPlainSourceDPRecordListing cones focus cache).elements [] context
      (run.1,{run.2 with memo:=markedTowerSourceMemoStore key run.1 run.2.memo})
termination_by layerPlainProductionCacheRemaining cones cache
decreasing_by exact child.property.2


theorem marked_tower_plain_source_memo_ENTIRE_scaled_cell_loop
    (mul : Int) (rows prior : FiniteWeightedTable MarkedTowerRefinedShapeCellKey) :
    markedTowerSourceOrderedCellLoop mul rows prior=
      markedTowerSourceOrderedCellLoop 1 (weightedTableScale mul rows) prior := by
  induction rows generalizing prior with
  | nil => rfl
  | cons row rows ih =>
    simpa only [markedTowerSourceOrderedCellLoop,weightedTableScale,List.map_cons,Int.one_mul] using ih
      (weightedTableInsert (row.1,mul*row.2) prior)

theorem marked_tower_plain_source_memo_ENTIRE_bind_append {A : Type}
    (first second : FiniteWeightedTable A) (branch : A → FiniteWeightedTable MarkedTowerRefinedShapeCellKey) :
    weightedTableBind (first++second) branch=weightedTableBind first branch++weightedTableBind second branch := by
  exact List.flatMap_append

/-- The recursive contract is used only in loop lemmas. The whole
execution theorem below discharges it by strict physical-size descent. -/
def MarkedTowerPlainSourceRawQueryCorrect {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (parent : LayerPlainProductionCacheData C)
    (query : MarkedTowerPlainSourceRawQuery cones focus parent) : Prop :=
  ∀ child context,MarkedTowerPlainSourceRawMemoModels cones focus context →
    (query child context).1=markedTowerPlainSourceRawEvaluate cones focus child.val.1 child.property.1 ∧
      MarkedTowerPlainSourceRawMemoModels cones focus (query child context).2

theorem marked_tower_plain_source_memo_ENTIRE_child_loop {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (parent : LayerPlainProductionCacheData C)
    (query : MarkedTowerPlainSourceRawQuery cones focus parent)
    (correct : MarkedTowerPlainSourceRawQueryCorrect cones focus parent query)
    (children : FiniteWeightedTable (LayerPlainProductionDescendingChild cones focus parent))
    (prior : FiniteWeightedTable MarkedTowerRefinedShapeCellKey) (context : MarkedTowerPlainSourceRawContext)
    (models : MarkedTowerPlainSourceRawMemoModels cones focus context) :
    let run := markedTowerPlainSourceRawChildLoop cones focus parent query children prior context
    run.1=markedTowerSourceOrderedCellLoop 1
      (weightedTableBind children (fun child => weightedTablePushforward (markedTowerRefinedSourceRawShift child.val.2)
        (markedTowerPlainSourceRawEvaluate cones focus child.val.1 child.property.1))) prior ∧
      MarkedTowerPlainSourceRawMemoModels cones focus run.2 := by
  induction children generalizing prior context with
  | nil => exact ⟨rfl,models⟩
  | cons entry entries ih =>
    have child := correct entry.1 context models
    have tail := ih
      (markedTowerSourceOrderedCellLoop entry.2
        (weightedTablePushforward (markedTowerRefinedSourceRawShift entry.1.val.2) (query entry.1 context).1) prior)
      (query entry.1 context).2 child.2
    refine ⟨tail.1.trans ?_,tail.2⟩
    simp only [weightedTableBind,List.flatMap_cons]
    rw [marked_tower_source_cell_loop_ENTIRE_append]
    apply congrArg (fun p => markedTowerSourceOrderedCellLoop 1 _ p)
    rw [child.1,marked_tower_plain_source_memo_ENTIRE_scaled_cell_loop]

theorem marked_tower_plain_source_memo_ENTIRE_record_loop {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (parent : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus parent)
    (query : MarkedTowerPlainSourceRawQuery cones focus parent)
    (correct : MarkedTowerPlainSourceRawQueryCorrect cones focus parent query)
    (records : List (MarkedTowerPlainSourceDPFedRecord cones focus parent))
    (prior : FiniteWeightedTable MarkedTowerRefinedShapeCellKey) (context : MarkedTowerPlainSourceRawContext)
    (models : MarkedTowerPlainSourceRawMemoModels cones focus context) :
    let run := markedTowerPlainSourceRawRecordLoop cones focus parent valid query records prior context
    run.1=markedTowerSourceOrderedCellLoop 1
      (weightedTableBind (records.flatMap (markedTowerPlainSourceDPRecordChildren cones focus parent valid))
        (fun child => weightedTablePushforward (markedTowerRefinedSourceRawShift child.val.2)
          (markedTowerPlainSourceRawEvaluate cones focus child.val.1 child.property.1))) prior ∧
      MarkedTowerPlainSourceRawMemoModels cones focus run.2 := by
  induction records generalizing prior context with
  | nil => exact ⟨rfl,models⟩
  | cons record records ih =>
    let requests := markedTowerPlainSourceRawCachedRecordRequests cones focus parent valid record context
    have request := marked_tower_plain_source_memo_ENTIRE_cached_record_requests cones focus parent valid record context
    have requestModels : MarkedTowerPlainSourceRawMemoModels cones focus requests.2 := by
      change MarkedTowerSourceMemoModels _ requests.2.memo
      rw [request.2]
      exact models
    let run := markedTowerPlainSourceRawChildLoop cones focus parent query requests.1 prior requests.2
    have children := marked_tower_plain_source_memo_ENTIRE_child_loop cones focus parent query correct requests.1 prior requests.2 requestModels
    have tail := ih run.1 run.2 children.2
    refine ⟨tail.1.trans ?_,tail.2⟩
    simp only [List.flatMap_cons]
    rw [marked_tower_plain_source_memo_ENTIRE_bind_append,marked_tower_source_cell_loop_ENTIRE_append]
    apply congrArg (fun p => markedTowerSourceOrderedCellLoop 1 _ p)
    exact children.1.trans (congrArg (fun cs => markedTowerSourceOrderedCellLoop 1
      (weightedTableBind cs (fun child => weightedTablePushforward (markedTowerRefinedSourceRawShift child.val.2)
        (markedTowerPlainSourceRawEvaluate cones focus child.val.1 child.property.1))) prior) request.1)


theorem marked_tower_plain_source_memo_ENTIRE_store {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (context : MarkedTowerPlainSourceRawContext) (models : MarkedTowerPlainSourceRawMemoModels cones focus context)
    (table : FiniteWeightedTable MarkedTowerRefinedShapeCellKey)
    (same : table=markedTowerPlainSourceRawEvaluate cones focus cache valid) :
    MarkedTowerPlainSourceRawMemoModels cones focus
      {context with memo:=markedTowerSourceMemoStore (markedTowerPlainSourceEncodeCache cones cache) table context.memo} := by
  apply marked_tower_source_memo_ENTIRE_store _ _ _ _ models
  refine ⟨List.length_map _,List.length_map _,?_⟩
  intro other otherValid encoded
  have caches := marked_tower_plain_source_key_ENTIRE_encode_injective cones other cache encoded
  cases caches
  exact same

/-- ENTIRE actual raw memo execution, including shared helper-cache
interleaving, is EXACTLY the pure source raw dictionary. Every recursive
answer is proved by strict physical-size induction; no child-correctness
premise remains. Both local memo and shared helper invariants survive. -/
theorem marked_tower_plain_source_memo_ENTIRE_execution {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (context : MarkedTowerPlainSourceRawContext) (models : MarkedTowerPlainSourceRawMemoModels cones focus context) :
    let run := markedTowerPlainSourceRawMemoEvaluate cones focus cache valid context
    run.1=markedTowerPlainSourceRawEvaluate cones focus cache valid ∧
      MarkedTowerPlainSourceRawMemoModels cones focus run.2 := by
  have all : ∀ n current (currentValid : LayerPlainProductionCacheValid focus current),
      layerPlainProductionCacheRemaining cones current=n → ∀ input,
      MarkedTowerPlainSourceRawMemoModels cones focus input →
      let run := markedTowerPlainSourceRawMemoEvaluate cones focus current currentValid input
      run.1=markedTowerPlainSourceRawEvaluate cones focus current currentValid ∧
        MarkedTowerPlainSourceRawMemoModels cones focus run.2 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro current currentValid size input inputModels
      rw [markedTowerPlainSourceRawMemoEvaluate]
      cases found : markedTowerSourceMemoFind (markedTowerPlainSourceEncodeCache cones current) input.memo with
      | some table =>
        dsimp only
        have stored := marked_tower_source_memo_ENTIRE_find _ _ _ inputModels table found
        exact ⟨stored.2.2 current currentValid rfl,inputModels⟩
      | none =>
        dsimp only
        by_cases terminal : markedTowerPlainSourceDPTerminal cones current=true
        · rw [ite_eq_left terminal]
          have same : markedTowerPlainSourceDPTerminalTable (markedTowerPlainSourceEncodeCache cones current)=
              markedTowerPlainSourceRawEvaluate cones focus current currentValid := by
            rw [markedTowerPlainSourceRawEvaluate,ite_eq_left terminal]
          exact ⟨same,marked_tower_plain_source_memo_ENTIRE_store cones focus current currentValid input inputModels _ same⟩
        · rw [ite_eq_right terminal]
          let query : MarkedTowerPlainSourceRawQuery cones focus current :=
            fun child childContext => markedTowerPlainSourceRawMemoEvaluate cones focus child.val.1 child.property.1 childContext
          have correct : MarkedTowerPlainSourceRawQueryCorrect cones focus current query := by
            intro child childContext childModels
            exact ih (layerPlainProductionCacheRemaining cones child.val.1) (by have smaller := child.property.2; omega)
              child.val.1 child.property.1 rfl childContext childModels
          let run := markedTowerPlainSourceRawRecordLoop cones focus current currentValid query
            (markedTowerPlainSourceDPRecordListing cones focus current).elements [] input
          have executed := marked_tower_plain_source_memo_ENTIRE_record_loop cones focus current currentValid query correct
            (markedTowerPlainSourceDPRecordListing cones focus current).elements [] input inputModels
          have same : run.1=markedTowerPlainSourceRawEvaluate cones focus current currentValid := by
            rw [markedTowerPlainSourceRawEvaluate,ite_eq_right terminal]
            exact executed.1
          exact ⟨same,marked_tower_plain_source_memo_ENTIRE_store cones focus current currentValid run.2 executed.2 _ same⟩
  exact all (layerPlainProductionCacheRemaining cones cache) cache valid rfl context models

theorem marked_tower_plain_source_memo_ENTIRE_hit {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (context : MarkedTowerPlainSourceRawContext) (table : FiniteWeightedTable MarkedTowerRefinedShapeCellKey)
    (found : markedTowerSourceMemoFind (markedTowerPlainSourceEncodeCache cones cache) context.memo=some table) :
    markedTowerPlainSourceRawMemoEvaluate cones focus cache valid context=(table,context) := by
  rw [markedTowerPlainSourceRawMemoEvaluate,found]

theorem marked_tower_plain_source_memo_ENTIRE_returned_stored {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (context : MarkedTowerPlainSourceRawContext) :
    let run := markedTowerPlainSourceRawMemoEvaluate cones focus cache valid context
    markedTowerSourceMemoFind (markedTowerPlainSourceEncodeCache cones cache) run.2.memo=some run.1 := by
  rw [markedTowerPlainSourceRawMemoEvaluate]
  cases found : markedTowerSourceMemoFind (markedTowerPlainSourceEncodeCache cones cache) context.memo with
  | some table => exact found
  | none =>
    simp only
    split <;> exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_plain_source_memo_ENTIRE_repeat {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (context : MarkedTowerPlainSourceRawContext) :
    let run := markedTowerPlainSourceRawMemoEvaluate cones focus cache valid context
    markedTowerPlainSourceRawMemoEvaluate cones focus cache valid run.2=run :=
  marked_tower_plain_source_memo_ENTIRE_hit cones focus cache valid _ _
    (marked_tower_plain_source_memo_ENTIRE_returned_stored cones focus cache valid context)



/-- Every actual helper row's literal raw recursive key is recovered from
its typed child without losing either class word or mask. -/
theorem marked_tower_plain_source_memo_ENTIRE_global_child_key
    {C : Type} (cones : FiniteListing C) (parent : LayerPlainProductionCacheData C) (chosen : C → Bool)
    (plain single late fresh : Nat) (pickedReturn : Bool) (previous older : List (Bool×Nat))
    (context : MarkedTowerPlainSourceRawContext) :
    ∀ row∈(markedTowerPlainSourceGlobalTransitions plain single late parent.unplacedPhysical fresh pickedReturn previous older context.global).1,
      markedTowerPlainSourceExpandChildRequest cones parent chosen fresh pickedReturn row.1=
        markedTowerPlainSourceEncodeCache cones (layerPlainProductionCacheNext parent chosen fresh
          (layerPlainProductionClassLookup row.1.1) pickedReturn) := by
  have source := marked_tower_plain_source_global_ENTIRE_execution plain single late parent.unplacedPhysical fresh pickedReturn
    previous older context.global context.engineModels
  rw [source.1]
  intro row member
  exact marked_tower_plain_source_expand_ENTIRE_child_coordinates cones parent chosen fresh pickedReturn row.1
    (marked_tower_plain_source_expand_ENTIRE_transition_class_word plain single late parent.unplacedPhysical fresh pickedReturn previous older row member)

/-- Raw cache initialization resets ONLY this shape's recursion memo.
The shared engine, class/pair entries and all seven global stocks survive. -/
def markedTowerPlainSourceRawContextFresh (global : MarkedTowerPlainSourceGlobalEngine)
    (models : MarkedTowerPlainSourceClassModels global.engine) : MarkedTowerPlainSourceRawContext :=
  ⟨[],global,models⟩

theorem marked_tower_plain_source_memo_ENTIRE_fresh_models {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (global : MarkedTowerPlainSourceGlobalEngine)
    (models : MarkedTowerPlainSourceClassModels global.engine) :
    MarkedTowerPlainSourceRawMemoModels cones focus (markedTowerPlainSourceRawContextFresh global models) :=
  marked_tower_source_memo_ENTIRE_empty _

noncomputable def markedTowerPlainSourceRawContextCold (helpers : MarkedTowerRefinedSourceLiteralGlobalStock) : MarkedTowerPlainSourceRawContext :=
  markedTowerPlainSourceRawContextFresh (markedTowerPlainSourceGlobalCold helpers) marked_tower_plain_source_class_cache_ENTIRE_cold

/-- Whole raw shape call: its recursion memo starts fresh while the
immediately preceding shape's shared engine/helper state is retained. -/
noncomputable def markedTowerPlainSourceRawMemoFocusDPTable {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : RootedFocusForest C) (physical : Nat) (present : Bool)
    (context : MarkedTowerPlainSourceRawContext) : FiniteWeightedTable MarkedTowerRefinedShapeCellKey×MarkedTowerPlainSourceRawContext :=
  markedTowerPlainSourceRawMemoEvaluate cones focus.val (layerPlainProductionRootCache C physical present)
    (layer_plain_raw_root_cache_valid focus.val physical present)
    (markedTowerPlainSourceRawContextFresh context.global context.engineModels)

/-- END-TO-END source per-shape execution: exact raw dictionary, actual
recursive memo and the real shared engine/seven-helper state at every order. -/
theorem marked_tower_plain_source_memo_ENTIRE_focus_execution {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : RootedFocusForest C) (physical : Nat) (present : Bool)
    (context : MarkedTowerPlainSourceRawContext) :
    let run := markedTowerPlainSourceRawMemoFocusDPTable cones focus physical present context
    run.1=markedTowerPlainSourceRawFocusDPTable cones focus physical present ∧
      MarkedTowerPlainSourceRawMemoModels cones focus.val run.2 ∧
      markedTowerSourceMemoFind (markedTowerPlainSourceEncodeCache cones (layerPlainProductionRootCache C physical present)) run.2.memo=some run.1 := by
  have source := marked_tower_plain_source_memo_ENTIRE_execution cones focus.val
    (layerPlainProductionRootCache C physical present) (layer_plain_raw_root_cache_valid focus.val physical present)
    (markedTowerPlainSourceRawContextFresh context.global context.engineModels)
    (marked_tower_plain_source_memo_ENTIRE_fresh_models cones focus.val context.global context.engineModels)
  exact ⟨source.1,source.2,marked_tower_plain_source_memo_ENTIRE_returned_stored cones focus.val _ _ _⟩

/-- Actual cold/warm source per-shape getter counts EVERY original focus
assembly output, including absent keys and every nonempty raw ms tuple. -/
theorem marked_tower_plain_source_memo_ENTIRE_original_focus_getter
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (focus : RootedFocusForest C)
    (allowed : C → Prop) (ret : Option F) (portals : ∀ c,¬allowed c → ∃ a,focus.val a=some c)
    (key : Nat×Nat×Bool) (word : List (Nat×Bool)) (context : MarkedTowerPlainSourceRawContext) :
    weightedTableLookup (markedTowerPlainSourceRawMemoFocusDPTable cones focus
      (frees.elements.length-bitValue ret.isSome) ret.isSome context).1 (key,word)=
      if word=[] then fixedFocusAssemblyPlainTable cones frees focus allowed ret key else 0 := by
  rw [(marked_tower_plain_source_memo_ENTIRE_focus_execution cones focus
    (frees.elements.length-bitValue ret.isSome) ret.isSome context).1]
  exact marked_tower_plain_source_raw_ENTIRE_original_focus_getter cones frees focus allowed ret portals key word

/-- Genuine cold recursion AND engine state derives its cache invariants;
all seven global helpers may already be warm. No cache oracle is supplied. -/
theorem marked_tower_plain_source_memo_ENTIRE_cold_original_focus_getter
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (focus : RootedFocusForest C)
    (ret : Option F) (key : Nat×Nat×Bool) (word : List (Nat×Bool)) (helpers : MarkedTowerRefinedSourceLiteralGlobalStock) :
    weightedTableLookup (markedTowerPlainSourceRawMemoFocusDPTable cones focus
      (frees.elements.length-bitValue ret.isSome) ret.isSome (markedTowerPlainSourceRawContextCold helpers)).1 (key,word)=
      if word=[] then fixedFocusAssemblyPlainTable cones frees focus (fun _ => True) ret key else 0 :=
  marked_tower_plain_source_memo_ENTIRE_original_focus_getter cones frees focus (fun _ => True) ret
    (fun _ impossible => False.elim (impossible trivial)) key word (markedTowerPlainSourceRawContextCold helpers)

/-- All raw signed consumers of the SAME actual recursive memo call have
the independent original native dictionary count; raw zeros/order persist. -/
theorem marked_tower_plain_source_memo_ENTIRE_native_observation
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a=some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (context : MarkedTowerPlainSourceRawContext) (models : MarkedTowerPlainSourceRawMemoModels cones focus context)
    (consume : MarkedTowerRefinedShapeCellKey → Int) :
    weightedTableObservation (markedTowerPlainSourceRawMemoEvaluate cones focus cache valid context).1 consume=
      weightedTableObservation (layerPlainProductionRecursiveTable cones focus cache valid)
        (fun key => consume (markedTowerPlainSourceEmptyOutput key)) ∧
      MarkedTowerPlainSourceRawMemoModels cones focus (markedTowerPlainSourceRawMemoEvaluate cones focus cache valid context).2 := by
  have source := marked_tower_plain_source_memo_ENTIRE_execution cones focus cache valid context models
  exact ⟨(congrArg (fun table => weightedTableObservation table consume) source.1).trans
    (marked_tower_plain_source_raw_ENTIRE_native_observation cones focus acyclic cache valid consume),source.2⟩


/-- These four shared globals are read outside _dp and are retained
literally by every recursive helper/child/record branch. -/
def markedTowerPlainSourceRawProtectedGlobals (context : MarkedTowerPlainSourceRawContext) :=
  (context.global.helpers.autos,context.global.helpers.shapes,
    context.global.helpers.lower.focusData,context.global.helpers.lower.masks)

theorem marked_tower_plain_source_memo_ENTIRE_record_protected_globals
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (record : MarkedTowerPlainSourceDPFedRecord cones focus cache) (context : MarkedTowerPlainSourceRawContext) :
    markedTowerPlainSourceRawProtectedGlobals (markedTowerPlainSourceRawCachedRecordRequests cones focus cache valid record context).2=
      markedTowerPlainSourceRawProtectedGlobals context := by
  unfold markedTowerPlainSourceRawCachedRecordRequests
  dsimp only
  split <;> rfl

theorem marked_tower_plain_source_memo_ENTIRE_child_loop_protected_globals
    {C : Type} (cones : FiniteListing C) (focus : C → Option C) (parent : LayerPlainProductionCacheData C)
    (query : MarkedTowerPlainSourceRawQuery cones focus parent)
    (preserve : ∀ child context,markedTowerPlainSourceRawProtectedGlobals (query child context).2=
      markedTowerPlainSourceRawProtectedGlobals context)
    (children : FiniteWeightedTable (LayerPlainProductionDescendingChild cones focus parent))
    (prior : FiniteWeightedTable MarkedTowerRefinedShapeCellKey) (context : MarkedTowerPlainSourceRawContext) :
    markedTowerPlainSourceRawProtectedGlobals (markedTowerPlainSourceRawChildLoop cones focus parent query children prior context).2=
      markedTowerPlainSourceRawProtectedGlobals context := by
  induction children generalizing prior context with
  | nil => rfl
  | cons entry entries ih =>
    exact (ih (markedTowerSourceOrderedCellLoop entry.2
      (weightedTablePushforward (markedTowerRefinedSourceRawShift entry.1.val.2) (query entry.1 context).1) prior)
      (query entry.1 context).2).trans (preserve entry.1 context)

theorem marked_tower_plain_source_memo_ENTIRE_record_loop_protected_globals
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (parent : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus parent)
    (query : MarkedTowerPlainSourceRawQuery cones focus parent)
    (preserve : ∀ child context,markedTowerPlainSourceRawProtectedGlobals (query child context).2=
      markedTowerPlainSourceRawProtectedGlobals context)
    (records : List (MarkedTowerPlainSourceDPFedRecord cones focus parent))
    (prior : FiniteWeightedTable MarkedTowerRefinedShapeCellKey) (context : MarkedTowerPlainSourceRawContext) :
    markedTowerPlainSourceRawProtectedGlobals (markedTowerPlainSourceRawRecordLoop cones focus parent valid query records prior context).2=
      markedTowerPlainSourceRawProtectedGlobals context := by
  induction records generalizing prior context with
  | nil => rfl
  | cons record records ih =>
    let requests := markedTowerPlainSourceRawCachedRecordRequests cones focus parent valid record context
    let run := markedTowerPlainSourceRawChildLoop cones focus parent query requests.1 prior requests.2
    have children := marked_tower_plain_source_memo_ENTIRE_child_loop_protected_globals cones focus parent query preserve requests.1 prior requests.2
    exact (ih run.1 run.2).trans (children.trans
      (marked_tower_plain_source_memo_ENTIRE_record_protected_globals cones focus parent valid record context))

/-- ENTIRE actual recursion retains the four untouched global stocks.
The other three helper LRUs evolve through the literal interleaved calls. -/
theorem marked_tower_plain_source_memo_ENTIRE_protected_globals
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (context : MarkedTowerPlainSourceRawContext) :
    markedTowerPlainSourceRawProtectedGlobals (markedTowerPlainSourceRawMemoEvaluate cones focus cache valid context).2=
      markedTowerPlainSourceRawProtectedGlobals context := by
  have all : ∀ n current (currentValid : LayerPlainProductionCacheValid focus current),
      layerPlainProductionCacheRemaining cones current=n → ∀ input,
      markedTowerPlainSourceRawProtectedGlobals (markedTowerPlainSourceRawMemoEvaluate cones focus current currentValid input).2=
        markedTowerPlainSourceRawProtectedGlobals input := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro current currentValid size input
      rw [markedTowerPlainSourceRawMemoEvaluate]
      cases found : markedTowerSourceMemoFind (markedTowerPlainSourceEncodeCache cones current) input.memo with
      | some table => rfl
      | none =>
        dsimp only
        split
        · rfl
        · let query : MarkedTowerPlainSourceRawQuery cones focus current := fun child childContext =>
            markedTowerPlainSourceRawMemoEvaluate cones focus child.val.1 child.property.1 childContext
          have preserve : ∀ child childContext,markedTowerPlainSourceRawProtectedGlobals (query child childContext).2=
              markedTowerPlainSourceRawProtectedGlobals childContext := by
            intro child childContext
            exact ih (layerPlainProductionCacheRemaining cones child.val.1) (by have smaller := child.property.2;omega)
              child.val.1 child.property.1 rfl childContext
          exact marked_tower_plain_source_memo_ENTIRE_record_loop_protected_globals cones focus current currentValid query preserve
            (markedTowerPlainSourceDPRecordListing cones focus current).elements [] input
  exact all (layerPlainProductionCacheRemaining cones cache) cache valid rfl context

/-- Literal cold startup has no supplied memo, class/pair or global cache
correctness premise, and covers every original graph/output fiber. -/
theorem marked_tower_plain_source_memo_ENTIRE_cold_start_original_focus_getter
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (focus : RootedFocusForest C)
    (ret : Option F) (key : Nat×Nat×Bool) (word : List (Nat×Bool)) :
    weightedTableLookup (markedTowerPlainSourceRawMemoFocusDPTable cones focus
      (frees.elements.length-bitValue ret.isSome) ret.isSome
      (markedTowerPlainSourceRawContextCold markedTowerRefinedSourceLiteralGlobalCold)).1 (key,word)=
      if word=[] then fixedFocusAssemblyPlainTable cones frees focus (fun _ => True) ret key else 0 :=
  marked_tower_plain_source_memo_ENTIRE_cold_original_focus_getter cones frees focus ret key word markedTowerRefinedSourceLiteralGlobalCold

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Forgetting the physical word is a proved original-graph marginal;
the plain recursive source itself still executes its own raw dictionaries. -/
theorem marked_tower_plain_source_shape_ENTIRE_focus_marginal
    {c : Nat} {F : Type} (frees : FiniteListing F) (focus : RootedFocusForest (Fin c))
    (ret : Option F) (observe : MarkedTowerRefinedShapeCellKey → Int) :
    weightedTableObservation (markedTowerPlainSourceRawFocusDPTable (finListing c) focus
      (frees.elements.length-bitValue ret.isSome) ret.isSome) observe=
      weightedTableObservation (markedTowerRefinedSourceRawFocusDPTable focus
        (frees.elements.length-bitValue ret.isSome) ret.isSome)
        (fun output => observe (markedTowerPlainSourceEmptyOutput output.1)) := by
  rw [markedTowerPlainSourceRawFocusDPTable,marked_tower_plain_source_raw_ENTIRE_native_observation
    (finListing c) focus.val focus.property,
    marked_tower_refined_source_raw_ENTIRE_original_focus_DP_observation]
  let root := layerPlainProductionRootCache (Fin c) (frees.elements.length-bitValue ret.isSome) ret.isSome
  let valid := layer_plain_raw_root_cache_valid focus.val (frees.elements.length-bitValue ret.isSome) ret.isSome
  have tables := weighted_table_lookup_observation_ext
    (layerPlainProductionRecursiveTable (finListing c) focus.val root valid)
    (weightedTablePushforward (fun output : LayerRefinedProductionOutputKey => output.1)
      (layerRefinedProductionPrunedMemoRootTable (finListing c) focus.val
        (frees.elements.length-bitValue ret.isSome) ret.isSome))
    (fun key => by
      rw [layer_plain_recursive_table_lookup (finListing c) focus.val focus.property]
      have same := (layer_plain_memo_root_lookup (finListing c) focus.val focus.property _ _ key).symm.trans
        (layer_refined_production_memo_plain_marginal (finListing c) frees focus ret key).symm
      simpa only [weightedTableLookup,weighted_table_pushforward_observation,layerRefinedProductionPlainMarginalQuery,layerPlainProductionRootLookup,root,valid] using same)
    (fun key => observe (markedTowerPlainSourceEmptyOutput key))
  rw [weighted_table_pushforward_observation] at tables
  exact tables.trans (by
    unfold markedTowerRefinedSourceFocusDPTable
    rw [weighted_table_coalesce_observation,weighted_table_pushforward_observation])

/-- Actual unrefined shape iteration. The focus-data helper precedes
_dp; its returned globals feed both aut calls and the following shape. -/
noncomputable def markedTowerPlainSourceLiteralShapeCell {c : Nat}
    (code : MarkedTowerRefinedSourceLiteralShapeCode (c+1)) (physical : Nat) (present : Bool)
    (context : MarkedTowerPlainSourceRawContext) :
    (MarkedTowerRefinedSourceShapeGroupRow×Nat)×MarkedTowerPlainSourceRawContext :=
  let focused := markedTowerRefinedSourceLowerFocusData code.val context.global.helpers.lower
  let prepared : MarkedTowerPlainSourceRawContext :=
    {context with global:={context.global with helpers:={context.global.helpers with lower:=focused.2}}}
  let run := markedTowerPlainSourceRawMemoFocusDPTable (finListing c)
    (markedTowerRefinedSourceLiteralDFSForest code.val code.property) physical present prepared
  let counts := focused.1.2
  let helpers := run.2.global.helpers
  let aut := markedTowerRefinedSourceAutCached code.val helpers.autos
  let autValid := (marked_tower_refined_source_aut_ENTIRE_cache_execution code.val helpers.autos helpers.autModels).2
  let repeated := markedTowerRefinedSourceAutCached code.val aut.2
  let repeatedValid := (marked_tower_refined_source_aut_ENTIRE_cache_execution code.val aut.2 autValid).2
  let numerator := Factorial counts.1*Factorial counts.2.1*Factorial counts.2.2.1*Factorial counts.2.2.2
  (((counts,((numerator/aut.1 : Nat),run.1)),Factorial c/repeated.1),
    {run.2 with global:={run.2.global with helpers:={helpers with autos:=repeated.2,autModels:=repeatedValid}}})

noncomputable def markedTowerPlainSourceLiteralShapeRow {c : Nat}
    (code : MarkedTowerRefinedSourceLiteralShapeCode (c+1)) (physical : Nat) (present : Bool) :
    MarkedTowerRefinedSourceShapeGroupRow :=
  let counts := (markedTowerRefinedSourceShapeFocusData code.val).2
  (counts,(((Factorial counts.1*Factorial counts.2.1*Factorial counts.2.2.1*Factorial counts.2.2.2)/
    markedTowerRefinedSourceAutValue code.val : Nat),
      markedTowerPlainSourceRawFocusDPTable (finListing c)
        (markedTowerRefinedSourceLiteralDFSForest code.val code.property) physical present))

theorem marked_tower_plain_source_shape_ENTIRE_cell_execution
    {c : Nat} (code : MarkedTowerRefinedSourceLiteralShapeCode (c+1)) (physical : Nat) (present : Bool)
    (context : MarkedTowerPlainSourceRawContext) :
    (markedTowerPlainSourceLiteralShapeCell code physical present context).1=
      (markedTowerPlainSourceLiteralShapeRow code physical present,Factorial c/markedTowerRefinedSourceAutValue code.val) := by
  let focused := markedTowerRefinedSourceLowerFocusData code.val context.global.helpers.lower
  let prepared : MarkedTowerPlainSourceRawContext :=
    {context with global:={context.global with helpers:={context.global.helpers with lower:=focused.2}}}
  let run := markedTowerPlainSourceRawMemoFocusDPTable (finListing c)
    (markedTowerRefinedSourceLiteralDFSForest code.val code.property) physical present prepared
  have dp := (marked_tower_plain_source_memo_ENTIRE_focus_execution (finListing c)
    (markedTowerRefinedSourceLiteralDFSForest code.val code.property) physical present prepared).1
  have focusedValue := marked_tower_refined_source_lower_shape_ENTIRE_focus_data code.val context.global.helpers.lower
  have aut := marked_tower_refined_source_aut_ENTIRE_cache_execution code.val run.2.global.helpers.autos run.2.global.helpers.autModels
  dsimp only [markedTowerPlainSourceLiteralShapeCell,markedTowerPlainSourceLiteralShapeRow]
  rw [marked_tower_refined_source_aut_ENTIRE_cache_repeat]
  rw [focusedValue,dp,aut.1]

noncomputable def markedTowerPlainSourceLiteralShapeLoop (c physical : Nat) (present : Bool) :
    List (MarkedTowerRefinedSourceLiteralShapeCode (c+1)) → MarkedTowerRefinedShapeGroups → Nat →
      MarkedTowerPlainSourceRawContext → (MarkedTowerRefinedShapeGroups×Nat)×MarkedTowerPlainSourceRawContext
  | [],prior,nlabel,context => ((prior,nlabel),context)
  | code::codes,prior,nlabel,context =>
    let run := markedTowerPlainSourceLiteralShapeCell code physical present context
    let groups := markedTowerRefinedSourceOrderedGroupAdd run.1.1.1 run.1.1.2.1 run.1.1.2.2 prior
    markedTowerPlainSourceLiteralShapeLoop c physical present codes groups (nlabel+run.1.2) run.2

/-- BOTH returned values of the real shape loop: the exact source-ordered
group dictionaries and the original uncolored label counter. -/
theorem marked_tower_plain_source_shape_ENTIRE_loop_execution
    (c physical : Nat) (present : Bool) (codes : List (MarkedTowerRefinedSourceLiteralShapeCode (c+1)))
    (prior : MarkedTowerRefinedShapeGroups) (nlabel : Nat) (context : MarkedTowerPlainSourceRawContext) :
    let run := markedTowerPlainSourceLiteralShapeLoop c physical present codes prior nlabel context
    run.1.1=markedTowerRefinedSourceOrderedGroupLoop
      (codes.map (fun code => markedTowerPlainSourceLiteralShapeRow code physical present)) prior ∧
      run.1.2=nlabel+(codes.map (fun code => Factorial c/markedTowerRefinedSourceAutValue code.val)).sum := by
  induction codes generalizing prior nlabel context with
  | nil => exact ⟨rfl,(Nat.add_zero _).symm⟩
  | cons code codes ih =>
    let cell := markedTowerPlainSourceLiteralShapeCell code physical present context
    have first := marked_tower_plain_source_shape_ENTIRE_cell_execution code physical present context
    have rest := ih (markedTowerRefinedSourceOrderedGroupAdd cell.1.1.1 cell.1.1.2.1 cell.1.1.2.2 prior)
      (nlabel+cell.1.2) cell.2
    refine ⟨rest.1.trans ?_,rest.2.trans ?_⟩
    · change markedTowerRefinedSourceOrderedGroupLoop
        (codes.map (fun code => markedTowerPlainSourceLiteralShapeRow code physical present))
          (markedTowerRefinedSourceOrderedGroupAdd cell.1.1.1 cell.1.1.2.1 cell.1.1.2.2 prior)=_
      have value := first
      change cell.1=_ at value
      rw [value]
      rfl
    · have value := congrArg Prod.snd first
      change cell.1.2=_ at value
      rw [value]
      simp only [List.map_cons,List.sum_cons,Nat.add_assoc]

noncomputable def markedTowerPlainSourceLiteralGroups (key : MarkedTowerRefinedShapeCacheKey) : MarkedTowerRefinedShapeGroups :=
  if key.1=0 then [((0,0,0,0),markedTowerPlainSourceRawFocusDPTable (finListing 0)
    (markedTowerRefinedSourceDFSForest markedTowerRefinedSourceC0Shape.val markedTowerRefinedSourceC0Shape.property)
    (key.2.1-bitValue key.2.2) key.2.2)]
  else markedTowerRefinedSourceOrderedGroupLoop
    ((markedTowerRefinedSourceLiteralShapeListing (key.1+1)).elements.map
      (fun code => markedTowerPlainSourceLiteralShapeRow code (key.2.1-bitValue key.2.2) key.2.2)) []

/-- Actual returned source shape stream, cached generator and one cold
class engine shared by every shape; all seven globals thread through it. -/
noncomputable def markedTowerPlainSourceLiteralPositiveGroups (c f : Nat) (present : Bool)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    (MarkedTowerRefinedShapeGroups×Nat)×MarkedTowerPlainSourceRawContext :=
  let generated := markedTowerRefinedSourceLiteralReturnedCodes (c+1) stock.shapes stock.shapeModels
  have generatedModels := (marked_tower_refined_source_literal_DFS_ENTIRE_returned_codes (c+1) stock.shapes stock.shapeModels).2.1
  let prepared : MarkedTowerRefinedSourceLiteralGlobalStock := {stock with shapes:=generated.2,shapeModels:=generatedModels}
  markedTowerPlainSourceLiteralShapeLoop c (f-bitValue present) present generated.1 [] 0
    (markedTowerPlainSourceRawContextCold prepared)

noncomputable def markedTowerPlainSourceLiteralGroupsEngine (key : MarkedTowerRefinedShapeCacheKey)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    MarkedTowerRefinedShapeGroups×MarkedTowerRefinedSourceLiteralGlobalStock :=
  if key.1=0 then
    let run := markedTowerPlainSourceRawMemoFocusDPTable (finListing 0)
      (markedTowerRefinedSourceDFSForest markedTowerRefinedSourceC0Shape.val markedTowerRefinedSourceC0Shape.property)
      (key.2.1-bitValue key.2.2) key.2.2 (markedTowerPlainSourceRawContextCold stock)
    ([((0,0,0,0),run.1)],run.2.global.helpers)
  else
    let run := markedTowerPlainSourceLiteralPositiveGroups key.1 key.2.1 key.2.2 stock
    (run.1.1,run.2.global.helpers)

theorem marked_tower_plain_source_shape_ENTIRE_positive_execution
    (c f : Nat) (present : Bool) (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    let run := markedTowerPlainSourceLiteralPositiveGroups c f present stock
    run.1.1=markedTowerRefinedSourceOrderedGroupLoop
      ((markedTowerRefinedSourceLiteralShapeListing (c+1)).elements.map
        (fun code => markedTowerPlainSourceLiteralShapeRow code (f-bitValue present) present)) [] ∧
      run.1.2=(forestListing (finListing c)).elements.length := by
  dsimp only [markedTowerPlainSourceLiteralPositiveGroups]
  rw [(marked_tower_refined_source_literal_DFS_ENTIRE_returned_codes (c+1) stock.shapes stock.shapeModels).1]
  let prepared : MarkedTowerRefinedSourceLiteralGlobalStock :=
    {stock with shapes:=(markedTowerRefinedSourceLiteralReturnedCodes (c+1) stock.shapes stock.shapeModels).2,shapeModels:=(marked_tower_refined_source_literal_DFS_ENTIRE_returned_codes (c+1) stock.shapes stock.shapeModels).2.1}
  have execution := marked_tower_plain_source_shape_ENTIRE_loop_execution c (f-bitValue present) present
    (markedTowerRefinedSourceLiteralShapeListing (c+1)).elements [] 0 (markedTowerPlainSourceRawContextCold prepared)
  exact ⟨execution.1,execution.2.trans (by
    rw [Nat.zero_add,marked_tower_refined_source_literal_DFS_ENTIRE_nlabel_original_forests])⟩

/-- The actual positive-branch assertion is proved at every order. -/
theorem marked_tower_plain_source_shape_ENTIRE_nlabel_assertion
    (c f : Nat) (positive : 0<c) (present : Bool) (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    (markedTowerPlainSourceLiteralPositiveGroups c f present stock).1.2=(c+1)^(c-1) :=
  (marked_tower_plain_source_shape_ENTIRE_positive_execution c f present stock).2.trans
    (marked_tower_pruefer_ENTIRE_original_forest_Cayley_count c positive)

theorem marked_tower_plain_source_shape_ENTIRE_groups_execution
    (key : MarkedTowerRefinedShapeCacheKey) (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    (markedTowerPlainSourceLiteralGroupsEngine key stock).1=markedTowerPlainSourceLiteralGroups key := by
  unfold markedTowerPlainSourceLiteralGroupsEngine markedTowerPlainSourceLiteralGroups
  split
  · dsimp only
    rw [(marked_tower_plain_source_memo_ENTIRE_focus_execution (finListing 0) _ _ _ _).1]
  · exact (marked_tower_plain_source_shape_ENTIRE_positive_execution key.1 key.2.1 key.2.2 stock).1

/-- ENTIRE grouped physical graph marginal. No equality of the plain
and refined cache histories, output words or code orders is asserted. -/
theorem marked_tower_plain_source_shape_ENTIRE_groups_marginal
    (c f : Nat) (ret : Option (Fin f))
    (observe : MarkedTowerRefinedSourceFourCounts×MarkedTowerRefinedShapeCellKey → Int) :
    markedTowerRefinedShapeGroupsObservation (markedTowerPlainSourceLiteralGroups (c,f,ret.isSome)) observe=
      markedTowerRefinedShapeGroupsObservation (markedTowerRefinedSourceLiteralGroups (c,f,ret.isSome))
        (fun pair => observe (pair.1,markedTowerPlainSourceEmptyOutput pair.2.1)) := by
  by_cases zero : c=0
  · subst c
    simp only [markedTowerPlainSourceLiteralGroups,markedTowerRefinedSourceLiteralGroups,
      markedTowerRefinedSourceRawOuterGroupsSpec,ite_true,
      markedTowerRefinedShapeGroupsObservation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
    simpa only [fin_listing_length] using marked_tower_plain_source_shape_ENTIRE_focus_marginal (finListing f)
      (markedTowerRefinedSourceDFSForest markedTowerRefinedSourceC0Shape.val markedTowerRefinedSourceC0Shape.property)
      ret (fun output => observe ((0,0,0,0),output))
  · simp only [markedTowerPlainSourceLiteralGroups,markedTowerRefinedSourceLiteralGroups,ite_eq_right zero,
      marked_tower_refined_source_group_loop_ENTIRE_observation]
    simp only [markedTowerRefinedShapeGroupsObservation,List.map_nil,List.sum_nil,Int.zero_add]
    apply congrArg List.sum
    simp only [List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro code _
    dsimp only [markedTowerPlainSourceLiteralShapeRow,markedTowerRefinedSourceLiteralShapeRow]
    apply congrArg (fun value : Int => _*value)
    simpa only [fin_listing_length] using marked_tower_plain_source_shape_ENTIRE_focus_marginal (finListing f)
      (markedTowerRefinedSourceLiteralDFSForest code.val code.property) ret
      (fun output => observe ((markedTowerRefinedSourceShapeFocusData code.val).2,output))

theorem marked_tower_plain_source_shape_ENTIRE_raw_unique
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) :
    ((markedTowerPlainSourceRawEvaluate cones focus cache valid).map Prod.fst).Nodup := by
  rw [markedTowerPlainSourceRawEvaluate]
  split
  · simp [markedTowerPlainSourceDPTerminalTable]
  · exact marked_tower_source_cell_loop_ENTIRE_unique 1 _ [] List.nodup_nil

theorem marked_tower_plain_source_shape_ENTIRE_groups_unique
    (key : MarkedTowerRefinedShapeCacheKey) :
    ((markedTowerPlainSourceLiteralGroups key).map Prod.fst).Nodup ∧
      ∀ group∈markedTowerPlainSourceLiteralGroups key,(group.2.map Prod.fst).Nodup := by
  unfold markedTowerPlainSourceLiteralGroups
  split
  · refine ⟨by simp,?_⟩
    intro group member
    have same := List.mem_singleton.mp member
    subst group
    exact marked_tower_plain_source_shape_ENTIRE_raw_unique _ _ _ _
  · exact marked_tower_refined_source_group_loop_ENTIRE_unique _ [] List.nodup_nil
      (by intro group member;cases member)

/-- Complete group correctness retains the raw empty-word output and
forgets refined physical words only in its independent graph-count map. -/
def MarkedTowerPlainSourceLiteralGroupsCorrect (c f : Nat) (ret : Option (Fin f))
    (groups : MarkedTowerRefinedShapeGroups) : Prop :=
  (groups.map Prod.fst).Nodup ∧ (∀ group∈groups,(group.2.map Prod.fst).Nodup) ∧
    ∀ observe,markedTowerRefinedShapeGroupsObservation groups observe=
      markedTowerRefinedShapeGroupsObservation (markedTowerRefinedComputedShapeGroups (c,f,ret.isSome))
        (fun pair => observe (pair.1,markedTowerPlainSourceEmptyOutput pair.2.1))

theorem marked_tower_plain_source_shape_ENTIRE_groups_correct
    (c f : Nat) (ret : Option (Fin f)) (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    MarkedTowerPlainSourceLiteralGroupsCorrect c f ret (markedTowerPlainSourceLiteralGroupsEngine (c,f,ret.isSome) stock).1 := by
  rw [marked_tower_plain_source_shape_ENTIRE_groups_execution]
  have unique := marked_tower_plain_source_shape_ENTIRE_groups_unique (c,f,ret.isSome)
  refine ⟨unique.1,unique.2,?_⟩
  intro observe
  exact (marked_tower_plain_source_shape_ENTIRE_groups_marginal c f ret observe).trans
    ((marked_tower_refined_source_literal_solve_ENTIRE_groups_correct (c,f,ret.isSome)).2.2 _)

/-- Actual plain solve keys have FOUR fields. The internal ms word
is erased before each source dictionary write, exactly in plain mode. -/
abbrev MarkedTowerPlainAssemblyRawKey := Nat×Nat×Nat×Bool

def markedTowerPlainSourceAssemblyOutput (key : MarkedTowerRefinedAssemblyRawKey) : MarkedTowerPlainAssemblyRawKey :=
  (key.1,key.2.1,key.2.2.1,key.2.2.2.1)

noncomputable def markedTowerPlainSourceCombinationSolveRows (c allowed : Nat) (groups : MarkedTowerRefinedShapeGroups) :
    FiniteWeightedTable MarkedTowerPlainAssemblyRawKey :=
  weightedTablePushforward markedTowerPlainSourceAssemblyOutput (markedTowerRefinedSourceCombinationSolveRows c allowed groups)

noncomputable def markedTowerPlainSourceOrderedSolve (c allowed : Nat) (groups : MarkedTowerRefinedShapeGroups) :
    FiniteWeightedTable MarkedTowerPlainAssemblyRawKey :=
  markedTowerSourceOrderedCellLoop 1 (markedTowerPlainSourceCombinationSolveRows c allowed groups) []

/-- Actual mask-helper calls and plain FOUR-field writes are interleaved
per group. Tuple projection precedes every additive dictionary update. -/
noncomputable def markedTowerPlainSourceLowerSolveLoop (c allowed : Nat) :
    MarkedTowerRefinedShapeGroups → FiniteWeightedTable MarkedTowerPlainAssemblyRawKey →
      MarkedTowerRefinedSourceLowerShapeStock →
        FiniteWeightedTable MarkedTowerPlainAssemblyRawKey×MarkedTowerRefinedSourceLowerShapeStock
  | [],prior,stock => (prior,stock)
  | group::groups,prior,stock =>
    let masks := markedTowerRefinedSourceLowerMasks c (group.1.2.2.1+group.1.2.2.2) stock
    let rows := weightedTablePushforward markedTowerPlainSourceAssemblyOutput
      (masks.1.flatMap (markedTowerRefinedSourceIntegerMaskCell c allowed group))
    markedTowerPlainSourceLowerSolveLoop c allowed groups (markedTowerSourceOrderedCellLoop 1 rows prior) masks.2

theorem marked_tower_plain_source_shape_ENTIRE_solve_loop
    (c allowed : Nat) (groups : MarkedTowerRefinedShapeGroups)
    (prior : FiniteWeightedTable MarkedTowerPlainAssemblyRawKey) (stock : MarkedTowerRefinedSourceLowerShapeStock) :
    (markedTowerPlainSourceLowerSolveLoop c allowed groups prior stock).1=
      markedTowerSourceOrderedCellLoop 1 (markedTowerPlainSourceCombinationSolveRows c allowed groups) prior := by
  induction groups generalizing prior stock with
  | nil => rfl
  | cons group groups ih =>
    simp only [markedTowerPlainSourceLowerSolveLoop,ih,marked_tower_refined_source_lower_shape_ENTIRE_masks,
      markedTowerPlainSourceCombinationSolveRows,markedTowerRefinedSourceCombinationSolveRows,
      List.flatMap_cons,weighted_table_pushforward_append,marked_tower_source_cell_loop_ENTIRE_append]

theorem marked_tower_plain_source_shape_ENTIRE_ordered_solve_observation
    (c allowed : Nat) (groups : MarkedTowerRefinedShapeGroups) (observe : MarkedTowerPlainAssemblyRawKey → Int) :
    weightedTableObservation (markedTowerPlainSourceOrderedSolve c allowed groups) observe=
      weightedTableObservation (markedTowerRefinedSourceOrderedSolve c allowed groups)
        (fun output => observe (markedTowerPlainSourceAssemblyOutput output)) := by
  unfold markedTowerPlainSourceOrderedSolve markedTowerPlainSourceCombinationSolveRows markedTowerRefinedSourceOrderedSolve
  rw [marked_tower_source_cell_loop_ENTIRE_observation,marked_tower_source_cell_loop_ENTIRE_observation,
    weighted_table_pushforward_observation]
  rfl

noncomputable def markedTowerPlainSourceLiteralDPAnswer (key : MarkedTowerAssemblyCacheKey) :
    FiniteWeightedTable MarkedTowerPlainAssemblyRawKey :=
  markedTowerPlainSourceOrderedSolve key.1 key.2.2.1
    (markedTowerPlainSourceLiteralGroups (key.1,key.2.1,key.2.2.2))

noncomputable def markedTowerPlainSourceLiteralSolveEngine (key : MarkedTowerAssemblyCacheKey)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    FiniteWeightedTable MarkedTowerPlainAssemblyRawKey×MarkedTowerRefinedSourceLiteralGlobalStock :=
  let groups := markedTowerPlainSourceLiteralGroupsEngine (key.1,key.2.1,key.2.2.2) stock
  let solved := markedTowerPlainSourceLowerSolveLoop key.1 key.2.2.1 groups.1 [] groups.2.lower
  (solved.1,{groups.2 with lower:=solved.2})

theorem marked_tower_plain_source_shape_ENTIRE_solve_execution
    (key : MarkedTowerAssemblyCacheKey) (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    (markedTowerPlainSourceLiteralSolveEngine key stock).1=markedTowerPlainSourceLiteralDPAnswer key := by
  unfold markedTowerPlainSourceLiteralSolveEngine
  rw [marked_tower_plain_source_shape_ENTIRE_solve_loop,marked_tower_plain_source_shape_ENTIRE_groups_execution]
  rfl

/-- The multiplier divmod and nlabel division use the focus helper's
real count array and the aut helper called AFTER the child recursion. -/
theorem marked_tower_plain_source_shape_ENTIRE_actual_divmod
    {c : Nat} (code : MarkedTowerRefinedSourceLiteralShapeCode (c+1)) (physical : Nat) (present : Bool)
    (context : MarkedTowerPlainSourceRawContext) :
    let focused := markedTowerRefinedSourceLowerFocusData code.val context.global.helpers.lower
    let prepared : MarkedTowerPlainSourceRawContext :=
      {context with global:={context.global with helpers:={context.global.helpers with lower:=focused.2}}}
    let run := markedTowerPlainSourceRawMemoFocusDPTable (finListing c)
      (markedTowerRefinedSourceLiteralDFSForest code.val code.property) physical present prepared
    let counts := focused.1.2
    let aut := markedTowerRefinedSourceAutCached code.val run.2.global.helpers.autos
    0<aut.1 ∧ (Factorial counts.1*Factorial counts.2.1*Factorial counts.2.2.1*Factorial counts.2.2.2)%aut.1=0 ∧
      (Factorial counts.1*Factorial counts.2.1*Factorial counts.2.2.1*Factorial counts.2.2.2)/aut.1=
        layerFocusShapeNativeLabelMultiplicity (markedTowerRefinedSourceLiteralShapeToNative code).val ∧
      Factorial c%aut.1=0 := by
  dsimp only
  have divided := marked_tower_refined_source_literal_DFS_ENTIRE_cached_multiplier code context.global.helpers.lower
    (markedTowerPlainSourceRawMemoFocusDPTable (finListing c)
      (markedTowerRefinedSourceLiteralDFSForest code.val code.property) physical present
      {context with global:={context.global with helpers:={context.global.helpers with
        lower:=(markedTowerRefinedSourceLowerFocusData code.val context.global.helpers.lower).2}}}).2.global.helpers.autos
    (markedTowerPlainSourceRawMemoFocusDPTable (finListing c)
      (markedTowerRefinedSourceLiteralDFSForest code.val code.property) physical present
      {context with global:={context.global with helpers:={context.global.helpers with
        lower:=(markedTowerRefinedSourceLowerFocusData code.val context.global.helpers.lower).2}}}).2.global.helpers.autModels
  exact ⟨divided.1,divided.2.1,divided.2.2.1,divided.2.2.2.1⟩

/-- Positive group and cell dictionaries retain the exact first-occurrence
orders of the actual source DFS shape cells, including zero writes. -/
theorem marked_tower_plain_source_shape_ENTIRE_positive_dictionary
    (c f : Nat) (present : Bool) (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    let rows := (markedTowerRefinedSourceLiteralShapeListing (c+1)).elements.map
      (fun code => markedTowerPlainSourceLiteralShapeRow code (f-bitValue present) present)
    let groups := (markedTowerPlainSourceLiteralPositiveGroups c f present stock).1.1
    groups.map Prod.fst=markedTowerSourceFirstKeys (rows.map Prod.fst) [] ∧
      ∀ counts,(markedTowerRefinedSourceOrderedGroupCell counts groups).map Prod.fst=
        markedTowerSourceFirstKeys (rows.flatMap (fun row => if row.1=counts then row.2.2.map Prod.fst else [])) [] := by
  rw [(marked_tower_plain_source_shape_ENTIRE_positive_execution c f present stock).1]
  exact ⟨marked_tower_refined_source_group_loop_ENTIRE_ordered_keys _ [],
    fun counts => marked_tower_refined_source_group_loop_ENTIRE_ordered_cell_keys _ [] counts⟩

/-- ENTIRE real plain solve is the original refined graph count pushed
through the explicit plain output map; its own execution/cache is separate. -/
theorem marked_tower_plain_source_shape_ENTIRE_DP_marginal
    (c f allowed : Nat) (ret : Option (Fin f)) (observe : MarkedTowerPlainAssemblyRawKey → Int) :
    weightedTableObservation (markedTowerPlainSourceLiteralDPAnswer (c,f,allowed,ret.isSome)) observe=
      weightedTableObservation (markedTowerRefinedSourceLiteralDPAnswer (c,f,allowed,ret.isSome))
        (fun output => observe (markedTowerPlainSourceAssemblyOutput output)) := by
  unfold markedTowerPlainSourceLiteralDPAnswer markedTowerRefinedSourceLiteralDPAnswer
  rw [marked_tower_plain_source_shape_ENTIRE_ordered_solve_observation,
    marked_tower_refined_source_ordered_solve_ENTIRE_source_observation,
    marked_tower_refined_source_combinations_ENTIRE_cached_solve_observation,
    marked_tower_refined_shape_cache_ENTIRE_solve_group_observation,
    marked_tower_refined_source_ordered_solve_ENTIRE_source_observation,
    marked_tower_refined_source_combinations_ENTIRE_cached_solve_observation,
    marked_tower_refined_shape_cache_ENTIRE_solve_group_observation]
  exact marked_tower_plain_source_shape_ENTIRE_groups_marginal c f ret (fun pair =>
    ((computablePiListing (finListing c) (fun _ => boolListing) (fun _ => false)).elements.map (fun up =>
      markedTowerRefinedSourceSignedMaskFactor (fun i => allowed.testBit i.val) up pair.1*
        observe (pair.2.1.1,markedTowerLevelLiteralPackedMask (List.ofFn up),pair.2.1.2.1,pair.2.1.2.2))).sum)

/-- END-TO-END actual unrefined source shape/solve engine counts EVERY
original physical assembly and escape. No supplied group/callee/alphabet
condition remains; arbitrary warm valid globals have the same graph census. -/
theorem marked_tower_plain_source_shape_ENTIRE_original_physical_census
    (c f allowed : Nat) (ret : Option (Fin f)) (stock : MarkedTowerRefinedSourceLiteralGlobalStock)
    (observe : MarkedTowerPlainAssemblyRawKey → Int) :
    weightedTableObservation (markedTowerPlainSourceLiteralSolveEngine (c,f,allowed,ret.isSome) stock).1 observe=
      ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.map
        (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements.map
          (fun escape => observe (markedTowerPlainSourceAssemblyOutput
            (markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape)))).sum)).sum := by
  rw [marked_tower_plain_source_shape_ENTIRE_solve_execution,marked_tower_plain_source_shape_ENTIRE_DP_marginal]
  have census := marked_tower_refined_source_literal_solve_ENTIRE_original_physical_census c f allowed ret stock
    (fun output => observe (markedTowerPlainSourceAssemblyOutput output))
  rw [marked_tower_refined_source_literal_solve_ENTIRE_execution] at census
  exact census

/-- Every raw output, absent/impossible word and all integer exit masks
are covered by the SAME actual whole source execution. -/
theorem marked_tower_plain_source_shape_ENTIRE_original_output_fiber
    (c f allowed : Nat) (ret : Option (Fin f)) (stock : MarkedTowerRefinedSourceLiteralGlobalStock)
    (key : MarkedTowerPlainAssemblyRawKey) :
    weightedTableLookup (markedTowerPlainSourceLiteralSolveEngine (c,f,allowed,ret.isSome) stock).1 key=
      ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.map
        (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements.map
          (fun escape => if markedTowerPlainSourceAssemblyOutput
            (markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape)=key then (1 : Int) else 0)).sum)).sum := by
  have census := marked_tower_plain_source_shape_ENTIRE_original_physical_census c f allowed ret stock
    (fun output => if output=key then 1 else 0)
  refine Eq.trans ?_ census
  unfold weightedTableLookup
  apply weighted_table_observation_congr
  intro output
  by_cases same : output=key <;> simp only [same,ite_true,ite_false]

/-- Literal result dictionary order and key support, without replacing
its raw zeros with a compact native table. -/
theorem marked_tower_plain_source_shape_ENTIRE_solve_dictionary
    (key : MarkedTowerAssemblyCacheKey) (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    let table := (markedTowerPlainSourceLiteralSolveEngine key stock).1
    let rows := markedTowerPlainSourceCombinationSolveRows key.1 key.2.2.1
      (markedTowerPlainSourceLiteralGroups (key.1,key.2.1,key.2.2.2))
    (table.map Prod.fst).Nodup ∧ table.map Prod.fst=markedTowerSourceFirstKeys (rows.map Prod.fst) [] ∧
      ∀ output,output∈table.map Prod.fst ↔ output∈rows.map Prod.fst := by
  rw [marked_tower_plain_source_shape_ENTIRE_solve_execution]
  refine ⟨marked_tower_source_cell_loop_ENTIRE_unique _ _ [] List.nodup_nil,
    marked_tower_source_cell_loop_ENTIRE_ordered_keys _ _ [],?_⟩
  intro output
  unfold markedTowerPlainSourceLiteralDPAnswer markedTowerPlainSourceOrderedSolve
  rw [marked_tower_source_cell_loop_ENTIRE_key_support]
  simp only [List.map_nil,List.not_mem_nil,false_or]

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Literal flag suffixes other than the active plain pair. -/
abbrev MarkedTowerPlainSourceOtherFlags := {flags : Bool×Bool // flags≠(false,false)}

/-- Other refinements occupy the SAME FF array with their full flags.
All additional keys and payloads remain independent parameters. -/
inductive MarkedTowerPlainSourceOtherFFKey (K : Type) where
  | groups : MarkedTowerRefinedShapeCacheKey → MarkedTowerPlainSourceOtherFlags → MarkedTowerPlainSourceOtherFFKey K
  | dp : MarkedTowerAssemblyCacheKey → MarkedTowerPlainSourceOtherFlags → MarkedTowerPlainSourceOtherFFKey K
  | foreign : K → MarkedTowerPlainSourceOtherFFKey K

def markedTowerPlainSourceGroupKey (key : MarkedTowerRefinedShapeCacheKey) (flags : Bool×Bool) :
    String×Nat×Nat×Bool×Bool×Bool := ("dpshapes",key.1,key.2.1,key.2.2,flags.1,flags.2)

def markedTowerPlainSourceDPKey (key : MarkedTowerAssemblyCacheKey) (flags : Bool×Bool) :
    String×Nat×Nat×Nat×Bool×Bool×Bool := ("dptree",key.1,key.2.1,key.2.2.1,key.2.2.2,flags.1,flags.2)

theorem marked_tower_plain_source_FF_ENTIRE_group_mode_separation
    (plain other : MarkedTowerRefinedShapeCacheKey) (flags : MarkedTowerPlainSourceOtherFlags) :
    markedTowerPlainSourceGroupKey plain (false,false)≠markedTowerPlainSourceGroupKey other flags.val := by
  intro same
  have suffix := congrArg (fun raw : String×Nat×Nat×Bool×Bool×Bool => raw.2.2.2.2) same
  exact flags.property suffix.symm

theorem marked_tower_plain_source_FF_ENTIRE_DP_mode_separation
    (plain other : MarkedTowerAssemblyCacheKey) (flags : MarkedTowerPlainSourceOtherFlags) :
    markedTowerPlainSourceDPKey plain (false,false)≠markedTowerPlainSourceDPKey other flags.val := by
  intro same
  have suffix := congrArg (fun raw : String×Nat×Nat×Nat×Bool×Bool×Bool => raw.2.2.2.2.2) same
  exact flags.property suffix.symm

theorem marked_tower_plain_source_FF_ENTIRE_group_key_injective
    (first second : MarkedTowerRefinedShapeCacheKey) (flags other : Bool×Bool)
    (same : markedTowerPlainSourceGroupKey first flags=markedTowerPlainSourceGroupKey second other) :
    first=second ∧ flags=other := by
  rcases first with ⟨c,f,present⟩;rcases second with ⟨d,g,returned⟩
  rcases flags with ⟨a,b⟩;rcases other with ⟨x,y⟩
  simpa only [markedTowerPlainSourceGroupKey,Prod.mk.injEq,true_and,and_assoc] using same

theorem marked_tower_plain_source_FF_ENTIRE_DP_key_injective
    (first second : MarkedTowerAssemblyCacheKey) (flags other : Bool×Bool)
    (same : markedTowerPlainSourceDPKey first flags=markedTowerPlainSourceDPKey second other) :
    first=second ∧ flags=other := by
  rcases first with ⟨c,f,mask,present⟩;rcases second with ⟨d,g,allowed,returned⟩
  rcases flags with ⟨a,b⟩;rcases other with ⟨x,y⟩
  simpa only [markedTowerPlainSourceDPKey,Prod.mk.injEq,true_and,and_assoc] using same

/-- Extension of the EXISTING plain flat FF representation. Its dp
constructor already denotes (false,false); the added shapes constructor
has that same flag pair at the distinct dpshapes tag. -/
inductive MarkedTowerPlainSourceFFEntry (K V : Type) where
  | prior : MarkedTowerFFEntry (MarkedTowerPlainSourceOtherFFKey K) V → MarkedTowerPlainSourceFFEntry K V
  | shapes : MarkedTowerRefinedShapeCacheKey → MarkedTowerRefinedShapeGroups → MarkedTowerPlainSourceFFEntry K V

structure MarkedTowerPlainSourceFFContext (K V : Type) where
  dictionary : List (MarkedTowerPlainSourceFFEntry K V)
  mapped : List (LevelSlotSignature×FiniteWeightedTable MarkedTowerLevelMappedSlotKey)

def markedTowerPlainSourceFFGroupsSelect {K V : Type} : MarkedTowerPlainSourceFFEntry K V →
    Option (MarkedTowerRefinedShapeCacheKey×MarkedTowerRefinedShapeGroups)
  | .shapes key groups => some (key,groups) | _ => none

def markedTowerPlainSourceFFDPSelect {K V : Type} : MarkedTowerPlainSourceFFEntry K V →
    Option (MarkedTowerAssemblyCacheKey×FiniteWeightedTable MarkedTowerPlainAssemblyRawKey)
  | .prior entry => markedTowerFFDPSelect entry | _ => none

/-- Entire literal entries outside BOTH active plain namespaces, in
original order, including every refined/statistical/foreign payload. -/
def markedTowerPlainSourceFFOtherSelect {K V : Type} : MarkedTowerPlainSourceFFEntry K V → Option (MarkedTowerPlainSourceFFEntry K V)
  | .shapes _ _ => none | .prior (.dp _ _) => none | entry => some entry

def markedTowerPlainSourceFFOtherView {K V : Type} (cache : MarkedTowerPlainSourceFFContext K V) :=
  markedTowerNamespaceView markedTowerPlainSourceFFOtherSelect cache.dictionary

def markedTowerPlainSourceFFGroupFlags {K V : Type} : MarkedTowerPlainSourceFFEntry K V → Option (Bool×Bool)
  | .shapes _ _ => some (false,false)
  | .prior (.foreign (.groups _ flags) _) => some flags.val
  | _ => none

def markedTowerPlainSourceFFDPFlags {K V : Type} : MarkedTowerPlainSourceFFEntry K V → Option (Bool×Bool)
  | .prior (.dp _ _) => some (false,false)
  | .prior (.foreign (.dp _ flags) _) => some flags.val
  | _ => none

noncomputable def markedTowerPlainSourceFFStoreGroups {K V : Type} (key : MarkedTowerRefinedShapeCacheKey)
    (groups : MarkedTowerRefinedShapeGroups) (cache : MarkedTowerPlainSourceFFContext K V) : MarkedTowerPlainSourceFFContext K V :=
  {cache with dictionary:=(markedTowerNamespaceStore markedTowerPlainSourceFFGroupsSelect
    (fun pair => .shapes pair.1 pair.2) key groups cache.dictionary)}

noncomputable def markedTowerPlainSourceFFStoreDP {K V : Type} (key : MarkedTowerAssemblyCacheKey)
    (table : FiniteWeightedTable MarkedTowerPlainAssemblyRawKey) (cache : MarkedTowerPlainSourceFFContext K V) : MarkedTowerPlainSourceFFContext K V :=
  {cache with dictionary:=(markedTowerNamespaceStore markedTowerPlainSourceFFDPSelect
    (fun pair => .prior (.dp pair.1 pair.2)) key table cache.dictionary)}

theorem marked_tower_plain_source_FF_ENTIRE_groups_assignment
    {K V : Type} (key : MarkedTowerRefinedShapeCacheKey) (groups : MarkedTowerRefinedShapeGroups)
    (cache : MarkedTowerPlainSourceFFContext K V) :
    markedTowerNamespaceView markedTowerPlainSourceFFGroupsSelect (markedTowerPlainSourceFFStoreGroups key groups cache).dictionary=
      markedTowerSourceMemoStore key groups (markedTowerNamespaceView markedTowerPlainSourceFFGroupsSelect cache.dictionary) ∧
    markedTowerNamespaceView markedTowerPlainSourceFFDPSelect (markedTowerPlainSourceFFStoreGroups key groups cache).dictionary=
      markedTowerNamespaceView markedTowerPlainSourceFFDPSelect cache.dictionary ∧
    markedTowerPlainSourceFFOtherView (markedTowerPlainSourceFFStoreGroups key groups cache)=markedTowerPlainSourceFFOtherView cache ∧
    (markedTowerPlainSourceFFStoreGroups key groups cache).mapped=cache.mapped := by
  have retained {A : Type} (select : MarkedTowerPlainSourceFFEntry K V → Option A)
      (outside : ∀ k g,select (.shapes k g)=none) :
      markedTowerNamespaceView select (markedTowerPlainSourceFFStoreGroups key groups cache).dictionary=
        markedTowerNamespaceView select cache.dictionary :=
    marked_tower_namespace_ENTIRE_other_assignment markedTowerPlainSourceFFGroupsSelect
      (fun pair => .shapes pair.1 pair.2) select
      (by
        intro entry found
        cases entry with
        | prior _ => simp [markedTowerPlainSourceFFGroupsSelect] at found
        | shapes k g => exact outside k g)
      (fun pair => outside pair.1 pair.2) key groups cache.dictionary
  exact ⟨marked_tower_namespace_ENTIRE_assignment markedTowerPlainSourceFFGroupsSelect
      (fun pair => .shapes pair.1 pair.2) (fun _ => rfl) key groups cache.dictionary,
    retained markedTowerPlainSourceFFDPSelect (fun _ _ => rfl),
    retained markedTowerPlainSourceFFOtherSelect (fun _ _ => rfl),rfl⟩

theorem marked_tower_plain_source_FF_ENTIRE_DP_assignment
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (table : FiniteWeightedTable MarkedTowerPlainAssemblyRawKey)
    (cache : MarkedTowerPlainSourceFFContext K V) :
    markedTowerNamespaceView markedTowerPlainSourceFFDPSelect (markedTowerPlainSourceFFStoreDP key table cache).dictionary=
      markedTowerSourceMemoStore key table (markedTowerNamespaceView markedTowerPlainSourceFFDPSelect cache.dictionary) ∧
    markedTowerNamespaceView markedTowerPlainSourceFFGroupsSelect (markedTowerPlainSourceFFStoreDP key table cache).dictionary=
      markedTowerNamespaceView markedTowerPlainSourceFFGroupsSelect cache.dictionary ∧
    markedTowerPlainSourceFFOtherView (markedTowerPlainSourceFFStoreDP key table cache)=markedTowerPlainSourceFFOtherView cache ∧
    (markedTowerPlainSourceFFStoreDP key table cache).mapped=cache.mapped := by
  have retained {A : Type} (select : MarkedTowerPlainSourceFFEntry K V → Option A)
      (outside : ∀ k t,select (.prior (.dp k t))=none) :
      markedTowerNamespaceView select (markedTowerPlainSourceFFStoreDP key table cache).dictionary=
        markedTowerNamespaceView select cache.dictionary :=
    marked_tower_namespace_ENTIRE_other_assignment markedTowerPlainSourceFFDPSelect
      (fun pair => .prior (.dp pair.1 pair.2)) select
      (by
        intro entry found
        cases entry with
        | shapes _ _ => simp [markedTowerPlainSourceFFDPSelect] at found
        | prior prior =>
          cases prior with
          | level _ _ => simp [markedTowerPlainSourceFFDPSelect,markedTowerFFDPSelect] at found
          | assembly _ => simp [markedTowerPlainSourceFFDPSelect,markedTowerFFDPSelect] at found
          | dp k t => exact outside k t
          | foreign _ _ => simp [markedTowerPlainSourceFFDPSelect,markedTowerFFDPSelect] at found)
      (fun pair => outside pair.1 pair.2) key table cache.dictionary
  exact ⟨marked_tower_namespace_ENTIRE_assignment markedTowerPlainSourceFFDPSelect
      (fun pair => .prior (.dp pair.1 pair.2)) (fun _ => rfl) key table cache.dictionary,
    retained markedTowerPlainSourceFFGroupsSelect (fun _ _ => rfl),
    retained markedTowerPlainSourceFFOtherSelect (fun _ _ => rfl),rfl⟩

/-- The exact source payload together with constructor admissibility.
Cold startup and successful stores derive these conditions. -/
def MarkedTowerPlainSourceFFModels {K V : Type} (cache : MarkedTowerPlainSourceFFContext K V) : Prop :=
  MarkedTowerSourceMemoModels (fun key groups => bitValue key.2.2≤key.2.1 ∧ groups=markedTowerPlainSourceLiteralGroups key)
    (markedTowerNamespaceView markedTowerPlainSourceFFGroupsSelect cache.dictionary) ∧
  MarkedTowerSourceMemoModels (fun key table => bitValue key.2.2.2≤key.2.1 ∧ table=markedTowerPlainSourceLiteralDPAnswer key)
    (markedTowerNamespaceView markedTowerPlainSourceFFDPSelect cache.dictionary)

def markedTowerPlainSourceFFCold (K V : Type) : MarkedTowerPlainSourceFFContext K V := ⟨[],[]⟩

theorem marked_tower_plain_source_FF_ENTIRE_cold_models (K V : Type) :
    MarkedTowerPlainSourceFFModels (markedTowerPlainSourceFFCold K V) :=
  ⟨marked_tower_source_memo_ENTIRE_empty _,marked_tower_source_memo_ENTIRE_empty _⟩

theorem marked_tower_plain_source_FF_ENTIRE_groups_store_models
    {K V : Type} (key : MarkedTowerRefinedShapeCacheKey) (allowed : bitValue key.2.2≤key.2.1)
    (groups : MarkedTowerRefinedShapeGroups) (value : groups=markedTowerPlainSourceLiteralGroups key)
    (cache : MarkedTowerPlainSourceFFContext K V) (models : MarkedTowerPlainSourceFFModels cache) :
    MarkedTowerPlainSourceFFModels (markedTowerPlainSourceFFStoreGroups key groups cache) := by
  have assigned := marked_tower_plain_source_FF_ENTIRE_groups_assignment key groups cache
  constructor
  · rw [assigned.1]
    exact marked_tower_source_memo_ENTIRE_store _ _ _ _ models.1 ⟨allowed,value⟩
  · rw [assigned.2.1]
    exact models.2

theorem marked_tower_plain_source_FF_ENTIRE_DP_store_models
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (allowed : bitValue key.2.2.2≤key.2.1)
    (table : FiniteWeightedTable MarkedTowerPlainAssemblyRawKey) (value : table=markedTowerPlainSourceLiteralDPAnswer key)
    (cache : MarkedTowerPlainSourceFFContext K V) (models : MarkedTowerPlainSourceFFModels cache) :
    MarkedTowerPlainSourceFFModels (markedTowerPlainSourceFFStoreDP key table cache) := by
  have assigned := marked_tower_plain_source_FF_ENTIRE_DP_assignment key table cache
  constructor
  · rw [assigned.2.1]
    exact models.1
  · rw [assigned.1]
    exact marked_tower_source_memo_ENTIRE_store _ _ _ _ models.2 ⟨allowed,value⟩

/-- Exceptions carry the original (c,ff,rflag) tuple, and the surrounding
state is retained even on a failing constructor. -/
abbrev MarkedTowerPlainSourceFFRun (K V A : Type) :=
  (Except (Nat×Nat×Bool) A)×(MarkedTowerPlainSourceFFContext K V×MarkedTowerRefinedSourceLiteralGlobalStock)

/-- Literal dpshapes(...,false,false) lookup precedes construction.
A miss with too few frees raises before any helper/cache write. -/
noncomputable def markedTowerPlainSourceGroupsCached {K V : Type} (key : MarkedTowerRefinedShapeCacheKey)
    (cache : MarkedTowerPlainSourceFFContext K V) (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    MarkedTowerPlainSourceFFRun K V MarkedTowerRefinedShapeGroups :=
  match markedTowerNamespaceFind markedTowerPlainSourceFFGroupsSelect key cache.dictionary with
  | some groups => (.ok groups,(cache,stock))
  | none =>
    if bitValue key.2.2≤key.2.1 then
      let run := markedTowerPlainSourceLiteralGroupsEngine key stock
      (.ok run.1,(markedTowerPlainSourceFFStoreGroups key run.1 cache,run.2))
    else (.error key,(cache,stock))

/-- Literal dptree(...,false,false) lookup, actual groups lookup/miss,
then per-group mask calls and FOUR-field source writes in the SAME FF.
Constructor failure is propagated before mask queries or parent storage. -/
noncomputable def markedTowerPlainSourceDPCached {K V : Type} (key : MarkedTowerAssemblyCacheKey)
    (cache : MarkedTowerPlainSourceFFContext K V) (stock : MarkedTowerRefinedSourceLiteralGlobalStock) :
    MarkedTowerPlainSourceFFRun K V (FiniteWeightedTable MarkedTowerPlainAssemblyRawKey) :=
  match markedTowerNamespaceFind markedTowerPlainSourceFFDPSelect key cache.dictionary with
  | some table => (.ok table,(cache,stock))
  | none =>
    let groups := markedTowerPlainSourceGroupsCached (key.1,key.2.1,key.2.2.2) cache stock
    match groups.1 with
    | .error error => (.error error,groups.2)
    | .ok rows =>
      let solved := markedTowerPlainSourceLowerSolveLoop key.1 key.2.2.1 rows [] groups.2.2.lower
      (.ok solved.1,(markedTowerPlainSourceFFStoreDP key solved.1 groups.2.1,{groups.2.2 with lower:=solved.2}))

/-- Exact whole successful cached group execution and ALL untouched
entries/mapped LRU, on every correct warm history. -/
theorem marked_tower_plain_source_FF_ENTIRE_cached_groups
    {K V : Type} (key : MarkedTowerRefinedShapeCacheKey) (allowed : bitValue key.2.2≤key.2.1)
    (cache : MarkedTowerPlainSourceFFContext K V) (stock : MarkedTowerRefinedSourceLiteralGlobalStock)
    (models : MarkedTowerPlainSourceFFModels cache) :
    let run := markedTowerPlainSourceGroupsCached key cache stock
    run.1=.ok (markedTowerPlainSourceLiteralGroups key) ∧ MarkedTowerPlainSourceFFModels run.2.1 ∧
      markedTowerPlainSourceFFOtherView run.2.1=markedTowerPlainSourceFFOtherView cache ∧ run.2.1.mapped=cache.mapped := by
  have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerPlainSourceFFGroupsSelect key cache.dictionary
  cases found : markedTowerNamespaceFind markedTowerPlainSourceFFGroupsSelect key cache.dictionary with
  | some groups =>
    have value := marked_tower_source_memo_ENTIRE_find _ _ _ models.1 groups (lookup.symm.trans found)
    simp only [markedTowerPlainSourceGroupsCached,found]
    exact ⟨congrArg Except.ok value.2,models,trivial,trivial⟩
  | none =>
    have value := marked_tower_plain_source_shape_ENTIRE_groups_execution key stock
    have assigned := marked_tower_plain_source_FF_ENTIRE_groups_assignment key
      (markedTowerPlainSourceLiteralGroupsEngine key stock).1 cache
    simp only [markedTowerPlainSourceGroupsCached,found,ite_eq_left allowed]
    exact ⟨congrArg Except.ok value,
      marked_tower_plain_source_FF_ENTIRE_groups_store_models key allowed _ value cache models,
      assigned.2.2.1,assigned.2.2.2⟩

theorem marked_tower_plain_source_FF_ENTIRE_cached_DP
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (allowed : bitValue key.2.2.2≤key.2.1)
    (cache : MarkedTowerPlainSourceFFContext K V) (stock : MarkedTowerRefinedSourceLiteralGlobalStock)
    (models : MarkedTowerPlainSourceFFModels cache) :
    let run := markedTowerPlainSourceDPCached key cache stock
    run.1=.ok (markedTowerPlainSourceLiteralDPAnswer key) ∧ MarkedTowerPlainSourceFFModels run.2.1 ∧
      markedTowerPlainSourceFFOtherView run.2.1=markedTowerPlainSourceFFOtherView cache ∧ run.2.1.mapped=cache.mapped := by
  have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerPlainSourceFFDPSelect key cache.dictionary
  cases found : markedTowerNamespaceFind markedTowerPlainSourceFFDPSelect key cache.dictionary with
  | some table =>
    have value := marked_tower_source_memo_ENTIRE_find _ _ _ models.2 table (lookup.symm.trans found)
    simp only [markedTowerPlainSourceDPCached,found]
    exact ⟨congrArg Except.ok value.2,models,trivial,trivial⟩
  | none =>
    let groups := markedTowerPlainSourceGroupsCached (key.1,key.2.1,key.2.2.2) cache stock
    have grouped := marked_tower_plain_source_FF_ENTIRE_cached_groups (key.1,key.2.1,key.2.2.2) allowed cache stock models
    have value : (markedTowerPlainSourceLowerSolveLoop key.1 key.2.2.1
        (markedTowerPlainSourceLiteralGroups (key.1,key.2.1,key.2.2.2)) [] groups.2.2.lower).1=
        markedTowerPlainSourceLiteralDPAnswer key := by
      rw [marked_tower_plain_source_shape_ENTIRE_solve_loop]
      rfl
    simp only [markedTowerPlainSourceDPCached,found,grouped.1]
    have assigned := marked_tower_plain_source_FF_ENTIRE_DP_assignment key
      (markedTowerPlainSourceLowerSolveLoop key.1 key.2.2.1
        (markedTowerPlainSourceLiteralGroups (key.1,key.2.1,key.2.2.2)) [] groups.2.2.lower).1 groups.2.1
    exact ⟨congrArg Except.ok value,
      marked_tower_plain_source_FF_ENTIRE_DP_store_models key allowed _ value groups.2.1 grouped.2.1,
      assigned.2.2.1.trans grouped.2.2.1,assigned.2.2.2.trans grouped.2.2.2⟩

/-- Correct histories cannot contain a successful value for a failing
constructor key. The actual exception retains the ENTIRE input state. -/
theorem marked_tower_plain_source_FF_ENTIRE_groups_constructor_error
    {K V : Type} (key : MarkedTowerRefinedShapeCacheKey) (invalid : ¬bitValue key.2.2≤key.2.1)
    (cache : MarkedTowerPlainSourceFFContext K V) (stock : MarkedTowerRefinedSourceLiteralGlobalStock)
    (models : MarkedTowerPlainSourceFFModels cache) :
    markedTowerPlainSourceGroupsCached key cache stock=(.error key,(cache,stock)) := by
  have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerPlainSourceFFGroupsSelect key cache.dictionary
  cases found : markedTowerNamespaceFind markedTowerPlainSourceFFGroupsSelect key cache.dictionary with
  | some groups =>
    have correct := marked_tower_source_memo_ENTIRE_find _ _ _ models.1 groups (lookup.symm.trans found)
    exact False.elim (invalid correct.1)
  | none => simp only [markedTowerPlainSourceGroupsCached,found,ite_eq_right invalid]

theorem marked_tower_plain_source_FF_ENTIRE_DP_constructor_error
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (invalid : ¬bitValue key.2.2.2≤key.2.1)
    (cache : MarkedTowerPlainSourceFFContext K V) (stock : MarkedTowerRefinedSourceLiteralGlobalStock)
    (models : MarkedTowerPlainSourceFFModels cache) :
    markedTowerPlainSourceDPCached key cache stock=(.error (key.1,key.2.1,key.2.2.2),(cache,stock)) := by
  have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerPlainSourceFFDPSelect key cache.dictionary
  cases found : markedTowerNamespaceFind markedTowerPlainSourceFFDPSelect key cache.dictionary with
  | some table =>
    have correct := marked_tower_source_memo_ENTIRE_find _ _ _ models.2 table (lookup.symm.trans found)
    exact False.elim (invalid correct.1)
  | none =>
    simp only [markedTowerPlainSourceDPCached,found,
      marked_tower_plain_source_FF_ENTIRE_groups_constructor_error (key.1,key.2.1,key.2.2.2) invalid cache stock models]

theorem marked_tower_plain_source_FF_ENTIRE_selected_group_flags
    {K V : Type} (entry : MarkedTowerPlainSourceFFEntry K V) (key : MarkedTowerRefinedShapeCacheKey)
    (groups : MarkedTowerRefinedShapeGroups) (selected : markedTowerPlainSourceFFGroupsSelect entry=some (key,groups)) :
    markedTowerPlainSourceFFGroupFlags entry=some (false,false) := by
  cases entry with
  | prior _ => simp [markedTowerPlainSourceFFGroupsSelect] at selected
  | shapes _ _ => rfl

theorem marked_tower_plain_source_FF_ENTIRE_selected_DP_flags
    {K V : Type} (entry : MarkedTowerPlainSourceFFEntry K V) (key : MarkedTowerAssemblyCacheKey)
    (table : FiniteWeightedTable MarkedTowerPlainAssemblyRawKey) (selected : markedTowerPlainSourceFFDPSelect entry=some (key,table)) :
    markedTowerPlainSourceFFDPFlags entry=some (false,false) := by
  cases entry with
  | shapes _ _ => simp [markedTowerPlainSourceFFDPSelect] at selected
  | prior prior => cases prior <;> simp_all [markedTowerPlainSourceFFDPSelect,markedTowerFFDPSelect,markedTowerPlainSourceFFDPFlags]

theorem marked_tower_plain_source_FF_ENTIRE_groups_hit
    {K V : Type} (key : MarkedTowerRefinedShapeCacheKey) (cache : MarkedTowerPlainSourceFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (groups : MarkedTowerRefinedShapeGroups)
    (found : markedTowerNamespaceFind markedTowerPlainSourceFFGroupsSelect key cache.dictionary=some groups) :
    markedTowerPlainSourceGroupsCached key cache stock=(.ok groups,(cache,stock)) := by
  rw [markedTowerPlainSourceGroupsCached,found]

theorem marked_tower_plain_source_FF_ENTIRE_DP_hit
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerPlainSourceFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (table : FiniteWeightedTable MarkedTowerPlainAssemblyRawKey)
    (found : markedTowerNamespaceFind markedTowerPlainSourceFFDPSelect key cache.dictionary=some table) :
    markedTowerPlainSourceDPCached key cache stock=(.ok table,(cache,stock)) := by
  rw [markedTowerPlainSourceDPCached,found]

theorem marked_tower_plain_source_FF_ENTIRE_groups_store_find
    {K V : Type} (key : MarkedTowerRefinedShapeCacheKey) (groups : MarkedTowerRefinedShapeGroups)
    (cache : MarkedTowerPlainSourceFFContext K V) :
    markedTowerNamespaceFind markedTowerPlainSourceFFGroupsSelect key
      (markedTowerPlainSourceFFStoreGroups key groups cache).dictionary=some groups := by
  rw [marked_tower_namespace_ENTIRE_lookup,(marked_tower_plain_source_FF_ENTIRE_groups_assignment key groups cache).1,
    marked_tower_source_memo_ENTIRE_stored_find]

theorem marked_tower_plain_source_FF_ENTIRE_DP_store_find
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (table : FiniteWeightedTable MarkedTowerPlainAssemblyRawKey)
    (cache : MarkedTowerPlainSourceFFContext K V) :
    markedTowerNamespaceFind markedTowerPlainSourceFFDPSelect key
      (markedTowerPlainSourceFFStoreDP key table cache).dictionary=some table := by
  rw [marked_tower_namespace_ENTIRE_lookup,(marked_tower_plain_source_FF_ENTIRE_DP_assignment key table cache).1,
    marked_tower_source_memo_ENTIRE_stored_find]

theorem marked_tower_plain_source_FF_ENTIRE_groups_returned_stored
    {K V : Type} (key : MarkedTowerRefinedShapeCacheKey) (cache : MarkedTowerPlainSourceFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (groups : MarkedTowerRefinedShapeGroups)
    (success : (markedTowerPlainSourceGroupsCached key cache stock).1=.ok groups) :
    markedTowerNamespaceFind markedTowerPlainSourceFFGroupsSelect key
      (markedTowerPlainSourceGroupsCached key cache stock).2.1.dictionary=some groups := by
  rw [markedTowerPlainSourceGroupsCached] at success ⊢
  cases found : markedTowerNamespaceFind markedTowerPlainSourceFFGroupsSelect key cache.dictionary with
  | some stored =>
    simp only [found] at success ⊢
    have same := Except.ok.inj success
    subst groups
    rfl
  | none =>
    simp only [found] at success ⊢
    by_cases allowed : bitValue key.2.2≤key.2.1
    · simp only [ite_eq_left allowed] at success ⊢
      have same := Except.ok.inj success
      rw [←same]
      exact marked_tower_plain_source_FF_ENTIRE_groups_store_find key _ cache
    · simp only [ite_eq_right allowed] at success
      cases success

theorem marked_tower_plain_source_FF_ENTIRE_DP_returned_stored
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerPlainSourceFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (table : FiniteWeightedTable MarkedTowerPlainAssemblyRawKey)
    (success : (markedTowerPlainSourceDPCached key cache stock).1=.ok table) :
    markedTowerNamespaceFind markedTowerPlainSourceFFDPSelect key
      (markedTowerPlainSourceDPCached key cache stock).2.1.dictionary=some table := by
  rw [markedTowerPlainSourceDPCached] at success ⊢
  cases found : markedTowerNamespaceFind markedTowerPlainSourceFFDPSelect key cache.dictionary with
  | some stored =>
    simp only [found] at success ⊢
    have same := Except.ok.inj success
    subst table
    rfl
  | none =>
    simp only [found] at success ⊢
    cases branch : (markedTowerPlainSourceGroupsCached (key.1,key.2.1,key.2.2.2) cache stock).1 with
    | error error => simp only [branch] at success;cases success
    | ok rows =>
      simp only [branch] at success ⊢
      have same := Except.ok.inj success
      rw [←same]
      exact marked_tower_plain_source_FF_ENTIRE_DP_store_find key _ _

theorem marked_tower_plain_source_FF_ENTIRE_groups_repeat
    {K V : Type} (key : MarkedTowerRefinedShapeCacheKey) (cache : MarkedTowerPlainSourceFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (groups : MarkedTowerRefinedShapeGroups)
    (success : (markedTowerPlainSourceGroupsCached key cache stock).1=.ok groups) :
    let run := markedTowerPlainSourceGroupsCached key cache stock
    markedTowerPlainSourceGroupsCached key run.2.1 run.2.2=run :=
  (marked_tower_plain_source_FF_ENTIRE_groups_hit key _ _ groups
    (marked_tower_plain_source_FF_ENTIRE_groups_returned_stored key cache stock groups success)).trans
      (congrArg (fun result => (result,(markedTowerPlainSourceGroupsCached key cache stock).2)) success.symm)

theorem marked_tower_plain_source_FF_ENTIRE_DP_repeat
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerPlainSourceFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (table : FiniteWeightedTable MarkedTowerPlainAssemblyRawKey)
    (success : (markedTowerPlainSourceDPCached key cache stock).1=.ok table) :
    let run := markedTowerPlainSourceDPCached key cache stock
    markedTowerPlainSourceDPCached key run.2.1 run.2.2=run :=
  (marked_tower_plain_source_FF_ENTIRE_DP_hit key _ _ table
    (marked_tower_plain_source_FF_ENTIRE_DP_returned_stored key cache stock table success)).trans
      (congrArg (fun result => (result,(markedTowerPlainSourceDPCached key cache stock).2)) success.symm)

/-- Complete scalar-mode execution, with the actual exception alternative
and all foreign entries, on every state derived from the source invariants. -/
theorem marked_tower_plain_source_FF_ENTIRE_DP_execution
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerPlainSourceFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (models : MarkedTowerPlainSourceFFModels cache) :
    let run := markedTowerPlainSourceDPCached key cache stock
    run.1=(if bitValue key.2.2.2≤key.2.1 then .ok (markedTowerPlainSourceLiteralDPAnswer key)
      else .error (key.1,key.2.1,key.2.2.2)) ∧ MarkedTowerPlainSourceFFModels run.2.1 ∧
      markedTowerPlainSourceFFOtherView run.2.1=markedTowerPlainSourceFFOtherView cache ∧ run.2.1.mapped=cache.mapped := by
  by_cases allowed : bitValue key.2.2.2≤key.2.1
  · rw [ite_eq_left allowed]
    exact marked_tower_plain_source_FF_ENTIRE_cached_DP key allowed cache stock models
  · rw [ite_eq_right allowed,marked_tower_plain_source_FF_ENTIRE_DP_constructor_error key allowed cache stock models]
    exact ⟨rfl,models,rfl,rfl⟩

theorem marked_tower_plain_source_FF_ENTIRE_actual_return_admissible
    (f : Nat) (ret : Option (Fin f)) : bitValue ret.isSome≤f := by
  cases ret with
  | none => simp [bitValue]
  | some vertex =>
    have bound := vertex.isLt
    simp only [Option.isSome_some,bitValue]
    omega

/-- ENTIRE actual cached execution succeeds on every ORIGINAL graph
stock and has the whole physical assembly/escape census. Every native
condition is derived from the actual return label, never supplied. -/
theorem marked_tower_plain_source_FF_ENTIRE_original_physical_census
    {K V : Type} (c f allowed : Nat) (ret : Option (Fin f)) (cache : MarkedTowerPlainSourceFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (models : MarkedTowerPlainSourceFFModels cache)
    (observe : MarkedTowerPlainAssemblyRawKey → Int) :
    let run := markedTowerPlainSourceDPCached (c,f,allowed,ret.isSome) cache stock
    run.1=.ok (markedTowerPlainSourceLiteralDPAnswer (c,f,allowed,ret.isSome)) ∧
      (match run.1 with | .ok table => weightedTableObservation table observe | .error _ => 0)=
        ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.map
          (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements.map
            (fun escape => observe (markedTowerPlainSourceAssemblyOutput
              (markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape)))).sum)).sum ∧
      MarkedTowerPlainSourceFFModels run.2.1 ∧
      markedTowerPlainSourceFFOtherView run.2.1=markedTowerPlainSourceFFOtherView cache ∧ run.2.1.mapped=cache.mapped := by
  have checked := marked_tower_plain_source_FF_ENTIRE_cached_DP (c,f,allowed,ret.isSome)
    (marked_tower_plain_source_FF_ENTIRE_actual_return_admissible f ret) cache stock models
  refine ⟨checked.1,?_,checked.2⟩
  rw [checked.1]
  have census := marked_tower_plain_source_shape_ENTIRE_original_physical_census c f allowed ret stock observe
  rw [marked_tower_plain_source_shape_ENTIRE_solve_execution] at census
  exact census

/-- Every raw FOUR-field getter, including absent outputs, belongs to
that same successful source call and the entire original graph fiber. -/
theorem marked_tower_plain_source_FF_ENTIRE_original_output_fiber
    {K V : Type} (c f allowed : Nat) (ret : Option (Fin f)) (cache : MarkedTowerPlainSourceFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (models : MarkedTowerPlainSourceFFModels cache)
    (wanted : MarkedTowerPlainAssemblyRawKey) :
    let run := markedTowerPlainSourceDPCached (c,f,allowed,ret.isSome) cache stock
    run.1=.ok (markedTowerPlainSourceLiteralDPAnswer (c,f,allowed,ret.isSome)) ∧
      (match run.1 with | .ok table => weightedTableLookup table wanted | .error _ => 0)=
        ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.map
          (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements.map
            (fun escape => if markedTowerPlainSourceAssemblyOutput
              (markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape)=wanted then (1 : Int) else 0)).sum)).sum := by
  have checked := marked_tower_plain_source_FF_ENTIRE_cached_DP (c,f,allowed,ret.isSome)
    (marked_tower_plain_source_FF_ENTIRE_actual_return_admissible f ret) cache stock models
  refine ⟨checked.1,?_⟩
  rw [checked.1]
  have counted := marked_tower_plain_source_shape_ENTIRE_original_output_fiber c f allowed ret stock wanted
  rw [marked_tower_plain_source_shape_ENTIRE_solve_execution] at counted
  exact counted

/-- Genuine all-global cold startup derives the FF invariants and
constructor success from the original stocks, with no cache premise. -/
theorem marked_tower_plain_source_FF_ENTIRE_cold_original_output_fiber
    (K V : Type) (c f allowed : Nat) (ret : Option (Fin f)) (wanted : MarkedTowerPlainAssemblyRawKey) :
    let run := markedTowerPlainSourceDPCached (c,f,allowed,ret.isSome) (markedTowerPlainSourceFFCold K V)
      markedTowerRefinedSourceLiteralGlobalCold
    run.1=.ok (markedTowerPlainSourceLiteralDPAnswer (c,f,allowed,ret.isSome)) ∧
      (match run.1 with | .ok table => weightedTableLookup table wanted | .error _ => 0)=
        ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.map
          (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements.map
            (fun escape => if markedTowerPlainSourceAssemblyOutput
              (markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape)=wanted then (1 : Int) else 0)).sum)).sum :=
  marked_tower_plain_source_FF_ENTIRE_original_output_fiber c f allowed ret (markedTowerPlainSourceFFCold K V)
    markedTowerRefinedSourceLiteralGlobalCold (marked_tower_plain_source_FF_ENTIRE_cold_models K V) wanted

/-- Literal source tuple keys, with the actual plain payload or the
independent value of a different refinement. -/
def markedTowerPlainSourceFFGroupRawRow {K V : Type} : MarkedTowerPlainSourceFFEntry K V →
    Option ((String×Nat×Nat×Bool×Bool×Bool)×Sum MarkedTowerRefinedShapeGroups V)
  | .shapes key groups => some (markedTowerPlainSourceGroupKey key (false,false),.inl groups)
  | .prior (.foreign (.groups key flags) value) => some (markedTowerPlainSourceGroupKey key flags.val,.inr value)
  | _ => none

def markedTowerPlainSourceFFDPRawRow {K V : Type} : MarkedTowerPlainSourceFFEntry K V →
    Option ((String×Nat×Nat×Nat×Bool×Bool×Bool)×Sum (FiniteWeightedTable MarkedTowerPlainAssemblyRawKey) V)
  | .prior (.dp key table) => some (markedTowerPlainSourceDPKey key (false,false),.inl table)
  | .prior (.foreign (.dp key flags) value) => some (markedTowerPlainSourceDPKey key flags.val,.inr value)
  | _ => none

/-- Actual full-tuple lookup is EXACTLY the typed plain projection.
Different flag populations cannot be returned, even in a mixed warm FF. -/
theorem marked_tower_plain_source_FF_ENTIRE_literal_group_find
    {K V : Type} (key : MarkedTowerRefinedShapeCacheKey) (entries : List (MarkedTowerPlainSourceFFEntry K V)) :
    markedTowerNamespaceFind markedTowerPlainSourceFFGroupRawRow (markedTowerPlainSourceGroupKey key (false,false)) entries=
      (markedTowerNamespaceFind markedTowerPlainSourceFFGroupsSelect key entries).map Sum.inl := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    cases entry with
    | shapes other groups =>
      have keys : markedTowerPlainSourceGroupKey other (false,false)=markedTowerPlainSourceGroupKey key (false,false) ↔ other=key :=
        ⟨fun same => (marked_tower_plain_source_FF_ENTIRE_group_key_injective other key _ _ same).1,
          fun same => congrArg (fun input => markedTowerPlainSourceGroupKey input (false,false)) same⟩
      simp only [markedTowerNamespaceFind,markedTowerPlainSourceFFGroupRawRow,markedTowerPlainSourceFFGroupsSelect,keys]
      by_cases same : other=key <;> simp only [same,ite_true,ite_false,Option.map_some,ih]
    | prior prior =>
      cases prior with
      | level _ _ => simpa only [markedTowerNamespaceFind,markedTowerPlainSourceFFGroupRawRow,markedTowerPlainSourceFFGroupsSelect] using ih
      | assembly _ => simpa only [markedTowerNamespaceFind,markedTowerPlainSourceFFGroupRawRow,markedTowerPlainSourceFFGroupsSelect] using ih
      | dp _ _ => simpa only [markedTowerNamespaceFind,markedTowerPlainSourceFFGroupRawRow,markedTowerPlainSourceFFGroupsSelect] using ih
      | foreign other value =>
        cases other with
        | groups other flags =>
          simpa only [markedTowerNamespaceFind,markedTowerPlainSourceFFGroupRawRow,markedTowerPlainSourceFFGroupsSelect,
            ite_eq_right (Ne.symm (marked_tower_plain_source_FF_ENTIRE_group_mode_separation key other flags))] using ih
        | dp _ _ => simpa only [markedTowerNamespaceFind,markedTowerPlainSourceFFGroupRawRow,markedTowerPlainSourceFFGroupsSelect] using ih
        | foreign _ => simpa only [markedTowerNamespaceFind,markedTowerPlainSourceFFGroupRawRow,markedTowerPlainSourceFFGroupsSelect] using ih

theorem marked_tower_plain_source_FF_ENTIRE_literal_DP_find
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (entries : List (MarkedTowerPlainSourceFFEntry K V)) :
    markedTowerNamespaceFind markedTowerPlainSourceFFDPRawRow (markedTowerPlainSourceDPKey key (false,false)) entries=
      (markedTowerNamespaceFind markedTowerPlainSourceFFDPSelect key entries).map Sum.inl := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    cases entry with
    | shapes _ _ => simpa only [markedTowerNamespaceFind,markedTowerPlainSourceFFDPRawRow,markedTowerPlainSourceFFDPSelect] using ih
    | prior prior =>
      cases prior with
      | level _ _ => simpa only [markedTowerNamespaceFind,markedTowerPlainSourceFFDPRawRow,markedTowerPlainSourceFFDPSelect,markedTowerFFDPSelect] using ih
      | assembly _ => simpa only [markedTowerNamespaceFind,markedTowerPlainSourceFFDPRawRow,markedTowerPlainSourceFFDPSelect,markedTowerFFDPSelect] using ih
      | dp other table =>
        have keys : markedTowerPlainSourceDPKey other (false,false)=markedTowerPlainSourceDPKey key (false,false) ↔ other=key :=
          ⟨fun same => (marked_tower_plain_source_FF_ENTIRE_DP_key_injective other key _ _ same).1,
            fun same => congrArg (fun input => markedTowerPlainSourceDPKey input (false,false)) same⟩
        simp only [markedTowerNamespaceFind,markedTowerPlainSourceFFDPRawRow,markedTowerPlainSourceFFDPSelect,markedTowerFFDPSelect,keys]
        by_cases same : other=key <;> simp only [same,ite_true,ite_false,Option.map_some,ih]
      | foreign other value =>
        cases other with
        | groups _ _ => simpa only [markedTowerNamespaceFind,markedTowerPlainSourceFFDPRawRow,markedTowerPlainSourceFFDPSelect,markedTowerFFDPSelect] using ih
        | dp other flags =>
          simpa only [markedTowerNamespaceFind,markedTowerPlainSourceFFDPRawRow,markedTowerPlainSourceFFDPSelect,markedTowerFFDPSelect,
            ite_eq_right (Ne.symm (marked_tower_plain_source_FF_ENTIRE_DP_mode_separation key other flags))] using ih
        | foreign _ => simpa only [markedTowerNamespaceFind,markedTowerPlainSourceFFDPRawRow,markedTowerPlainSourceFFDPSelect,markedTowerFFDPSelect] using ih

/-- Successful source stores are found at the ACTUAL literal tuple key,
including both false flags, without aliasing a refined/statistical key. -/
theorem marked_tower_plain_source_FF_ENTIRE_literal_group_returned_stored
    {K V : Type} (key : MarkedTowerRefinedShapeCacheKey) (cache : MarkedTowerPlainSourceFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (groups : MarkedTowerRefinedShapeGroups)
    (success : (markedTowerPlainSourceGroupsCached key cache stock).1=.ok groups) :
    markedTowerNamespaceFind markedTowerPlainSourceFFGroupRawRow (markedTowerPlainSourceGroupKey key (false,false))
      (markedTowerPlainSourceGroupsCached key cache stock).2.1.dictionary=some (.inl groups) := by
  rw [marked_tower_plain_source_FF_ENTIRE_literal_group_find,
    marked_tower_plain_source_FF_ENTIRE_groups_returned_stored key cache stock groups success]
  rfl

theorem marked_tower_plain_source_FF_ENTIRE_literal_DP_returned_stored
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerPlainSourceFFContext K V)
    (stock : MarkedTowerRefinedSourceLiteralGlobalStock) (table : FiniteWeightedTable MarkedTowerPlainAssemblyRawKey)
    (success : (markedTowerPlainSourceDPCached key cache stock).1=.ok table) :
    markedTowerNamespaceFind markedTowerPlainSourceFFDPRawRow (markedTowerPlainSourceDPKey key (false,false))
      (markedTowerPlainSourceDPCached key cache stock).2.1.dictionary=some (.inl table) := by
  rw [marked_tower_plain_source_FF_ENTIRE_literal_DP_find,
    marked_tower_plain_source_FF_ENTIRE_DP_returned_stored key cache stock table success]
  rfl

/-- The SAME successful cached output has the real source's entire
four-key dictionary order/support, retaining raw zero writes. -/
theorem marked_tower_plain_source_FF_ENTIRE_cached_dictionary
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (allowed : bitValue key.2.2.2≤key.2.1)
    (cache : MarkedTowerPlainSourceFFContext K V) (stock : MarkedTowerRefinedSourceLiteralGlobalStock)
    (models : MarkedTowerPlainSourceFFModels cache) :
    let run := markedTowerPlainSourceDPCached key cache stock
    let table := match run.1 with | .ok value => value | .error _ => []
    let rows := markedTowerPlainSourceCombinationSolveRows key.1 key.2.2.1
      (markedTowerPlainSourceLiteralGroups (key.1,key.2.1,key.2.2.2))
    run.1=.ok (markedTowerPlainSourceLiteralDPAnswer key) ∧
      (table.map Prod.fst).Nodup ∧ table.map Prod.fst=markedTowerSourceFirstKeys (rows.map Prod.fst) [] ∧
      ∀ output,output∈table.map Prod.fst ↔ output∈rows.map Prod.fst := by
  have success := (marked_tower_plain_source_FF_ENTIRE_cached_DP key allowed cache stock models).1
  refine ⟨success,?_⟩
  rw [success]
  have dictionary := marked_tower_plain_source_shape_ENTIRE_solve_dictionary key stock
  rw [marked_tower_plain_source_shape_ENTIRE_solve_execution] at dictionary
  exact dictionary

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def markedTowerStatRaiseCounts {I : Type} [DecidableEq I]
    (counts : I → Nat) (chosen : I) (i : I) : Nat := counts i+if i=chosen then 1 else 0

noncomputable def markedTowerStatLowerCounts {I : Type} [DecidableEq I]
    (counts : I → Nat) (chosen : I) (i : I) : Nat := if i=chosen then counts i-1 else counts i

theorem marked_tower_stat_point_ENTIRE_lower_coordinates
    {I : Type} [DecidableEq I] (counts : I → Nat) (chosen : I) (positive : 0<counts chosen) (i : I) :
    markedTowerStatRaiseCounts (markedTowerStatLowerCounts counts chosen) chosen i=counts i := by
  unfold markedTowerStatRaiseCounts markedTowerStatLowerCounts
  by_cases same : i=chosen
  · subst i;simp only [ite_true];omega
  · simp only [ite_eq_right same,Nat.add_zero]

theorem marked_tower_stat_point_ENTIRE_lower_sum
    {I : Type} [DecidableEq I] (classes : FiniteListing I) (n : Nat)
    (counts : NumericPopulationRow (n+1) classes) (chosen : I) (positive : 0<(counts.val chosen).val) :
    (classes.elements.map (markedTowerStatLowerCounts (fun i => (counts.val i).val) chosen)).sum=n := by
  have restore := congrArg List.sum (List.map_congr_left (l:=classes.elements)
    (fun i _ => marked_tower_stat_point_ENTIRE_lower_coordinates (fun j => (counts.val j).val) chosen positive i))
  change (classes.elements.map (fun i => markedTowerStatLowerCounts (fun j => (counts.val j).val) chosen i+
    if i=chosen then 1 else 0)).sum=(classes.elements.map (fun i => (counts.val i).val)).sum at restore
  rw [sum_map_add_weights,sum_map_single_weight classes.nodup chosen (classes.complete chosen) 1,counts.property] at restore
  omega

noncomputable def markedTowerStatLowerPopulation {I : Type} [DecidableEq I]
    (classes : FiniteListing I) (n : Nat) (counts : NumericPopulationRow (n+1) classes)
    (chosen : I) (positive : 0<(counts.val chosen).val) : NumericPopulationRow n classes :=
  ⟨(fun i => ⟨markedTowerStatLowerCounts (fun j => (counts.val j).val) chosen i,by
    have member : markedTowerStatLowerCounts (fun j => (counts.val j).val) chosen i ∈
        classes.elements.map (markedTowerStatLowerCounts (fun j => (counts.val j).val) chosen) :=
      List.mem_map.mpr ⟨i,classes.complete i,rfl⟩
    have below := nat_member_le_list_sum member
    rw [marked_tower_stat_point_ENTIRE_lower_sum classes n counts chosen positive] at below
    omega⟩),marked_tower_stat_point_ENTIRE_lower_sum classes n counts chosen positive⟩

noncomputable def markedTowerStatRaisePopulation {I : Type} [DecidableEq I]
    (classes : FiniteListing I) (n : Nat) (counts : NumericPopulationRow n classes) (chosen : I) : NumericPopulationRow (n+1) classes :=
  ⟨(fun i => ⟨markedTowerStatRaiseCounts (fun j => (counts.val j).val) chosen i,by
    have below := (counts.val i).isLt
    change (counts.val i).val+(if i=chosen then 1 else 0)<n+2
    split <;> omega⟩),by
      change (classes.elements.map (fun i => (counts.val i).val+if i=chosen then 1 else 0)).sum=n+1
      rw [sum_map_add_weights,counts.property,sum_map_single_weight classes.nodup chosen (classes.complete chosen) 1]⟩

theorem marked_tower_stat_point_ENTIRE_raised_positive
    {I : Type} [DecidableEq I] (classes : FiniteListing I) (n : Nat) (counts : NumericPopulationRow n classes) (chosen : I) :
    0<((markedTowerStatRaisePopulation classes n counts chosen).val chosen).val := by
  change 0<markedTowerStatRaiseCounts (fun i => (counts.val i).val) chosen chosen
  simp [markedTowerStatRaiseCounts]

theorem marked_tower_stat_point_ENTIRE_raise_lower
    {I : Type} [DecidableEq I] (classes : FiniteListing I) (n : Nat)
    (counts : NumericPopulationRow (n+1) classes) (chosen : I) (positive : 0<(counts.val chosen).val) :
    markedTowerStatRaisePopulation classes n (markedTowerStatLowerPopulation classes n counts chosen positive) chosen=counts := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact marked_tower_stat_point_ENTIRE_lower_coordinates (fun j => (counts.val j).val) chosen positive i

theorem marked_tower_stat_point_ENTIRE_lower_raise
    {I : Type} [DecidableEq I] (classes : FiniteListing I) (n : Nat) (counts : NumericPopulationRow n classes) (chosen : I) :
    markedTowerStatLowerPopulation classes n (markedTowerStatRaisePopulation classes n counts chosen) chosen
      (marked_tower_stat_point_ENTIRE_raised_positive classes n counts chosen)=counts := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  change markedTowerStatLowerCounts (markedTowerStatRaiseCounts (fun j => (counts.val j).val) chosen) chosen i=(counts.val i).val
  unfold markedTowerStatLowerCounts markedTowerStatRaiseCounts
  by_cases same : i=chosen <;> simp [same]

abbrev MarkedTowerStatPointedPopulation {I : Type} (classes : FiniteListing I) (n : Nat) :=
  {pair : NumericPopulationRow (n+1) classes×I // 0<(pair.1.val pair.2).val}

/-- BOTH maps between the actual source chosen-cell population and an
independent distinguished cell plus ALL remaining-label populations. -/
noncomputable def markedTowerStatPointedPopulationLabels {I : Type} [DecidableEq I]
    (classes : FiniteListing I) (n : Nat) :
    LabelIso (MarkedTowerStatPointedPopulation classes n) (I×NumericPopulationRow n classes) where
  forward := fun point => (point.val.2,markedTowerStatLowerPopulation classes n point.val.1 point.val.2 point.property)
  backward := fun pair => ⟨(markedTowerStatRaisePopulation classes n pair.2 pair.1,pair.1),
    marked_tower_stat_point_ENTIRE_raised_positive classes n pair.2 pair.1⟩
  left_inverse := fun point => Subtype.ext (Prod.ext
    (marked_tower_stat_point_ENTIRE_raise_lower classes n point.val.1 point.val.2 point.property) rfl)
  right_inverse := fun pair => Prod.ext rfl (marked_tower_stat_point_ENTIRE_lower_raise classes n pair.2 pair.1)

noncomputable def markedTowerStatPointedPopulationListing {I : Type} [DecidableEq I]
    (classes : FiniteListing I) (n : Nat) : FiniteListing (MarkedTowerStatPointedPopulation classes n) :=
  subtypeListing (productListing (numericPopulationRowListing (n+1) classes) classes)
    (fun pair => 0<(pair.1.val pair.2).val)

/-- Actual reduced-composition coefficient of the source power row.
The distinguished label contributes its cell power; all OTHER labels
contribute ordinary cell masses. -/
noncomputable def markedTowerStatPointedWeight {I : Type} [DecidableEq I]
    (classes : FiniteListing I) (n : Nat) (mass power : I → Nat)
    (point : MarkedTowerStatPointedPopulation classes n) : Int :=
  (numericWeightedPopulationRowWeight n classes mass
    (markedTowerStatLowerPopulation classes n point.val.1 point.val.2 point.property) : Int)*(power point.val.2 : Int)

/-- ENTIRE source chosen-cell/reduced-composition sum, under any joint
observation of all output populations AND the distinguished output cell,
is the independent labeled assignment sum. No marginal or fixed prefix. -/
theorem marked_tower_stat_point_ENTIRE_power_assignments
    {V I : Type} [DecidableEq V] [DecidableEq I]
    (vertices : FiniteListing V) (classes : FiniteListing I) (mass power : I → Nat)
    (observe : (I → Nat) → I → Int) :
    ((markedTowerStatPointedPopulationListing classes vertices.elements.length).elements.map
      (fun point => markedTowerStatPointedWeight classes vertices.elements.length mass power point*
        observe (fun i => (point.val.1.val i).val) point.val.2)).sum=
      (classes.elements.map (fun chosen =>
        ((generalPiListing vertices (fun _ => classes)).elements.map (fun tags =>
          (vertices.elements.map (fun v => (mass (tags v) : Int))).prod*
            ((power chosen : Int)*observe
              (markedTowerStatRaiseCounts (fun i => (colorPopulationVector vertices tags i).val) chosen) chosen))).sum)).sum := by
  let n := vertices.elements.length
  let source := markedTowerStatPointedPopulationListing classes n
  let target := productListing classes (numericPopulationRowListing n classes)
  let iso := markedTowerStatPointedPopulationLabels classes n
  let first := fun point : MarkedTowerStatPointedPopulation classes n =>
    markedTowerStatPointedWeight classes n mass power point*observe (fun i => (point.val.1.val i).val) point.val.2
  let second := fun pair : I×NumericPopulationRow n classes =>
    (numericWeightedPopulationRowWeight n classes mass pair.2 : Int)*
      ((power pair.1 : Int)*observe
        (fun i => ((markedTowerStatRaisePopulation classes n pair.2 pair.1).val i).val) pair.1)
  have moved := weighted_sum_relabel_integer source target iso first second (by
    intro point
    change (numericWeightedPopulationRowWeight n classes mass
      (markedTowerStatLowerPopulation classes n point.val.1 point.val.2 point.property) : Int)*
        (power point.val.2 : Int)*observe (fun i => (point.val.1.val i).val) point.val.2=_
    dsimp only [second,iso,markedTowerStatPointedPopulationLabels]
    rw [marked_tower_stat_point_ENTIRE_raise_lower]
    exact Int.mul_assoc _ _ _)
  refine moved.trans ?_
  rw [weighted_product_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro chosen _
  exact (numeric_weighted_population_assignments_grouping vertices classes mass
    (fun counts => (power chosen : Int)*observe
      (markedTowerStatRaiseCounts (fun i => (counts i).val) chosen) chosen)).symm

/-- Scalar companion for the SAME unrestricted population observation.
Together with the power theorem this is the mass/row coefficient engine. -/
theorem marked_tower_stat_point_ENTIRE_mass_assignments
    {V I : Type} [DecidableEq V] [DecidableEq I]
    (vertices : FiniteListing V) (classes : FiniteListing I) (mass : I → Nat)
    (observe : (I → Nat) → Int) :
    ((numericPopulationRowListing vertices.elements.length classes).elements.map
      (fun counts => (numericWeightedPopulationRowWeight vertices.elements.length classes mass counts : Int)*
        observe (fun i => (counts.val i).val))).sum=
      ((generalPiListing vertices (fun _ => classes)).elements.map (fun tags =>
        (vertices.elements.map (fun v => (mass (tags v) : Int))).prod*
          observe (fun i => (colorPopulationVector vertices tags i).val))).sum :=
  (numeric_weighted_population_assignments_grouping vertices classes mass
    (fun counts => observe (fun i => (counts i).val))).symm

structure MarkedTowerStatCell where
  category : Fin 4
  returnBit : Bool
  mass : Nat
  power : Nat

abbrev MarkedTowerStatCategoryKey := List Nat×Nat
abbrev MarkedTowerStatCategoryValue := Int×(Fin 4 → Int)
abbrev MarkedTowerStatCategoryTable := List (MarkedTowerStatCategoryKey×MarkedTowerStatCategoryValue)

def markedTowerStatCategoryIndex (shot zero : Bool) : Fin 4 :=
  ⟨2*bitValue shot+bitValue (!zero),by cases shot <;> cases zero <;> decide⟩

/-- The literal edge-cell outer order, return-bit inner order and every
mass/power field of _ffdp_stat_category_transitions. -/
def markedTowerStatCategoryCells (category : Nat) (targets : Nat) (eligible : Bool) : List MarkedTowerStatCell :=
  let shot := decide (2≤category)
  let zero := decide (category%2=0)
  let edges : List (Bool×Nat×Nat) :=
    if zero then [(true,1,1)]++(if 0<targets then [(false,2^targets-1,4^targets-1)] else [])
    else [(false,2^targets,4^targets)]
  let bits := if eligible && !shot then [false,true] else [false]
  edges.flatMap (fun edge => bits.map (fun bit =>
    ⟨markedTowerStatCategoryIndex (shot || bit) edge.1,bit,edge.2.1,edge.2.2⟩))

noncomputable def markedTowerStatCellKey {I : Type} (classes : FiniteListing I) (cell : I → MarkedTowerStatCell)
    (counts : I → Nat) : MarkedTowerStatCategoryKey :=
  (List.ofFn (fun output : Fin 4 =>
    (classes.elements.map (fun i => if (cell i).category=output then counts i else 0)).sum),
    (classes.elements.map (fun i => bitValue (cell i).returnBit*counts i)).sum)

def markedTowerStatValueComponent (slot : Option (Fin 4)) (value : MarkedTowerStatCategoryValue) : Int :=
  match slot with | none => value.1 | some i => value.2 i

noncomputable def markedTowerStatCategoryInsert (added : MarkedTowerStatCategoryKey×MarkedTowerStatCategoryValue) :
    MarkedTowerStatCategoryTable → MarkedTowerStatCategoryTable
  | [] => [added]
  | entry::rest =>
    if entry.1=added.1 then (entry.1,(entry.2.1+added.2.1,fun i => entry.2.2 i+added.2.2 i))::rest
    else entry::markedTowerStatCategoryInsert added rest

noncomputable def markedTowerStatCategoryLoop : MarkedTowerStatCategoryTable → MarkedTowerStatCategoryTable → MarkedTowerStatCategoryTable
  | [],prior => prior
  | entry::entries,prior => markedTowerStatCategoryLoop entries (markedTowerStatCategoryInsert entry prior)

def markedTowerStatCategoryComponent (slot : Option (Fin 4)) (table : MarkedTowerStatCategoryTable) :
    FiniteWeightedTable MarkedTowerStatCategoryKey :=
  table.map (fun entry => (entry.1,markedTowerStatValueComponent slot entry.2))

theorem marked_tower_stat_category_ENTIRE_insert_component
    (slot : Option (Fin 4)) (added : MarkedTowerStatCategoryKey×MarkedTowerStatCategoryValue) (prior : MarkedTowerStatCategoryTable) :
    markedTowerStatCategoryComponent slot (markedTowerStatCategoryInsert added prior)=
      weightedTableInsert (added.1,markedTowerStatValueComponent slot added.2) (markedTowerStatCategoryComponent slot prior) := by
  induction prior with
  | nil => rfl
  | cons entry entries ih =>
    by_cases same : entry.1=added.1
    · simp only [markedTowerStatCategoryInsert,ite_eq_left same,markedTowerStatCategoryComponent,List.map_cons,weightedTableInsert]
      cases slot <;> rfl
    · simp only [markedTowerStatCategoryInsert,ite_eq_right same,markedTowerStatCategoryComponent,List.map_cons,weightedTableInsert]
      exact congrArg (List.cons (entry.1,markedTowerStatValueComponent slot entry.2)) ih

theorem marked_tower_stat_category_ENTIRE_loop_component
    (slot : Option (Fin 4)) (rows prior : MarkedTowerStatCategoryTable) :
    markedTowerStatCategoryComponent slot (markedTowerStatCategoryLoop rows prior)=
      markedTowerSourceOrderedCellLoop 1 (markedTowerStatCategoryComponent slot rows) (markedTowerStatCategoryComponent slot prior) := by
  induction rows generalizing prior with
  | nil => rfl
  | cons row rows ih =>
    rw [markedTowerStatCategoryLoop,ih,marked_tower_stat_category_ENTIRE_insert_component]
    simp only [markedTowerStatCategoryComponent,List.map_cons,markedTowerSourceOrderedCellLoop,Int.one_mul]

/-- The unguarded arithmetic expression used after the actual chosen
count is checked positive. Its natural subtraction is literal source data. -/
noncomputable def markedTowerStatReducedCoefficient {I : Type} [DecidableEq I]
    (classes : FiniteListing I) (n : Nat) (mass power : I → Nat)
    (counts : I → Nat) (chosen : I) : Int :=
  ((numericSequentialMultinomial n (classes.elements.map (markedTowerStatLowerCounts counts chosen))*
    (classes.elements.map (fun i => mass i^markedTowerStatLowerCounts counts chosen i)).prod : Nat) : Int)*(power chosen : Int)

theorem marked_tower_stat_point_ENTIRE_reduced_coefficient
    {I : Type} [DecidableEq I] (classes : FiniteListing I) (n : Nat) (mass power : I → Nat)
    (point : MarkedTowerStatPointedPopulation classes n) :
    markedTowerStatPointedWeight classes n mass power point=
      markedTowerStatReducedCoefficient classes n mass power (fun i => (point.val.1.val i).val) point.val.2 := rfl

noncomputable def markedTowerStatCategoryPowerRow {I : Type} [DecidableEq I]
    (classes : FiniteListing I) (n : Nat) (cell : I → MarkedTowerStatCell)
    (counts : NumericPopulationRow (n+1) classes) (output : Fin 4) : Int :=
  (classes.elements.map (fun chosen =>
    if 0<(counts.val chosen).val then
      markedTowerStatReducedCoefficient classes n (fun i => (cell i).mass) (fun i => (cell i).power)
        (fun i => (counts.val i).val) chosen*(if (cell chosen).category=output then 1 else 0)
    else 0)).sum

noncomputable def markedTowerStatCategoryRawRows {I : Type} [DecidableEq I]
    (classes : FiniteListing I) (n : Nat) (cell : I → MarkedTowerStatCell) : MarkedTowerStatCategoryTable :=
  (numericPopulationRowListing (n+1) classes).elements.map (fun counts =>
    (markedTowerStatCellKey classes cell (fun i => (counts.val i).val),
      ((numericWeightedPopulationRowWeight (n+1) classes (fun i => (cell i).mass) counts : Int),
        markedTowerStatCategoryPowerRow classes n cell counts)))

/-- Literal zero multiplicity shortcut and complete actual source
composition/power-row/dictionary loop in every positive multiplicity. -/
noncomputable def markedTowerStatCategoryTransitions (category : Nat) : Nat → Nat → Bool → MarkedTowerStatCategoryTable
  | 0,_,_ => [(([0,0,0,0],0),(1,fun _ => 0))]
  | n+1,targets,eligible =>
    let cells := markedTowerStatCategoryCells category targets eligible
    markedTowerStatCategoryLoop
      (markedTowerStatCategoryRawRows (finListing cells.length) n (fun i => cells[i.val]'i.isLt)) []

theorem marked_tower_stat_category_ENTIRE_loop_observation
    (slot : Option (Fin 4)) (rows : MarkedTowerStatCategoryTable) (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation (markedTowerStatCategoryComponent slot (markedTowerStatCategoryLoop rows [])) observe=
      (rows.map (fun row => markedTowerStatValueComponent slot row.2*observe row.1)).sum := by
  rw [marked_tower_stat_category_ENTIRE_loop_component,marked_tower_source_cell_loop_ENTIRE_observation]
  simp only [markedTowerStatCategoryComponent,weightedTableObservation,List.map_nil,List.sum_nil,
    Int.zero_add,Int.one_mul,List.map_map,Function.comp_def]

/-- The source positive-count skip is exactly the COMPLETE pointed
population. This preserves the whole output key and chosen component. -/
theorem marked_tower_stat_category_ENTIRE_power_rows_pointed
    {I : Type} [DecidableEq I] (classes : FiniteListing I) (n : Nat)
    (cell : I → MarkedTowerStatCell) (output : Fin 4) (observe : MarkedTowerStatCategoryKey → Int) :
    ((numericPopulationRowListing (n+1) classes).elements.map (fun counts =>
      markedTowerStatCategoryPowerRow classes n cell counts output*
        observe (markedTowerStatCellKey classes cell (fun i => (counts.val i).val)))).sum=
      ((markedTowerStatPointedPopulationListing classes n).elements.map (fun point =>
        markedTowerStatPointedWeight classes n (fun i => (cell i).mass) (fun i => (cell i).power) point*
          ((if (cell point.val.2).category=output then 1 else 0)*
            observe (markedTowerStatCellKey classes cell (fun i => (point.val.1.val i).val))))).sum := by
  let weight := fun pair : NumericPopulationRow (n+1) classes×I =>
    markedTowerStatReducedCoefficient classes n (fun i => (cell i).mass) (fun i => (cell i).power)
      (fun i => (pair.1.val i).val) pair.2*
        ((if (cell pair.2).category=output then 1 else 0)*
          observe (markedTowerStatCellKey classes cell (fun i => (pair.1.val i).val)))
  have filtered := weighted_subtype_sum_integer
    (productListing (numericPopulationRowListing (n+1) classes) classes)
    (fun pair => 0<(pair.1.val pair.2).val) weight
  rw [weighted_product_sum_integer] at filtered
  have pointed : ((markedTowerStatPointedPopulationListing classes n).elements.map (fun point =>
      markedTowerStatPointedWeight classes n (fun i => (cell i).mass) (fun i => (cell i).power) point*
        ((if (cell point.val.2).category=output then 1 else 0)*
          observe (markedTowerStatCellKey classes cell (fun i => (point.val.1.val i).val))))).sum=
      ((numericPopulationRowListing (n+1) classes).elements.map (fun counts =>
        (classes.elements.map (fun chosen => if 0<(counts.val chosen).val then weight (counts,chosen) else 0)).sum)).sum := by
    simpa only [markedTowerStatPointedPopulationListing,marked_tower_stat_point_ENTIRE_reduced_coefficient] using filtered
  rw [pointed]
  apply congrArg List.sum
  apply List.map_congr_left
  intro counts _
  unfold markedTowerStatCategoryPowerRow
  rw [←sum_map_mul_right_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro chosen _
  by_cases positive : 0<(counts.val chosen).val
  · simp only [ite_eq_left positive,weight]
    exact Int.mul_assoc _ _ _
  · simp only [ite_eq_right positive,Int.zero_mul]

/-- ENTIRE positive-multiplicity source category mass, with every output
population and emitted-return key, equals its independent labeled cells. -/
theorem marked_tower_stat_category_ENTIRE_mass
    {I : Type} [DecidableEq I] (classes : FiniteListing I) (n : Nat)
    (cell : I → MarkedTowerStatCell) (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation (markedTowerStatCategoryComponent none
      (markedTowerStatCategoryLoop (markedTowerStatCategoryRawRows classes n cell) [])) observe=
      ((generalPiListing (finListing (n+1)) (fun _ => classes)).elements.map (fun tags =>
        ((finListing (n+1)).elements.map (fun v => ((cell (tags v)).mass : Int))).prod*
          observe (markedTowerStatCellKey classes cell
            (fun i => (colorPopulationVector (finListing (n+1)) tags i).val)))).sum := by
  rw [marked_tower_stat_category_ENTIRE_loop_observation]
  simp only [markedTowerStatCategoryRawRows,List.map_map,Function.comp_def,markedTowerStatValueComponent]
  have assigned := marked_tower_stat_point_ENTIRE_mass_assignments
    (finListing (n+1)) classes (fun i => (cell i).mass) (fun counts => observe (markedTowerStatCellKey classes cell counts))
  conv at assigned =>
    lhs
    rw [fin_listing_length]
  exact assigned

/-- ENTIRE actual source power row has its independent marked-label
cell interpretation, preserving all output populations and return shots. -/
theorem marked_tower_stat_category_ENTIRE_power
    {I : Type} [DecidableEq I] (classes : FiniteListing I) (n : Nat)
    (cell : I → MarkedTowerStatCell) (output : Fin 4) (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation (markedTowerStatCategoryComponent (some output)
      (markedTowerStatCategoryLoop (markedTowerStatCategoryRawRows classes n cell) [])) observe=
      (classes.elements.map (fun chosen =>
        ((generalPiListing (finListing n) (fun _ => classes)).elements.map (fun tags =>
          ((finListing n).elements.map (fun v => ((cell (tags v)).mass : Int))).prod*
            ((cell chosen).power : Int)*((if (cell chosen).category=output then 1 else 0)*
              observe (markedTowerStatCellKey classes cell
                (markedTowerStatRaiseCounts (fun i => (colorPopulationVector (finListing n) tags i).val) chosen))))).sum)).sum := by
  rw [marked_tower_stat_category_ENTIRE_loop_observation]
  simp only [markedTowerStatCategoryRawRows,List.map_map,Function.comp_def,markedTowerStatValueComponent]
  rw [marked_tower_stat_category_ENTIRE_power_rows_pointed]
  have assigned := marked_tower_stat_point_ENTIRE_power_assignments (finListing n) classes
    (fun i => (cell i).mass) (fun i => (cell i).power)
    (fun counts chosen => (if (cell chosen).category=output then 1 else 0)*observe (markedTowerStatCellKey classes cell counts))
  conv at assigned =>
    lhs
    rw [fin_listing_length]
  refine assigned.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro chosen _
  apply congrArg List.sum
  apply List.map_congr_left
  intro tags _
  exact (Int.mul_assoc _ _ _).symm

/-- Independent physical target subsets give the exact source edge power
factor. Every labeled subset participates, not just its cardinality. -/
theorem marked_tower_stat_category_ENTIRE_subset_power
    {V : Type} (targets : FiniteListing V) (base : Nat) :
    ((predicateCandidates targets.elements).map (fun selected =>
      (base : Int)^selectionSize targets.elements selected)).sum=(1+(base : Int))^targets.elements.length := by
  have product := source_subset_integer_product targets.nodup (fun _ => (base : Int))
  have terms := congrArg List.sum (List.map_congr_left (l:=predicateCandidates targets.elements)
    (fun selected _ => bipartite_integer_selected_power targets.elements selected (base : Int)))
  exact terms.symm.trans (product.trans (bipartite_integer_product_constant targets.elements (1+(base : Int))))

theorem marked_tower_stat_category_ENTIRE_nonempty_subset_power
    {V : Type} (targets : FiniteListing V) (base : Nat) :
    ((predicateCandidates targets.elements).map (fun selected =>
      if selectionSize targets.elements selected=0 then 0 else (base : Int)^selectionSize targets.elements selected)).sum=
      (1+(base : Int))^targets.elements.length-1 := by
  have product := nonempty_source_subset_integer_product targets.nodup (fun _ => (base : Int))
  have terms : ∀ selected : V → Prop,
      (if selectionSize targets.elements selected=0 then 0 else sourceSubsetIntegerWeight targets.elements (fun _ => (base : Int)) selected)=
      (if selectionSize targets.elements selected=0 then 0 else (base : Int)^selectionSize targets.elements selected) := by
    intro selected
    rw [sourceSubsetIntegerWeight,bipartite_integer_selected_power]
  have replace := congrArg List.sum (List.map_congr_left (l:=predicateCandidates targets.elements) (fun selected _ => terms selected))
  exact replace.symm.trans (product.trans (congrArg (fun value : Int => value-1)
    (bipartite_integer_product_constant targets.elements (1+(base : Int)))))

/-- BOTH source cell coefficients are derived simultaneously: ordinary
subset mass and the NONRETURN-degree power factor. -/
theorem marked_tower_stat_category_ENTIRE_edge_coefficients
    {V : Type} (targets : FiniteListing V) :
    ((predicateCandidates targets.elements).map (fun _ => (1 : Int))).sum=(2 : Int)^targets.elements.length ∧
    ((predicateCandidates targets.elements).map (fun selected =>
      (3 : Int)^selectionSize targets.elements selected)).sum=(4 : Int)^targets.elements.length ∧
    ((predicateCandidates targets.elements).map (fun selected =>
      if selectionSize targets.elements selected=0 then (0 : Int) else 1)).sum=((2^targets.elements.length-1 : Nat) : Int) ∧
    ((predicateCandidates targets.elements).map (fun selected =>
      if selectionSize targets.elements selected=0 then (0 : Int) else 3^selectionSize targets.elements selected)).sum=
      ((4^targets.elements.length-1 : Nat) : Int) := by
  have mass := marked_tower_stat_category_ENTIRE_subset_power targets 1
  have power := marked_tower_stat_category_ENTIRE_subset_power targets 3
  have nonemptyMass := marked_tower_stat_category_ENTIRE_nonempty_subset_power targets 1
  have nonemptyPower := marked_tower_stat_category_ENTIRE_nonempty_subset_power targets 3
  have two : 1≤2^targets.elements.length := by have positive := Nat.two_pow_pos targets.elements.length;omega
  have four : 1≤4^targets.elements.length := by have positive : 0<4^targets.elements.length := Nat.pow_pos (by decide);omega
  simp only [Int.natCast_one,Int.one_pow] at mass nonemptyMass
  refine ⟨mass,power,?_,?_⟩
  · rw [Int.natCast_sub two,Int.natCast_pow]
    exact nonemptyMass
  · rw [Int.natCast_sub four,Int.natCast_pow]
    exact nonemptyPower

/-- Actual source zero-multiplicity early return, including all four
power fields, at every target count/return-eligibility flag. -/
theorem marked_tower_stat_category_ENTIRE_zero
    (category : Nat) (targets : Nat) (eligible : Bool) :
    markedTowerStatCategoryTransitions category 0 targets eligible=[(([0,0,0,0],0),(1,fun _ => 0))] := rfl

/-- The actual source category table has its WHOLE mass interpretation
on the independently labeled cell stock at EVERY positive multiplicity. -/
theorem marked_tower_stat_category_ENTIRE_actual_mass
    (category : Nat) (n targets : Nat) (eligible : Bool) (observe : MarkedTowerStatCategoryKey → Int) :
    let cells := markedTowerStatCategoryCells category targets eligible
    let classes := finListing cells.length
    let cell := fun i : Fin cells.length => cells[i.val]'i.isLt
    weightedTableObservation (markedTowerStatCategoryComponent none
      (markedTowerStatCategoryTransitions category (n+1) targets eligible)) observe=
      ((generalPiListing (finListing (n+1)) (fun _ => classes)).elements.map (fun tags =>
        ((finListing (n+1)).elements.map (fun v => ((cell (tags v)).mass : Int))).prod*
          observe (markedTowerStatCellKey classes cell
            (fun i => (colorPopulationVector (finListing (n+1)) tags i).val)))).sum :=
  marked_tower_stat_category_ENTIRE_mass _ n _ observe

/-- The SAME actual source table has ALL four distinguished-label power
interpretations, jointly with all output populations and return edges. -/
theorem marked_tower_stat_category_ENTIRE_actual_power
    (category : Nat) (n targets : Nat) (eligible : Bool) (output : Fin 4) (observe : MarkedTowerStatCategoryKey → Int) :
    let cells := markedTowerStatCategoryCells category targets eligible
    let classes := finListing cells.length
    let cell := fun i : Fin cells.length => cells[i.val]'i.isLt
    weightedTableObservation (markedTowerStatCategoryComponent (some output)
      (markedTowerStatCategoryTransitions category (n+1) targets eligible)) observe=
      (classes.elements.map (fun chosen =>
        ((generalPiListing (finListing n) (fun _ => classes)).elements.map (fun tags =>
          ((finListing n).elements.map (fun v => ((cell (tags v)).mass : Int))).prod*
            ((cell chosen).power : Int)*((if (cell chosen).category=output then 1 else 0)*
              observe (markedTowerStatCellKey classes cell
                (markedTowerStatRaiseCounts (fun i => (colorPopulationVector (finListing n) tags i).val) chosen))))).sum)).sum :=
  marked_tower_stat_category_ENTIRE_power _ n _ output observe

/-- Source vector payloads merge at the same original key positions as
scalar zero-retaining writes. No zero mass may erase a power-row key. -/
theorem marked_tower_stat_category_ENTIRE_dictionary
    (rows : MarkedTowerStatCategoryTable) :
    let table := markedTowerStatCategoryLoop rows []
    (table.map Prod.fst).Nodup ∧ table.map Prod.fst=markedTowerSourceFirstKeys (rows.map Prod.fst) [] ∧
      ∀ key,key∈table.map Prod.fst ↔ key∈rows.map Prod.fst := by
  have projected := congrArg (List.map Prod.fst) (marked_tower_stat_category_ENTIRE_loop_component none rows [])
  have keys : (markedTowerStatCategoryLoop rows []).map Prod.fst=
      (markedTowerSourceOrderedCellLoop 1 (markedTowerStatCategoryComponent none rows) []).map Prod.fst := by
    simpa only [markedTowerStatCategoryComponent,List.map_map,Function.comp_def,List.map_nil] using projected
  refine ⟨?_,?_,?_⟩
  · rw [keys]
    exact marked_tower_source_cell_loop_ENTIRE_unique 1 _ [] List.nodup_nil
  · rw [keys,marked_tower_source_cell_loop_ENTIRE_ordered_keys]
    simp only [markedTowerStatCategoryComponent,List.map_map,Function.comp_def,List.map_nil]
  · intro key
    rw [keys,marked_tower_source_cell_loop_ENTIRE_key_support]
    simp only [markedTowerStatCategoryComponent,List.map_map,Function.comp_def,List.map_nil,List.not_mem_nil,false_or]

theorem marked_tower_stat_category_ENTIRE_key_width
    {I : Type} (classes : FiniteListing I) (cell : I → MarkedTowerStatCell) (counts : I → Nat) :
    (markedTowerStatCellKey classes cell counts).1.length=4 := by
  exact List.length_ofFn

/-- Complete actual source tuple-list key order/support at every positive
multiplicity, including mass-zero and power-zero entries. -/
theorem marked_tower_stat_category_ENTIRE_actual_dictionary
    (category n targets : Nat) (eligible : Bool) :
    let cells := markedTowerStatCategoryCells category targets eligible
    let rows := markedTowerStatCategoryRawRows (finListing cells.length) n (fun i => cells[i.val]'i.isLt)
    let table := markedTowerStatCategoryTransitions category (n+1) targets eligible
    (table.map Prod.fst).Nodup ∧ table.map Prod.fst=markedTowerSourceFirstKeys (rows.map Prod.fst) [] ∧
      ∀ key,key∈table.map Prod.fst ↔ key∈rows.map Prod.fst :=
  marked_tower_stat_category_ENTIRE_dictionary _

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev MarkedTowerStatMatrix := Fin 4 → Fin 4 → Int
abbrev MarkedTowerStatPopulationValue := Int×MarkedTowerStatMatrix
abbrev MarkedTowerStatPopulationTable := List (MarkedTowerStatCategoryKey×MarkedTowerStatPopulationValue)
abbrev MarkedTowerStatMatrixSlot := Option (Fin 4×Fin 4)
abbrev MarkedTowerStatPopulationQuery := Fin 4×Nat

noncomputable def markedTowerStatKeyAdd (first second : MarkedTowerStatCategoryKey) : MarkedTowerStatCategoryKey :=
  (List.ofFn (fun i : Fin 4 => first.1[i.val]?.getD 0+second.1[i.val]?.getD 0),first.2+second.2)

def markedTowerStatMatrixComponent (slot : MarkedTowerStatMatrixSlot) (value : MarkedTowerStatPopulationValue) : Int :=
  match slot with | none => value.1 | some pair => value.2 pair.1 pair.2

def markedTowerStatPriorSlot (category : Fin 4) (slot : MarkedTowerStatMatrixSlot) : MarkedTowerStatMatrixSlot :=
  match slot with | none => none | some pair => if pair.1=category then none else some pair

def markedTowerStatAddedSlot (category : Fin 4) (slot : MarkedTowerStatMatrixSlot) : Option (Fin 4) :=
  match slot with | none => none | some pair => if pair.1=category then some pair.2 else none

/-- Literal scalar product, full matrix scaling and current-row replacement. -/
noncomputable def markedTowerStatPopulationCombine (category : Fin 4)
    (prior : MarkedTowerStatCategoryKey×MarkedTowerStatPopulationValue)
    (added : MarkedTowerStatCategoryKey×MarkedTowerStatCategoryValue) :
    MarkedTowerStatCategoryKey×MarkedTowerStatPopulationValue :=
  (markedTowerStatKeyAdd prior.1 added.1,(prior.2.1*added.2.1,
    fun row column => if row=category then prior.2.1*added.2.2 column else added.2.1*prior.2.2 row column))

noncomputable def markedTowerStatPopulationInsert (added : MarkedTowerStatCategoryKey×MarkedTowerStatPopulationValue) :
    MarkedTowerStatPopulationTable → MarkedTowerStatPopulationTable
  | [] => [added]
  | entry::rest =>
    if entry.1=added.1 then (entry.1,(entry.2.1+added.2.1,fun row column => entry.2.2 row column+added.2.2 row column))::rest
    else entry::markedTowerStatPopulationInsert added rest

noncomputable def markedTowerStatPopulationAddLoop : MarkedTowerStatPopulationTable → MarkedTowerStatPopulationTable → MarkedTowerStatPopulationTable
  | [],prior => prior
  | row::rows,prior => markedTowerStatPopulationAddLoop rows (markedTowerStatPopulationInsert row prior)

def markedTowerStatPopulationComponent (slot : MarkedTowerStatMatrixSlot) (table : MarkedTowerStatPopulationTable) :
    FiniteWeightedTable MarkedTowerStatCategoryKey :=
  table.map (fun row => (row.1,markedTowerStatMatrixComponent slot row.2))

/-- Category queries occur INSIDE the prior-state loop in actual source order. -/
noncomputable def markedTowerStatPopulationRawStep (category : Fin 4) (multiplicity targets : Nat) (eligible : Bool)
    (prior : MarkedTowerStatPopulationTable) : MarkedTowerStatPopulationTable :=
  prior.flatMap (fun entry => (markedTowerStatCategoryTransitions category.val multiplicity targets eligible).map
    (markedTowerStatPopulationCombine category entry))

noncomputable def markedTowerStatPopulationStep (query : MarkedTowerStatPopulationQuery) (targets : Nat) (eligible : Bool)
    (prior : MarkedTowerStatPopulationTable) : MarkedTowerStatPopulationTable :=
  markedTowerStatPopulationAddLoop (markedTowerStatPopulationRawStep query.1 query.2 targets eligible prior) []

noncomputable def markedTowerStatPopulationLoop (targets : Nat) (eligible : Bool) :
    List MarkedTowerStatPopulationQuery → MarkedTowerStatPopulationTable → MarkedTowerStatPopulationTable
  | [],prior => prior
  | query::queries,prior => markedTowerStatPopulationLoop targets eligible queries
      (markedTowerStatPopulationStep query targets eligible prior)

def markedTowerStatPopulationInitial : MarkedTowerStatPopulationTable := [(([0,0,0,0],0),(1,fun _ _ => 0))]

def markedTowerStatPopulationQueries (counts : Fin 4 → Nat) : List MarkedTowerStatPopulationQuery :=
  (finListing 4).elements.map (fun category => (category,counts category))

noncomputable def markedTowerStatPopulationTransitions (counts : Fin 4 → Nat) (targets : Nat) (eligible : Bool) :
    MarkedTowerStatPopulationTable :=
  markedTowerStatPopulationLoop targets eligible (markedTowerStatPopulationQueries counts) markedTowerStatPopulationInitial

theorem marked_tower_stat_population_ENTIRE_component_combine
    (category : Fin 4) (slot : MarkedTowerStatMatrixSlot)
    (prior : MarkedTowerStatCategoryKey×MarkedTowerStatPopulationValue)
    (added : MarkedTowerStatCategoryKey×MarkedTowerStatCategoryValue) :
    markedTowerStatMatrixComponent slot (markedTowerStatPopulationCombine category prior added).2=
      markedTowerStatMatrixComponent (markedTowerStatPriorSlot category slot) prior.2*
        markedTowerStatValueComponent (markedTowerStatAddedSlot category slot) added.2 := by
  cases slot with
  | none => rfl
  | some pair =>
    rcases pair with ⟨row,column⟩
    by_cases same : row=category
    · simp only [markedTowerStatPopulationCombine,markedTowerStatMatrixComponent,markedTowerStatPriorSlot,
        markedTowerStatAddedSlot,ite_eq_left same,markedTowerStatValueComponent]
    · simp only [markedTowerStatPopulationCombine,markedTowerStatMatrixComponent,markedTowerStatPriorSlot,
        markedTowerStatAddedSlot,ite_eq_right same,markedTowerStatValueComponent]
      exact Int.mul_comm _ _

theorem marked_tower_stat_population_ENTIRE_insert_component
    (slot : MarkedTowerStatMatrixSlot) (added : MarkedTowerStatCategoryKey×MarkedTowerStatPopulationValue)
    (prior : MarkedTowerStatPopulationTable) :
    markedTowerStatPopulationComponent slot (markedTowerStatPopulationInsert added prior)=
      weightedTableInsert (added.1,markedTowerStatMatrixComponent slot added.2) (markedTowerStatPopulationComponent slot prior) := by
  induction prior with
  | nil => rfl
  | cons entry entries ih =>
    by_cases same : entry.1=added.1
    · simp only [markedTowerStatPopulationInsert,ite_eq_left same,markedTowerStatPopulationComponent,List.map_cons,weightedTableInsert]
      cases slot <;> rfl
    · simp only [markedTowerStatPopulationInsert,ite_eq_right same,markedTowerStatPopulationComponent,List.map_cons,weightedTableInsert]
      exact congrArg (List.cons (entry.1,markedTowerStatMatrixComponent slot entry.2)) ih

theorem marked_tower_stat_population_ENTIRE_add_loop_component
    (slot : MarkedTowerStatMatrixSlot) (rows prior : MarkedTowerStatPopulationTable) :
    markedTowerStatPopulationComponent slot (markedTowerStatPopulationAddLoop rows prior)=
      markedTowerSourceOrderedCellLoop 1 (markedTowerStatPopulationComponent slot rows) (markedTowerStatPopulationComponent slot prior) := by
  induction rows generalizing prior with
  | nil => rfl
  | cons row rows ih =>
    rw [markedTowerStatPopulationAddLoop,ih,marked_tower_stat_population_ENTIRE_insert_component]
    simp only [markedTowerStatPopulationComponent,List.map_cons,markedTowerSourceOrderedCellLoop,Int.one_mul]

theorem marked_tower_stat_population_ENTIRE_add_loop_observation
    (slot : MarkedTowerStatMatrixSlot) (rows : MarkedTowerStatPopulationTable) (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation (markedTowerStatPopulationComponent slot (markedTowerStatPopulationAddLoop rows [])) observe=
      (rows.map (fun row => markedTowerStatMatrixComponent slot row.2*observe row.1)).sum := by
  rw [marked_tower_stat_population_ENTIRE_add_loop_component,marked_tower_source_cell_loop_ENTIRE_observation]
  simp only [markedTowerStatPopulationComponent,weightedTableObservation,List.map_nil,List.sum_nil,
    Int.zero_add,Int.one_mul,List.map_map,Function.comp_def]

noncomputable def markedTowerStatConvolution
    (first second : FiniteWeightedTable MarkedTowerStatCategoryKey) : FiniteWeightedTable MarkedTowerStatCategoryKey :=
  weightedTableBind first (fun key => weightedTablePushforward (markedTowerStatKeyAdd key) second)

theorem marked_tower_stat_population_ENTIRE_convolution_observation
    (first second : FiniteWeightedTable MarkedTowerStatCategoryKey) (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation (markedTowerStatConvolution first second) observe=
      weightedTableObservation first (fun key => weightedTableObservation second (fun other => observe (markedTowerStatKeyAdd key other))) := by
  unfold markedTowerStatConvolution
  rw [weighted_table_bind_observation]
  simp only [weighted_table_pushforward_observation]

/-- ENTIRE one-category source step, with the actual row replacement,
is its complete independent category-cell convolution in every component. -/
theorem marked_tower_stat_population_ENTIRE_step_observation
    (query : MarkedTowerStatPopulationQuery) (targets : Nat) (eligible : Bool)
    (prior : MarkedTowerStatPopulationTable) (slot : MarkedTowerStatMatrixSlot) (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation (markedTowerStatPopulationComponent slot (markedTowerStatPopulationStep query targets eligible prior)) observe=
      weightedTableObservation (markedTowerStatConvolution
        (markedTowerStatPopulationComponent (markedTowerStatPriorSlot query.1 slot) prior)
        (markedTowerStatCategoryComponent (markedTowerStatAddedSlot query.1 slot)
          (markedTowerStatCategoryTransitions query.1.val query.2 targets eligible))) observe := by
  rw [markedTowerStatPopulationStep,marked_tower_stat_population_ENTIRE_add_loop_observation,
    marked_tower_stat_population_ENTIRE_convolution_observation]
  induction prior with
  | nil => rfl
  | cons entry entries ih =>
    simp only [markedTowerStatPopulationRawStep,List.flatMap_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def]
    change _+_=markedTowerStatMatrixComponent (markedTowerStatPriorSlot query.1 slot) entry.2*
      weightedTableObservation _ (fun key => observe (markedTowerStatKeyAdd entry.1 key))+_
    rw [show ((entries.flatMap (fun prior => (markedTowerStatCategoryTransitions query.1.val query.2 targets eligible).map
      (markedTowerStatPopulationCombine query.1 prior))).map
      (fun row => markedTowerStatMatrixComponent slot row.2*observe row.1)).sum=_ from ih]
    apply congrArg (fun value : Int => value+_)
    simp only [marked_tower_stat_population_ENTIRE_component_combine,Int.mul_assoc]
    simp only [markedTowerStatCategoryComponent,weightedTableObservation,List.map_map,Function.comp_def]
    exact sum_map_mul_left_integer _ _ _

/-- Independent category products, with one distinguished row for a
matrix component. This raw product never coalesces intermediate keys. -/
noncomputable def markedTowerStatPopulationReferenceLoop (targets : Nat) (eligible : Bool) (slot : MarkedTowerStatMatrixSlot) :
    List MarkedTowerStatPopulationQuery → FiniteWeightedTable MarkedTowerStatCategoryKey → FiniteWeightedTable MarkedTowerStatCategoryKey
  | [],prior => prior
  | query::queries,prior => markedTowerStatPopulationReferenceLoop targets eligible slot queries
      (markedTowerStatConvolution prior (markedTowerStatCategoryComponent (markedTowerStatAddedSlot query.1 slot)
        (markedTowerStatCategoryTransitions query.1.val query.2 targets eligible)))

noncomputable def markedTowerStatPopulationReference (targets : Nat) (eligible : Bool)
    (queries : List MarkedTowerStatPopulationQuery) (slot : MarkedTowerStatMatrixSlot) : FiniteWeightedTable MarkedTowerStatCategoryKey :=
  markedTowerStatPopulationReferenceLoop targets eligible slot queries [(([0,0,0,0],0),1)]

end ReducibleFlow.Formal
