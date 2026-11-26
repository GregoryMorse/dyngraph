module
public import TowerOriginalIndependentPhysicalGraft
import all Init.Data.Int.Bitwise.Basic
import all Init.Data.Repr
public import DoubledTrees
public import TowerOriginalRawWholeSourceCallerPart03
import all TowerOriginalRawWholeSourceCallerPart03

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

-- FR622: exact reachable-budget source-W state refinement, unguarded actual W, signed R-child physical/source census and cache laws.

set_option autoImplicit false

-- FR623: actual source root/public execution, derived positive R orders, scheduled J! assertions, complete original graph census and full helper-bearing cache contracts.

set_option autoImplicit false

-- FR624: actual W/root divmod assertion loops, zero-label M-state retention, inherited-fuel source budgets and entire checked miss-body correspondence.

set_option autoImplicit false

-- FR625: BOTH complete refined named-graph permutation fibers, genuine distinct-order multiplicity and actual source M whole-coefficient division with full q/free data.

set_option autoImplicit false

-- FR627: actual complete ordered M emission, derived physical row image/target inventory, every raw graph fiber and exact whole-source assertion/state correspondence.

set_option autoImplicit false

-- FR628: positive original named-M stock, exact native/source dictionary, independent ordered-M LRU and complete inherited caller/foreign-state contracts.

set_option autoImplicit false


/-! FR629: actual scalar ordered R source, signed boundary and strict joint ordered caller. -/

set_option autoImplicit false


/-! FR630: literal unrefined class kernels, local caches and original physical transition. -/

set_option autoImplicit false


/-! FR631: plain source helper interleaving, full transition dictionary and parametric record operator. -/

set_option autoImplicit false


/-! FR632: literal plain recursive value, every raw output word and source/native cache coordinates. -/

set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false

-- FR642: original raw successor statistics and literal ordered StateAdd branch.

set_option autoImplicit false

-- FR643: complete original fresh-allocated numeric statistical stage and strict physical layer routing.

set_option autoImplicit false

-- FR644: original root-only statistical branch, both-phase physical fiber census and literal startup.

set_option autoImplicit false

-- FR645: unrestricted nine-input statistical stage and original equal-signature physical-family aggregation.

set_option autoImplicit false

-- FR646: literal first/no-prev/candidate schedule and whole original key/focus/record family aggregation.

set_option autoImplicit false

-- FR647: genuine key-only both-phase original physical-family execution and complete unfed signed-zero pruning.

set_option autoImplicit false

-- FR648: entire native record loop over actual indexed arrays and original all-selection physical stocks.

set_option autoImplicit false

-- FR649: complete aggregated physical-family and actual dictionary-snapshot outgoing execution, with original integer terminal guard and signed all9-zero safety.

set_option autoImplicit false

-- FR650: complete independent physical-stock moments, omitted signed fibers, actual outgoing invariant preservation on good edge columns, and literal startup array.

set_option autoImplicit false

-- FR651: actual edge-history guards/root/children, independent finite history stocks, complete all-placed physical moments, and deterministic source-only array/cache execution.

set_option autoImplicit false

-- FR652: complete original terminal escape moments, actual previous/older physical pools, literal zero-retaining result writes and canonical actual-history-row caller.

set_option autoImplicit false

-- FR653: original physical terminal iff final placed index; literal interleaved source result/array/cache execution and whole independent history/escape census.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Every earlier visited layer leaves the literal result dictionary
unchanged, rather than only giving zero scalar contribution. -/
theorem marked_tower_stat_result_ENTIRE_earlier_fold_no_writes
    {C F : Type} [DecidableEq C] [DecidableEq F] {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F}
    (indices : List (Fin (cones.elements.length+frees.elements.length+1)))
    (earlier : ∀ index∈indices,index.val≠cones.elements.length+frees.elements.length)
    (state : MarkedTowerStatHistoryForwardState cones frees focus ret) (prior : MarkedTowerStatResultTable) :
    markedTowerStatHistoryResultFold indices state prior=(markedTowerStatHistoryForwardFold indices state,prior) := by
  induction indices generalizing state prior with
  | nil => rfl
  | cons index indices ih =>
    dsimp only [markedTowerStatHistoryResultFold]
    rw [marked_tower_stat_result_ENTIRE_before_last_no_writes state index (earlier index List.mem_cons_self) prior]
    exact ih (fun j member => earlier j (List.mem_cons_of_mem _ member)) _ prior

noncomputable def markedTowerStatHistorySourceResultWhole
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (first : plan.depth=0) :
    MarkedTowerStatHistoryForwardState cones frees plan.focus plan.ret×MarkedTowerStatResultTable :=
  markedTowerStatHistoryResultFold (finListing (cones.elements.length+frees.elements.length+1)).elements
    (markedTowerStatHistoryForwardRoot cones frees plan first) []

/-- Load-bearing ALL-PLACED result identity. The ACTUAL source loop
emits only at its last index; its final outgoing step leaves the source
array/cache unchanged. Hence the literal accumulated result equals
emission from the actual final dictionary, with key order/zero retention.
This equality is DERIVED from source control and original physical
placement, not assumed as a final-array postpass. -/
theorem marked_tower_stat_result_ENTIRE_whole_actual_last_dictionary
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (first : plan.depth=0) :
    (markedTowerStatHistorySourceResultWhole cones frees plan first).1=markedTowerStatHistoryForwardWhole cones frees plan first ∧
    (markedTowerStatHistorySourceResultWhole cones frees plan first).2=
      markedTowerStatTerminalResultEntryLoop cones
        ((markedTowerStatHistoryForwardWhole cones frees plan first).layers (Fin.last (cones.elements.length+frees.elements.length))) [] := by
  have arrays := marked_tower_stat_result_ENTIRE_fold_array_projection
    (finListing (cones.elements.length+frees.elements.length+1)).elements (markedTowerStatHistoryForwardRoot cones frees plan first) []
  refine ⟨arrays,?_⟩
  let root := markedTowerStatHistoryForwardRoot cones frees plan first
  let earlier := (finListing (cones.elements.length+frees.elements.length)).elements.map Fin.castSucc
  let last := Fin.last (cones.elements.length+frees.elements.length)
  let before := markedTowerStatHistoryForwardFold earlier root
  have earlierIndices : ∀ index∈earlier,index.val≠cones.elements.length+frees.elements.length := by
    intro index member
    obtain ⟨j,_,same⟩ := List.mem_map.mp member
    subst index
    have bound := j.isLt
    change j.val≠_
    omega
  have earlierRun := marked_tower_stat_result_ENTIRE_earlier_fold_no_writes earlier earlierIndices root []
  have whole : markedTowerStatHistorySourceResultWhole cones frees plan first=
      (before.advance last,markedTowerStatTerminalResultEntryLoop cones (before.layers last) []) := by
    unfold markedTowerStatHistorySourceResultWhole
    change markedTowerStatHistoryResultFold (List.finRange ((cones.elements.length+frees.elements.length)+1)) root []=_
    rw [List.finRange_succ_last,marked_tower_stat_result_ENTIRE_fold_append]
    change markedTowerStatHistoryResultFold [last] (markedTowerStatHistoryResultFold earlier root []).1
      (markedTowerStatHistoryResultFold earlier root []).2=_
    rw [earlierRun]
    rfl
  have outgoing : markedTowerStatHistoryForwardWhole cones frees plan first=before.advance last := by
    unfold markedTowerStatHistoryForwardWhole
    change markedTowerStatHistoryForwardFold (List.finRange ((cones.elements.length+frees.elements.length)+1)) root=_
    rw [List.finRange_succ_last,marked_tower_stat_result_ENTIRE_outgoing_fold_append]
    rfl
  rw [whole,outgoing,(marked_tower_stat_result_ENTIRE_last_advance_unchanged before).1]


/-- COMPLETE source-only all-state execution: actual arrays, helper
context AND zero-retaining result dictionary. Each next constructor
executes the literal INTERLEAVED current dictionary pass, with no
physical stock, moment invariant or counting callback as input. -/
inductive MarkedTowerStatJointSourceRun {C : Type} [DecidableEq C]
    (capacity : Nat) (cones : FiniteListing C) (focus : C → Option C) :
    List (Fin capacity) → MarkedTowerStatLayerArray capacity → MarkedTowerStatHelperContext → MarkedTowerStatResultTable →
      MarkedTowerStatLayerArray capacity → MarkedTowerStatHelperContext → MarkedTowerStatResultTable → Prop
  | nil (layers : MarkedTowerStatLayerArray capacity) (cache : MarkedTowerStatHelperContext) (result : MarkedTowerStatResultTable) :
      MarkedTowerStatJointSourceRun capacity cones focus [] layers cache result layers cache result
  | next {indices : List (Fin capacity)} {layers afterLayers : MarkedTowerStatLayerArray capacity}
      {cache afterCache : MarkedTowerStatHelperContext} {prior afterResult : MarkedTowerStatResultTable}
      (index : Fin capacity)
      (inside : ∀ entry∈layers index,∀ record∈markedTowerStatNativeRecords cones focus entry.1,
        index.val+markedTowerStatKeyIncrement cones record<capacity)
      (remaining : MarkedTowerStatJointSourceRun capacity cones focus indices
        (markedTowerStatSourceJointEntryLoop cones focus index.val (layers index) inside layers cache prior).1.1
        (markedTowerStatSourceJointEntryLoop cones focus index.val (layers index) inside layers cache prior).1.2
        (markedTowerStatSourceJointEntryLoop cones focus index.val (layers index) inside layers cache prior).2 afterLayers afterCache afterResult) :
      MarkedTowerStatJointSourceRun capacity cones focus (index::indices) layers cache prior afterLayers afterCache afterResult

/-- The history/result fold inhabits the ACTUAL interleaved source
relation at every iteration; projections are joined by proved identities. -/
theorem marked_tower_stat_result_ENTIRE_fold_actual_joint_source
    {C F : Type} [DecidableEq C] [DecidableEq F] {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F}
    (indices : List (Fin (cones.elements.length+frees.elements.length+1)))
    (state : MarkedTowerStatHistoryForwardState cones frees focus ret) (prior : MarkedTowerStatResultTable) :
    MarkedTowerStatJointSourceRun (cones.elements.length+frees.elements.length+1) cones focus indices state.layers state.cache prior
      (markedTowerStatHistoryResultFold indices state prior).1.layers (markedTowerStatHistoryResultFold indices state prior).1.cache
      (markedTowerStatHistoryResultFold indices state prior).2 := by
  induction indices generalizing state prior with
  | nil => exact .nil _ _ _
  | cons index indices ih =>
    have tailRun := ih (state.advance index) (markedTowerStatTerminalResultEntryLoop cones (state.layers index) prior)
    obtain ⟨inside,layersSame,cacheSame,_⟩ := marked_tower_stat_history_ENTIRE_advance_actual_source state index
    rw [layersSame,cacheSame] at tailRun
    refine .next index inside ?_
    rw [marked_tower_stat_result_ENTIRE_joint_entry_projections]
    exact tailRun

/-- Actual complete source execution is deterministic for ALL THREE
observable outputs: the whole array, the helper history and the literal
ordered result dictionary, including retained zero triples. -/
theorem marked_tower_stat_result_ENTIRE_joint_source_deterministic
    {C : Type} [DecidableEq C] {capacity : Nat} {cones : FiniteListing C} {focus : C → Option C}
    {indices : List (Fin capacity)} {layers firstLayers secondLayers : MarkedTowerStatLayerArray capacity}
    {cache firstCache secondCache : MarkedTowerStatHelperContext} {prior firstResult secondResult : MarkedTowerStatResultTable}
    (first : MarkedTowerStatJointSourceRun capacity cones focus indices layers cache prior firstLayers firstCache firstResult)
    (second : MarkedTowerStatJointSourceRun capacity cones focus indices layers cache prior secondLayers secondCache secondResult) :
    firstLayers=secondLayers ∧ firstCache=secondCache ∧ firstResult=secondResult := by
  induction first generalizing secondLayers secondCache secondResult with
  | nil => cases second;exact ⟨rfl,rfl,rfl⟩
  | next index inside remaining ih =>
    cases second with
    | next _ _ remainingOther => exact ih remainingOther

theorem marked_tower_stat_result_ENTIRE_whole_actual_joint_source
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (first : plan.depth=0) :
    MarkedTowerStatJointSourceRun (cones.elements.length+frees.elements.length+1) cones plan.focus
      (finListing (cones.elements.length+frees.elements.length+1)).elements
      (markedTowerStatSourceStartupArray cones frees plan.ret) markedTowerStatHelperAllCold []
      (markedTowerStatHistorySourceResultWhole cones frees plan first).1.layers (markedTowerStatHistorySourceResultWhole cones frees plan first).1.cache
      (markedTowerStatHistorySourceResultWhole cones frees plan first).2 :=
  marked_tower_stat_result_ENTIRE_fold_actual_joint_source _ (markedTowerStatHistoryForwardRoot cones frees plan first) []

/-- END-TO-END genuine ALL-PLACED SOURCE result/cache interface:
EVERY actual interleaved source execution from literal cold startup
has the protected exact array/cache and exactly the literal terminal
result dictionary of the FINAL actual placed layer. There are no
unproved postpass, helper-correctness or native-population callbacks.
The independent original whole graph/history count bridge remains open. -/
theorem marked_tower_stat_result_ENTIRE_source_whole_final_dictionary
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (first : plan.depth=0)
    (layers : MarkedTowerStatLayerArray (cones.elements.length+frees.elements.length+1)) (cache : MarkedTowerStatHelperContext)
    (result : MarkedTowerStatResultTable)
    (execution : MarkedTowerStatJointSourceRun (cones.elements.length+frees.elements.length+1) cones plan.focus
      (finListing (cones.elements.length+frees.elements.length+1)).elements
      (markedTowerStatSourceStartupArray cones frees plan.ret) markedTowerStatHelperAllCold [] layers cache result) :
    layers=(markedTowerStatHistoryForwardWhole cones frees plan first).layers ∧
    cache=(markedTowerStatHistoryForwardWhole cones frees plan first).cache ∧
    result=markedTowerStatTerminalResultEntryLoop cones
      ((markedTowerStatHistoryForwardWhole cones frees plan first).layers (Fin.last (cones.elements.length+frees.elements.length))) [] := by
  have unique := marked_tower_stat_result_ENTIRE_joint_source_deterministic execution
    (marked_tower_stat_result_ENTIRE_whole_actual_joint_source cones frees plan first)
  have actual := marked_tower_stat_result_ENTIRE_whole_actual_last_dictionary cones frees plan first
  rw [actual.1,actual.2] at unique
  exact unique


/-- Exact full-domain terminal escape census of an independent named
physical edge-history stock. All original F-escape choices and both
pointed shot-class statistics are retained, with full literal output key. -/
noncomputable def MarkedTowerStatOriginalHistoryStock.terminalCensus
    {C F : Type} {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F} {placed : Nat}
    (stock : MarkedTowerStatOriginalHistoryStock cones frees focus ret placed)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatResultKey → Int) : Int :=
  (stock.listing.elements.map (fun h => ((layerTrackedEscapeListing frees (stock.data h).value).elements.map (fun escape =>
    stock.weights h*markedTowerStatOriginalEscapeComponent frees (stock.data h).plan.ret (stock.data h).value slot escape*
      observe (markedTowerStatTerminalResultKey (stock.keys h)))).sum)).sum

theorem marked_tower_stat_result_ENTIRE_terminal_zero_input
    (key : MarkedTowerStatStateKey) (slot : MarkedTowerStatResultSlot) :
    markedTowerStatResultComponent slot (markedTowerStatTerminalResultValue key markedTowerStatStateZero)=0 := by
  have empty := marked_tower_stat_terminal_ENTIRE_value_input_sum key [] slot
  simpa only [markedTowerStatAggregateInputSum,List.map_nil,List.sum_nil] using empty

/-- ENTIRE final dictionary terminal emission equals the WHOLE
independent physical history/escape stock, including every omitted
ALL9-zero key fiber. Neither live-key support nor row payload equality
is supplied as a mathematical correctness callback. -/
theorem marked_tower_stat_result_ENTIRE_final_dictionary_complete_escape_census
    {C F : Type} [DecidableEq C] [DecidableEq F] {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F}
    (state : MarkedTowerStatHistoryForwardState cones frees focus ret) (prior : MarkedTowerStatResultTable)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatResultKey → Int) :
    markedTowerStatResultObservation slot
      (markedTowerStatTerminalResultEntryLoop cones (state.layers (Fin.last (cones.elements.length+frees.elements.length))) prior) observe=
      markedTowerStatResultObservation slot prior observe+
        (state.stocks (Fin.last (cones.elements.length+frees.elements.length))).terminalCensus slot observe := by
  let last := Fin.last (cones.elements.length+frees.elements.length)
  let stock := state.stocks last
  let future := fun h : stock.Index => ((layerTrackedEscapeListing frees (stock.data h).value).elements.map (fun escape =>
    stock.weights h*markedTowerStatOriginalEscapeComponent frees (stock.data h).plan.ret (stock.data h).value slot escape*
      observe (markedTowerStatTerminalResultKey (stock.keys h)))).sum
  have omitted : ∀ wanted,wanted∉(state.layers last).map Prod.fst →
      ((markedTowerStatPhysicalKeyFiber stock.listing stock.keys wanted).elements.map (fun h => future h.val)).sum=0 := by
    intro wanted absent
    let family := markedTowerStatPhysicalKeyFiber stock.listing stock.keys wanted
    by_cases supported : Nonempty {h : stock.Index // stock.keys h=wanted}
    · let witness := Classical.choice supported
      have done : markedTowerStatKeyTerminal cones wanted=true := by
        have physical := (marked_tower_stat_result_ENTIRE_original_terminal_cardinality cones frees
          (stock.data witness.val).plan (stock.data witness.val).value).mpr (stock.located witness.val)
        rw [show markedTowerStatPhysicalStateKey cones frees (stock.data witness.val).plan (stock.data witness.val).value=wanted from witness.property] at physical
        exact physical
      have zero : markedTowerStatAggregateInputSum (family.elements.map (fun h => stock.inputs h.val))=markedTowerStatStateZero :=
        marked_tower_stat_moments_ENTIRE_omitted_fiber_zero stock.listing stock.keys stock.inputs (state.layers last)
          (state.moments last) wanted absent
      have physical := marked_tower_stat_terminal_ENTIRE_original_family_result_write family cones frees focus ret
        (fun h => stock.data h.val) (fun h => stock.weights h.val) wanted (fun h => h.property) done [] slot observe
      rw [marked_tower_stat_terminal_ENTIRE_result_add_observation,Int.one_mul] at physical
      change markedTowerStatResultObservation slot [] observe+
        markedTowerStatResultComponent slot (markedTowerStatTerminalResultValue wanted
          (markedTowerStatAggregateInputSum (family.elements.map (fun h => stock.inputs h.val))))*
          observe (markedTowerStatTerminalResultKey wanted)=_ at physical
      rw [zero,marked_tower_stat_result_ENTIRE_terminal_zero_input,Int.zero_mul] at physical
      simp only [markedTowerStatResultObservation,List.map_nil,List.sum_nil,Int.zero_add] at physical
      refine Eq.trans ?_ physical.symm
      apply congrArg List.sum
      apply List.map_congr_left
      intro h _
      dsimp only [future]
      rw [h.property]
    · have empty : family.elements=[] := List.eq_nil_iff_forall_not_mem.mpr (fun h _ => supported ⟨h⟩)
      change (family.elements.map (fun h => future h.val)).sum=0
      rw [empty]
      rfl
  have partition := marked_tower_stat_moments_ENTIRE_complete_stock_partition stock.listing stock.keys
    (state.layers last) (state.valid last).1 future omitted
  rw [marked_tower_stat_terminal_ENTIRE_result_entry_loop_observation]
  apply congrArg (fun n : Int => markedTowerStatResultObservation slot prior observe+n)
  refine Eq.trans ?_ partition
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry member
  have done := (marked_tower_stat_result_ENTIRE_actual_row_terminal_last state last entry member).mpr rfl
  rw [ite_eq_left done]
  have physical := marked_tower_stat_terminal_ENTIRE_actual_history_row_result state last entry member done [] slot observe
  rw [marked_tower_stat_terminal_ENTIRE_result_add_observation,Int.one_mul] at physical
  simp only [markedTowerStatResultObservation,List.map_nil,List.sum_nil,Int.zero_add] at physical
  refine physical.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  dsimp only [future]
  rw [h.property]

/-- Whole literal source result from cold startup equals the ENTIRE
independently constructed final physical-history/escape census, for
ALL THREE statistics under ANY full output-key observation. No finite
prefix, supplied helper model or grammar premise replaces the count. -/
theorem marked_tower_stat_result_ENTIRE_whole_original_history_escape_census
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (first : plan.depth=0)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatResultKey → Int) :
    markedTowerStatResultObservation slot (markedTowerStatHistorySourceResultWhole cones frees plan first).2 observe=
      ((markedTowerStatHistoryForwardWhole cones frees plan first).stocks (Fin.last (cones.elements.length+frees.elements.length))).terminalCensus slot observe := by
  rw [(marked_tower_stat_result_ENTIRE_whole_actual_last_dictionary cones frees plan first).2,
    marked_tower_stat_result_ENTIRE_final_dictionary_complete_escape_census]
  simp only [markedTowerStatResultObservation,List.map_nil,List.sum_nil,Int.zero_add]

/-- END-TO-END every actual complete source execution has the exact
helper history and the whole physical-edge-history/escape triple census.
Original whole graph/history inverse/count and outer tree/LRU/mode/
PROGRAM/release joins remain mandatory separate obligations. -/
theorem marked_tower_stat_result_ENTIRE_actual_source_complete_history_census
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (first : plan.depth=0)
    (layers : MarkedTowerStatLayerArray (cones.elements.length+frees.elements.length+1)) (cache : MarkedTowerStatHelperContext)
    (result : MarkedTowerStatResultTable)
    (execution : MarkedTowerStatJointSourceRun (cones.elements.length+frees.elements.length+1) cones plan.focus
      (finListing (cones.elements.length+frees.elements.length+1)).elements
      (markedTowerStatSourceStartupArray cones frees plan.ret) markedTowerStatHelperAllCold [] layers cache result) :
    layers=(markedTowerStatHistoryForwardWhole cones frees plan first).layers ∧
    cache=(markedTowerStatHistoryForwardWhole cones frees plan first).cache ∧
    ∀ slot observe,markedTowerStatResultObservation slot result observe=
      ((markedTowerStatHistoryForwardWhole cones frees plan first).stocks (Fin.last (cones.elements.length+frees.elements.length))).terminalCensus slot observe := by
  have exactRun := marked_tower_stat_result_ENTIRE_source_whole_final_dictionary cones frees plan first layers cache result execution
  refine ⟨exactRun.1,exactRun.2.1,?_⟩
  intro slot observe
  rw [exactRun.2.2,marked_tower_stat_result_ENTIRE_final_dictionary_complete_escape_census]
  simp only [markedTowerStatResultObservation,List.map_nil,List.sum_nil,Int.zero_add]

end ReducibleFlow.Formal

-- FR654: original complete-future conservation and full fixed-focus graph/escape census.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- A weighted census of the original complete edge-column futures.
The observer sees the actual completed graph history, not source rows. -/
noncomputable def markedTowerStatOriginalFutureLayerCensus
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (layers : Nat)
    (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan)
    (weight : LayerCompletedHistory C F → Int) : Int :=
  ((layerFuturePathListing cones frees plan layers).elements.map (fun path =>
    weight (layerFutureCompleteHistory layers plan history path))).sum

noncomputable def markedTowerStatOriginalFutureBoundCensus
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (bound : Nat)
    (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan)
    (weight : LayerCompletedHistory C F → Int) : Int :=
  IntPrefixSum (bound+1) (fun layers => markedTowerStatOriginalFutureLayerCensus cones frees layers plan history weight)

noncomputable def markedTowerStatOriginalFutureCensus
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan)
    (weight : LayerCompletedHistory C F → Int) : Int :=
  markedTowerStatOriginalFutureBoundCensus cones frees
    (layerPlacementRemaining (sumListing cones frees) plan.position) plan history weight

noncomputable def markedTowerStatOriginalHistoryTerminalWeight
    {C F : Type} (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan)
    (weight : LayerCompletedHistory C F → Int) : Int :=
  if complete : ∀ node,0<plan.position node then weight ⟨plan,history,complete⟩ else 0

theorem marked_tower_stat_future_ENTIRE_zero
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan)
    (weight : LayerCompletedHistory C F → Int) :
    markedTowerStatOriginalFutureLayerCensus cones frees 0 plan history weight=
      markedTowerStatOriginalHistoryTerminalWeight plan history weight := by
  let tokens : FiniteListing PUnit := ⟨[PUnit.unit], by simp, by intro token; cases token; simp⟩
  change ((subtypeListing tokens (fun _ : PUnit => ∀ node,0<plan.position node)).elements.map
    (fun path => weight ⟨plan,history,path.property⟩)).sum=_
  by_cases complete : ∀ node,0<plan.position node
  · have summed := weighted_subtype_sum_integer tokens (fun _ : PUnit => ∀ node,0<plan.position node)
      (fun _ : PUnit => weight ⟨plan,history,complete⟩)
    change ((subtypeListing tokens (fun _ : PUnit => ∀ node,0<plan.position node)).elements.map
      (fun path => weight ⟨plan,history,path.property⟩)).sum=_ at summed
    exact summed.trans (by simp only [tokens,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      ite_eq_left complete,Int.add_zero,markedTowerStatOriginalHistoryTerminalWeight,dite_eq_left complete])
  · have empty : (subtypeListing tokens (fun _ : PUnit => ∀ node,0<plan.position node)).elements=[] :=
      List.eq_nil_iff_forall_not_mem.mpr (fun path _ => complete path.property)
    rw [empty]
    simp only [List.map_nil,List.sum_nil,markedTowerStatOriginalHistoryTerminalWeight,dite_eq_right complete]

theorem marked_tower_stat_future_ENTIRE_successor
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (layers : Nat)
    (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan)
    (weight : LayerCompletedHistory C F → Int) :
    markedTowerStatOriginalFutureLayerCensus cones frees (layers+1) plan history weight=
      ((layerNextSelectionListing cones frees plan).elements.map (fun selected =>
        ((layerGoodConfigurationListing (layerNextTargetListing cones frees selected.val)
          frees (LayerNextProfiles plan selected.val)).elements.map (fun config =>
            markedTowerStatOriginalFutureLayerCensus cones frees layers (layerSelectionSuccessor plan selected)
              (layerExtendPrefixHistory plan selected history config) weight)).sum)).sum := by
  unfold markedTowerStatOriginalFutureLayerCensus
  change ((sigmaListing (layerNextSelectionListing cones frees plan) (fun selected =>
    productListing (layerGoodConfigurationListing (layerNextTargetListing cones frees selected.val)
      frees (LayerNextProfiles plan selected.val))
      (layerFuturePathListing cones frees (layerSelectionSuccessor plan selected) layers))).elements.map
        (fun path => weight (layerFutureCompleteHistory (layers+1) plan history ⟨path.fst,path.snd⟩))).sum=_
  rw [weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [weighted_product_sum_integer]
  rfl

theorem marked_tower_stat_future_ENTIRE_above_bound
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (layers : Nat)
    (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan)
    (weight : LayerCompletedHistory C F → Int)
    (beyond : layerPlacementRemaining (sumListing cones frees) plan.position<layers) :
    markedTowerStatOriginalFutureLayerCensus cones frees layers plan history weight=0 := by
  unfold markedTowerStatOriginalFutureLayerCensus
  rw [layer_future_path_listing_above_bound cones frees layers plan beyond]
  rfl

theorem marked_tower_stat_future_ENTIRE_sufficient_cap
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (bound : Nat)
    (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan)
    (weight : LayerCompletedHistory C F → Int)
    (enough : layerPlacementRemaining (sumListing cones frees) plan.position≤bound) :
    markedTowerStatOriginalFutureBoundCensus cones frees bound plan history weight=
      markedTowerStatOriginalFutureCensus cones frees plan history weight := by
  apply int_prefix_sum_truncate _ _ _ (by omega)
  intro layers lower _
  exact marked_tower_stat_future_ENTIRE_above_bound cones frees layers plan history weight (by omega)

theorem marked_tower_stat_future_ENTIRE_bound_successor
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (bound : Nat)
    (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan)
    (weight : LayerCompletedHistory C F → Int) :
    markedTowerStatOriginalFutureBoundCensus cones frees (bound+1) plan history weight=
      markedTowerStatOriginalHistoryTerminalWeight plan history weight+
      ((layerNextSelectionListing cones frees plan).elements.map (fun selected =>
        ((layerGoodConfigurationListing (layerNextTargetListing cones frees selected.val)
          frees (LayerNextProfiles plan selected.val)).elements.map (fun config =>
            markedTowerStatOriginalFutureBoundCensus cones frees bound (layerSelectionSuccessor plan selected)
              (layerExtendPrefixHistory plan selected history config) weight)).sum)).sum := by
  unfold markedTowerStatOriginalFutureBoundCensus
  rw [int_prefix_sum_head,marked_tower_stat_future_ENTIRE_zero]
  apply congrArg (fun n : Int => markedTowerStatOriginalHistoryTerminalWeight plan history weight+n)
  have next := int_prefix_sum_congr (bound+1) _ _ (fun layers _ =>
    marked_tower_stat_future_ENTIRE_successor cones frees layers plan history weight)
  refine next.trans ?_
  unfold IntPrefixSum
  rw [sum_map_exchange_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [sum_map_exchange_integer]

theorem marked_tower_stat_future_ENTIRE_complete_recurrence
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan)
    (weight : LayerCompletedHistory C F → Int) :
    markedTowerStatOriginalFutureCensus cones frees plan history weight=
      markedTowerStatOriginalHistoryTerminalWeight plan history weight+
      ((layerNextSelectionListing cones frees plan).elements.map (fun selected =>
        ((layerGoodConfigurationListing (layerNextTargetListing cones frees selected.val)
          frees (LayerNextProfiles plan selected.val)).elements.map (fun config =>
            markedTowerStatOriginalFutureCensus cones frees (layerSelectionSuccessor plan selected)
              (layerExtendPrefixHistory plan selected history config) weight)).sum)).sum := by
  let bound := layerPlacementRemaining (sumListing cones frees) plan.position
  rw [←marked_tower_stat_future_ENTIRE_sufficient_cap cones frees (bound+1) plan history weight (by omega),
    marked_tower_stat_future_ENTIRE_bound_successor]
  apply congrArg (fun n : Int => markedTowerStatOriginalHistoryTerminalWeight plan history weight+n)
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  apply congrArg List.sum
  apply List.map_congr_left
  intro config _
  have decrease := layer_prefix_next_nonempty_decreases cones frees plan selected.val
    selected.property.1 selected.property.2.1 selected.property.2.2
  change layerPlacementRemaining (sumListing cones frees) (layerSelectionSuccessor plan selected).position<bound at decrease
  exact marked_tower_stat_future_ENTIRE_sufficient_cap cones frees bound _ _ weight (by omega)

/-- Exact physical complement, including the separate return vertex. -/
theorem marked_tower_stat_future_ENTIRE_physical_remaining_balance
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) :
    layerPlacementRemaining (sumListing cones frees) plan.position+
      (layerPlacedNodeListing cones frees plan).elements.length=cones.elements.length+frees.elements.length := by
  have balance := selection_size_complement (sumListing cones frees).elements (fun node => 0<plan.position node)
  have absent : (fun node => ¬0<plan.position node)=(fun node => plan.position node=0) :=
    funext (fun node => propext (by omega))
  rw [absent] at balance
  simpa only [layerPlacementRemaining,layerPlacedNodeListing,selection_size_listing,
    sumListing,List.length_append,List.length_map] using balance

theorem marked_tower_stat_future_ENTIRE_child_strict_location
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :
    (layerPlacedNodeListing cones frees plan).elements.length<
      (layerPlacedNodeListing cones frees (layerSelectionSuccessor plan selected)).elements.length ∧
      (layerPlacedNodeListing cones frees (layerSelectionSuccessor plan selected)).elements.length<
        cones.elements.length+frees.elements.length+1 := by
  have parent := marked_tower_stat_future_ENTIRE_physical_remaining_balance cones frees plan
  have child := marked_tower_stat_future_ENTIRE_physical_remaining_balance cones frees (layerSelectionSuccessor plan selected)
  have decrease := layer_prefix_next_nonempty_decreases cones frees plan selected.val
    selected.property.1 selected.property.2.1 selected.property.2.2
  change layerPlacementRemaining (sumListing cones frees) (layerSelectionSuccessor plan selected).position<
    layerPlacementRemaining (sumListing cones frees) plan.position at decrease
  constructor <;> omega

noncomputable def MarkedTowerStatOriginalHistoryStock.futureCensus
    {C F : Type} {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F} {placed : Nat}
    (stock : MarkedTowerStatOriginalHistoryStock cones frees focus ret placed)
    (weight : LayerCompletedHistory C F → Int) : Int :=
  (stock.listing.elements.map (fun h => stock.weights h*
    markedTowerStatOriginalFutureCensus cones frees (stock.data h).plan (stock.data h).history weight)).sum

noncomputable def MarkedTowerStatOriginalHistoryStock.terminalWeight
    {C F : Type} {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F} {placed : Nat}
    (stock : MarkedTowerStatOriginalHistoryStock cones frees focus ret placed)
    (weight : LayerCompletedHistory C F → Int) : Int :=
  (stock.listing.elements.map (fun h => stock.weights h*
    markedTowerStatOriginalHistoryTerminalWeight (stock.data h).plan (stock.data h).history weight)).sum

noncomputable def MarkedTowerStatOriginalHistoryStock.childFutureCensus
    {C F : Type} {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F} {placed : Nat}
    (stock : MarkedTowerStatOriginalHistoryStock cones frees focus ret placed)
    (weight : LayerCompletedHistory C F → Int) : Int :=
  ((markedTowerStatOriginalGoodChildListing stock.listing cones frees (fun h => (stock.data h).plan)).elements.map
    (fun child => stock.weights child.1*markedTowerStatOriginalFutureCensus cones frees
      (markedTowerStatOriginalPhysicalChild (stock.data child.1) child.2.1 child.2.2).plan
      (markedTowerStatOriginalPhysicalChild (stock.data child.1) child.2.1 child.2.2).history weight)).sum

theorem marked_tower_stat_future_ENTIRE_stock_recurrence
    {C F : Type} {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F} {placed : Nat}
    (stock : MarkedTowerStatOriginalHistoryStock cones frees focus ret placed) (weight : LayerCompletedHistory C F → Int) :
    stock.futureCensus weight=stock.terminalWeight weight+stock.childFutureCensus weight := by
  unfold MarkedTowerStatOriginalHistoryStock.futureCensus MarkedTowerStatOriginalHistoryStock.terminalWeight
    MarkedTowerStatOriginalHistoryStock.childFutureCensus markedTowerStatOriginalGoodChildListing
  rw [weighted_sigma_sum_integer]
  rw [←sum_map_add_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  rw [marked_tower_stat_future_ENTIRE_complete_recurrence,Int.mul_add]
  apply congrArg (fun n : Int => stock.weights h*markedTowerStatOriginalHistoryTerminalWeight (stock.data h).plan (stock.data h).history weight+n)
  rw [←sum_map_mul_left_integer,weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [←sum_map_mul_left_integer]
  rfl

theorem marked_tower_stat_future_ENTIRE_stock_advance
    {C F : Type} {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F} {placed index : Nat}
    (parent : MarkedTowerStatOriginalHistoryStock cones frees focus ret placed)
    (old : MarkedTowerStatOriginalHistoryStock cones frees focus ret index) (weight : LayerCompletedHistory C F → Int) :
    (parent.advance old).futureCensus weight=old.futureCensus weight+
      ((markedTowerStatOriginalGoodChildListing parent.listing cones frees (fun h => (parent.data h).plan)).elements.map
        (fun child => if (layerPlacedNodeListing cones frees (markedTowerStatOriginalGoodChildPlan (fun h => (parent.data h).plan) child)).elements.length=index
          then parent.weights child.1*markedTowerStatOriginalFutureCensus cones frees
            (markedTowerStatOriginalPhysicalChild (parent.data child.1) child.2.1 child.2.2).plan
            (markedTowerStatOriginalPhysicalChild (parent.data child.1) child.2.1 child.2.2).history weight else 0)).sum := by
  unfold MarkedTowerStatOriginalHistoryStock.futureCensus MarkedTowerStatOriginalHistoryStock.advance
  simp only [sumListing,List.map_append,List.map_map,List.sum_append,Function.comp_def]
  apply congrArg (fun n : Int => old.futureCensus weight+n)
  exact weighted_subtype_sum_integer (markedTowerStatOriginalGoodChildListing parent.listing cones frees (fun h => (parent.data h).plan))
    (fun child => (layerPlacedNodeListing cones frees (markedTowerStatOriginalGoodChildPlan (fun h => (parent.data h).plan) child)).elements.length=index)
    (fun child => parent.weights child.1*markedTowerStatOriginalFutureCensus cones frees
      (markedTowerStatOriginalPhysicalChild (parent.data child.1) child.2.1 child.2.2).plan
      (markedTowerStatOriginalPhysicalChild (parent.data child.1) child.2.1 child.2.2).history weight)

theorem marked_tower_stat_future_ENTIRE_stock_before_terminal
    {C F : Type} [DecidableEq C] {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F} {placed : Nat}
    (stock : MarkedTowerStatOriginalHistoryStock cones frees focus ret placed) (weight : LayerCompletedHistory C F → Int)
    (earlier : placed<cones.elements.length+frees.elements.length) : stock.terminalWeight weight=0 := by
  unfold MarkedTowerStatOriginalHistoryStock.terminalWeight
  have zero : ∀ h : stock.Index,markedTowerStatOriginalHistoryTerminalWeight (stock.data h).plan (stock.data h).history weight=0 := by
    intro h
    have incomplete : ¬∀ node,0<(stock.data h).plan.position node := by
      intro complete
      have terminal := (marked_tower_stat_result_ENTIRE_original_terminal_placed cones frees (stock.data h).plan (stock.data h).value).mpr complete
      have count := (marked_tower_stat_result_ENTIRE_original_terminal_cardinality cones frees (stock.data h).plan (stock.data h).value).mp terminal
      rw [stock.located h] at count
      omega
    exact dite_eq_right incomplete
  simp only [zero,Int.mul_zero,sum_map_zero_integer]

/-- Reindex the genuine bounded future census through BOTH protected
original future/assembly maps. The observer may inspect the entire
physical graph data, including every edge column and pin. -/
theorem marked_tower_stat_future_ENTIRE_original_assembly_census
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c,¬allowed c → ∃ a,forest.val a=some c) (observe : LevelAssemblyData C F → Int) :
    markedTowerStatOriginalFutureCensus cones frees (layerEmptyPrefixPlan forest ret) (layerEmptyPrefixHistory forest ret)
      (fun completed => observe (layerCompletedHistoryData completed))=
      ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map (fun assembly => observe assembly.val.val)).sum := by
  rw [←marked_tower_stat_future_ENTIRE_sufficient_cap cones frees (fullLayerDepth cones frees)
    (layerEmptyPrefixPlan forest ret) (layerEmptyPrefixHistory forest ret) _
    (layer_empty_prefix_full_depth_sufficient cones frees forest ret)]
  have separated := weighted_sigma_sum_integer (finListing (fullLayerDepth cones frees+1))
    (fun layers => layerFuturePathListing cones frees (layerEmptyPrefixPlan forest ret) layers.val)
    (fun path => observe (layerCompletedHistoryData (layerFutureCompleteHistory path.fst.val
      (layerEmptyPrefixPlan forest ret) (layerEmptyPrefixHistory forest ret) path.snd)))
  change ((layerCompleteEmptyFutureListing cones frees forest ret).elements.map
    (fun path => observe (layerEmptyFutureToAssembly cones frees forest allowed ret portals path).val.val)).sum=
    markedTowerStatOriginalFutureBoundCensus cones frees (fullLayerDepth cones frees)
      (layerEmptyPrefixPlan forest ret) (layerEmptyPrefixHistory forest ret) (fun completed => observe (layerCompletedHistoryData completed)) at separated
  rw [←separated]
  exact layer_complete_future_assembly_weighted_sum cones frees forest allowed ret portals (fun assembly => observe assembly.val.val)

noncomputable def MarkedTowerStatOriginalHistoryStock.childIndex
    {C F : Type} {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F} {placed : Nat}
    (stock : MarkedTowerStatOriginalHistoryStock cones frees focus ret placed)
    (child : MarkedTowerStatOriginalGoodChild (fun h => (stock.data h).plan)) : Fin (cones.elements.length+frees.elements.length+1) :=
  ⟨(layerPlacedNodeListing cones frees (markedTowerStatOriginalGoodChildPlan (fun h => (stock.data h).plan) child)).elements.length,
    (marked_tower_stat_future_ENTIRE_child_strict_location cones frees (stock.data child.1).plan child.2.1).2⟩

theorem marked_tower_stat_future_ENTIRE_child_index_later
    {C F : Type} {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F} {placed : Nat}
    (stock : MarkedTowerStatOriginalHistoryStock cones frees focus ret placed)
    (child : MarkedTowerStatOriginalGoodChild (fun h => (stock.data h).plan)) : placed<(stock.childIndex child).val := by
  have later := (marked_tower_stat_future_ENTIRE_child_strict_location cones frees (stock.data child.1).plan child.2.1).1
  rw [stock.located child.1] at later
  exact later

noncomputable def markedTowerStatOriginalResidualFutureCensus
    {C F : Type} {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F}
    (indices : List (Fin (cones.elements.length+frees.elements.length+1)))
    (state : MarkedTowerStatHistoryForwardState cones frees focus ret) (weight : LayerCompletedHistory C F → Int) : Int :=
  (indices.map (fun index => (state.stocks index).futureCensus weight)).sum

/-- ONE literal source step redistributes exactly the original future
potential to the actual independent children at their genuine indices. -/
theorem marked_tower_stat_future_ENTIRE_residual_advance
    {C F : Type} [DecidableEq C] [DecidableEq F] {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F}
    (state : MarkedTowerStatHistoryForwardState cones frees focus ret)
    (index : Fin (cones.elements.length+frees.elements.length+1))
    (indices : List (Fin (cones.elements.length+frees.elements.length+1))) (unique : indices.Nodup)
    (allChildren : ∀ child,((state.stocks index).childIndex child)∈indices) (weight : LayerCompletedHistory C F → Int) :
    markedTowerStatOriginalResidualFutureCensus indices (state.advance index) weight=
      markedTowerStatOriginalResidualFutureCensus indices state weight+(state.stocks index).childFutureCensus weight := by
  let parent := state.stocks index
  let children := markedTowerStatOriginalGoodChildListing parent.listing cones frees (fun h => (parent.data h).plan)
  let contribution := fun child : MarkedTowerStatOriginalGoodChild (fun h => (parent.data h).plan) =>
    parent.weights child.1*markedTowerStatOriginalFutureCensus cones frees
      (markedTowerStatOriginalPhysicalChild (parent.data child.1) child.2.1 child.2.2).plan
      (markedTowerStatOriginalPhysicalChild (parent.data child.1) child.2.1 child.2.2).history weight
  have update : ∀ target,((state.advance index).stocks target).futureCensus weight=
      (state.stocks target).futureCensus weight+
      (children.elements.map (fun child => if target=parent.childIndex child then contribution child else 0)).sum := by
    intro target
    change (parent.advance (state.stocks target)).futureCensus weight=_
    rw [marked_tower_stat_future_ENTIRE_stock_advance]
    apply congrArg (fun n : Int => (state.stocks target).futureCensus weight+n)
    apply congrArg List.sum
    apply List.map_congr_left
    intro child _
    have same : (layerPlacedNodeListing cones frees (markedTowerStatOriginalGoodChildPlan (fun h => (parent.data h).plan) child)).elements.length=target.val ↔
        target=parent.childIndex child := ⟨fun eq => Fin.ext eq.symm,fun eq => (congrArg Fin.val eq).symm⟩
    by_cases hit : target=parent.childIndex child
    · rw [ite_eq_left (same.mpr hit),ite_eq_left hit]
    · rw [ite_eq_right (fun eq => hit (same.mp eq)),ite_eq_right hit]
  unfold markedTowerStatOriginalResidualFutureCensus
  have updates := congrArg List.sum (List.map_congr_left (fun target (_ : target∈indices) => update target))
  refine updates.trans ?_
  rw [sum_map_add_integer,sum_map_exchange_integer]
  apply congrArg (fun n : Int => (indices.map (fun target => (state.stocks target).futureCensus weight)).sum+n)
  apply congrArg List.sum
  apply List.map_congr_left
  intro child _
  exact sum_map_single_integer unique (parent.childIndex child) (allChildren child) (contribution child)

theorem marked_tower_stat_future_ENTIRE_last_stock_advance
    {C F : Type} {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F}
    (parent : MarkedTowerStatOriginalHistoryStock cones frees focus ret (cones.elements.length+frees.elements.length))
    (old : MarkedTowerStatOriginalHistoryStock cones frees focus ret (cones.elements.length+frees.elements.length))
    (weight : LayerCompletedHistory C F → Int) : (parent.advance old).futureCensus weight=old.futureCensus weight := by
  have empty : (markedTowerStatOriginalGoodChildListing parent.listing cones frees (fun h => (parent.data h).plan)).elements=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro child _
    have later := marked_tower_stat_future_ENTIRE_child_index_later parent child
    have bound := (parent.childIndex child).isLt
    omega
  rw [marked_tower_stat_future_ENTIRE_stock_advance,empty]
  simp only [List.map_nil,List.sum_nil,Int.add_zero]

/-- ENTIRE ascending forward traversal preserves all original complete
future weights. No source-defined family or correctness callback supplies
this conservation law. The list is the actual remaining source suffix. -/
theorem marked_tower_stat_future_ENTIRE_suffix_conservation
    {C F : Type} [DecidableEq C] [DecidableEq F] {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F}
    (indices : List (Fin (cones.elements.length+frees.elements.length+1)))
    (unique : indices.Nodup) (sorted : indices.Pairwise (fun a b => a.val<b.val))
    (lastPresent : Fin.last (cones.elements.length+frees.elements.length)∈indices)
    (closed : ∀ i∈indices,∀ j,i.val<j.val → j∈indices)
    (state : MarkedTowerStatHistoryForwardState cones frees focus ret) (weight : LayerCompletedHistory C F → Int) :
    markedTowerStatOriginalResidualFutureCensus indices state weight=
      ((markedTowerStatHistoryForwardFold indices state).stocks (Fin.last (cones.elements.length+frees.elements.length))).futureCensus weight := by
  induction indices generalizing state with
  | nil => cases lastPresent
  | cons index indices ih =>
    have tailUnique := (List.nodup_cons.mp unique).2
    have order := List.pairwise_cons.mp sorted
    by_cases final : index=Fin.last (cones.elements.length+frees.elements.length)
    · subst index
      have empty : indices=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro i member
        have later := order.1 i member
        have bound := i.isLt
        change cones.elements.length+frees.elements.length<i.val at later
        omega
      subst indices
      change (state.stocks (Fin.last (cones.elements.length+frees.elements.length))).futureCensus weight+0=
        (((state.stocks (Fin.last (cones.elements.length+frees.elements.length))).advance
          (state.stocks (Fin.last (cones.elements.length+frees.elements.length))))).futureCensus weight
      rw [Int.add_zero,marked_tower_stat_future_ENTIRE_last_stock_advance]
    · have lastRemains : Fin.last (cones.elements.length+frees.elements.length)∈indices :=
        (List.mem_cons.mp lastPresent).resolve_left (Ne.symm final)
      have tailClosed : ∀ i∈indices,∀ j,i.val<j.val → j∈indices := by
        intro i member j later
        have covered :=  closed i (List.mem_cons_of_mem _ member) j later
        rcases List.mem_cons.mp covered with equal | remains
        · have before := order.1 i member
          subst j
          omega
        · exact remains
      have childPresent : ∀ child,((state.stocks index).childIndex child)∈indices := by
        intro child
        have later := marked_tower_stat_future_ENTIRE_child_index_later (state.stocks index) child
        have present := closed index List.mem_cons_self _ later
        rcases List.mem_cons.mp present with equal | remains
        · have values := congrArg Fin.val equal
          omega
        · exact remains
      have advanced := marked_tower_stat_future_ENTIRE_residual_advance state index indices tailUnique childPresent weight
      have conserved := ih tailUnique order.2 lastRemains tailClosed (state.advance index)
      have early : index.val<cones.elements.length+frees.elements.length := by
        have bound := index.isLt
        have different : index.val≠cones.elements.length+frees.elements.length := fun equal => final (Fin.ext equal)
        omega
      have terminal := marked_tower_stat_future_ENTIRE_stock_before_terminal (state.stocks index) weight early
      have recurrence := marked_tower_stat_future_ENTIRE_stock_recurrence (state.stocks index) weight
      rw [terminal,Int.zero_add] at recurrence
      change (state.stocks index).futureCensus weight+markedTowerStatOriginalResidualFutureCensus indices state weight=_
      change markedTowerStatOriginalResidualFutureCensus indices (state.advance index) weight=
        ((markedTowerStatHistoryForwardFold (index::indices) state).stocks (Fin.last (cones.elements.length+frees.elements.length))).futureCensus weight at conserved
      rw [←conserved,advanced,recurrence,Int.add_comm]

theorem marked_tower_stat_future_ENTIRE_finRange_ordered (n : Nat) :
    (List.finRange n).Pairwise (fun a b => a.val<b.val) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [List.finRange_succ]
    apply List.pairwise_cons.mpr
    constructor
    · intro a member
      obtain ⟨b,_,same⟩ := List.mem_map.mp member
      subst a
      change 0<b.val+1
      omega
    · apply List.pairwise_map.mpr
      exact ih.imp (fun {_ _} lt => Nat.add_lt_add_right lt 1)

theorem marked_tower_stat_future_ENTIRE_root_stock
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (first : plan.depth=0) (index : Nat) (weight : LayerCompletedHistory C F → Int) :
    (markedTowerStatOriginalRootStock cones frees plan first index).futureCensus weight=
      if index=0 then markedTowerStatOriginalFutureCensus cones frees plan (markedTowerStatOriginalEmptyHistory plan first) weight else 0 := by
  unfold MarkedTowerStatOriginalHistoryStock.futureCensus
  change ((subtypeListing unitListing (fun _ : Unit => index=0)).elements.map
    (fun h => (fun _ : Unit => 1*markedTowerStatOriginalFutureCensus cones frees plan (markedTowerStatOriginalEmptyHistory plan first) weight) h.val)).sum=_
  have filtered := weighted_subtype_sum_integer unitListing (fun _ : Unit => index=0)
    (fun _ : Unit => 1*markedTowerStatOriginalFutureCensus cones frees plan (markedTowerStatOriginalEmptyHistory plan first) weight)
  exact filtered.trans (by simp only [unitListing,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.one_mul,Int.add_zero])

/-- The actual ALL-PLACED forward stock represents the ENTIRE original
complete future population, under EVERY complete graph-history weight.
This discharges multiplicity through physical potential conservation. -/
theorem marked_tower_stat_future_ENTIRE_whole_forward_census
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (first : plan.depth=0) (weight : LayerCompletedHistory C F → Int) :
    ((markedTowerStatHistoryForwardWhole cones frees plan first).stocks (Fin.last (cones.elements.length+frees.elements.length))).futureCensus weight=
      markedTowerStatOriginalFutureCensus cones frees plan (markedTowerStatOriginalEmptyHistory plan first) weight := by
  let all := finListing (cones.elements.length+frees.elements.length+1)
  have conserved := marked_tower_stat_future_ENTIRE_suffix_conservation all.elements all.nodup
    (marked_tower_stat_future_ENTIRE_finRange_ordered _) (all.complete _) (fun _ _ j _ => all.complete j)
    (markedTowerStatHistoryForwardRoot cones frees plan first) weight
  refine conserved.symm.trans ?_
  change (all.elements.map (fun index => (markedTowerStatOriginalRootStock cones frees plan first index.val).futureCensus weight)).sum=_
  have startup := congrArg List.sum (List.map_congr_left (fun index (_ : index∈all.elements) =>
    marked_tower_stat_future_ENTIRE_root_stock cones frees plan first index.val weight))
  refine startup.trans ?_
  let zero : Fin (cones.elements.length+frees.elements.length+1) := ⟨0,by omega⟩
  have pointwise : ∀ index : Fin (cones.elements.length+frees.elements.length+1),
      (if index.val=0 then markedTowerStatOriginalFutureCensus cones frees plan (markedTowerStatOriginalEmptyHistory plan first) weight else 0)=
      (if index=zero then markedTowerStatOriginalFutureCensus cones frees plan (markedTowerStatOriginalEmptyHistory plan first) weight else 0) := by
    intro index
    by_cases hit : index=zero
    · rw [ite_eq_left (congrArg Fin.val hit),ite_eq_left hit]
    · have different : index.val≠0 := fun eq => hit (Fin.ext eq)
      rw [ite_eq_right different,ite_eq_right hit]
  exact (congrArg List.sum (List.map_congr_left (fun index (_ : index∈all.elements) => pointwise index))).trans
    (sum_map_single_integer all.nodup zero (all.complete zero) _)

/-- At the actual final physical index, no original nonempty
continuation exists and the full future potential is its terminal weight. -/
theorem marked_tower_stat_future_ENTIRE_final_stock_terminal
    {C F : Type} {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F}
    (stock : MarkedTowerStatOriginalHistoryStock cones frees focus ret (cones.elements.length+frees.elements.length))
    (weight : LayerCompletedHistory C F → Int) : stock.futureCensus weight=stock.terminalWeight weight := by
  have empty : (markedTowerStatOriginalGoodChildListing stock.listing cones frees (fun h => (stock.data h).plan)).elements=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro child _
    have later := marked_tower_stat_future_ENTIRE_child_index_later stock child
    have bound := (stock.childIndex child).isLt
    omega
  rw [marked_tower_stat_future_ENTIRE_stock_recurrence]
  unfold MarkedTowerStatOriginalHistoryStock.childFutureCensus
  rw [empty]
  simp only [List.map_nil,List.sum_nil,Int.add_zero]

/-- Complete original graph key, computed on the independent physical
source roster. It does not use a source placement/mask/cohort state. -/
noncomputable def markedTowerStatOriginalGraphResultKey
    {F : Type} (frees : FiniteListing F) (ret : Option F) (value : LayerTrackedValues F) : MarkedTowerStatResultKey :=
  let counts := markedTowerStatPhysicalInputCounts (layerRefinedProductionPhysicalSourceListing frees ret)
    (layerRefinedProductionTrackedSourceTag (layerRefinedProductionPhysicalValues ret value))
  ((value.direct,layerTrackedReturnIndegree frees value,value.returnDirect),(counts 0+counts 1,counts 2+counts 3))

theorem marked_tower_stat_future_ENTIRE_original_terminal_key
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (terminal : markedTowerStatKeyTerminal cones (markedTowerStatPhysicalStateKey cones frees plan value)=true) :
    markedTowerStatTerminalResultKey (markedTowerStatPhysicalStateKey cones frees plan value)=
      markedTowerStatOriginalGraphResultKey frees plan.ret value := by
  have coordinates := (marked_tower_stat_terminal_ENTIRE_original_coordinates cones frees plan value terminal 1).1
  unfold markedTowerStatTerminalResultKey
  rw [coordinates]
  rfl

/-- All original escapes with the full original graph key and all
three physical statistics. The virtual return stays in the original
escape domain and is excluded only from the ordinary source powers. -/
noncomputable def markedTowerStatOriginalCompletedEscapeWeight
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatResultKey → Int) (completed : LayerCompletedHistory C F) : Int :=
  let value := layerPrefixTrackedValues cones frees completed.plan completed.history
  ((layerTrackedEscapeListing frees value).elements.map (fun escape =>
    markedTowerStatOriginalEscapeComponent frees completed.plan.ret value slot escape*
      observe (markedTowerStatOriginalGraphResultKey frees completed.plan.ret value))).sum

noncomputable def markedTowerStatOriginalAssemblyEscapeWeight
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (ret : Option F)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatResultKey → Int) (data : LevelAssemblyData C F) : Int :=
  let value := layerAssemblyTrackedValues cones frees data ret
  ((layerTrackedEscapeListing frees value).elements.map (fun escape =>
    markedTowerStatOriginalEscapeComponent frees ret value slot escape*
      observe (markedTowerStatOriginalGraphResultKey frees ret value))).sum

theorem marked_tower_stat_future_ENTIRE_terminal_escape_weight
    {C F : Type} [DecidableEq C] {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F}
    (stock : MarkedTowerStatOriginalHistoryStock cones frees focus ret (cones.elements.length+frees.elements.length))
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatResultKey → Int) :
    stock.terminalWeight (markedTowerStatOriginalCompletedEscapeWeight cones frees slot observe)=stock.terminalCensus slot observe := by
  unfold MarkedTowerStatOriginalHistoryStock.terminalWeight MarkedTowerStatOriginalHistoryStock.terminalCensus
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  have terminal := (marked_tower_stat_result_ENTIRE_original_terminal_cardinality cones frees (stock.data h).plan (stock.data h).value).mpr (stock.located h)
  have complete := (marked_tower_stat_result_ENTIRE_original_terminal_placed cones frees (stock.data h).plan (stock.data h).value).mp terminal
  rw [markedTowerStatOriginalHistoryTerminalWeight,dite_eq_left complete]
  unfold markedTowerStatOriginalCompletedEscapeWeight
  dsimp only
  rw [←(stock.data h).actual]
  change stock.weights h*((layerTrackedEscapeListing frees (stock.data h).value).elements.map (fun escape =>
    markedTowerStatOriginalEscapeComponent frees (stock.data h).plan.ret (stock.data h).value slot escape*
      observe (markedTowerStatOriginalGraphResultKey frees (stock.data h).plan.ret (stock.data h).value))).sum=_
  change _=((layerTrackedEscapeListing frees (stock.data h).value).elements.map (fun escape =>
    stock.weights h*markedTowerStatOriginalEscapeComponent frees (stock.data h).plan.ret (stock.data h).value slot escape*
      observe (markedTowerStatTerminalResultKey (markedTowerStatPhysicalStateKey cones frees (stock.data h).plan (stock.data h).value)))).sum
  rw [marked_tower_stat_future_ENTIRE_original_terminal_key cones frees (stock.data h).plan (stock.data h).value terminal,
    ←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro escape _
  exact (Int.mul_assoc _ _ _).symm

/-- The complete actual source result counts the ENTIRE independent
original future population and original physical escapes. -/
theorem marked_tower_stat_future_ENTIRE_source_original_futures
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (first : plan.depth=0)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatResultKey → Int) :
    markedTowerStatResultObservation slot (markedTowerStatHistorySourceResultWhole cones frees plan first).2 observe=
      markedTowerStatOriginalFutureCensus cones frees plan (markedTowerStatOriginalEmptyHistory plan first)
        (markedTowerStatOriginalCompletedEscapeWeight cones frees slot observe) := by
  rw [marked_tower_stat_result_ENTIRE_whole_original_history_escape_census,
    ←marked_tower_stat_future_ENTIRE_terminal_escape_weight,
    ←marked_tower_stat_future_ENTIRE_final_stock_terminal,
    marked_tower_stat_future_ENTIRE_whole_forward_census]

/-- BOTH protected future/graph inverses transfer every full-key
physical escape statistic to the ENTIRE independent assembly domain. -/
theorem marked_tower_stat_future_ENTIRE_original_graph_escape_census
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c,¬allowed c → ∃ a,forest.val a=some c)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatResultKey → Int) :
    markedTowerStatOriginalFutureCensus cones frees (layerEmptyPrefixPlan forest ret) (layerEmptyPrefixHistory forest ret)
      (markedTowerStatOriginalCompletedEscapeWeight cones frees slot observe)=
      ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map
        (fun assembly => markedTowerStatOriginalAssemblyEscapeWeight cones frees ret slot observe assembly.val.val)).sum := by
  rw [←marked_tower_stat_future_ENTIRE_sufficient_cap cones frees (fullLayerDepth cones frees)
    (layerEmptyPrefixPlan forest ret) (layerEmptyPrefixHistory forest ret) _
    (layer_empty_prefix_full_depth_sufficient cones frees forest ret)]
  have separated := weighted_sigma_sum_integer (finListing (fullLayerDepth cones frees+1))
    (fun layers => layerFuturePathListing cones frees (layerEmptyPrefixPlan forest ret) layers.val)
    (fun path => markedTowerStatOriginalCompletedEscapeWeight cones frees slot observe
      (layerFutureCompleteHistory path.fst.val (layerEmptyPrefixPlan forest ret) (layerEmptyPrefixHistory forest ret) path.snd))
  change ((layerCompleteEmptyFutureListing cones frees forest ret).elements.map _).sum=
    markedTowerStatOriginalFutureBoundCensus cones frees (fullLayerDepth cones frees)
      (layerEmptyPrefixPlan forest ret) (layerEmptyPrefixHistory forest ret)
      (markedTowerStatOriginalCompletedEscapeWeight cones frees slot observe) at separated
  rw [←separated]
  apply weighted_sum_relabel_integer _ _ (layerCompleteFutureAssemblyLabels cones frees forest allowed ret portals)
  intro path
  unfold markedTowerStatOriginalCompletedEscapeWeight
  rw [layer_complete_history_assembly_tracked_values,layer_future_completed_return]
  rfl

/-- Load-bearing full fixed-focus SOURCE/original graph count: all
three output statistics at every full key, every original graph and
physical escape exactly once, including arbitrary physical labels and
all original pins. No desired grammar or count callback is assumed. -/
theorem marked_tower_stat_future_ENTIRE_whole_source_original_graph_statistics
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c,¬allowed c → ∃ a,forest.val a=some c)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatResultKey → Int) :
    markedTowerStatResultObservation slot
      (markedTowerStatHistorySourceResultWhole cones frees (layerEmptyPrefixPlan forest ret) rfl).2 observe=
      ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map
        (fun assembly => markedTowerStatOriginalAssemblyEscapeWeight cones frees ret slot observe assembly.val.val)).sum := by
  refine (marked_tower_stat_future_ENTIRE_source_original_futures cones frees (layerEmptyPrefixPlan forest ret) rfl slot observe).trans ?_
  have same : markedTowerStatOriginalEmptyHistory (layerEmptyPrefixPlan forest ret) rfl=layerEmptyPrefixHistory forest ret := by
    apply Subtype.ext
    funext target
    exact False.elim (Nat.lt_irrefl 0 target.property)
  rw [same]
  exact marked_tower_stat_future_ENTIRE_original_graph_escape_census cones frees forest allowed ret portals slot observe

/-- EVERY actual SOURCE-ONLY execution, with literal cache history
and all ordered dictionary operations, has the whole original graph
triple census. No physical stock or mathematical model is an input to
the execution relation. Outer tree/PROGRAM/release gates remain open. -/
theorem marked_tower_stat_future_ENTIRE_actual_source_original_graph_statistics
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c,¬allowed c → ∃ a,forest.val a=some c)
    (layers : MarkedTowerStatLayerArray (cones.elements.length+frees.elements.length+1)) (cache : MarkedTowerStatHelperContext)
    (result : MarkedTowerStatResultTable)
    (execution : MarkedTowerStatJointSourceRun (cones.elements.length+frees.elements.length+1) cones forest.val
      (finListing (cones.elements.length+frees.elements.length+1)).elements
      (markedTowerStatSourceStartupArray cones frees ret) markedTowerStatHelperAllCold [] layers cache result) :
    layers=(markedTowerStatHistoryForwardWhole cones frees (layerEmptyPrefixPlan forest ret) rfl).layers ∧
    cache=(markedTowerStatHistoryForwardWhole cones frees (layerEmptyPrefixPlan forest ret) rfl).cache ∧
    ∀ slot observe,markedTowerStatResultObservation slot result observe=
      ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map
        (fun assembly => markedTowerStatOriginalAssemblyEscapeWeight cones frees ret slot observe assembly.val.val)).sum := by
  have actual := marked_tower_stat_result_ENTIRE_actual_source_complete_history_census cones frees
    (layerEmptyPrefixPlan forest ret) rfl layers cache result execution
  refine ⟨actual.1,actual.2.1,?_⟩
  intro slot observe
  exact (actual.2.2 slot observe).trans
    ((marked_tower_stat_result_ENTIRE_whole_original_history_escape_census cones frees (layerEmptyPrefixPlan forest ret) rfl slot observe).symm.trans
      (marked_tower_stat_future_ENTIRE_whole_source_original_graph_statistics cones frees forest allowed ret portals slot observe))

/-- ENTIRE original graph/escape population at the fixed original
focus forest. This is independent assembly data paired with the actual
original full-domain escape bits, not source states or generated codes. -/
abbrev MarkedTowerStatOriginalGraphEscape
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :=
  Sigma (fun assembly : FixedFocusLevelAssembly forest allowed ret =>
    LayerTrackedEscapeBits (layerAssemblyTrackedValues cones frees assembly.val.val ret))

noncomputable def markedTowerStatOriginalGraphEscapeListing
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :
    FiniteListing (MarkedTowerStatOriginalGraphEscape cones frees forest allowed ret) :=
  sigmaListing (fixedFocusLevelAssemblyListing cones frees forest allowed ret)
    (fun assembly => layerTrackedEscapeListing frees (layerAssemblyTrackedValues cones frees assembly.val.val ret))

noncomputable def markedTowerStatOriginalGraphEscapeKey
    {C F : Type} {cones : FiniteListing C} {frees : FiniteListing F}
    {forest : RootedFocusForest C} {allowed : C → Prop} {ret : Option F}
    (physical : MarkedTowerStatOriginalGraphEscape cones frees forest allowed ret) : MarkedTowerStatResultKey :=
  markedTowerStatOriginalGraphResultKey frees ret (layerAssemblyTrackedValues cones frees physical.1.val.val ret)

/-- Whole native result as a literal weighted census on the ENTIRE
independent original graph/escape sigma population. Both pointed power
statistics retain every physical source, its return-shot class and its
actual degree plus escape bit; no individual or zero fiber is omitted. -/
theorem marked_tower_stat_future_ENTIRE_whole_source_graph_escape_population
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c,¬allowed c → ∃ a,forest.val a=some c)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatResultKey → Int) :
    markedTowerStatResultObservation slot
      (markedTowerStatHistorySourceResultWhole cones frees (layerEmptyPrefixPlan forest ret) rfl).2 observe=
      ((markedTowerStatOriginalGraphEscapeListing cones frees forest allowed ret).elements.map (fun physical =>
        markedTowerStatOriginalEscapeComponent frees ret (layerAssemblyTrackedValues cones frees physical.1.val.val ret) slot physical.2*
          observe (markedTowerStatOriginalGraphEscapeKey physical))).sum := by
  refine (marked_tower_stat_future_ENTIRE_whole_source_original_graph_statistics cones frees forest allowed ret portals slot observe).trans ?_
  exact (weighted_sigma_sum_integer (fixedFocusLevelAssemblyListing cones frees forest allowed ret)
    (fun assembly => layerTrackedEscapeListing frees (layerAssemblyTrackedValues cones frees assembly.val.val ret))
    (fun physical => markedTowerStatOriginalEscapeComponent frees ret
      (layerAssemblyTrackedValues cones frees physical.1.val.val ret) slot physical.2*
        observe (markedTowerStatOriginalGraphEscapeKey physical))).symm

/-- Exact all-order ORIGINAL graph/output-fiber count for the literal
whole fixed-focus statistical source loop. The right-hand population is
independent original graphs and physical escapes, with no grammar or
factor-only count replacing the original fiber. -/
theorem marked_tower_stat_future_ENTIRE_whole_source_original_graph_fiber_count
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c,¬allowed c → ∃ a,forest.val a=some c) (wanted : MarkedTowerStatResultKey) :
    markedTowerStatResultObservation none
      (markedTowerStatHistorySourceResultWhole cones frees (layerEmptyPrefixPlan forest ret) rfl).2
      (fun key => if key=wanted then 1 else 0)=
      (finiteCardinality ⟨subtypeListing (markedTowerStatOriginalGraphEscapeListing cones frees forest allowed ret)
        (fun physical => markedTowerStatOriginalGraphEscapeKey physical=wanted)⟩ : Int) := by
  have census := marked_tower_stat_future_ENTIRE_whole_source_graph_escape_population cones frees forest allowed ret portals none
    (fun key => if key=wanted then 1 else 0)
  simp only [markedTowerStatOriginalEscapeComponent,Int.one_mul] at census
  refine census.trans ?_
  have filtered := weighted_subtype_sum_integer (markedTowerStatOriginalGraphEscapeListing cones frees forest allowed ret)
    (fun physical => markedTowerStatOriginalGraphEscapeKey physical=wanted) (fun _ => (1 : Int))
  exact filtered.symm.trans (finite_listing_ones_integer _)

/-- The same exact original graph/output-fiber count holds for EVERY
actual source-only complete execution, including its real helper-cache
history and ordered zero-retaining result writes. -/
theorem marked_tower_stat_future_ENTIRE_actual_source_original_graph_fiber_count
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c,¬allowed c → ∃ a,forest.val a=some c)
    (layers : MarkedTowerStatLayerArray (cones.elements.length+frees.elements.length+1)) (cache : MarkedTowerStatHelperContext)
    (result : MarkedTowerStatResultTable)
    (execution : MarkedTowerStatJointSourceRun (cones.elements.length+frees.elements.length+1) cones forest.val
      (finListing (cones.elements.length+frees.elements.length+1)).elements
      (markedTowerStatSourceStartupArray cones frees ret) markedTowerStatHelperAllCold [] layers cache result)
    (wanted : MarkedTowerStatResultKey) :
    markedTowerStatResultObservation none result (fun key => if key=wanted then 1 else 0)=
      (finiteCardinality ⟨subtypeListing (markedTowerStatOriginalGraphEscapeListing cones frees forest allowed ret)
        (fun physical => markedTowerStatOriginalGraphEscapeKey physical=wanted)⟩ : Int) := by
  have exactRun := marked_tower_stat_result_ENTIRE_joint_source_deterministic execution
    (marked_tower_stat_result_ENTIRE_whole_actual_joint_source cones frees (layerEmptyPrefixPlan forest ret) rfl)
  exact (congrArg (fun table => markedTowerStatResultObservation none table (fun key => if key=wanted then 1 else 0)) exactRun.2.2).trans
    (marked_tower_stat_future_ENTIRE_whole_source_original_graph_fiber_count cones frees forest allowed ret portals wanted)

end ReducibleFlow.Formal

-- FR655: actual warm-source graph census and separate tree/zero-cone LRUs with exact native provenance.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Same literal startup and original physical stocks, with the actual
incoming helper context of a tree-LRU miss. -/
noncomputable def markedTowerStatWarmHistoryRoot
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (first : plan.depth=0) (helpers : MarkedTowerStatHelperContext) :
    MarkedTowerStatHistoryForwardState cones frees plan.focus plan.ret :=
  {markedTowerStatHistoryForwardRoot cones frees plan first with cache:=helpers}

noncomputable def markedTowerStatWarmSourceWhole
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (first : plan.depth=0) (helpers : MarkedTowerStatHelperContext) :
    MarkedTowerStatHistoryForwardState cones frees plan.focus plan.ret×MarkedTowerStatResultTable :=
  markedTowerStatHistoryResultFold (finListing (cones.elements.length+frees.elements.length+1)).elements
    (markedTowerStatWarmHistoryRoot cones frees plan first helpers) []

/-- The actual complete single-pass result identity holds for ANY
incoming physical state/helper history, rather than just cold helpers. -/
theorem marked_tower_stat_tree_ENTIRE_whole_result_dictionary
    {C F : Type} [DecidableEq C] [DecidableEq F] {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F}
    (root : MarkedTowerStatHistoryForwardState cones frees focus ret) :
    (markedTowerStatHistoryResultFold (finListing (cones.elements.length+frees.elements.length+1)).elements root []).1=
      markedTowerStatHistoryForwardFold (finListing (cones.elements.length+frees.elements.length+1)).elements root ∧
    (markedTowerStatHistoryResultFold (finListing (cones.elements.length+frees.elements.length+1)).elements root []).2=
      markedTowerStatTerminalResultEntryLoop cones
        ((markedTowerStatHistoryForwardFold (finListing (cones.elements.length+frees.elements.length+1)).elements root).layers
          (Fin.last (cones.elements.length+frees.elements.length))) [] := by
  refine ⟨marked_tower_stat_result_ENTIRE_fold_array_projection _ root [],?_⟩
  let earlier := (finListing (cones.elements.length+frees.elements.length)).elements.map Fin.castSucc
  let last := Fin.last (cones.elements.length+frees.elements.length)
  let before := markedTowerStatHistoryForwardFold earlier root
  have earlierIndices : ∀ index∈earlier,index.val≠cones.elements.length+frees.elements.length := by
    intro index member
    obtain ⟨j,_,same⟩ := List.mem_map.mp member
    subst index
    have bound := j.isLt
    change j.val≠_
    omega
  have earlierRun := marked_tower_stat_result_ENTIRE_earlier_fold_no_writes earlier earlierIndices root []
  have whole : markedTowerStatHistoryResultFold (finListing (cones.elements.length+frees.elements.length+1)).elements root []=
      (before.advance last,markedTowerStatTerminalResultEntryLoop cones (before.layers last) []) := by
    change markedTowerStatHistoryResultFold (List.finRange ((cones.elements.length+frees.elements.length)+1)) root []=_
    rw [List.finRange_succ_last,marked_tower_stat_result_ENTIRE_fold_append]
    change markedTowerStatHistoryResultFold [last] (markedTowerStatHistoryResultFold earlier root []).1
      (markedTowerStatHistoryResultFold earlier root []).2=_
    rw [earlierRun]
    rfl
  have outgoing : markedTowerStatHistoryForwardFold (finListing (cones.elements.length+frees.elements.length+1)).elements root=before.advance last := by
    change markedTowerStatHistoryForwardFold (List.finRange ((cones.elements.length+frees.elements.length)+1)) root=_
    rw [List.finRange_succ_last,marked_tower_stat_result_ENTIRE_outgoing_fold_append]
    rfl
  rw [whole,outgoing,(marked_tower_stat_result_ENTIRE_last_advance_unchanged before).1]

/-- Full original future potential is independent of incoming helper
history. Both executions retain their actual, possibly different caches. -/
theorem marked_tower_stat_tree_ENTIRE_warm_original_future_census
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (first : plan.depth=0) (helpers : MarkedTowerStatHelperContext)
    (weight : LayerCompletedHistory C F → Int) :
    ((markedTowerStatHistoryForwardFold (finListing (cones.elements.length+frees.elements.length+1)).elements
      (markedTowerStatWarmHistoryRoot cones frees plan first helpers)).stocks
        (Fin.last (cones.elements.length+frees.elements.length))).futureCensus weight=
      ((markedTowerStatHistoryForwardWhole cones frees plan first).stocks
        (Fin.last (cones.elements.length+frees.elements.length))).futureCensus weight := by
  let all := finListing (cones.elements.length+frees.elements.length+1)
  have warm := marked_tower_stat_future_ENTIRE_suffix_conservation all.elements all.nodup
    (marked_tower_stat_future_ENTIRE_finRange_ordered _) (all.complete _) (fun _ _ j _ => all.complete j)
    (markedTowerStatWarmHistoryRoot cones frees plan first helpers) weight
  have cold := marked_tower_stat_future_ENTIRE_suffix_conservation all.elements all.nodup
    (marked_tower_stat_future_ENTIRE_finRange_ordered _) (all.complete _) (fun _ _ j _ => all.complete j)
    (markedTowerStatHistoryForwardRoot cones frees plan first) weight
  exact warm.symm.trans cold

/-- ANY warm helper context gives the whole independently proved
original graph census, including all THREE full-key statistics. -/
theorem marked_tower_stat_tree_ENTIRE_warm_result_observation
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (first : plan.depth=0) (helpers : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatResultKey → Int) :
    markedTowerStatResultObservation slot (markedTowerStatWarmSourceWhole cones frees plan first helpers).2 observe=
      markedTowerStatResultObservation slot (markedTowerStatHistorySourceResultWhole cones frees plan first).2 observe := by
  have dictionary := (marked_tower_stat_tree_ENTIRE_whole_result_dictionary (markedTowerStatWarmHistoryRoot cones frees plan first helpers)).2
  change (markedTowerStatWarmSourceWhole cones frees plan first helpers).2=_ at dictionary
  rw [dictionary,marked_tower_stat_result_ENTIRE_final_dictionary_complete_escape_census]
  simp only [markedTowerStatResultObservation,List.map_nil,List.sum_nil,Int.zero_add]
  rw [←marked_tower_stat_future_ENTIRE_terminal_escape_weight,←marked_tower_stat_future_ENTIRE_final_stock_terminal,
    marked_tower_stat_tree_ENTIRE_warm_original_future_census,
    marked_tower_stat_future_ENTIRE_final_stock_terminal,marked_tower_stat_future_ENTIRE_terminal_escape_weight,
    ←marked_tower_stat_result_ENTIRE_whole_original_history_escape_census]
  rfl

/-- The warm tree body is an ACTUAL complete SOURCE-ONLY execution;
its helper history is computed by the genuine interleaved native calls. -/
theorem marked_tower_stat_tree_ENTIRE_warm_actual_source_run
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (first : plan.depth=0) (helpers : MarkedTowerStatHelperContext) :
    MarkedTowerStatJointSourceRun (cones.elements.length+frees.elements.length+1) cones plan.focus
      (finListing (cones.elements.length+frees.elements.length+1)).elements
      (markedTowerStatSourceStartupArray cones frees plan.ret) helpers []
      (markedTowerStatWarmSourceWhole cones frees plan first helpers).1.layers
      (markedTowerStatWarmSourceWhole cones frees plan first helpers).1.cache
      (markedTowerStatWarmSourceWhole cones frees plan first helpers).2 :=
  marked_tower_stat_result_ENTIRE_fold_actual_joint_source _ (markedTowerStatWarmHistoryRoot cones frees plan first helpers) []

/-- Only source arguments are in the raw tree memo key. The physical
forest represents fpred exactly, with erased acyclicity proof data. -/
structure MarkedTowerStatTreeInput where
  cones : Nat
  physical : Nat
  present : Bool
  focus : RootedFocusForest (Fin cones)

abbrev MarkedTowerStatTreeRawKey := Nat×Nat×Bool×List Nat

noncomputable def MarkedTowerStatTreeInput.rawKey (input : MarkedTowerStatTreeInput) : MarkedTowerStatTreeRawKey :=
  (input.cones,input.physical+bitValue input.present,input.present,
    List.ofFn (fun target : Fin input.cones =>
      markedTowerRefinedSourcePredecessors (markedTowerRefinedSourceFocusParents input.focus) target.val))

/-- Equal literal predecessor tuples determine EVERY original focus
arc and hence the ENTIRE original forest, not just its shape or counts. -/
theorem marked_tower_stat_tree_ENTIRE_predecessor_forest_injective
    {c : Nat} (first second : RootedFocusForest (Fin c))
    (same : List.ofFn (fun target : Fin c => markedTowerRefinedSourcePredecessors (markedTowerRefinedSourceFocusParents first) target.val)=
      List.ofFn (fun target : Fin c => markedTowerRefinedSourcePredecessors (markedTowerRefinedSourceFocusParents second) target.val)) : first=second := by
  have arcs : ∀ source target,ForestArc first source target ↔ ForestArc second source target := by
    intro source target
    have rows := congrArg (fun word : List Nat => word[target.val]?) same
    have point : markedTowerRefinedSourcePredecessors (markedTowerRefinedSourceFocusParents first) target.val=
        markedTowerRefinedSourcePredecessors (markedTowerRefinedSourceFocusParents second) target.val := by
      simpa only [List.getElem?_ofFn,dite_eq_left target.isLt,Option.some.injEq] using rows
    rw [←marked_tower_refined_source_predecessors_ENTIRE_original_focus_arc first source target,point,
      marked_tower_refined_source_predecessors_ENTIRE_original_focus_arc second source target]
  apply Subtype.ext
  funext source
  cases one : first.val source with
  | none =>
    cases two : second.val source with
    | none => rfl
    | some target =>
      have impossible := (arcs source target).mpr two
      change first.val source=some target at impossible
      rw [one] at impossible
      contradiction
  | some target => exact ((arcs source target).mp one).symm

theorem marked_tower_stat_tree_ENTIRE_raw_key_injective :
    Function.Injective MarkedTowerStatTreeInput.rawKey := by
  intro first second same
  cases first with
  | mk c physical present focus =>
    cases second with
    | mk d otherPhysical otherPresent otherFocus =>
      have cones : c=d := congrArg (fun key : MarkedTowerStatTreeRawKey => key.1) same
      subst d
      have flags : present=otherPresent := congrArg (fun key : MarkedTowerStatTreeRawKey => key.2.2.1) same
      subst otherPresent
      have counts : physical=otherPhysical := by
        have frees := congrArg (fun key : MarkedTowerStatTreeRawKey => key.2.1) same
        change physical+bitValue present=otherPhysical+bitValue present at frees
        omega
      subst otherPhysical
      have words := congrArg (fun key : MarkedTowerStatTreeRawKey => key.2.2.2) same
      have forests := marked_tower_stat_tree_ENTIRE_predecessor_forest_injective focus otherFocus words
      subst otherFocus
      rfl

/-- The actual DFS shape caller supplies precisely THIS literal
(c,ff,rflag,tuple(fpred)) key. Original arcs are derived, not assumed. -/
theorem marked_tower_stat_tree_ENTIRE_generated_DFS_raw_key
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈markedTowerRefinedSourceLiteralShapes (c+1))
    (physical : Nat) (present : Bool) :
    (MarkedTowerStatTreeInput.mk c physical present (markedTowerRefinedSourceLiteralDFSForest code generated)).rawKey=
      (c,physical+bitValue present,present,List.ofFn (fun target : Fin c =>
        markedTowerRefinedSourcePredecessors (markedTowerRefinedSourceFocusDataArrays code).1 target.val)) := by
  unfold MarkedTowerStatTreeInput.rawKey
  rw [marked_tower_refined_source_literal_DFS_ENTIRE_original_forest,
    marked_tower_refined_source_literal_DFS_ENTIRE_actual_parent_vector code generated]

/-- Numeric free roster and actual separately pinned return used by
all original source tree calls: ff=physical+rflag, never physical alone. -/
def markedTowerStatTreeReturn (physical : Nat) : (present : Bool) → Option (Fin (physical+bitValue present))
  | false => none
  | true => some (Fin.last physical)

noncomputable def MarkedTowerStatTreeInput.nativeBody (input : MarkedTowerStatTreeInput) (helpers : MarkedTowerStatHelperContext) :
    MarkedTowerStatResultTable×MarkedTowerStatHelperContext :=
  let run := markedTowerStatWarmSourceWhole (finListing input.cones) (finListing (input.physical+bitValue input.present))
    (layerEmptyPrefixPlan input.focus (markedTowerStatTreeReturn input.physical input.present)) rfl helpers
  (run.2,run.1.cache)

noncomputable def MarkedTowerStatTreeInput.coldTable (input : MarkedTowerStatTreeInput) : MarkedTowerStatResultTable :=
  (markedTowerStatHistorySourceResultWhole (finListing input.cones) (finListing (input.physical+bitValue input.present))
    (layerEmptyPrefixPlan input.focus (markedTowerStatTreeReturn input.physical input.present)) rfl).2

theorem marked_tower_stat_tree_ENTIRE_native_body_observation
    (input : MarkedTowerStatTreeInput) (helpers : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatResultKey → Int) :
    markedTowerStatResultObservation slot (input.nativeBody helpers).1 observe=
      markedTowerStatResultObservation slot input.coldTable observe :=
  marked_tower_stat_tree_ENTIRE_warm_result_observation _ _ _ rfl helpers slot observe

/-- Every original actual tree caller passes the exact source guards:
ff-rflag is its ordinary physical population, and fpred has c entries. -/
theorem marked_tower_stat_tree_ENTIRE_literal_input_guards (input : MarkedTowerStatTreeInput) :
    input.rawKey.2.1-bitValue input.present=input.physical ∧ input.rawKey.2.2.2.length=input.cones := by
  constructor
  · change input.physical+bitValue input.present-bitValue input.present=input.physical
    omega
  · exact List.length_ofFn

abbrev MarkedTowerStatC0Key := Nat×Nat×Nat×Nat×Nat×Nat
abbrev MarkedTowerStatC0Table := List (MarkedTowerStatC0Key×MarkedTowerStatResultValue)
abbrev MarkedTowerStatC0RawKey := Nat×Bool

def markedTowerStatC0FlattenKey (key : MarkedTowerStatResultKey) : MarkedTowerStatC0Key :=
  (key.1.1,0,key.1.2.1,key.1.2.2,key.2.1,key.2.2)

noncomputable def markedTowerStatC0Add (key : MarkedTowerStatC0Key) (value : MarkedTowerStatResultValue) :
    MarkedTowerStatC0Table → MarkedTowerStatC0Table
  | [] => [(key,markedTowerStatResultMerge 1 (0,0,0) value)]
  | entry::entries => if entry.1=key then (key,markedTowerStatResultMerge 1 entry.2 value)::entries
      else entry::markedTowerStatC0Add key value entries

def markedTowerStatC0Observation (slot : MarkedTowerStatResultSlot) (table : MarkedTowerStatC0Table)
    (observe : MarkedTowerStatC0Key → Int) : Int :=
  (table.map (fun entry => markedTowerStatResultComponent slot entry.2*observe entry.1)).sum

/-- Actual zero-cone wrapper: visit stored tree rows and call the
literal zero-retaining triple addition at (d,0,rin,rd,n0,n1). -/
noncomputable def markedTowerStatC0Entries : MarkedTowerStatResultTable → MarkedTowerStatC0Table → MarkedTowerStatC0Table
  | [],prior => prior
  | entry::entries,prior => markedTowerStatC0Entries entries (markedTowerStatC0Add (markedTowerStatC0FlattenKey entry.1) entry.2 prior)

theorem marked_tower_stat_tree_ENTIRE_c0_add_observation
    (key : MarkedTowerStatC0Key) (value : MarkedTowerStatResultValue) (table : MarkedTowerStatC0Table)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatC0Key → Int) :
    markedTowerStatC0Observation slot (markedTowerStatC0Add key value table) observe=
      markedTowerStatC0Observation slot table observe+markedTowerStatResultComponent slot value*observe key := by
  induction table with
  | nil =>
    change markedTowerStatResultComponent slot (markedTowerStatResultMerge 1 (0,0,0) value)*observe key+0=
      0+markedTowerStatResultComponent slot value*observe key
    rw [marked_tower_stat_terminal_ENTIRE_result_merge_component,Int.one_mul]
    have zero : markedTowerStatResultComponent slot (0,0,0)=0 := by cases slot with | none => rfl | some shot => cases shot <;> rfl
    rw [zero,Int.zero_add,Int.zero_add,Int.add_zero]
  | cons entry entries ih =>
    by_cases same : entry.1=key
    · rw [markedTowerStatC0Add,ite_eq_left same]
      change markedTowerStatResultComponent slot (markedTowerStatResultMerge 1 entry.2 value)*observe key+
          markedTowerStatC0Observation slot entries observe=
        (markedTowerStatResultComponent slot entry.2*observe entry.1+markedTowerStatC0Observation slot entries observe)+
          markedTowerStatResultComponent slot value*observe key
      rw [marked_tower_stat_terminal_ENTIRE_result_merge_component,Int.one_mul,same,Int.add_mul]
      omega
    · rw [markedTowerStatC0Add,ite_eq_right same]
      change markedTowerStatResultComponent slot entry.2*observe entry.1+
        markedTowerStatC0Observation slot (markedTowerStatC0Add key value entries) observe=_
      rw [ih]
      change _=(markedTowerStatResultComponent slot entry.2*observe entry.1+markedTowerStatC0Observation slot entries observe)+_
      omega

theorem marked_tower_stat_tree_ENTIRE_c0_entries_observation
    (table : MarkedTowerStatResultTable) (prior : MarkedTowerStatC0Table)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatC0Key → Int) :
    markedTowerStatC0Observation slot (markedTowerStatC0Entries table prior) observe=
      markedTowerStatC0Observation slot prior observe+
        markedTowerStatResultObservation slot table (fun key => observe (markedTowerStatC0FlattenKey key)) := by
  induction table generalizing prior with
  | nil => simp only [markedTowerStatC0Entries,markedTowerStatResultObservation,List.map_nil,List.sum_nil,Int.add_zero]
  | cons entry entries ih =>
    rw [markedTowerStatC0Entries,ih,marked_tower_stat_tree_ENTIRE_c0_add_observation]
    change _=markedTowerStatC0Observation slot prior observe+
      (markedTowerStatResultComponent slot entry.2*observe (markedTowerStatC0FlattenKey entry.1)+
        markedTowerStatResultObservation slot entries (fun key => observe (markedTowerStatC0FlattenKey key)))
    omega

def markedTowerStatC0TreeInput (physical : Nat) (present : Bool) : MarkedTowerStatTreeInput :=
  ⟨0,physical,present,⟨fun _ => none,by intro a;exact Fin.elim0 a⟩⟩

theorem marked_tower_stat_tree_ENTIRE_c0_literal_key (physical : Nat) (present : Bool) :
    (markedTowerStatC0TreeInput physical present).rawKey=(0,physical+bitValue present,present,[]) := by
  rfl

/-- A stored tree row is the EXACT raw output of an actual earlier
whole native execution, with its real historical helper context. This
is execution provenance, not a supplied graph-count correctness callback. -/
def MarkedTowerStatTreeMemoCorrect (key : MarkedTowerStatTreeRawKey) (table : MarkedTowerStatResultTable) : Prop :=
  ∃ input : MarkedTowerStatTreeInput,input.rawKey=key ∧
    ∃ helpers : MarkedTowerStatHelperContext,table=(input.nativeBody helpers).1

/-- The separate zero-LRU stores an actual literal flattening of a
whole native zero-tree result, including its raw row order and zeros. -/
def MarkedTowerStatC0MemoCorrect (key : MarkedTowerStatC0RawKey) (table : MarkedTowerStatC0Table) : Prop :=
  ∃ physical present,(physical+bitValue present,present)=key ∧
    ∃ helpers : MarkedTowerStatHelperContext,
      table=markedTowerStatC0Entries ((markedTowerStatC0TreeInput physical present).nativeBody helpers).1 []

/-- The two DISTINCT unbounded Python LRUs retain their actual raw
keys/tables. The shared helper caches have their own independent state.
All model fields are erased and proved after every actual store. -/
structure MarkedTowerStatTreeContext where
  trees : List (MarkedTowerStatTreeRawKey×MarkedTowerStatResultTable)
  zeroCones : List (MarkedTowerStatC0RawKey×MarkedTowerStatC0Table)
  helpers : MarkedTowerStatHelperContext
  treeModels : MarkedTowerSourceMemoModels MarkedTowerStatTreeMemoCorrect trees
  zeroModels : MarkedTowerSourceMemoModels MarkedTowerStatC0MemoCorrect zeroCones

def markedTowerStatTreeCold (helpers : MarkedTowerStatHelperContext) : MarkedTowerStatTreeContext :=
  ⟨[],[],helpers,marked_tower_source_memo_ENTIRE_empty _,marked_tower_source_memo_ENTIRE_empty _⟩

/-- Actual tree LRU: a hit returns the STORED dictionary and skips
all helpers; a miss executes the actual whole native source with the
immediately incoming helpers, then stores THAT raw dictionary. -/
noncomputable def markedTowerStatTreeCached (input : MarkedTowerStatTreeInput) (cache : MarkedTowerStatTreeContext) :
    MarkedTowerStatResultTable×MarkedTowerStatTreeContext :=
  match markedTowerSourceMemoFind input.rawKey cache.trees with
  | some table => (table,cache)
  | none =>
    let run := input.nativeBody cache.helpers
    have correct : MarkedTowerStatTreeMemoCorrect input.rawKey run.1 := ⟨input,rfl,cache.helpers,rfl⟩
    (run.1,{cache with
      trees:=markedTowerSourceMemoStore input.rawKey run.1 cache.trees
      helpers:=run.2
      treeModels:=marked_tower_source_memo_ENTIRE_store _ _ _ _ cache.treeModels correct})

/-- Every returned tree value has exact earlier native-execution
provenance, including hits. No mathematical answer is installed on a miss. -/
theorem marked_tower_stat_tree_ENTIRE_cached_native_provenance
    (input : MarkedTowerStatTreeInput) (cache : MarkedTowerStatTreeContext) :
    ∃ helpers : MarkedTowerStatHelperContext,(markedTowerStatTreeCached input cache).1=(input.nativeBody helpers).1 := by
  unfold markedTowerStatTreeCached
  cases found : markedTowerSourceMemoFind input.rawKey cache.trees with
  | some table =>
    obtain ⟨other,same,helpers,exactTable⟩ := marked_tower_source_memo_ENTIRE_find _ _ _ cache.treeModels _ found
    have equal := marked_tower_stat_tree_ENTIRE_raw_key_injective same
    subst other
    exact ⟨helpers,exactTable⟩
  | none => exact ⟨cache.helpers,rfl⟩

theorem marked_tower_stat_tree_ENTIRE_cached_observation
    (input : MarkedTowerStatTreeInput) (cache : MarkedTowerStatTreeContext)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatResultKey → Int) :
    markedTowerStatResultObservation slot (markedTowerStatTreeCached input cache).1 observe=
      markedTowerStatResultObservation slot input.coldTable observe := by
  obtain ⟨helpers,same⟩ := marked_tower_stat_tree_ENTIRE_cached_native_provenance input cache
  rw [same]
  exact marked_tower_stat_tree_ENTIRE_native_body_observation input helpers slot observe

/-- Actual independent zero-cone LRU. Misses call the TREE LRU first,
then visit its stored rows and write the literal flattened keys. -/
noncomputable def markedTowerStatC0Cached (physical : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) :
    MarkedTowerStatC0Table×MarkedTowerStatTreeContext :=
  match markedTowerSourceMemoFind (physical+bitValue present,present) cache.zeroCones with
  | some table => (table,cache)
  | none =>
    let run := markedTowerStatTreeCached (markedTowerStatC0TreeInput physical present) cache
    let table := markedTowerStatC0Entries run.1 []
    have correct : MarkedTowerStatC0MemoCorrect (physical+bitValue present,present) table := by
      obtain ⟨helpers,same⟩ := marked_tower_stat_tree_ENTIRE_cached_native_provenance (markedTowerStatC0TreeInput physical present) cache
      exact ⟨physical,present,rfl,helpers,congrArg (fun original => markedTowerStatC0Entries original []) same⟩
    (table,{run.2 with
      zeroCones:=markedTowerSourceMemoStore (physical+bitValue present,present) table run.2.zeroCones
      zeroModels:=marked_tower_source_memo_ENTIRE_store _ _ _ _ run.2.zeroModels correct})

theorem marked_tower_stat_tree_ENTIRE_cached_hit
    (input : MarkedTowerStatTreeInput) (cache : MarkedTowerStatTreeContext) (table : MarkedTowerStatResultTable)
    (found : markedTowerSourceMemoFind input.rawKey cache.trees=some table) :
    markedTowerStatTreeCached input cache=(table,cache) := by rw [markedTowerStatTreeCached,found]

theorem marked_tower_stat_tree_ENTIRE_cached_stored
    (input : MarkedTowerStatTreeInput) (cache : MarkedTowerStatTreeContext) :
    markedTowerSourceMemoFind input.rawKey (markedTowerStatTreeCached input cache).2.trees=
      some (markedTowerStatTreeCached input cache).1 := by
  unfold markedTowerStatTreeCached
  cases found : markedTowerSourceMemoFind input.rawKey cache.trees with
  | some table => exact found
  | none => exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_stat_tree_ENTIRE_cached_repeat
    (input : MarkedTowerStatTreeInput) (cache : MarkedTowerStatTreeContext) :
    markedTowerStatTreeCached input (markedTowerStatTreeCached input cache).2=markedTowerStatTreeCached input cache :=
  marked_tower_stat_tree_ENTIRE_cached_hit input _ _ (marked_tower_stat_tree_ENTIRE_cached_stored input cache)

theorem marked_tower_stat_tree_ENTIRE_cached_separate_zero_LRU
    (input : MarkedTowerStatTreeInput) (cache : MarkedTowerStatTreeContext) :
    (markedTowerStatTreeCached input cache).2.zeroCones=cache.zeroCones := by
  unfold markedTowerStatTreeCached
  cases found : markedTowerSourceMemoFind input.rawKey cache.trees <;> rfl

/-- On an actual tree miss, returned helper history and returned raw
dictionary are the outputs of the COMPLETE literal SOURCE-ONLY run. -/
theorem marked_tower_stat_tree_ENTIRE_cached_miss_actual_source
    (input : MarkedTowerStatTreeInput) (cache : MarkedTowerStatTreeContext)
    (miss : markedTowerSourceMemoFind input.rawKey cache.trees=none) :
    ∃ layers,MarkedTowerStatJointSourceRun
      ((finListing input.cones).elements.length+(finListing (input.physical+bitValue input.present)).elements.length+1)
      (finListing input.cones) input.focus.val
      (finListing ((finListing input.cones).elements.length+(finListing (input.physical+bitValue input.present)).elements.length+1)).elements
      (markedTowerStatSourceStartupArray (finListing input.cones) (finListing (input.physical+bitValue input.present))
        (markedTowerStatTreeReturn input.physical input.present)) cache.helpers [] layers
      (markedTowerStatTreeCached input cache).2.helpers (markedTowerStatTreeCached input cache).1 := by
  rw [markedTowerStatTreeCached,miss]
  exact ⟨_,marked_tower_stat_tree_ENTIRE_warm_actual_source_run
    (finListing input.cones) (finListing (input.physical+bitValue input.present))
    (layerEmptyPrefixPlan input.focus (markedTowerStatTreeReturn input.physical input.present)) rfl cache.helpers⟩

theorem marked_tower_stat_tree_ENTIRE_c0_cached_observation
    (physical : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatC0Key → Int) :
    markedTowerStatC0Observation slot (markedTowerStatC0Cached physical present cache).1 observe=
      markedTowerStatResultObservation slot (markedTowerStatC0TreeInput physical present).coldTable
        (fun key => observe (markedTowerStatC0FlattenKey key)) := by
  unfold markedTowerStatC0Cached
  cases found : markedTowerSourceMemoFind (physical+bitValue present,present) cache.zeroCones with
  | some table =>
    obtain ⟨other,otherPresent,same,helpers,exactTable⟩ := marked_tower_source_memo_ENTIRE_find _ _ _ cache.zeroModels _ found
    have flags : otherPresent=present := congrArg Prod.snd same
    subst otherPresent
    have counts : other=physical := by have total := congrArg Prod.fst same;omega
    subst other
    rw [exactTable,marked_tower_stat_tree_ENTIRE_c0_entries_observation]
    exact (Int.zero_add _).trans (marked_tower_stat_tree_ENTIRE_native_body_observation _ helpers slot _)
  | none =>
    rw [marked_tower_stat_tree_ENTIRE_c0_entries_observation]
    exact (Int.zero_add _).trans (marked_tower_stat_tree_ENTIRE_cached_observation _ cache slot _)

theorem marked_tower_stat_tree_ENTIRE_c0_cached_hit
    (physical : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) (table : MarkedTowerStatC0Table)
    (found : markedTowerSourceMemoFind (physical+bitValue present,present) cache.zeroCones=some table) :
    markedTowerStatC0Cached physical present cache=(table,cache) := by rw [markedTowerStatC0Cached,found]

theorem marked_tower_stat_tree_ENTIRE_c0_cached_stored
    (physical : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) :
    markedTowerSourceMemoFind (physical+bitValue present,present) (markedTowerStatC0Cached physical present cache).2.zeroCones=
      some (markedTowerStatC0Cached physical present cache).1 := by
  unfold markedTowerStatC0Cached
  cases found : markedTowerSourceMemoFind (physical+bitValue present,present) cache.zeroCones with
  | some table => exact found
  | none => exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_stat_tree_ENTIRE_c0_cached_repeat
    (physical : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) :
    markedTowerStatC0Cached physical present (markedTowerStatC0Cached physical present cache).2=
      markedTowerStatC0Cached physical present cache :=
  marked_tower_stat_tree_ENTIRE_c0_cached_hit physical present _ _ (marked_tower_stat_tree_ENTIRE_c0_cached_stored physical present cache)

/-- Zero-LRU misses call the REAL tree LRU and keep its returned
helper history/tree dictionary; only the separate zero-LRU store follows. -/
theorem marked_tower_stat_tree_ENTIRE_c0_miss_both_cache_histories
    (physical : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext)
    (miss : markedTowerSourceMemoFind (physical+bitValue present,present) cache.zeroCones=none) :
    let tree := markedTowerStatTreeCached (markedTowerStatC0TreeInput physical present) cache
    (markedTowerStatC0Cached physical present cache).1=markedTowerStatC0Entries tree.1 [] ∧
    (markedTowerStatC0Cached physical present cache).2.trees=tree.2.trees ∧
    (markedTowerStatC0Cached physical present cache).2.helpers=tree.2.helpers ∧
    (markedTowerStatC0Cached physical present cache).2.zeroCones=
      markedTowerSourceMemoStore (physical+bitValue present,present) (markedTowerStatC0Entries tree.1 []) cache.zeroCones := by
  dsimp only
  rw [markedTowerStatC0Cached,miss]
  refine ⟨rfl,rfl,rfl,?_⟩
  exact congrArg (markedTowerSourceMemoStore (physical+bitValue present,present) _)
    (marked_tower_stat_tree_ENTIRE_cached_separate_zero_LRU _ cache)

abbrev MarkedTowerStatTreeGraphEscape (input : MarkedTowerStatTreeInput) :=
  MarkedTowerStatOriginalGraphEscape (finListing input.cones) (finListing (input.physical+bitValue input.present))
    input.focus (fun _ => True) (markedTowerStatTreeReturn input.physical input.present)

noncomputable def MarkedTowerStatTreeInput.graphListing (input : MarkedTowerStatTreeInput) :
    FiniteListing (MarkedTowerStatTreeGraphEscape input) :=
  markedTowerStatOriginalGraphEscapeListing _ _ input.focus (fun _ => True) _

noncomputable def MarkedTowerStatTreeInput.graphComponent (input : MarkedTowerStatTreeInput)
    (physical : MarkedTowerStatTreeGraphEscape input) (slot : MarkedTowerStatResultSlot) : Int :=
  markedTowerStatOriginalEscapeComponent (finListing (input.physical+bitValue input.present))
    (markedTowerStatTreeReturn input.physical input.present)
    (layerAssemblyTrackedValues (finListing input.cones) (finListing (input.physical+bitValue input.present))
      physical.1.val.val (markedTowerStatTreeReturn input.physical input.present)) slot physical.2

/-- END-TO-END real tree LRU/native helper execution to ENTIRE
original graph/escape triple census. Hits return actual stored rows;
misses compute the genuine forward source with incoming warm helpers.
Every original graph, physical source, return pin and full key remains. -/
theorem marked_tower_stat_tree_ENTIRE_cached_original_graph_statistics
    (input : MarkedTowerStatTreeInput) (cache : MarkedTowerStatTreeContext)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatResultKey → Int) :
    markedTowerStatResultObservation slot (markedTowerStatTreeCached input cache).1 observe=
      (input.graphListing.elements.map (fun physical => input.graphComponent physical slot*
        observe (markedTowerStatOriginalGraphEscapeKey physical))).sum :=
  (marked_tower_stat_tree_ENTIRE_cached_observation input cache slot observe).trans
    (marked_tower_stat_future_ENTIRE_whole_source_graph_escape_population _ _ input.focus (fun _ => True) _
      (fun _ impossible => False.elim (impossible True.intro)) slot observe)

/-- Exact all-order ORIGINAL graph/output-fiber cardinality is retained
by the actual raw-key TREE LRU, including warm misses and stored hits. -/
theorem marked_tower_stat_tree_ENTIRE_cached_original_graph_fiber_count
    (input : MarkedTowerStatTreeInput) (cache : MarkedTowerStatTreeContext) (wanted : MarkedTowerStatResultKey) :
    markedTowerStatResultObservation none (markedTowerStatTreeCached input cache).1 (fun key => if key=wanted then 1 else 0)=
      (finiteCardinality ⟨subtypeListing input.graphListing (fun physical => markedTowerStatOriginalGraphEscapeKey physical=wanted)⟩ : Int) :=
  (marked_tower_stat_tree_ENTIRE_cached_observation input cache none (fun key => if key=wanted then 1 else 0)).trans
    (marked_tower_stat_future_ENTIRE_whole_source_original_graph_fiber_count _ _ input.focus (fun _ => True) _
      (fun _ impossible => False.elim (impossible True.intro)) wanted)

/-- ENTIRE actual zero-cone wrapper and its DISTINCT LRU retain all
three original graph statistics at the literal SIX-coordinate keys,
while preserving the genuine tree-cache/helper execution history. -/
theorem marked_tower_stat_tree_ENTIRE_c0_cached_original_graph_statistics
    (physical : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatC0Key → Int) :
    markedTowerStatC0Observation slot (markedTowerStatC0Cached physical present cache).1 observe=
      ((markedTowerStatC0TreeInput physical present).graphListing.elements.map (fun original =>
        (markedTowerStatC0TreeInput physical present).graphComponent original slot*
          observe (markedTowerStatC0FlattenKey (markedTowerStatOriginalGraphEscapeKey original)))).sum :=
  (marked_tower_stat_tree_ENTIRE_c0_cached_observation physical present cache slot observe).trans
    (marked_tower_stat_future_ENTIRE_whole_source_graph_escape_population _ _ (markedTowerStatC0TreeInput physical present).focus
      (fun _ => True) _ (fun _ impossible => False.elim (impossible True.intro)) slot
      (fun key => observe (markedTowerStatC0FlattenKey key)))

/-- Literal SIX-key zero-cone output has exact cardinality of the
ENTIRE independent ORIGINAL graph/escape fiber, at EVERY six-key.
The forced second coordinate zero is retained by the actual key map. -/
theorem marked_tower_stat_tree_ENTIRE_c0_cached_original_graph_fiber_count
    (physical : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) (wanted : MarkedTowerStatC0Key) :
    markedTowerStatC0Observation none (markedTowerStatC0Cached physical present cache).1 (fun key => if key=wanted then 1 else 0)=
      (finiteCardinality ⟨subtypeListing (markedTowerStatC0TreeInput physical present).graphListing
        (fun original => markedTowerStatC0FlattenKey (markedTowerStatOriginalGraphEscapeKey original)=wanted)⟩ : Int) := by
  have census := marked_tower_stat_tree_ENTIRE_c0_cached_original_graph_statistics physical present cache none
    (fun key => if key=wanted then 1 else 0)
  change _=((markedTowerStatC0TreeInput physical present).graphListing.elements.map (fun original =>
    1*(if markedTowerStatC0FlattenKey (markedTowerStatOriginalGraphEscapeKey original)=wanted then 1 else 0))).sum at census
  simp only [Int.one_mul] at census
  refine census.trans ?_
  have filtered := weighted_subtype_sum_integer (markedTowerStatC0TreeInput physical present).graphListing
    (fun original => markedTowerStatC0FlattenKey (markedTowerStatOriginalGraphEscapeKey original)=wanted) (fun _ => (1 : Int))
  exact filtered.symm.trans (finite_listing_ones_integer _)

theorem marked_tower_stat_tree_ENTIRE_actual_return_flag (physical : Nat) (present : Bool) :
    (markedTowerStatTreeReturn physical present).isSome=present := by cases present <;> rfl

/-- The original numeric call starts with exactly nf=ff-rflag and
its separately pending return, mass ONE and all EIGHT powers zero. -/
theorem marked_tower_stat_tree_ENTIRE_actual_numeric_startup
    (input : MarkedTowerStatTreeInput)
    (index : Fin ((finListing input.cones).elements.length+(finListing (input.physical+bitValue input.present)).elements.length+1)) :
    markedTowerStatSourceStartupArray (finListing input.cones) (finListing (input.physical+bitValue input.present))
      (markedTowerStatTreeReturn input.physical input.present) index=
      if index.val=0 then
        [((0,0,(0,0,0,0),(0,0,0,0),input.physical,if input.present then 1 else 0,0,0,0),
          (1,fun _ => 0,fun _ => 0))] else [] := by
  simp only [markedTowerStatSourceStartupArray,marked_tower_stat_tree_ENTIRE_actual_return_flag,
    fin_listing_length,Nat.add_sub_cancel]

/-- Actual generated DFS-tree caller, end-to-end: source fpred key,
ENTIRE original graph triple census, separate zero LRU, actual stored
returned raw dictionary and genuine repeat-hit behavior. The source
Cayley/shape-group/solve summation remains a separate outer interface. -/
theorem marked_tower_stat_tree_ENTIRE_generated_DFS_cached_original_graph_interface
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈markedTowerRefinedSourceLiteralShapes (c+1))
    (physical : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) :
    let input : MarkedTowerStatTreeInput := ⟨c,physical,present,markedTowerRefinedSourceLiteralDFSForest code generated⟩
    let run := markedTowerStatTreeCached input cache
    input.rawKey=(c,physical+bitValue present,present,List.ofFn (fun target : Fin c =>
      markedTowerRefinedSourcePredecessors (markedTowerRefinedSourceFocusDataArrays code).1 target.val)) ∧
    (∀ slot observe,markedTowerStatResultObservation slot run.1 observe=
      (input.graphListing.elements.map (fun original => input.graphComponent original slot*
        observe (markedTowerStatOriginalGraphEscapeKey original))).sum) ∧
    run.2.zeroCones=cache.zeroCones ∧
    markedTowerSourceMemoFind input.rawKey run.2.trees=some run.1 ∧
    markedTowerStatTreeCached input run.2=run := by
  dsimp only
  refine ⟨marked_tower_stat_tree_ENTIRE_generated_DFS_raw_key code generated physical present,?_,
    marked_tower_stat_tree_ENTIRE_cached_separate_zero_LRU _ cache,
    marked_tower_stat_tree_ENTIRE_cached_stored _ cache,
    marked_tower_stat_tree_ENTIRE_cached_repeat _ cache⟩
  exact marked_tower_stat_tree_ENTIRE_cached_original_graph_statistics _ cache

end ReducibleFlow.Formal

-- FR656: original full-profile statistical compression and actual complete labeled shape-group source census.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem marked_tower_stat_profile_ENTIRE_word_map_histogram
    {V : Type} (labels : List V) (key : V → Nat×Bool) (tag : Nat×Bool) :
    layerRefinedProductionClassHistogram (markedTowerRefinedWordClasses (labels.map key)) tag=
      selectionSize labels (fun vertex => key vertex=tag) := by
  rw [marked_tower_refined_word_ENTIRE_histogram]
  have kept : labels.filter (fun _ => true)=labels := List.filter_eq_self.mpr (fun _ _ => rfl)
  simpa only [kept,true_and] using
    marked_tower_refined_word_ENTIRE_filtered_count labels (fun _ => true) key tag

noncomputable def MarkedTowerStatTreeInput.graphFullWord (input : MarkedTowerStatTreeInput)
    (graph : MarkedTowerStatTreeGraphEscape input) : List (Nat×Bool) :=
  (finListing (input.physical+bitValue input.present)).elements.map (fun source =>
    levelFreeRefinedKey (finListing input.cones) (finListing (input.physical+bitValue input.present))
      graph.1.val.val graph.2.val (markedTowerStatTreeReturn input.physical input.present) source)

/-- Original PHYSICAL free profile: every ordinary original source,
its actual escaped degree and return-shot flag. The optional virtual
return is excluded by its actual identity, never by its degree tag. -/
noncomputable def MarkedTowerStatTreeInput.graphPhysicalWord (input : MarkedTowerStatTreeInput)
    (graph : MarkedTowerStatTreeGraphEscape input) : List (Nat×Bool) :=
  ((finListing (input.physical+bitValue input.present)).elements.filter (fun source =>
    decide (markedTowerStatTreeReturn input.physical input.present≠some source))).map (fun source =>
      levelFreeRefinedKey (finListing input.cones) (finListing (input.physical+bitValue input.present))
        graph.1.val.val graph.2.val (markedTowerStatTreeReturn input.physical input.present) source)

noncomputable def MarkedTowerStatTreeInput.graphFullOutput (input : MarkedTowerStatTreeInput)
    (graph : MarkedTowerStatTreeGraphEscape input) : LayerRefinedProductionOutputKey :=
  (levelAssemblyPlainKey (finListing input.cones) (finListing (input.physical+bitValue input.present)) graph.1.val.val
    (markedTowerStatTreeReturn input.physical input.present),markedTowerRefinedWordClasses (input.graphFullWord graph))

/-- Independent ORIGINAL graph/escape population as full literal
histogram rows. Each graph/escape appears ONCE with weight one. -/
noncomputable def MarkedTowerStatTreeInput.graphFullTable (input : MarkedTowerStatTreeInput) :
    FiniteWeightedTable LayerRefinedProductionOutputKey :=
  input.graphListing.elements.map (fun graph => (input.graphFullOutput graph,1))

theorem marked_tower_stat_profile_ENTIRE_original_full_histogram
    (input : MarkedTowerStatTreeInput) (graph : MarkedTowerStatTreeGraphEscape input) :
    layerRefinedProductionClassHistogram (input.graphFullOutput graph).2=
      levelAssemblyFullHistogram (finListing input.cones) (finListing (input.physical+bitValue input.present))
        graph.1.val.val (markedTowerStatTreeReturn input.physical input.present)
        ((layerAssemblyEscapeLabels _ _ _ _).forward graph.2) := by
  funext tag
  exact marked_tower_stat_profile_ENTIRE_word_map_histogram _ _ tag

theorem marked_tower_stat_profile_ENTIRE_original_physical_histogram
    (input : MarkedTowerStatTreeInput) (graph : MarkedTowerStatTreeGraphEscape input) :
    layerRefinedProductionClassHistogram (markedTowerRefinedWordClasses (input.graphPhysicalWord graph))=
      levelAssemblyPhysicalHistogram (finListing input.cones) (finListing (input.physical+bitValue input.present))
        graph.1.val.val (markedTowerStatTreeReturn input.physical input.present)
        ((layerAssemblyEscapeLabels _ _ _ _).forward graph.2) := by
  funext tag
  rw [marked_tower_refined_word_ENTIRE_histogram]
  exact (marked_tower_refined_word_ENTIRE_filtered_count _ _ _ tag).trans (by
    simp only [decide_eq_true_eq]
    rfl)

/-- The source removes exactly ONE mandatory virtual-return (1,false)
contribution and retains the ENTIRE original ordinary physical word.
An ordinary source with that same tag is not discarded from the census. -/
theorem marked_tower_stat_profile_ENTIRE_full_to_actual_physical_word
    (input : MarkedTowerStatTreeInput) (graph : MarkedTowerStatTreeGraphEscape input) :
    markedTowerRefinedPhysicalOutputWord input.present (input.graphFullOutput graph).2=
      (input.graphPhysicalWord graph).mergeSort markedTowerLevelRawChildLE := by
  apply marked_tower_refined_output_ENTIRE_physical_word input.physical input.present _ _
    (marked_tower_refined_word_sort_ENTIRE_idempotent _)
  rw [layer_refined_production_full_terminal_histogram,
    marked_tower_stat_profile_ENTIRE_original_full_histogram]
  have physical := marked_tower_stat_profile_ENTIRE_original_physical_histogram input graph
  have sorted : layerRefinedProductionClassHistogram
      (markedTowerRefinedWordClasses ((input.graphPhysicalWord graph).mergeSort markedTowerLevelRawChildLE))=
      layerRefinedProductionClassHistogram (markedTowerRefinedWordClasses (input.graphPhysicalWord graph)) := by
    funext tag
    rw [marked_tower_refined_word_ENTIRE_histogram,marked_tower_refined_word_ENTIRE_histogram]
    exact (List.mergeSort_perm _ _).count_eq tag
  rw [sorted,physical]
  have original := level_assembly_full_physical_histogram (finListing input.cones)
    (finListing (input.physical+bitValue input.present)) (fun _ => True) (markedTowerStatTreeReturn input.physical input.present)
    graph.1.val ((layerAssemblyEscapeLabels _ _ _ _).forward graph.2)
  refine original.trans ?_
  have returned := layer_refined_production_root_return_histogram (C:=Fin 0) input.physical (markedTowerStatTreeReturn input.physical input.present)
  rw [marked_tower_stat_tree_ENTIRE_actual_return_flag] at returned
  rw [returned]

/-- Full-histogram native query on the INDEPENDENT original graph
population, retaining every plain key, complete profile and escape. -/
theorem marked_tower_stat_profile_ENTIRE_original_graph_full_query
    (input : MarkedTowerStatTreeInput) (key : Nat×Nat×Bool) (classes : LayerRefinedProductionClasses) :
    weightedTableObservation input.graphFullTable (layerRefinedProductionEncodedOutputTest key classes)=
      fixedFocusAssemblyFullRefinedTable (finListing input.cones) (finListing (input.physical+bitValue input.present))
        input.focus (fun _ => True) (markedTowerStatTreeReturn input.physical input.present) key
        (layerRefinedProductionClassHistogram classes) := by
  unfold MarkedTowerStatTreeInput.graphFullTable weightedTableObservation
  simp only [List.map_map,Function.comp_def,Int.one_mul]
  change ((sigmaListing (fixedFocusLevelAssemblyListing (finListing input.cones) (finListing (input.physical+bitValue input.present))
    input.focus (fun _ => True) (markedTowerStatTreeReturn input.physical input.present))
    (fun assembly => layerTrackedEscapeListing (finListing (input.physical+bitValue input.present))
      (layerAssemblyTrackedValues (finListing input.cones) (finListing (input.physical+bitValue input.present))
        assembly.val.val (markedTowerStatTreeReturn input.physical input.present)))).elements.map
    (fun graph => layerRefinedProductionEncodedOutputTest key classes (input.graphFullOutput graph))).sum=_
  rw [weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro assembly _
  change _=fixedFocusAssemblyFullRefinedWeight _ _ _ _ _ key (layerRefinedProductionClassHistogram classes) assembly
  unfold fixedFocusAssemblyFullRefinedWeight
  by_cases plain : levelAssemblyPlainKey (finListing input.cones) (finListing (input.physical+bitValue input.present))
      assembly.val.val (markedTowerStatTreeReturn input.physical input.present)=key
  · rw [ite_eq_left plain]
    unfold levelAssemblyFullRefinedWeight
    apply weighted_sum_relabel_integer _ _ (layerAssemblyEscapeLabels _ _ _ _)
    intro escape
    rw [layer_refined_production_encoded_output_test]
    change (if (input.graphFullOutput ⟨assembly,escape⟩).1=key then
      if layerRefinedProductionClassHistogram (input.graphFullOutput ⟨assembly,escape⟩).2=
        layerRefinedProductionClassHistogram classes then 1 else 0 else 0)=_
    have samePlain : (input.graphFullOutput ⟨assembly,escape⟩).1=key := plain
    rw [ite_eq_left samePlain,marked_tower_stat_profile_ENTIRE_original_full_histogram]
  · rw [ite_eq_right plain]
    have zero : ∀ escape,layerRefinedProductionEncodedOutputTest key classes (input.graphFullOutput ⟨assembly,escape⟩)=0 := by
      intro escape
      exact ite_eq_right plain
    simp only [zero,sum_map_zero_integer]

/-- Existing refined native queries are exactly queries of the ENTIRE
independent original graph/escape full-profile table. -/
theorem marked_tower_stat_profile_ENTIRE_native_original_full_query
    (input : MarkedTowerStatTreeInput) (key : Nat×Nat×Bool) (classes : LayerRefinedProductionClasses) :
    weightedTableObservation (layerRefinedProductionPrunedMemoRootTable (finListing input.cones) input.focus.val input.physical input.present)
      (layerRefinedProductionEncodedOutputTest key classes)=
      weightedTableObservation input.graphFullTable (layerRefinedProductionEncodedOutputTest key classes) := by
  have native := layer_refined_production_encoded_full_fixed_focus (finListing input.cones)
    (finListing (input.physical+bitValue input.present)) input.focus (fun _ => True)
    (markedTowerStatTreeReturn input.physical input.present) (fun _ impossible => False.elim (impossible True.intro)) key classes
  simp only [fin_listing_length,marked_tower_stat_tree_ENTIRE_actual_return_flag,Nat.add_sub_cancel] at native
  exact native.trans (marked_tower_stat_profile_ENTIRE_original_graph_full_query input key classes).symm

/-- Arbitrary signed consumer of the COMPLETE physical degree/shot
word is preserved from the actual refined source dictionary to EVERY
independent original graph/escape. This derives the profile population. -/
theorem marked_tower_stat_profile_ENTIRE_refined_source_original_graph_word
    (input : MarkedTowerStatTreeInput) (consume : MarkedTowerRefinedShapeCellKey → Int) :
    weightedTableObservation (markedTowerRefinedSourceFocusDPTable input.focus input.physical input.present) consume=
      (input.graphListing.elements.map (fun graph =>
        consume ((input.graphFullOutput graph).1,(input.graphPhysicalWord graph).mergeSort markedTowerLevelRawChildLE))).sum := by
  unfold markedTowerRefinedSourceFocusDPTable
  rw [weighted_table_coalesce_observation,weighted_table_pushforward_observation]
  have original := marked_tower_refined_native_ENTIRE_full_query_observation_ext
    (layerRefinedProductionPrunedMemoRootTable (finListing input.cones) input.focus.val input.physical input.present)
    input.graphFullTable (marked_tower_stat_profile_ENTIRE_native_original_full_query input)
    (fun output => consume (output.1,markedTowerRefinedPhysicalOutputWord input.present output.2)) (by
      intro a b plain histogram
      exact congrArg consume (Prod.ext plain (marked_tower_refined_native_ENTIRE_physical_word_histogram_ext input.present a.2 b.2 histogram)))
  refine original.trans ?_
  simp only [weightedTableObservation,MarkedTowerStatTreeInput.graphFullTable,List.map_map,Function.comp_def,
    Int.one_mul,marked_tower_stat_profile_ENTIRE_full_to_actual_physical_word]

noncomputable def markedTowerStatProfileShotCount (word : List (Nat×Bool)) (shot : Bool) : Nat :=
  (word.map (fun tag => if tag.2=shot then 1 else 0)).sum

noncomputable def markedTowerStatProfileComponent (slot : MarkedTowerStatResultSlot) (word : List (Nat×Bool)) : Int :=
  match slot with
  | none => 1
  | some shot => (word.map (fun tag => if tag.2=shot then (3 : Int)^tag.1 else 0)).sum

noncomputable def markedTowerStatProfileKey (plain : Nat×Nat×Bool) (word : List (Nat×Bool)) : MarkedTowerStatResultKey :=
  ((plain.1,plain.2.1,bitValue plain.2.2),
    (markedTowerStatProfileShotCount word false,markedTowerStatProfileShotCount word true))

noncomputable def markedTowerStatProfileObserve (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatResultKey → Int)
    (cell : MarkedTowerRefinedShapeCellKey) : Int :=
  markedTowerStatProfileComponent slot cell.2*observe (markedTowerStatProfileKey cell.1 cell.2)

theorem marked_tower_stat_profile_ENTIRE_shot_count_permutation
    {first second : List (Nat×Bool)} (same : first.Perm second) (shot : Bool) :
    markedTowerStatProfileShotCount first shot=markedTowerStatProfileShotCount second shot :=
  permutation_sum_nat (same.map _)

theorem marked_tower_stat_profile_ENTIRE_component_permutation
    {first second : List (Nat×Bool)} (same : first.Perm second) (slot : MarkedTowerStatResultSlot) :
    markedTowerStatProfileComponent slot first=markedTowerStatProfileComponent slot second := by
  cases slot with
  | none => rfl
  | some shot => exact permutation_sum_integer (same.map _)

theorem marked_tower_stat_profile_ENTIRE_observe_permutation
    {first second : List (Nat×Bool)} (same : first.Perm second) (plain : Nat×Nat×Bool)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatResultKey → Int) :
    markedTowerStatProfileObserve slot observe (plain,first)=markedTowerStatProfileObserve slot observe (plain,second) := by
  unfold markedTowerStatProfileObserve markedTowerStatProfileKey
  rw [marked_tower_stat_profile_ENTIRE_component_permutation same,
    marked_tower_stat_profile_ENTIRE_shot_count_permutation same false,marked_tower_stat_profile_ENTIRE_shot_count_permutation same true]

/-- BOTH original shot populations are the exact two pairs of actual
four-class physical populations, independently of degree multiplicities. -/
theorem marked_tower_stat_profile_ENTIRE_original_input_shot_count
    {V : Type} (vertices : FiniteListing V) (tag : V → Nat×Bool) (shot : Bool) :
    markedTowerStatPhysicalInputCounts vertices tag (if shot then 2 else 0)+
      markedTowerStatPhysicalInputCounts vertices tag (if shot then 3 else 1)=
      (vertices.elements.map (fun source => if (tag source).2=shot then 1 else 0)).sum := by
  rw [marked_tower_stat_terminal_ENTIRE_input_count_word,marked_tower_stat_terminal_ENTIRE_input_count_word,←sum_map_add_weights]
  apply congrArg List.sum
  apply List.map_congr_left
  intro source _
  cases value : tag source with
  | mk degree shoots =>
    cases shot <;> cases shoots <;> by_cases zero : degree=0 <;>
      simp [markedTowerStatInputCategory,markedTowerStatCategoryIndex,zero,bitValue]

/-- Exact original physical source roster word, before sorting:
every retained label and its actual escaped degree/shot flag survives. -/
theorem marked_tower_stat_profile_ENTIRE_actual_source_roster_word
    (input : MarkedTowerStatTreeInput) (graph : MarkedTowerStatTreeGraphEscape input) :
    input.graphPhysicalWord graph=
      ((layerRefinedProductionPhysicalSourceListing (finListing (input.physical+bitValue input.present))
        (markedTowerStatTreeReturn input.physical input.present)).elements.map (fun source =>
          layerTrackedFreeKey (layerAssemblyTrackedValues (finListing input.cones)
            (finListing (input.physical+bitValue input.present)) graph.1.val.val
            (markedTowerStatTreeReturn input.physical input.present)) graph.2 source.val)) := by
  let frees := finListing (input.physical+bitValue input.present)
  let ret := markedTowerStatTreeReturn input.physical input.present
  let key := fun source => levelFreeRefinedKey (finListing input.cones) frees graph.1.val.val graph.2.val ret source
  have mapped := congrArg (fun labels => labels.map key) (subtypeVertices_values (fun source => ret≠some source) frees.elements)
  rw [List.map_map] at mapped
  symm
  change ((uniqueList (subtypeVertices (fun source => ret≠some source) frees.elements)).map _)=_
  rw [uniqueList_eq_of_nodup (subtypeVertices_nodup _ frees.nodup)]
  refine Eq.trans ?_ mapped
  apply List.map_congr_left
  intro source _
  exact layer_assembly_tracked_free_key (finListing input.cones) frees graph.1.val.val ret graph.2 source.val

theorem marked_tower_stat_profile_ENTIRE_original_shot_population
    (input : MarkedTowerStatTreeInput) (graph : MarkedTowerStatTreeGraphEscape input) (shot : Bool) :
    markedTowerStatProfileShotCount (input.graphPhysicalWord graph) shot=
      markedTowerStatPhysicalInputCounts (layerRefinedProductionPhysicalSourceListing
        (finListing (input.physical+bitValue input.present)) (markedTowerStatTreeReturn input.physical input.present))
        (layerRefinedProductionTrackedSourceTag (layerRefinedProductionPhysicalValues (markedTowerStatTreeReturn input.physical input.present)
          (layerAssemblyTrackedValues (finListing input.cones) (finListing (input.physical+bitValue input.present)) graph.1.val.val
            (markedTowerStatTreeReturn input.physical input.present)))) (if shot then 2 else 0)+
      markedTowerStatPhysicalInputCounts (layerRefinedProductionPhysicalSourceListing
        (finListing (input.physical+bitValue input.present)) (markedTowerStatTreeReturn input.physical input.present))
        (layerRefinedProductionTrackedSourceTag (layerRefinedProductionPhysicalValues (markedTowerStatTreeReturn input.physical input.present)
          (layerAssemblyTrackedValues (finListing input.cones) (finListing (input.physical+bitValue input.present)) graph.1.val.val
            (markedTowerStatTreeReturn input.physical input.present)))) (if shot then 3 else 1) := by
  rw [marked_tower_stat_profile_ENTIRE_actual_source_roster_word]
  unfold markedTowerStatProfileShotCount
  rw [List.map_map]
  let value := layerAssemblyTrackedValues (finListing input.cones) (finListing (input.physical+bitValue input.present))
    graph.1.val.val (markedTowerStatTreeReturn input.physical input.present)
  let vertices := layerRefinedProductionPhysicalSourceListing (finListing (input.physical+bitValue input.present))
    (markedTowerStatTreeReturn input.physical input.present)
  have counts := marked_tower_stat_profile_ENTIRE_original_input_shot_count vertices
    (layerRefinedProductionTrackedSourceTag (layerRefinedProductionPhysicalValues (markedTowerStatTreeReturn input.physical input.present) value)) shot
  refine Eq.trans ?_ counts.symm
  apply congrArg List.sum
  apply List.map_congr_left
  intro source _
  dsimp only [Function.comp_def]
  have flag : (layerTrackedFreeKey value graph.2 source.val).2=
      (layerRefinedProductionTrackedSourceTag (layerRefinedProductionPhysicalValues (markedTowerStatTreeReturn input.physical input.present) value) source).2 := by
    apply Bool.eq_iff_iff.mpr
    simp only [layerTrackedFreeKey,layerRefinedProductionTrackedSourceTag,layerRefinedProductionPhysicalValues,decide_eq_true_eq]
    exact ⟨fun positive => decide_eq_true positive,fun chosen => of_decide_eq_true chosen⟩
  by_cases hit : (layerRefinedProductionTrackedSourceTag (layerRefinedProductionPhysicalValues (markedTowerStatTreeReturn input.physical input.present) value) source).2=shot
  · rw [ite_eq_left (flag.trans hit),ite_eq_left hit]
  · rw [ite_eq_right (fun eq => hit (flag.symm.trans eq)),ite_eq_right hit]

theorem marked_tower_stat_profile_ENTIRE_return_direct_bit
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (data : LevelAssemblyData C F) (ret : Option F) :
    (layerAssemblyTrackedValues cones frees data ret).returnDirect=bitValue (levelAssemblyPlainKey cones frees data ret).2.2 := by
  cases ret <;> rfl

theorem marked_tower_stat_profile_ENTIRE_original_graph_key
    (input : MarkedTowerStatTreeInput) (graph : MarkedTowerStatTreeGraphEscape input) :
    markedTowerStatOriginalGraphEscapeKey graph=
      markedTowerStatProfileKey (input.graphFullOutput graph).1 (input.graphPhysicalWord graph) := by
  have noShot := marked_tower_stat_profile_ENTIRE_original_shot_population input graph false
  have shoots := marked_tower_stat_profile_ENTIRE_original_shot_population input graph true
  simp only [Bool.false_eq_true,ite_false,ite_true] at noShot shoots
  unfold markedTowerStatOriginalGraphEscapeKey markedTowerStatOriginalGraphResultKey markedTowerStatProfileKey
  dsimp only
  rw [←noShot,←shoots]
  apply Prod.ext
  · have plain := layer_assembly_tracked_plain_key (finListing input.cones) (finListing (input.physical+bitValue input.present))
      graph.1.val.val (markedTowerStatTreeReturn input.physical input.present)
    apply Prod.ext
    · exact congrArg (fun key : Nat×Nat×Bool => key.1) plain
    · apply Prod.ext
      · exact congrArg (fun key : Nat×Nat×Bool => key.2.1) plain
      · change (layerAssemblyTrackedValues (finListing input.cones) (finListing (input.physical+bitValue input.present))
          graph.1.val.val (markedTowerStatTreeReturn input.physical input.present)).returnDirect=
            bitValue (levelAssemblyPlainKey (finListing input.cones) (finListing (input.physical+bitValue input.present))
              graph.1.val.val (markedTowerStatTreeReturn input.physical input.present)).2.2
        exact marked_tower_stat_profile_ENTIRE_return_direct_bit _ _ _ _
  · rfl

theorem marked_tower_stat_profile_ENTIRE_original_graph_component
    (input : MarkedTowerStatTreeInput) (graph : MarkedTowerStatTreeGraphEscape input) (slot : MarkedTowerStatResultSlot) :
    input.graphComponent graph slot=markedTowerStatProfileComponent slot (input.graphPhysicalWord graph) := by
  cases slot with
  | none => rfl
  | some shot =>
    rw [marked_tower_stat_profile_ENTIRE_actual_source_roster_word]
    simp only [markedTowerStatProfileComponent,List.map_map,Function.comp_def]
    rfl

/-- Load-bearing full-profile/statistical compression: the ACTUAL
whole tree source and both its real caches retain all THREE original
graph statistics as weighted consumers of the ORIGINAL physical degree/
return-shot words. No profile population or desired quotient is assumed. -/
theorem marked_tower_stat_profile_ENTIRE_cached_tree_refined_source_compression
    (input : MarkedTowerStatTreeInput) (cache : MarkedTowerStatTreeContext)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatResultKey → Int) :
    markedTowerStatResultObservation slot (markedTowerStatTreeCached input cache).1 observe=
      weightedTableObservation (markedTowerRefinedSourceFocusDPTable input.focus input.physical input.present)
        (markedTowerStatProfileObserve slot observe) := by
  rw [marked_tower_stat_tree_ENTIRE_cached_original_graph_statistics,
    marked_tower_stat_profile_ENTIRE_refined_source_original_graph_word]
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  rw [marked_tower_stat_profile_ENTIRE_original_graph_component,
    marked_tower_stat_profile_ENTIRE_original_graph_key]
  exact (marked_tower_stat_profile_ENTIRE_observe_permutation (List.mergeSort_perm _ _) _ slot observe).symm

abbrev MarkedTowerStatShapeGroups := List (MarkedTowerRefinedSourceFourCounts×MarkedTowerStatResultTable)

noncomputable def markedTowerStatShapeRows (scale : Int) : MarkedTowerStatResultTable → MarkedTowerStatResultTable → MarkedTowerStatResultTable
  | [],prior => prior
  | entry::entries,prior => markedTowerStatShapeRows scale entries (markedTowerStatResultAdd entry.1 entry.2 scale prior)

noncomputable def markedTowerStatShapeGroupAdd (counts : MarkedTowerRefinedSourceFourCounts) (scale : Int)
    (table : MarkedTowerStatResultTable) : MarkedTowerStatShapeGroups → MarkedTowerStatShapeGroups
  | [] => [(counts,markedTowerStatShapeRows scale table [])]
  | group::groups => if group.1=counts then (counts,markedTowerStatShapeRows scale table group.2)::groups
      else group::markedTowerStatShapeGroupAdd counts scale table groups

def markedTowerStatShapeGroupsObservation (slot : MarkedTowerStatResultSlot) (groups : MarkedTowerStatShapeGroups)
    (observe : MarkedTowerRefinedSourceFourCounts×MarkedTowerStatResultKey → Int) : Int :=
  (groups.map (fun group => markedTowerStatResultObservation slot group.2 (fun key => observe (group.1,key)))).sum

theorem marked_tower_stat_shape_ENTIRE_rows_observation
    (scale : Int) (table prior : MarkedTowerStatResultTable) (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatResultKey → Int) :
    markedTowerStatResultObservation slot (markedTowerStatShapeRows scale table prior) observe=
      markedTowerStatResultObservation slot prior observe+scale*markedTowerStatResultObservation slot table observe := by
  induction table generalizing prior with
  | nil => simp only [markedTowerStatShapeRows,markedTowerStatResultObservation,List.map_nil,List.sum_nil,Int.mul_zero,Int.add_zero]
  | cons entry entries ih =>
    rw [markedTowerStatShapeRows,ih,marked_tower_stat_terminal_ENTIRE_result_add_observation]
    change _=markedTowerStatResultObservation slot prior observe+
      scale*(markedTowerStatResultComponent slot entry.2*observe entry.1+markedTowerStatResultObservation slot entries observe)
    rw [Int.mul_add,←Int.mul_assoc]
    omega

theorem marked_tower_stat_shape_ENTIRE_group_add_observation
    (counts : MarkedTowerRefinedSourceFourCounts) (scale : Int) (table : MarkedTowerStatResultTable)
    (prior : MarkedTowerStatShapeGroups) (slot : MarkedTowerStatResultSlot)
    (observe : MarkedTowerRefinedSourceFourCounts×MarkedTowerStatResultKey → Int) :
    markedTowerStatShapeGroupsObservation slot (markedTowerStatShapeGroupAdd counts scale table prior) observe=
      markedTowerStatShapeGroupsObservation slot prior observe+
        scale*markedTowerStatResultObservation slot table (fun key => observe (counts,key)) := by
  induction prior with
  | nil =>
    change markedTowerStatResultObservation slot (markedTowerStatShapeRows scale table []) (fun key => observe (counts,key))+0=0+_
    rw [marked_tower_stat_shape_ENTIRE_rows_observation]
    simp only [markedTowerStatResultObservation,List.map_nil,List.sum_nil,Int.zero_add,Int.add_zero]
  | cons group groups ih =>
    by_cases same : group.1=counts
    · rw [markedTowerStatShapeGroupAdd,ite_eq_left same]
      change markedTowerStatResultObservation slot (markedTowerStatShapeRows scale table group.2) (fun key => observe (counts,key))+
        markedTowerStatShapeGroupsObservation slot groups observe=_
      rw [marked_tower_stat_shape_ENTIRE_rows_observation]
      change _=(markedTowerStatResultObservation slot group.2 (fun key => observe (group.1,key))+
        markedTowerStatShapeGroupsObservation slot groups observe)+_
      rw [same]
      omega
    · rw [markedTowerStatShapeGroupAdd,ite_eq_right same]
      change markedTowerStatResultObservation slot group.2 (fun key => observe (group.1,key))+
        markedTowerStatShapeGroupsObservation slot (markedTowerStatShapeGroupAdd counts scale table groups) observe=_
      rw [ih]
      change _=(markedTowerStatResultObservation slot group.2 (fun key => observe (group.1,key))+
        markedTowerStatShapeGroupsObservation slot groups observe)+_
      omega

/-- Actual statistical shape iteration: shared focus-data query,
TREE LRU call, actual recursive aut query and its repeat-hit nlabel
query. All seven globals and BOTH statistical LRUs remain actual state. -/
noncomputable def markedTowerStatShapeCell {c : Nat}
    (code : MarkedTowerRefinedSourceLiteralShapeCode (c+1)) (physical : Nat) (present : Bool)
    (cache : MarkedTowerStatTreeContext) :
    (MarkedTowerRefinedSourceFourCounts×Nat×MarkedTowerStatResultTable×Nat)×MarkedTowerStatTreeContext :=
  let focused := markedTowerRefinedSourceLowerFocusData code.val cache.helpers.helpers.lower
  let afterFocus : MarkedTowerStatTreeContext := {cache with helpers:={cache.helpers with
    helpers:={cache.helpers.helpers with lower:=focused.2}}}
  let input : MarkedTowerStatTreeInput := ⟨c,physical,present,markedTowerRefinedSourceLiteralDFSForest code.val code.property⟩
  let tree := markedTowerStatTreeCached input afterFocus
  let aut := markedTowerRefinedSourceAutCached code.val tree.2.helpers.helpers.autos
  let repeated := markedTowerRefinedSourceAutCached code.val aut.2
  have models : MarkedTowerRefinedSourceAutModels repeated.2 := by
    change MarkedTowerRefinedSourceAutModels
      (markedTowerRefinedSourceAutCached code.val (markedTowerRefinedSourceAutCached code.val tree.2.helpers.helpers.autos).2).2
    rw [marked_tower_refined_source_aut_ENTIRE_cache_repeat]
    exact (marked_tower_refined_source_aut_ENTIRE_cache_execution code.val tree.2.helpers.helpers.autos tree.2.helpers.helpers.autModels).2
  let counts := focused.1.2
  let numerator := Factorial counts.1*Factorial counts.2.1*Factorial counts.2.2.1*Factorial counts.2.2.2
  ((counts,numerator/aut.1,tree.1,Factorial c/repeated.1),
    {tree.2 with helpers:={tree.2.helpers with
      helpers:={tree.2.helpers.helpers with autos:=repeated.2,autModels:=models}}})

theorem marked_tower_stat_shape_ENTIRE_cell_original_row
    {c : Nat} (code : MarkedTowerRefinedSourceLiteralShapeCode (c+1)) (physical : Nat) (present : Bool)
    (cache : MarkedTowerStatTreeContext) :
    let cell := markedTowerStatShapeCell code physical present cache
    let original := markedTowerRefinedSourceLiteralShapeRow code physical present
    cell.1.1=original.1 ∧ (cell.1.2.1 : Int)=original.2.1 ∧
    cell.1.2.2.2=Factorial c/markedTowerRefinedSourceAutValue code.val ∧
    ∀ slot observe,markedTowerStatResultObservation slot cell.1.2.2.1 observe=
      weightedTableObservation original.2.2 (markedTowerStatProfileObserve slot observe) := by
  let focused := markedTowerRefinedSourceLowerFocusData code.val cache.helpers.helpers.lower
  let afterFocus : MarkedTowerStatTreeContext := {cache with helpers:={cache.helpers with
    helpers:={cache.helpers.helpers with lower:=focused.2}}}
  let input : MarkedTowerStatTreeInput := ⟨c,physical,present,markedTowerRefinedSourceLiteralDFSForest code.val code.property⟩
  let tree := markedTowerStatTreeCached input afterFocus
  have aut := marked_tower_refined_source_aut_ENTIRE_cache_execution code.val tree.2.helpers.helpers.autos tree.2.helpers.helpers.autModels
  have focus := marked_tower_refined_source_lower_shape_ENTIRE_focus_data code.val cache.helpers.helpers.lower
  dsimp only [markedTowerStatShapeCell,markedTowerRefinedSourceLiteralShapeRow]
  rw [marked_tower_refined_source_aut_ENTIRE_cache_repeat]
  refine ⟨congrArg Prod.snd focus,?_,?_,?_⟩
  · rw [focus,aut.1]
  · rw [aut.1]
  · intro slot observe
    exact (marked_tower_stat_profile_ENTIRE_cached_tree_refined_source_compression input afterFocus slot observe).trans
      (marked_tower_refined_source_raw_ENTIRE_original_focus_DP_observation input.focus physical present
        (markedTowerStatProfileObserve slot observe)).symm

/-- Source tuple-order loop with actual returned tree/aut/helper
caches, triple dictionary writes and the genuine nlabel accumulator. -/
noncomputable def markedTowerStatShapeLoop (c physical : Nat) (present : Bool) :
    List (MarkedTowerRefinedSourceLiteralShapeCode (c+1)) → MarkedTowerStatShapeGroups → Nat → MarkedTowerStatTreeContext →
      (MarkedTowerStatShapeGroups×Nat)×MarkedTowerStatTreeContext
  | [],prior,nlabel,cache => ((prior,nlabel),cache)
  | code::codes,prior,nlabel,cache =>
    let cell := markedTowerStatShapeCell code physical present cache
    markedTowerStatShapeLoop c physical present codes
      (markedTowerStatShapeGroupAdd cell.1.1 (cell.1.2.1 : Int) cell.1.2.2.1 prior)
      (nlabel+cell.1.2.2.2) cell.2

theorem marked_tower_stat_shape_ENTIRE_loop_original_rows
    (c physical : Nat) (present : Bool) (codes : List (MarkedTowerRefinedSourceLiteralShapeCode (c+1)))
    (prior : MarkedTowerStatShapeGroups) (nlabel : Nat) (cache : MarkedTowerStatTreeContext)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerRefinedSourceFourCounts×MarkedTowerStatResultKey → Int) :
    let run := markedTowerStatShapeLoop c physical present codes prior nlabel cache
    markedTowerStatShapeGroupsObservation slot run.1.1 observe=
      markedTowerStatShapeGroupsObservation slot prior observe+
      (codes.map (fun code => (markedTowerRefinedSourceLiteralShapeRow code physical present).2.1*
        weightedTableObservation (markedTowerRefinedSourceLiteralShapeRow code physical present).2.2
          (markedTowerStatProfileObserve slot (fun key => observe ((markedTowerRefinedSourceLiteralShapeRow code physical present).1,key))))).sum ∧
    run.1.2=nlabel+(codes.map (fun code => Factorial c/markedTowerRefinedSourceAutValue code.val)).sum := by
  induction codes generalizing prior nlabel cache with
  | nil => exact ⟨by simp [markedTowerStatShapeLoop],by simp [markedTowerStatShapeLoop]⟩
  | cons code codes ih =>
    let cell := markedTowerStatShapeCell code physical present cache
    have row := marked_tower_stat_shape_ENTIRE_cell_original_row code physical present cache
    have rest := ih (markedTowerStatShapeGroupAdd cell.1.1 (cell.1.2.1 : Int) cell.1.2.2.1 prior)
      (nlabel+cell.1.2.2.2) cell.2
    change _ ∧ _
    change markedTowerStatShapeGroupsObservation slot (markedTowerStatShapeLoop c physical present codes
      (markedTowerStatShapeGroupAdd cell.1.1 (cell.1.2.1 : Int) cell.1.2.2.1 prior) (nlabel+cell.1.2.2.2) cell.2).1.1 observe=_ ∧ _
    refine ⟨?_,?_⟩
    · rw [rest.1,marked_tower_stat_shape_ENTIRE_group_add_observation]
      change _=markedTowerStatShapeGroupsObservation slot prior observe+(_+_)
      have value := row.2.2.2 slot (fun key => observe (cell.1.1,key))
      change markedTowerStatResultObservation slot cell.1.2.2.1 (fun key => observe (cell.1.1,key))=_ at value
      rw [value,row.1,row.2.1]
      exact Int.add_assoc _ _ _
    · change (markedTowerStatShapeLoop c physical present codes
        (markedTowerStatShapeGroupAdd cell.1.1 (cell.1.2.1 : Int) cell.1.2.2.1 prior) (nlabel+cell.1.2.2.2) cell.2).1.2=_
      rw [rest.2,row.2.2.1]
      simp only [List.map_cons,List.sum_cons,Nat.add_assoc]

/-- The actual cached source shape generator supplies its entire
literal tuple-sorted word, before ANY statistical tree call. -/
noncomputable def markedTowerStatPositiveShapeGroups (c physical : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) :
    (MarkedTowerStatShapeGroups×Nat)×MarkedTowerStatTreeContext :=
  let generated := markedTowerRefinedSourceLiteralReturnedCodes (c+1) cache.helpers.helpers.shapes cache.helpers.helpers.shapeModels
  have models := (marked_tower_refined_source_literal_DFS_ENTIRE_returned_codes (c+1) cache.helpers.helpers.shapes cache.helpers.helpers.shapeModels).2.1
  let afterGenerate : MarkedTowerStatTreeContext := {cache with helpers:={cache.helpers with
    helpers:={cache.helpers.helpers with shapes:=generated.2,shapeModels:=models}}}
  markedTowerStatShapeLoop c physical present generated.1 [] 0 afterGenerate

/-- ENTIRE statistical positive shape sum has the protected ORIGINAL
full-profile labeled/automorphism census under ALL three statistical
consumers. Every source shape, original profile and signed collision is
retained. nlabel is the ENTIRE original physical forest population. -/
theorem marked_tower_stat_shape_ENTIRE_positive_original_groups
    (c physical : Nat) (positive : 0<c) (present : Bool) (cache : MarkedTowerStatTreeContext)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerRefinedSourceFourCounts×MarkedTowerStatResultKey → Int) :
    let run := markedTowerStatPositiveShapeGroups c physical present cache
    markedTowerStatShapeGroupsObservation slot run.1.1 observe=
      markedTowerRefinedShapeGroupsObservation (markedTowerRefinedSourceLiteralGroups (c,physical+bitValue present,present))
        (fun pair => markedTowerStatProfileObserve slot (fun key => observe (pair.1,key)) pair.2) ∧
    run.1.2=(forestListing (finListing c)).elements.length := by
  let generated := markedTowerRefinedSourceLiteralReturnedCodes (c+1) cache.helpers.helpers.shapes cache.helpers.helpers.shapeModels
  have generation := marked_tower_refined_source_literal_DFS_ENTIRE_returned_codes (c+1) cache.helpers.helpers.shapes cache.helpers.helpers.shapeModels
  dsimp only [markedTowerStatPositiveShapeGroups]
  rw [generation.1]
  have loop := marked_tower_stat_shape_ENTIRE_loop_original_rows c physical present
    (markedTowerRefinedSourceLiteralShapeListing (c+1)).elements [] 0
    ({cache with helpers:={cache.helpers with helpers:={cache.helpers.helpers with
      shapes:=generated.2,shapeModels:=generation.2.1}}}) slot observe
  refine ⟨?_,?_⟩
  · rw [loop.1]
    unfold markedTowerRefinedSourceLiteralGroups
    rw [ite_eq_right (by omega),Nat.add_sub_cancel,marked_tower_refined_source_group_loop_ENTIRE_observation]
    simp only [markedTowerStatShapeGroupsObservation,markedTowerRefinedShapeGroupsObservation,List.map_nil,List.sum_nil,
      Int.zero_add,List.map_map,Function.comp_def]
  · rw [loop.2,Nat.zero_add,marked_tower_refined_source_literal_DFS_ENTIRE_nlabel_original_forests]

theorem marked_tower_stat_shape_ENTIRE_positive_Cayley_assertion
    (c physical : Nat) (positive : 0<c) (present : Bool) (cache : MarkedTowerStatTreeContext) :
    (markedTowerStatPositiveShapeGroups c physical present cache).1.2=(c+1)^(c-1) :=
  (marked_tower_stat_shape_ENTIRE_positive_original_groups c physical positive present cache none (fun _ => 0)).2.trans
    (marked_tower_pruefer_ENTIRE_original_forest_Cayley_count c positive)

/-- Exact statistical groups miss body. Zero cones call TREE directly,
not the separate flattened zero-cone LRU; positive cones run the entire
actual source shape generator, focus/aut helpers and tree-cache loop. -/
noncomputable def markedTowerStatShapeGroupsEngine (c physical : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) :
    MarkedTowerStatShapeGroups×MarkedTowerStatTreeContext :=
  if c=0 then
    let run := markedTowerStatTreeCached (markedTowerStatC0TreeInput physical present) cache
    ([((0,0,0,0),run.1)],run.2)
  else
    let run := markedTowerStatPositiveShapeGroups c physical present cache
    (run.1.1,run.2)

/-- Load-bearing COMPLETE native statistical shape-group census:
BOTH zero/positive source branches, tuple-sorted actual shapes, genuine
helper/tree-cache histories, ORIGINAL labeled automorphism factors and
ENTIRE full physical degree/shot words. ALL3/full-key observations equal
the protected ORIGINAL grouped physical profile census, with no desired
grammar, count callback or finite-prefix substitution. -/
theorem marked_tower_stat_shape_ENTIRE_engine_original_grouped_profile_census
    (c physical : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerRefinedSourceFourCounts×MarkedTowerStatResultKey → Int) :
    markedTowerStatShapeGroupsObservation slot (markedTowerStatShapeGroupsEngine c physical present cache).1 observe=
      markedTowerRefinedShapeGroupsObservation (markedTowerRefinedComputedShapeGroups (c,physical+bitValue present,present))
        (fun pair => markedTowerStatProfileObserve slot (fun key => observe (pair.1,key)) pair.2) := by
  have original := (marked_tower_refined_source_literal_solve_ENTIRE_groups_correct (c,physical+bitValue present,present)).2.2
    (fun pair => markedTowerStatProfileObserve slot (fun key => observe (pair.1,key)) pair.2)
  refine Eq.trans ?_ original
  by_cases zero : c=0
  · subst c
    simp only [markedTowerStatShapeGroupsEngine,ite_true,markedTowerRefinedSourceLiteralGroups,markedTowerRefinedSourceRawOuterGroupsSpec,
      markedTowerStatShapeGroupsObservation,markedTowerRefinedShapeGroupsObservation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Int.add_zero,Nat.add_sub_cancel]
    have compressed := marked_tower_stat_profile_ENTIRE_cached_tree_refined_source_compression
      (markedTowerStatC0TreeInput physical present) cache slot (fun key => observe ((0,0,0,0),key))
    have empty : (markedTowerStatC0TreeInput physical present).focus=
        markedTowerRefinedSourceDFSForest markedTowerRefinedSourceC0Shape.val markedTowerRefinedSourceC0Shape.property :=
      Subtype.ext (funext (fun source => Fin.elim0 source))
    exact compressed.trans ((marked_tower_refined_source_raw_ENTIRE_original_focus_DP_observation
      (markedTowerRefinedSourceDFSForest markedTowerRefinedSourceC0Shape.val markedTowerRefinedSourceC0Shape.property)
      physical present (markedTowerStatProfileObserve slot (fun key => observe ((0,0,0,0),key)))).trans
        (by rw [←empty];rfl)).symm
  · rw [markedTowerStatShapeGroupsEngine,ite_eq_right zero]
    exact (marked_tower_stat_shape_ENTIRE_positive_original_groups c physical (by omega) present cache slot observe).1

/-- Both ACTUAL source division assertions and the returned labeled
multiplier hold on every generated statistical shape iteration. Positivity
and exact quotient are DERIVED from original tree automorphisms. -/
theorem marked_tower_stat_shape_ENTIRE_cell_divmod_assertions
    {c : Nat} (code : MarkedTowerRefinedSourceLiteralShapeCode (c+1)) (physical : Nat) (present : Bool)
    (cache : MarkedTowerStatTreeContext) :
    let cell := markedTowerStatShapeCell code physical present cache
    let counts := cell.1.1
    let numerator := Factorial counts.1*Factorial counts.2.1*Factorial counts.2.2.1*Factorial counts.2.2.2
    let aut := markedTowerRefinedSourceAutValue code.val
    0<aut ∧ numerator%aut=0 ∧ Factorial c%aut=0 ∧
      (cell.1.2.1 : Int)=(layerFocusShapeNativeLabelMultiplicity (markedTowerRefinedSourceLiteralShapeToNative code).val : Int) := by
  have checked := marked_tower_refined_source_literal_DFS_ENTIRE_cached_multiplier code cache.helpers.helpers.lower
    cache.helpers.helpers.autos cache.helpers.helpers.autModels
  have focus := marked_tower_refined_source_lower_shape_ENTIRE_focus_data code.val cache.helpers.helpers.lower
  have aut := marked_tower_refined_source_aut_ENTIRE_cache_execution code.val cache.helpers.helpers.autos cache.helpers.helpers.autModels
  dsimp only at checked ⊢
  rw [focus,aut.1] at checked
  have row := marked_tower_stat_shape_ENTIRE_cell_original_row code physical present cache
  refine ⟨checked.1,?_,checked.2.2.2.1,?_⟩
  · rw [row.1]
    exact checked.2.1
  · exact row.2.1.trans (congrArg (fun n : Nat => (n : Int)) checked.2.2.1)

theorem marked_tower_stat_shape_ENTIRE_cell_zero_LRU_retained
    {c : Nat} (code : MarkedTowerRefinedSourceLiteralShapeCode (c+1)) (physical : Nat) (present : Bool)
    (cache : MarkedTowerStatTreeContext) :
    (markedTowerStatShapeCell code physical present cache).2.zeroCones=cache.zeroCones :=
  marked_tower_stat_tree_ENTIRE_cached_separate_zero_LRU _ _

theorem marked_tower_stat_shape_ENTIRE_loop_zero_LRU_retained
    (c physical : Nat) (present : Bool) (codes : List (MarkedTowerRefinedSourceLiteralShapeCode (c+1)))
    (prior : MarkedTowerStatShapeGroups) (nlabel : Nat) (cache : MarkedTowerStatTreeContext) :
    (markedTowerStatShapeLoop c physical present codes prior nlabel cache).2.zeroCones=cache.zeroCones := by
  induction codes generalizing prior nlabel cache with
  | nil => rfl
  | cons code codes ih =>
    change (markedTowerStatShapeLoop c physical present codes _ _ _).2.zeroCones=cache.zeroCones
    exact (ih _ _ _).trans (marked_tower_stat_shape_ENTIRE_cell_zero_LRU_retained code physical present cache)

/-- Statistical shape GROUPS never invoke or reset the distinct
flattened zero-cone LRU, even in their own unflattened c=0 branch. -/
theorem marked_tower_stat_shape_ENTIRE_engine_separate_zero_LRU
    (c physical : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) :
    (markedTowerStatShapeGroupsEngine c physical present cache).2.zeroCones=cache.zeroCones := by
  unfold markedTowerStatShapeGroupsEngine
  split
  · exact marked_tower_stat_tree_ENTIRE_cached_separate_zero_LRU _ cache
  · exact marked_tower_stat_shape_ENTIRE_loop_zero_LRU_retained _ _ _ _ _ _ _

end ReducibleFlow.Formal

-- FR657: complete original statistical solve compute/zero/error paths and genuine dictionary getter cardinalities.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev MarkedTowerStatSolveKey := MarkedTowerStatC0Key
abbrev MarkedTowerStatSolveTable := MarkedTowerStatC0Table

def markedTowerStatSolvePack (mask : Nat) (key : MarkedTowerStatResultKey) : MarkedTowerStatSolveKey :=
  (key.1.1,mask,key.1.2.1,key.1.2.2,key.2.1,key.2.2)

/-- Literal solve tuple addition: every signed component is updated;
existing keys retain position, and zero triples remain in the dictionary. -/
noncomputable def markedTowerStatSolveAdd (key : MarkedTowerStatSolveKey) (value : MarkedTowerStatResultValue) (scale : Int) :
    MarkedTowerStatSolveTable → MarkedTowerStatSolveTable
  | [] => [(key,markedTowerStatResultMerge scale (0,0,0) value)]
  | entry::entries => if entry.1=key then (key,markedTowerStatResultMerge scale entry.2 value)::entries
      else entry::markedTowerStatSolveAdd key value scale entries

noncomputable def markedTowerStatSolveRows (mask : Nat) (scale : Int) :
    MarkedTowerStatResultTable → MarkedTowerStatSolveTable → MarkedTowerStatSolveTable
  | [],prior => prior
  | entry::entries,prior => markedTowerStatSolveRows mask scale entries
      (markedTowerStatSolveAdd (markedTowerStatSolvePack mask entry.1) entry.2 scale prior)

/-- Original SIGNED cin/cout guards and exact comb pair. Actual masks
come from the same prescribed-size source mask LRU as the refined port. -/
noncomputable def markedTowerStatSolveMaskFactor (c allowed : Nat) (counts : MarkedTowerRefinedSourceFourCounts) (mask : Nat) : Int :=
  markedTowerRefinedSourceSignedMaskFactor (fun i : Fin c => allowed.testBit i.val) (fun i => mask.testBit i.val) counts

noncomputable def markedTowerStatSolveMasks (c allowed : Nat) (counts : MarkedTowerRefinedSourceFourCounts)
    (cell : MarkedTowerStatResultTable) : List Nat → MarkedTowerStatSolveTable → MarkedTowerStatSolveTable
  | [],prior => prior
  | mask::masks,prior =>
    let coefficient := markedTowerStatSolveMaskFactor c allowed counts mask
    let next := if coefficient=0 then prior else markedTowerStatSolveRows mask coefficient cell prior
    markedTowerStatSolveMasks c allowed counts cell masks next

noncomputable def markedTowerStatSolveGroups (c allowed : Nat) : MarkedTowerStatShapeGroups → MarkedTowerStatSolveTable →
    MarkedTowerStatTreeContext → MarkedTowerStatSolveTable×MarkedTowerStatTreeContext
  | [],prior,cache => (prior,cache)
  | group::groups,prior,cache =>
    let masks := markedTowerRefinedSourceLowerMasks c (group.1.2.2.1+group.1.2.2.2) cache.helpers.helpers.lower
    let table := markedTowerStatSolveMasks c allowed group.1 group.2 masks.1 prior
    let next : MarkedTowerStatTreeContext := {cache with helpers:={cache.helpers with
      helpers:={cache.helpers.helpers with lower:=masks.2}}}
    markedTowerStatSolveGroups c allowed groups table next

def markedTowerStatSolveObservation (slot : MarkedTowerStatResultSlot) (table : MarkedTowerStatSolveTable)
    (observe : MarkedTowerStatSolveKey → Int) : Int := markedTowerStatC0Observation slot table observe

noncomputable def markedTowerStatSolveGroupObserve (c allowed : Nat) (observe : MarkedTowerStatSolveKey → Int)
    (pair : MarkedTowerRefinedSourceFourCounts×MarkedTowerStatResultKey) : Int :=
  ((markedTowerRefinedSourceMasksOfSize c (pair.1.2.2.1+pair.1.2.2.2)).map (fun mask =>
    markedTowerStatSolveMaskFactor c allowed pair.1 mask*observe (markedTowerStatSolvePack mask pair.2))).sum

theorem marked_tower_stat_solve_ENTIRE_add_observation
    (key : MarkedTowerStatSolveKey) (value : MarkedTowerStatResultValue) (scale : Int) (table : MarkedTowerStatSolveTable)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatSolveKey → Int) :
    markedTowerStatSolveObservation slot (markedTowerStatSolveAdd key value scale table) observe=
      markedTowerStatSolveObservation slot table observe+scale*markedTowerStatResultComponent slot value*observe key := by
  induction table with
  | nil =>
    change markedTowerStatResultComponent slot (markedTowerStatResultMerge scale (0,0,0) value)*observe key+0=
      0+scale*markedTowerStatResultComponent slot value*observe key
    rw [marked_tower_stat_terminal_ENTIRE_result_merge_component]
    have zero : markedTowerStatResultComponent slot (0,0,0)=0 := by cases slot with | none => rfl | some shot => cases shot <;> rfl
    rw [zero,Int.zero_add,Int.zero_add,Int.add_zero]
  | cons entry entries ih =>
    by_cases same : entry.1=key
    · rw [markedTowerStatSolveAdd,ite_eq_left same]
      change markedTowerStatResultComponent slot (markedTowerStatResultMerge scale entry.2 value)*observe key+
          markedTowerStatSolveObservation slot entries observe=
        (markedTowerStatResultComponent slot entry.2*observe entry.1+markedTowerStatSolveObservation slot entries observe)+
          scale*markedTowerStatResultComponent slot value*observe key
      rw [marked_tower_stat_terminal_ENTIRE_result_merge_component,same,Int.add_mul]
      omega
    · rw [markedTowerStatSolveAdd,ite_eq_right same]
      change markedTowerStatResultComponent slot entry.2*observe entry.1+
          markedTowerStatSolveObservation slot (markedTowerStatSolveAdd key value scale entries) observe=_
      rw [ih]
      change _=(markedTowerStatResultComponent slot entry.2*observe entry.1+markedTowerStatSolveObservation slot entries observe)+_
      omega

theorem marked_tower_stat_solve_ENTIRE_rows_observation
    (mask : Nat) (scale : Int) (cell : MarkedTowerStatResultTable) (prior : MarkedTowerStatSolveTable)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatSolveKey → Int) :
    markedTowerStatSolveObservation slot (markedTowerStatSolveRows mask scale cell prior) observe=
      markedTowerStatSolveObservation slot prior observe+
        scale*markedTowerStatResultObservation slot cell (fun key => observe (markedTowerStatSolvePack mask key)) := by
  induction cell generalizing prior with
  | nil => simp only [markedTowerStatSolveRows,markedTowerStatResultObservation,List.map_nil,List.sum_nil,Int.mul_zero,Int.add_zero]
  | cons entry entries ih =>
    rw [markedTowerStatSolveRows,ih,marked_tower_stat_solve_ENTIRE_add_observation]
    change _=markedTowerStatSolveObservation slot prior observe+scale*
      (markedTowerStatResultComponent slot entry.2*observe (markedTowerStatSolvePack mask entry.1)+
        markedTowerStatResultObservation slot entries (fun key => observe (markedTowerStatSolvePack mask key)))
    rw [Int.mul_add,←Int.mul_assoc]
    omega

theorem marked_tower_stat_solve_ENTIRE_masks_observation
    (c allowed : Nat) (counts : MarkedTowerRefinedSourceFourCounts) (cell : MarkedTowerStatResultTable)
    (masks : List Nat) (prior : MarkedTowerStatSolveTable) (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatSolveKey → Int) :
    markedTowerStatSolveObservation slot (markedTowerStatSolveMasks c allowed counts cell masks prior) observe=
      markedTowerStatSolveObservation slot prior observe+
      (masks.map (fun mask => markedTowerStatSolveMaskFactor c allowed counts mask*
        markedTowerStatResultObservation slot cell (fun key => observe (markedTowerStatSolvePack mask key)))).sum := by
  induction masks generalizing prior with
  | nil => simp only [markedTowerStatSolveMasks,List.map_nil,List.sum_nil,Int.add_zero]
  | cons mask masks ih =>
    dsimp only [markedTowerStatSolveMasks]
    rw [ih]
    by_cases zero : markedTowerStatSolveMaskFactor c allowed counts mask=0
    · rw [ite_eq_left zero]
      simp only [List.map_cons,List.sum_cons,zero,Int.zero_mul,Int.zero_add]
    · rw [ite_eq_right zero,marked_tower_stat_solve_ENTIRE_rows_observation]
      exact Int.add_assoc _ _ _

/-- ALL actual cached masks and source rows, with their actual helper
state, form one signed linear consumer of the complete group dictionary. -/
theorem marked_tower_stat_solve_ENTIRE_groups_observation
    (c allowed : Nat) (groups : MarkedTowerStatShapeGroups) (prior : MarkedTowerStatSolveTable)
    (cache : MarkedTowerStatTreeContext) (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatSolveKey → Int) :
    markedTowerStatSolveObservation slot (markedTowerStatSolveGroups c allowed groups prior cache).1 observe=
      markedTowerStatSolveObservation slot prior observe+
      markedTowerStatShapeGroupsObservation slot groups (markedTowerStatSolveGroupObserve c allowed observe) := by
  induction groups generalizing prior cache with
  | nil => simp only [markedTowerStatSolveGroups,markedTowerStatShapeGroupsObservation,List.map_nil,List.sum_nil,Int.add_zero]
  | cons group groups ih =>
    dsimp only [markedTowerStatSolveGroups]
    rw [ih,marked_tower_stat_solve_ENTIRE_masks_observation,marked_tower_refined_source_lower_shape_ENTIRE_masks]
    change (_+_)+_=markedTowerStatSolveObservation slot prior observe+
      (markedTowerStatResultObservation slot group.2 (fun key => markedTowerStatSolveGroupObserve c allowed observe (group.1,key))+
        markedTowerStatShapeGroupsObservation slot groups (markedTowerStatSolveGroupObserve c allowed observe))
    have exchange : markedTowerStatResultObservation slot group.2
        (fun key => markedTowerStatSolveGroupObserve c allowed observe (group.1,key))=
        ((markedTowerRefinedSourceMasksOfSize c (group.1.2.2.1+group.1.2.2.2)).map (fun mask =>
          markedTowerStatSolveMaskFactor c allowed group.1 mask*
            markedTowerStatResultObservation slot group.2 (fun key => observe (markedTowerStatSolvePack mask key)))).sum := by
      unfold markedTowerStatResultObservation markedTowerStatSolveGroupObserve
      simp only [←sum_map_mul_left_integer]
      rw [sum_map_exchange_integer]
      apply congrArg List.sum
      apply List.map_congr_left
      intro mask _
      apply congrArg List.sum
      apply List.map_congr_left
      intro entry _
      exact Int.mul_left_comm _ _ _
    rw [exchange]
    exact Int.add_assoc _ _ _

noncomputable def markedTowerStatRefinedSolveKey (output : MarkedTowerRefinedAssemblyRawKey) : MarkedTowerStatSolveKey :=
  (output.1,output.2.1,output.2.2.1,bitValue output.2.2.2.1,
    markedTowerStatProfileShotCount output.2.2.2.2 false,markedTowerStatProfileShotCount output.2.2.2.2 true)

noncomputable def markedTowerStatRefinedSolveObserve (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatSolveKey → Int)
    (output : MarkedTowerRefinedAssemblyRawKey) : Int :=
  markedTowerStatProfileComponent slot output.2.2.2.2*observe (markedTowerStatRefinedSolveKey output)

theorem marked_tower_stat_solve_ENTIRE_original_integer_mask_cell
    (c allowed : Nat) (group : MarkedTowerRefinedSourceFourCounts×FiniteWeightedTable MarkedTowerRefinedShapeCellKey) (mask : Nat)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatSolveKey → Int) :
    weightedTableObservation (markedTowerRefinedSourceIntegerMaskCell c allowed group mask) (markedTowerStatRefinedSolveObserve slot observe)=
      markedTowerStatSolveMaskFactor c allowed group.1 mask*
        weightedTableObservation group.2 (markedTowerStatProfileObserve slot (fun key => observe (markedTowerStatSolvePack mask key))) := by
  unfold markedTowerRefinedSourceIntegerMaskCell
  change (weightedTableObservation (if markedTowerStatSolveMaskFactor c allowed group.1 mask=0 then [] else _) _)=_
  by_cases zero : markedTowerStatSolveMaskFactor c allowed group.1 mask=0
  · rw [ite_eq_left zero,zero]
    simp only [weightedTableObservation,List.map_nil,List.sum_nil,Int.zero_mul]
  · rw [ite_eq_right zero,weighted_table_scale_observation,weighted_table_pushforward_observation]
    rfl

/-- The exact original combination-mask solve is the SAME complete
linear consumer of full ORIGINAL profile cells as the triple solve. -/
theorem marked_tower_stat_solve_ENTIRE_original_refined_group_consumer
    (c allowed : Nat) (groups : MarkedTowerRefinedShapeGroups) (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatSolveKey → Int) :
    weightedTableObservation (markedTowerRefinedSourceCombinationSolve c allowed groups) (markedTowerStatRefinedSolveObserve slot observe)=
      markedTowerRefinedShapeGroupsObservation groups
        (fun pair => markedTowerStatProfileObserve slot (fun key => markedTowerStatSolveGroupObserve c allowed observe (pair.1,key)) pair.2) := by
  unfold markedTowerRefinedSourceCombinationSolve
  rw [weighted_table_coalesce_observation]
  unfold markedTowerRefinedSourceCombinationSolveRows
  rw [marked_tower_source_table_ENTIRE_flatMap_observation]
  unfold markedTowerRefinedShapeGroupsObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro group _
  rw [marked_tower_source_table_ENTIRE_flatMap_observation]
  have cells := congrArg List.sum (List.map_congr_left (fun mask (_ : mask∈markedTowerRefinedSourceMasksOfSize c (group.1.2.2.1+group.1.2.2.2)) =>
    marked_tower_stat_solve_ENTIRE_original_integer_mask_cell c allowed group mask slot observe))
  refine cells.trans ?_
  symm
  unfold weightedTableObservation markedTowerStatProfileObserve markedTowerStatSolveGroupObserve
  simp only [←sum_map_mul_left_integer]
  rw [sum_map_exchange_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro mask _
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  simp only [Int.mul_left_comm]

/-- Genuine statistical solve miss body: actual complete shape engine,
then actual stored groups/masks/rows with immediately incoming helpers. -/
noncomputable def markedTowerStatSolveEngine (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) :
    MarkedTowerStatSolveTable×MarkedTowerStatTreeContext :=
  let groups := markedTowerStatShapeGroupsEngine c physical present cache
  markedTowerStatSolveGroups c allowed groups.1 [] groups.2

/-- The ACTUAL whole statistical solve is the protected original
full-profile solve under the derived ALL3/full-key compression. No
statistical grammar, desired cell family or correctness callback is given. -/
theorem marked_tower_stat_solve_ENTIRE_engine_original_refined_solve
    (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatSolveKey → Int) :
    markedTowerStatSolveObservation slot (markedTowerStatSolveEngine c physical allowed present cache).1 observe=
      weightedTableObservation
        (markedTowerRefinedSourceCombinationSolve c allowed (markedTowerRefinedComputedShapeGroups (c,physical+bitValue present,present)))
        (markedTowerStatRefinedSolveObserve slot observe) := by
  unfold markedTowerStatSolveEngine
  rw [marked_tower_stat_solve_ENTIRE_groups_observation]
  change 0+_= _
  rw [Int.zero_add,marked_tower_stat_shape_ENTIRE_engine_original_grouped_profile_census]
  exact (marked_tower_stat_solve_ENTIRE_original_refined_group_consumer c allowed _ slot observe).symm

/-- ENTIRE ORIGINAL level-assembly/escape census of the actual native
statistical solve: all physical labels, original portal permissions,
return pin, every full six-coordinate output key and ALL3 statistics. -/
theorem marked_tower_stat_solve_ENTIRE_engine_original_physical_census
    (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatSolveKey → Int) :
    markedTowerStatSolveObservation slot (markedTowerStatSolveEngine c physical allowed present cache).1 observe=
      ((levelAssemblyListing (finListing c) (finListing (physical+bitValue present))
        (fun i => allowed.testBit i.val=true) (markedTowerStatTreeReturn physical present)).elements.map
        (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing (physical+bitValue present)) assembly.val
          (markedTowerStatTreeReturn physical present)).elements.map (fun escape =>
            markedTowerStatRefinedSolveObserve slot observe
              (markedTowerAssemblyPhysicalRefinedRawKey assembly.val (markedTowerStatTreeReturn physical present) escape))).sum)).sum := by
  rw [marked_tower_stat_solve_ENTIRE_engine_original_refined_solve]
  have original := marked_tower_refined_source_combinations_ENTIRE_original_physical_census c (physical+bitValue present) allowed
    (markedTowerStatTreeReturn physical present) (markedTowerRefinedComputedShapeGroups (c,physical+bitValue present,present))
    (by simpa only [marked_tower_stat_tree_ENTIRE_actual_return_flag] using
      marked_tower_refined_shape_cache_ENTIRE_computed_groups_correct (c,physical+bitValue present,present))
    (markedTowerStatRefinedSolveObserve slot observe)
  simpa only [marked_tower_stat_tree_ENTIRE_actual_return_flag] using original

theorem marked_tower_stat_solve_ENTIRE_add_key_order
    (key : MarkedTowerStatSolveKey) (value : MarkedTowerStatResultValue) (scale : Int) (table : MarkedTowerStatSolveTable) :
    (markedTowerStatSolveAdd key value scale table).map Prod.fst=
      if key∈table.map Prod.fst then table.map Prod.fst else table.map Prod.fst++[key] := by
  induction table with
  | nil => simp [markedTowerStatSolveAdd]
  | cons entry entries ih =>
    by_cases same : entry.1=key
    · simp [markedTowerStatSolveAdd,same]
    · rw [markedTowerStatSolveAdd,ite_eq_right same,List.map_cons,ih]
      by_cases present : key∈entries.map Prod.fst <;> simp [Ne.symm same,present]

theorem marked_tower_stat_solve_ENTIRE_add_unique
    (key : MarkedTowerStatSolveKey) (value : MarkedTowerStatResultValue) (scale : Int) (table : MarkedTowerStatSolveTable)
    (unique : (table.map Prod.fst).Nodup) : ((markedTowerStatSolveAdd key value scale table).map Prod.fst).Nodup := by
  rw [marked_tower_stat_solve_ENTIRE_add_key_order]
  by_cases present : key∈table.map Prod.fst
  · rw [ite_eq_left present];exact unique
  · rw [ite_eq_right present]
    apply List.nodup_append.mpr
    refine ⟨unique,by simp,?_⟩
    intro a member b last same
    have selected : b=key := List.mem_singleton.mp last
    exact present ((same.trans selected) ▸ member)

theorem marked_tower_stat_solve_ENTIRE_rows_unique
    (mask : Nat) (scale : Int) (cell : MarkedTowerStatResultTable) (prior : MarkedTowerStatSolveTable)
    (unique : (prior.map Prod.fst).Nodup) : ((markedTowerStatSolveRows mask scale cell prior).map Prod.fst).Nodup := by
  induction cell generalizing prior with
  | nil => exact unique
  | cons entry entries ih => exact ih _ (marked_tower_stat_solve_ENTIRE_add_unique _ _ _ prior unique)

theorem marked_tower_stat_solve_ENTIRE_masks_unique
    (c allowed : Nat) (counts : MarkedTowerRefinedSourceFourCounts) (cell : MarkedTowerStatResultTable)
    (masks : List Nat) (prior : MarkedTowerStatSolveTable) (unique : (prior.map Prod.fst).Nodup) :
    ((markedTowerStatSolveMasks c allowed counts cell masks prior).map Prod.fst).Nodup := by
  induction masks generalizing prior with
  | nil => exact unique
  | cons mask masks ih =>
    dsimp only [markedTowerStatSolveMasks]
    apply ih
    split
    · exact unique
    · exact marked_tower_stat_solve_ENTIRE_rows_unique _ _ cell prior unique

theorem marked_tower_stat_solve_ENTIRE_groups_unique
    (c allowed : Nat) (groups : MarkedTowerStatShapeGroups) (prior : MarkedTowerStatSolveTable)
    (cache : MarkedTowerStatTreeContext) (unique : (prior.map Prod.fst).Nodup) :
    (((markedTowerStatSolveGroups c allowed groups prior cache).1).map Prod.fst).Nodup := by
  induction groups generalizing prior cache with
  | nil => exact unique
  | cons group groups ih =>
    dsimp only [markedTowerStatSolveGroups]
    apply ih
    exact marked_tower_stat_solve_ENTIRE_masks_unique _ _ _ _ _ prior unique

theorem marked_tower_stat_solve_ENTIRE_engine_unique
    (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) :
    (((markedTowerStatSolveEngine c physical allowed present cache).1).map Prod.fst).Nodup :=
  marked_tower_stat_solve_ENTIRE_groups_unique _ _ _ [] _ List.nodup_nil

noncomputable def markedTowerStatSolveGet (wanted : MarkedTowerStatSolveKey) (table : MarkedTowerStatSolveTable) :
    MarkedTowerStatResultValue := (markedTowerSourceMemoFind wanted table).getD (0,0,0)

theorem marked_tower_stat_solve_ENTIRE_absent_observation
    (table : MarkedTowerStatSolveTable) (wanted : MarkedTowerStatSolveKey) (absent : wanted∉table.map Prod.fst)
    (slot : MarkedTowerStatResultSlot) :
    markedTowerStatSolveObservation slot table (fun key => if key=wanted then 1 else 0)=0 := by
  unfold markedTowerStatSolveObservation markedTowerStatC0Observation
  have zero : table.map (fun entry => markedTowerStatResultComponent slot entry.2*(if entry.1=wanted then 1 else 0))=
      table.map (fun _ => (0 : Int)) := by
    apply List.map_congr_left
    intro entry member
    have different : entry.1≠wanted := fun same => absent (same ▸ List.mem_map.mpr ⟨entry,member,rfl⟩)
    rw [ite_eq_right different,Int.mul_zero]
  rw [zero,sum_map_zero_integer]

/-- Native dictionary GET, including absent-zero behavior, is joined
to the proved whole graph observation using its REAL unique key invariant. -/
theorem marked_tower_stat_solve_ENTIRE_get_observation
    (table : MarkedTowerStatSolveTable) (unique : (table.map Prod.fst).Nodup)
    (wanted : MarkedTowerStatSolveKey) (slot : MarkedTowerStatResultSlot) :
    markedTowerStatSolveObservation slot table (fun key => if key=wanted then 1 else 0)=
      markedTowerStatResultComponent slot (markedTowerStatSolveGet wanted table) := by
  induction table with
  | nil => cases slot with | none => rfl | some shot => cases shot <;> rfl
  | cons entry entries ih =>
    have valid := List.nodup_cons.mp unique
    by_cases same : entry.1=wanted
    · have absent : wanted∉entries.map Prod.fst := by rw [←same];exact valid.1
      have zero := marked_tower_stat_solve_ENTIRE_absent_observation entries wanted absent slot
      change markedTowerStatResultComponent slot entry.2*(if entry.1=wanted then 1 else 0)+
        markedTowerStatSolveObservation slot entries (fun key => if key=wanted then 1 else 0)=_
      rw [ite_eq_left same,Int.mul_one,zero,Int.add_zero]
      unfold markedTowerStatSolveGet
      rw [markedTowerSourceMemoFind,ite_eq_left same]
      rfl
    · change markedTowerStatResultComponent slot entry.2*(if entry.1=wanted then 1 else 0)+
        markedTowerStatSolveObservation slot entries (fun key => if key=wanted then 1 else 0)=_
      rw [ite_eq_right same,Int.mul_zero,Int.zero_add,ih valid.2]
      unfold markedTowerStatSolveGet
      rw [markedTowerSourceMemoFind,ite_eq_right same]

theorem marked_tower_stat_solve_ENTIRE_c0_add_compatibility
    (key : MarkedTowerStatSolveKey) (value : MarkedTowerStatResultValue) (table : MarkedTowerStatSolveTable) :
    markedTowerStatSolveAdd key value 1 table=markedTowerStatC0Add key value table := by
  induction table with
  | nil => rfl
  | cons entry entries ih =>
    simp only [markedTowerStatSolveAdd,markedTowerStatC0Add]
    split
    · rfl
    · exact congrArg (List.cons entry) ih

theorem marked_tower_stat_solve_ENTIRE_c0_rows_compatibility
    (table : MarkedTowerStatResultTable) (prior : MarkedTowerStatSolveTable) :
    markedTowerStatSolveRows 0 1 table prior=markedTowerStatC0Entries table prior := by
  induction table generalizing prior with
  | nil => rfl
  | cons entry entries ih =>
    rw [markedTowerStatSolveRows,markedTowerStatC0Entries,ih,marked_tower_stat_solve_ENTIRE_c0_add_compatibility]
    rfl

theorem marked_tower_stat_solve_ENTIRE_c0_entries_unique
    (table : MarkedTowerStatResultTable) : ((markedTowerStatC0Entries table []).map Prod.fst).Nodup := by
  rw [←marked_tower_stat_solve_ENTIRE_c0_rows_compatibility]
  exact marked_tower_stat_solve_ENTIRE_rows_unique 0 1 table [] List.nodup_nil

theorem marked_tower_stat_solve_ENTIRE_c0_cached_unique
    (physical : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) :
    (((markedTowerStatC0Cached physical present cache).1).map Prod.fst).Nodup := by
  unfold markedTowerStatC0Cached
  cases found : markedTowerSourceMemoFind (physical+bitValue present,present) cache.zeroCones with
  | some table =>
    obtain ⟨other,flag,_,helpers,same⟩ := marked_tower_source_memo_ENTIRE_find _ _ _ cache.zeroModels _ found
    rw [same]
    exact marked_tower_stat_solve_ENTIRE_c0_entries_unique _
  | none => exact marked_tower_stat_solve_ENTIRE_c0_entries_unique _

theorem marked_tower_stat_solve_ENTIRE_c0_literal_masks : markedTowerRefinedSourceMasksOfSize 0 0=[0] := rfl

theorem marked_tower_stat_solve_ENTIRE_c0_literal_factor : markedTowerStatSolveMaskFactor 0 0 (0,0,0,0) 0=1 := rfl

/-- Value comparison ONLY: the real source c=0 branch bypasses this
general engine and uses the DISTINCT zero LRU. No cache histories are
identified or silently replaced by the general mask traversal. -/
theorem marked_tower_stat_solve_ENTIRE_c0_engine_tree_observation
    (physical : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatSolveKey → Int) :
    markedTowerStatSolveObservation slot (markedTowerStatSolveEngine 0 physical 0 present cache).1 observe=
      markedTowerStatResultObservation slot (markedTowerStatTreeCached (markedTowerStatC0TreeInput physical present) cache).1
        (fun key => observe (markedTowerStatC0FlattenKey key)) := by
  unfold markedTowerStatSolveEngine
  rw [marked_tower_stat_solve_ENTIRE_groups_observation]
  simp only [markedTowerStatSolveObservation,markedTowerStatC0Observation,List.map_nil,List.sum_nil,Int.zero_add,
    markedTowerStatShapeGroupsEngine,ite_true,markedTowerStatShapeGroupsObservation,List.map_cons,List.sum_cons,Int.add_zero]
  apply congrArg (markedTowerStatResultObservation slot (markedTowerStatTreeCached (markedTowerStatC0TreeInput physical present) cache).1)
  funext key
  change ((markedTowerRefinedSourceMasksOfSize 0 0).map (fun mask =>
    markedTowerStatSolveMaskFactor 0 0 (0,0,0,0) mask*observe (markedTowerStatSolvePack mask key))).sum=_
  rw [marked_tower_stat_solve_ENTIRE_c0_literal_masks]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,marked_tower_stat_solve_ENTIRE_c0_literal_factor,Int.one_mul,Int.add_zero]
  rfl

theorem marked_tower_stat_solve_ENTIRE_c0_cached_original_engine_observation
    (physical : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatSolveKey → Int) :
    markedTowerStatSolveObservation slot (markedTowerStatC0Cached physical present cache).1 observe=
      markedTowerStatSolveObservation slot (markedTowerStatSolveEngine 0 physical 0 present cache).1 observe := by
  change markedTowerStatC0Observation slot (markedTowerStatC0Cached physical present cache).1 observe=_
  rw [marked_tower_stat_tree_ENTIRE_c0_cached_observation,marked_tower_stat_solve_ENTIRE_c0_engine_tree_observation,
    marked_tower_stat_tree_ENTIRE_cached_observation]

/-- Statistical solve compute boundary before GLOBAL memo dispatch:
the c=0/embits error and payload are retained; valid zero calls use the
ZERO LRU. The general engine computes genuine groups/solve misses.
GLOBAL hit/mode dispatch and input normalization remain separate joins. -/
noncomputable def markedTowerStatSolveSource (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) :
    Except (Nat×Nat) (MarkedTowerStatSolveTable×MarkedTowerStatTreeContext) :=
  if c=0 then
    if allowed=0 then .ok (markedTowerStatC0Cached physical present cache) else .error (c,allowed)
  else .ok (markedTowerStatSolveEngine c physical allowed present cache)

theorem marked_tower_stat_solve_ENTIRE_source_zero_error
    (physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) (invalid : allowed≠0) :
    markedTowerStatSolveSource 0 physical allowed present cache=.error (0,allowed) := by
  rw [markedTowerStatSolveSource,ite_eq_left rfl,ite_eq_right invalid]

theorem marked_tower_stat_solve_ENTIRE_source_zero_actual_cache
    (physical : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) :
    markedTowerStatSolveSource 0 physical 0 present cache=.ok (markedTowerStatC0Cached physical present cache) := by
  rw [markedTowerStatSolveSource,ite_eq_left rfl,ite_eq_left rfl]

/-- EVERY successful actual source branch has the real unique returned
dictionary and complete native physical census. Only source execution
equality is supplied, never a graph/count/representation callback. -/
theorem marked_tower_stat_solve_ENTIRE_source_success_dictionary_census
    (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext)
    (run : MarkedTowerStatSolveTable×MarkedTowerStatTreeContext)
    (execution : markedTowerStatSolveSource c physical allowed present cache=.ok run) :
    (run.1.map Prod.fst).Nodup ∧ ∀ slot observe,markedTowerStatSolveObservation slot run.1 observe=
      markedTowerStatSolveObservation slot (markedTowerStatSolveEngine c physical allowed present cache).1 observe := by
  unfold markedTowerStatSolveSource at execution
  by_cases zero : c=0
  · rw [ite_eq_left zero] at execution
    by_cases valid : allowed=0
    · rw [ite_eq_left valid] at execution
      have same := Except.ok.inj execution
      subst run
      subst c
      subst allowed
      exact ⟨marked_tower_stat_solve_ENTIRE_c0_cached_unique physical present cache,
        marked_tower_stat_solve_ENTIRE_c0_cached_original_engine_observation physical present cache⟩
    · rw [ite_eq_right valid] at execution
      cases execution
  · rw [ite_eq_right zero] at execution
    have same := Except.ok.inj execution
    subst run
    exact ⟨marked_tower_stat_solve_ENTIRE_engine_unique c physical allowed present cache,fun _ _ => rfl⟩

/-- ENTIRE independent ORIGINAL level-assembly/escape population,
retaining the actual allowed-label predicate and separate return pin. -/
abbrev MarkedTowerStatSolveGraphEscape (c physical allowed : Nat) (present : Bool) :=
  Sigma (fun assembly : LevelAssembly (Fin c) (Fin (physical+bitValue present))
    (fun i => allowed.testBit i.val=true) (markedTowerStatTreeReturn physical present) =>
      LevelFreeEscapeBits (finListing c) (finListing (physical+bitValue present)) assembly.val
        (markedTowerStatTreeReturn physical present))

noncomputable def markedTowerStatSolveGraphListing (c physical allowed : Nat) (present : Bool) :
    FiniteListing (MarkedTowerStatSolveGraphEscape c physical allowed present) :=
  sigmaListing (levelAssemblyListing (finListing c) (finListing (physical+bitValue present))
    (fun i => allowed.testBit i.val=true) (markedTowerStatTreeReturn physical present))
    (fun assembly => levelFreeEscapeBitsListing (finListing c) (finListing (physical+bitValue present))
      assembly.val (markedTowerStatTreeReturn physical present))

noncomputable def markedTowerStatSolveGraphRawKey {c physical allowed : Nat} {present : Bool}
    (graph : MarkedTowerStatSolveGraphEscape c physical allowed present) : MarkedTowerRefinedAssemblyRawKey :=
  markedTowerAssemblyPhysicalRefinedRawKey graph.1.val (markedTowerStatTreeReturn physical present) graph.2

noncomputable def markedTowerStatSolveGraphKey {c physical allowed : Nat} {present : Bool}
    (graph : MarkedTowerStatSolveGraphEscape c physical allowed present) : MarkedTowerStatSolveKey :=
  markedTowerStatRefinedSolveKey (markedTowerStatSolveGraphRawKey graph)

noncomputable def markedTowerStatSolveGraphComponent {c physical allowed : Nat} {present : Bool}
    (graph : MarkedTowerStatSolveGraphEscape c physical allowed present) (slot : MarkedTowerStatResultSlot) : Int :=
  markedTowerStatProfileComponent slot (markedTowerStatSolveGraphRawKey graph).2.2.2.2

/-- Native compute engine to EVERY independent original labeled graph
and escape, with ALL3 actual physical degree statistics and FULL key. -/
theorem marked_tower_stat_solve_ENTIRE_engine_original_graph_population
    (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatSolveKey → Int) :
    markedTowerStatSolveObservation slot (markedTowerStatSolveEngine c physical allowed present cache).1 observe=
      ((markedTowerStatSolveGraphListing c physical allowed present).elements.map (fun graph =>
        markedTowerStatSolveGraphComponent graph slot*observe (markedTowerStatSolveGraphKey graph))).sum := by
  refine (marked_tower_stat_solve_ENTIRE_engine_original_physical_census c physical allowed present cache slot observe).trans ?_
  exact (weighted_sigma_sum_integer
    (levelAssemblyListing (finListing c) (finListing (physical+bitValue present))
      (fun i => allowed.testBit i.val=true) (markedTowerStatTreeReturn physical present))
    (fun assembly => levelFreeEscapeBitsListing (finListing c) (finListing (physical+bitValue present))
      assembly.val (markedTowerStatTreeReturn physical present))
    (fun graph => markedTowerStatSolveGraphComponent graph slot*observe (markedTowerStatSolveGraphKey graph))).symm

/-- BOTH successful compute branches, including the ACTUAL separate
zero-LRU early path, have the ENTIRE original graph/escape census.
The genuine c=0 input error is retained by the execution function. -/
theorem marked_tower_stat_solve_ENTIRE_source_original_graph_population
    (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext)
    (run : MarkedTowerStatSolveTable×MarkedTowerStatTreeContext)
    (execution : markedTowerStatSolveSource c physical allowed present cache=.ok run)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatSolveKey → Int) :
    markedTowerStatSolveObservation slot run.1 observe=
      ((markedTowerStatSolveGraphListing c physical allowed present).elements.map (fun graph =>
        markedTowerStatSolveGraphComponent graph slot*observe (markedTowerStatSolveGraphKey graph))).sum :=
  ((marked_tower_stat_solve_ENTIRE_source_success_dictionary_census c physical allowed present cache run execution).2 slot observe).trans
    (marked_tower_stat_solve_ENTIRE_engine_original_graph_population c physical allowed present cache slot observe)

/-- GENUINE returned dictionary GET is the ENTIRE original graph
fiber for ALL THREE components at EVERY literal six-key, including
absent outputs and all zero-valued stored rows. Uniqueness is derived
from the ACTUAL source additions; it is not a caller premise. -/
theorem marked_tower_stat_solve_ENTIRE_source_get_original_graph_fiber
    (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext)
    (run : MarkedTowerStatSolveTable×MarkedTowerStatTreeContext)
    (execution : markedTowerStatSolveSource c physical allowed present cache=.ok run)
    (wanted : MarkedTowerStatSolveKey) (slot : MarkedTowerStatResultSlot) :
    markedTowerStatResultComponent slot (markedTowerStatSolveGet wanted run.1)=
      ((markedTowerStatSolveGraphListing c physical allowed present).elements.map (fun graph =>
        markedTowerStatSolveGraphComponent graph slot*(if markedTowerStatSolveGraphKey graph=wanted then 1 else 0))).sum :=
  (marked_tower_stat_solve_ENTIRE_get_observation run.1
    (marked_tower_stat_solve_ENTIRE_source_success_dictionary_census c physical allowed present cache run execution).1 wanted slot).symm.trans
      (marked_tower_stat_solve_ENTIRE_source_original_graph_population c physical allowed present cache run execution slot
        (fun key => if key=wanted then 1 else 0))

/-- Exact all-order scalar count at the REAL source dictionary GET,
not merely an observation sum or a terminal factor. The counted fiber
is the ENTIRE independent ORIGINAL level-assembly/escape population. -/
theorem marked_tower_stat_solve_ENTIRE_source_get_original_graph_cardinality
    (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext)
    (run : MarkedTowerStatSolveTable×MarkedTowerStatTreeContext)
    (execution : markedTowerStatSolveSource c physical allowed present cache=.ok run) (wanted : MarkedTowerStatSolveKey) :
    (markedTowerStatSolveGet wanted run.1).1=
      (finiteCardinality ⟨subtypeListing (markedTowerStatSolveGraphListing c physical allowed present)
        (fun graph => markedTowerStatSolveGraphKey graph=wanted)⟩ : Int) := by
  have count := marked_tower_stat_solve_ENTIRE_source_get_original_graph_fiber c physical allowed present cache run execution wanted none
  change (markedTowerStatSolveGet wanted run.1).1=
    ((markedTowerStatSolveGraphListing c physical allowed present).elements.map (fun graph =>
      1*(if markedTowerStatSolveGraphKey graph=wanted then 1 else 0))).sum at count
  simp only [Int.one_mul] at count
  refine count.trans ?_
  have filtered := weighted_subtype_sum_integer (markedTowerStatSolveGraphListing c physical allowed present)
    (fun graph => markedTowerStatSolveGraphKey graph=wanted) (fun _ => (1 : Int))
  exact filtered.symm.trans (finite_listing_ones_integer _)

/-- The complete general solve preserves the DISTINCT early zero-LRU
population while passing its actual mask/helper state through all rows. -/
theorem marked_tower_stat_solve_ENTIRE_groups_separate_zero_LRU
    (c allowed : Nat) (groups : MarkedTowerStatShapeGroups) (prior : MarkedTowerStatSolveTable) (cache : MarkedTowerStatTreeContext) :
    (markedTowerStatSolveGroups c allowed groups prior cache).2.zeroCones=cache.zeroCones := by
  induction groups generalizing prior cache with
  | nil => rfl
  | cons group groups ih => exact ih _ _

theorem marked_tower_stat_solve_ENTIRE_engine_separate_zero_LRU
    (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) :
    (markedTowerStatSolveEngine c physical allowed present cache).2.zeroCones=cache.zeroCones :=
  (marked_tower_stat_solve_ENTIRE_groups_separate_zero_LRU _ _ _ _ _).trans
    (marked_tower_stat_shape_ENTIRE_engine_separate_zero_LRU c physical present cache)

/-- EXACT successful input boundary of this source compute path.
The invalid zero-cone mask is an error, not a zero-valued graph table. -/
theorem marked_tower_stat_solve_ENTIRE_source_success_iff
    (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) :
    (∃ run,markedTowerStatSolveSource c physical allowed present cache=.ok run) ↔ c≠0 ∨ allowed=0 := by
  by_cases zero : c=0
  · subst c
    by_cases valid : allowed=0
    · subst allowed
      exact ⟨fun _ => Or.inr rfl,fun _ => ⟨_,marked_tower_stat_solve_ENTIRE_source_zero_actual_cache physical present cache⟩⟩
    · constructor
      · rintro ⟨run,execution⟩
        rw [marked_tower_stat_solve_ENTIRE_source_zero_error physical allowed present cache valid] at execution
        cases execution
      · rintro (impossible | impossible)
        · exact False.elim (impossible rfl)
        · exact False.elim (valid impossible)
  · constructor
    · intro _;exact Or.inl zero
    · intro _
      exact ⟨_,by rw [markedTowerStatSolveSource,ite_eq_right zero]⟩

/-- END-TO-END actual compute return, real unique dictionary/getter,
ENTIRE original graph fiber cardinalities and ALL THREE physical degree
statistics for every literal output key. Existence of the genuine
source return is derived at its exact valid-input boundary. Global mode
and namespace memo dispatch remain separate mandatory PROGRAM joins. -/
theorem marked_tower_stat_solve_ENTIRE_original_graph_getter_complete
    (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) (valid : c≠0 ∨ allowed=0) :
    ∃ run,markedTowerStatSolveSource c physical allowed present cache=.ok run ∧
      (run.1.map Prod.fst).Nodup ∧
      (∀ wanted,(markedTowerStatSolveGet wanted run.1).1=
        (finiteCardinality ⟨subtypeListing (markedTowerStatSolveGraphListing c physical allowed present)
          (fun graph => markedTowerStatSolveGraphKey graph=wanted)⟩ : Int)) ∧
      ∀ wanted slot,markedTowerStatResultComponent slot (markedTowerStatSolveGet wanted run.1)=
        ((markedTowerStatSolveGraphListing c physical allowed present).elements.map (fun graph =>
          markedTowerStatSolveGraphComponent graph slot*(if markedTowerStatSolveGraphKey graph=wanted then 1 else 0))).sum := by
  obtain ⟨run,execution⟩ := (marked_tower_stat_solve_ENTIRE_source_success_iff c physical allowed present cache).mpr valid
  exact ⟨run,execution,
    (marked_tower_stat_solve_ENTIRE_source_success_dictionary_census c physical allowed present cache run execution).1,
    marked_tower_stat_solve_ENTIRE_source_get_original_graph_cardinality c physical allowed present cache run execution,
    marked_tower_stat_solve_ENTIRE_source_get_original_graph_fiber c physical allowed present cache run execution⟩

end ReducibleFlow.Formal

-- FR658: actual statistical global FF dispatch and original graph getters.

namespace ReducibleFlow.Formal
open Classical

/-- Statistical values occupy the existing foreign-value slots of the
same flat FF dictionary; all other values remain independent. -/
inductive MarkedTowerStatFFPayload (V : Type) where
  | groups : MarkedTowerStatShapeGroups → MarkedTowerStatFFPayload V
  | dp : MarkedTowerStatSolveTable → MarkedTowerStatFFPayload V
  | foreign : V → MarkedTowerStatFFPayload V

abbrev MarkedTowerStatFFEntry (K V : Type) := MarkedTowerPlainSourceFFEntry K (MarkedTowerStatFFPayload V)

def markedTowerStatFFFlags : MarkedTowerPlainSourceOtherFlags := ⟨(false,true),by decide⟩

def markedTowerStatFFGroupEntry {K V : Type} (key : MarkedTowerRefinedShapeCacheKey)
    (groups : MarkedTowerStatShapeGroups) : MarkedTowerStatFFEntry K V :=
  .prior (.foreign (.groups key markedTowerStatFFFlags) (.groups groups))

def markedTowerStatFFDPEntry {K V : Type} (key : MarkedTowerAssemblyCacheKey)
    (table : MarkedTowerStatSolveTable) : MarkedTowerStatFFEntry K V :=
  .prior (.foreign (.dp key markedTowerStatFFFlags) (.dp table))

def markedTowerStatFFGroupsSelect {K V : Type} : MarkedTowerStatFFEntry K V →
    Option (MarkedTowerRefinedShapeCacheKey×MarkedTowerStatShapeGroups)
  | .prior (.foreign (.groups key flags) (.groups groups)) =>
      if flags.val=(false,true) then some (key,groups) else none
  | _ => none

def markedTowerStatFFDPSelect {K V : Type} : MarkedTowerStatFFEntry K V →
    Option (MarkedTowerAssemblyCacheKey×MarkedTowerStatSolveTable)
  | .prior (.foreign (.dp key flags) (.dp table)) =>
      if flags.val=(false,true) then some (key,table) else none
  | _ => none

/-- Remove exactly the two statistical namespaces from this view,
retaining every other literal entry and its original order. -/
noncomputable def markedTowerStatFFOtherSelect {K V : Type} (entry : MarkedTowerStatFFEntry K V) :
    Option (MarkedTowerStatFFEntry K V) :=
  if markedTowerPlainSourceFFGroupFlags entry=some (false,true) ∨
      markedTowerPlainSourceFFDPFlags entry=some (false,true) then none else some entry

/-- Native dictionaries have the actual value type at every statistical
key; malformed injected payloads are not silently treated as cache misses. -/
def MarkedTowerStatFFEntryLayout {K V : Type} : MarkedTowerStatFFEntry K V → Prop
  | .prior (.foreign (.groups _ flags) payload) => flags.val=(false,true) → ∃ groups,payload=.groups groups
  | .prior (.foreign (.dp _ flags) payload) => flags.val=(false,true) → ∃ table,payload=.dp table
  | _ => True

def MarkedTowerStatFFGroupsNative (key : MarkedTowerRefinedShapeCacheKey) (groups : MarkedTowerStatShapeGroups) : Prop :=
  ∃ physical,key.2.1=physical+bitValue key.2.2 ∧
    ∃ stock : MarkedTowerStatTreeContext,groups=(markedTowerStatShapeGroupsEngine key.1 physical key.2.2 stock).1

def MarkedTowerStatFFDPNative (key : MarkedTowerAssemblyCacheKey) (table : MarkedTowerStatSolveTable) : Prop :=
  ∃ physical,key.2.1=physical+bitValue key.2.2.2 ∧
    ∃ groups,MarkedTowerStatFFGroupsNative (key.1,key.2.1,key.2.2.2) groups ∧
      ∃ stock : MarkedTowerStatTreeContext,table=(markedTowerStatSolveGroups key.1 key.2.2.1 groups [] stock).1

structure MarkedTowerStatFFContext (K V : Type) where
  ff : MarkedTowerPlainSourceFFContext K (MarkedTowerStatFFPayload V)
  stock : MarkedTowerStatTreeContext
  layout : ∀ entry∈ff.dictionary,MarkedTowerStatFFEntryLayout entry
  groupModels : MarkedTowerSourceMemoModels MarkedTowerStatFFGroupsNative
    (markedTowerNamespaceView markedTowerStatFFGroupsSelect ff.dictionary)
  dpModels : MarkedTowerSourceMemoModels MarkedTowerStatFFDPNative
    (markedTowerNamespaceView markedTowerStatFFDPSelect ff.dictionary)

def markedTowerStatFFCold (K V : Type) (stock : MarkedTowerStatTreeContext) : MarkedTowerStatFFContext K V :=
  {ff:=markedTowerPlainSourceFFCold K (MarkedTowerStatFFPayload V)
   stock:=stock
   layout:=by intro entry member;cases member
   groupModels:=marked_tower_source_memo_ENTIRE_empty _
   dpModels:=marked_tower_source_memo_ENTIRE_empty _}

theorem marked_tower_stat_FF_ENTIRE_group_selected
    {K V : Type} (entry : MarkedTowerStatFFEntry K V) (pair : MarkedTowerRefinedShapeCacheKey×MarkedTowerStatShapeGroups)
    (found : markedTowerStatFFGroupsSelect entry=some pair) : entry=markedTowerStatFFGroupEntry pair.1 pair.2 := by
  cases entry with
  | shapes _ _ => cases found
  | prior prior =>
    cases prior with
    | level _ _ => cases found
    | assembly _ => cases found
    | dp _ _ => cases found
    | foreign key payload =>
      cases key with
      | dp _ _ => cases found
      | foreign _ => cases found
      | groups key flags =>
        cases payload with
        | dp _ => cases found
        | foreign _ => cases found
        | groups groups =>
          dsimp only [markedTowerStatFFGroupsSelect] at found
          split at found
          next same =>
            have equal : flags=markedTowerStatFFFlags := Subtype.ext same
            subst flags
            cases found
            rfl
          next _ => cases found

theorem marked_tower_stat_FF_ENTIRE_DP_selected
    {K V : Type} (entry : MarkedTowerStatFFEntry K V) (pair : MarkedTowerAssemblyCacheKey×MarkedTowerStatSolveTable)
    (found : markedTowerStatFFDPSelect entry=some pair) : entry=markedTowerStatFFDPEntry pair.1 pair.2 := by
  cases entry with
  | shapes _ _ => cases found
  | prior prior =>
    cases prior with
    | level _ _ => cases found
    | assembly _ => cases found
    | dp _ _ => cases found
    | foreign key payload =>
      cases key with
      | groups _ _ => cases found
      | foreign _ => cases found
      | dp key flags =>
        cases payload with
        | groups _ => cases found
        | foreign _ => cases found
        | dp table =>
          dsimp only [markedTowerStatFFDPSelect] at found
          split at found
          next same =>
            have equal : flags=markedTowerStatFFFlags := Subtype.ext same
            subst flags
            cases found
            rfl
          next _ => cases found

theorem marked_tower_stat_FF_ENTIRE_groups_assignment
    {K V A : Type} (key : MarkedTowerRefinedShapeCacheKey) (groups : MarkedTowerStatShapeGroups)
    (entries : List (MarkedTowerStatFFEntry K V)) (observe : MarkedTowerStatFFEntry K V → Option A)
    (outside : ∀ k g,observe (markedTowerStatFFGroupEntry k g)=none) :
    markedTowerNamespaceView markedTowerStatFFGroupsSelect
      (markedTowerNamespaceStore markedTowerStatFFGroupsSelect (fun pair => markedTowerStatFFGroupEntry pair.1 pair.2) key groups entries)=
      markedTowerSourceMemoStore key groups (markedTowerNamespaceView markedTowerStatFFGroupsSelect entries) ∧
    markedTowerNamespaceView observe
      (markedTowerNamespaceStore markedTowerStatFFGroupsSelect (fun pair => markedTowerStatFFGroupEntry pair.1 pair.2) key groups entries)=
      markedTowerNamespaceView observe entries := by
  constructor
  · exact marked_tower_namespace_ENTIRE_assignment markedTowerStatFFGroupsSelect
      (fun pair => markedTowerStatFFGroupEntry pair.1 pair.2) (fun _ => rfl) _ _ _
  · apply marked_tower_namespace_ENTIRE_other_assignment _ _ observe
    · intro entry selected
      cases found : markedTowerStatFFGroupsSelect entry with
      | none => exact False.elim (selected found)
      | some pair => rw [marked_tower_stat_FF_ENTIRE_group_selected entry pair found];exact outside _ _
    · intro pair;exact outside _ _

theorem marked_tower_stat_FF_ENTIRE_DP_assignment
    {K V A : Type} (key : MarkedTowerAssemblyCacheKey) (table : MarkedTowerStatSolveTable)
    (entries : List (MarkedTowerStatFFEntry K V)) (observe : MarkedTowerStatFFEntry K V → Option A)
    (outside : ∀ k t,observe (markedTowerStatFFDPEntry k t)=none) :
    markedTowerNamespaceView markedTowerStatFFDPSelect
      (markedTowerNamespaceStore markedTowerStatFFDPSelect (fun pair => markedTowerStatFFDPEntry pair.1 pair.2) key table entries)=
      markedTowerSourceMemoStore key table (markedTowerNamespaceView markedTowerStatFFDPSelect entries) ∧
    markedTowerNamespaceView observe
      (markedTowerNamespaceStore markedTowerStatFFDPSelect (fun pair => markedTowerStatFFDPEntry pair.1 pair.2) key table entries)=
      markedTowerNamespaceView observe entries := by
  constructor
  · exact marked_tower_namespace_ENTIRE_assignment markedTowerStatFFDPSelect
      (fun pair => markedTowerStatFFDPEntry pair.1 pair.2) (fun _ => rfl) _ _ _
  · apply marked_tower_namespace_ENTIRE_other_assignment _ _ observe
    · intro entry selected
      cases found : markedTowerStatFFDPSelect entry with
      | none => exact False.elim (selected found)
      | some pair => rw [marked_tower_stat_FF_ENTIRE_DP_selected entry pair found];exact outside _ _
    · intro pair;exact outside _ _

theorem marked_tower_namespace_ENTIRE_store_entry_invariant
    {E K A : Type} (select : E → Option (K×A)) (build : K×A → E) (key : K) (value : A)
    (entries : List E) (property : E → Prop) (prior : ∀ entry∈entries,property entry)
    (fresh : property (build (key,value))) :
    ∀ entry∈markedTowerNamespaceStore select build key value entries,property entry := by
  have erased : ∀ entry∈markedTowerNamespaceErase select key entries,property entry := by
    induction entries with
    | nil => intro entry member;cases member
    | cons first rest ih =>
      have tail := ih (fun entry member => prior entry (List.mem_cons_of_mem first member))
      intro entry member
      cases found : select first with
      | none =>
        simp only [markedTowerNamespaceErase,found,List.mem_cons] at member
        rcases member with same | member
        · subst entry;exact prior first List.mem_cons_self
        · exact tail entry member
      | some pair =>
        simp only [markedTowerNamespaceErase,found] at member
        split at member
        · exact tail entry member
        · rcases List.mem_cons.mp member with same | member
          · subst entry;exact prior first List.mem_cons_self
          · exact tail entry member
  intro entry member
  rcases List.mem_cons.mp member with same | member
  · subst entry;exact fresh
  · exact erased entry member

noncomputable def markedTowerStatFFStoreGroups {K V : Type} (key : MarkedTowerRefinedShapeCacheKey)
    (groups : MarkedTowerStatShapeGroups) (native : MarkedTowerStatFFGroupsNative key groups)
    (cache : MarkedTowerStatFFContext K V) : MarkedTowerStatFFContext K V :=
  let entries := markedTowerNamespaceStore markedTowerStatFFGroupsSelect (fun pair => markedTowerStatFFGroupEntry pair.1 pair.2)
    key groups cache.ff.dictionary
  have assigned := marked_tower_stat_FF_ENTIRE_groups_assignment key groups cache.ff.dictionary markedTowerStatFFDPSelect (fun _ _ => rfl)
  {cache with
    ff:={cache.ff with dictionary:=entries}
    layout:=marked_tower_namespace_ENTIRE_store_entry_invariant markedTowerStatFFGroupsSelect
      (fun pair => markedTowerStatFFGroupEntry pair.1 pair.2) key groups cache.ff.dictionary
      MarkedTowerStatFFEntryLayout cache.layout (fun _ => ⟨groups,rfl⟩)
    groupModels:=by
      rw [assigned.1]
      exact marked_tower_source_memo_ENTIRE_store _ _ _ _ cache.groupModels native
    dpModels:=by rw [assigned.2];exact cache.dpModels}

noncomputable def markedTowerStatFFStoreDP {K V : Type} (key : MarkedTowerAssemblyCacheKey)
    (table : MarkedTowerStatSolveTable) (native : MarkedTowerStatFFDPNative key table)
    (cache : MarkedTowerStatFFContext K V) : MarkedTowerStatFFContext K V :=
  let entries := markedTowerNamespaceStore markedTowerStatFFDPSelect (fun pair => markedTowerStatFFDPEntry pair.1 pair.2)
    key table cache.ff.dictionary
  have assigned := marked_tower_stat_FF_ENTIRE_DP_assignment key table cache.ff.dictionary markedTowerStatFFGroupsSelect (fun _ _ => rfl)
  {cache with
    ff:={cache.ff with dictionary:=entries}
    layout:=marked_tower_namespace_ENTIRE_store_entry_invariant markedTowerStatFFDPSelect
      (fun pair => markedTowerStatFFDPEntry pair.1 pair.2) key table cache.ff.dictionary
      MarkedTowerStatFFEntryLayout cache.layout (fun _ => ⟨table,rfl⟩)
    groupModels:=by rw [assigned.2];exact cache.groupModels
    dpModels:=by
      rw [assigned.1]
      exact marked_tower_source_memo_ENTIRE_store _ _ _ _ cache.dpModels native}

/-- Global GROUPS hit skips every source/helper operation. A miss
computes with the immediately incoming stock and stores THAT value. -/
noncomputable def markedTowerStatFFGroupsCached {K V : Type} (c physical : Nat) (present : Bool)
    (cache : MarkedTowerStatFFContext K V) : MarkedTowerStatShapeGroups×MarkedTowerStatFFContext K V :=
  let key := (c,physical+bitValue present,present)
  match markedTowerNamespaceFind markedTowerStatFFGroupsSelect key cache.ff.dictionary with
  | some groups => (groups,cache)
  | none =>
    let run := markedTowerStatShapeGroupsEngine c physical present cache.stock
    (run.1,markedTowerStatFFStoreGroups key run.1 ⟨physical,rfl,cache.stock,rfl⟩ {cache with stock:=run.2})

theorem marked_tower_stat_FF_ENTIRE_groups_native
    {K V : Type} (c physical : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) :
    MarkedTowerStatFFGroupsNative (c,physical+bitValue present,present) (markedTowerStatFFGroupsCached c physical present cache).1 := by
  dsimp only [markedTowerStatFFGroupsCached]
  cases found : markedTowerNamespaceFind markedTowerStatFFGroupsSelect (c,physical+bitValue present,present) cache.ff.dictionary with
  | some groups =>
    exact marked_tower_source_memo_ENTIRE_find _ _ _ cache.groupModels groups
      ((marked_tower_namespace_ENTIRE_lookup _ _ _).symm.trans found)
  | none => exact ⟨physical,rfl,cache.stock,rfl⟩

/-- Actual solve miss uses the global GROUPS lookup, which can itself
hit; only the remaining current mask/cell loop then executes. -/
noncomputable def markedTowerStatFFDPCached {K V : Type} (c physical allowed : Nat) (present : Bool)
    (cache : MarkedTowerStatFFContext K V) : MarkedTowerStatSolveTable×MarkedTowerStatFFContext K V :=
  let key := (c,physical+bitValue present,allowed,present)
  match markedTowerNamespaceFind markedTowerStatFFDPSelect key cache.ff.dictionary with
  | some table => (table,cache)
  | none =>
    let groups := markedTowerStatFFGroupsCached c physical present cache
    let run := markedTowerStatSolveGroups c allowed groups.1 [] groups.2.stock
    have native : MarkedTowerStatFFDPNative key run.1 :=
      ⟨physical,rfl,groups.1,marked_tower_stat_FF_ENTIRE_groups_native c physical present cache,groups.2.stock,rfl⟩
    (run.1,markedTowerStatFFStoreDP key run.1 native {groups.2 with stock:=run.2})

theorem marked_tower_stat_FF_ENTIRE_groups_native_observation
    (c physical : Nat) (present : Bool) (groups : MarkedTowerStatShapeGroups)
    (native : MarkedTowerStatFFGroupsNative (c,physical+bitValue present,present) groups)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerRefinedSourceFourCounts×MarkedTowerStatResultKey → Int) :
    markedTowerStatShapeGroupsObservation slot groups observe=
      markedTowerRefinedShapeGroupsObservation (markedTowerRefinedComputedShapeGroups (c,physical+bitValue present,present))
        (fun pair => markedTowerStatProfileObserve slot (fun key => observe (pair.1,key)) pair.2) := by
  obtain ⟨other,same,stock,value⟩ := native
  have equal : physical=other := Nat.add_right_cancel same
  subst other
  rw [value]
  exact marked_tower_stat_shape_ENTIRE_engine_original_grouped_profile_census c physical present stock slot observe

theorem marked_tower_stat_FF_ENTIRE_DP_native_census
    (c physical allowed : Nat) (present : Bool) (table : MarkedTowerStatSolveTable)
    (native : MarkedTowerStatFFDPNative (c,physical+bitValue present,allowed,present) table) :
    (table.map Prod.fst).Nodup ∧
    ∀ stock slot observe,markedTowerStatSolveObservation slot table observe=
      markedTowerStatSolveObservation slot (markedTowerStatSolveEngine c physical allowed present stock).1 observe := by
  obtain ⟨other,same,groups,groupNative,historical,value⟩ := native
  have equal : physical=other := Nat.add_right_cancel same
  subst other
  rw [value]
  refine ⟨marked_tower_stat_solve_ENTIRE_groups_unique _ _ _ _ _ List.nodup_nil,?_⟩
  intro stock slot observe
  rw [marked_tower_stat_solve_ENTIRE_groups_observation]
  change 0+_=_
  rw [Int.zero_add,marked_tower_stat_FF_ENTIRE_groups_native_observation c physical present groups groupNative]
  exact (marked_tower_stat_solve_ENTIRE_original_refined_group_consumer c allowed _ slot observe).symm.trans
    (marked_tower_stat_solve_ENTIRE_engine_original_refined_solve c physical allowed present stock slot observe).symm

theorem marked_tower_stat_FF_ENTIRE_DP_native
    {K V : Type} (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) :
    MarkedTowerStatFFDPNative (c,physical+bitValue present,allowed,present) (markedTowerStatFFDPCached c physical allowed present cache).1 := by
  dsimp only [markedTowerStatFFDPCached]
  cases found : markedTowerNamespaceFind markedTowerStatFFDPSelect (c,physical+bitValue present,allowed,present) cache.ff.dictionary with
  | some table =>
    exact marked_tower_source_memo_ENTIRE_find _ _ _ cache.dpModels table
      ((marked_tower_namespace_ENTIRE_lookup _ _ _).symm.trans found)
  | none =>
    exact ⟨physical,rfl,_,marked_tower_stat_FF_ENTIRE_groups_native c physical present cache,_,rfl⟩

/-- The real early zero-LRU and its error precede global dptree
lookup, including when a global key with the same parameters exists. -/
noncomputable def markedTowerStatFFSource {K V : Type} (c physical allowed : Nat) (present : Bool)
    (cache : MarkedTowerStatFFContext K V) : Except (Nat×Nat) (MarkedTowerStatSolveTable×MarkedTowerStatFFContext K V) :=
  if c=0 then
    if allowed=0 then
      let run := markedTowerStatC0Cached physical present cache.stock
      .ok (run.1,{cache with stock:=run.2})
    else .error (c,allowed)
  else .ok (markedTowerStatFFDPCached c physical allowed present cache)

theorem marked_tower_stat_FF_ENTIRE_source_dictionary_census
    {K V : Type} (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V)
    (run : MarkedTowerStatSolveTable×MarkedTowerStatFFContext K V)
    (execution : markedTowerStatFFSource c physical allowed present cache=.ok run) :
    (run.1.map Prod.fst).Nodup ∧
    ∀ slot observe,markedTowerStatSolveObservation slot run.1 observe=
      ((markedTowerStatSolveGraphListing c physical allowed present).elements.map (fun graph =>
        markedTowerStatSolveGraphComponent graph slot*observe (markedTowerStatSolveGraphKey graph))).sum := by
  by_cases zero : c=0
  · subst c
    by_cases valid : allowed=0
    · subst allowed
      have returned := Except.ok.inj (by simpa only [markedTowerStatFFSource,ite_true] using execution)
      rw [←returned]
      constructor
      · exact marked_tower_stat_solve_ENTIRE_c0_cached_unique physical present cache.stock
      · intro slot observe
        exact marked_tower_stat_solve_ENTIRE_source_original_graph_population 0 physical 0 present cache.stock
          (markedTowerStatC0Cached physical present cache.stock)
          (marked_tower_stat_solve_ENTIRE_source_zero_actual_cache physical present cache.stock) slot observe
    · simp only [markedTowerStatFFSource,ite_true,ite_eq_right valid] at execution
      cases execution
  · have returned := Except.ok.inj (by simpa only [markedTowerStatFFSource,ite_eq_right zero] using execution)
    rw [←returned]
    have native := marked_tower_stat_FF_ENTIRE_DP_native c physical allowed present cache
    have census := marked_tower_stat_FF_ENTIRE_DP_native_census c physical allowed present _ native
    refine ⟨census.1,fun slot observe => (census.2 cache.stock slot observe).trans ?_⟩
    exact marked_tower_stat_solve_ENTIRE_engine_original_graph_population c physical allowed present cache.stock slot observe

/-- Every GLOBAL hit/miss and the separate early zero path have the
ENTIRE original physical graph fiber under ALL THREE real getters. -/
theorem marked_tower_stat_FF_ENTIRE_source_get_original_graph_fiber
    {K V : Type} (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V)
    (run : MarkedTowerStatSolveTable×MarkedTowerStatFFContext K V)
    (execution : markedTowerStatFFSource c physical allowed present cache=.ok run)
    (wanted : MarkedTowerStatSolveKey) (slot : MarkedTowerStatResultSlot) :
    markedTowerStatResultComponent slot (markedTowerStatSolveGet wanted run.1)=
      ((markedTowerStatSolveGraphListing c physical allowed present).elements.map (fun graph =>
        markedTowerStatSolveGraphComponent graph slot*(if markedTowerStatSolveGraphKey graph=wanted then 1 else 0))).sum :=
  (marked_tower_stat_solve_ENTIRE_get_observation run.1
    (marked_tower_stat_FF_ENTIRE_source_dictionary_census c physical allowed present cache run execution).1 wanted slot).symm.trans
      ((marked_tower_stat_FF_ENTIRE_source_dictionary_census c physical allowed present cache run execution).2 slot
        (fun key => if key=wanted then 1 else 0))

theorem marked_tower_stat_FF_ENTIRE_source_get_original_graph_cardinality
    {K V : Type} (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V)
    (run : MarkedTowerStatSolveTable×MarkedTowerStatFFContext K V)
    (execution : markedTowerStatFFSource c physical allowed present cache=.ok run) (wanted : MarkedTowerStatSolveKey) :
    (markedTowerStatSolveGet wanted run.1).1=
      (finiteCardinality ⟨subtypeListing (markedTowerStatSolveGraphListing c physical allowed present)
        (fun graph => markedTowerStatSolveGraphKey graph=wanted)⟩ : Int) := by
  have count := marked_tower_stat_FF_ENTIRE_source_get_original_graph_fiber c physical allowed present cache run execution wanted none
  change (markedTowerStatSolveGet wanted run.1).1=
    ((markedTowerStatSolveGraphListing c physical allowed present).elements.map (fun graph =>
      1*(if markedTowerStatSolveGraphKey graph=wanted then 1 else 0))).sum at count
  simp only [Int.one_mul] at count
  refine count.trans ?_
  have filtered := weighted_subtype_sum_integer (markedTowerStatSolveGraphListing c physical allowed present)
    (fun graph => markedTowerStatSolveGraphKey graph=wanted) (fun _ => (1 : Int))
  exact filtered.symm.trans (finite_listing_ones_integer _)

theorem marked_tower_stat_FF_ENTIRE_literal_group_find
    {K V : Type} (key : MarkedTowerRefinedShapeCacheKey) (entries : List (MarkedTowerStatFFEntry K V))
    (layout : ∀ entry∈entries,MarkedTowerStatFFEntryLayout entry) :
    markedTowerNamespaceFind markedTowerPlainSourceFFGroupRawRow (markedTowerPlainSourceGroupKey key (false,true)) entries=
      (markedTowerNamespaceFind markedTowerStatFFGroupsSelect key entries).map (fun groups => Sum.inr (.groups groups)) := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    have rest := ih (fun entry member => layout entry (List.mem_cons_of_mem _ member))
    have valid := layout entry List.mem_cons_self
    cases entry with
    | shapes other groups =>
      have different : markedTowerPlainSourceGroupKey other (false,false)≠markedTowerPlainSourceGroupKey key (false,true) :=
        marked_tower_plain_source_FF_ENTIRE_group_mode_separation other key markedTowerStatFFFlags
      simpa only [markedTowerNamespaceFind,markedTowerPlainSourceFFGroupRawRow,markedTowerStatFFGroupsSelect,ite_eq_right different] using rest
    | prior prior =>
      cases prior with
      | level _ _ => exact rest
      | assembly _ => exact rest
      | dp _ _ => exact rest
      | foreign other payload =>
        cases other with
        | dp _ _ => exact rest
        | foreign _ => exact rest
        | groups other flags =>
          by_cases active : flags.val=(false,true)
          · obtain ⟨groups,same⟩ := valid active
            subst payload
            have equal : flags=markedTowerStatFFFlags := Subtype.ext active
            subst flags
            have keys : markedTowerPlainSourceGroupKey other (false,true)=markedTowerPlainSourceGroupKey key (false,true) ↔ other=key :=
              ⟨fun same => (marked_tower_plain_source_FF_ENTIRE_group_key_injective _ _ _ _ same).1,
                fun same => congrArg (fun input => markedTowerPlainSourceGroupKey input (false,true)) same⟩
            simp only [markedTowerNamespaceFind,markedTowerPlainSourceFFGroupRawRow,markedTowerStatFFGroupsSelect,
              markedTowerStatFFFlags,ite_true,keys]
            by_cases same : other=key <;> simp only [same,ite_true,ite_false,Option.map_some,rest]
          · have different : markedTowerPlainSourceGroupKey other flags.val≠markedTowerPlainSourceGroupKey key (false,true) :=
              fun same => active (marked_tower_plain_source_FF_ENTIRE_group_key_injective _ _ _ _ same).2
            cases payload <;> simpa only [markedTowerNamespaceFind,markedTowerPlainSourceFFGroupRawRow,markedTowerStatFFGroupsSelect,
              ite_eq_right active,ite_eq_right different] using rest

theorem marked_tower_stat_FF_ENTIRE_literal_DP_find
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (entries : List (MarkedTowerStatFFEntry K V))
    (layout : ∀ entry∈entries,MarkedTowerStatFFEntryLayout entry) :
    markedTowerNamespaceFind markedTowerPlainSourceFFDPRawRow (markedTowerPlainSourceDPKey key (false,true)) entries=
      (markedTowerNamespaceFind markedTowerStatFFDPSelect key entries).map (fun table => Sum.inr (.dp table)) := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    have rest := ih (fun entry member => layout entry (List.mem_cons_of_mem _ member))
    have valid := layout entry List.mem_cons_self
    cases entry with
    | shapes _ _ => exact rest
    | prior prior =>
      cases prior with
      | level _ _ => exact rest
      | assembly _ => exact rest
      | dp other table =>
        have different : markedTowerPlainSourceDPKey other (false,false)≠markedTowerPlainSourceDPKey key (false,true) :=
          marked_tower_plain_source_FF_ENTIRE_DP_mode_separation other key markedTowerStatFFFlags
        simpa only [markedTowerNamespaceFind,markedTowerPlainSourceFFDPRawRow,markedTowerStatFFDPSelect,ite_eq_right different] using rest
      | foreign other payload =>
        cases other with
        | groups _ _ => exact rest
        | foreign _ => exact rest
        | dp other flags =>
          by_cases active : flags.val=(false,true)
          · obtain ⟨table,same⟩ := valid active
            subst payload
            have equal : flags=markedTowerStatFFFlags := Subtype.ext active
            subst flags
            have keys : markedTowerPlainSourceDPKey other (false,true)=markedTowerPlainSourceDPKey key (false,true) ↔ other=key :=
              ⟨fun same => (marked_tower_plain_source_FF_ENTIRE_DP_key_injective _ _ _ _ same).1,
                fun same => congrArg (fun input => markedTowerPlainSourceDPKey input (false,true)) same⟩
            simp only [markedTowerNamespaceFind,markedTowerPlainSourceFFDPRawRow,markedTowerStatFFDPSelect,
              markedTowerStatFFFlags,ite_true,keys]
            by_cases same : other=key <;> simp only [same,ite_true,ite_false,Option.map_some,rest]
          · have different : markedTowerPlainSourceDPKey other flags.val≠markedTowerPlainSourceDPKey key (false,true) :=
              fun same => active (marked_tower_plain_source_FF_ENTIRE_DP_key_injective _ _ _ _ same).2
            cases payload <;> simpa only [markedTowerNamespaceFind,markedTowerPlainSourceFFDPRawRow,markedTowerStatFFDPSelect,
              ite_eq_right active,ite_eq_right different] using rest

theorem marked_tower_stat_FF_ENTIRE_groups_hit
    {K V : Type} (c physical : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) (groups : MarkedTowerStatShapeGroups)
    (found : markedTowerNamespaceFind markedTowerStatFFGroupsSelect (c,physical+bitValue present,present) cache.ff.dictionary=some groups) :
    markedTowerStatFFGroupsCached c physical present cache=(groups,cache) := by
  dsimp only [markedTowerStatFFGroupsCached]
  rw [found]

theorem marked_tower_stat_FF_ENTIRE_DP_hit
    {K V : Type} (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) (table : MarkedTowerStatSolveTable)
    (found : markedTowerNamespaceFind markedTowerStatFFDPSelect (c,physical+bitValue present,allowed,present) cache.ff.dictionary=some table) :
    markedTowerStatFFDPCached c physical allowed present cache=(table,cache) := by
  dsimp only [markedTowerStatFFDPCached]
  rw [found]

theorem marked_tower_stat_FF_ENTIRE_groups_stored
    {K V : Type} (c physical : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) :
    markedTowerNamespaceFind markedTowerStatFFGroupsSelect (c,physical+bitValue present,present)
      (markedTowerStatFFGroupsCached c physical present cache).2.ff.dictionary=
        some (markedTowerStatFFGroupsCached c physical present cache).1 := by
  dsimp only [markedTowerStatFFGroupsCached]
  cases found : markedTowerNamespaceFind markedTowerStatFFGroupsSelect (c,physical+bitValue present,present) cache.ff.dictionary with
  | some groups => exact found
  | none =>
    change markedTowerNamespaceFind markedTowerStatFFGroupsSelect (c,physical+bitValue present,present)
      (markedTowerNamespaceStore markedTowerStatFFGroupsSelect (fun pair => markedTowerStatFFGroupEntry pair.1 pair.2)
        (c,physical+bitValue present,present) (markedTowerStatShapeGroupsEngine c physical present cache.stock).1 cache.ff.dictionary)=_
    rw [marked_tower_namespace_ENTIRE_lookup]
    rw [(marked_tower_stat_FF_ENTIRE_groups_assignment _ _ cache.ff.dictionary markedTowerStatFFDPSelect (fun _ _ => rfl)).1]
    exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_stat_FF_ENTIRE_DP_stored
    {K V : Type} (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) :
    markedTowerNamespaceFind markedTowerStatFFDPSelect (c,physical+bitValue present,allowed,present)
      (markedTowerStatFFDPCached c physical allowed present cache).2.ff.dictionary=
        some (markedTowerStatFFDPCached c physical allowed present cache).1 := by
  dsimp only [markedTowerStatFFDPCached]
  cases found : markedTowerNamespaceFind markedTowerStatFFDPSelect (c,physical+bitValue present,allowed,present) cache.ff.dictionary with
  | some table => exact found
  | none =>
    let groups := markedTowerStatFFGroupsCached c physical present cache
    let run := markedTowerStatSolveGroups c allowed groups.1 [] groups.2.stock
    change markedTowerNamespaceFind markedTowerStatFFDPSelect (c,physical+bitValue present,allowed,present)
      (markedTowerNamespaceStore markedTowerStatFFDPSelect (fun pair => markedTowerStatFFDPEntry pair.1 pair.2)
        (c,physical+bitValue present,allowed,present) run.1 groups.2.ff.dictionary)=_
    rw [marked_tower_namespace_ENTIRE_lookup]
    rw [(marked_tower_stat_FF_ENTIRE_DP_assignment _ _ (markedTowerStatFFGroupsCached c physical present cache).2.ff.dictionary
      markedTowerStatFFGroupsSelect (fun _ _ => rfl)).1]
    exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

/-- Projection of EVERY nonstatistical literal FF entry, including
plain/refined modes, both-true suffixes and every independent foreign key. -/
noncomputable def markedTowerStatFFOtherView {K V : Type} (cache : MarkedTowerStatFFContext K V) :=
  markedTowerNamespaceView markedTowerStatFFOtherSelect cache.ff.dictionary

theorem marked_tower_stat_FF_ENTIRE_groups_retained
    {K V : Type} (c physical : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) :
    markedTowerStatFFOtherView (markedTowerStatFFGroupsCached c physical present cache).2=markedTowerStatFFOtherView cache ∧
    (markedTowerStatFFGroupsCached c physical present cache).2.ff.mapped=cache.ff.mapped ∧
    markedTowerNamespaceView markedTowerStatFFDPSelect (markedTowerStatFFGroupsCached c physical present cache).2.ff.dictionary=
      markedTowerNamespaceView markedTowerStatFFDPSelect cache.ff.dictionary := by
  dsimp only [markedTowerStatFFGroupsCached]
  cases found : markedTowerNamespaceFind markedTowerStatFFGroupsSelect (c,physical+bitValue present,present) cache.ff.dictionary with
  | some _ => exact ⟨rfl,rfl,rfl⟩
  | none =>
    refine ⟨?_,rfl,?_⟩
    · exact (marked_tower_stat_FF_ENTIRE_groups_assignment _ _ cache.ff.dictionary markedTowerStatFFOtherSelect
        (fun _ _ => by simp [markedTowerStatFFOtherSelect,markedTowerStatFFGroupEntry,markedTowerPlainSourceFFGroupFlags,markedTowerStatFFFlags])).2
    · exact (marked_tower_stat_FF_ENTIRE_groups_assignment _ _ cache.ff.dictionary markedTowerStatFFDPSelect (fun _ _ => rfl)).2

theorem marked_tower_stat_FF_ENTIRE_DP_retained
    {K V : Type} (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) :
    markedTowerStatFFOtherView (markedTowerStatFFDPCached c physical allowed present cache).2=markedTowerStatFFOtherView cache ∧
    (markedTowerStatFFDPCached c physical allowed present cache).2.ff.mapped=cache.ff.mapped := by
  dsimp only [markedTowerStatFFDPCached]
  cases found : markedTowerNamespaceFind markedTowerStatFFDPSelect (c,physical+bitValue present,allowed,present) cache.ff.dictionary with
  | some _ => exact ⟨rfl,rfl⟩
  | none =>
    have prior := marked_tower_stat_FF_ENTIRE_groups_retained c physical present cache
    refine ⟨Eq.trans ?_ prior.1,prior.2.1⟩
    exact (marked_tower_stat_FF_ENTIRE_DP_assignment _ _ (markedTowerStatFFGroupsCached c physical present cache).2.ff.dictionary
      markedTowerStatFFOtherSelect
      (fun _ _ => by simp [markedTowerStatFFOtherSelect,markedTowerStatFFDPEntry,markedTowerPlainSourceFFDPFlags,markedTowerStatFFFlags])).2

theorem marked_tower_stat_FF_ENTIRE_literal_groups_returned_stored
    {K V : Type} (c physical : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) :
    markedTowerNamespaceFind markedTowerPlainSourceFFGroupRawRow
      (markedTowerPlainSourceGroupKey (c,physical+bitValue present,present) (false,true))
      (markedTowerStatFFGroupsCached c physical present cache).2.ff.dictionary=
        some (Sum.inr (.groups (markedTowerStatFFGroupsCached c physical present cache).1)) := by
  rw [marked_tower_stat_FF_ENTIRE_literal_group_find _ _ (markedTowerStatFFGroupsCached c physical present cache).2.layout,
    marked_tower_stat_FF_ENTIRE_groups_stored]
  rfl

theorem marked_tower_stat_FF_ENTIRE_literal_DP_returned_stored
    {K V : Type} (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) :
    markedTowerNamespaceFind markedTowerPlainSourceFFDPRawRow
      (markedTowerPlainSourceDPKey (c,physical+bitValue present,allowed,present) (false,true))
      (markedTowerStatFFDPCached c physical allowed present cache).2.ff.dictionary=
        some (Sum.inr (.dp (markedTowerStatFFDPCached c physical allowed present cache).1)) := by
  rw [marked_tower_stat_FF_ENTIRE_literal_DP_find _ _ (markedTowerStatFFDPCached c physical allowed present cache).2.layout,
    marked_tower_stat_FF_ENTIRE_DP_stored]
  rfl

theorem marked_tower_stat_FF_ENTIRE_groups_repeat
    {K V : Type} (c physical : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) :
    let run := markedTowerStatFFGroupsCached c physical present cache
    markedTowerStatFFGroupsCached c physical present run.2=(run.1,run.2) :=
  marked_tower_stat_FF_ENTIRE_groups_hit _ _ _ _ _ (marked_tower_stat_FF_ENTIRE_groups_stored _ _ _ _)

theorem marked_tower_stat_FF_ENTIRE_DP_repeat
    {K V : Type} (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) :
    let run := markedTowerStatFFDPCached c physical allowed present cache
    markedTowerStatFFDPCached c physical allowed present run.2=(run.1,run.2) :=
  marked_tower_stat_FF_ENTIRE_DP_hit _ _ _ _ _ _ (marked_tower_stat_FF_ENTIRE_DP_stored _ _ _ _ _)

/-- A GROUPS hit on a solve miss skips its engine. The remaining
mask loop consumes the CURRENT helper stock, and only its actual output
is written to the SAME global dictionary. -/
theorem marked_tower_stat_FF_ENTIRE_DP_miss_groups_hit
    {K V : Type} (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V)
    (groups : MarkedTowerStatShapeGroups)
    (missing : markedTowerNamespaceFind markedTowerStatFFDPSelect (c,physical+bitValue present,allowed,present) cache.ff.dictionary=none)
    (found : markedTowerNamespaceFind markedTowerStatFFGroupsSelect (c,physical+bitValue present,present) cache.ff.dictionary=some groups) :
    let run := markedTowerStatSolveGroups c allowed groups [] cache.stock
    (markedTowerStatFFDPCached c physical allowed present cache).1=run.1 ∧
    (markedTowerStatFFDPCached c physical allowed present cache).2.stock=run.2 ∧
    (markedTowerStatFFDPCached c physical allowed present cache).2.ff.dictionary=
      markedTowerNamespaceStore markedTowerStatFFDPSelect (fun pair => markedTowerStatFFDPEntry pair.1 pair.2)
        (c,physical+bitValue present,allowed,present) run.1 cache.ff.dictionary := by
  dsimp only [markedTowerStatFFDPCached]
  simp only [missing,marked_tower_stat_FF_ENTIRE_groups_hit c physical present cache groups found]
  exact ⟨True.intro,rfl,rfl⟩

theorem marked_tower_stat_FF_ENTIRE_source_zero_error
    {K V : Type} (physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) (invalid : allowed≠0) :
    markedTowerStatFFSource 0 physical allowed present cache=.error (0,allowed) := by
  simp only [markedTowerStatFFSource,ite_true,ite_eq_right invalid]

theorem marked_tower_stat_FF_ENTIRE_source_zero_early_LRU
    {K V : Type} (physical : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) :
    markedTowerStatFFSource 0 physical 0 present cache=
      .ok ((markedTowerStatC0Cached physical present cache.stock).1,
        {cache with stock:=(markedTowerStatC0Cached physical present cache.stock).2}) := rfl

theorem marked_tower_stat_FF_ENTIRE_source_retained
    {K V : Type} (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V)
    (run : MarkedTowerStatSolveTable×MarkedTowerStatFFContext K V)
    (execution : markedTowerStatFFSource c physical allowed present cache=.ok run) :
    markedTowerStatFFOtherView run.2=markedTowerStatFFOtherView cache ∧ run.2.ff.mapped=cache.ff.mapped := by
  by_cases zero : c=0
  · subst c
    by_cases valid : allowed=0
    · subst allowed
      have returned := Except.ok.inj (by simpa only [markedTowerStatFFSource,ite_true] using execution)
      rw [←returned]
      exact ⟨rfl,rfl⟩
    · rw [marked_tower_stat_FF_ENTIRE_source_zero_error physical allowed present cache valid] at execution
      cases execution
  · have returned := Except.ok.inj (by simpa only [markedTowerStatFFSource,ite_eq_right zero] using execution)
    rw [←returned]
    exact marked_tower_stat_FF_ENTIRE_DP_retained c physical allowed present cache

theorem marked_tower_stat_FF_ENTIRE_source_success_iff
    {K V : Type} (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) :
    (∃ run,markedTowerStatFFSource c physical allowed present cache=.ok run) ↔ c≠0 ∨ allowed=0 := by
  by_cases zero : c=0
  · subst c
    by_cases valid : allowed=0
    · subst allowed
      exact ⟨fun _ => Or.inr rfl,fun _ => ⟨_,rfl⟩⟩
    · constructor
      · rintro ⟨run,execution⟩
        rw [marked_tower_stat_FF_ENTIRE_source_zero_error physical allowed present cache valid] at execution
        cases execution
      · rintro (impossible | impossible)
        · exact False.elim (impossible rfl)
        · exact False.elim (valid impossible)
  · exact ⟨fun _ => Or.inl zero,fun _ => ⟨_,by rw [markedTowerStatFFSource,ite_eq_right zero]⟩⟩

/-- The statistical branch checks BOTH refinement flags before ANY
early zero-LRU, global lookup or helper execution. -/
noncomputable def markedTowerStatFFModeSource {K V : Type} (refined : Bool)
    (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) :
    Except (String ⊕ (Nat×Nat)) (MarkedTowerStatSolveTable×MarkedTowerStatFFContext K V) :=
  if refined then .error (.inl "choose exact-multiset or sufficient-statistic refinement")
  else match markedTowerStatFFSource c physical allowed present cache with
    | .error payload => .error (.inr payload)
    | .ok run => .ok run

theorem marked_tower_stat_FF_ENTIRE_mixed_mode_error
    {K V : Type} (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) :
    markedTowerStatFFModeSource true c physical allowed present cache=
      .error (.inl "choose exact-multiset or sufficient-statistic refinement") := rfl

theorem marked_tower_stat_FF_ENTIRE_mode_source_success
    {K V : Type} (refined : Bool) (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V)
    (run : MarkedTowerStatSolveTable×MarkedTowerStatFFContext K V) :
    markedTowerStatFFModeSource refined c physical allowed present cache=.ok run ↔
      refined=false ∧ markedTowerStatFFSource c physical allowed present cache=.ok run := by
  cases refined with
  | true => simp [markedTowerStatFFModeSource]
  | false =>
    cases execution : markedTowerStatFFSource c physical allowed present cache with
    | error _ => simp [markedTowerStatFFModeSource,execution]
    | ok result => simp [markedTowerStatFFModeSource,execution]

/-- Complete original graph/count/getter interface for the ACTUAL
statistical GLOBAL dispatcher on physical inputs: exact mode and zero
errors, genuine warm hits/misses, native stored values, all literal
key coordinates and EVERY independent nonstatistical FF population.
No grammar, mathematical answer or dictionary-correctness callback is
given: all model fields describe actual native execution histories. -/
theorem marked_tower_stat_FF_ENTIRE_original_graph_getter_complete
    {K V : Type} (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V)
    (valid : c≠0 ∨ allowed=0) :
    ∃ run,markedTowerStatFFModeSource false c physical allowed present cache=.ok run ∧
      (run.1.map Prod.fst).Nodup ∧
      markedTowerStatFFOtherView run.2=markedTowerStatFFOtherView cache ∧ run.2.ff.mapped=cache.ff.mapped ∧
      (∀ wanted,(markedTowerStatSolveGet wanted run.1).1=
        (finiteCardinality ⟨subtypeListing (markedTowerStatSolveGraphListing c physical allowed present)
          (fun graph => markedTowerStatSolveGraphKey graph=wanted)⟩ : Int)) ∧
      ∀ wanted slot,markedTowerStatResultComponent slot (markedTowerStatSolveGet wanted run.1)=
        ((markedTowerStatSolveGraphListing c physical allowed present).elements.map (fun graph =>
          markedTowerStatSolveGraphComponent graph slot*(if markedTowerStatSolveGraphKey graph=wanted then 1 else 0))).sum := by
  obtain ⟨run,execution⟩ := (marked_tower_stat_FF_ENTIRE_source_success_iff c physical allowed present cache).mpr valid
  have retained := marked_tower_stat_FF_ENTIRE_source_retained c physical allowed present cache run execution
  exact ⟨run,(marked_tower_stat_FF_ENTIRE_mode_source_success false c physical allowed present cache run).mpr ⟨rfl,execution⟩,
    (marked_tower_stat_FF_ENTIRE_source_dictionary_census c physical allowed present cache run execution).1,
    retained.1,retained.2,
    marked_tower_stat_FF_ENTIRE_source_get_original_graph_cardinality c physical allowed present cache run execution,
    marked_tower_stat_FF_ENTIRE_source_get_original_graph_fiber c physical allowed present cache run execution⟩

end ReducibleFlow.Formal

-- FR659: all natural raw free inputs, actual errors and original graph getters.

namespace ReducibleFlow.Formal
open Classical

/-- The four literal ValueError payload shapes reached by statistical
solve. Return flags in tuples are the source's normalized 0/1 values. -/
inductive MarkedTowerStatRawFFError where
  | refinement : String → MarkedTowerStatRawFFError
  | zeroMask : Nat×Nat → MarkedTowerStatRawFFError
  | constructor : Nat×Nat×Nat → MarkedTowerStatRawFFError
  | tree : Nat×Nat×Nat×List Nat → MarkedTowerStatRawFFError

theorem marked_tower_stat_raw_FF_ENTIRE_group_key_valid
    {K V : Type} (c ff : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) (groups : MarkedTowerStatShapeGroups)
    (found : markedTowerNamespaceFind markedTowerStatFFGroupsSelect (c,ff,present) cache.ff.dictionary=some groups) :
    bitValue present≤ff := by
  obtain ⟨physical,same,_,_⟩ := marked_tower_source_memo_ENTIRE_find _ _ _ cache.groupModels groups
    ((marked_tower_namespace_ENTIRE_lookup _ _ _).symm.trans found)
  change ff=physical+bitValue present at same
  omega

theorem marked_tower_stat_raw_FF_ENTIRE_DP_key_valid
    {K V : Type} (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) (table : MarkedTowerStatSolveTable)
    (found : markedTowerNamespaceFind markedTowerStatFFDPSelect (c,ff,allowed,present) cache.ff.dictionary=some table) :
    bitValue present≤ff := by
  obtain ⟨physical,same,_,_,_,_⟩ := marked_tower_source_memo_ENTIRE_find _ _ _ cache.dpModels table
    ((marked_tower_namespace_ENTIRE_lookup _ _ _).symm.trans found)
  change ff=physical+bitValue present at same
  omega

theorem marked_tower_stat_raw_FF_ENTIRE_zero_key_valid
    (ff : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) (table : MarkedTowerStatC0Table)
    (found : markedTowerSourceMemoFind (ff,present) cache.zeroCones=some table) : bitValue present≤ff := by
  obtain ⟨physical,flag,same,_,_⟩ := marked_tower_source_memo_ENTIRE_find _ _ _ cache.zeroModels table found
  have flags : flag=present := congrArg Prod.snd same
  subst flag
  have count := congrArg Prod.fst same
  change physical+bitValue present=ff at count
  omega

theorem marked_tower_stat_raw_FF_ENTIRE_tree_key_valid
    (c ff : Nat) (present : Bool) (predecessors : List Nat) (cache : MarkedTowerStatTreeContext) (table : MarkedTowerStatResultTable)
    (found : markedTowerSourceMemoFind (c,ff,present,predecessors) cache.trees=some table) : bitValue present≤ff := by
  obtain ⟨input,same,_,_⟩ := marked_tower_source_memo_ENTIRE_find _ _ _ cache.treeModels table found
  have flags : input.present=present := congrArg (fun key : MarkedTowerStatTreeRawKey => key.2.2.1) same
  have count := congrArg (fun key : MarkedTowerStatTreeRawKey => key.2.1) same
  change input.physical+bitValue input.present=ff at count
  rw [flags] at count
  omega

theorem marked_tower_stat_raw_FF_ENTIRE_invalid_group_miss
    {K V : Type} (c ff : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) (invalid : ¬bitValue present≤ff) :
    markedTowerNamespaceFind markedTowerStatFFGroupsSelect (c,ff,present) cache.ff.dictionary=none := by
  cases found : markedTowerNamespaceFind markedTowerStatFFGroupsSelect (c,ff,present) cache.ff.dictionary with
  | none => rfl
  | some groups => exact False.elim (invalid (marked_tower_stat_raw_FF_ENTIRE_group_key_valid c ff present cache groups found))

theorem marked_tower_stat_raw_FF_ENTIRE_invalid_DP_miss
    {K V : Type} (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) (invalid : ¬bitValue present≤ff) :
    markedTowerNamespaceFind markedTowerStatFFDPSelect (c,ff,allowed,present) cache.ff.dictionary=none := by
  cases found : markedTowerNamespaceFind markedTowerStatFFDPSelect (c,ff,allowed,present) cache.ff.dictionary with
  | none => rfl
  | some table => exact False.elim (invalid (marked_tower_stat_raw_FF_ENTIRE_DP_key_valid c ff allowed present cache table found))

theorem marked_tower_stat_raw_FF_ENTIRE_invalid_zero_miss
    (ff : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) (invalid : ¬bitValue present≤ff) :
    markedTowerSourceMemoFind (ff,present) cache.zeroCones=none := by
  cases found : markedTowerSourceMemoFind (ff,present) cache.zeroCones with
  | none => rfl
  | some table => exact False.elim (invalid (marked_tower_stat_raw_FF_ENTIRE_zero_key_valid ff present cache table found))

theorem marked_tower_stat_raw_FF_ENTIRE_invalid_tree_miss
    (c ff : Nat) (present : Bool) (predecessors : List Nat) (cache : MarkedTowerStatTreeContext) (invalid : ¬bitValue present≤ff) :
    markedTowerSourceMemoFind (c,ff,present,predecessors) cache.trees=none := by
  cases found : markedTowerSourceMemoFind (c,ff,present,predecessors) cache.trees with
  | none => rfl
  | some table => exact False.elim (invalid (marked_tower_stat_raw_FF_ENTIRE_tree_key_valid c ff present predecessors cache table found))

/-- The TREE LRU lookup occurs before the actual nf validation.
Its zero-cone raw predecessor tuple is literally empty. -/
noncomputable def markedTowerStatRawC0Tree (ff : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) :
    Except MarkedTowerStatRawFFError (MarkedTowerStatResultTable×MarkedTowerStatTreeContext) :=
  match markedTowerSourceMemoFind (0,ff,present,[]) cache.trees with
  | some table => .ok (table,cache)
  | none =>
    if valid : bitValue present≤ff then
      let input := markedTowerStatC0TreeInput (ff-bitValue present) present
      let run := input.nativeBody cache.helpers
      have key : input.rawKey=(0,ff,present,[]) := by
        rw [marked_tower_stat_tree_ENTIRE_c0_literal_key]
        congr 2
        omega
      have correct : MarkedTowerStatTreeMemoCorrect (0,ff,present,[]) run.1 := ⟨input,key,cache.helpers,rfl⟩
      .ok (run.1,{cache with
        trees:=markedTowerSourceMemoStore (0,ff,present,[]) run.1 cache.trees
        helpers:=run.2
        treeModels:=marked_tower_source_memo_ENTIRE_store _ _ _ _ cache.treeModels correct})
    else .error (.tree (0,ff,bitValue present,[]))

theorem marked_tower_stat_raw_FF_ENTIRE_c0_tree_normalized
    (physical : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) :
    markedTowerStatRawC0Tree (physical+bitValue present) present cache=
      .ok (markedTowerStatTreeCached (markedTowerStatC0TreeInput physical present) cache) := by
  have valid : bitValue present≤physical+bitValue present := by omega
  have count : physical+bitValue present-bitValue present=physical := by omega
  unfold markedTowerStatRawC0Tree
  cases found : markedTowerSourceMemoFind (0,physical+bitValue present,present,[]) cache.trees with
  | some table =>
    exact congrArg Except.ok (marked_tower_stat_tree_ENTIRE_cached_hit (markedTowerStatC0TreeInput physical present) cache table found).symm
  | none =>
    have missing : markedTowerSourceMemoFind (markedTowerStatC0TreeInput physical present).rawKey cache.trees=none := found
    rw [markedTowerStatTreeCached,missing]
    simp only [dite_eq_left valid,count]
    rfl

theorem marked_tower_stat_raw_FF_ENTIRE_c0_tree_invalid
    (ff : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) (invalid : ¬bitValue present≤ff) :
    markedTowerStatRawC0Tree ff present cache=.error (.tree (0,ff,bitValue present,[])) := by
  rw [markedTowerStatRawC0Tree,marked_tower_stat_raw_FF_ENTIRE_invalid_tree_miss 0 ff present [] cache invalid,dite_eq_right invalid]

theorem marked_tower_stat_raw_FF_ENTIRE_c0_tree_success
    (ff : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext)
    (run : MarkedTowerStatResultTable×MarkedTowerStatTreeContext)
    (execution : markedTowerStatRawC0Tree ff present cache=.ok run) :
    bitValue present≤ff ∧ run=markedTowerStatTreeCached (markedTowerStatC0TreeInput (ff-bitValue present) present) cache := by
  by_cases valid : bitValue present≤ff
  · have count : ff-bitValue present+bitValue present=ff := by omega
    have normalized := marked_tower_stat_raw_FF_ENTIRE_c0_tree_normalized (ff-bitValue present) present cache
    rw [count] at normalized
    rw [normalized] at execution
    exact ⟨valid,(Except.ok.inj execution).symm⟩
  · rw [marked_tower_stat_raw_FF_ENTIRE_c0_tree_invalid ff present cache valid] at execution
    cases execution

/-- The DISTINCT flattened zero LRU is checked first, followed by
the actual TREE LRU. Exceptions never become stored zero dictionaries. -/
noncomputable def markedTowerStatRawC0Cached (ff : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) :
    Except MarkedTowerStatRawFFError (MarkedTowerStatSolveTable×MarkedTowerStatTreeContext) :=
  match markedTowerSourceMemoFind (ff,present) cache.zeroCones with
  | some table => .ok (table,cache)
  | none =>
    match execution : markedTowerStatRawC0Tree ff present cache with
    | .error payload => .error payload
    | .ok run =>
      let table := markedTowerStatC0Entries run.1 []
      have correct : MarkedTowerStatC0MemoCorrect (ff,present) table := by
        have successful := marked_tower_stat_raw_FF_ENTIRE_c0_tree_success ff present cache run execution
        have count : ff-bitValue present+bitValue present=ff := by omega
        obtain ⟨helpers,same⟩ := marked_tower_stat_tree_ENTIRE_cached_native_provenance
          (markedTowerStatC0TreeInput (ff-bitValue present) present) cache
        exact ⟨ff-bitValue present,present,Prod.ext count rfl,helpers,
          congrArg (fun tree => markedTowerStatC0Entries tree []) ((congrArg Prod.fst successful.2).trans same)⟩
      .ok (table,{run.2 with
        zeroCones:=markedTowerSourceMemoStore (ff,present) table run.2.zeroCones
        zeroModels:=marked_tower_source_memo_ENTIRE_store _ _ _ _ run.2.zeroModels correct})

theorem marked_tower_stat_raw_FF_ENTIRE_c0_cached_normalized
    (physical : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) :
    markedTowerStatRawC0Cached (physical+bitValue present) present cache=.ok (markedTowerStatC0Cached physical present cache) := by
  unfold markedTowerStatRawC0Cached markedTowerStatC0Cached
  cases found : markedTowerSourceMemoFind (physical+bitValue present,present) cache.zeroCones with
  | some _ => rfl
  | none =>
    dsimp only
    split
    next payload failed =>
      have same := marked_tower_stat_raw_FF_ENTIRE_c0_tree_normalized physical present cache
      rw [failed] at same
      cases same
    next run successful =>
      have same := (Except.ok.inj ((marked_tower_stat_raw_FF_ENTIRE_c0_tree_normalized physical present cache).symm.trans successful)).symm
      subst run
      rfl

theorem marked_tower_stat_raw_FF_ENTIRE_c0_cached_invalid
    (ff : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) (invalid : ¬bitValue present≤ff) :
    markedTowerStatRawC0Cached ff present cache=.error (.tree (0,ff,bitValue present,[])) := by
  rw [markedTowerStatRawC0Cached,marked_tower_stat_raw_FF_ENTIRE_invalid_zero_miss ff present cache invalid]
  dsimp only
  split
  next payload failed =>
    have same := Except.error.inj (failed.symm.trans (marked_tower_stat_raw_FF_ENTIRE_c0_tree_invalid ff present cache invalid))
    subst payload
    rfl
  next run successful =>
    have same := (marked_tower_stat_raw_FF_ENTIRE_c0_tree_invalid ff present cache invalid).symm.trans successful
    cases same

/-- Raw GLOBAL group lookup precedes _FFDP construction and its
original nf validation. Successful miss stores the ACTUAL native value. -/
noncomputable def markedTowerStatRawFFGroupsCached {K V : Type} (c ff : Nat) (present : Bool)
    (cache : MarkedTowerStatFFContext K V) :
    Except MarkedTowerStatRawFFError (MarkedTowerStatShapeGroups×MarkedTowerStatFFContext K V) :=
  match markedTowerNamespaceFind markedTowerStatFFGroupsSelect (c,ff,present) cache.ff.dictionary with
  | some groups => .ok (groups,cache)
  | none =>
    if valid : bitValue present≤ff then
      let run := markedTowerStatShapeGroupsEngine c (ff-bitValue present) present cache.stock
      have native : MarkedTowerStatFFGroupsNative (c,ff,present) run.1 :=
        ⟨ff-bitValue present,by change ff=ff-bitValue present+bitValue present;omega,cache.stock,rfl⟩
      .ok (run.1,markedTowerStatFFStoreGroups (c,ff,present) run.1 native {cache with stock:=run.2})
    else .error (.constructor (c,ff,bitValue present))

theorem marked_tower_stat_raw_FF_ENTIRE_groups_normalized
    {K V : Type} (c physical : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) :
    markedTowerStatRawFFGroupsCached c (physical+bitValue present) present cache=.ok (markedTowerStatFFGroupsCached c physical present cache) := by
  have valid : bitValue present≤physical+bitValue present := by omega
  have count : physical+bitValue present-bitValue present=physical := by omega
  dsimp only [markedTowerStatRawFFGroupsCached,markedTowerStatFFGroupsCached]
  cases found : markedTowerNamespaceFind markedTowerStatFFGroupsSelect (c,physical+bitValue present,present) cache.ff.dictionary with
  | some _ => rfl
  | none => simp only [dite_eq_left valid,count]

theorem marked_tower_stat_raw_FF_ENTIRE_groups_invalid
    {K V : Type} (c ff : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) (invalid : ¬bitValue present≤ff) :
    markedTowerStatRawFFGroupsCached c ff present cache=.error (.constructor (c,ff,bitValue present)) := by
  rw [markedTowerStatRawFFGroupsCached,marked_tower_stat_raw_FF_ENTIRE_invalid_group_miss c ff present cache invalid,dite_eq_right invalid]

theorem marked_tower_stat_raw_FF_ENTIRE_groups_success
    {K V : Type} (c ff : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V)
    (run : MarkedTowerStatShapeGroups×MarkedTowerStatFFContext K V)
    (execution : markedTowerStatRawFFGroupsCached c ff present cache=.ok run) :
    bitValue present≤ff ∧ run=markedTowerStatFFGroupsCached c (ff-bitValue present) present cache ∧
      MarkedTowerStatFFGroupsNative (c,ff,present) run.1 := by
  by_cases valid : bitValue present≤ff
  · have count : ff-bitValue present+bitValue present=ff := by omega
    have normalized := marked_tower_stat_raw_FF_ENTIRE_groups_normalized c (ff-bitValue present) present cache
    rw [count] at normalized
    rw [normalized] at execution
    have same := (Except.ok.inj execution).symm
    refine ⟨valid,same,?_⟩
    have native := marked_tower_stat_FF_ENTIRE_groups_native c (ff-bitValue present) present cache
    rw [count,←same] at native
    exact native
  · rw [marked_tower_stat_raw_FF_ENTIRE_groups_invalid c ff present cache valid] at execution
    cases execution

/-- Raw GLOBAL DP lookup, then the actual GLOBAL groups lookup,
then only current mask/cell work. Errors propagate before parent storage. -/
noncomputable def markedTowerStatRawFFDPCached {K V : Type} (c ff allowed : Nat) (present : Bool)
    (cache : MarkedTowerStatFFContext K V) :
    Except MarkedTowerStatRawFFError (MarkedTowerStatSolveTable×MarkedTowerStatFFContext K V) :=
  match markedTowerNamespaceFind markedTowerStatFFDPSelect (c,ff,allowed,present) cache.ff.dictionary with
  | some table => .ok (table,cache)
  | none =>
    match execution : markedTowerStatRawFFGroupsCached c ff present cache with
    | .error payload => .error payload
    | .ok groups =>
      let run := markedTowerStatSolveGroups c allowed groups.1 [] groups.2.stock
      have successful := marked_tower_stat_raw_FF_ENTIRE_groups_success c ff present cache groups execution
      have native : MarkedTowerStatFFDPNative (c,ff,allowed,present) run.1 :=
        ⟨ff-bitValue present,by change ff=ff-bitValue present+bitValue present;have valid := successful.1;omega,groups.1,successful.2.2,groups.2.stock,rfl⟩
      .ok (run.1,markedTowerStatFFStoreDP (c,ff,allowed,present) run.1 native {groups.2 with stock:=run.2})

theorem marked_tower_stat_raw_FF_ENTIRE_DP_normalized
    {K V : Type} (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) :
    markedTowerStatRawFFDPCached c (physical+bitValue present) allowed present cache=.ok (markedTowerStatFFDPCached c physical allowed present cache) := by
  dsimp only [markedTowerStatRawFFDPCached,markedTowerStatFFDPCached]
  cases found : markedTowerNamespaceFind markedTowerStatFFDPSelect (c,physical+bitValue present,allowed,present) cache.ff.dictionary with
  | some _ => rfl
  | none =>
    dsimp only
    split
    next payload failed =>
      have same := marked_tower_stat_raw_FF_ENTIRE_groups_normalized c physical present cache
      rw [failed] at same
      cases same
    next groups successful =>
      have same := (Except.ok.inj ((marked_tower_stat_raw_FF_ENTIRE_groups_normalized c physical present cache).symm.trans successful)).symm
      subst groups
      rfl

theorem marked_tower_stat_raw_FF_ENTIRE_DP_invalid
    {K V : Type} (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) (invalid : ¬bitValue present≤ff) :
    markedTowerStatRawFFDPCached c ff allowed present cache=.error (.constructor (c,ff,bitValue present)) := by
  rw [markedTowerStatRawFFDPCached,marked_tower_stat_raw_FF_ENTIRE_invalid_DP_miss c ff allowed present cache invalid]
  dsimp only
  split
  next payload failed =>
    have same := Except.error.inj (failed.symm.trans (marked_tower_stat_raw_FF_ENTIRE_groups_invalid c ff present cache invalid))
    subst payload
    rfl
  next groups successful =>
    have same := (marked_tower_stat_raw_FF_ENTIRE_groups_invalid c ff present cache invalid).symm.trans successful
    cases same

/-- Actual statistical solve for ALL natural raw ff inputs. The
mixed-mode check and zero-mask check retain source precedence; the
zero path uses its separate LRU/TREE path before any GLOBAL lookup. -/
noncomputable def markedTowerStatRawFFSource {K V : Type} (refined : Bool) (c ff allowed : Nat) (present : Bool)
    (cache : MarkedTowerStatFFContext K V) :
    Except MarkedTowerStatRawFFError (MarkedTowerStatSolveTable×MarkedTowerStatFFContext K V) :=
  if refined then .error (.refinement "choose exact-multiset or sufficient-statistic refinement")
  else if c=0 then
    if allowed=0 then
      match markedTowerStatRawC0Cached ff present cache.stock with
      | .error payload => .error payload
      | .ok run => .ok (run.1,{cache with stock:=run.2})
    else .error (.zeroMask (c,allowed))
  else markedTowerStatRawFFDPCached c ff allowed present cache

/-- Only the representation of ValueError payloads changes across
the physical/raw input interfaces; successful values and caches do not. -/
def markedTowerStatRawFFLift {A : Type} : Except (String ⊕ (Nat×Nat)) A → Except MarkedTowerStatRawFFError A
  | .ok value => .ok value
  | .error (.inl message) => .error (.refinement message)
  | .error (.inr payload) => .error (.zeroMask payload)

theorem marked_tower_stat_raw_FF_ENTIRE_lift_success
    {A : Type} (result : Except (String ⊕ (Nat×Nat)) A) (value : A) :
    markedTowerStatRawFFLift result=.ok value ↔ result=.ok value := by
  cases result with
  | ok _ => simp only [markedTowerStatRawFFLift,Except.ok.injEq]
  | error payload => cases payload <;> simp [markedTowerStatRawFFLift]

/-- Complete cache histories agree on a physical input, not merely
the resulting count. No source lookup or error check is reordered. -/
theorem marked_tower_stat_raw_FF_ENTIRE_source_normalized
    {K V : Type} (refined : Bool) (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) :
    markedTowerStatRawFFSource refined c (physical+bitValue present) allowed present cache=
      markedTowerStatRawFFLift (markedTowerStatFFModeSource refined c physical allowed present cache) := by
  cases refined with
  | true => rfl
  | false =>
    by_cases zero : c=0
    · subst c
      by_cases valid : allowed=0
      · subst allowed
        simp only [markedTowerStatRawFFSource,markedTowerStatFFModeSource,markedTowerStatFFSource,
          Bool.false_eq_true,ite_false,ite_true,marked_tower_stat_raw_FF_ENTIRE_c0_cached_normalized,markedTowerStatRawFFLift]
      · simp only [markedTowerStatRawFFSource,markedTowerStatFFModeSource,markedTowerStatFFSource,
          Bool.false_eq_true,ite_false,ite_true,ite_eq_right valid,markedTowerStatRawFFLift]
    · simp only [markedTowerStatRawFFSource,markedTowerStatFFModeSource,markedTowerStatFFSource,
        Bool.false_eq_true,ite_false,ite_eq_right zero,marked_tower_stat_raw_FF_ENTIRE_DP_normalized,markedTowerStatRawFFLift]

theorem marked_tower_stat_raw_FF_ENTIRE_source_normalized_success
    {K V : Type} (refined : Bool) (c physical allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V)
    (run : MarkedTowerStatSolveTable×MarkedTowerStatFFContext K V) :
    markedTowerStatRawFFSource refined c (physical+bitValue present) allowed present cache=.ok run ↔
      markedTowerStatFFModeSource refined c physical allowed present cache=.ok run := by
  rw [marked_tower_stat_raw_FF_ENTIRE_source_normalized]
  exact marked_tower_stat_raw_FF_ENTIRE_lift_success _ _

theorem marked_tower_stat_raw_FF_ENTIRE_mixed_mode_error
    {K V : Type} (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) :
    markedTowerStatRawFFSource true c ff allowed present cache=
      .error (.refinement "choose exact-multiset or sufficient-statistic refinement") := rfl

/-- The zero mask fails before either free-count validation or LRU. -/
theorem marked_tower_stat_raw_FF_ENTIRE_zero_mask_error
    {K V : Type} (ff allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) (invalid : allowed≠0) :
    markedTowerStatRawFFSource false 0 ff allowed present cache=.error (.zeroMask (0,allowed)) := by
  simp only [markedTowerStatRawFFSource,Bool.false_eq_true,ite_false,ite_true,ite_eq_right invalid]

/-- Zero free-count failure is the TREE error with an EMPTY actual
predecessor tuple, after BOTH native LRU misses have been derived. -/
theorem marked_tower_stat_raw_FF_ENTIRE_zero_free_error
    {K V : Type} (ff : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) (invalid : ¬bitValue present≤ff) :
    markedTowerStatRawFFSource false 0 ff 0 present cache=.error (.tree (0,ff,bitValue present,[])) := by
  simp only [markedTowerStatRawFFSource,Bool.false_eq_true,ite_false,ite_true,
    marked_tower_stat_raw_FF_ENTIRE_c0_cached_invalid ff present cache.stock invalid]

/-- Positive free-count failure is the THREE-field _FFDP constructor
error, after actual DP and GROUPS lookup. No helper work or parent store
occurs on this branch. -/
theorem marked_tower_stat_raw_FF_ENTIRE_positive_free_error
    {K V : Type} (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V)
    (positive : c≠0) (invalid : ¬bitValue present≤ff) :
    markedTowerStatRawFFSource false c ff allowed present cache=.error (.constructor (c,ff,bitValue present)) := by
  simp only [markedTowerStatRawFFSource,Bool.false_eq_true,ite_false,ite_eq_right positive,
    marked_tower_stat_raw_FF_ENTIRE_DP_invalid c ff allowed present cache invalid]

/-- The exact successful raw-input boundary is DERIVED from native
histories and all source errors. Invalid inputs are included, not assumed
away, and never represented by a default zero-valued graph table. -/
theorem marked_tower_stat_raw_FF_ENTIRE_source_success_iff
    {K V : Type} (refined : Bool) (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) :
    (∃ run,markedTowerStatRawFFSource refined c ff allowed present cache=.ok run) ↔
      refined=false ∧ bitValue present≤ff ∧ (c≠0 ∨ allowed=0) := by
  cases refined with
  | true => simp [marked_tower_stat_raw_FF_ENTIRE_mixed_mode_error]
  | false =>
    by_cases valid : bitValue present≤ff
    · have count : ff-bitValue present+bitValue present=ff := by omega
      constructor
      · rintro ⟨run,execution⟩
        have bridge := marked_tower_stat_raw_FF_ENTIRE_source_normalized_success false c (ff-bitValue present) allowed present cache run
        rw [count] at bridge
        have old := (marked_tower_stat_FF_ENTIRE_mode_source_success false c (ff-bitValue present) allowed present cache run).mp (bridge.mp execution)
        exact ⟨rfl,valid,(marked_tower_stat_FF_ENTIRE_source_success_iff c (ff-bitValue present) allowed present cache).mp ⟨run,old.2⟩⟩
      · rintro ⟨_,_,boundary⟩
        obtain ⟨run,execution⟩ := (marked_tower_stat_FF_ENTIRE_source_success_iff c (ff-bitValue present) allowed present cache).mpr boundary
        have bridge := marked_tower_stat_raw_FF_ENTIRE_source_normalized_success false c (ff-bitValue present) allowed present cache run
        rw [count] at bridge
        exact ⟨run,bridge.mpr ((marked_tower_stat_FF_ENTIRE_mode_source_success false c (ff-bitValue present) allowed present cache run).mpr ⟨rfl,execution⟩)⟩
    · constructor
      · rintro ⟨run,execution⟩
        by_cases zero : c=0
        · subst c
          by_cases mask : allowed=0
          · subst allowed
            rw [marked_tower_stat_raw_FF_ENTIRE_zero_free_error ff present cache valid] at execution
            cases execution
          · rw [marked_tower_stat_raw_FF_ENTIRE_zero_mask_error ff allowed present cache mask] at execution
            cases execution
        · rw [marked_tower_stat_raw_FF_ENTIRE_positive_free_error c ff allowed present cache zero valid] at execution
          cases execution
      · rintro ⟨_,impossible,_⟩
        exact False.elim (valid impossible)

/-- Independent original raw free stock, with the actual last free
vertex pinned as the return. The impossible zero-stock/return input is
still handled by the source error theorems above. -/
def markedTowerStatRawFFReturn (ff : Nat) : (present : Bool) → Option (Fin ff)
  | false => none
  | true => match ff with
    | 0 => none
    | physical+1 => some (Fin.last physical)

abbrev MarkedTowerStatRawFFGraphEscape (c ff allowed : Nat) (present : Bool) :=
  Sigma (fun assembly : LevelAssembly (Fin c) (Fin ff)
    (fun i => allowed.testBit i.val=true) (markedTowerStatRawFFReturn ff present) =>
      LevelFreeEscapeBits (finListing c) (finListing ff) assembly.val (markedTowerStatRawFFReturn ff present))

noncomputable def markedTowerStatRawFFGraphListing (c ff allowed : Nat) (present : Bool) :
    FiniteListing (MarkedTowerStatRawFFGraphEscape c ff allowed present) :=
  sigmaListing (levelAssemblyListing (finListing c) (finListing ff)
    (fun i => allowed.testBit i.val=true) (markedTowerStatRawFFReturn ff present))
    (fun assembly => levelFreeEscapeBitsListing (finListing c) (finListing ff) assembly.val (markedTowerStatRawFFReturn ff present))

noncomputable def markedTowerStatRawFFGraphRawKey {c ff allowed : Nat} {present : Bool}
    (graph : MarkedTowerStatRawFFGraphEscape c ff allowed present) : MarkedTowerRefinedAssemblyRawKey :=
  markedTowerAssemblyPhysicalRefinedRawKey graph.1.val (markedTowerStatRawFFReturn ff present) graph.2

noncomputable def markedTowerStatRawFFGraphKey {c ff allowed : Nat} {present : Bool}
    (graph : MarkedTowerStatRawFFGraphEscape c ff allowed present) : MarkedTowerStatSolveKey :=
  markedTowerStatRefinedSolveKey (markedTowerStatRawFFGraphRawKey graph)

noncomputable def markedTowerStatRawFFGraphComponent {c ff allowed : Nat} {present : Bool}
    (graph : MarkedTowerStatRawFFGraphEscape c ff allowed present) (slot : MarkedTowerStatResultSlot) : Int :=
  markedTowerStatProfileComponent slot (markedTowerStatRawFFGraphRawKey graph).2.2.2.2

theorem marked_tower_stat_raw_FF_ENTIRE_normalized_graph_fiber
    (c physical allowed : Nat) (present : Bool) (wanted : MarkedTowerStatSolveKey) (slot : MarkedTowerStatResultSlot) :
    ((markedTowerStatRawFFGraphListing c (physical+bitValue present) allowed present).elements.map (fun graph =>
      markedTowerStatRawFFGraphComponent graph slot*(if markedTowerStatRawFFGraphKey graph=wanted then 1 else 0))).sum=
    ((markedTowerStatSolveGraphListing c physical allowed present).elements.map (fun graph =>
      markedTowerStatSolveGraphComponent graph slot*(if markedTowerStatSolveGraphKey graph=wanted then 1 else 0))).sum := by
  cases present <;> rfl

theorem marked_tower_stat_raw_FF_ENTIRE_normalized_graph_cardinality
    (c physical allowed : Nat) (present : Bool) (wanted : MarkedTowerStatSolveKey) :
    finiteCardinality ⟨subtypeListing (markedTowerStatRawFFGraphListing c (physical+bitValue present) allowed present)
      (fun graph => markedTowerStatRawFFGraphKey graph=wanted)⟩=
    finiteCardinality ⟨subtypeListing (markedTowerStatSolveGraphListing c physical allowed present)
      (fun graph => markedTowerStatSolveGraphKey graph=wanted)⟩ := by
  cases present <;> rfl

/-- A successful raw execution DERIVES its exact physical stock and
the SAME returned native dictionary/cache, including every warm hit. -/
theorem marked_tower_stat_raw_FF_ENTIRE_source_success_physical
    {K V : Type} (refined : Bool) (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V)
    (run : MarkedTowerStatSolveTable×MarkedTowerStatFFContext K V)
    (execution : markedTowerStatRawFFSource refined c ff allowed present cache=.ok run) :
    refined=false ∧ ff-bitValue present+bitValue present=ff ∧
      markedTowerStatFFSource c (ff-bitValue present) allowed present cache=.ok run := by
  have boundary := (marked_tower_stat_raw_FF_ENTIRE_source_success_iff refined c ff allowed present cache).mp ⟨run,execution⟩
  have valid := boundary.2.1
  have count : ff-bitValue present+bitValue present=ff := by omega
  rcases boundary with ⟨rfl,_,_⟩
  have bridge := marked_tower_stat_raw_FF_ENTIRE_source_normalized_success false c (ff-bitValue present) allowed present cache run
  rw [count] at bridge
  exact ⟨rfl,count,((marked_tower_stat_FF_ENTIRE_mode_source_success false c (ff-bitValue present) allowed present cache run).mp
    (bridge.mp execution)).2⟩

/-- EVERY raw successful getter component is the ENTIRE independent
original graph/escape fiber on the literal Fin ff physical free stock.
No legal-input, grammar, count or representation premise is supplied. -/
theorem marked_tower_stat_raw_FF_ENTIRE_source_get_original_graph_fiber
    {K V : Type} (refined : Bool) (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V)
    (run : MarkedTowerStatSolveTable×MarkedTowerStatFFContext K V)
    (execution : markedTowerStatRawFFSource refined c ff allowed present cache=.ok run)
    (wanted : MarkedTowerStatSolveKey) (slot : MarkedTowerStatResultSlot) :
    markedTowerStatResultComponent slot (markedTowerStatSolveGet wanted run.1)=
      ((markedTowerStatRawFFGraphListing c ff allowed present).elements.map (fun graph =>
        markedTowerStatRawFFGraphComponent graph slot*(if markedTowerStatRawFFGraphKey graph=wanted then 1 else 0))).sum := by
  have physical := marked_tower_stat_raw_FF_ENTIRE_source_success_physical refined c ff allowed present cache run execution
  have census := marked_tower_stat_raw_FF_ENTIRE_normalized_graph_fiber c (ff-bitValue present) allowed present wanted slot
  rw [physical.2.1] at census
  exact (marked_tower_stat_FF_ENTIRE_source_get_original_graph_fiber c (ff-bitValue present) allowed present cache run physical.2.2 wanted slot).trans census.symm

theorem marked_tower_stat_raw_FF_ENTIRE_source_get_original_graph_cardinality
    {K V : Type} (refined : Bool) (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V)
    (run : MarkedTowerStatSolveTable×MarkedTowerStatFFContext K V)
    (execution : markedTowerStatRawFFSource refined c ff allowed present cache=.ok run) (wanted : MarkedTowerStatSolveKey) :
    (markedTowerStatSolveGet wanted run.1).1=
      (finiteCardinality ⟨subtypeListing (markedTowerStatRawFFGraphListing c ff allowed present)
        (fun graph => markedTowerStatRawFFGraphKey graph=wanted)⟩ : Int) := by
  have physical := marked_tower_stat_raw_FF_ENTIRE_source_success_physical refined c ff allowed present cache run execution
  have count := marked_tower_stat_raw_FF_ENTIRE_normalized_graph_cardinality c (ff-bitValue present) allowed present wanted
  rw [physical.2.1] at count
  exact (marked_tower_stat_FF_ENTIRE_source_get_original_graph_cardinality c (ff-bitValue present) allowed present cache run physical.2.2 wanted).trans
    (congrArg (fun n : Nat => (n : Int)) count.symm)

theorem marked_tower_stat_raw_FF_ENTIRE_source_retained
    {K V : Type} (refined : Bool) (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V)
    (run : MarkedTowerStatSolveTable×MarkedTowerStatFFContext K V)
    (execution : markedTowerStatRawFFSource refined c ff allowed present cache=.ok run) :
    markedTowerStatFFOtherView run.2=markedTowerStatFFOtherView cache ∧ run.2.ff.mapped=cache.ff.mapped :=
  marked_tower_stat_FF_ENTIRE_source_retained c (ff-bitValue present) allowed present cache run
    (marked_tower_stat_raw_FF_ENTIRE_source_success_physical refined c ff allowed present cache run execution).2.2

/-- A raw positive return is stored under its actual raw ff, allowed
mask and BOTH mode bits, with the exact returned table including zeros. -/
theorem marked_tower_stat_raw_FF_ENTIRE_source_positive_literal_stored
    {K V : Type} (refined : Bool) (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V)
    (run : MarkedTowerStatSolveTable×MarkedTowerStatFFContext K V)
    (execution : markedTowerStatRawFFSource refined c ff allowed present cache=.ok run) (positive : c≠0) :
    markedTowerNamespaceFind markedTowerPlainSourceFFDPRawRow (markedTowerPlainSourceDPKey (c,ff,allowed,present) (false,true))
      run.2.ff.dictionary=some (Sum.inr (.dp run.1)) := by
  have physical := marked_tower_stat_raw_FF_ENTIRE_source_success_physical refined c ff allowed present cache run execution
  have returned := physical.2.2
  rw [markedTowerStatFFSource,ite_eq_right positive] at returned
  have same := Except.ok.inj returned
  have stored := marked_tower_stat_FF_ENTIRE_literal_DP_returned_stored c (ff-bitValue present) allowed present cache
  rw [same,physical.2.1] at stored
  exact stored

/-- Raw zero solve bypasses the GLOBAL dictionary altogether; its
actual result is stored in the DISTINCT flattened zero LRU instead. -/
theorem marked_tower_stat_raw_FF_ENTIRE_source_zero_separate_stored
    {K V : Type} (refined : Bool) (ff allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V)
    (run : MarkedTowerStatSolveTable×MarkedTowerStatFFContext K V)
    (execution : markedTowerStatRawFFSource refined 0 ff allowed present cache=.ok run) :
    run.2.ff=cache.ff ∧ markedTowerSourceMemoFind (ff,present) run.2.stock.zeroCones=some run.1 := by
  have boundary := (marked_tower_stat_raw_FF_ENTIRE_source_success_iff refined 0 ff allowed present cache).mp ⟨run,execution⟩
  have mask : allowed=0 := boundary.2.2.resolve_left (fun impossible => impossible rfl)
  subst allowed
  have physical := marked_tower_stat_raw_FF_ENTIRE_source_success_physical refined 0 ff 0 present cache run execution
  have returned := Except.ok.inj ((marked_tower_stat_FF_ENTIRE_source_zero_early_LRU (ff-bitValue present) present cache).symm.trans physical.2.2)
  rw [←returned]
  refine ⟨rfl,?_⟩
  have stored := marked_tower_stat_tree_ENTIRE_c0_cached_stored (ff-bitValue present) present cache.stock
  rw [physical.2.1] at stored
  exact stored

/-- END-TO-END raw natural-input source interface: the exact complete
success boundary, actual cache preservation and EVERY literal-key
scalar graph cardinality/ALL3 physical statistics. Input validity is
derived from execution, not imposed to remove the source exceptions. -/
theorem marked_tower_stat_raw_FF_ENTIRE_original_graph_getter_complete
    {K V : Type} (refined : Bool) (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerStatFFContext K V) :
    ((∃ run,markedTowerStatRawFFSource refined c ff allowed present cache=.ok run) ↔
      refined=false ∧ bitValue present≤ff ∧ (c≠0 ∨ allowed=0)) ∧
    ∀ run,markedTowerStatRawFFSource refined c ff allowed present cache=.ok run →
      (run.1.map Prod.fst).Nodup ∧
      markedTowerStatFFOtherView run.2=markedTowerStatFFOtherView cache ∧ run.2.ff.mapped=cache.ff.mapped ∧
      (∀ wanted,(markedTowerStatSolveGet wanted run.1).1=
        (finiteCardinality ⟨subtypeListing (markedTowerStatRawFFGraphListing c ff allowed present)
          (fun graph => markedTowerStatRawFFGraphKey graph=wanted)⟩ : Int)) ∧
      ∀ wanted slot,markedTowerStatResultComponent slot (markedTowerStatSolveGet wanted run.1)=
        ((markedTowerStatRawFFGraphListing c ff allowed present).elements.map (fun graph =>
          markedTowerStatRawFFGraphComponent graph slot*(if markedTowerStatRawFFGraphKey graph=wanted then 1 else 0))).sum := by
  refine ⟨marked_tower_stat_raw_FF_ENTIRE_source_success_iff refined c ff allowed present cache,?_⟩
  intro run execution
  have retained := marked_tower_stat_raw_FF_ENTIRE_source_retained refined c ff allowed present cache run execution
  have physical := marked_tower_stat_raw_FF_ENTIRE_source_success_physical refined c ff allowed present cache run execution
  exact ⟨(marked_tower_stat_FF_ENTIRE_source_dictionary_census c (ff-bitValue present) allowed present cache run physical.2.2).1,
    retained.1,retained.2,
    marked_tower_stat_raw_FF_ENTIRE_source_get_original_graph_cardinality refined c ff allowed present cache run execution,
    marked_tower_stat_raw_FF_ENTIRE_source_get_original_graph_fiber refined c ff allowed present cache run execution⟩

end ReducibleFlow.Formal

-- FR660: unified source modes and arbitrary native mixed-history graph getters.

namespace ReducibleFlow.Formal
open Classical

/-- Exact-profile values use the EXISTING other-mode payload slots. -/
inductive MarkedTowerModesExactPayload (V : Type) where
  | groups : MarkedTowerRefinedShapeGroups → MarkedTowerModesExactPayload V
  | dp : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey → MarkedTowerModesExactPayload V
  | foreign : V → MarkedTowerModesExactPayload V

abbrev MarkedTowerModesEntry (K V : Type) := MarkedTowerPlainSourceFFEntry K (MarkedTowerStatFFPayload (MarkedTowerModesExactPayload V))
abbrev MarkedTowerModesGroupKey := String×Nat×Nat×Bool×Bool×Bool
abbrev MarkedTowerModesDPKey := String×Nat×Nat×Nat×Bool×Bool×Bool
abbrev MarkedTowerModesGroupValue (V : Type) := MarkedTowerRefinedShapeGroups ⊕ MarkedTowerStatFFPayload (MarkedTowerModesExactPayload V)
abbrev MarkedTowerModesDPValue (V : Type) := FiniteWeightedTable MarkedTowerPlainAssemblyRawKey ⊕ MarkedTowerStatFFPayload (MarkedTowerModesExactPayload V)

def MarkedTowerModesPlainGroupsNative (key : MarkedTowerRefinedShapeCacheKey) (groups : MarkedTowerRefinedShapeGroups) : Prop :=
  ∃ stock : MarkedTowerRefinedSourceLiteralGlobalStock,groups=(markedTowerPlainSourceLiteralGroupsEngine key stock).1

def MarkedTowerModesExactGroupsNative (key : MarkedTowerRefinedShapeCacheKey) (groups : MarkedTowerRefinedShapeGroups) : Prop :=
  ∃ stock : MarkedTowerRefinedSourceLiteralGlobalStock,groups=(markedTowerRefinedSourceLiteralGroupsEngine key stock).1

def MarkedTowerModesPlainDPNative (key : MarkedTowerAssemblyCacheKey) (table : FiniteWeightedTable MarkedTowerPlainAssemblyRawKey) : Prop :=
  ∃ groups,MarkedTowerModesPlainGroupsNative (key.1,key.2.1,key.2.2.2) groups ∧
    ∃ stock : MarkedTowerRefinedSourceLowerShapeStock,table=(markedTowerPlainSourceLowerSolveLoop key.1 key.2.2.1 groups [] stock).1

def MarkedTowerModesExactDPNative (key : MarkedTowerAssemblyCacheKey) (table : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey) : Prop :=
  ∃ groups,MarkedTowerModesExactGroupsNative (key.1,key.2.1,key.2.2.2) groups ∧
    ∃ stock : MarkedTowerRefinedSourceLowerShapeStock,table=(markedTowerRefinedSourceLowerSolveLoop key.1 key.2.2.1 groups [] stock).1

/-- BOTH direct group flags are retained. In particular true/true
groups use statistical trees, as the actual source does. -/
def MarkedTowerModesGroupNative {V : Type} (raw : MarkedTowerModesGroupKey) (value : MarkedTowerModesGroupValue V) : Prop :=
  let c := raw.2.1
  let ff := raw.2.2.1
  let present := raw.2.2.2.1
  let refined := raw.2.2.2.2.1
  let stat := raw.2.2.2.2.2
  bitValue present≤ff ∧
    if stat then ∃ groups,value=.inr (.groups groups) ∧ MarkedTowerStatFFGroupsNative (c,ff,present) groups
    else if refined then ∃ groups,value=.inr (.foreign (.groups groups)) ∧ MarkedTowerModesExactGroupsNative (c,ff,present) groups
    else ∃ groups,value=.inl groups ∧ MarkedTowerModesPlainGroupsNative (c,ff,present) groups

/-- The rejected true/true DP population remains independent: solve
raises before reading or writing it. Every reachable other DP value has
actual earlier native group/mask execution provenance. -/
def MarkedTowerModesDPNative {V : Type} (raw : MarkedTowerModesDPKey) (value : MarkedTowerModesDPValue V) : Prop :=
  let c := raw.2.1
  let ff := raw.2.2.1
  let allowed := raw.2.2.2.1
  let present := raw.2.2.2.2.1
  let refined := raw.2.2.2.2.2.1
  let stat := raw.2.2.2.2.2.2
  if refined ∧ stat then True else
    bitValue present≤ff ∧
      if stat then ∃ table,value=.inr (.dp table) ∧ MarkedTowerStatFFDPNative (c,ff,allowed,present) table
      else if refined then ∃ table,value=.inr (.foreign (.dp table)) ∧ MarkedTowerModesExactDPNative (c,ff,allowed,present) table
      else ∃ table,value=.inl table ∧ MarkedTowerModesPlainDPNative (c,ff,allowed,present) table

structure MarkedTowerModesContext (K V : Type) where
  ff : MarkedTowerPlainSourceFFContext K (MarkedTowerStatFFPayload (MarkedTowerModesExactPayload V))
  stock : MarkedTowerStatTreeContext
  groupModels : MarkedTowerSourceMemoModels MarkedTowerModesGroupNative
    (markedTowerNamespaceView markedTowerPlainSourceFFGroupRawRow ff.dictionary)
  dpModels : MarkedTowerSourceMemoModels MarkedTowerModesDPNative
    (markedTowerNamespaceView markedTowerPlainSourceFFDPRawRow ff.dictionary)

def markedTowerModesCold (K V : Type) (stock : MarkedTowerStatTreeContext) : MarkedTowerModesContext K V :=
  ⟨markedTowerPlainSourceFFCold K _,stock,marked_tower_source_memo_ENTIRE_empty _,marked_tower_source_memo_ENTIRE_empty _⟩

/-- Single-entry version of namespace assignment: only the ACTUAL
stored key/value is required to have the right literal representation. -/
theorem marked_tower_namespace_ENTIRE_actual_entry_assignment
    {E K A : Type} (select : E → Option (K×A)) (key : K) (value : A) (entry : E) (entries : List E)
    (literal : select entry=some (key,value)) :
    markedTowerNamespaceView select (entry::markedTowerNamespaceErase select key entries)=
      markedTowerSourceMemoStore key value (markedTowerNamespaceView select entries) := by
  have erased : markedTowerNamespaceView select (markedTowerNamespaceErase select key entries)=
      (markedTowerNamespaceView select entries).filter (fun pair => decide (pair.1≠key)) := by
    induction entries with
    | nil => rfl
    | cons first rest ih =>
      cases found : select first with
      | none => simpa only [markedTowerNamespaceErase,markedTowerNamespaceView,found] using ih
      | some pair =>
        by_cases same : pair.1=key
        · simpa only [markedTowerNamespaceErase,markedTowerNamespaceView,found,ite_eq_left same,same,ite_true,
            ne_eq,not_true_eq_false,decide_false,List.filter_cons_of_neg,Bool.false_eq_true,not_false_eq_true] using ih
        · simpa only [markedTowerNamespaceErase,markedTowerNamespaceView,found,ite_eq_right same,same,ite_false,
            ne_eq,not_false_eq_true,decide_true,List.filter_cons_of_pos] using congrArg (List.cons pair) ih
  simp only [markedTowerNamespaceView,literal,markedTowerSourceMemoStore,erased]

theorem marked_tower_modes_ENTIRE_raw_namespaces_disjoint
    {K V : Type} (entry : MarkedTowerModesEntry K V) :
    (markedTowerPlainSourceFFGroupRawRow entry≠none → markedTowerPlainSourceFFDPRawRow entry=none) ∧
    (markedTowerPlainSourceFFDPRawRow entry≠none → markedTowerPlainSourceFFGroupRawRow entry=none) := by
  cases entry with
  | shapes _ _ => simp [markedTowerPlainSourceFFGroupRawRow,markedTowerPlainSourceFFDPRawRow]
  | prior prior =>
    cases prior with
    | level _ _ => simp [markedTowerPlainSourceFFGroupRawRow,markedTowerPlainSourceFFDPRawRow]
    | assembly _ => simp [markedTowerPlainSourceFFGroupRawRow,markedTowerPlainSourceFFDPRawRow]
    | dp _ _ => simp [markedTowerPlainSourceFFGroupRawRow,markedTowerPlainSourceFFDPRawRow]
    | foreign key _ => cases key <;> simp [markedTowerPlainSourceFFGroupRawRow,markedTowerPlainSourceFFDPRawRow]

noncomputable def markedTowerModesStoreGroup {K V : Type} (key : MarkedTowerModesGroupKey) (value : MarkedTowerModesGroupValue V)
    (entry : MarkedTowerModesEntry K V) (literal : markedTowerPlainSourceFFGroupRawRow entry=some (key,value))
    (native : MarkedTowerModesGroupNative key value) (cache : MarkedTowerModesContext K V) : MarkedTowerModesContext K V :=
  let entries := entry::markedTowerNamespaceErase markedTowerPlainSourceFFGroupRawRow key cache.ff.dictionary
  have assigned := marked_tower_namespace_ENTIRE_actual_entry_assignment markedTowerPlainSourceFFGroupRawRow key value entry cache.ff.dictionary literal
  have other := marked_tower_namespace_ENTIRE_other_assignment markedTowerPlainSourceFFGroupRawRow (fun _ => entry)
    markedTowerPlainSourceFFDPRawRow (fun e found => (marked_tower_modes_ENTIRE_raw_namespaces_disjoint e).1 found)
    (fun _ => (marked_tower_modes_ENTIRE_raw_namespaces_disjoint entry).1 (by rw [literal];exact Option.some_ne_none _)) key value cache.ff.dictionary
  {cache with
    ff:={cache.ff with dictionary:=entries}
    groupModels:=by rw [assigned];exact marked_tower_source_memo_ENTIRE_store _ _ _ _ cache.groupModels native
    dpModels:=by
      dsimp only [markedTowerNamespaceStore] at other
      rw [other];exact cache.dpModels}

noncomputable def markedTowerModesStoreDP {K V : Type} (key : MarkedTowerModesDPKey) (value : MarkedTowerModesDPValue V)
    (entry : MarkedTowerModesEntry K V) (literal : markedTowerPlainSourceFFDPRawRow entry=some (key,value))
    (native : MarkedTowerModesDPNative key value) (cache : MarkedTowerModesContext K V) : MarkedTowerModesContext K V :=
  let entries := entry::markedTowerNamespaceErase markedTowerPlainSourceFFDPRawRow key cache.ff.dictionary
  have assigned := marked_tower_namespace_ENTIRE_actual_entry_assignment markedTowerPlainSourceFFDPRawRow key value entry cache.ff.dictionary literal
  have other := marked_tower_namespace_ENTIRE_other_assignment markedTowerPlainSourceFFDPRawRow (fun _ => entry)
    markedTowerPlainSourceFFGroupRawRow (fun e found => (marked_tower_modes_ENTIRE_raw_namespaces_disjoint e).2 found)
    (fun _ => (marked_tower_modes_ENTIRE_raw_namespaces_disjoint entry).2 (by rw [literal];exact Option.some_ne_none _)) key value cache.ff.dictionary
  {cache with
    ff:={cache.ff with dictionary:=entries}
    groupModels:=by
      dsimp only [markedTowerNamespaceStore] at other
      rw [other];exact cache.groupModels
    dpModels:=by rw [assigned];exact marked_tower_source_memo_ENTIRE_store _ _ _ _ cache.dpModels native}

def markedTowerModesWithCommon {K V : Type} (common : MarkedTowerRefinedSourceLiteralGlobalStock) (cache : MarkedTowerModesContext K V) :
    MarkedTowerModesContext K V :=
  {cache with stock:={cache.stock with helpers:={cache.stock.helpers with helpers:=common}}}

def markedTowerModesStatFlags (refined : Bool) : MarkedTowerPlainSourceOtherFlags := ⟨(refined,true),by cases refined <;> decide⟩
def markedTowerModesExactFlags : MarkedTowerPlainSourceOtherFlags := ⟨(true,false),by decide⟩

/-- All FOUR direct GROUPS flag pairs use the same actual FF array.
Source constructor validation is AFTER lookup. Each miss uses current
common/tree helpers and stores the returned raw dictionary itself. -/
noncomputable def markedTowerModesGroupsCached {K V : Type} (refined stat : Bool) (c ff : Nat) (present : Bool)
    (cache : MarkedTowerModesContext K V) :
    Except MarkedTowerStatRawFFError (MarkedTowerModesGroupValue V×MarkedTowerModesContext K V) :=
  let key := (c,ff,present)
  let raw := markedTowerPlainSourceGroupKey key (refined,stat)
  match markedTowerNamespaceFind markedTowerPlainSourceFFGroupRawRow raw cache.ff.dictionary with
  | some value => .ok (value,cache)
  | none =>
    if valid : bitValue present≤ff then
      if isStat : stat then
        let run := markedTowerStatShapeGroupsEngine c (ff-bitValue present) present cache.stock
        let value : MarkedTowerModesGroupValue V := .inr (.groups run.1)
        let entry : MarkedTowerModesEntry K V := .prior (.foreign (.groups key (markedTowerModesStatFlags refined)) (.groups run.1))
        have literal : markedTowerPlainSourceFFGroupRawRow entry=some (raw,value) := by cases stat <;> simp_all [entry,raw,value,markedTowerPlainSourceFFGroupRawRow,markedTowerModesStatFlags]
        have native : MarkedTowerModesGroupNative raw value := by
          cases stat with
          | false => cases isStat
          | true =>
            exact ⟨valid,run.1,rfl,ff-bitValue present,by change ff=ff-bitValue present+bitValue present;omega,cache.stock,rfl⟩
        .ok (value,markedTowerModesStoreGroup raw value entry literal native {cache with stock:=run.2})
      else if isExact : refined then
        let run := markedTowerRefinedSourceLiteralGroupsEngine key cache.stock.helpers.helpers
        let value : MarkedTowerModesGroupValue V := .inr (.foreign (.groups run.1))
        let entry : MarkedTowerModesEntry K V := .prior (.foreign (.groups key markedTowerModesExactFlags) (.foreign (.groups run.1)))
        have literal : markedTowerPlainSourceFFGroupRawRow entry=some (raw,value) := by cases stat <;> cases refined <;> simp_all [entry,raw,value,markedTowerPlainSourceFFGroupRawRow,markedTowerModesExactFlags]
        have native : MarkedTowerModesGroupNative raw value := by
          cases stat with
          | true => exact False.elim (isStat rfl)
          | false =>
            cases refined with
            | false => cases isExact
            | true => exact ⟨valid,run.1,rfl,cache.stock.helpers.helpers,rfl⟩
        .ok (value,markedTowerModesStoreGroup raw value entry literal native (markedTowerModesWithCommon run.2 cache))
      else
        let run := markedTowerPlainSourceLiteralGroupsEngine key cache.stock.helpers.helpers
        let value : MarkedTowerModesGroupValue V := .inl run.1
        let entry : MarkedTowerModesEntry K V := .shapes key run.1
        have literal : markedTowerPlainSourceFFGroupRawRow entry=some (raw,value) := by cases stat <;> cases refined <;> simp_all [entry,raw,value,markedTowerPlainSourceFFGroupRawRow]
        have native : MarkedTowerModesGroupNative raw value := by
          cases stat with
          | true => exact False.elim (isStat rfl)
          | false =>
            cases refined with
            | true => exact False.elim (isExact rfl)
            | false => exact ⟨valid,run.1,rfl,cache.stock.helpers.helpers,rfl⟩
        .ok (value,markedTowerModesStoreGroup raw value entry literal native (markedTowerModesWithCommon run.2 cache))
    else .error (.constructor (c,ff,bitValue present))

theorem marked_tower_modes_ENTIRE_store_group_find
    {K V : Type} (key : MarkedTowerModesGroupKey) (value : MarkedTowerModesGroupValue V)
    (entry : MarkedTowerModesEntry K V) (literal : markedTowerPlainSourceFFGroupRawRow entry=some (key,value))
    (native : MarkedTowerModesGroupNative key value) (cache : MarkedTowerModesContext K V) :
    markedTowerNamespaceFind markedTowerPlainSourceFFGroupRawRow key (markedTowerModesStoreGroup key value entry literal native cache).ff.dictionary=some value := by
  change markedTowerNamespaceFind markedTowerPlainSourceFFGroupRawRow key (entry::_)=some value
  simp only [markedTowerNamespaceFind,literal,ite_true]

theorem marked_tower_modes_ENTIRE_store_DP_find
    {K V : Type} (key : MarkedTowerModesDPKey) (value : MarkedTowerModesDPValue V)
    (entry : MarkedTowerModesEntry K V) (literal : markedTowerPlainSourceFFDPRawRow entry=some (key,value))
    (native : MarkedTowerModesDPNative key value) (cache : MarkedTowerModesContext K V) :
    markedTowerNamespaceFind markedTowerPlainSourceFFDPRawRow key (markedTowerModesStoreDP key value entry literal native cache).ff.dictionary=some value := by
  change markedTowerNamespaceFind markedTowerPlainSourceFFDPRawRow key (entry::_)=some value
  simp only [markedTowerNamespaceFind,literal,ite_true]

theorem marked_tower_modes_ENTIRE_groups_stored
    {K V : Type} (refined stat : Bool) (c ff : Nat) (present : Bool) (cache : MarkedTowerModesContext K V)
    (run : MarkedTowerModesGroupValue V×MarkedTowerModesContext K V)
    (execution : markedTowerModesGroupsCached refined stat c ff present cache=.ok run) :
    markedTowerNamespaceFind markedTowerPlainSourceFFGroupRawRow (markedTowerPlainSourceGroupKey (c,ff,present) (refined,stat))
      run.2.ff.dictionary=some run.1 := by
  dsimp only [markedTowerModesGroupsCached] at execution
  split at execution
  next value found =>
    have same := Except.ok.inj execution
    rw [←same]
    exact found
  next missing =>
    split at execution
    next valid =>
      split at execution
      next isStat =>
        have same := Except.ok.inj execution
        rw [←same]
        simp [markedTowerModesStoreGroup,markedTowerNamespaceFind,markedTowerPlainSourceFFGroupRawRow,markedTowerModesStatFlags,markedTowerPlainSourceGroupKey,isStat]
      next notStat =>
        split at execution
        next isExact =>
          have same := Except.ok.inj execution
          rw [←same]
          simp [markedTowerModesStoreGroup,markedTowerNamespaceFind,markedTowerPlainSourceFFGroupRawRow,markedTowerModesExactFlags,markedTowerPlainSourceGroupKey,notStat,isExact]
        next notExact =>
          have same := Except.ok.inj execution
          rw [←same]
          simp [markedTowerModesStoreGroup,markedTowerNamespaceFind,markedTowerPlainSourceFFGroupRawRow,markedTowerPlainSourceGroupKey,notStat,notExact]
    next invalid => cases execution

theorem marked_tower_modes_ENTIRE_groups_native
    {K V : Type} (refined stat : Bool) (c ff : Nat) (present : Bool) (cache : MarkedTowerModesContext K V)
    (run : MarkedTowerModesGroupValue V×MarkedTowerModesContext K V)
    (execution : markedTowerModesGroupsCached refined stat c ff present cache=.ok run) :
    MarkedTowerModesGroupNative (markedTowerPlainSourceGroupKey (c,ff,present) (refined,stat)) run.1 :=
  marked_tower_source_memo_ENTIRE_find _ _ _ run.2.groupModels _
    ((marked_tower_namespace_ENTIRE_lookup _ _ _).symm.trans (marked_tower_modes_ENTIRE_groups_stored refined stat c ff present cache run execution))

theorem marked_tower_modes_ENTIRE_groups_invalid
    {K V : Type} (refined stat : Bool) (c ff : Nat) (present : Bool) (cache : MarkedTowerModesContext K V) (invalid : ¬bitValue present≤ff) :
    markedTowerModesGroupsCached refined stat c ff present cache=.error (.constructor (c,ff,bitValue present)) := by
  dsimp only [markedTowerModesGroupsCached]
  cases found : markedTowerNamespaceFind markedTowerPlainSourceFFGroupRawRow (markedTowerPlainSourceGroupKey (c,ff,present) (refined,stat)) cache.ff.dictionary with
  | none => simp only [dite_eq_right invalid]
  | some value =>
    have native := marked_tower_source_memo_ENTIRE_find _ _ _ cache.groupModels value ((marked_tower_namespace_ENTIRE_lookup _ _ _).symm.trans found)
    exact False.elim (invalid native.1)

inductive MarkedTowerSolveMode where
  | plain | exact | stat

def markedTowerSolveModeFlags : MarkedTowerSolveMode → Bool×Bool
  | .plain => (false,false) | .exact => (true,false) | .stat => (false,true)

/-- Consume the ACTUAL stored group value. Impossible payload cases
are excluded by the derived native dictionary invariant, without an
invented error or fallback table. -/
noncomputable def markedTowerModesConsumeGroups {K V : Type} (mode : MarkedTowerSolveMode)
    (c ff allowed : Nat) (present : Bool) (value : MarkedTowerModesGroupValue V)
    (correct : MarkedTowerModesGroupNative (markedTowerPlainSourceGroupKey (c,ff,present) (markedTowerSolveModeFlags mode)) value)
    (cache : MarkedTowerModesContext K V) : MarkedTowerModesDPValue V×MarkedTowerModesContext K V :=
  match mode with
  | .plain =>
    let key := (c,ff,allowed,present)
    let raw := markedTowerPlainSourceDPKey key (false,false)
    match value with
    | .inl groups =>
      let run := markedTowerPlainSourceLowerSolveLoop c allowed groups [] cache.stock.helpers.helpers.lower
      let output : MarkedTowerModesDPValue V := .inl run.1
      let entry : MarkedTowerModesEntry K V := .prior (.dp key run.1)
      have native : MarkedTowerModesDPNative raw output := by
        refine ⟨correct.1,run.1,rfl,groups,?_,cache.stock.helpers.helpers.lower,rfl⟩
        obtain ⟨other,same,proof⟩ := correct.2
        cases same
        exact proof
      (output,markedTowerModesStoreDP raw output entry rfl native
        (markedTowerModesWithCommon {cache.stock.helpers.helpers with lower:=run.2} cache))
    | .inr _ => False.elim (by obtain ⟨other,same,_⟩ := correct.2;cases same)
  | .exact =>
    let key := (c,ff,allowed,present)
    let raw := markedTowerPlainSourceDPKey key (true,false)
    match value with
    | .inl _ => False.elim (by obtain ⟨other,same,_⟩ := correct.2;cases same)
    | .inr payload =>
      match payload with
      | .groups _ => False.elim (by obtain ⟨other,same,_⟩ := correct.2;cases same)
      | .dp _ => False.elim (by obtain ⟨other,same,_⟩ := correct.2;cases same)
      | .foreign payload =>
        match payload with
        | .dp _ => False.elim (by obtain ⟨other,same,_⟩ := correct.2;cases same)
        | .foreign _ => False.elim (by obtain ⟨other,same,_⟩ := correct.2;cases same)
        | .groups groups =>
          let run := markedTowerRefinedSourceLowerSolveLoop c allowed groups [] cache.stock.helpers.helpers.lower
          let output : MarkedTowerModesDPValue V := .inr (.foreign (.dp run.1))
          let entry : MarkedTowerModesEntry K V := .prior (.foreign (.dp key markedTowerModesExactFlags) (.foreign (.dp run.1)))
          have native : MarkedTowerModesDPNative raw output := by
            refine ⟨correct.1,run.1,rfl,groups,?_,cache.stock.helpers.helpers.lower,rfl⟩
            obtain ⟨other,same,proof⟩ := correct.2
            cases same
            exact proof
          (output,markedTowerModesStoreDP raw output entry rfl native
            (markedTowerModesWithCommon {cache.stock.helpers.helpers with lower:=run.2} cache))
  | .stat =>
    let key := (c,ff,allowed,present)
    let raw := markedTowerPlainSourceDPKey key (false,true)
    match value with
    | .inl _ => False.elim (by obtain ⟨other,same,_⟩ := correct.2;cases same)
    | .inr payload =>
      match payload with
      | .dp _ => False.elim (by obtain ⟨other,same,_⟩ := correct.2;cases same)
      | .foreign _ => False.elim (by obtain ⟨other,same,_⟩ := correct.2;cases same)
      | .groups groups =>
        let run := markedTowerStatSolveGroups c allowed groups [] cache.stock
        let output : MarkedTowerModesDPValue V := .inr (.dp run.1)
        let entry : MarkedTowerModesEntry K V := .prior (.foreign (.dp key (markedTowerModesStatFlags false)) (.dp run.1))
        have native : MarkedTowerModesDPNative raw output := by
          refine ⟨correct.1,run.1,rfl,ff-bitValue present,?_,groups,?_,cache.stock,rfl⟩
          · change ff=ff-bitValue present+bitValue present
            have valid : bitValue present≤ff := correct.1
            omega
          · obtain ⟨other,same,proof⟩ := correct.2
            cases same
            exact proof
        (output,markedTowerModesStoreDP raw output entry rfl native {cache with stock:=run.2})

/-- Literal full-key DP lookup. A miss calls the genuine GROUPS
lookup; its returned dictionary and current stock drive the mask loop. -/
noncomputable def markedTowerModesDPCached {K V : Type} (mode : MarkedTowerSolveMode)
    (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerModesContext K V) :
    Except MarkedTowerStatRawFFError (MarkedTowerModesDPValue V×MarkedTowerModesContext K V) :=
  let flags := markedTowerSolveModeFlags mode
  let raw := markedTowerPlainSourceDPKey (c,ff,allowed,present) flags
  match markedTowerNamespaceFind markedTowerPlainSourceFFDPRawRow raw cache.ff.dictionary with
  | some value => .ok (value,cache)
  | none =>
    match execution : markedTowerModesGroupsCached flags.1 flags.2 c ff present cache with
    | .error payload => .error payload
    | .ok groups => .ok (markedTowerModesConsumeGroups mode c ff allowed present groups.1
        (marked_tower_modes_ENTIRE_groups_native flags.1 flags.2 c ff present cache groups execution) groups.2)

/-- The actual solve discriminator and statistical zero shortcut.
All modes share ONE flat dictionary and ONE immediately current stock. -/
noncomputable def markedTowerModesSource {K V : Type} (refined stat : Bool) (c ff allowed : Nat) (present : Bool)
    (cache : MarkedTowerModesContext K V) :
    Except MarkedTowerStatRawFFError (MarkedTowerModesDPValue V×MarkedTowerModesContext K V) :=
  match refined,stat with
  | true,true => .error (.refinement "choose exact-multiset or sufficient-statistic refinement")
  | true,false => markedTowerModesDPCached .exact c ff allowed present cache
  | false,false => markedTowerModesDPCached .plain c ff allowed present cache
  | false,true =>
    if c=0 then
      if allowed=0 then
        match markedTowerStatRawC0Cached ff present cache.stock with
        | .error payload => .error payload
        | .ok run => .ok (.inr (.dp run.1),{cache with stock:=run.2})
      else .error (.zeroMask (c,allowed))
    else markedTowerModesDPCached .stat c ff allowed present cache

theorem marked_tower_modes_ENTIRE_consume_stored
    {K V : Type} (mode : MarkedTowerSolveMode) (c ff allowed : Nat) (present : Bool) (value : MarkedTowerModesGroupValue V)
    (correct : MarkedTowerModesGroupNative (markedTowerPlainSourceGroupKey (c,ff,present) (markedTowerSolveModeFlags mode)) value)
    (cache : MarkedTowerModesContext K V) :
    let run := markedTowerModesConsumeGroups mode c ff allowed present value correct cache
    markedTowerNamespaceFind markedTowerPlainSourceFFDPRawRow (markedTowerPlainSourceDPKey (c,ff,allowed,present) (markedTowerSolveModeFlags mode))
      run.2.ff.dictionary=some run.1 := by
  cases mode with
  | plain =>
    obtain ⟨groups,same,_⟩ := correct.2
    subst value
    simp [markedTowerModesConsumeGroups,markedTowerModesStoreDP,markedTowerNamespaceFind,markedTowerPlainSourceFFDPRawRow,markedTowerSolveModeFlags]
  | exact =>
    obtain ⟨groups,same,_⟩ := correct.2
    subst value
    simp [markedTowerModesConsumeGroups,markedTowerModesStoreDP,markedTowerNamespaceFind,markedTowerPlainSourceFFDPRawRow,markedTowerSolveModeFlags,markedTowerModesExactFlags]
  | stat =>
    obtain ⟨groups,same,_⟩ := correct.2
    subst value
    simp [markedTowerModesConsumeGroups,markedTowerModesStoreDP,markedTowerNamespaceFind,markedTowerPlainSourceFFDPRawRow,markedTowerSolveModeFlags,markedTowerModesStatFlags]

theorem marked_tower_modes_ENTIRE_DP_stored
    {K V : Type} (mode : MarkedTowerSolveMode) (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerModesContext K V)
    (run : MarkedTowerModesDPValue V×MarkedTowerModesContext K V)
    (execution : markedTowerModesDPCached mode c ff allowed present cache=.ok run) :
    markedTowerNamespaceFind markedTowerPlainSourceFFDPRawRow (markedTowerPlainSourceDPKey (c,ff,allowed,present) (markedTowerSolveModeFlags mode))
      run.2.ff.dictionary=some run.1 := by
  dsimp only [markedTowerModesDPCached] at execution
  split at execution
  next value found =>
    have same := Except.ok.inj execution
    rw [←same]
    exact found
  next missing =>
    split at execution
    next payload failed => cases execution
    next groups successful =>
      have same := Except.ok.inj execution
      rw [←same]
      exact marked_tower_modes_ENTIRE_consume_stored mode c ff allowed present groups.1
        (marked_tower_modes_ENTIRE_groups_native _ _ _ _ _ _ _ successful) groups.2

theorem marked_tower_modes_ENTIRE_DP_native
    {K V : Type} (mode : MarkedTowerSolveMode) (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerModesContext K V)
    (run : MarkedTowerModesDPValue V×MarkedTowerModesContext K V)
    (execution : markedTowerModesDPCached mode c ff allowed present cache=.ok run) :
    MarkedTowerModesDPNative (markedTowerPlainSourceDPKey (c,ff,allowed,present) (markedTowerSolveModeFlags mode)) run.1 :=
  marked_tower_source_memo_ENTIRE_find _ _ _ run.2.dpModels _
    ((marked_tower_namespace_ENTIRE_lookup _ _ _).symm.trans (marked_tower_modes_ENTIRE_DP_stored mode c ff allowed present cache run execution))

theorem marked_tower_modes_ENTIRE_DP_invalid
    {K V : Type} (mode : MarkedTowerSolveMode) (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerModesContext K V) (invalid : ¬bitValue present≤ff) :
    markedTowerModesDPCached mode c ff allowed present cache=.error (.constructor (c,ff,bitValue present)) := by
  dsimp only [markedTowerModesDPCached]
  cases found : markedTowerNamespaceFind markedTowerPlainSourceFFDPRawRow (markedTowerPlainSourceDPKey (c,ff,allowed,present) (markedTowerSolveModeFlags mode)) cache.ff.dictionary with
  | some value =>
    have native := marked_tower_source_memo_ENTIRE_find _ _ _ cache.dpModels value ((marked_tower_namespace_ENTIRE_lookup _ _ _).symm.trans found)
    cases mode <;> exact False.elim (invalid native.1)
  | none =>
    dsimp only
    split
    next payload failed =>
      have same := Except.error.inj (failed.symm.trans (marked_tower_modes_ENTIRE_groups_invalid _ _ c ff present cache invalid))
      subst payload
      rfl
    next groups successful =>
      have same := (marked_tower_modes_ENTIRE_groups_invalid _ _ c ff present cache invalid).symm.trans successful
      cases same

theorem marked_tower_modes_ENTIRE_groups_success
    {K V : Type} (refined stat : Bool) (c ff : Nat) (present : Bool) (cache : MarkedTowerModesContext K V) (valid : bitValue present≤ff) :
    ∃ run,markedTowerModesGroupsCached refined stat c ff present cache=.ok run := by
  dsimp only [markedTowerModesGroupsCached]
  split
  next value found => exact ⟨_,rfl⟩
  next missing =>
    rw [dite_eq_left valid]
    split
    next isStat => exact ⟨_,rfl⟩
    next notStat => split <;> exact ⟨_,rfl⟩

theorem marked_tower_modes_ENTIRE_DP_success
    {K V : Type} (mode : MarkedTowerSolveMode) (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerModesContext K V) (valid : bitValue present≤ff) :
    ∃ run,markedTowerModesDPCached mode c ff allowed present cache=.ok run := by
  dsimp only [markedTowerModesDPCached]
  split
  next value found => exact ⟨_,rfl⟩
  next missing =>
    split
    next payload failed =>
      obtain ⟨groups,successful⟩ := marked_tower_modes_ENTIRE_groups_success _ _ c ff present cache valid
      rw [failed] at successful
      cases successful
    next groups successful => exact ⟨_,rfl⟩

theorem marked_tower_modes_ENTIRE_plain_groups_value
    (key : MarkedTowerRefinedShapeCacheKey) (groups : MarkedTowerRefinedShapeGroups) (native : MarkedTowerModesPlainGroupsNative key groups) :
    groups=markedTowerPlainSourceLiteralGroups key := by
  obtain ⟨stock,same⟩ := native
  exact same.trans (marked_tower_plain_source_shape_ENTIRE_groups_execution key stock)

theorem marked_tower_modes_ENTIRE_exact_groups_value
    (key : MarkedTowerRefinedShapeCacheKey) (groups : MarkedTowerRefinedShapeGroups) (native : MarkedTowerModesExactGroupsNative key groups) :
    groups=markedTowerRefinedSourceLiteralGroups key := by
  obtain ⟨stock,same⟩ := native
  exact same.trans (marked_tower_refined_source_literal_solve_ENTIRE_groups_execution key stock)

theorem marked_tower_modes_ENTIRE_plain_DP_value
    (key : MarkedTowerAssemblyCacheKey) (table : FiniteWeightedTable MarkedTowerPlainAssemblyRawKey) (native : MarkedTowerModesPlainDPNative key table) :
    table=markedTowerPlainSourceLiteralDPAnswer key := by
  obtain ⟨groups,groupNative,stock,same⟩ := native
  rw [same,marked_tower_plain_source_shape_ENTIRE_solve_loop,marked_tower_modes_ENTIRE_plain_groups_value _ _ groupNative]
  rfl

theorem marked_tower_modes_ENTIRE_exact_DP_value
    (key : MarkedTowerAssemblyCacheKey) (table : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey) (native : MarkedTowerModesExactDPNative key table) :
    table=markedTowerRefinedSourceLiteralDPAnswer key := by
  obtain ⟨groups,groupNative,stock,same⟩ := native
  rw [same,marked_tower_refined_source_lower_shape_ENTIRE_solve_loop,marked_tower_modes_ENTIRE_exact_groups_value _ _ groupNative]
  rfl

noncomputable def markedTowerModesIntegerGet {A : Type} (wanted : A) (table : FiniteWeightedTable A) : Int :=
  (markedTowerSourceMemoFind wanted table).getD 0

theorem marked_tower_modes_ENTIRE_absent_lookup
    {A : Type} (table : FiniteWeightedTable A) (wanted : A) (absent : wanted∉table.map Prod.fst) : weightedTableLookup table wanted=0 := by
  unfold weightedTableLookup weightedTableObservation
  have zero : table.map (fun entry => entry.2*(if entry.1=wanted then 1 else 0))=table.map (fun _ => (0 : Int)) := by
    apply List.map_congr_left
    intro entry member
    have different : entry.1≠wanted := fun same => absent (same ▸ List.mem_map.mpr ⟨entry,member,rfl⟩)
    rw [ite_eq_right different,Int.mul_zero]
  rw [zero,sum_map_zero_integer]

/-- Genuine first-hit/default-zero GET agrees with the mathematical
fiber observation because the ACTUAL native dictionaries are unique. -/
theorem marked_tower_modes_ENTIRE_integer_get
    {A : Type} (table : FiniteWeightedTable A) (unique : (table.map Prod.fst).Nodup) (wanted : A) :
    markedTowerModesIntegerGet wanted table=weightedTableLookup table wanted := by
  induction table with
  | nil => rfl
  | cons entry entries ih =>
    have valid := List.nodup_cons.mp unique
    by_cases same : entry.1=wanted
    · have absent : wanted∉entries.map Prod.fst := by rw [←same];exact valid.1
      change (markedTowerSourceMemoFind wanted (entry::entries)).getD 0=
        entry.2*(if entry.1=wanted then 1 else 0)+weightedTableLookup entries wanted
      rw [markedTowerSourceMemoFind,ite_eq_left same,ite_eq_left same,Int.mul_one,marked_tower_modes_ENTIRE_absent_lookup entries wanted absent,Int.add_zero]
      rfl
    · change (markedTowerSourceMemoFind wanted (entry::entries)).getD 0=
        entry.2*(if entry.1=wanted then 1 else 0)+weightedTableLookup entries wanted
      rw [markedTowerSourceMemoFind,ite_eq_right same,ite_eq_right same,Int.mul_zero,Int.zero_add]
      exact ih valid.2

theorem marked_tower_modes_ENTIRE_raw_return_present
    (ff : Nat) (present : Bool) (valid : bitValue present≤ff) : (markedTowerStatRawFFReturn ff present).isSome=present := by
  cases present with
  | false => rfl
  | true =>
    cases ff with
    | zero => simp [bitValue] at valid
    | succ _ => rfl

def MarkedTowerModesPlainCensus (c ff allowed : Nat) (present : Bool) (table : FiniteWeightedTable MarkedTowerPlainAssemblyRawKey) : Prop :=
  (table.map Prod.fst).Nodup ∧ ∀ wanted,markedTowerModesIntegerGet wanted table=
    (finiteCardinality ⟨subtypeListing (markedTowerStatRawFFGraphListing c ff allowed present)
      (fun graph => markedTowerPlainSourceAssemblyOutput (markedTowerStatRawFFGraphRawKey graph)=wanted)⟩ : Int)

def MarkedTowerModesExactCensus (c ff allowed : Nat) (present : Bool) (table : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey) : Prop :=
  (table.map Prod.fst).Nodup ∧ ∀ wanted,markedTowerModesIntegerGet wanted table=
    (finiteCardinality ⟨subtypeListing (markedTowerStatRawFFGraphListing c ff allowed present)
      (fun graph => markedTowerStatRawFFGraphRawKey graph=wanted)⟩ : Int)

def MarkedTowerModesStatCensus (c ff allowed : Nat) (present : Bool) (table : MarkedTowerStatSolveTable) : Prop :=
  (table.map Prod.fst).Nodup ∧
    (∀ wanted,(markedTowerStatSolveGet wanted table).1=
      (finiteCardinality ⟨subtypeListing (markedTowerStatRawFFGraphListing c ff allowed present)
        (fun graph => markedTowerStatRawFFGraphKey graph=wanted)⟩ : Int)) ∧
    ∀ wanted slot,markedTowerStatResultComponent slot (markedTowerStatSolveGet wanted table)=
      ((markedTowerStatRawFFGraphListing c ff allowed present).elements.map (fun graph =>
        markedTowerStatRawFFGraphComponent graph slot*(if markedTowerStatRawFFGraphKey graph=wanted then 1 else 0))).sum

theorem marked_tower_modes_ENTIRE_plain_native_original_graph_census
    (c ff allowed : Nat) (present : Bool) (table : FiniteWeightedTable MarkedTowerPlainAssemblyRawKey)
    (valid : bitValue present≤ff) (native : MarkedTowerModesPlainDPNative (c,ff,allowed,present) table) :
    MarkedTowerModesPlainCensus c ff allowed present table := by
  have value := marked_tower_modes_ENTIRE_plain_DP_value (c,ff,allowed,present) table native
  have dictionary := marked_tower_plain_source_shape_ENTIRE_solve_dictionary (c,ff,allowed,present) markedTowerRefinedSourceLiteralGlobalCold
  rw [marked_tower_plain_source_shape_ENTIRE_solve_execution,←value] at dictionary
  refine ⟨dictionary.1,?_⟩
  intro wanted
  rw [marked_tower_modes_ENTIRE_integer_get table dictionary.1 wanted,value]
  have census := marked_tower_plain_source_shape_ENTIRE_original_output_fiber c ff allowed (markedTowerStatRawFFReturn ff present)
    markedTowerRefinedSourceLiteralGlobalCold wanted
  rw [marked_tower_plain_source_shape_ENTIRE_solve_execution,marked_tower_modes_ENTIRE_raw_return_present ff present valid] at census
  refine Eq.trans ?_ (census.trans ?_)
  · unfold weightedTableLookup
    apply weighted_table_observation_congr
    intro output
    by_cases same : output=wanted <;> simp only [same,ite_true,ite_false]
  · have whole := weighted_sigma_sum_integer
      (levelAssemblyListing (finListing c) (finListing ff) (fun i => allowed.testBit i.val=true) (markedTowerStatRawFFReturn ff present))
      (fun assembly => levelFreeEscapeBitsListing (finListing c) (finListing ff) assembly.val (markedTowerStatRawFFReturn ff present))
      (fun graph => if markedTowerPlainSourceAssemblyOutput (markedTowerStatRawFFGraphRawKey graph)=wanted then (1 : Int) else 0)
    refine whole.symm.trans ?_
    have filtered := weighted_subtype_sum_integer (markedTowerStatRawFFGraphListing c ff allowed present)
      (fun graph => markedTowerPlainSourceAssemblyOutput (markedTowerStatRawFFGraphRawKey graph)=wanted) (fun _ => (1 : Int))
    exact filtered.symm.trans (finite_listing_ones_integer _)

theorem marked_tower_modes_ENTIRE_exact_native_original_graph_census
    (c ff allowed : Nat) (present : Bool) (table : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey)
    (valid : bitValue present≤ff) (native : MarkedTowerModesExactDPNative (c,ff,allowed,present) table) :
    MarkedTowerModesExactCensus c ff allowed present table := by
  have value := marked_tower_modes_ENTIRE_exact_DP_value (c,ff,allowed,present) table native
  have dictionary := marked_tower_refined_source_literal_solve_ENTIRE_dictionary (c,ff,allowed,present) markedTowerRefinedSourceLiteralGlobalCold
  rw [marked_tower_refined_source_literal_solve_ENTIRE_execution,←value] at dictionary
  refine ⟨dictionary.1,?_⟩
  intro wanted
  rw [marked_tower_modes_ENTIRE_integer_get table dictionary.1 wanted,value]
  have census := marked_tower_refined_source_literal_solve_ENTIRE_original_physical_census c ff allowed (markedTowerStatRawFFReturn ff present)
    markedTowerRefinedSourceLiteralGlobalCold (fun output => if output=wanted then (1 : Int) else 0)
  rw [marked_tower_refined_source_literal_solve_ENTIRE_execution,marked_tower_modes_ENTIRE_raw_return_present ff present valid] at census
  refine Eq.trans ?_ (census.trans ?_)
  · unfold weightedTableLookup
    apply weighted_table_observation_congr
    intro output
    by_cases same : output=wanted <;> simp only [same,ite_true,ite_false]
  · have whole := weighted_sigma_sum_integer
      (levelAssemblyListing (finListing c) (finListing ff) (fun i => allowed.testBit i.val=true) (markedTowerStatRawFFReturn ff present))
      (fun assembly => levelFreeEscapeBitsListing (finListing c) (finListing ff) assembly.val (markedTowerStatRawFFReturn ff present))
      (fun graph => if markedTowerStatRawFFGraphRawKey graph=wanted then (1 : Int) else 0)
    refine whole.symm.trans ?_
    have filtered := weighted_subtype_sum_integer (markedTowerStatRawFFGraphListing c ff allowed present)
      (fun graph => markedTowerStatRawFFGraphRawKey graph=wanted) (fun _ => (1 : Int))
    refine Eq.trans ?_ (filtered.symm.trans (finite_listing_ones_integer _))
    apply congrArg List.sum
    apply List.map_congr_left
    intro graph _
    by_cases same : markedTowerStatRawFFGraphRawKey graph=wanted <;> simp only [same,ite_true,ite_false]

theorem marked_tower_modes_ENTIRE_stat_native_original_graph_census
    (c ff allowed : Nat) (present : Bool) (table : MarkedTowerStatSolveTable)
    (valid : bitValue present≤ff) (native : MarkedTowerStatFFDPNative (c,ff,allowed,present) table) :
    MarkedTowerModesStatCensus c ff allowed present table := by
  have count : ff-bitValue present+bitValue present=ff := by omega
  have typed : MarkedTowerStatFFDPNative (c,(ff-bitValue present)+bitValue present,allowed,present) table := by rw [count];exact native
  have original := marked_tower_stat_FF_ENTIRE_DP_native_census c (ff-bitValue present) allowed present table typed
  have fiber : ∀ wanted slot,markedTowerStatResultComponent slot (markedTowerStatSolveGet wanted table)=
      ((markedTowerStatRawFFGraphListing c ff allowed present).elements.map (fun graph =>
        markedTowerStatRawFFGraphComponent graph slot*(if markedTowerStatRawFFGraphKey graph=wanted then 1 else 0))).sum := by
    intro wanted slot
    have census := marked_tower_stat_raw_FF_ENTIRE_normalized_graph_fiber c (ff-bitValue present) allowed present wanted slot
    rw [count] at census
    refine (marked_tower_stat_solve_ENTIRE_get_observation table original.1 wanted slot).symm.trans ?_
    exact (original.2 (markedTowerStatTreeCold (markedTowerStatHelperCold markedTowerRefinedSourceLiteralGlobalCold)) slot _).trans
      ((marked_tower_stat_solve_ENTIRE_engine_original_graph_population c (ff-bitValue present) allowed present
        (markedTowerStatTreeCold (markedTowerStatHelperCold markedTowerRefinedSourceLiteralGlobalCold)) slot _).trans census.symm)
  refine ⟨original.1,?_,fiber⟩
  intro wanted
  have scalar := fiber wanted none
  change (markedTowerStatSolveGet wanted table).1=
    ((markedTowerStatRawFFGraphListing c ff allowed present).elements.map (fun graph =>
      1*(if markedTowerStatRawFFGraphKey graph=wanted then 1 else 0))).sum at scalar
  simp only [Int.one_mul] at scalar
  refine scalar.trans ?_
  have filtered := weighted_subtype_sum_integer (markedTowerStatRawFFGraphListing c ff allowed present)
    (fun graph => markedTowerStatRawFFGraphKey graph=wanted) (fun _ => (1 : Int))
  exact filtered.symm.trans (finite_listing_ones_integer _)

/-- Original census for every actually returned mode-specific table. -/
def MarkedTowerModesCensus {V : Type} (refined stat : Bool) (c ff allowed : Nat) (present : Bool) (value : MarkedTowerModesDPValue V) : Prop :=
  if stat then ∃ table,value=.inr (.dp table) ∧ MarkedTowerModesStatCensus c ff allowed present table
  else if refined then ∃ table,value=.inr (.foreign (.dp table)) ∧ MarkedTowerModesExactCensus c ff allowed present table
  else ∃ table,value=.inl table ∧ MarkedTowerModesPlainCensus c ff allowed present table

theorem marked_tower_modes_ENTIRE_native_original_graph_census
    {V : Type} (mode : MarkedTowerSolveMode) (c ff allowed : Nat) (present : Bool) (value : MarkedTowerModesDPValue V)
    (native : MarkedTowerModesDPNative (markedTowerPlainSourceDPKey (c,ff,allowed,present) (markedTowerSolveModeFlags mode)) value) :
    MarkedTowerModesCensus (markedTowerSolveModeFlags mode).1 (markedTowerSolveModeFlags mode).2 c ff allowed present value := by
  cases mode with
  | plain =>
    obtain ⟨table,same,proof⟩ := native.2
    exact ⟨table,same,marked_tower_modes_ENTIRE_plain_native_original_graph_census c ff allowed present table native.1 proof⟩
  | exact =>
    obtain ⟨table,same,proof⟩ := native.2
    exact ⟨table,same,marked_tower_modes_ENTIRE_exact_native_original_graph_census c ff allowed present table native.1 proof⟩
  | stat =>
    obtain ⟨table,same,proof⟩ := native.2
    exact ⟨table,same,marked_tower_modes_ENTIRE_stat_native_original_graph_census c ff allowed present table native.1 proof⟩

theorem marked_tower_modes_ENTIRE_zero_original_graph_census
    (ff : Nat) (present : Bool) (stock : MarkedTowerStatTreeContext)
    (run : MarkedTowerStatSolveTable×MarkedTowerStatTreeContext)
    (execution : markedTowerStatRawC0Cached ff present stock=.ok run) : MarkedTowerModesStatCensus 0 ff 0 present run.1 := by
  have valid : bitValue present≤ff := by
    by_cases valid : bitValue present≤ff
    · exact valid
    · rw [marked_tower_stat_raw_FF_ENTIRE_c0_cached_invalid ff present stock valid] at execution
      cases execution
  have count : ff-bitValue present+bitValue present=ff := by omega
  have normalized := marked_tower_stat_raw_FF_ENTIRE_c0_cached_normalized (ff-bitValue present) present stock
  rw [count] at normalized
  have same := (Except.ok.inj (normalized.symm.trans execution)).symm
  rw [same]
  have old := marked_tower_stat_solve_ENTIRE_source_zero_actual_cache (ff-bitValue present) present stock
  refine ⟨marked_tower_stat_solve_ENTIRE_c0_cached_unique _ _ _,?_,?_⟩
  · intro wanted
    have census := marked_tower_stat_raw_FF_ENTIRE_normalized_graph_cardinality 0 (ff-bitValue present) 0 present wanted
    rw [count] at census
    exact (marked_tower_stat_solve_ENTIRE_source_get_original_graph_cardinality 0 (ff-bitValue present) 0 present stock _ old wanted).trans
      (congrArg (fun n : Nat => (n : Int)) census.symm)
  · intro wanted slot
    have census := marked_tower_stat_raw_FF_ENTIRE_normalized_graph_fiber 0 (ff-bitValue present) 0 present wanted slot
    rw [count] at census
    exact (marked_tower_stat_solve_ENTIRE_source_get_original_graph_fiber 0 (ff-bitValue present) 0 present stock _ old wanted slot).trans census.symm

/-- ENTIRE original graph-fiber getters for every successful SAME
dispatcher execution, including the separate statistical c0 path. -/
theorem marked_tower_modes_ENTIRE_source_original_graph_census
    {K V : Type} (refined stat : Bool) (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerModesContext K V)
    (run : MarkedTowerModesDPValue V×MarkedTowerModesContext K V)
    (execution : markedTowerModesSource refined stat c ff allowed present cache=.ok run) :
    MarkedTowerModesCensus refined stat c ff allowed present run.1 := by
  cases refined with
  | true =>
    cases stat with
    | true => cases execution
    | false =>
      exact marked_tower_modes_ENTIRE_native_original_graph_census .exact c ff allowed present run.1
        (marked_tower_modes_ENTIRE_DP_native .exact c ff allowed present cache run execution)
  | false =>
    cases stat with
    | false =>
      exact marked_tower_modes_ENTIRE_native_original_graph_census .plain c ff allowed present run.1
        (marked_tower_modes_ENTIRE_DP_native .plain c ff allowed present cache run execution)
    | true =>
      by_cases zero : c=0
      · subst c
        by_cases mask : allowed=0
        · subst allowed
          dsimp only [markedTowerModesSource] at execution
          simp only [ite_true] at execution
          split at execution
          next payload failed => cases execution
          next tree successful =>
            have same := Except.ok.inj execution
            rw [←same]
            exact ⟨tree.1,rfl,marked_tower_modes_ENTIRE_zero_original_graph_census ff present cache.stock tree successful⟩
        · simp only [markedTowerModesSource,ite_true,ite_eq_right mask] at execution
          cases execution
      · have actual : markedTowerModesDPCached .stat c ff allowed present cache=.ok run := by
          simpa only [markedTowerModesSource,ite_eq_right zero] using execution
        exact marked_tower_modes_ENTIRE_native_original_graph_census .stat c ff allowed present run.1
          (marked_tower_modes_ENTIRE_DP_native .stat c ff allowed present cache run actual)

/-- Exact source failure discriminator on all natural input sizes.
Mode rejection precedes zero-mask rejection, then free validation at
the actual zero-tree or positive/nonstat constructor boundary. -/
def markedTowerModesInputError (refined stat : Bool) (c ff allowed : Nat) (present : Bool) : Option MarkedTowerStatRawFFError :=
  if refined ∧ stat then some (.refinement "choose exact-multiset or sufficient-statistic refinement")
  else if stat ∧ c=0 ∧ allowed≠0 then some (.zeroMask (c,allowed))
  else if bitValue present≤ff then none
  else if stat ∧ c=0 then some (.tree (c,ff,bitValue present,[]))
  else some (.constructor (c,ff,bitValue present))

theorem marked_tower_modes_ENTIRE_DP_outcome
    {K V : Type} (mode : MarkedTowerSolveMode) (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerModesContext K V) :
    if bitValue present≤ff then ∃ run,markedTowerModesDPCached mode c ff allowed present cache=.ok run
    else markedTowerModesDPCached mode c ff allowed present cache=.error (.constructor (c,ff,bitValue present)) := by
  by_cases valid : bitValue present≤ff
  · rw [ite_eq_left valid];exact marked_tower_modes_ENTIRE_DP_success mode c ff allowed present cache valid
  · rw [ite_eq_right valid];exact marked_tower_modes_ENTIRE_DP_invalid mode c ff allowed present cache valid

/-- Complete error/return classification. A successful source return
is produced for EVERY and ONLY valid original native input. -/
theorem marked_tower_modes_ENTIRE_source_outcome
    {K V : Type} (refined stat : Bool) (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerModesContext K V) :
    match markedTowerModesInputError refined stat c ff allowed present with
    | some payload => markedTowerModesSource refined stat c ff allowed present cache=.error payload
    | none => ∃ run,markedTowerModesSource refined stat c ff allowed present cache=.ok run := by
  cases refined with
  | true =>
    cases stat with
    | true => rfl
    | false =>
      by_cases valid : bitValue present≤ff
      · simpa [markedTowerModesInputError,markedTowerModesSource,valid] using marked_tower_modes_ENTIRE_DP_success .exact c ff allowed present cache valid
      · simpa [markedTowerModesInputError,markedTowerModesSource,valid] using marked_tower_modes_ENTIRE_DP_invalid .exact c ff allowed present cache valid
  | false =>
    cases stat with
    | false =>
      by_cases valid : bitValue present≤ff
      · simpa [markedTowerModesInputError,markedTowerModesSource,valid] using marked_tower_modes_ENTIRE_DP_success .plain c ff allowed present cache valid
      · simpa [markedTowerModesInputError,markedTowerModesSource,valid] using marked_tower_modes_ENTIRE_DP_invalid .plain c ff allowed present cache valid
    | true =>
      by_cases zero : c=0
      · subst c
        by_cases mask : allowed=0
        · subst allowed
          by_cases valid : bitValue present≤ff
          · have count : ff-bitValue present+bitValue present=ff := by omega
            have normalized := marked_tower_stat_raw_FF_ENTIRE_c0_cached_normalized (ff-bitValue present) present cache.stock
            rw [count] at normalized
            simp only [markedTowerModesInputError,markedTowerModesSource,Bool.false_eq_true,
              false_and,true_and,ite_false,ite_true,ne_eq,not_true_eq_false,and_false,ite_eq_left valid,normalized]
            exact ⟨_,rfl⟩
          · simp [markedTowerModesInputError,markedTowerModesSource,valid,
              marked_tower_stat_raw_FF_ENTIRE_c0_cached_invalid ff present cache.stock valid]
        · simp [markedTowerModesInputError,markedTowerModesSource,mask]
      · by_cases valid : bitValue present≤ff
        · simpa [markedTowerModesInputError,markedTowerModesSource,zero,valid] using marked_tower_modes_ENTIRE_DP_success .stat c ff allowed present cache valid
        · simpa [markedTowerModesInputError,markedTowerModesSource,zero,valid] using marked_tower_modes_ENTIRE_DP_invalid .stat c ff allowed present cache valid

abbrev MarkedTowerModesQuery := Bool×Bool×Nat×Nat×Nat×Bool

def MarkedTowerModesExpectedResult {V : Type} (query : MarkedTowerModesQuery) (response : Except MarkedTowerStatRawFFError (MarkedTowerModesDPValue V)) : Prop :=
  match markedTowerModesInputError query.1 query.2.1 query.2.2.1 query.2.2.2.1 query.2.2.2.2.1 query.2.2.2.2.2 with
  | some payload => response=.error payload
  | none => ∃ value,response=.ok value ∧ MarkedTowerModesCensus query.1 query.2.1 query.2.2.1 query.2.2.2.1 query.2.2.2.2.1 query.2.2.2.2.2 value

noncomputable def markedTowerModesReply {K V : Type} (query : MarkedTowerModesQuery) (cache : MarkedTowerModesContext K V) :
    Except MarkedTowerStatRawFFError (MarkedTowerModesDPValue V)×MarkedTowerModesContext K V :=
  match markedTowerModesSource query.1 query.2.1 query.2.2.1 query.2.2.2.1 query.2.2.2.2.1 query.2.2.2.2.2 cache with
  | .error payload => (.error payload,cache)
  | .ok run => (.ok run.1,run.2)

theorem marked_tower_modes_ENTIRE_reply_original_graph_census
    {K V : Type} (query : MarkedTowerModesQuery) (cache : MarkedTowerModesContext K V) :
    MarkedTowerModesExpectedResult query (markedTowerModesReply query cache).1 := by
  have outcome := marked_tower_modes_ENTIRE_source_outcome query.1 query.2.1 query.2.2.1 query.2.2.2.1 query.2.2.2.2.1 query.2.2.2.2.2 cache
  unfold MarkedTowerModesExpectedResult
  cases failed : markedTowerModesInputError query.1 query.2.1 query.2.2.1 query.2.2.2.1 query.2.2.2.2.1 query.2.2.2.2.2 with
  | some payload =>
    rw [failed] at outcome
    simp only [markedTowerModesReply,outcome]
  | none =>
    rw [failed] at outcome
    obtain ⟨run,execution⟩ := outcome
    refine ⟨run.1,?_,marked_tower_modes_ENTIRE_source_original_graph_census _ _ _ _ _ _ _ _ execution⟩
    simp only [markedTowerModesReply,execution]

/-- Actual unbounded list of source calls: every immediately returned
FF/common/tree/helper state becomes the next call's input. Errors retain
the entire current state. No per-mode dictionary is rebuilt or installed. -/
noncomputable def markedTowerModesHistory {K V : Type} : List MarkedTowerModesQuery → MarkedTowerModesContext K V →
    List (Except MarkedTowerStatRawFFError (MarkedTowerModesDPValue V))×MarkedTowerModesContext K V
  | [],cache => ([],cache)
  | query::queries,cache =>
    let run := markedTowerModesReply query cache
    let rest := markedTowerModesHistory queries run.2
    (run.1::rest.1,rest.2)

/-- Positional response correctness includes exact length, so no
query can be omitted by the zipped observation. -/
def MarkedTowerModesResponsesCorrect {V : Type} (queries : List MarkedTowerModesQuery)
    (responses : List (Except MarkedTowerStatRawFFError (MarkedTowerModesDPValue V))) : Prop :=
  queries.length=responses.length ∧ ∀ pair∈queries.zip responses,MarkedTowerModesExpectedResult pair.1 pair.2

/-- END-TO-END arbitrary mixed-mode histories from any native state:
EVERY response has the exact original error or ENTIRE original graph
fiber cardinalities/real getters. The returned cache keeps both native
memo invariants for further calls of ANY mode. -/
theorem marked_tower_modes_ENTIRE_history_original_graph_census
    {K V : Type} (queries : List MarkedTowerModesQuery) (cache : MarkedTowerModesContext K V) :
    MarkedTowerModesResponsesCorrect queries (markedTowerModesHistory queries cache).1 := by
  induction queries generalizing cache with
  | nil => exact ⟨rfl,by intro pair member;cases member⟩
  | cons query queries ih =>
    have tail := ih (markedTowerModesReply query cache).2
    refine ⟨congrArg Nat.succ tail.1,?_⟩
    intro pair member
    change pair∈(query,(markedTowerModesReply query cache).1)::queries.zip (markedTowerModesHistory queries (markedTowerModesReply query cache).2).1 at member
    rcases List.mem_cons.mp member with same | member
    · subst pair;exact marked_tower_modes_ENTIRE_reply_original_graph_census query cache
    · exact tail.2 pair member

/-- Actual empty FF and all independent helper/tree/zero LRUs. -/
noncomputable def markedTowerModesAllCold (K V : Type) : MarkedTowerModesContext K V :=
  markedTowerModesCold K V (markedTowerStatTreeCold (markedTowerStatHelperCold markedTowerRefinedSourceLiteralGlobalCold))

theorem marked_tower_modes_ENTIRE_cold_history_original_graph_census
    (K V : Type) (queries : List MarkedTowerModesQuery) :
    MarkedTowerModesResponsesCorrect queries (markedTowerModesHistory queries (markedTowerModesAllCold K V)).1 :=
  marked_tower_modes_ENTIRE_history_original_graph_census queries (markedTowerModesAllCold K V)

end ReducibleFlow.Formal

-- FR661: unified source full-state effects and literal population preservation.

namespace ReducibleFlow.Formal
open Classical

/-- Erasing one FULL literal key leaves every disjoint observer in
its original order, even when other selected keys remain observable. -/
theorem marked_tower_namespace_ENTIRE_erase_key_observer
    {E K A B : Type} (select : E → Option (K×A)) (key : K) (observe : E → Option B)
    (outside : ∀ entry pair,select entry=some pair → pair.1=key → observe entry=none) (entries : List E) :
    markedTowerNamespaceView observe (markedTowerNamespaceErase select key entries)=markedTowerNamespaceView observe entries := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    cases found : select entry with
    | none =>
      simp only [markedTowerNamespaceErase,found,markedTowerNamespaceView]
      cases observe entry <;> simp_all
    | some pair =>
      by_cases same : pair.1=key
      · have absent := outside entry pair found same
        simp only [markedTowerNamespaceErase,found,ite_eq_left same,markedTowerNamespaceView,absent,ih]
      · simp only [markedTowerNamespaceErase,found,ite_eq_right same,markedTowerNamespaceView]
        cases observe entry <;> simp_all

def MarkedTowerModesOutside {K V A : Type} (flags : Bool×Bool) (observe : MarkedTowerModesEntry K V → Option A) : Prop :=
  (∀ c ff present value entry,markedTowerPlainSourceFFGroupRawRow entry=some (markedTowerPlainSourceGroupKey (c,ff,present) flags,value) → observe entry=none) ∧
  (∀ c ff allowed present value entry,markedTowerPlainSourceFFDPRawRow entry=some (markedTowerPlainSourceDPKey (c,ff,allowed,present) flags,value) → observe entry=none)

theorem marked_tower_modes_ENTIRE_group_write_observer
    {K V A : Type} (flags : Bool×Bool) (observe : MarkedTowerModesEntry K V → Option A)
    (outside : MarkedTowerModesOutside flags observe) (c ff : Nat) (present : Bool)
    (entry : MarkedTowerModesEntry K V) (value : MarkedTowerModesGroupValue V)
    (literal : markedTowerPlainSourceFFGroupRawRow entry=some (markedTowerPlainSourceGroupKey (c,ff,present) flags,value))
    (entries : List (MarkedTowerModesEntry K V)) :
    markedTowerNamespaceView observe (entry::markedTowerNamespaceErase markedTowerPlainSourceFFGroupRawRow
      (markedTowerPlainSourceGroupKey (c,ff,present) flags) entries)=markedTowerNamespaceView observe entries := by
  rw [markedTowerNamespaceView,outside.1 c ff present value entry literal]
  apply marked_tower_namespace_ENTIRE_erase_key_observer
  intro e pair found same
  cases pair with
  | mk raw payload =>
    dsimp only at same
    subst raw
    exact outside.1 c ff present payload e found

theorem marked_tower_modes_ENTIRE_DP_write_observer
    {K V A : Type} (flags : Bool×Bool) (observe : MarkedTowerModesEntry K V → Option A)
    (outside : MarkedTowerModesOutside flags observe) (c ff allowed : Nat) (present : Bool)
    (entry : MarkedTowerModesEntry K V) (value : MarkedTowerModesDPValue V)
    (literal : markedTowerPlainSourceFFDPRawRow entry=some (markedTowerPlainSourceDPKey (c,ff,allowed,present) flags,value))
    (entries : List (MarkedTowerModesEntry K V)) :
    markedTowerNamespaceView observe (entry::markedTowerNamespaceErase markedTowerPlainSourceFFDPRawRow
      (markedTowerPlainSourceDPKey (c,ff,allowed,present) flags) entries)=markedTowerNamespaceView observe entries := by
  rw [markedTowerNamespaceView,outside.2 c ff allowed present value entry literal]
  apply marked_tower_namespace_ENTIRE_erase_key_observer
  intro e pair found same
  cases pair with
  | mk raw payload =>
    dsimp only at same
    subst raw
    exact outside.2 c ff allowed present payload e found

theorem marked_tower_modes_ENTIRE_groups_observer
    {K V A : Type} (refined stat : Bool) (c ff : Nat) (present : Bool) (cache : MarkedTowerModesContext K V)
    (observe : MarkedTowerModesEntry K V → Option A) (outside : MarkedTowerModesOutside (refined,stat) observe)
    (run : MarkedTowerModesGroupValue V×MarkedTowerModesContext K V)
    (execution : markedTowerModesGroupsCached refined stat c ff present cache=.ok run) :
    markedTowerNamespaceView observe run.2.ff.dictionary=markedTowerNamespaceView observe cache.ff.dictionary ∧ run.2.ff.mapped=cache.ff.mapped := by
  dsimp only [markedTowerModesGroupsCached] at execution
  split at execution
  next value found =>
    have same := Except.ok.inj execution
    rw [←same]
    exact ⟨rfl,rfl⟩
  next missing =>
    split at execution
    next valid =>
      split at execution
      next isStat =>
        have same := Except.ok.inj execution
        rw [←same]
        refine ⟨?_,rfl⟩
        apply marked_tower_modes_ENTIRE_group_write_observer (refined,stat) observe outside c ff present
        cases stat with
        | false => cases isStat
        | true => rfl
      next notStat =>
        split at execution
        next isExact =>
          have same := Except.ok.inj execution
          rw [←same]
          refine ⟨?_,rfl⟩
          apply marked_tower_modes_ENTIRE_group_write_observer (refined,stat) observe outside c ff present
          cases stat with
          | true => exact False.elim (notStat rfl)
          | false => cases refined with
            | false => cases isExact
            | true => rfl
        next notExact =>
          have same := Except.ok.inj execution
          rw [←same]
          refine ⟨?_,rfl⟩
          apply marked_tower_modes_ENTIRE_group_write_observer (refined,stat) observe outside c ff present
          cases stat with
          | true => exact False.elim (notStat rfl)
          | false => cases refined with
            | true => exact False.elim (notExact rfl)
            | false => rfl
    next invalid => cases execution

theorem marked_tower_modes_ENTIRE_consume_observer
    {K V A : Type} (mode : MarkedTowerSolveMode) (c ff allowed : Nat) (present : Bool) (value : MarkedTowerModesGroupValue V)
    (correct : MarkedTowerModesGroupNative (markedTowerPlainSourceGroupKey (c,ff,present) (markedTowerSolveModeFlags mode)) value)
    (cache : MarkedTowerModesContext K V) (observe : MarkedTowerModesEntry K V → Option A)
    (outside : MarkedTowerModesOutside (markedTowerSolveModeFlags mode) observe) :
    let run := markedTowerModesConsumeGroups mode c ff allowed present value correct cache
    markedTowerNamespaceView observe run.2.ff.dictionary=markedTowerNamespaceView observe cache.ff.dictionary ∧ run.2.ff.mapped=cache.ff.mapped := by
  cases mode with
  | plain =>
    obtain ⟨groups,same,_⟩ := correct.2
    subst value
    refine ⟨?_,rfl⟩
    apply marked_tower_modes_ENTIRE_DP_write_observer (false,false) observe outside c ff allowed present
    rfl
  | exact =>
    obtain ⟨groups,same,_⟩ := correct.2
    subst value
    refine ⟨?_,rfl⟩
    apply marked_tower_modes_ENTIRE_DP_write_observer (true,false) observe outside c ff allowed present
    rfl
  | stat =>
    obtain ⟨groups,same,_⟩ := correct.2
    subst value
    refine ⟨?_,rfl⟩
    apply marked_tower_modes_ENTIRE_DP_write_observer (false,true) observe outside c ff allowed present
    rfl

theorem marked_tower_modes_ENTIRE_DP_observer
    {K V A : Type} (mode : MarkedTowerSolveMode) (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerModesContext K V)
    (observe : MarkedTowerModesEntry K V → Option A) (outside : MarkedTowerModesOutside (markedTowerSolveModeFlags mode) observe)
    (run : MarkedTowerModesDPValue V×MarkedTowerModesContext K V)
    (execution : markedTowerModesDPCached mode c ff allowed present cache=.ok run) :
    markedTowerNamespaceView observe run.2.ff.dictionary=markedTowerNamespaceView observe cache.ff.dictionary ∧ run.2.ff.mapped=cache.ff.mapped := by
  dsimp only [markedTowerModesDPCached] at execution
  split at execution
  next value found =>
    have same := Except.ok.inj execution
    rw [←same]
    exact ⟨rfl,rfl⟩
  next missing =>
    split at execution
    next payload failed => cases execution
    next groups successful =>
      have same := Except.ok.inj execution
      rw [←same]
      have prior := marked_tower_modes_ENTIRE_groups_observer _ _ c ff present cache observe outside groups successful
      have after := marked_tower_modes_ENTIRE_consume_observer mode c ff allowed present groups.1
        (marked_tower_modes_ENTIRE_groups_native _ _ _ _ _ _ _ successful) groups.2 observe outside
      exact ⟨after.1.trans prior.1,after.2.trans prior.2⟩

/-- A whole solve call retains EVERY observer outside its two exact
flag namespaces. Statistical c0 keeps the entire FF dictionary. -/
theorem marked_tower_modes_ENTIRE_source_observer
    {K V A : Type} (refined stat : Bool) (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerModesContext K V)
    (observe : MarkedTowerModesEntry K V → Option A) (outside : MarkedTowerModesOutside (refined,stat) observe)
    (run : MarkedTowerModesDPValue V×MarkedTowerModesContext K V)
    (execution : markedTowerModesSource refined stat c ff allowed present cache=.ok run) :
    markedTowerNamespaceView observe run.2.ff.dictionary=markedTowerNamespaceView observe cache.ff.dictionary ∧ run.2.ff.mapped=cache.ff.mapped := by
  cases refined with
  | true =>
    cases stat with
    | true => cases execution
    | false => exact marked_tower_modes_ENTIRE_DP_observer .exact c ff allowed present cache observe outside run execution
  | false =>
    cases stat with
    | false => exact marked_tower_modes_ENTIRE_DP_observer .plain c ff allowed present cache observe outside run execution
    | true =>
      by_cases zero : c=0
      · subst c
        by_cases mask : allowed=0
        · subst allowed
          dsimp only [markedTowerModesSource] at execution
          simp only [ite_true] at execution
          split at execution
          next payload failed => cases execution
          next tree successful =>
            have same := Except.ok.inj execution
            rw [←same]
            exact ⟨rfl,rfl⟩
        · simp only [markedTowerModesSource,ite_true,ite_eq_right mask] at execution
          cases execution
      · have actual : markedTowerModesDPCached .stat c ff allowed present cache=.ok run := by
          simpa only [markedTowerModesSource,ite_eq_right zero] using execution
        exact marked_tower_modes_ENTIRE_DP_observer .stat c ff allowed present cache observe outside run actual

noncomputable def markedTowerModesForeignSelect {K V : Type} (entry : MarkedTowerModesEntry K V) : Option (MarkedTowerModesEntry K V) :=
  if markedTowerPlainSourceFFGroupRawRow entry=none ∧ markedTowerPlainSourceFFDPRawRow entry=none then some entry else none

noncomputable def markedTowerModesForeignView {K V : Type} (cache : MarkedTowerModesContext K V) :=
  markedTowerNamespaceView markedTowerModesForeignSelect cache.ff.dictionary

theorem marked_tower_modes_ENTIRE_foreign_outside
    {K V : Type} (flags : Bool×Bool) : MarkedTowerModesOutside flags (@markedTowerModesForeignSelect K V) := by
  constructor
  · intro c ff present value entry literal
    simp [markedTowerModesForeignSelect,literal]
  · intro c ff allowed present value entry literal
    simp [markedTowerModesForeignSelect,literal]

/-- Keep the ENTIRE entry, not only a coefficient, for every flag
population other than this call's active group/DP pair. -/
noncomputable def markedTowerModesOtherFlagsSelect {K V : Type} (flags : Bool×Bool) (entry : MarkedTowerModesEntry K V) : Option (MarkedTowerModesEntry K V) :=
  match markedTowerPlainSourceFFGroupRawRow entry with
  | some row => if row.1.2.2.2.2=flags then none else some entry
  | none => match markedTowerPlainSourceFFDPRawRow entry with
    | some row => if row.1.2.2.2.2.2=flags then none else some entry
    | none => some entry

theorem marked_tower_modes_ENTIRE_other_flags_outside
    {K V : Type} (flags : Bool×Bool) : MarkedTowerModesOutside flags (@markedTowerModesOtherFlagsSelect K V flags) := by
  constructor
  · intro c ff present value entry literal
    simp only [markedTowerModesOtherFlagsSelect,literal,markedTowerPlainSourceGroupKey,ite_true]
  · intro c ff allowed present value entry literal
    have absent := (marked_tower_modes_ENTIRE_raw_namespaces_disjoint entry).2 (by rw [literal];exact Option.some_ne_none _)
    simp only [markedTowerModesOtherFlagsSelect,absent,literal,markedTowerPlainSourceDPKey,ite_true]

noncomputable def markedTowerModesFlagsSelect {K V : Type} (flags : Bool×Bool) (entry : MarkedTowerModesEntry K V) : Option (MarkedTowerModesEntry K V) :=
  match markedTowerPlainSourceFFGroupRawRow entry with
  | some row => if row.1.2.2.2.2=flags then some entry else none
  | none => match markedTowerPlainSourceFFDPRawRow entry with
    | some row => if row.1.2.2.2.2.2=flags then some entry else none
    | none => none

theorem marked_tower_modes_ENTIRE_flags_outside
    {K V : Type} (active observed : Bool×Bool) (different : active≠observed) :
    MarkedTowerModesOutside active (@markedTowerModesFlagsSelect K V observed) := by
  constructor
  · intro c ff present value entry literal
    simp only [markedTowerModesFlagsSelect,literal,markedTowerPlainSourceGroupKey,ite_eq_right different]
  · intro c ff allowed present value entry literal
    have absent := (marked_tower_modes_ENTIRE_raw_namespaces_disjoint entry).2 (by rw [literal];exact Option.some_ne_none _)
    simp only [markedTowerModesFlagsSelect,absent,literal,markedTowerPlainSourceDPKey,ite_eq_right different]

theorem marked_tower_modes_ENTIRE_source_other_flags
    {K V : Type} (refined stat : Bool) (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerModesContext K V)
    (run : MarkedTowerModesDPValue V×MarkedTowerModesContext K V)
    (execution : markedTowerModesSource refined stat c ff allowed present cache=.ok run) :
    markedTowerNamespaceView (markedTowerModesOtherFlagsSelect (refined,stat)) run.2.ff.dictionary=
      markedTowerNamespaceView (markedTowerModesOtherFlagsSelect (refined,stat)) cache.ff.dictionary ∧ run.2.ff.mapped=cache.ff.mapped :=
  marked_tower_modes_ENTIRE_source_observer refined stat c ff allowed present cache _
    (marked_tower_modes_ENTIRE_other_flags_outside (refined,stat)) run execution

theorem marked_tower_modes_ENTIRE_reply_observer
    {K V A : Type} (query : MarkedTowerModesQuery) (cache : MarkedTowerModesContext K V)
    (observe : MarkedTowerModesEntry K V → Option A)
    (outside : (query.1,query.2.1)=(true,true) ∨ MarkedTowerModesOutside (query.1,query.2.1) observe) :
    markedTowerNamespaceView observe (markedTowerModesReply query cache).2.ff.dictionary=markedTowerNamespaceView observe cache.ff.dictionary ∧
      (markedTowerModesReply query cache).2.ff.mapped=cache.ff.mapped := by
  rcases outside with mixed | outside
  · have first : query.1=true := congrArg Prod.fst mixed
    have second : query.2.1=true := congrArg Prod.snd mixed
    simp only [markedTowerModesReply,first,second,markedTowerModesSource]
    constructor <;> trivial
  · dsimp only [markedTowerModesReply]
    cases execution : markedTowerModesSource query.1 query.2.1 query.2.2.1 query.2.2.2.1 query.2.2.2.2.1 query.2.2.2.2.2 cache with
    | error _ => exact ⟨rfl,rfl⟩
    | ok run => exact marked_tower_modes_ENTIRE_source_observer _ _ _ _ _ _ _ observe outside run execution

/-- General history preservation: each call may have a DIFFERENT
mode, and the observer must lie outside that call's actual write keys.
The rejected true/true solve does not need an exclusion premise. -/
theorem marked_tower_modes_ENTIRE_history_observer
    {K V A : Type} (queries : List MarkedTowerModesQuery) (cache : MarkedTowerModesContext K V)
    (observe : MarkedTowerModesEntry K V → Option A)
    (outside : ∀ query∈queries,(query.1,query.2.1)=(true,true) ∨ MarkedTowerModesOutside (query.1,query.2.1) observe) :
    markedTowerNamespaceView observe (markedTowerModesHistory queries cache).2.ff.dictionary=markedTowerNamespaceView observe cache.ff.dictionary ∧
      (markedTowerModesHistory queries cache).2.ff.mapped=cache.ff.mapped := by
  induction queries generalizing cache with
  | nil => exact ⟨rfl,rfl⟩
  | cons query queries ih =>
    have first := marked_tower_modes_ENTIRE_reply_observer query cache observe (outside query List.mem_cons_self)
    have tail := ih (markedTowerModesReply query cache).2 (fun q member => outside q (List.mem_cons_of_mem query member))
    exact ⟨tail.1.trans first.1,tail.2.trans first.2⟩

/-- Every independent foreign/level/assembly population is retained
with its literal payload and original order throughout ANY mixed run. -/
theorem marked_tower_modes_ENTIRE_history_foreign
    {K V : Type} (queries : List MarkedTowerModesQuery) (cache : MarkedTowerModesContext K V) :
    markedTowerModesForeignView (markedTowerModesHistory queries cache).2=markedTowerModesForeignView cache ∧
      (markedTowerModesHistory queries cache).2.ff.mapped=cache.ff.mapped :=
  marked_tower_modes_ENTIRE_history_observer queries cache markedTowerModesForeignSelect
    (fun _ _ => Or.inr (marked_tower_modes_ENTIRE_foreign_outside _))

/-- BOTH true/true group and DP populations remain independent in
every SOLVE history, including queries that request that rejected mode. -/
theorem marked_tower_modes_ENTIRE_history_both_true
    {K V : Type} (queries : List MarkedTowerModesQuery) (cache : MarkedTowerModesContext K V) :
    markedTowerNamespaceView (markedTowerModesFlagsSelect (true,true)) (markedTowerModesHistory queries cache).2.ff.dictionary=
      markedTowerNamespaceView (markedTowerModesFlagsSelect (true,true)) cache.ff.dictionary := by
  apply (marked_tower_modes_ENTIRE_history_observer queries cache (markedTowerModesFlagsSelect (true,true)) ?_).1
  intro query _
  by_cases same : (query.1,query.2.1)=(true,true)
  · exact Or.inl same
  · exact Or.inr (marked_tower_modes_ENTIRE_flags_outside _ _ same)

/-- END-TO-END actual arbitrary mixed-mode history: complete original
graph getters/errors for EVERY query, independent foreign/order/mapped
preservation, and retained rejected-mode group/DP populations together. -/
theorem marked_tower_modes_ENTIRE_history_original_graph_and_populations
    {K V : Type} (queries : List MarkedTowerModesQuery) (cache : MarkedTowerModesContext K V) :
    MarkedTowerModesResponsesCorrect queries (markedTowerModesHistory queries cache).1 ∧
      markedTowerModesForeignView (markedTowerModesHistory queries cache).2=markedTowerModesForeignView cache ∧
      (markedTowerModesHistory queries cache).2.ff.mapped=cache.ff.mapped ∧
      markedTowerNamespaceView (markedTowerModesFlagsSelect (true,true)) (markedTowerModesHistory queries cache).2.ff.dictionary=
        markedTowerNamespaceView (markedTowerModesFlagsSelect (true,true)) cache.ff.dictionary := by
  have retained := marked_tower_modes_ENTIRE_history_foreign queries cache
  exact ⟨marked_tower_modes_ENTIRE_history_original_graph_census queries cache,retained.1,retained.2,
    marked_tower_modes_ENTIRE_history_both_true queries cache⟩

theorem marked_tower_modes_ENTIRE_groups_hit_full_state
    {K V : Type} (refined stat : Bool) (c ff : Nat) (present : Bool) (cache : MarkedTowerModesContext K V)
    (value : MarkedTowerModesGroupValue V)
    (found : markedTowerNamespaceFind markedTowerPlainSourceFFGroupRawRow (markedTowerPlainSourceGroupKey (c,ff,present) (refined,stat)) cache.ff.dictionary=some value) :
    markedTowerModesGroupsCached refined stat c ff present cache=.ok (value,cache) := by
  dsimp only [markedTowerModesGroupsCached]
  rw [found]

theorem marked_tower_modes_ENTIRE_DP_hit_full_state
    {K V : Type} (mode : MarkedTowerSolveMode) (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerModesContext K V)
    (value : MarkedTowerModesDPValue V)
    (found : markedTowerNamespaceFind markedTowerPlainSourceFFDPRawRow (markedTowerPlainSourceDPKey (c,ff,allowed,present) (markedTowerSolveModeFlags mode)) cache.ff.dictionary=some value) :
    markedTowerModesDPCached mode c ff allowed present cache=.ok (value,cache) := by
  dsimp only [markedTowerModesDPCached]
  rw [found]

theorem marked_tower_modes_ENTIRE_groups_repeat_full_state
    {K V : Type} (refined stat : Bool) (c ff : Nat) (present : Bool) (cache : MarkedTowerModesContext K V)
    (run : MarkedTowerModesGroupValue V×MarkedTowerModesContext K V)
    (execution : markedTowerModesGroupsCached refined stat c ff present cache=.ok run) :
    markedTowerModesGroupsCached refined stat c ff present run.2=.ok run :=
  marked_tower_modes_ENTIRE_groups_hit_full_state refined stat c ff present run.2 run.1
    (marked_tower_modes_ENTIRE_groups_stored refined stat c ff present cache run execution)

theorem marked_tower_modes_ENTIRE_DP_repeat_full_state
    {K V : Type} (mode : MarkedTowerSolveMode) (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerModesContext K V)
    (run : MarkedTowerModesDPValue V×MarkedTowerModesContext K V)
    (execution : markedTowerModesDPCached mode c ff allowed present cache=.ok run) :
    markedTowerModesDPCached mode c ff allowed present run.2=.ok run :=
  marked_tower_modes_ENTIRE_DP_hit_full_state mode c ff allowed present run.2 run.1
    (marked_tower_modes_ENTIRE_DP_stored mode c ff allowed present cache run execution)

/-- A successful solve MISS derives its actual intervening GROUPS
return and the exact subsequent mask-loop/cache state, for either a
group hit or a group miss. No independently recomputed stock is used. -/
theorem marked_tower_modes_ENTIRE_DP_miss_actual_group_schedule
    {K V : Type} (mode : MarkedTowerSolveMode) (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerModesContext K V)
    (missing : markedTowerNamespaceFind markedTowerPlainSourceFFDPRawRow (markedTowerPlainSourceDPKey (c,ff,allowed,present) (markedTowerSolveModeFlags mode)) cache.ff.dictionary=none)
    (run : MarkedTowerModesDPValue V×MarkedTowerModesContext K V)
    (execution : markedTowerModesDPCached mode c ff allowed present cache=.ok run) :
    ∃ groups,∃ actual : markedTowerModesGroupsCached (markedTowerSolveModeFlags mode).1 (markedTowerSolveModeFlags mode).2 c ff present cache=.ok groups,
      run=markedTowerModesConsumeGroups mode c ff allowed present groups.1
        (marked_tower_modes_ENTIRE_groups_native _ _ _ _ _ _ _ actual) groups.2 := by
  dsimp only [markedTowerModesDPCached] at execution
  rw [missing] at execution
  dsimp only at execution
  split at execution
  next payload failed => cases execution
  next groups successful => exact ⟨groups,successful,(Except.ok.inj execution).symm⟩

/-- On a GROUPS hit the full solve-miss continuation starts from the
UNCHANGED incoming context, so the shape engine and all its helpers are
skipped while the actual current mask loop still executes. -/
theorem marked_tower_modes_ENTIRE_DP_miss_group_hit_full_state
    {K V : Type} (mode : MarkedTowerSolveMode) (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerModesContext K V)
    (missing : markedTowerNamespaceFind markedTowerPlainSourceFFDPRawRow (markedTowerPlainSourceDPKey (c,ff,allowed,present) (markedTowerSolveModeFlags mode)) cache.ff.dictionary=none)
    (value : MarkedTowerModesGroupValue V)
    (found : markedTowerNamespaceFind markedTowerPlainSourceFFGroupRawRow (markedTowerPlainSourceGroupKey (c,ff,present) (markedTowerSolveModeFlags mode)) cache.ff.dictionary=some value) :
    ∃ actual : markedTowerModesGroupsCached (markedTowerSolveModeFlags mode).1 (markedTowerSolveModeFlags mode).2 c ff present cache=.ok (value,cache),
      markedTowerModesDPCached mode c ff allowed present cache=
        .ok (markedTowerModesConsumeGroups mode c ff allowed present value
          (marked_tower_modes_ENTIRE_groups_native _ _ _ _ _ _ _ actual) cache) := by
  have hit := marked_tower_modes_ENTIRE_groups_hit_full_state (markedTowerSolveModeFlags mode).1 (markedTowerSolveModeFlags mode).2 c ff present cache value found
  refine ⟨hit,?_⟩
  dsimp only [markedTowerModesDPCached]
  rw [missing]
  dsimp only
  split
  next payload failed =>
    have impossible := hit.symm.trans failed
    cases impossible
  next groups successful =>
    have same := (Except.ok.inj (hit.symm.trans successful)).symm
    subst groups
    rfl

theorem marked_tower_stat_raw_FF_ENTIRE_c0_cached_hit_full_state
    (ff : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) (value : MarkedTowerStatSolveTable)
    (found : markedTowerSourceMemoFind (ff,present) cache.zeroCones=some value) :
    markedTowerStatRawC0Cached ff present cache=.ok (value,cache) := by rw [markedTowerStatRawC0Cached,found]

theorem marked_tower_stat_raw_FF_ENTIRE_c0_cached_repeat_full_state
    (ff : Nat) (present : Bool) (cache : MarkedTowerStatTreeContext) (run : MarkedTowerStatSolveTable×MarkedTowerStatTreeContext)
    (execution : markedTowerStatRawC0Cached ff present cache=.ok run) :
    markedTowerStatRawC0Cached ff present run.2=.ok run := by
  have valid : bitValue present≤ff := by
    by_cases valid : bitValue present≤ff
    · exact valid
    · rw [marked_tower_stat_raw_FF_ENTIRE_c0_cached_invalid ff present cache valid] at execution
      cases execution
  have count : ff-bitValue present+bitValue present=ff := by omega
  have normalized := marked_tower_stat_raw_FF_ENTIRE_c0_cached_normalized (ff-bitValue present) present cache
  rw [count] at normalized
  have same := Except.ok.inj (normalized.symm.trans execution)
  have stored := marked_tower_stat_tree_ENTIRE_c0_cached_stored (ff-bitValue present) present cache
  rw [count,same] at stored
  exact marked_tower_stat_raw_FF_ENTIRE_c0_cached_hit_full_state ff present run.2 run.1 stored

/-- A literal GLOBAL hit skips ALL source/helper operations except
the earlier mandatory discriminator/zero-shortcut checks. -/
theorem marked_tower_modes_ENTIRE_source_global_hit_full_state
    {K V : Type} (mode : MarkedTowerSolveMode) (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerModesContext K V)
    (value : MarkedTowerModesDPValue V) (direct : mode=.stat → c≠0)
    (found : markedTowerNamespaceFind markedTowerPlainSourceFFDPRawRow (markedTowerPlainSourceDPKey (c,ff,allowed,present) (markedTowerSolveModeFlags mode)) cache.ff.dictionary=some value) :
    markedTowerModesSource (markedTowerSolveModeFlags mode).1 (markedTowerSolveModeFlags mode).2 c ff allowed present cache=.ok (value,cache) := by
  have hit := marked_tower_modes_ENTIRE_DP_hit_full_state mode c ff allowed present cache value found
  cases mode with
  | plain => exact hit
  | exact => exact hit
  | stat => simpa only [markedTowerSolveModeFlags,markedTowerModesSource,ite_eq_right (direct rfl)] using hit

/-- Every successful full source call repeats as a COMPLETE state
hit, including the separate c0 LRU. The same dictionary, helpers, TREE,
zero cache, every mode and independent population are returned. -/
theorem marked_tower_modes_ENTIRE_source_repeat_full_state
    {K V : Type} (refined stat : Bool) (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerModesContext K V)
    (run : MarkedTowerModesDPValue V×MarkedTowerModesContext K V)
    (execution : markedTowerModesSource refined stat c ff allowed present cache=.ok run) :
    markedTowerModesSource refined stat c ff allowed present run.2=.ok run := by
  cases refined with
  | true =>
    cases stat with
    | true => cases execution
    | false => exact marked_tower_modes_ENTIRE_DP_repeat_full_state .exact c ff allowed present cache run execution
  | false =>
    cases stat with
    | false => exact marked_tower_modes_ENTIRE_DP_repeat_full_state .plain c ff allowed present cache run execution
    | true =>
      by_cases zero : c=0
      · subst c
        by_cases mask : allowed=0
        · subst allowed
          dsimp only [markedTowerModesSource] at execution
          simp only [ite_true] at execution
          split at execution
          next payload failed => cases execution
          next tree successful =>
            have same := Except.ok.inj execution
            rw [←same]
            simp only [markedTowerModesSource,ite_true,
              marked_tower_stat_raw_FF_ENTIRE_c0_cached_repeat_full_state ff present cache.stock tree successful]
        · simp only [markedTowerModesSource,ite_true,ite_eq_right mask] at execution
          cases execution
      · have actual : markedTowerModesDPCached .stat c ff allowed present cache=.ok run := by
          simpa only [markedTowerModesSource,ite_eq_right zero] using execution
        simpa only [markedTowerModesSource,ite_eq_right zero] using marked_tower_modes_ENTIRE_DP_repeat_full_state .stat c ff allowed present cache run actual

/-- Entire source return joins original graph getters to actual
foreign/other-mode preservation and the complete-state repeat law. -/
theorem marked_tower_modes_ENTIRE_source_original_graph_and_state
    {K V : Type} (refined stat : Bool) (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerModesContext K V)
    (run : MarkedTowerModesDPValue V×MarkedTowerModesContext K V)
    (execution : markedTowerModesSource refined stat c ff allowed present cache=.ok run) :
    MarkedTowerModesCensus refined stat c ff allowed present run.1 ∧
      markedTowerModesForeignView run.2=markedTowerModesForeignView cache ∧ run.2.ff.mapped=cache.ff.mapped ∧
      markedTowerNamespaceView (markedTowerModesOtherFlagsSelect (refined,stat)) run.2.ff.dictionary=
        markedTowerNamespaceView (markedTowerModesOtherFlagsSelect (refined,stat)) cache.ff.dictionary ∧
      markedTowerModesSource refined stat c ff allowed present run.2=.ok run := by
  have foreign := marked_tower_modes_ENTIRE_source_observer refined stat c ff allowed present cache markedTowerModesForeignSelect
    (marked_tower_modes_ENTIRE_foreign_outside _) run execution
  exact ⟨marked_tower_modes_ENTIRE_source_original_graph_census refined stat c ff allowed present cache run execution,
    foreign.1,foreign.2,(marked_tower_modes_ENTIRE_source_other_flags refined stat c ff allowed present cache run execution).1,
    marked_tower_modes_ENTIRE_source_repeat_full_state refined stat c ff allowed present cache run execution⟩

theorem marked_tower_modes_ENTIRE_history_append_full_state
    {K V : Type} (first rest : List MarkedTowerModesQuery) (cache : MarkedTowerModesContext K V) :
    markedTowerModesHistory (first++rest) cache=
      ((markedTowerModesHistory first cache).1++(markedTowerModesHistory rest (markedTowerModesHistory first cache).2).1,
        (markedTowerModesHistory rest (markedTowerModesHistory first cache).2).2) := by
  induction first generalizing cache with
  | nil => rfl
  | cons query first ih =>
    dsimp only [List.cons_append,markedTowerModesHistory]
    rw [ih]

noncomputable def markedTowerNamespaceKeySelect {E K A : Type} (select : E → Option (K×A)) (key : K) (entry : E) : Option E :=
  match select entry with
  | none => none
  | some pair => if pair.1=key then some entry else none

/-- Exact-key observation retains precisely the entries a genuine
lookup can return; all other flag namespaces are ignored by that lookup. -/
theorem marked_tower_namespace_ENTIRE_find_key_view
    {E K A : Type} (select : E → Option (K×A)) (key : K) (entries : List E) :
    markedTowerNamespaceFind select key (markedTowerNamespaceView (markedTowerNamespaceKeySelect select key) entries)=
      markedTowerNamespaceFind select key entries := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    cases found : select entry with
    | none => simpa only [markedTowerNamespaceKeySelect,found,markedTowerNamespaceView,markedTowerNamespaceFind] using ih
    | some pair =>
      by_cases same : pair.1=key
      · simp only [markedTowerNamespaceKeySelect,found,ite_eq_left same,markedTowerNamespaceView,markedTowerNamespaceFind]
      · simpa only [markedTowerNamespaceKeySelect,found,ite_eq_right same,markedTowerNamespaceView,markedTowerNamespaceFind] using ih

theorem marked_tower_modes_ENTIRE_DP_key_outside_other_flags
    {K V : Type} (active target : Bool×Bool) (different : active≠target)
    (c ff allowed : Nat) (present : Bool) :
    MarkedTowerModesOutside active
      (@markedTowerNamespaceKeySelect (MarkedTowerModesEntry K V) _ _ markedTowerPlainSourceFFDPRawRow
        (markedTowerPlainSourceDPKey (c,ff,allowed,present) target)) := by
  constructor
  · intro d f returned value entry literal
    have absent := (marked_tower_modes_ENTIRE_raw_namespaces_disjoint entry).1 (by rw [literal];exact Option.some_ne_none _)
    simp only [markedTowerNamespaceKeySelect,absent]
  · intro d f mask returned value entry literal
    have unequal : markedTowerPlainSourceDPKey (d,f,mask,returned) active≠markedTowerPlainSourceDPKey (c,ff,allowed,present) target :=
      fun same => different (marked_tower_plain_source_FF_ENTIRE_DP_key_injective _ _ _ _ same).2
    simp only [markedTowerNamespaceKeySelect,literal,ite_eq_right unequal]

/-- A target DP value remains the ACTUAL stored value through any
intervening history of other modes, including rejected mixed queries. -/
theorem marked_tower_modes_ENTIRE_history_other_modes_preserve_DP_key
    {K V : Type} (mode : MarkedTowerSolveMode) (c ff allowed : Nat) (present : Bool)
    (queries : List MarkedTowerModesQuery) (cache : MarkedTowerModesContext K V)
    (different : ∀ query∈queries,(query.1,query.2.1)≠markedTowerSolveModeFlags mode) :
    markedTowerNamespaceFind markedTowerPlainSourceFFDPRawRow (markedTowerPlainSourceDPKey (c,ff,allowed,present) (markedTowerSolveModeFlags mode))
      (markedTowerModesHistory queries cache).2.ff.dictionary=
    markedTowerNamespaceFind markedTowerPlainSourceFFDPRawRow (markedTowerPlainSourceDPKey (c,ff,allowed,present) (markedTowerSolveModeFlags mode)) cache.ff.dictionary := by
  let key := markedTowerPlainSourceDPKey (c,ff,allowed,present) (markedTowerSolveModeFlags mode)
  let observe := @markedTowerNamespaceKeySelect (MarkedTowerModesEntry K V) _ _ markedTowerPlainSourceFFDPRawRow key
  have retained := marked_tower_modes_ENTIRE_history_observer queries cache observe
    (fun query member => Or.inr (marked_tower_modes_ENTIRE_DP_key_outside_other_flags _ _ (different query member) c ff allowed present))
  rw [←marked_tower_namespace_ENTIRE_find_key_view markedTowerPlainSourceFFDPRawRow key (markedTowerModesHistory queries cache).2.ff.dictionary,
    ←marked_tower_namespace_ENTIRE_find_key_view markedTowerPlainSourceFFDPRawRow key cache.ff.dictionary]
  exact congrArg (markedTowerNamespaceFind markedTowerPlainSourceFFDPRawRow key) retained.1

/-- END-TO-END interleaving law: after arbitrary other-mode calls,
the target source returns its stored table and the FULL CURRENT context,
skipping all target helpers while retaining all intervening effects. -/
theorem marked_tower_modes_ENTIRE_source_hit_after_other_mode_history
    {K V : Type} (mode : MarkedTowerSolveMode) (c ff allowed : Nat) (present : Bool)
    (queries : List MarkedTowerModesQuery) (cache : MarkedTowerModesContext K V)
    (value : MarkedTowerModesDPValue V) (direct : mode=.stat → c≠0)
    (different : ∀ query∈queries,(query.1,query.2.1)≠markedTowerSolveModeFlags mode)
    (found : markedTowerNamespaceFind markedTowerPlainSourceFFDPRawRow (markedTowerPlainSourceDPKey (c,ff,allowed,present) (markedTowerSolveModeFlags mode)) cache.ff.dictionary=some value) :
    markedTowerModesSource (markedTowerSolveModeFlags mode).1 (markedTowerSolveModeFlags mode).2 c ff allowed present
      (markedTowerModesHistory queries cache).2=.ok (value,(markedTowerModesHistory queries cache).2) :=
  marked_tower_modes_ENTIRE_source_global_hit_full_state mode c ff allowed present _ value direct
    ((marked_tower_modes_ENTIRE_history_other_modes_preserve_DP_key mode c ff allowed present queries cache different).trans found)

/-- Statistical zero solve bypasses the ENTIRE GLOBAL dictionary,
even its own populated keys, and returns the actual separate-LRU run. -/
theorem marked_tower_modes_ENTIRE_source_zero_full_FF_unchanged
    {K V : Type} (ff : Nat) (present : Bool) (cache : MarkedTowerModesContext K V)
    (run : MarkedTowerModesDPValue V×MarkedTowerModesContext K V)
    (execution : markedTowerModesSource false true 0 ff 0 present cache=.ok run) :
    run.2.ff=cache.ff ∧ ∃ tree,markedTowerStatRawC0Cached ff present cache.stock=.ok tree ∧
      run=(.inr (.dp tree.1),{cache with stock:=tree.2}) := by
  dsimp only [markedTowerModesSource] at execution
  simp only [ite_true] at execution
  split at execution
  next payload failed => cases execution
  next tree successful =>
    have same := Except.ok.inj execution
    refine ⟨?_,tree,successful,same.symm⟩
    rw [←same]

theorem marked_tower_modes_ENTIRE_error_reply_full_state
    {K V : Type} (query : MarkedTowerModesQuery) (cache : MarkedTowerModesContext K V) (payload : MarkedTowerStatRawFFError)
    (failed : markedTowerModesInputError query.1 query.2.1 query.2.2.1 query.2.2.2.1 query.2.2.2.2.1 query.2.2.2.2.2=some payload) :
    markedTowerModesReply query cache=(.error payload,cache) := by
  have actual := marked_tower_modes_ENTIRE_source_outcome query.1 query.2.1 query.2.2.1 query.2.2.2.1 query.2.2.2.2.1 query.2.2.2.2.2 cache
  rw [failed] at actual
  simp only [markedTowerModesReply,actual]

theorem marked_tower_modes_ENTIRE_cold_history_original_graph_and_populations
    (K V : Type) (queries : List MarkedTowerModesQuery) :
    let cold := markedTowerModesAllCold K V
    MarkedTowerModesResponsesCorrect queries (markedTowerModesHistory queries cold).1 ∧
      markedTowerModesForeignView (markedTowerModesHistory queries cold).2=markedTowerModesForeignView cold ∧
      (markedTowerModesHistory queries cold).2.ff.mapped=cold.ff.mapped ∧
      markedTowerNamespaceView (markedTowerModesFlagsSelect (true,true)) (markedTowerModesHistory queries cold).2.ff.dictionary=
        markedTowerNamespaceView (markedTowerModesFlagsSelect (true,true)) cold.ff.dictionary :=
  marked_tower_modes_ENTIRE_history_original_graph_and_populations queries (markedTowerModesAllCold K V)

end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical

abbrev MarkedTowerStatLevelKey := Nat×Nat×List (Nat×Nat)×Nat×Nat×Nat
abbrev MarkedTowerStatMappedKey := List (Nat×Nat)×Nat×Nat×Nat
abbrev MarkedTowerStatTable (A : Type) := List (A×MarkedTowerStatResultValue)

/-- Literal signed triple dictionary addition, shared by the actual
upper statistical routines. New keys append; zero triples remain. -/
noncomputable def markedTowerStatTableAdd {A : Type} (key : A) (value : MarkedTowerStatResultValue) (scale : Int) :
    MarkedTowerStatTable A → MarkedTowerStatTable A
  | [] => [(key,markedTowerStatResultMerge scale (0,0,0) value)]
  | entry::entries => if entry.1=key then (key,markedTowerStatResultMerge scale entry.2 value)::entries
      else entry::markedTowerStatTableAdd key value scale entries

def markedTowerStatTableObservation {A : Type} (slot : MarkedTowerStatResultSlot) (table : MarkedTowerStatTable A) (observe : A → Int) : Int :=
  (table.map (fun entry => markedTowerStatResultComponent slot entry.2*observe entry.1)).sum

theorem marked_tower_stat_upper_ENTIRE_add_observation
    {A : Type} (key : A) (value : MarkedTowerStatResultValue) (scale : Int) (table : MarkedTowerStatTable A)
    (slot : MarkedTowerStatResultSlot) (observe : A → Int) :
    markedTowerStatTableObservation slot (markedTowerStatTableAdd key value scale table) observe=
      markedTowerStatTableObservation slot table observe+scale*markedTowerStatResultComponent slot value*observe key := by
  induction table with
  | nil =>
    change markedTowerStatResultComponent slot (markedTowerStatResultMerge scale (0,0,0) value)*observe key+0=
      0+scale*markedTowerStatResultComponent slot value*observe key
    rw [marked_tower_stat_terminal_ENTIRE_result_merge_component]
    have zero : markedTowerStatResultComponent slot (0,0,0)=0 := by cases slot with | none => rfl | some shot => cases shot <;> rfl
    rw [zero,Int.zero_add,Int.zero_add,Int.add_zero]
  | cons entry entries ih =>
    by_cases same : entry.1=key
    · simp only [markedTowerStatTableAdd,ite_eq_left same,markedTowerStatTableObservation,List.map_cons,List.sum_cons]
      rw [marked_tower_stat_terminal_ENTIRE_result_merge_component,Int.add_mul,same]
      exact Int.add_right_comm _ _ _
    · simp only [markedTowerStatTableAdd,ite_eq_right same,markedTowerStatTableObservation,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      exact (Int.add_assoc _ _ _).symm

def markedTowerStatUpperMul (left right : MarkedTowerStatResultValue) : MarkedTowerStatResultValue :=
  (left.1*right.1,left.2.1*right.1+left.1*right.2.1,left.2.2*right.1+left.1*right.2.2)

def markedTowerStatUpperAddFree (value : MarkedTowerStatResultValue) (degree : Nat) (shot : Bool) : MarkedTowerStatResultValue :=
  if shot then (value.1,value.2.1,value.2.2+value.1*(3 : Int)^degree)
  else (value.1,value.2.1+value.1*(3 : Int)^degree,value.2.2)

def markedTowerStatChildLiteral (tag : Nat×Bool) : Nat×Nat := (tag.1,bitValue tag.2)
def markedTowerStatChildLE (first second : Nat×Nat) : Bool :=
  decide (first.1<second.1 ∨ first.1=second.1 ∧ first.2≤second.2)

theorem marked_tower_stat_upper_ENTIRE_child_sort_literal (word : List (Nat×Bool)) :
    (word.mergeSort markedTowerLevelRawChildLE).map markedTowerStatChildLiteral=
      (word.map markedTowerStatChildLiteral).mergeSort markedTowerStatChildLE :=
  List.map_mergeSort (fun _ _ _ _ => rfl)

noncomputable def markedTowerStatLevelCompress (key : MarkedTowerRefinedLevelRawKey) : MarkedTowerStatLevelKey :=
  (key.1,bitValue key.2.1,key.2.2.1.map markedTowerStatChildLiteral,key.2.2.2.1,
    markedTowerStatProfileShotCount key.2.2.2.2 false,markedTowerStatProfileShotCount key.2.2.2.2 true)

noncomputable def markedTowerStatMappedCompress (key : MarkedTowerRefinedMappedSlotKey) : MarkedTowerStatMappedKey :=
  (key.1.map markedTowerStatChildLiteral,key.2.1,markedTowerStatProfileShotCount key.2.2 false,markedTowerStatProfileShotCount key.2.2 true)

def markedTowerStatMappedOwnBits (key : MarkedTowerStatLevelKey) : List Nat := if key.1-key.2.1=0 then [1] else [0,1]

def markedTowerStatMappedOutputKey (color : LevelSlotRootColor) (key : MarkedTowerStatLevelKey) (bit : Nat) : MarkedTowerStatMappedKey :=
  let root := (key.1-key.2.1+bit,key.2.1)
  match color with
  | .child => (key.2.2.1++[root],key.2.2.2.1,key.2.2.2.2.1,key.2.2.2.2.2)
  | .mark => (key.2.2.1,key.2.2.2.1+key.2.1,key.2.2.2.2.1,key.2.2.2.2.2)
  | .filler => if key.2.1=0 then (key.2.2.1,key.2.2.2.1,key.2.2.2.2.1+1,key.2.2.2.2.2)
      else (key.2.2.1,key.2.2.2.1,key.2.2.2.2.1,key.2.2.2.2.2+1)

def markedTowerStatMappedOutputValue (color : LevelSlotRootColor) (key : MarkedTowerStatLevelKey) (bit : Nat)
    (value : MarkedTowerStatResultValue) : MarkedTowerStatResultValue :=
  match color with
  | .child => value
  | .mark => value
  | .filler => markedTowerStatUpperAddFree value (key.1-key.2.1+bit) (decide (key.2.1≠0))

noncomputable def markedTowerStatMappedBits (color : LevelSlotRootColor) (key : MarkedTowerStatLevelKey) (value : MarkedTowerStatResultValue) :
    List Nat → MarkedTowerStatTable MarkedTowerStatMappedKey → MarkedTowerStatTable MarkedTowerStatMappedKey
  | [],prior => prior
  | bit::bits,prior => markedTowerStatMappedBits color key value bits
      (markedTowerStatTableAdd (markedTowerStatMappedOutputKey color key bit) (markedTowerStatMappedOutputValue color key bit value) 1 prior)

/-- Actual sub.items()/forced-bit traversal and all three entry roles,
with every collision/zero written into the returned dictionary. -/
noncomputable def markedTowerStatMappedRows (color : LevelSlotRootColor) :
    MarkedTowerStatTable MarkedTowerStatLevelKey → MarkedTowerStatTable MarkedTowerStatMappedKey → MarkedTowerStatTable MarkedTowerStatMappedKey
  | [],prior => prior
  | entry::entries,prior => markedTowerStatMappedRows color entries
      (markedTowerStatMappedBits color entry.1 entry.2 (markedTowerStatMappedOwnBits entry.1) prior)

noncomputable def markedTowerStatMappedRun (color : LevelSlotRootColor) (sub : MarkedTowerStatTable MarkedTowerStatLevelKey) :
    MarkedTowerStatTable MarkedTowerStatMappedKey := markedTowerStatMappedRows color sub []

noncomputable def markedTowerStatLevelObserve (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatLevelKey → Int)
    (key : MarkedTowerRefinedLevelRawKey) : Int :=
  markedTowerStatProfileComponent slot key.2.2.2.2*observe (markedTowerStatLevelCompress key)

noncomputable def markedTowerStatMappedObserve (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatMappedKey → Int)
    (key : MarkedTowerRefinedMappedSlotKey) : Int :=
  markedTowerStatProfileComponent slot key.2.2*observe (markedTowerStatMappedCompress key)

theorem marked_tower_stat_upper_ENTIRE_shot_count_append (first second : List (Nat×Bool)) (shot : Bool) :
    markedTowerStatProfileShotCount (first++second) shot=
      markedTowerStatProfileShotCount first shot+markedTowerStatProfileShotCount second shot := by
  simp only [markedTowerStatProfileShotCount,List.map_append,List.sum_append]

theorem marked_tower_stat_upper_ENTIRE_pointed_append (first second : List (Nat×Bool)) (shot : Bool) :
    markedTowerStatProfileComponent (some shot) (first++second)=
      markedTowerStatProfileComponent (some shot) first+markedTowerStatProfileComponent (some shot) second := by
  simp only [markedTowerStatProfileComponent,List.map_append,List.sum_append]

theorem marked_tower_stat_mapped_ENTIRE_literal_bits (key : MarkedTowerRefinedLevelRawKey) :
    (markedTowerLevelMappedOwnBits (key.1,key.2.1)).map bitValue=markedTowerStatMappedOwnBits (markedTowerStatLevelCompress key) := by
  unfold markedTowerLevelMappedOwnBits markedTowerStatMappedOwnBits markedTowerStatLevelCompress
  split <;> rfl

theorem marked_tower_stat_mapped_ENTIRE_literal_key (color : LevelSlotRootColor) (key : MarkedTowerRefinedLevelRawKey) (bit : Bool) :
    markedTowerStatMappedOutputKey color (markedTowerStatLevelCompress key) (bitValue bit)=
      markedTowerStatMappedCompress (markedTowerRefinedLiteralMappedSlotKey color key bit) := by
  cases color with
  | child => simp only [markedTowerStatMappedOutputKey,markedTowerStatLevelCompress,markedTowerStatMappedCompress,
      markedTowerRefinedLiteralMappedSlotKey,List.map_append,List.map_cons,List.map_nil,markedTowerStatChildLiteral]
  | mark => rfl
  | filler =>
    let root : Nat×Bool := (key.1-bitValue key.2.1+bitValue bit,key.2.1)
    have sorted := List.mergeSort_perm (key.2.2.2.2++[root]) markedTowerLevelRawChildLE
    change (if bitValue key.2.1=0 then
      (key.2.2.1.map markedTowerStatChildLiteral,key.2.2.2.1,markedTowerStatProfileShotCount key.2.2.2.2 false+1,markedTowerStatProfileShotCount key.2.2.2.2 true)
      else (key.2.2.1.map markedTowerStatChildLiteral,key.2.2.2.1,markedTowerStatProfileShotCount key.2.2.2.2 false,markedTowerStatProfileShotCount key.2.2.2.2 true+1))=
      (key.2.2.1.map markedTowerStatChildLiteral,key.2.2.2.1,
        markedTowerStatProfileShotCount ((key.2.2.2.2++[root]).mergeSort markedTowerLevelRawChildLE) false,
        markedTowerStatProfileShotCount ((key.2.2.2.2++[root]).mergeSort markedTowerLevelRawChildLE) true)
    rw [marked_tower_stat_profile_ENTIRE_shot_count_permutation sorted false,
      marked_tower_stat_profile_ENTIRE_shot_count_permutation sorted true,
      marked_tower_stat_upper_ENTIRE_shot_count_append,marked_tower_stat_upper_ENTIRE_shot_count_append]
    cases flag : key.2.1 <;> simp [root,flag,markedTowerStatProfileShotCount,bitValue]

def markedTowerStatMappedExtra (color : LevelSlotRootColor) (key : MarkedTowerStatLevelKey) (bit : Nat) : MarkedTowerStatResultSlot → Int
  | none => 0
  | some shot => match color with
    | .child => 0
    | .mark => 0
    | .filler => if (decide (key.2.1≠0))=shot then (3 : Int)^(key.1-key.2.1+bit) else 0

theorem marked_tower_stat_mapped_ENTIRE_value_component
    (color : LevelSlotRootColor) (key : MarkedTowerStatLevelKey) (bit : Nat) (value : MarkedTowerStatResultValue) (slot : MarkedTowerStatResultSlot) :
    markedTowerStatResultComponent slot (markedTowerStatMappedOutputValue color key bit value)=
      markedTowerStatResultComponent slot value+value.1*markedTowerStatMappedExtra color key bit slot := by
  cases color <;> cases slot with
  | none =>
    by_cases zero : key.2.1=0 <;> simp [markedTowerStatMappedOutputValue,markedTowerStatMappedExtra,markedTowerStatUpperAddFree,markedTowerStatResultComponent,zero]
  | some shot =>
    cases shot <;> by_cases zero : key.2.1=0 <;>
      simp [markedTowerStatMappedOutputValue,markedTowerStatMappedExtra,markedTowerStatUpperAddFree,markedTowerStatResultComponent,zero]

theorem marked_tower_stat_mapped_ENTIRE_original_component
    (color : LevelSlotRootColor) (key : MarkedTowerRefinedLevelRawKey) (bit : Bool) (slot : MarkedTowerStatResultSlot) :
    markedTowerStatProfileComponent slot (markedTowerRefinedLiteralMappedSlotKey color key bit).2.2=
      markedTowerStatProfileComponent slot key.2.2.2.2+
        markedTowerStatMappedExtra color (markedTowerStatLevelCompress key) (bitValue bit) slot := by
  cases color with
  | child => cases slot <;> simp [markedTowerRefinedLiteralMappedSlotKey,markedTowerStatMappedExtra]
  | mark => cases slot <;> simp [markedTowerRefinedLiteralMappedSlotKey,markedTowerStatMappedExtra]
  | filler =>
    cases slot with
    | none => simp [markedTowerStatMappedExtra,markedTowerStatProfileComponent]
    | some shot =>
      have sorted := List.mergeSort_perm (key.2.2.2.2++[(key.1-bitValue key.2.1+bitValue bit,key.2.1)]) markedTowerLevelRawChildLE
      change markedTowerStatProfileComponent (some shot) ((key.2.2.2.2++[_]).mergeSort markedTowerLevelRawChildLE)=_
      rw [marked_tower_stat_profile_ENTIRE_component_permutation sorted,
        marked_tower_stat_upper_ENTIRE_pointed_append]
      cases flag : key.2.1 <;> cases shot <;>
        simp [markedTowerStatProfileComponent,markedTowerStatMappedExtra,markedTowerStatLevelCompress,flag,bitValue]

theorem marked_tower_stat_mapped_ENTIRE_bits_observation
    (color : LevelSlotRootColor) (key : MarkedTowerStatLevelKey) (value : MarkedTowerStatResultValue) (bits : List Nat)
    (prior : MarkedTowerStatTable MarkedTowerStatMappedKey) (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatMappedKey → Int) :
    markedTowerStatTableObservation slot (markedTowerStatMappedBits color key value bits prior) observe=
      markedTowerStatTableObservation slot prior observe+
      (bits.map (fun bit => markedTowerStatResultComponent slot (markedTowerStatMappedOutputValue color key bit value)*
        observe (markedTowerStatMappedOutputKey color key bit))).sum := by
  induction bits generalizing prior with
  | nil => simp only [markedTowerStatMappedBits,List.map_nil,List.sum_nil,Int.add_zero]
  | cons bit bits ih =>
    rw [markedTowerStatMappedBits,ih,marked_tower_stat_upper_ENTIRE_add_observation]
    simp only [Int.one_mul,List.map_cons,List.sum_cons,Int.add_assoc]

theorem marked_tower_stat_mapped_ENTIRE_rows_observation
    (color : LevelSlotRootColor) (sub : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (prior : MarkedTowerStatTable MarkedTowerStatMappedKey) (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatMappedKey → Int) :
    markedTowerStatTableObservation slot (markedTowerStatMappedRows color sub prior) observe=
      markedTowerStatTableObservation slot prior observe+
      (sub.map (fun entry => ((markedTowerStatMappedOwnBits entry.1).map (fun bit =>
        markedTowerStatResultComponent slot (markedTowerStatMappedOutputValue color entry.1 bit entry.2)*
          observe (markedTowerStatMappedOutputKey color entry.1 bit))).sum)).sum := by
  induction sub generalizing prior with
  | nil => simp only [markedTowerStatMappedRows,List.map_nil,List.sum_nil,Int.add_zero]
  | cons entry entries ih =>
    rw [markedTowerStatMappedRows,ih,marked_tower_stat_mapped_ENTIRE_bits_observation]
    simp only [List.map_cons,List.sum_cons,Int.add_assoc]

theorem marked_tower_stat_mapped_ENTIRE_row_linear
    (color : LevelSlotRootColor) (key : MarkedTowerStatLevelKey) (value : MarkedTowerStatResultValue)
    (bits : List Nat) (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatMappedKey → Int) :
    (bits.map (fun bit => markedTowerStatResultComponent slot (markedTowerStatMappedOutputValue color key bit value)*
      observe (markedTowerStatMappedOutputKey color key bit))).sum=
      markedTowerStatResultComponent slot value*(bits.map (fun bit => observe (markedTowerStatMappedOutputKey color key bit))).sum+
      value.1*(bits.map (fun bit => markedTowerStatMappedExtra color key bit slot*observe (markedTowerStatMappedOutputKey color key bit))).sum := by
  simp only [marked_tower_stat_mapped_ENTIRE_value_component,Int.add_mul,Int.mul_assoc]
  rw [sum_map_add_integer,←sum_map_mul_left_integer,←sum_map_mul_left_integer]

theorem marked_tower_stat_mapped_ENTIRE_run_linear
    (color : LevelSlotRootColor) (sub : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatMappedKey → Int) :
    markedTowerStatTableObservation slot (markedTowerStatMappedRun color sub) observe=
      markedTowerStatTableObservation slot sub (fun key => ((markedTowerStatMappedOwnBits key).map
        (fun bit => observe (markedTowerStatMappedOutputKey color key bit))).sum)+
      markedTowerStatTableObservation none sub (fun key => ((markedTowerStatMappedOwnBits key).map
        (fun bit => markedTowerStatMappedExtra color key bit slot*observe (markedTowerStatMappedOutputKey color key bit))).sum) := by
  rw [markedTowerStatMappedRun,marked_tower_stat_mapped_ENTIRE_rows_observation]
  change 0+_= _
  simp only [Int.zero_add,marked_tower_stat_mapped_ENTIRE_row_linear]
  exact sum_map_add_integer _ _ _

/-- ALL THREE observations of the actual mapped traversal commute
with full-word physical compression; no statistical grammar is assumed. -/
theorem marked_tower_stat_mapped_ENTIRE_full_profile_transport
    (color : LevelSlotRootColor) (sub : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (original : FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (input : ∀ slot observe,markedTowerStatTableObservation slot sub observe=weightedTableObservation original (markedTowerStatLevelObserve slot observe))
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatMappedKey → Int) :
    markedTowerStatTableObservation slot (markedTowerStatMappedRun color sub) observe=
      weightedTableObservation (markedTowerRefinedMappedSlotRun color original) (markedTowerStatMappedObserve slot observe) := by
  rw [marked_tower_stat_mapped_ENTIRE_run_linear,input,input,marked_tower_refined_mapped_slot_ENTIRE_observation]
  unfold weightedTableObservation markedTowerStatLevelObserve
  rw [←sum_map_add_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  rw [←Int.mul_add]
  apply congrArg (fun x => entry.2*x)
  dsimp only
  rw [←marked_tower_stat_mapped_ENTIRE_literal_bits]
  simp only [List.map_map,Function.comp_def]
  have scalar : markedTowerStatProfileComponent none entry.1.2.2.2.2=1 := rfl
  rw [scalar,Int.one_mul,←sum_map_mul_left_integer,←sum_map_add_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro bit _
  rw [marked_tower_stat_mapped_ENTIRE_literal_key]
  unfold markedTowerStatMappedObserve
  rw [marked_tower_stat_mapped_ENTIRE_original_component,Int.add_mul]

noncomputable def markedTowerStatWordMoment (word : List (Nat×Bool)) : MarkedTowerStatResultValue :=
  (1,markedTowerStatProfileComponent (some false) word,markedTowerStatProfileComponent (some true) word)

theorem marked_tower_stat_upper_ENTIRE_word_moment_component (word : List (Nat×Bool)) (slot : MarkedTowerStatResultSlot) :
    markedTowerStatResultComponent slot (markedTowerStatWordMoment word)=markedTowerStatProfileComponent slot word := by
  cases slot with | none => rfl | some shot => cases shot <;> rfl

/-- Mathematical full-profile compression, used ONLY to express the
independent original graph census, never as a recursive source evaluator. -/
noncomputable def markedTowerStatLevelFromFullRows : FiniteWeightedTable MarkedTowerRefinedLevelRawKey →
    MarkedTowerStatTable MarkedTowerStatLevelKey → MarkedTowerStatTable MarkedTowerStatLevelKey
  | [],prior => prior
  | entry::entries,prior => markedTowerStatLevelFromFullRows entries
      (markedTowerStatTableAdd (markedTowerStatLevelCompress entry.1) (markedTowerStatWordMoment entry.1.2.2.2.2) entry.2 prior)

theorem marked_tower_stat_upper_ENTIRE_level_full_compression
    (original : FiniteWeightedTable MarkedTowerRefinedLevelRawKey) (prior : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatLevelKey → Int) :
    markedTowerStatTableObservation slot (markedTowerStatLevelFromFullRows original prior) observe=
      markedTowerStatTableObservation slot prior observe+weightedTableObservation original (markedTowerStatLevelObserve slot observe) := by
  induction original generalizing prior with
  | nil => simp [markedTowerStatLevelFromFullRows,weightedTableObservation]
  | cons entry entries ih =>
    rw [markedTowerStatLevelFromFullRows,ih,marked_tower_stat_upper_ENTIRE_add_observation,marked_tower_stat_upper_ENTIRE_word_moment_component]
    change _=markedTowerStatTableObservation slot prior observe+(_+_)
    rw [Int.mul_assoc]
    exact Int.add_assoc _ _ _

/-- Native mapped bit/role/dictionary computation over the ENTIRE
independent original physical child-graph stock. All free-degree/shot
moments and literal output coordinates are retained, not only a mass. -/
theorem marked_tower_stat_mapped_ENTIRE_original_physical_census
    {V : Type} {h : V} (vertices : FiniteListing V) (marks children : V → Prop) (ret : Option V)
    (color : LevelSlotRootColor) (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatMappedKey → Int) :
    markedTowerStatTableObservation slot
      (markedTowerStatMappedRun color (markedTowerStatLevelFromFullRows
        (markedTowerRefinedOriginalKeyStock (h:=h) vertices marks children ret) [])) observe=
      ((markedTowerLevelPhysicalMappedChoiceListing vertices h marks children ret).elements.map (fun choice =>
        markedTowerStatMappedObserve slot observe (markedTowerRefinedPhysicalMappedProjection vertices h marks children ret color choice))).sum := by
  refine (marked_tower_stat_mapped_ENTIRE_full_profile_transport color _ (markedTowerRefinedOriginalKeyStock (h:=h) vertices marks children ret) (fun s f => ?_) slot observe).trans ?_
  · have compressed := marked_tower_stat_upper_ENTIRE_level_full_compression
      (markedTowerRefinedOriginalKeyStock (h:=h) vertices marks children ret) [] s f
    exact (compressed.trans (Int.zero_add _))
  · exact marked_tower_refined_mapped_slot_ENTIRE_original_physical_observation vertices marks children ret color _

theorem marked_tower_stat_upper_ENTIRE_add_support
    {A : Type} (key : A) (value : MarkedTowerStatResultValue) (scale : Int) (table : MarkedTowerStatTable A) :
    ∀ found∈(markedTowerStatTableAdd key value scale table).map Prod.fst,found=key ∨ found∈table.map Prod.fst := by
  induction table with
  | nil => intro found member;simpa [markedTowerStatTableAdd] using member
  | cons head tail ih =>
    intro found member
    simp only [markedTowerStatTableAdd] at member
    split at member
    · simp only [List.map_cons] at member
      rcases List.mem_cons.mp member with equal | old
      · exact Or.inl equal
      · exact Or.inr (List.mem_cons_of_mem _ old)
    · simp only [List.map_cons] at member
      rcases List.mem_cons.mp member with equal | old
      · exact Or.inr (List.mem_cons.mpr (Or.inl equal))
      · rcases ih found old with equal | old
        · exact Or.inl equal
        · exact Or.inr (List.mem_cons_of_mem _ old)

theorem marked_tower_stat_upper_ENTIRE_add_unique
    {A : Type} (key : A) (value : MarkedTowerStatResultValue) (scale : Int) (table : MarkedTowerStatTable A)
    (unique : (table.map Prod.fst).Nodup) : ((markedTowerStatTableAdd key value scale table).map Prod.fst).Nodup := by
  induction table with
  | nil => exact List.nodup_cons.mpr ⟨by simp,List.nodup_nil⟩
  | cons entry entries ih =>
    have valid := List.nodup_cons.mp unique
    by_cases same : entry.1=key
    · simpa only [markedTowerStatTableAdd,ite_eq_left same,List.map_cons,same,ite_true] using unique
    · simp only [markedTowerStatTableAdd,ite_eq_right same,List.map_cons]
      apply List.nodup_cons.mpr
      refine ⟨?_,ih valid.2⟩
      intro member
      rcases marked_tower_stat_upper_ENTIRE_add_support key value scale entries entry.1 member with equal | old
      · exact same equal
      · exact valid.1 old

theorem marked_tower_stat_mapped_ENTIRE_bits_unique
    (color : LevelSlotRootColor) (key : MarkedTowerStatLevelKey) (value : MarkedTowerStatResultValue) (bits : List Nat)
    (prior : MarkedTowerStatTable MarkedTowerStatMappedKey) (unique : (prior.map Prod.fst).Nodup) :
    ((markedTowerStatMappedBits color key value bits prior).map Prod.fst).Nodup := by
  induction bits generalizing prior with
  | nil => exact unique
  | cons bit bits ih => exact ih _ (marked_tower_stat_upper_ENTIRE_add_unique _ _ _ _ unique)

theorem marked_tower_stat_mapped_ENTIRE_rows_unique
    (color : LevelSlotRootColor) (sub : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (prior : MarkedTowerStatTable MarkedTowerStatMappedKey) (unique : (prior.map Prod.fst).Nodup) :
    ((markedTowerStatMappedRows color sub prior).map Prod.fst).Nodup := by
  induction sub generalizing prior with
  | nil => exact unique
  | cons entry entries ih => exact ih _ (marked_tower_stat_mapped_ENTIRE_bits_unique _ _ _ _ _ unique)

noncomputable def markedTowerStatTableGet {A : Type} (wanted : A) (table : MarkedTowerStatTable A) : MarkedTowerStatResultValue :=
  (markedTowerSourceMemoFind wanted table).getD (0,0,0)

theorem marked_tower_stat_upper_ENTIRE_absent_observation
    {A : Type} (table : MarkedTowerStatTable A) (wanted : A) (absent : wanted∉table.map Prod.fst) (slot : MarkedTowerStatResultSlot) :
    markedTowerStatTableObservation slot table (fun key => if key=wanted then 1 else 0)=0 := by
  unfold markedTowerStatTableObservation
  have zero : table.map (fun entry => markedTowerStatResultComponent slot entry.2*(if entry.1=wanted then 1 else 0))=table.map (fun _ => (0 : Int)) := by
    apply List.map_congr_left
    intro entry member
    have different : entry.1≠wanted := fun same => absent (same ▸ List.mem_map.mpr ⟨entry,member,rfl⟩)
    rw [ite_eq_right different,Int.mul_zero]
  rw [zero,sum_map_zero_integer]

theorem marked_tower_stat_upper_ENTIRE_get_observation
    {A : Type} (table : MarkedTowerStatTable A) (unique : (table.map Prod.fst).Nodup) (wanted : A) (slot : MarkedTowerStatResultSlot) :
    markedTowerStatResultComponent slot (markedTowerStatTableGet wanted table)=
      markedTowerStatTableObservation slot table (fun key => if key=wanted then 1 else 0) := by
  induction table with
  | nil => cases slot with | none => rfl | some shot => cases shot <;> rfl
  | cons entry entries ih =>
    have valid := List.nodup_cons.mp unique
    by_cases same : entry.1=wanted
    · have absent : wanted∉entries.map Prod.fst := by rw [←same];exact valid.1
      change markedTowerStatResultComponent slot ((markedTowerSourceMemoFind wanted (entry::entries)).getD (0,0,0))=
        markedTowerStatResultComponent slot entry.2*(if entry.1=wanted then 1 else 0)+
        markedTowerStatTableObservation slot entries (fun key => if key=wanted then 1 else 0)
      rw [markedTowerSourceMemoFind,ite_eq_left same,ite_eq_left same,Int.mul_one,
        marked_tower_stat_upper_ENTIRE_absent_observation entries wanted absent slot,Int.add_zero]
      rfl
    · change markedTowerStatResultComponent slot ((markedTowerSourceMemoFind wanted (entry::entries)).getD (0,0,0))=
        markedTowerStatResultComponent slot entry.2*(if entry.1=wanted then 1 else 0)+
        markedTowerStatTableObservation slot entries (fun key => if key=wanted then 1 else 0)
      rw [markedTowerSourceMemoFind,ite_eq_right same,ite_eq_right same,Int.mul_zero,Int.zero_add]
      exact ih valid.2

theorem marked_tower_stat_mapped_ENTIRE_original_physical_getter
    {V : Type} {h : V} (vertices : FiniteListing V) (marks children : V → Prop) (ret : Option V)
    (color : LevelSlotRootColor) (wanted : MarkedTowerStatMappedKey) (slot : MarkedTowerStatResultSlot) :
    let table := markedTowerStatMappedRun color (markedTowerStatLevelFromFullRows
      (markedTowerRefinedOriginalKeyStock (h:=h) vertices marks children ret) [])
    markedTowerStatResultComponent slot (markedTowerStatTableGet wanted table)=
      ((markedTowerLevelPhysicalMappedChoiceListing vertices h marks children ret).elements.map (fun choice =>
        markedTowerStatProfileComponent slot (markedTowerRefinedPhysicalMappedProjection vertices h marks children ret color choice).2.2*
          (if markedTowerStatMappedCompress (markedTowerRefinedPhysicalMappedProjection vertices h marks children ret color choice)=wanted then 1 else 0))).sum := by
  let table := markedTowerStatMappedRun color (markedTowerStatLevelFromFullRows
    (markedTowerRefinedOriginalKeyStock (h:=h) vertices marks children ret) [])
  have unique : (table.map Prod.fst).Nodup := marked_tower_stat_mapped_ENTIRE_rows_unique _ _ [] List.nodup_nil
  refine (marked_tower_stat_upper_ENTIRE_get_observation table unique wanted slot).trans ?_
  have census := marked_tower_stat_mapped_ENTIRE_original_physical_census (h:=h) vertices marks children ret color slot
    (fun key => if key=wanted then 1 else 0)
  refine Eq.trans ?_ (census.trans ?_)
  · unfold markedTowerStatTableObservation
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry _
    by_cases same : entry.1=wanted <;> simp only [same,ite_true,ite_false]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro choice _
    unfold markedTowerStatMappedObserve
    by_cases same : markedTowerStatMappedCompress (markedTowerRefinedPhysicalMappedProjection vertices h marks children ret color choice)=wanted <;>
      simp only [same,ite_true,ite_false]

theorem marked_tower_stat_mapped_ENTIRE_original_physical_cardinality
    {V : Type} {h : V} (vertices : FiniteListing V) (marks children : V → Prop) (ret : Option V)
    (color : LevelSlotRootColor) (wanted : MarkedTowerStatMappedKey) :
    let table := markedTowerStatMappedRun color (markedTowerStatLevelFromFullRows
      (markedTowerRefinedOriginalKeyStock (h:=h) vertices marks children ret) [])
    (markedTowerStatTableGet wanted table).1=
      (finiteCardinality ⟨subtypeListing (markedTowerLevelPhysicalMappedChoiceListing vertices h marks children ret)
        (fun choice => markedTowerStatMappedCompress (markedTowerRefinedPhysicalMappedProjection vertices h marks children ret color choice)=wanted)⟩ : Int) := by
  have count := marked_tower_stat_mapped_ENTIRE_original_physical_getter (h:=h) vertices marks children ret color wanted none
  simp only [markedTowerStatProfileComponent,Int.one_mul] at count
  refine count.trans ?_
  have filtered := weighted_subtype_sum_integer (markedTowerLevelPhysicalMappedChoiceListing vertices h marks children ret)
    (fun choice => markedTowerStatMappedCompress (markedTowerRefinedPhysicalMappedProjection vertices h marks children ret color choice)=wanted) (fun _ => (1 : Int))
  exact filtered.symm.trans (finite_listing_ones_integer _)

def markedTowerStatMappedProductKey (first second : MarkedTowerStatMappedKey) : MarkedTowerStatMappedKey :=
  ((first.1++second.1).mergeSort markedTowerStatChildLE,first.2.1+second.2.1,first.2.2.1+second.2.2.1,first.2.2.2+second.2.2.2)

noncomputable def markedTowerStatMappedProductRight (left : MarkedTowerStatMappedKey×MarkedTowerStatResultValue) :
    MarkedTowerStatTable MarkedTowerStatMappedKey → MarkedTowerStatTable MarkedTowerStatMappedKey → MarkedTowerStatTable MarkedTowerStatMappedKey
  | [],prior => prior
  | right::rights,prior => markedTowerStatMappedProductRight left rights
      (markedTowerStatTableAdd (markedTowerStatMappedProductKey left.1 right.1) (markedTowerStatUpperMul left.2 right.2) 1 prior)

noncomputable def markedTowerStatMappedProductLeft (right : MarkedTowerStatTable MarkedTowerStatMappedKey) :
    MarkedTowerStatTable MarkedTowerStatMappedKey → MarkedTowerStatTable MarkedTowerStatMappedKey → MarkedTowerStatTable MarkedTowerStatMappedKey
  | [],prior => prior
  | left::lefts,prior => markedTowerStatMappedProductLeft right lefts (markedTowerStatMappedProductRight left right prior)

noncomputable def markedTowerStatMappedProductStep (left right : MarkedTowerStatTable MarkedTowerStatMappedKey) : MarkedTowerStatTable MarkedTowerStatMappedKey :=
  markedTowerStatMappedProductLeft right left []

noncomputable def markedTowerStatMappedProductRun (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey)) : MarkedTowerStatTable MarkedTowerStatMappedKey :=
  slots.foldl markedTowerStatMappedProductStep [(([],0,0,0),(1,0,0))]

theorem marked_tower_stat_product_ENTIRE_literal_key (first second : MarkedTowerRefinedMappedSlotKey) :
    markedTowerStatMappedProductKey (markedTowerStatMappedCompress first) (markedTowerStatMappedCompress second)=
      markedTowerStatMappedCompress (markedTowerRefinedSlotProductKey first second) := by
  have children := marked_tower_stat_upper_ENTIRE_child_sort_literal (first.1++second.1)
  have sorted := List.mergeSort_perm (first.2.2++second.2.2) markedTowerLevelRawChildLE
  have falseCount := (marked_tower_stat_profile_ENTIRE_shot_count_permutation sorted false).trans
    (marked_tower_stat_upper_ENTIRE_shot_count_append _ _ false)
  have trueCount := (marked_tower_stat_profile_ENTIRE_shot_count_permutation sorted true).trans
    (marked_tower_stat_upper_ENTIRE_shot_count_append _ _ true)
  unfold markedTowerStatMappedProductKey markedTowerStatMappedCompress markedTowerRefinedSlotProductKey
  dsimp only
  rw [←List.map_append,←children,falseCount,trueCount]

theorem marked_tower_stat_product_ENTIRE_original_word_moment (first second : List (Nat×Bool)) :
    markedTowerStatUpperMul (markedTowerStatWordMoment first) (markedTowerStatWordMoment second)=
      markedTowerStatWordMoment ((first++second).mergeSort markedTowerLevelRawChildLE) := by
  have sorted := List.mergeSort_perm (first++second) markedTowerLevelRawChildLE
  have falsePower := (marked_tower_stat_profile_ENTIRE_component_permutation sorted (some false)).trans
    (marked_tower_stat_upper_ENTIRE_pointed_append _ _ false)
  have truePower := (marked_tower_stat_profile_ENTIRE_component_permutation sorted (some true)).trans
    (marked_tower_stat_upper_ENTIRE_pointed_append _ _ true)
  simp only [markedTowerStatUpperMul,markedTowerStatWordMoment,Int.mul_one,Int.one_mul,falsePower,truePower]

theorem marked_tower_stat_product_ENTIRE_right_observation
    (left : MarkedTowerStatMappedKey×MarkedTowerStatResultValue) (right : MarkedTowerStatTable MarkedTowerStatMappedKey)
    (prior : MarkedTowerStatTable MarkedTowerStatMappedKey) (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatMappedKey → Int) :
    markedTowerStatTableObservation slot (markedTowerStatMappedProductRight left right prior) observe=
      markedTowerStatTableObservation slot prior observe+
      (right.map (fun entry => markedTowerStatResultComponent slot (markedTowerStatUpperMul left.2 entry.2)*
        observe (markedTowerStatMappedProductKey left.1 entry.1))).sum := by
  induction right generalizing prior with
  | nil => simp [markedTowerStatMappedProductRight]
  | cons entry entries ih =>
    rw [markedTowerStatMappedProductRight,ih,marked_tower_stat_upper_ENTIRE_add_observation]
    simp only [Int.one_mul,List.map_cons,List.sum_cons,Int.add_assoc]

theorem marked_tower_stat_product_ENTIRE_left_observation
    (right left : MarkedTowerStatTable MarkedTowerStatMappedKey) (prior : MarkedTowerStatTable MarkedTowerStatMappedKey)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatMappedKey → Int) :
    markedTowerStatTableObservation slot (markedTowerStatMappedProductLeft right left prior) observe=
      markedTowerStatTableObservation slot prior observe+
      (left.map (fun first => (right.map (fun second => markedTowerStatResultComponent slot (markedTowerStatUpperMul first.2 second.2)*
        observe (markedTowerStatMappedProductKey first.1 second.1))).sum)).sum := by
  induction left generalizing prior with
  | nil => simp [markedTowerStatMappedProductLeft]
  | cons entry entries ih =>
    rw [markedTowerStatMappedProductLeft,ih,marked_tower_stat_product_ENTIRE_right_observation]
    simp only [List.map_cons,List.sum_cons,Int.add_assoc]

theorem marked_tower_stat_product_ENTIRE_right_linear
    {A : Type} (left : MarkedTowerStatResultValue) (right : MarkedTowerStatTable A)
    (slot : MarkedTowerStatResultSlot) (observe : A → Int) :
    (right.map (fun entry => markedTowerStatResultComponent slot (markedTowerStatUpperMul left entry.2)*observe entry.1)).sum=
      markedTowerStatResultComponent slot left*markedTowerStatTableObservation none right observe+
      match slot with
      | none => 0
      | some shot => left.1*markedTowerStatTableObservation (some shot) right observe := by
  cases slot with
  | none =>
    simp only [markedTowerStatResultComponent,markedTowerStatUpperMul,Int.add_zero,markedTowerStatTableObservation]
    rw [←sum_map_mul_left_integer]
    simp only [Int.mul_assoc]
  | some shot =>
    cases shot <;>
      simp only [markedTowerStatResultComponent,markedTowerStatUpperMul,Bool.false_eq_true,ite_false,ite_true,Int.add_mul,Int.mul_assoc,markedTowerStatTableObservation] <;>
      rw [sum_map_add_integer,←sum_map_mul_left_integer,←sum_map_mul_left_integer]

theorem marked_tower_stat_product_ENTIRE_step_linear
    (left right : MarkedTowerStatTable MarkedTowerStatMappedKey) (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatMappedKey → Int) :
    markedTowerStatTableObservation slot (markedTowerStatMappedProductStep left right) observe=
      markedTowerStatTableObservation slot left (fun first => markedTowerStatTableObservation none right
        (fun second => observe (markedTowerStatMappedProductKey first second)))+
      match slot with
      | none => 0
      | some shot => markedTowerStatTableObservation none left (fun first => markedTowerStatTableObservation (some shot) right
          (fun second => observe (markedTowerStatMappedProductKey first second))) := by
  rw [markedTowerStatMappedProductStep,marked_tower_stat_product_ENTIRE_left_observation]
  change 0+_= _
  rw [Int.zero_add]
  have rows := congrArg List.sum (List.map_congr_left (fun first (_ : first∈left) =>
    marked_tower_stat_product_ENTIRE_right_linear first.2 right slot (fun second => observe (markedTowerStatMappedProductKey first.1 second))))
  rw [rows]
  cases slot with
  | none => simp only [Int.add_zero];rfl
  | some shot => exact sum_map_add_integer _ _ _

/-- Complete physical-word transport through the actual ordered
slot convolution, including signed collisions and all pointed moments. -/
theorem marked_tower_stat_product_ENTIRE_full_profile_transport
    (left right : MarkedTowerStatTable MarkedTowerStatMappedKey)
    (oldLeft oldRight : FiniteWeightedTable MarkedTowerRefinedMappedSlotKey)
    (leftInput : ∀ slot observe,markedTowerStatTableObservation slot left observe=weightedTableObservation oldLeft (markedTowerStatMappedObserve slot observe))
    (rightInput : ∀ slot observe,markedTowerStatTableObservation slot right observe=weightedTableObservation oldRight (markedTowerStatMappedObserve slot observe))
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatMappedKey → Int) :
    markedTowerStatTableObservation slot (markedTowerStatMappedProductStep left right) observe=
      weightedTableObservation (markedTowerRefinedSlotProductStep oldLeft oldRight) (markedTowerStatMappedObserve slot observe) := by
  rw [marked_tower_stat_product_ENTIRE_step_linear,marked_tower_refined_slot_product_step_ENTIRE_observation]
  cases slot with
  | none =>
    simp only [Int.add_zero,rightInput,leftInput,markedTowerStatMappedObserve,markedTowerStatProfileComponent,Int.one_mul]
    apply weighted_table_observation_congr
    intro first
    simp only [markedTowerStatMappedObserve,markedTowerStatProfileComponent,Int.one_mul]
    apply weighted_table_observation_congr
    intro second
    simp only [markedTowerStatMappedObserve,markedTowerStatProfileComponent,Int.one_mul]
    rw [marked_tower_stat_product_ENTIRE_literal_key]
  | some shot =>
    simp only [rightInput,leftInput]
    unfold weightedTableObservation markedTowerStatMappedObserve
    rw [←sum_map_add_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro first _
    dsimp only
    rw [←Int.mul_add]
    apply congrArg (fun x => first.2*x)
    change markedTowerStatProfileComponent (some shot) first.1.2.2*_
      +1*_= _
    rw [Int.one_mul,←sum_map_mul_left_integer,←sum_map_add_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro second _
    have moment : markedTowerStatProfileComponent (some shot) (markedTowerRefinedSlotProductKey first.1 second.1).2.2=
        markedTowerStatProfileComponent (some shot) first.1.2.2+markedTowerStatProfileComponent (some shot) second.1.2.2 :=
      (marked_tower_stat_profile_ENTIRE_component_permutation (List.mergeSort_perm _ markedTowerLevelRawChildLE) (some shot)).trans
        (marked_tower_stat_upper_ENTIRE_pointed_append _ _ shot)
    rw [marked_tower_stat_product_ENTIRE_literal_key,moment]
    simp only [markedTowerStatProfileComponent,Int.one_mul,Int.add_mul,Int.mul_add,Int.mul_left_comm]

theorem marked_tower_stat_product_ENTIRE_fold_full_profile_transport
    (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey × FiniteWeightedTable MarkedTowerRefinedMappedSlotKey))
    (inputs : ∀ pair∈slots,∀ slot observe,markedTowerStatTableObservation slot pair.1 observe=
      weightedTableObservation pair.2 (markedTowerStatMappedObserve slot observe))
    (prior : MarkedTowerStatTable MarkedTowerStatMappedKey) (oldPrior : FiniteWeightedTable MarkedTowerRefinedMappedSlotKey)
    (seed : ∀ slot observe,markedTowerStatTableObservation slot prior observe=
      weightedTableObservation oldPrior (markedTowerStatMappedObserve slot observe))
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatMappedKey → Int) :
    markedTowerStatTableObservation slot ((slots.map Prod.fst).foldl markedTowerStatMappedProductStep prior) observe=
      weightedTableObservation (markedTowerRefinedSlotProductRun oldPrior (slots.map Prod.snd))
        (markedTowerStatMappedObserve slot observe) := by
  induction slots generalizing prior oldPrior with
  | nil => exact seed slot observe
  | cons pair rest ih =>
    exact ih (fun p hp => inputs p (List.mem_cons_of_mem _ hp))
      (markedTowerStatMappedProductStep prior pair.1) (markedTowerRefinedSlotProductStep oldPrior pair.2)
      (marked_tower_stat_product_ENTIRE_full_profile_transport prior pair.1 oldPrior pair.2 seed (inputs pair (List.mem_cons_self ..)))

theorem marked_tower_stat_product_ENTIRE_run_full_profile_transport
    (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey × FiniteWeightedTable MarkedTowerRefinedMappedSlotKey))
    (inputs : ∀ pair∈slots,∀ slot observe,markedTowerStatTableObservation slot pair.1 observe=
      weightedTableObservation pair.2 (markedTowerStatMappedObserve slot observe))
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatMappedKey → Int) :
    markedTowerStatTableObservation slot (markedTowerStatMappedProductRun (slots.map Prod.fst)) observe=
      weightedTableObservation (markedTowerRefinedSlotProductRun [(([],0,[]),1)] (slots.map Prod.snd))
        (markedTowerStatMappedObserve slot observe) := by
  apply marked_tower_stat_product_ENTIRE_fold_full_profile_transport slots inputs
  intro component obs
  cases component with
  | none => simp [markedTowerStatTableObservation,markedTowerStatResultComponent,weightedTableObservation,markedTowerStatMappedObserve,markedTowerStatProfileComponent,markedTowerStatMappedCompress,markedTowerStatProfileShotCount]
  | some shot => cases shot <;> simp [markedTowerStatTableObservation,markedTowerStatResultComponent,weightedTableObservation,markedTowerStatMappedObserve,markedTowerStatProfileComponent,markedTowerStatMappedCompress]

theorem marked_tower_stat_raw_FF_ENTIRE_normalized_graph_observation
    (c physical allowed : Nat) (present : Bool) (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatSolveKey → Int) :
    ((markedTowerStatRawFFGraphListing c (physical+bitValue present) allowed present).elements.map (fun graph =>
      markedTowerStatRawFFGraphComponent graph slot*observe (markedTowerStatRawFFGraphKey graph))).sum=
    ((markedTowerStatSolveGraphListing c physical allowed present).elements.map (fun graph =>
      markedTowerStatSolveGraphComponent graph slot*observe (markedTowerStatSolveGraphKey graph))).sum := by
  cases present <;> rfl

theorem marked_tower_modes_ENTIRE_stat_native_original_graph_observation
    (c ff allowed : Nat) (present : Bool) (table : MarkedTowerStatSolveTable)
    (valid : bitValue present≤ff) (native : MarkedTowerStatFFDPNative (c,ff,allowed,present) table)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatSolveKey → Int) :
    markedTowerStatTableObservation slot table observe=
      ((markedTowerStatRawFFGraphListing c ff allowed present).elements.map (fun graph =>
        markedTowerStatRawFFGraphComponent graph slot*observe (markedTowerStatRawFFGraphKey graph))).sum := by
  have count : ff-bitValue present+bitValue present=ff := by omega
  have typed : MarkedTowerStatFFDPNative (c,(ff-bitValue present)+bitValue present,allowed,present) table := by rw [count];exact native
  have original := marked_tower_stat_FF_ENTIRE_DP_native_census c (ff-bitValue present) allowed present table typed
  have census := marked_tower_stat_raw_FF_ENTIRE_normalized_graph_observation c (ff-bitValue present) allowed present slot observe
  rw [count] at census
  exact (original.2 (markedTowerStatTreeCold (markedTowerStatHelperCold markedTowerRefinedSourceLiteralGlobalCold)) slot observe).trans
    ((marked_tower_stat_solve_ENTIRE_engine_original_graph_population c (ff-bitValue present) allowed present
      (markedTowerStatTreeCold (markedTowerStatHelperCold markedTowerRefinedSourceLiteralGlobalCold)) slot observe).trans census.symm)

theorem marked_tower_modes_ENTIRE_zero_original_graph_observation
    (ff : Nat) (present : Bool) (stock : MarkedTowerStatTreeContext)
    (run : MarkedTowerStatSolveTable×MarkedTowerStatTreeContext)
    (execution : markedTowerStatRawC0Cached ff present stock=.ok run)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatSolveKey → Int) :
    markedTowerStatTableObservation slot run.1 observe=
      ((markedTowerStatRawFFGraphListing 0 ff 0 present).elements.map (fun graph =>
        markedTowerStatRawFFGraphComponent graph slot*observe (markedTowerStatRawFFGraphKey graph))).sum := by
  have valid : bitValue present≤ff := by
    by_cases valid : bitValue present≤ff
    · exact valid
    · rw [marked_tower_stat_raw_FF_ENTIRE_c0_cached_invalid ff present stock valid] at execution
      cases execution
  have count : ff-bitValue present+bitValue present=ff := by omega
  have normalized := marked_tower_stat_raw_FF_ENTIRE_c0_cached_normalized (ff-bitValue present) present stock
  rw [count] at normalized
  have same := (Except.ok.inj (normalized.symm.trans execution)).symm
  rw [same]
  have old := marked_tower_stat_solve_ENTIRE_source_zero_actual_cache (ff-bitValue present) present stock
  have census := marked_tower_stat_raw_FF_ENTIRE_normalized_graph_observation 0 (ff-bitValue present) 0 present slot observe
  rw [count] at census
  exact (marked_tower_stat_solve_ENTIRE_source_original_graph_population 0 (ff-bitValue present) 0 present stock _ old slot observe).trans census.symm

/-- Arbitrary consumers of the actual unified statistical SOLVE table,
including its separate zero LRU, have the original graph census. -/
theorem marked_tower_modes_ENTIRE_stat_source_original_graph_observation
    {K V : Type} (c ff allowed : Nat) (present : Bool) (cache : MarkedTowerModesContext K V)
    (run : MarkedTowerModesDPValue V×MarkedTowerModesContext K V)
    (execution : markedTowerModesSource false true c ff allowed present cache=.ok run) :
    ∃ table,run.1=.inr (.dp table) ∧ ∀ slot observe,markedTowerStatTableObservation slot table observe=
      ((markedTowerStatRawFFGraphListing c ff allowed present).elements.map (fun graph =>
        markedTowerStatRawFFGraphComponent graph slot*observe (markedTowerStatRawFFGraphKey graph))).sum := by
  by_cases zero : c=0
  · subst c
    by_cases mask : allowed=0
    · subst allowed
      dsimp only [markedTowerModesSource] at execution
      simp only [ite_true] at execution
      split at execution
      next payload failed => cases execution
      next tree successful =>
        have same := Except.ok.inj execution
        rw [←same]
        exact ⟨tree.1,rfl,marked_tower_modes_ENTIRE_zero_original_graph_observation ff present cache.stock tree successful⟩
    · simp only [markedTowerModesSource,ite_true,ite_eq_right mask] at execution
      cases execution
  · have actual : markedTowerModesDPCached .stat c ff allowed present cache=.ok run := by
      simpa only [markedTowerModesSource,ite_eq_right zero] using execution
    have native := marked_tower_modes_ENTIRE_DP_native .stat c ff allowed present cache run actual
    obtain ⟨table,same,proof⟩ := native.2
    exact ⟨table,same,marked_tower_modes_ENTIRE_stat_native_original_graph_observation c ff allowed present table native.1 proof⟩

def MarkedTowerStatLeafAccepted (required : Nat) (present : Bool) (key : MarkedTowerStatSolveKey) : Prop :=
  key.2.1 &&& required=required ∧ (present=true ∨ key.2.2.1=0 ∧ key.2.2.2.1=0)

def markedTowerStatLeafKey (present : Bool) (assembly : MarkedTowerStatSolveKey) (slots : MarkedTowerStatMappedKey) : MarkedTowerStatLevelKey :=
  (assembly.1,if present then assembly.2.2.2.1 else 0,slots.1,slots.2.1,
    slots.2.2.1+assembly.2.2.2.2.1,slots.2.2.2+assembly.2.2.2.2.2)

/-- Assembly is the outer loop and the slot product the inner loop;
the multiplied statistics retain the source's slot/assembly order. -/
noncomputable def markedTowerStatLeafSlots (present : Bool) (assembly : MarkedTowerStatSolveKey×MarkedTowerStatResultValue) (scale : Int) :
    MarkedTowerStatTable MarkedTowerStatMappedKey → MarkedTowerStatTable MarkedTowerStatLevelKey → MarkedTowerStatTable MarkedTowerStatLevelKey
  | [],prior => prior
  | entry::entries,prior => markedTowerStatLeafSlots present assembly scale entries
      (markedTowerStatTableAdd (markedTowerStatLeafKey present assembly.1 entry.1) (markedTowerStatUpperMul entry.2 assembly.2) scale prior)

noncomputable def markedTowerStatLeafRows (required : Nat) (present : Bool) (slots : MarkedTowerStatTable MarkedTowerStatMappedKey) (scale : Int) :
    MarkedTowerStatSolveTable → MarkedTowerStatTable MarkedTowerStatLevelKey → MarkedTowerStatTable MarkedTowerStatLevelKey
  | [],prior => prior
  | entry::entries,prior => markedTowerStatLeafRows required present slots scale entries
      (if MarkedTowerStatLeafAccepted required present entry.1 then markedTowerStatLeafSlots present entry scale slots prior else prior)

def markedTowerStatLeafContribution (present : Bool) (slots : MarkedTowerStatTable MarkedTowerStatMappedKey)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatLevelKey → Int) (assembly : MarkedTowerStatSolveKey×MarkedTowerStatResultValue) : Int :=
  (slots.map (fun entry => markedTowerStatResultComponent slot (markedTowerStatUpperMul entry.2 assembly.2)*
    observe (markedTowerStatLeafKey present assembly.1 entry.1))).sum

theorem marked_tower_stat_leaf_ENTIRE_slots_observation
    (present : Bool) (assembly : MarkedTowerStatSolveKey×MarkedTowerStatResultValue) (scale : Int)
    (slots : MarkedTowerStatTable MarkedTowerStatMappedKey) (prior : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatLevelKey → Int) :
    markedTowerStatTableObservation slot (markedTowerStatLeafSlots present assembly scale slots prior) observe=
      markedTowerStatTableObservation slot prior observe+scale*markedTowerStatLeafContribution present slots slot observe assembly := by
  induction slots generalizing prior with
  | nil => simp [markedTowerStatLeafSlots,markedTowerStatLeafContribution]
  | cons entry entries ih =>
    rw [markedTowerStatLeafSlots,ih,marked_tower_stat_upper_ENTIRE_add_observation]
    simp only [markedTowerStatLeafContribution,List.map_cons,List.sum_cons,Int.mul_add,Int.mul_assoc,Int.add_assoc]

theorem marked_tower_stat_leaf_ENTIRE_rows_observation
    (required : Nat) (present : Bool) (slots : MarkedTowerStatTable MarkedTowerStatMappedKey) (scale : Int)
    (assembly : MarkedTowerStatSolveTable) (prior : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatLevelKey → Int) :
    markedTowerStatTableObservation slot (markedTowerStatLeafRows required present slots scale assembly prior) observe=
      markedTowerStatTableObservation slot prior observe+scale*(assembly.map (fun entry =>
        if MarkedTowerStatLeafAccepted required present entry.1 then markedTowerStatLeafContribution present slots slot observe entry else 0)).sum := by
  induction assembly generalizing prior with
  | nil => simp [markedTowerStatLeafRows]
  | cons entry entries ih =>
    by_cases accepted : MarkedTowerStatLeafAccepted required present entry.1
    · rw [markedTowerStatLeafRows,ite_eq_left accepted,ih,marked_tower_stat_leaf_ENTIRE_slots_observation]
      simp only [List.map_cons,List.sum_cons,accepted,ite_true,Int.mul_add,Int.add_assoc]
    · rw [markedTowerStatLeafRows,ite_eq_right accepted,ih]
      simp only [List.map_cons,List.sum_cons,accepted,ite_false,Int.zero_add]

theorem marked_tower_stat_upper_ENTIRE_mul_comm (first second : MarkedTowerStatResultValue) :
    markedTowerStatUpperMul first second=markedTowerStatUpperMul second first := by
  simp only [markedTowerStatUpperMul,Int.mul_comm,Int.add_comm]

theorem marked_tower_stat_leaf_ENTIRE_contribution_linear
    (present : Bool) (slots : MarkedTowerStatTable MarkedTowerStatMappedKey) (slot : MarkedTowerStatResultSlot)
    (observe : MarkedTowerStatLevelKey → Int) (assembly : MarkedTowerStatSolveKey×MarkedTowerStatResultValue) :
    markedTowerStatLeafContribution present slots slot observe assembly=
      markedTowerStatResultComponent none assembly.2*markedTowerStatTableObservation slot slots (fun key => observe (markedTowerStatLeafKey present assembly.1 key))+
      match slot with
      | none => 0
      | some shot => markedTowerStatResultComponent (some shot) assembly.2*markedTowerStatTableObservation none slots
          (fun key => observe (markedTowerStatLeafKey present assembly.1 key)) := by
  have terms := congrArg List.sum (List.map_congr_left (fun entry (_ : entry∈slots) =>
    congrArg (fun value => markedTowerStatResultComponent slot value*observe (markedTowerStatLeafKey present assembly.1 entry.1))
      (marked_tower_stat_upper_ENTIRE_mul_comm entry.2 assembly.2)))
  unfold markedTowerStatLeafContribution
  rw [terms,marked_tower_stat_product_ENTIRE_right_linear assembly.2 slots slot (fun key => observe (markedTowerStatLeafKey present assembly.1 key))]
  cases slot with
  | none => rfl
  | some shot => exact Int.add_comm _ _

theorem marked_tower_stat_leaf_ENTIRE_rows_linear
    (required : Nat) (present : Bool) (slots : MarkedTowerStatTable MarkedTowerStatMappedKey) (scale : Int)
    (assembly : MarkedTowerStatSolveTable) (prior : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatLevelKey → Int) :
    markedTowerStatTableObservation slot (markedTowerStatLeafRows required present slots scale assembly prior) observe=
      markedTowerStatTableObservation slot prior observe+scale*(
        markedTowerStatTableObservation none assembly (fun key => if MarkedTowerStatLeafAccepted required present key then
          markedTowerStatTableObservation slot slots (fun s => observe (markedTowerStatLeafKey present key s)) else 0)+
        match slot with
        | none => 0
        | some shot => markedTowerStatTableObservation (some shot) assembly (fun key => if MarkedTowerStatLeafAccepted required present key then
            markedTowerStatTableObservation none slots (fun s => observe (markedTowerStatLeafKey present key s)) else 0)) := by
  rw [marked_tower_stat_leaf_ENTIRE_rows_observation]
  apply congrArg (fun value => markedTowerStatTableObservation slot prior observe+scale*value)
  cases slot with
  | none =>
    rw [Int.add_zero]
    unfold markedTowerStatTableObservation
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry _
    rw [marked_tower_stat_leaf_ENTIRE_contribution_linear]
    by_cases yes : MarkedTowerStatLeafAccepted required present entry.1 <;> simp only [yes,ite_true,ite_false,Int.add_zero,Int.mul_zero,markedTowerStatTableObservation]
  | some shot =>
    unfold markedTowerStatTableObservation
    rw [←sum_map_add_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry _
    rw [marked_tower_stat_leaf_ENTIRE_contribution_linear]
    by_cases yes : MarkedTowerStatLeafAccepted required present entry.1 <;> simp only [yes,ite_true,ite_false,Int.mul_zero,Int.add_zero,markedTowerStatTableObservation]

theorem marked_tower_stat_leaf_ENTIRE_literal_guard
    (required : Nat) (present : Bool) (key : MarkedTowerRefinedAssemblyRawKey) :
    MarkedTowerStatLeafAccepted required present (markedTowerStatRefinedSolveKey key) ↔
      markedTowerRefinedAssemblyRawAccepted required present key := by
  cases present <;> cases flag : key.2.2.2.1 <;>
    simp [MarkedTowerStatLeafAccepted,markedTowerStatRefinedSolveKey,markedTowerRefinedAssemblyRawAccepted,
      markedTowerLevelLiteralAssemblyGuard,flag,bitValue]

theorem marked_tower_stat_leaf_ENTIRE_literal_key
    (present : Bool) (key : MarkedTowerRefinedAssemblyRawKey) (slots : MarkedTowerRefinedMappedSlotKey) :
    markedTowerStatLeafKey present (markedTowerStatRefinedSolveKey key) (markedTowerStatMappedCompress slots)=
      markedTowerStatLevelCompress (markedTowerRefinedAssemblyParentKey present key slots) := by
  have sorted := List.mergeSort_perm (slots.2.2++key.2.2.2.2) markedTowerLevelRawChildLE
  have n0 := (marked_tower_stat_profile_ENTIRE_shot_count_permutation sorted false).trans
    (marked_tower_stat_upper_ENTIRE_shot_count_append _ _ false)
  have n1 := (marked_tower_stat_profile_ENTIRE_shot_count_permutation sorted true).trans
    (marked_tower_stat_upper_ENTIRE_shot_count_append _ _ true)
  cases present <;> simp only [markedTowerStatLeafKey,markedTowerStatRefinedSolveKey,markedTowerStatMappedCompress,
    markedTowerStatLevelCompress,markedTowerRefinedAssemblyParentKey,markedTowerRefinedFinishParentKey,Bool.false_eq_true,ite_false,ite_true,bitValue,n0,n1]

theorem marked_tower_stat_leaf_ENTIRE_full_word_moment
    (present : Bool) (key : MarkedTowerRefinedAssemblyRawKey)
    (slots : MarkedTowerStatTable MarkedTowerStatMappedKey) (oldSlots : FiniteWeightedTable MarkedTowerRefinedMappedSlotKey)
    (input : ∀ slot observe,markedTowerStatTableObservation slot slots observe=
      weightedTableObservation oldSlots (markedTowerStatMappedObserve slot observe))
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatLevelKey → Int) :
    markedTowerStatTableObservation slot slots (fun s => observe (markedTowerStatLeafKey present (markedTowerStatRefinedSolveKey key) s))+
      (match slot with
      | none => 0
      | some shot => markedTowerStatProfileComponent (some shot) key.2.2.2.2*
          markedTowerStatTableObservation none slots (fun s => observe (markedTowerStatLeafKey present (markedTowerStatRefinedSolveKey key) s)))=
      weightedTableObservation oldSlots (fun s => markedTowerStatLevelObserve slot observe (markedTowerRefinedAssemblyParentKey present key s)) := by
  cases slot with
  | none =>
    rw [Int.add_zero,input]
    apply weighted_table_observation_congr
    intro s
    simp only [markedTowerStatMappedObserve,markedTowerStatLevelObserve,markedTowerStatProfileComponent,Int.one_mul,
      marked_tower_stat_leaf_ENTIRE_literal_key]
  | some shot =>
    rw [input,input]
    unfold weightedTableObservation markedTowerStatMappedObserve
    dsimp only
    rw [←sum_map_mul_left_integer,←sum_map_add_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry _
    have moment : markedTowerStatProfileComponent (some shot) (markedTowerRefinedAssemblyParentKey present key entry.1).2.2.2.2=
        markedTowerStatProfileComponent (some shot) entry.1.2.2+markedTowerStatProfileComponent (some shot) key.2.2.2.2 :=
      (marked_tower_stat_profile_ENTIRE_component_permutation (List.mergeSort_perm _ markedTowerLevelRawChildLE) (some shot)).trans
        (marked_tower_stat_upper_ENTIRE_pointed_append _ _ shot)
    unfold markedTowerStatLevelObserve
    rw [marked_tower_stat_leaf_ENTIRE_literal_key,moment]
    simp only [markedTowerStatProfileComponent,Int.one_mul,Int.mul_add,Int.add_mul,Int.mul_left_comm]

/-- Actual parent leaf: exactly one unified statistical assembly call,
with its returned current context; the unreachable payload alternatives
are totalized only after that call. No new cache is substituted. -/
noncomputable def markedTowerStatLeafSource {K V : Type}
    (c ff allowed required : Nat) (present : Bool) (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey))
    (scale : Int) (prior : MarkedTowerStatTable MarkedTowerStatLevelKey) (cache : MarkedTowerModesContext K V) :
    Except MarkedTowerStatRawFFError (MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerModesContext K V) :=
  let product := markedTowerStatMappedProductRun slots
  match markedTowerModesSource false true c ff allowed present cache with
  | .error payload => .error payload
  | .ok run =>
    let table := match run.1 with
      | .inr (.dp table) => table
      | _ => []
    .ok (markedTowerStatLeafRows required present product scale table prior,run.2)

theorem marked_tower_stat_leaf_ENTIRE_source_error
    {K V : Type} (c ff allowed required : Nat) (present : Bool)
    (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey)) (scale : Int)
    (prior : MarkedTowerStatTable MarkedTowerStatLevelKey) (cache : MarkedTowerModesContext K V) (payload : MarkedTowerStatRawFFError) :
    markedTowerStatLeafSource c ff allowed required present slots scale prior cache=.error payload ↔
      markedTowerModesSource false true c ff allowed present cache=.error payload := by
  cases source : markedTowerModesSource false true c ff allowed present cache with
  | error error => simp [markedTowerStatLeafSource,source]
  | ok run => simp [markedTowerStatLeafSource,source]

/-- Retains the actual returned context and native table, including
all inherited helper effects and the source's zero-path bypass. -/
theorem marked_tower_stat_leaf_ENTIRE_source_schedule
    {K V : Type} (c ff allowed required : Nat) (present : Bool)
    (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey)) (scale : Int)
    (prior : MarkedTowerStatTable MarkedTowerStatLevelKey) (cache : MarkedTowerModesContext K V)
    (run : MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerModesContext K V)
    (execution : markedTowerStatLeafSource c ff allowed required present slots scale prior cache=.ok run) :
    ∃ table,markedTowerModesSource false true c ff allowed present cache=.ok (.inr (.dp table),run.2) ∧
      run.1=markedTowerStatLeafRows required present (markedTowerStatMappedProductRun slots) scale table prior ∧
      ∀ slot observe,markedTowerStatTableObservation slot table observe=
        ((markedTowerStatRawFFGraphListing c ff allowed present).elements.map (fun graph =>
          markedTowerStatRawFFGraphComponent graph slot*observe (markedTowerStatRawFFGraphKey graph))).sum := by
  dsimp only [markedTowerStatLeafSource] at execution
  split at execution
  next payload failed => cases execution
  next source successful =>
    obtain ⟨table,value,census⟩ := marked_tower_modes_ENTIRE_stat_source_original_graph_observation c ff allowed present cache source successful
    have state := Except.ok.inj execution
    have first : source=(.inr (.dp table),source.2) := Prod.ext value rfl
    rw [first] at successful state
    dsimp only at state
    exact ⟨table,by rw [←state];exact successful,by rw [←state],census⟩

theorem marked_tower_stat_leaf_ENTIRE_rows_original_assembly_graph
    (c ff allowed required : Nat) (present : Bool) (assembly : MarkedTowerStatSolveTable)
    (assemblyInput : ∀ slot observe,markedTowerStatTableObservation slot assembly observe=
      ((markedTowerStatRawFFGraphListing c ff allowed present).elements.map (fun graph =>
        markedTowerStatRawFFGraphComponent graph slot*observe (markedTowerStatRawFFGraphKey graph))).sum)
    (slots : MarkedTowerStatTable MarkedTowerStatMappedKey) (oldSlots : FiniteWeightedTable MarkedTowerRefinedMappedSlotKey)
    (input : ∀ slot observe,markedTowerStatTableObservation slot slots observe=
      weightedTableObservation oldSlots (markedTowerStatMappedObserve slot observe))
    (scale : Int) (prior : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatLevelKey → Int) :
    markedTowerStatTableObservation slot (markedTowerStatLeafRows required present slots scale assembly prior) observe=
      markedTowerStatTableObservation slot prior observe+scale*
        ((markedTowerStatRawFFGraphListing c ff allowed present).elements.map (fun graph =>
          if markedTowerRefinedAssemblyRawAccepted required present (markedTowerStatRawFFGraphRawKey graph) then
            weightedTableObservation oldSlots (fun s => markedTowerStatLevelObserve slot observe
              (markedTowerRefinedAssemblyParentKey present (markedTowerStatRawFFGraphRawKey graph) s)) else 0)).sum := by
  rw [marked_tower_stat_leaf_ENTIRE_rows_linear]
  apply congrArg (fun value => markedTowerStatTableObservation slot prior observe+scale*value)
  cases slot with
  | none =>
    rw [Int.add_zero,assemblyInput]
    apply congrArg List.sum
    apply List.map_congr_left
    intro graph _
    change 1*(if MarkedTowerStatLeafAccepted required present (markedTowerStatRefinedSolveKey (markedTowerStatRawFFGraphRawKey graph)) then _ else 0)=_
    rw [Int.one_mul,propext (marked_tower_stat_leaf_ENTIRE_literal_guard required present (markedTowerStatRawFFGraphRawKey graph))]
    by_cases yes : markedTowerRefinedAssemblyRawAccepted required present (markedTowerStatRawFFGraphRawKey graph)
    · simp only [yes,ite_true]
      simpa only [Int.add_zero,markedTowerStatRawFFGraphKey] using marked_tower_stat_leaf_ENTIRE_full_word_moment present (markedTowerStatRawFFGraphRawKey graph) slots oldSlots input none observe
    · simp only [yes,ite_false]
  | some shot =>
    dsimp only
    rw [assemblyInput,assemblyInput,←sum_map_add_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro graph _
    change 1*(if MarkedTowerStatLeafAccepted required present (markedTowerStatRefinedSolveKey (markedTowerStatRawFFGraphRawKey graph)) then _ else 0)+
      markedTowerStatProfileComponent (some shot) (markedTowerStatRawFFGraphRawKey graph).2.2.2.2*(if MarkedTowerStatLeafAccepted required present (markedTowerStatRefinedSolveKey (markedTowerStatRawFFGraphRawKey graph)) then _ else 0)=_
    rw [Int.one_mul,propext (marked_tower_stat_leaf_ENTIRE_literal_guard required present (markedTowerStatRawFFGraphRawKey graph))]
    by_cases yes : markedTowerRefinedAssemblyRawAccepted required present (markedTowerStatRawFFGraphRawKey graph)
    · simp only [yes,ite_true]
      exact marked_tower_stat_leaf_ENTIRE_full_word_moment present _ slots oldSlots input (some shot) observe
    · simp only [yes,ite_false,Int.mul_zero,Int.add_zero]

/-- End-to-end native leaf census: actual SOLVE/current stock, complete
ordered slot convolution, all original assembly graphs/escapes, both
literal parent guards, the actual label/permutation scale and ALL3
full-word observations. Recursive descriptor generation remains separate. -/
theorem marked_tower_stat_leaf_ENTIRE_source_original_graph_census
    {K V : Type} (c ff allowed required : Nat) (present : Bool)
    (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey×FiniteWeightedTable MarkedTowerRefinedMappedSlotKey))
    (inputs : ∀ pair∈slots,∀ slot observe,markedTowerStatTableObservation slot pair.1 observe=
      weightedTableObservation pair.2 (markedTowerStatMappedObserve slot observe))
    (scale : Int) (prior : MarkedTowerStatTable MarkedTowerStatLevelKey) (cache : MarkedTowerModesContext K V)
    (run : MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerModesContext K V)
    (execution : markedTowerStatLeafSource c ff allowed required present (slots.map Prod.fst) scale prior cache=.ok run)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatLevelKey → Int) :
    markedTowerStatTableObservation slot run.1 observe=
      markedTowerStatTableObservation slot prior observe+scale*
        ((markedTowerStatRawFFGraphListing c ff allowed present).elements.map (fun graph =>
          if markedTowerRefinedAssemblyRawAccepted required present (markedTowerStatRawFFGraphRawKey graph) then
            weightedTableObservation (markedTowerRefinedSlotProductRun [(([],0,[]),1)] (slots.map Prod.snd))
              (fun s => markedTowerStatLevelObserve slot observe
                (markedTowerRefinedAssemblyParentKey present (markedTowerStatRawFFGraphRawKey graph) s)) else 0)).sum := by
  obtain ⟨table,source,value,census⟩ := marked_tower_stat_leaf_ENTIRE_source_schedule c ff allowed required present _ scale prior cache run execution
  rw [value]
  exact marked_tower_stat_leaf_ENTIRE_rows_original_assembly_graph c ff allowed required present table census _ _
    (marked_tower_stat_product_ENTIRE_run_full_profile_transport slots inputs) scale prior slot observe

theorem marked_tower_stat_leaf_ENTIRE_slots_unique
    (present : Bool) (assembly : MarkedTowerStatSolveKey×MarkedTowerStatResultValue) (scale : Int)
    (slots : MarkedTowerStatTable MarkedTowerStatMappedKey) (prior : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (unique : (prior.map Prod.fst).Nodup) : ((markedTowerStatLeafSlots present assembly scale slots prior).map Prod.fst).Nodup := by
  induction slots generalizing prior with
  | nil => exact unique
  | cons entry entries ih =>
    exact ih _ (marked_tower_stat_upper_ENTIRE_add_unique _ _ _ prior unique)

theorem marked_tower_stat_leaf_ENTIRE_rows_unique
    (required : Nat) (present : Bool) (slots : MarkedTowerStatTable MarkedTowerStatMappedKey) (scale : Int)
    (assembly : MarkedTowerStatSolveTable) (prior : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (unique : (prior.map Prod.fst).Nodup) : ((markedTowerStatLeafRows required present slots scale assembly prior).map Prod.fst).Nodup := by
  induction assembly generalizing prior with
  | nil => exact unique
  | cons entry entries ih =>
    apply ih
    by_cases accepted : MarkedTowerStatLeafAccepted required present entry.1
    · rw [ite_eq_left accepted]
      exact marked_tower_stat_leaf_ENTIRE_slots_unique present entry scale slots prior unique
    · rw [ite_eq_right accepted]
      exact unique

theorem marked_tower_stat_leaf_ENTIRE_source_unique
    {K V : Type} (c ff allowed required : Nat) (present : Bool)
    (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey)) (scale : Int)
    (prior : MarkedTowerStatTable MarkedTowerStatLevelKey) (cache : MarkedTowerModesContext K V)
    (run : MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerModesContext K V)
    (execution : markedTowerStatLeafSource c ff allowed required present slots scale prior cache=.ok run)
    (unique : (prior.map Prod.fst).Nodup) : (run.1.map Prod.fst).Nodup := by
  obtain ⟨table,source,value,census⟩ := marked_tower_stat_leaf_ENTIRE_source_schedule c ff allowed required present slots scale prior cache run execution
  rw [value]
  exact marked_tower_stat_leaf_ENTIRE_rows_unique required present _ scale table prior unique

/-- ALL-key default-zero GET of the actual parent leaf, with native
key uniqueness derived from its writes. The whole independent physical
word remains in the counted population until the final consumer. -/
theorem marked_tower_stat_leaf_ENTIRE_source_original_graph_getter
    {K V : Type} (c ff allowed required : Nat) (present : Bool)
    (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey×FiniteWeightedTable MarkedTowerRefinedMappedSlotKey))
    (inputs : ∀ pair∈slots,∀ slot observe,markedTowerStatTableObservation slot pair.1 observe=
      weightedTableObservation pair.2 (markedTowerStatMappedObserve slot observe))
    (scale : Int) (prior : MarkedTowerStatTable MarkedTowerStatLevelKey) (cache : MarkedTowerModesContext K V)
    (run : MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerModesContext K V)
    (execution : markedTowerStatLeafSource c ff allowed required present (slots.map Prod.fst) scale prior cache=.ok run)
    (unique : (prior.map Prod.fst).Nodup) (wanted : MarkedTowerStatLevelKey) (slot : MarkedTowerStatResultSlot) :
    markedTowerStatResultComponent slot (markedTowerStatTableGet wanted run.1)=
      markedTowerStatResultComponent slot (markedTowerStatTableGet wanted prior)+scale*
        ((markedTowerStatRawFFGraphListing c ff allowed present).elements.map (fun graph =>
          if markedTowerRefinedAssemblyRawAccepted required present (markedTowerStatRawFFGraphRawKey graph) then
            weightedTableObservation (markedTowerRefinedSlotProductRun [(([],0,[]),1)] (slots.map Prod.snd))
              (fun s => markedTowerStatLevelObserve slot (fun key => if key=wanted then 1 else 0)
                (markedTowerRefinedAssemblyParentKey present (markedTowerStatRawFFGraphRawKey graph) s)) else 0)).sum := by
  rw [marked_tower_stat_upper_ENTIRE_get_observation run.1
    (marked_tower_stat_leaf_ENTIRE_source_unique c ff allowed required present _ scale prior cache run execution unique)]
  rw [marked_tower_stat_leaf_ENTIRE_source_original_graph_census c ff allowed required present slots inputs scale prior cache run execution]
  rw [marked_tower_stat_upper_ENTIRE_get_observation prior unique]
  congr 1
  apply congrArg (fun value : Int => scale*value)
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  by_cases accepted : markedTowerRefinedAssemblyRawAccepted required present (markedTowerStatRawFFGraphRawKey graph)
  · simp only [accepted,ite_true]
    apply weighted_table_observation_congr
    intro s
    unfold markedTowerStatLevelObserve
    by_cases same : markedTowerStatLevelCompress (markedTowerRefinedAssemblyParentKey present (markedTowerStatRawFFGraphRawKey graph) s)=wanted <;> simp only [same,ite_true,ite_false]
  · simp only [accepted,ite_false]

/-- Composes the actual mapped role/bit loops, ordered all-slot product
and real unified leaf. The child observation interface is the recursive
induction obligation, not a supplied grammar or parent count oracle. -/
theorem marked_tower_stat_leaf_ENTIRE_mapped_source_original_graph_census
    {K V : Type} (c ff allowed required : Nat) (present : Bool)
    (children : List (LevelSlotRootColor×MarkedTowerStatTable MarkedTowerStatLevelKey×FiniteWeightedTable MarkedTowerRefinedLevelRawKey))
    (inputs : ∀ child∈children,∀ slot observe,markedTowerStatTableObservation slot child.2.1 observe=
      weightedTableObservation child.2.2 (markedTowerStatLevelObserve slot observe))
    (scale : Int) (prior : MarkedTowerStatTable MarkedTowerStatLevelKey) (cache : MarkedTowerModesContext K V)
    (run : MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerModesContext K V)
    (execution : markedTowerStatLeafSource c ff allowed required present
      (children.map (fun child => markedTowerStatMappedRun child.1 child.2.1)) scale prior cache=.ok run)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatLevelKey → Int) :
    markedTowerStatTableObservation slot run.1 observe=
      markedTowerStatTableObservation slot prior observe+scale*
        ((markedTowerStatRawFFGraphListing c ff allowed present).elements.map (fun graph =>
          if markedTowerRefinedAssemblyRawAccepted required present (markedTowerStatRawFFGraphRawKey graph) then
            weightedTableObservation (markedTowerRefinedSlotProductRun [(([],0,[]),1)]
              (children.map (fun child => markedTowerRefinedMappedSlotRun child.1 child.2.2)))
              (fun s => markedTowerStatLevelObserve slot observe
                (markedTowerRefinedAssemblyParentKey present (markedTowerStatRawFFGraphRawKey graph) s)) else 0)).sum := by
  let slots := children.map (fun child => (markedTowerStatMappedRun child.1 child.2.1,markedTowerRefinedMappedSlotRun child.1 child.2.2))
  have complete : ∀ pair∈slots,∀ component obs,markedTowerStatTableObservation component pair.1 obs=
      weightedTableObservation pair.2 (markedTowerStatMappedObserve component obs) := by
    intro pair member component obs
    obtain ⟨child,member,same⟩ := List.mem_map.mp member
    rw [←same]
    exact marked_tower_stat_mapped_ENTIRE_full_profile_transport child.1 child.2.1 child.2.2 (inputs child member) component obs
  have actual : markedTowerStatLeafSource c ff allowed required present (slots.map Prod.fst) scale prior cache=.ok run := by
    simpa only [slots,List.map_map,Function.comp_def] using execution
  simpa only [slots,List.map_map,Function.comp_def] using
    marked_tower_stat_leaf_ENTIRE_source_original_graph_census c ff allowed required present slots complete scale prior cache run actual slot observe

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u

/-- The original raw free stock has precisely its actual return flag. -/
theorem marked_tower_stat_raw_FF_ENTIRE_actual_return_flag
    (ff : Nat) (present : Bool) (valid : bitValue present≤ff) :
    (markedTowerStatRawFFReturn ff present).isSome=present := by
  cases present with
  | false => rfl
  | true => cases ff with | zero => simp [bitValue] at valid | succ n => rfl

theorem marked_tower_stat_raw_FF_ENTIRE_native_original_word_observation
    (c ff allowed : Nat) (present : Bool) (valid : bitValue present≤ff)
    (observe : MarkedTowerRefinedAssemblyRawKey → Int) :
    weightedTableObservation (markedTowerRefinedAssemblyNativeRawTable c ff allowed present) observe=
      ((markedTowerStatRawFFGraphListing c ff allowed present).elements.map
        (fun graph => observe (markedTowerStatRawFFGraphRawKey graph))).sum := by
  have original := marked_tower_refined_assembly_native_raw_ENTIRE_original_observation
    c ff allowed (markedTowerStatRawFFReturn ff present) observe
  rw [marked_tower_stat_raw_FF_ENTIRE_actual_return_flag ff present valid] at original
  exact original.trans (weighted_sigma_sum_integer
    (levelAssemblyListing (finListing c) (finListing ff) (fun i => allowed.testBit i.val=true) (markedTowerStatRawFFReturn ff present))
    (fun assembly => levelFreeEscapeBitsListing (finListing c) (finListing ff) assembly.val (markedTowerStatRawFFReturn ff present))
    (fun graph => observe (markedTowerStatRawFFGraphRawKey graph))).symm

theorem marked_tower_stat_leaf_ENTIRE_source_complete_word_dictionary
    {K V : Type} (c ff allowed required : Nat) (present : Bool) (valid : bitValue present≤ff)
    (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey×FiniteWeightedTable MarkedTowerRefinedMappedSlotKey))
    (inputs : ∀ pair∈slots,∀ slot observe,markedTowerStatTableObservation slot pair.1 observe=
      weightedTableObservation pair.2 (markedTowerStatMappedObserve slot observe))
    (cache : MarkedTowerModesContext K V)
    (run : MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerModesContext K V)
    (execution : markedTowerStatLeafSource c ff allowed required present (slots.map Prod.fst) 1 [] cache=.ok run)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatLevelKey → Int) :
    markedTowerStatTableObservation slot run.1 observe=
      weightedTableObservation (markedTowerRefinedAssemblySlotRun required present
        (markedTowerRefinedAssemblyNativeRawTable c ff allowed present)
        (markedTowerRefinedSlotProductRun [(([],0,[]),1)] (slots.map Prod.snd)))
        (markedTowerStatLevelObserve slot observe) := by
  rw [marked_tower_stat_leaf_ENTIRE_source_original_graph_census c ff allowed required present slots inputs 1 [] cache run execution]
  change 0+1*_= _
  rw [Int.zero_add,Int.one_mul,marked_tower_refined_assembly_slots_ENTIRE_observation,
    marked_tower_refined_assembly_post_filter_ENTIRE_observation,
    marked_tower_stat_raw_FF_ENTIRE_native_original_word_observation c ff allowed present valid]

theorem marked_tower_stat_leaf_ENTIRE_source_success
    {K V : Type} (rows : List LevelSlotSignature) (ff : Nat) (present : Bool)
    (valid : bitValue present≤ff) (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey))
    (cache : MarkedTowerModesContext K V) :
    ∃ run,markedTowerStatLeafSource rows.length ff (markedTowerLevelLiteralMaskPair rows).1
      (markedTowerLevelLiteralPackedMask (rows.map LevelSlotSignature.absorbed)) present slots 1 [] cache=.ok run := by
  have allowed : rows.length=0 → (markedTowerLevelLiteralMaskPair rows).1=0 := by
    intro empty
    have same := List.length_eq_zero_iff.mp empty
    subst rows
    rfl
  have discriminator : markedTowerModesInputError false true rows.length ff (markedTowerLevelLiteralMaskPair rows).1 present=none := by
    by_cases zero : rows.length=0
    · simp [markedTowerModesInputError,valid,zero,allowed zero]
    · simp [markedTowerModesInputError,valid,zero]
  have source := marked_tower_modes_ENTIRE_source_outcome false true rows.length ff (markedTowerLevelLiteralMaskPair rows).1 present cache
  rw [discriminator] at source
  obtain ⟨run,source⟩ := source
  unfold markedTowerStatLeafSource
  rw [source]
  exact ⟨_,rfl⟩

abbrev MarkedTowerStatExecutedLeaf := List LevelSlotSignature×MarkedTowerStatTable MarkedTowerStatLevelKey

/-- Three separate statistical decorators. These are independent of
plain FF and of the unified assembly solver's group/DP populations. -/
structure MarkedTowerStatUpperMemo where
  mapped : List (LevelSlotSignature×MarkedTowerStatTable MarkedTowerStatMappedKey)
  levels : List (MarkedTowerLevelRawCacheKey×MarkedTowerStatTable MarkedTowerStatLevelKey)
  layers : List ((MarkedTowerLevelRawCacheKey×Nat)×MarkedTowerStatTable MarkedTowerStatLevelKey)

structure MarkedTowerStatUpperContext (K V : Type) where
  source : MarkedTowerModesContext K V
  memo : MarkedTowerStatUpperMemo

noncomputable def markedTowerStatUpperLeaf {K V : Type}
    (rows : List LevelSlotSignature) (size : Nat) (present : Bool)
    (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey)) (cache : MarkedTowerStatUpperContext K V) :
    Except MarkedTowerStatRawFFError (MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V) :=
  match markedTowerStatLeafSource rows.length size (markedTowerLevelLiteralMaskPair rows).1
    (markedTowerLevelLiteralPackedMask (rows.map LevelSlotSignature.absorbed)) present slots 1 [] cache.source with
  | .error payload => .error payload
  | .ok run => .ok (run.1,{cache with source:=run.2})

noncomputable def markedTowerStatStateFlatMap {A B Cache : Type}
    (visit : A → Cache → Except MarkedTowerStatRawFFError (List B×Cache)) :
    List A → Cache → Except MarkedTowerStatRawFFError (List B×Cache)
  | [],cache => .ok ([],cache)
  | a::rest,cache => match visit a cache with
    | .error payload => .error payload
    | .ok first => match markedTowerStatStateFlatMap visit rest first.2 with
      | .error payload => .error payload
      | .ok later => .ok (first.1++later.1,later.2)

theorem marked_tower_stat_state_flatMap_ENTIRE_measured_execution
    {A B Cache Observation : Type} (models : Cache → Prop)
    (visit : A → Cache → Except MarkedTowerStatRawFFError (List B×Cache))
    (measure : B → Observation) (emit : A → List Observation) (xs : List A)
    (correct : ∀ a∈xs,∀ cache,models cache → ∃ run,visit a cache=.ok run ∧
      run.1.map measure=emit a ∧ models run.2)
    (cache : Cache) (valid : models cache) :
    ∃ run,markedTowerStatStateFlatMap visit xs cache=.ok run ∧
      run.1.map measure=xs.flatMap emit ∧ models run.2 := by
  induction xs generalizing cache with
  | nil => exact ⟨([],cache),rfl,rfl,valid⟩
  | cons a rest ih =>
    obtain ⟨first,source,value,modelsFirst⟩ := correct a List.mem_cons_self cache valid
    obtain ⟨later,remaining,values,modelsLater⟩ := ih (fun b member => correct b (List.mem_cons_of_mem a member)) first.2 modelsFirst
    refine ⟨(first.1++later.1,later.2),?_,?_,modelsLater⟩
    · simp only [markedTowerStatStateFlatMap,source,remaining]
    · simp only [List.map_append,value,values,List.flatMap_cons]

/-- Actual descriptor order, empty-child skip and current-cache threading.
Leaves retain raw table streams; the ordered accumulation is separate. -/
noncomputable def markedTowerStatUpperDFS {K V : Type}
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V →
      Except MarkedTowerStatRawFFError (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V)) :
    Nat → Nat → Nat → Nat → Nat → Bool → Option LevelSlotSignature →
      List LevelSlotSignature → List (MarkedTowerStatTable MarkedTowerStatMappedKey) →
      MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
        (List MarkedTowerStatExecutedLeaf×MarkedTowerStatUpperContext K V)
  | 0,size,mu,chi,phi,present,_,rows,slots,cache =>
      if mu=0 ∧ chi=0 ∧ size-bitValue present=phi then
        match markedTowerStatUpperLeaf rows size present slots cache with
        | .error payload => .error payload
        | .ok run => .ok ([(rows,run.1)],run.2)
      else .ok ([],cache)
  | left+1,size,mu,chi,phi,present,previous,rows,slots,cache =>
      markedTowerStatStateFlatMap (fun signature current =>
        match slotQuery signature current with
        | .error payload => .error payload
        | .ok queried => if queried.1=[] then .ok ([],queried.2) else
          markedTowerStatUpperDFS slotQuery left (size-signature.size)
            (mu-signature.markCount) (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
            (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)
            (rows++[signature]) (slots++[queried.1]) queried.2)
        (markedTowerLevelLiteralSourceSteps size mu chi phi present previous) cache

theorem marked_tower_stat_upper_leaf_ENTIRE_native_schedule
    {K V : Type} (rows : List LevelSlotSignature) (size : Nat) (present : Bool)
    (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey)) (cache : MarkedTowerStatUpperContext K V)
    (run : MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V)
    (execution : markedTowerStatUpperLeaf rows size present slots cache=.ok run) :
    run.2.memo=cache.memo ∧
      markedTowerStatLeafSource rows.length size (markedTowerLevelLiteralMaskPair rows).1
        (markedTowerLevelLiteralPackedMask (rows.map LevelSlotSignature.absorbed)) present slots 1 [] cache.source=.ok (run.1,run.2.source) := by
  dsimp only [markedTowerStatUpperLeaf] at execution
  split at execution
  next payload failed => cases execution
  next source successful =>
    have same := Except.ok.inj execution
    rw [←same]
    exact ⟨rfl,successful⟩

theorem marked_tower_stat_upper_leaf_ENTIRE_success
    {K V : Type} (rows : List LevelSlotSignature) (size : Nat) (present : Bool) (valid : bitValue present≤size)
    (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey)) (cache : MarkedTowerStatUpperContext K V) :
    ∃ run,markedTowerStatUpperLeaf rows size present slots cache=.ok run := by
  obtain ⟨run,source⟩ := marked_tower_stat_leaf_ENTIRE_source_success rows size present valid slots cache.source
  exact ⟨(run.1,{cache with source:=run.2}),by simp only [markedTowerStatUpperLeaf,source]⟩

/-- Whole native DFS simulation, including every intervening cache return.
The only recursive obligation is the smaller actual mapped query;
assembly calls are the actual unified source, never an oracle. -/
theorem marked_tower_stat_upper_DFS_ENTIRE_complete_word_execution
    {K V : Type}
    (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (bound : Nat) (originalReturn : Bool) (models : MarkedTowerStatUpperMemo → Prop)
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<bound → ∀ cache,models cache.memo →
      ∃ queried,slotQuery signature cache=.ok queried ∧
        (∀ component obs,markedTowerStatTableObservation component queried.1 obs=
          weightedTableObservation (markedTowerRefinedRecursiveMappedSlot child signature) (markedTowerStatMappedObserve component obs)) ∧
        (queried.1=[] ↔ markedTowerRefinedRecursiveMappedSlot child signature=[]) ∧ models queried.2.memo)
    (component : MarkedTowerStatResultSlot) (observe : MarkedTowerStatLevelKey → Int)
    (coefficient : List LevelSlotSignature → Int)
    (left size mu chi phi : Nat) (present : Bool) (previous : Option LevelSlotSignature)
    (chosen : List LevelSlotSignature) (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey))
    (stock : List (MarkedTowerStatTable MarkedTowerStatMappedKey×FiniteWeightedTable MarkedTowerRefinedMappedSlotKey))
    (seedNew : stock.map Prod.fst=slots) (seedOld : stock.map Prod.snd=chosen.map (markedTowerRefinedRecursiveMappedSlot child))
    (inputs : ∀ pair∈stock,∀ comp obs,markedTowerStatTableObservation comp pair.1 obs=
      weightedTableObservation pair.2 (markedTowerStatMappedObserve comp obs))
    (cache : MarkedTowerStatUpperContext K V) (valid : models cache.memo)
    (sizeInvariant : size=bound-(chosen.map LevelSlotSignature.size).sum)
    (returnInvariant : bitValue present=bitValue originalReturn-(chosen.map (fun sig => bitValue sig.absorbed)).sum)
    (budget : size=mu+chi+phi+bitValue present) :
    ∃ run,markedTowerStatUpperDFS slotQuery left size mu chi phi present previous chosen slots cache=.ok run ∧
      run.1.map (fun leaf => coefficient leaf.1*markedTowerStatTableObservation component leaf.2 observe)=
        (markedTowerRefinedPrunedColdDFS child left size mu chi phi present previous).map
          (fun rest => let leaf := markedTowerRefinedCompletePrefixLeaf child bound originalReturn (chosen++rest)
            coefficient leaf.1*weightedTableObservation leaf.2 (markedTowerStatLevelObserve component observe)) ∧
      models run.2.memo := by
  induction left generalizing size mu chi phi present previous chosen slots stock cache with
  | zero =>
    by_cases terminal : mu=0 ∧ chi=0 ∧ size-bitValue present=phi
    · have free : bitValue present≤size := by omega
      obtain ⟨leaf,source⟩ := marked_tower_stat_upper_leaf_ENTIRE_success chosen size present free slots cache
      have schedule := marked_tower_stat_upper_leaf_ENTIRE_native_schedule chosen size present slots cache leaf source
      have actual : markedTowerStatLeafSource chosen.length size (markedTowerLevelLiteralMaskPair chosen).1
          (markedTowerLevelLiteralPackedMask (chosen.map LevelSlotSignature.absorbed)) present (stock.map Prod.fst) 1 [] cache.source=.ok (leaf.1,leaf.2.source) := by
        rw [seedNew]
        exact schedule.2
      have bridge := marked_tower_stat_leaf_ENTIRE_source_complete_word_dictionary chosen.length size
        (markedTowerLevelLiteralMaskPair chosen).1 (markedTowerLevelLiteralPackedMask (chosen.map LevelSlotSignature.absorbed))
        present free stock inputs cache.source (leaf.1,leaf.2.source) actual component observe
      have returnSame : decide (bitValue originalReturn-(chosen.map (fun sig => bitValue sig.absorbed)).sum=1)=present := by
        rw [←returnInvariant,marked_tower_level_bool_ENTIRE_recover]
      have value : markedTowerStatTableObservation component leaf.1 observe=
          weightedTableObservation (markedTowerRefinedCompletePrefixLeaf child bound originalReturn chosen).2
            (markedTowerStatLevelObserve component observe) := by
        unfold markedTowerRefinedCompletePrefixLeaf markedTowerRefinedExecutedLeafTable
        rw [←sizeInvariant,returnSame]
        rw [seedOld] at bridge
        exact bridge
      refine ⟨([(chosen,leaf.1)],leaf.2),?_,?_,?_⟩
      · rw [markedTowerStatUpperDFS,ite_eq_left terminal,source]
      · rw [markedTowerRefinedPrunedColdDFS,ite_eq_left terminal]
        simp only [List.map_cons,List.map_nil,List.append_nil]
        change [coefficient chosen*markedTowerStatTableObservation component leaf.1 observe]=
          [coefficient chosen*weightedTableObservation (markedTowerRefinedCompletePrefixLeaf child bound originalReturn chosen).2 (markedTowerStatLevelObserve component observe)]
        rw [value]
      · rw [schedule.1]
        exact valid
    · refine ⟨([],cache),?_,?_,valid⟩
      · rw [markedTowerStatUpperDFS,ite_eq_right terminal]
      · rw [markedTowerRefinedPrunedColdDFS,ite_eq_right terminal]
        rfl
  | succ left ih =>
    let steps := markedTowerLevelLiteralSourceSteps size mu chi phi present previous
    let visit : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
        (List MarkedTowerStatExecutedLeaf×MarkedTowerStatUpperContext K V) := fun signature current =>
      match slotQuery signature current with
      | .error payload => .error payload
      | .ok queried => if queried.1=[] then .ok ([],queried.2) else
          markedTowerStatUpperDFS slotQuery left (size-signature.size)
            (mu-signature.markCount) (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
            (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)
            (chosen++[signature]) (slots++[queried.1]) queried.2
    let measure := fun leaf : MarkedTowerStatExecutedLeaf => coefficient leaf.1*markedTowerStatTableObservation component leaf.2 observe
    let emit := fun signature =>
      if markedTowerRefinedRecursiveMappedSlot child signature=[] then [] else
        (markedTowerRefinedPrunedColdDFS child left (size-signature.size) (mu-signature.markCount)
          (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
          (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)).map
          (fun rest => let leaf := markedTowerRefinedCompletePrefixLeaf child bound originalReturn (chosen++signature::rest)
            coefficient leaf.1*weightedTableObservation leaf.2 (markedTowerStatLevelObserve component observe))
    have visits : ∀ signature∈steps,∀ current,models current.memo → ∃ run,visit signature current=.ok run ∧
        run.1.map measure=emit signature ∧ models run.2.memo := by
      intro signature member current good
      have step := (marked_tower_level_literal_slot_types_ENTIRE_membership size mu chi present signature).mp
        (List.mem_filter.mp member).1
      have smaller : signature.size-1<bound := by have := Nat.sub_le bound (chosen.map LevelSlotSignature.size).sum; omega
      obtain ⟨queried,query,observations,emptyIff,nextModels⟩ := slotCorrect signature step.1 smaller current good
      dsimp only [visit,emit]
      rw [query]
      dsimp only
      by_cases empty : markedTowerRefinedRecursiveMappedSlot child signature=[]
      · rw [ite_eq_left empty,ite_eq_left (emptyIff.mpr empty)]
        exact ⟨([],queried.2),rfl,rfl,nextModels⟩
      · rw [ite_eq_right empty,ite_eq_right (fun e => empty (emptyIff.mp e))]
        have nextSize : size-signature.size=bound-((chosen++[signature]).map LevelSlotSignature.size).sum := by
          simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
          omega
        have nextReturn : bitValue (markedTowerLevelRemainingReturn present signature.absorbed)=
            bitValue originalReturn-((chosen++[signature]).map (fun sig => bitValue sig.absorbed)).sum := by
          rw [marked_tower_level_remaining_return_ENTIRE_bit present signature.absorbed step.2.2.2.2.2.1]
          simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
          omega
        let nextStock := stock++[(queried.1,markedTowerRefinedRecursiveMappedSlot child signature)]
        have nextNew : nextStock.map Prod.fst=slots++[queried.1] := by simp only [nextStock,List.map_append,List.map_cons,List.map_nil,seedNew]
        have nextOld : nextStock.map Prod.snd=(chosen++[signature]).map (markedTowerRefinedRecursiveMappedSlot child) := by
          simp only [nextStock,List.map_append,List.map_cons,List.map_nil,seedOld]
        have nextInput : ∀ pair∈nextStock,∀ comp obs,markedTowerStatTableObservation comp pair.1 obs=
            weightedTableObservation pair.2 (markedTowerStatMappedObserve comp obs) := by
          intro pair inside comp obs
          rcases List.mem_append.mp inside with old | new
          · exact inputs pair old comp obs
          · have same := List.mem_singleton.mp new
            subst pair
            exact observations comp obs
        have nextBudget := marked_tower_level_literal_step_ENTIRE_budget size mu chi phi present previous budget signature member
        obtain ⟨result,execution,values,finalModels⟩ := ih (size-signature.size) (mu-signature.markCount)
          (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
          (markedTowerLevelRemainingReturn present signature.absorbed) (some signature) (chosen++[signature])
          (slots++[queried.1]) nextStock nextNew nextOld nextInput queried.2 nextModels nextSize nextReturn nextBudget
        exact ⟨result,execution,by simpa only [List.append_assoc,List.singleton_append] using values,finalModels⟩
    obtain ⟨result,execution,values,finalModels⟩ := marked_tower_stat_state_flatMap_ENTIRE_measured_execution
      (fun current => models current.memo) visit measure emit steps visits cache valid
    refine ⟨result,execution,values.trans ?_,finalModels⟩
    rw [markedTowerRefinedPrunedColdDFS,List.map_flatMap]
    apply congrArg (fun f => steps.flatMap f)
    funext signature
    dsimp only [emit]
    split <;> simp only [List.map_nil,List.map_map,Function.comp_def]

noncomputable def markedTowerStatTableAccumulate {A : Type} (scale : Int) :
    MarkedTowerStatTable A → MarkedTowerStatTable A → MarkedTowerStatTable A
  | [],prior => prior
  | entry::entries,prior => markedTowerStatTableAccumulate scale entries (markedTowerStatTableAdd entry.1 entry.2 scale prior)

theorem marked_tower_stat_upper_accumulate_ENTIRE_observation
    {A : Type} (scale : Int) (rows prior : MarkedTowerStatTable A)
    (component : MarkedTowerStatResultSlot) (observe : A → Int) :
    markedTowerStatTableObservation component (markedTowerStatTableAccumulate scale rows prior) observe=
      markedTowerStatTableObservation component prior observe+scale*markedTowerStatTableObservation component rows observe := by
  induction rows generalizing prior with
  | nil => simp [markedTowerStatTableAccumulate,markedTowerStatTableObservation]
  | cons entry entries ih =>
    rw [markedTowerStatTableAccumulate,ih,marked_tower_stat_upper_ENTIRE_add_observation]
    simp only [markedTowerStatTableObservation,List.map_cons,List.sum_cons,Int.mul_add,Int.mul_assoc,Int.add_assoc]

theorem marked_tower_stat_upper_accumulate_ENTIRE_unique
    {A : Type} (scale : Int) (rows prior : MarkedTowerStatTable A) (unique : (prior.map Prod.fst).Nodup) :
    ((markedTowerStatTableAccumulate scale rows prior).map Prod.fst).Nodup := by
  induction rows generalizing prior with
  | nil => exact unique
  | cons entry entries ih => exact ih _ (marked_tower_stat_upper_ENTIRE_add_unique _ _ _ _ unique)

noncomputable def markedTowerStatLeafAccumulate (coefficient : List LevelSlotSignature → Int) :
    List MarkedTowerStatExecutedLeaf → MarkedTowerStatTable MarkedTowerStatLevelKey → MarkedTowerStatTable MarkedTowerStatLevelKey
  | [],prior => prior
  | leaf::leaves,prior => markedTowerStatLeafAccumulate coefficient leaves
      (markedTowerStatTableAccumulate (coefficient leaf.1) leaf.2 prior)

theorem marked_tower_stat_upper_leaves_ENTIRE_observation
    (coefficient : List LevelSlotSignature → Int) (leaves : List MarkedTowerStatExecutedLeaf)
    (prior : MarkedTowerStatTable MarkedTowerStatLevelKey) (component : MarkedTowerStatResultSlot) (observe : MarkedTowerStatLevelKey → Int) :
    markedTowerStatTableObservation component (markedTowerStatLeafAccumulate coefficient leaves prior) observe=
      markedTowerStatTableObservation component prior observe+
        (leaves.map (fun leaf => coefficient leaf.1*markedTowerStatTableObservation component leaf.2 observe)).sum := by
  induction leaves generalizing prior with
  | nil => simp [markedTowerStatLeafAccumulate]
  | cons leaf leaves ih =>
    rw [markedTowerStatLeafAccumulate,ih,marked_tower_stat_upper_accumulate_ENTIRE_observation]
    simp only [List.map_cons,List.sum_cons,Int.add_assoc]

theorem marked_tower_stat_upper_leaves_ENTIRE_unique
    (coefficient : List LevelSlotSignature → Int) (leaves : List MarkedTowerStatExecutedLeaf)
    (prior : MarkedTowerStatTable MarkedTowerStatLevelKey) (unique : (prior.map Prod.fst).Nodup) :
    ((markedTowerStatLeafAccumulate coefficient leaves prior).map Prod.fst).Nodup := by
  induction leaves generalizing prior with
  | nil => exact unique
  | cons leaf leaves ih => exact ih _ (marked_tower_stat_upper_accumulate_ENTIRE_unique _ _ _ unique)

noncomputable def markedTowerStatUpperLeafCoefficient (size mu chi : Nat) (present : Bool) (c : Nat) (rows : List LevelSlotSignature) : Int :=
  (((Factorial c / markedTowerLevelLiteralCounterFactor rows)*
    markedTowerLevelLiteralWordLabelProduct mu chi (size-mu-chi-bitValue present) present rows : Nat) : Int)

/-- The complete fixed-child numerator retains the source's descriptor
order and every zero write. Its guard is the actual natural-input guard. -/
noncomputable def markedTowerStatUpperTmp {K V : Type}
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (size mu chi : Nat) (present : Bool) (c : Nat) (cache : MarkedTowerStatUpperContext K V) :
    Except MarkedTowerStatRawFFError (MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V) :=
  if mu+chi+bitValue present≤size ∧ c≤size then
    match markedTowerStatUpperDFS slotQuery c size mu chi (size-mu-chi-bitValue present) present none [] [] cache with
    | .error payload => .error payload
    | .ok run => .ok (markedTowerStatLeafAccumulate (markedTowerStatUpperLeafCoefficient size mu chi present c) run.1 [],run.2)
  else .ok ([],cache)

theorem marked_tower_stat_upper_tmp_ENTIRE_complete_word_census
    {K V : Type} (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (size mu chi : Nat) (present : Bool) (c : Nat) (guard : mu+chi+bitValue present≤size) (arity : c≤size)
    (models : MarkedTowerStatUpperMemo → Prop)
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<size → ∀ cache,models cache.memo →
      ∃ queried,slotQuery signature cache=.ok queried ∧
        (∀ component obs,markedTowerStatTableObservation component queried.1 obs=
          weightedTableObservation (markedTowerRefinedRecursiveMappedSlot child signature) (markedTowerStatMappedObserve component obs)) ∧
        (queried.1=[] ↔ markedTowerRefinedRecursiveMappedSlot child signature=[]) ∧ models queried.2.memo)
    (cache : MarkedTowerStatUpperContext K V) (valid : models cache.memo)
    (component : MarkedTowerStatResultSlot) (observe : MarkedTowerStatLevelKey → Int) :
    ∃ run,markedTowerStatUpperTmp slotQuery size mu chi present c cache=.ok run ∧
      markedTowerStatTableObservation component run.1 observe=
        weightedTableObservation (markedTowerRefinedPrunedColdTmp child size mu chi present c)
          (markedTowerStatLevelObserve component observe) ∧
      (run.1.map Prod.fst).Nodup ∧ models run.2.memo := by
  let coefficient := markedTowerStatUpperLeafCoefficient size mu chi present c
  have budget : size=mu+chi+(size-mu-chi-bitValue present)+bitValue present := by omega
  obtain ⟨dfs,execution,values,finalModels⟩ := marked_tower_stat_upper_DFS_ENTIRE_complete_word_execution child size present models
    slotQuery slotCorrect component observe coefficient c size mu chi (size-mu-chi-bitValue present) present none [] [] []
    rfl rfl (by intro pair member;cases member) cache valid (by simp) (by simp) budget
  let table := markedTowerStatLeafAccumulate coefficient dfs.1 []
  refine ⟨(table,dfs.2),?_,?_,marked_tower_stat_upper_leaves_ENTIRE_unique coefficient dfs.1 [] List.nodup_nil,finalModels⟩
  · rw [markedTowerStatUpperTmp,ite_eq_left ⟨guard,arity⟩,execution]
  · rw [marked_tower_stat_upper_leaves_ENTIRE_observation]
    change 0+_= _
    rw [Int.zero_add,values]
    unfold markedTowerRefinedPrunedColdTmp
    rw [weighted_table_compact_observation,marked_tower_source_table_ENTIRE_flatMap_observation]
    simp only [weighted_table_scale_observation,List.nil_append]
    apply congrArg List.sum
    apply List.map_congr_left
    intro rows member
    have literal : rows∈markedTowerLevelLiteralDescriptorDFS c size mu chi (size-mu-chi-bitValue present) present none := by
      rw [marked_tower_refined_pruned_cold_DFS_ENTIRE_filter] at member
      exact (List.mem_filter.mp member).1
    have length := marked_tower_level_literal_DFS_ENTIRE_length _ _ _ _ _ _ _ rows literal
    have positive := marked_tower_level_literal_DFS_ENTIRE_positive _ _ _ _ _ _ _ rows literal
    change coefficient rows*_= _
    rw [marked_tower_refined_complete_prefix_ENTIRE_cold_word child size present rows positive,length]
    rfl

/-- Exact factorial scaling comes from independent ORIGINAL graph
allocations, not from a divisibility premise about statistical rows. -/
theorem marked_tower_stat_upper_reference_tmp_ENTIRE_original_factorial
    {W : Type u} {h : W} (vertices : FiniteListing W) {marks children : W → Prop} {ret : Option W}
    (colors : LevelSlotColorSpec h marks children ret)
    (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (recursive : ∀ bound,bound<vertices.elements.length-1 → ∀ mu chi present,
      mu+chi+bitValue present≤bound → ∀ key,weightedTableLookup (child bound mu chi present) key=
        weightedTableLookup (markedTowerRefinedNumericOriginalStock bound mu chi present) key)
    (c : Nat) (observe : MarkedTowerRefinedLevelRawKey → Int) :
    let tmp := markedTowerRefinedPrunedColdTmp child (vertices.elements.length-1)
      (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome c
    weightedTableObservation tmp observe=(Factorial c : Int)*weightedTableObservation (markedTowerRawQuotientTable (Factorial c) tmp) observe := by
  dsimp only
  let tmp := markedTowerRefinedPrunedColdTmp child (vertices.elements.length-1)
    (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome c
  have scaled : ∀ wanted,weightedTableLookup tmp wanted=(Factorial c : Int)*
      weightedTableLookup (markedTowerRawQuotientTable (Factorial c) tmp) wanted := by
    intro wanted
    dsimp only [tmp]
    rw [marked_tower_refined_pruned_cold_tmp_ENTIRE_literal]
    rw [marked_tower_refined_literal_cold_tmp_ENTIRE_original_numerator vertices colors child recursive,
      (marked_tower_refined_literal_cold_stratum_ENTIRE_original_graph vertices colors child recursive c wanted).1,
      marked_tower_refined_sorted_ENTIRE_original_graph_scaled vertices colors wanted]
    rw [Nat.mul_div_cancel _ (factorial_positive c),Int.natCast_mul,Int.mul_comm]
  exact (weighted_table_lookup_observation_ext tmp (weightedTableScale (Factorial c : Int)
    (markedTowerRawQuotientTable (Factorial c) tmp))
    (by intro wanted;rw [weighted_table_scale_lookup];exact scaled wanted) observe).trans
      (weighted_table_scale_observation _ _ _)

theorem marked_tower_stat_upper_table_ENTIRE_entry_observation
    {A : Type} (table : MarkedTowerStatTable A) (unique : (table.map Prod.fst).Nodup)
    (entry : A×MarkedTowerStatResultValue) (member : entry∈table) (component : MarkedTowerStatResultSlot) :
    markedTowerStatTableObservation component table (fun key => if key=entry.1 then 1 else 0)=
      markedTowerStatResultComponent component entry.2 := by
  let projected := table.map (fun row => (row.1,markedTowerStatResultComponent component row.2))
  have distinct : (projected.map Prod.fst).Nodup := by simpa only [projected,List.map_map,Function.comp_def] using unique
  have count := marked_tower_source_table_ENTIRE_entry_lookup projected distinct
    (entry.1,markedTowerStatResultComponent component entry.2) (List.mem_map.mpr ⟨entry,member,rfl⟩)
  simpa only [projected,weightedTableLookup,weightedTableObservation,markedTowerStatTableObservation,List.map_map,Function.comp_def] using count

def markedTowerStatUpperDivideValue (d : Int) (value : MarkedTowerStatResultValue) : MarkedTowerStatResultValue :=
  (value.1/d,value.2.1/d,value.2.2/d)

def MarkedTowerStatUpperValueDivisible (d : Int) (value : MarkedTowerStatResultValue) : Prop :=
  value.1%d=0 ∧ value.2.1%d=0 ∧ value.2.2%d=0

/-- The source checks all THREE remainders before adding that row;
a stored zero row is retained. Failure identifies its actual literal key. -/
noncomputable def markedTowerStatUpperDivideRows (d : Int) :
    MarkedTowerStatTable MarkedTowerStatLevelKey → MarkedTowerStatTable MarkedTowerStatLevelKey →
      Except MarkedTowerStatLevelKey (MarkedTowerStatTable MarkedTowerStatLevelKey)
  | [],prior => .ok prior
  | entry::entries,prior => if MarkedTowerStatUpperValueDivisible d entry.2 then
      markedTowerStatUpperDivideRows d entries
        (markedTowerStatTableAdd entry.1 (markedTowerStatUpperDivideValue d entry.2) 1 prior)
    else .error entry.1

theorem marked_tower_stat_upper_divide_ENTIRE_component
    (d : Int) (value : MarkedTowerStatResultValue) (component : MarkedTowerStatResultSlot) :
    markedTowerStatResultComponent component (markedTowerStatUpperDivideValue d value)=
      markedTowerStatResultComponent component value/d := by
  cases component with | none => rfl | some shot => cases shot <;> rfl

theorem marked_tower_stat_upper_divide_ENTIRE_exact_mul (d z : Int) (exact : z%d=0) : d*(z/d)=z := by
  have value := Int.ediv_mul_add_emod z d
  rw [exact,Int.add_zero] at value
  exact (Int.mul_comm _ _).trans value

theorem marked_tower_stat_upper_divide_ENTIRE_success
    (d : Int) (rows prior : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (divisible : ∀ entry∈rows,∀ component,markedTowerStatResultComponent component entry.2%d=0)
    (unique : (prior.map Prod.fst).Nodup) :
    ∃ result,markedTowerStatUpperDivideRows d rows prior=.ok result ∧ (result.map Prod.fst).Nodup ∧
      ∀ component observe,d*markedTowerStatTableObservation component result observe=
        d*markedTowerStatTableObservation component prior observe+markedTowerStatTableObservation component rows observe := by
  induction rows generalizing prior with
  | nil => exact ⟨prior,rfl,unique,by intro component observe;simp only [markedTowerStatTableObservation,List.map_nil,List.sum_nil,Int.add_zero]⟩
  | cons entry entries ih =>
    have exactValue : MarkedTowerStatUpperValueDivisible d entry.2 :=
      ⟨divisible entry List.mem_cons_self none,divisible entry List.mem_cons_self (some false),divisible entry List.mem_cons_self (some true)⟩
    obtain ⟨result,source,distinct,observations⟩ := ih (markedTowerStatTableAdd entry.1 (markedTowerStatUpperDivideValue d entry.2) 1 prior)
      (fun row member => divisible row (List.mem_cons_of_mem entry member))
      (marked_tower_stat_upper_ENTIRE_add_unique _ _ _ prior unique)
    refine ⟨result,by rw [markedTowerStatUpperDivideRows,ite_eq_left exactValue];exact source,distinct,?_⟩
    intro component observe
    rw [observations,marked_tower_stat_upper_ENTIRE_add_observation,Int.mul_add]
    rw [marked_tower_stat_upper_divide_ENTIRE_component,Int.one_mul,←Int.mul_assoc,
      marked_tower_stat_upper_divide_ENTIRE_exact_mul d _ (divisible entry List.mem_cons_self component)]
    change _+_+_=_+(_+_)
    exact Int.add_assoc _ _ _

abbrev MarkedTowerStatUpperError := MarkedTowerStatRawFFError ⊕ (MarkedTowerLevelRawCacheKey×Nat×MarkedTowerStatLevelKey)

/-- Complete fixed-child layer: actual numerator and componentwise
Euclidean divmod/assertion loop, with its precise failure context. -/
noncomputable def markedTowerStatUpperLayer {K V : Type}
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (size mu chi : Nat) (present : Bool) (c : Nat) (cache : MarkedTowerStatUpperContext K V) :
    Except MarkedTowerStatUpperError (MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V) :=
  match markedTowerStatUpperTmp slotQuery size mu chi present c cache with
  | .error payload => .error (.inl payload)
  | .ok run => match markedTowerStatUpperDivideRows (Factorial c : Int) run.1 [] with
    | .error key => .error (.inr ((size,mu,chi,present),c,key))
    | .ok table => .ok (table,run.2)

/-- EVERY actual statistical numerator row has all three zero
remainders, derived from the original independent graph allocation
factorial. The smaller mapped-query contract is explicit. -/
theorem marked_tower_stat_upper_layer_ENTIRE_original_stratum_dictionary
    {K V : Type} {W : Type u} {h : W} (vertices : FiniteListing W) {marks children : W → Prop} {ret : Option W}
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat) (arity : c≤vertices.elements.length-1)
    (models : MarkedTowerStatUpperMemo → Prop)
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<vertices.elements.length-1 → ∀ cache,models cache.memo →
      ∃ queried,slotQuery signature cache=.ok queried ∧
        (∀ component obs,markedTowerStatTableObservation component queried.1 obs=
          weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature)
            (markedTowerStatMappedObserve component obs)) ∧
        (queried.1=[] ↔ markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature=[]) ∧ models queried.2.memo)
    (cache : MarkedTowerStatUpperContext K V) (valid : models cache.memo) :
    ∃ tmp run,
      markedTowerStatUpperTmp slotQuery (vertices.elements.length-1) (selectionSize vertices.elements marks)
        (selectionSize vertices.elements children) ret.isSome c cache=.ok tmp ∧
      (∀ entry∈tmp.1,∀ component,markedTowerStatResultComponent component entry.2%(Factorial c : Int)=0) ∧
      markedTowerStatUpperLayer slotQuery (vertices.elements.length-1) (selectionSize vertices.elements marks)
        (selectionSize vertices.elements children) ret.isSome c cache=.ok run ∧
      run.2=tmp.2 ∧ (run.1.map Prod.fst).Nodup ∧ models run.2.memo ∧
      ∀ component observe,markedTowerStatTableObservation component run.1 observe=
        weightedTableObservation (markedTowerRawQuotientTable (Factorial c)
          (markedTowerRefinedPrunedColdTmp markedTowerRefinedPrunedColdValue (vertices.elements.length-1)
            (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome c))
          (markedTowerStatLevelObserve component observe) := by
  let size := vertices.elements.length-1
  let mu := selectionSize vertices.elements marks
  let chi := selectionSize vertices.elements children
  let oldTmp := markedTowerRefinedPrunedColdTmp markedTowerRefinedPrunedColdValue size mu chi ret.isSome c
  let quotient := markedTowerRawQuotientTable (Factorial c) oldTmp
  have guard : mu+chi+bitValue ret.isSome≤size := level_marked_input_numeric_guard vertices colors
  obtain ⟨tmp,source,value,distinct,finalModels⟩ := marked_tower_stat_upper_tmp_ENTIRE_complete_word_census
    markedTowerRefinedPrunedColdValue size mu chi ret.isSome c guard arity models slotQuery slotCorrect cache valid none (fun _ => 0)
  have recursive : ∀ bound,bound<size → ∀ m x returned,m+x+bitValue returned≤bound → ∀ key,
      weightedTableLookup (markedTowerRefinedPrunedColdValue bound m x returned) key=
        weightedTableLookup (markedTowerRefinedNumericOriginalStock bound m x returned) key := by
    intro bound smaller m x returned legal key
    exact marked_tower_refined_pruned_cold_recursive_ENTIRE_original_coefficient (bound+1) bound m x returned (Nat.lt_succ_self _) legal key
  have census : ∀ component observe,markedTowerStatTableObservation component tmp.1 observe=
      (Factorial c : Int)*weightedTableObservation quotient (markedTowerStatLevelObserve component observe) := by
    intro component observe
    obtain ⟨other,execution,observations,unique,good⟩ := marked_tower_stat_upper_tmp_ENTIRE_complete_word_census
      markedTowerRefinedPrunedColdValue size mu chi ret.isSome c guard arity models slotQuery slotCorrect cache valid component observe
    have same := Except.ok.inj (source.symm.trans execution)
    rw [←same] at observations
    exact observations.trans (marked_tower_stat_upper_reference_tmp_ENTIRE_original_factorial
      vertices colors markedTowerRefinedPrunedColdValue recursive c (markedTowerStatLevelObserve component observe))
  have remainders : ∀ entry∈tmp.1,∀ component,markedTowerStatResultComponent component entry.2%(Factorial c : Int)=0 := by
    intro entry member component
    rw [←marked_tower_stat_upper_table_ENTIRE_entry_observation tmp.1 distinct entry member component,census]
    exact Int.mul_emod_right _ _
  obtain ⟨result,division,unique,observations⟩ := marked_tower_stat_upper_divide_ENTIRE_success (Factorial c : Int) tmp.1 [] remainders List.nodup_nil
  refine ⟨tmp,(result,tmp.2),source,remainders,?_,rfl,unique,finalModels,?_⟩
  · rw [markedTowerStatUpperLayer,source]
    dsimp only
    rw [division]
  · intro component observe
    have exactCount := observations component observe
    change (Factorial c : Int)*markedTowerStatTableObservation component result observe=(Factorial c : Int)*0+_ at exactCount
    rw [Int.mul_zero,Int.zero_add,census] at exactCount
    have nonzero : (Factorial c : Int)≠0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt (factorial_positive c))
    have cancel := congrArg (fun value : Int => value/(Factorial c : Int)) exactCount
    rw [Int.mul_ediv_cancel_left _ nonzero,Int.mul_ediv_cancel_left _ nonzero] at cancel
    exact cancel

/-- The full original graph population at one actual cone count. All
physical free words remain intact; this is only the independent census. -/
noncomputable def markedTowerStatOriginalConeWordStock
    {W : Type u} {h : W} (vertices : FiniteListing W) (marks children : W → Prop) (ret : Option W) (c : Nat) :
    FiniteWeightedTable MarkedTowerRefinedLevelRawKey :=
  (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
    (fun graph => (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph,
      if levelMarkedGraphConeCount vertices graph=c then 1 else 0))

theorem marked_tower_stat_upper_reference_layer_ENTIRE_original_cone_stock
    {W : Type u} {h : W} (vertices : FiniteListing W) {marks children : W → Prop} {ret : Option W}
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat) (observe : MarkedTowerRefinedLevelRawKey → Int) :
    weightedTableObservation (markedTowerRawQuotientTable (Factorial c)
      (markedTowerRefinedPrunedColdTmp markedTowerRefinedPrunedColdValue (vertices.elements.length-1)
        (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome c)) observe=
      weightedTableObservation (markedTowerStatOriginalConeWordStock (h:=h) vertices marks children ret c) observe := by
  have recursive : ∀ bound,bound<vertices.elements.length-1 → ∀ m x returned,m+x+bitValue returned≤bound → ∀ key,
      weightedTableLookup (markedTowerRefinedPrunedColdValue bound m x returned) key=
        weightedTableLookup (markedTowerRefinedNumericOriginalStock bound m x returned) key := by
    intro bound smaller m x returned legal key
    exact marked_tower_refined_pruned_cold_recursive_ENTIRE_original_coefficient (bound+1) bound m x returned (Nat.lt_succ_self _) legal key
  apply weighted_table_lookup_observation_ext
  intro wanted
  rw [marked_tower_refined_pruned_cold_tmp_ENTIRE_literal,
    (marked_tower_refined_literal_cold_stratum_ENTIRE_original_graph vertices colors markedTowerRefinedPrunedColdValue recursive c wanted).1,
    (marked_tower_refined_sorted_ENTIRE_original_graph_divmod (c:=c) vertices colors wanted).1]
  let graphs := levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret
  let selected := fun graph : LevelMarkedFlatGraph W h (fun a => marks a ∨ children a) ret =>
    levelMarkedGraphConeCount vertices graph=c ∧ markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph=wanted
  have cards := (finite_listing_ones_integer (subtypeListing graphs selected)).symm.trans
    (weighted_subtype_sum_integer graphs selected (fun _ => (1 : Int)))
  refine cards.trans ?_
  unfold markedTowerStatOriginalConeWordStock weightedTableLookup weightedTableObservation
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  by_cases cone : levelMarkedGraphConeCount vertices graph=c <;>
    by_cases key : markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph=wanted <;>
      simp only [selected,cone,key,true_and,false_and,ite_true,ite_false,Int.one_mul,Int.zero_mul]

theorem marked_tower_stat_upper_original_cone_stock_ENTIRE_observation
    {W : Type u} {h : W} (vertices : FiniteListing W) (marks children : W → Prop) (ret : Option W) (c : Nat)
    (observe : MarkedTowerRefinedLevelRawKey → Int) :
    weightedTableObservation (markedTowerStatOriginalConeWordStock (h:=h) vertices marks children ret c) observe=
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
        (fun graph => if levelMarkedGraphConeCount vertices graph=c then
          observe (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph) else 0)).sum := by
  unfold markedTowerStatOriginalConeWordStock weightedTableObservation
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  by_cases cone : levelMarkedGraphConeCount vertices graph=c <;> simp only [cone,ite_true,ite_false,Int.one_mul,Int.zero_mul]

/-- Native fixed-child traversal, actual assembly calls and every
componentwise c! assertion jointly count the ENTIRE original physical
cone stratum. Smaller actual mapped queries are the remaining induction
obligation; no parent grammar or divisibility is assumed. -/
theorem marked_tower_stat_upper_layer_ENTIRE_original_graph_population
    {K V : Type} {W : Type u} {h : W} (vertices : FiniteListing W) {marks children : W → Prop} {ret : Option W}
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat) (arity : c≤vertices.elements.length-1)
    (models : MarkedTowerStatUpperMemo → Prop)
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<vertices.elements.length-1 → ∀ cache,models cache.memo →
      ∃ queried,slotQuery signature cache=.ok queried ∧
        (∀ component obs,markedTowerStatTableObservation component queried.1 obs=
          weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature)
            (markedTowerStatMappedObserve component obs)) ∧
        (queried.1=[] ↔ markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature=[]) ∧ models queried.2.memo)
    (cache : MarkedTowerStatUpperContext K V) (valid : models cache.memo) :
    ∃ run,markedTowerStatUpperLayer slotQuery (vertices.elements.length-1) (selectionSize vertices.elements marks)
        (selectionSize vertices.elements children) ret.isSome c cache=.ok run ∧
      (run.1.map Prod.fst).Nodup ∧ models run.2.memo ∧
      ∀ component observe,markedTowerStatTableObservation component run.1 observe=
        ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
          (fun graph => if levelMarkedGraphConeCount vertices graph=c then
            markedTowerStatLevelObserve component observe (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph) else 0)).sum := by
  obtain ⟨tmp,run,numerator,remainders,execution,state,unique,good,census⟩ :=
    marked_tower_stat_upper_layer_ENTIRE_original_stratum_dictionary vertices colors c arity models slotQuery slotCorrect cache valid
  refine ⟨run,execution,unique,good,?_⟩
  intro component observe
  exact (census component observe).trans ((marked_tower_stat_upper_reference_layer_ENTIRE_original_cone_stock vertices colors c _).trans
    (marked_tower_stat_upper_original_cone_stock_ENTIRE_observation vertices marks children ret c _))

/-- Native incremental wacc is exactly the complete physical label
product on EVERY descriptor prefix, with each remaining stock retained. -/
theorem marked_tower_stat_upper_wacc_ENTIRE_prefix_update
    (mu chi phi : Nat) (present : Bool) (rows : List LevelSlotSignature) (signature : LevelSlotSignature) :
    markedTowerLevelLiteralWordLabelProduct mu chi phi present (rows++[signature])=
      markedTowerLevelLiteralWordLabelProduct mu chi phi present rows*
        markedTowerLevelLiteralLabelFactor (mu-(rows.map LevelSlotSignature.markCount).sum)
          (chi-(rows.map LevelSlotSignature.childCount).sum) (phi-(rows.map levelSlotSignatureFiller).sum) signature := by
  induction rows generalizing mu chi phi present with
  | nil => simp [markedTowerLevelLiteralWordLabelProduct]
  | cons first rest ih =>
    rw [List.cons_append,markedTowerLevelLiteralWordLabelProduct,ih,markedTowerLevelLiteralWordLabelProduct]
    simp only [List.map_cons,List.sum_cons,←Nat.sub_sub,Nat.mul_assoc]

theorem marked_tower_stat_upper_wacc_ENTIRE_leaf_scale
    (size mu chi : Nat) (present : Bool) (c : Nat) (rows : List LevelSlotSignature) :
    markedTowerStatUpperLeafCoefficient size mu chi present c rows=
      (markedTowerLevelLiteralWordLabelProduct mu chi (size-mu-chi-bitValue present) present rows : Int)*
        (Factorial c / markedTowerLevelLiteralCounterFactor rows : Nat) := by
  rw [markedTowerStatUpperLeafCoefficient,Int.natCast_mul,Int.mul_comm]

/-- Native all-key getters of the entire fixed-child physical graph
population, including absent keys and explicit zero rows. Scalar mass
is the exact cardinality of the original compressed-key cone fiber. -/
theorem marked_tower_stat_upper_layer_ENTIRE_original_graph_getters
    {K V : Type} {W : Type u} {h : W} (vertices : FiniteListing W) {marks children : W → Prop} {ret : Option W}
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat) (arity : c≤vertices.elements.length-1)
    (models : MarkedTowerStatUpperMemo → Prop)
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<vertices.elements.length-1 → ∀ cache,models cache.memo →
      ∃ queried,slotQuery signature cache=.ok queried ∧
        (∀ component obs,markedTowerStatTableObservation component queried.1 obs=
          weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature)
            (markedTowerStatMappedObserve component obs)) ∧
        (queried.1=[] ↔ markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature=[]) ∧ models queried.2.memo)
    (cache : MarkedTowerStatUpperContext K V) (valid : models cache.memo) :
    ∃ run,markedTowerStatUpperLayer slotQuery (vertices.elements.length-1) (selectionSize vertices.elements marks)
        (selectionSize vertices.elements children) ret.isSome c cache=.ok run ∧
      (run.1.map Prod.fst).Nodup ∧ models run.2.memo ∧
      (∀ wanted component,markedTowerStatResultComponent component (markedTowerStatTableGet wanted run.1)=
        ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
          (fun graph => if levelMarkedGraphConeCount vertices graph=c then
            markedTowerStatLevelObserve component
              (fun key => @ite Int (key=wanted) (Classical.propDecidable _) 1 0)
              (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph) else 0)).sum) ∧
      ∀ wanted,(markedTowerStatTableGet wanted run.1).1=
        (finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret)
          (fun graph => levelMarkedGraphConeCount vertices graph=c ∧
            markedTowerStatLevelCompress (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph)=wanted)⟩ : Int) := by
  obtain ⟨run,source,unique,good,census⟩ := marked_tower_stat_upper_layer_ENTIRE_original_graph_population
    vertices colors c arity models slotQuery slotCorrect cache valid
  have getters : ∀ wanted component,markedTowerStatResultComponent component (markedTowerStatTableGet wanted run.1)=
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
        (fun graph => if levelMarkedGraphConeCount vertices graph=c then
          markedTowerStatLevelObserve component (fun key => @ite Int (key=wanted) (Classical.propDecidable _) 1 0)
            (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph) else 0)).sum := by
    intro wanted component
    rw [marked_tower_stat_upper_ENTIRE_get_observation run.1 unique]
    exact census component _
  refine ⟨run,source,unique,good,getters,?_⟩
  intro wanted
  have scalar := getters wanted none
  simp only [markedTowerStatResultComponent,markedTowerStatLevelObserve,markedTowerStatProfileComponent,Int.one_mul] at scalar
  refine scalar.trans ?_
  have filtered := weighted_subtype_sum_integer (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret)
    (fun graph => levelMarkedGraphConeCount vertices graph=c ∧
      markedTowerStatLevelCompress (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph)=wanted)
    (fun _ => (1 : Int))
  refine Eq.trans ?_ (filtered.symm.trans (finite_listing_ones_integer _))
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  by_cases cone : levelMarkedGraphConeCount vertices graph=c <;>
    by_cases key : markedTowerStatLevelCompress (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph)=wanted <;>
      simp only [cone,key,true_and,false_and,ite_true,ite_false]

theorem marked_tower_stat_upper_layer_ENTIRE_invalid_empty
    {K V : Type}
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (size mu chi : Nat) (present : Bool) (c : Nat) (cache : MarkedTowerStatUpperContext K V)
    (invalid : ¬(mu+chi+bitValue present≤size ∧ c≤size)) :
    markedTowerStatUpperLayer slotQuery size mu chi present c cache=.ok ([],cache) := by
  simp only [markedTowerStatUpperLayer,markedTowerStatUpperTmp,ite_eq_right invalid,markedTowerStatUpperDivideRows]

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u

noncomputable def markedTowerStatKeyFeed {A : Type} : List A → List A → List A
  | [],prior => prior
  | key::keys,prior => markedTowerStatKeyFeed keys (if key∈prior then prior else prior++[key])

theorem marked_tower_stat_key_feed_ENTIRE_append {A : Type} (first second prior : List A) :
    markedTowerStatKeyFeed (first++second) prior=markedTowerStatKeyFeed second (markedTowerStatKeyFeed first prior) := by
  induction first generalizing prior with
  | nil => rfl
  | cons key keys ih => exact ih _

theorem marked_tower_stat_key_feed_ENTIRE_membership {A : Type} (keys prior : List A) (wanted : A) :
    wanted∈markedTowerStatKeyFeed keys prior ↔ wanted∈prior ∨ wanted∈keys := by
  induction keys generalizing prior with
  | nil => simp [markedTowerStatKeyFeed]
  | cons key keys ih =>
    rw [markedTowerStatKeyFeed,ih]
    by_cases present : key∈prior
    · rw [ite_eq_left present]
      simp only [List.mem_cons]
      constructor
      · intro h;rcases h with old | later;exact Or.inl old;exact Or.inr (Or.inr later)
      · intro h
        rcases h with old | equal | later
        · exact Or.inl old
        · exact Or.inl (equal ▸ present)
        · exact Or.inr later
    · rw [ite_eq_right present]
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
      exact or_assoc

theorem marked_tower_stat_key_feed_ENTIRE_coalesced {A : Type} (keys first second : List A) :
    markedTowerStatKeyFeed (markedTowerStatKeyFeed keys first) second=
      markedTowerStatKeyFeed keys (markedTowerStatKeyFeed first second) := by
  induction keys generalizing first second with
  | nil => rfl
  | cons key keys ih =>
    rw [markedTowerStatKeyFeed]
    by_cases present : key∈first
    · rw [ite_eq_left present,ih,markedTowerStatKeyFeed]
      have retained : key∈markedTowerStatKeyFeed first second :=
        (marked_tower_stat_key_feed_ENTIRE_membership first second key).mpr (Or.inr present)
      rw [ite_eq_left retained]
    · rw [ite_eq_right present,ih,markedTowerStatKeyFeed]
      rw [marked_tower_stat_key_feed_ENTIRE_append]
      rfl

theorem marked_tower_stat_table_add_ENTIRE_key_order
    {A : Type} (key : A) (value : MarkedTowerStatResultValue) (scale : Int) (table : MarkedTowerStatTable A) :
    (markedTowerStatTableAdd key value scale table).map Prod.fst=
      if key∈table.map Prod.fst then table.map Prod.fst else table.map Prod.fst++[key] := by
  induction table with
  | nil => simp [markedTowerStatTableAdd]
  | cons entry entries ih =>
    by_cases same : entry.1=key
    · simp [markedTowerStatTableAdd,same]
    · rw [markedTowerStatTableAdd,ite_eq_right same,List.map_cons,ih]
      by_cases present : key∈entries.map Prod.fst <;> simp [Ne.symm same,present]

theorem marked_tower_stat_accumulate_ENTIRE_key_order
    {A : Type} (scale : Int) (rows prior : MarkedTowerStatTable A) :
    (markedTowerStatTableAccumulate scale rows prior).map Prod.fst=
      markedTowerStatKeyFeed (rows.map Prod.fst) (prior.map Prod.fst) := by
  induction rows generalizing prior with
  | nil => rfl
  | cons entry entries ih =>
    rw [markedTowerStatTableAccumulate,ih,marked_tower_stat_table_add_ENTIRE_key_order]
    rfl

theorem marked_tower_stat_table_ENTIRE_exact_ordered_ext
    {A : Type} (first second : MarkedTowerStatTable A)
    (keys : first.map Prod.fst=second.map Prod.fst)
    (firstUnique : (first.map Prod.fst).Nodup) (secondUnique : (second.map Prod.fst).Nodup)
    (observations : ∀ component observe,markedTowerStatTableObservation component first observe=
      markedTowerStatTableObservation component second observe) : first=second := by
  induction first generalizing second with
  | nil =>
    cases second with
    | nil => rfl
    | cons entry entries => cases keys
  | cons entry entries ih =>
    cases second with
    | nil => cases keys
    | cons other others =>
      have eqs := List.cons.inj keys
      have values : ∀ component,markedTowerStatResultComponent component entry.2=markedTowerStatResultComponent component other.2 := by
        intro component
        have left := marked_tower_stat_upper_table_ENTIRE_entry_observation (entry::entries) firstUnique entry List.mem_cons_self component
        have right := marked_tower_stat_upper_table_ENTIRE_entry_observation (other::others) secondUnique other List.mem_cons_self component
        rw [←eqs.1] at right
        exact left.symm.trans ((observations component _).trans right)
      have value : entry.2=other.2 := Prod.ext (values none) (Prod.ext (values (some false)) (values (some true)))
      have same : entry=other := Prod.ext eqs.1 value
      subst other
      apply congrArg (fun rest => entry::rest)
      apply ih others eqs.2 (List.nodup_cons.mp firstUnique).2 (List.nodup_cons.mp secondUnique).2
      intro component observe
      have counted := observations component observe
      change markedTowerStatResultComponent component entry.2*observe entry.1+markedTowerStatTableObservation component entries observe=
        markedTowerStatResultComponent component entry.2*observe entry.1+markedTowerStatTableObservation component others observe at counted
      omega

/-- Exact coalescing/merging law. Both key order and explicit zero
writes are retained, for arbitrary signed scalars and values. -/
theorem marked_tower_stat_accumulate_ENTIRE_coalesced_fusion
    {A : Type} (outer inner : Int) (rows prior : MarkedTowerStatTable A) (unique : (prior.map Prod.fst).Nodup) :
    markedTowerStatTableAccumulate outer (markedTowerStatTableAccumulate inner rows []) prior=
      markedTowerStatTableAccumulate (outer*inner) rows prior := by
  apply marked_tower_stat_table_ENTIRE_exact_ordered_ext
  · rw [marked_tower_stat_accumulate_ENTIRE_key_order,marked_tower_stat_accumulate_ENTIRE_key_order,
      marked_tower_stat_accumulate_ENTIRE_key_order,marked_tower_stat_key_feed_ENTIRE_coalesced]
    rfl
  · exact marked_tower_stat_upper_accumulate_ENTIRE_unique _ _ prior unique
  · exact marked_tower_stat_upper_accumulate_ENTIRE_unique _ _ prior unique
  · intro component observe
    rw [marked_tower_stat_upper_accumulate_ENTIRE_observation,marked_tower_stat_upper_accumulate_ENTIRE_observation,
      marked_tower_stat_upper_accumulate_ENTIRE_observation]
    change _+outer*(0+inner*_) = _
    rw [Int.zero_add,Int.mul_assoc]

theorem marked_tower_stat_accumulate_ENTIRE_append
    {A : Type} (scale : Int) (first second prior : MarkedTowerStatTable A) :
    markedTowerStatTableAccumulate scale (first++second) prior=
      markedTowerStatTableAccumulate scale second (markedTowerStatTableAccumulate scale first prior) := by
  induction first generalizing prior with
  | nil => rfl
  | cons entry entries ih => exact ih _

noncomputable def markedTowerStatLeafEvents (required : Nat) (present : Bool)
    (slots : MarkedTowerStatTable MarkedTowerStatMappedKey) (assembly : MarkedTowerStatSolveTable) :
    MarkedTowerStatTable MarkedTowerStatLevelKey :=
  assembly.flatMap (fun row => if MarkedTowerStatLeafAccepted required present row.1 then
    slots.map (fun entry => (markedTowerStatLeafKey present row.1 entry.1,markedTowerStatUpperMul entry.2 row.2)) else [])

theorem marked_tower_stat_leaf_slots_ENTIRE_events
    (present : Bool) (assembly : MarkedTowerStatSolveKey×MarkedTowerStatResultValue) (scale : Int)
    (slots : MarkedTowerStatTable MarkedTowerStatMappedKey) (prior : MarkedTowerStatTable MarkedTowerStatLevelKey) :
    markedTowerStatLeafSlots present assembly scale slots prior=
      markedTowerStatTableAccumulate scale
        (slots.map (fun entry => (markedTowerStatLeafKey present assembly.1 entry.1,markedTowerStatUpperMul entry.2 assembly.2))) prior := by
  induction slots generalizing prior with
  | nil => rfl
  | cons entry entries ih => exact ih _

theorem marked_tower_stat_leaf_rows_ENTIRE_events
    (required : Nat) (present : Bool) (slots : MarkedTowerStatTable MarkedTowerStatMappedKey) (scale : Int)
    (assembly : MarkedTowerStatSolveTable) (prior : MarkedTowerStatTable MarkedTowerStatLevelKey) :
    markedTowerStatLeafRows required present slots scale assembly prior=
      markedTowerStatTableAccumulate scale (markedTowerStatLeafEvents required present slots assembly) prior := by
  induction assembly generalizing prior with
  | nil => rfl
  | cons row rows ih =>
    by_cases accepted : MarkedTowerStatLeafAccepted required present row.1
    · rw [markedTowerStatLeafRows,ite_eq_left accepted,ih,marked_tower_stat_leaf_slots_ENTIRE_events]
      unfold markedTowerStatLeafEvents
      rw [List.flatMap_cons,ite_eq_left accepted,marked_tower_stat_accumulate_ENTIRE_append]
    · rw [markedTowerStatLeafRows,ite_eq_right accepted,ih]
      unfold markedTowerStatLeafEvents
      rw [List.flatMap_cons,ite_eq_right accepted,List.nil_append]

theorem marked_tower_stat_leaf_rows_ENTIRE_accumulator_fusion
    (required : Nat) (present : Bool) (slots : MarkedTowerStatTable MarkedTowerStatMappedKey) (scale : Int)
    (assembly : MarkedTowerStatSolveTable) (prior : MarkedTowerStatTable MarkedTowerStatLevelKey) (unique : (prior.map Prod.fst).Nodup) :
    markedTowerStatLeafRows required present slots scale assembly prior=
      markedTowerStatTableAccumulate scale (markedTowerStatLeafRows required present slots 1 assembly []) prior := by
  rw [marked_tower_stat_leaf_rows_ENTIRE_events,marked_tower_stat_leaf_rows_ENTIRE_events,
    marked_tower_stat_accumulate_ENTIRE_coalesced_fusion scale 1 _ prior unique,Int.mul_one]

/-- Native leaf in-place accumulation is exactly replay of its unit
leaf table, including key order, signed zeros and the FULL cache return.
This is an operational equality even on every source-error branch. -/
theorem marked_tower_stat_leaf_source_ENTIRE_accumulator_fusion
    {K V : Type} (c ff allowed required : Nat) (present : Bool)
    (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey)) (scale : Int)
    (prior : MarkedTowerStatTable MarkedTowerStatLevelKey) (cache : MarkedTowerModesContext K V) (unique : (prior.map Prod.fst).Nodup) :
    markedTowerStatLeafSource c ff allowed required present slots scale prior cache=
      match markedTowerStatLeafSource c ff allowed required present slots 1 [] cache with
      | .error payload => .error payload
      | .ok run => .ok (markedTowerStatTableAccumulate scale run.1 prior,run.2) := by
  cases source : markedTowerModesSource false true c ff allowed present cache with
  | error payload => simp only [markedTowerStatLeafSource,source]
  | ok run =>
    simp only [markedTowerStatLeafSource,source]
    rw [marked_tower_stat_leaf_rows_ENTIRE_accumulator_fusion _ _ _ _ _ prior unique]

noncomputable def markedTowerStatUpperLeafAt {K V : Type}
    (rows : List LevelSlotSignature) (size : Nat) (present : Bool)
    (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey)) (scale : Int)
    (prior : MarkedTowerStatTable MarkedTowerStatLevelKey) (cache : MarkedTowerStatUpperContext K V) :
    Except MarkedTowerStatRawFFError (MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V) :=
  match markedTowerStatLeafSource rows.length size (markedTowerLevelLiteralMaskPair rows).1
    (markedTowerLevelLiteralPackedMask (rows.map LevelSlotSignature.absorbed)) present slots scale prior cache.source with
  | .error payload => .error payload
  | .ok run => .ok (run.1,{cache with source:=run.2})

theorem marked_tower_stat_upper_leaf_at_ENTIRE_stream_fusion
    {K V : Type} (rows : List LevelSlotSignature) (size : Nat) (present : Bool)
    (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey)) (scale : Int)
    (prior : MarkedTowerStatTable MarkedTowerStatLevelKey) (cache : MarkedTowerStatUpperContext K V) (unique : (prior.map Prod.fst).Nodup) :
    markedTowerStatUpperLeafAt rows size present slots scale prior cache=
      match markedTowerStatUpperLeaf rows size present slots cache with
      | .error payload => .error payload
      | .ok run => .ok (markedTowerStatTableAccumulate scale run.1 prior,run.2) := by
  unfold markedTowerStatUpperLeafAt
  rw [marked_tower_stat_leaf_source_ENTIRE_accumulator_fusion _ _ _ _ _ _ scale prior cache.source unique]
  cases source : markedTowerStatLeafSource rows.length size (markedTowerLevelLiteralMaskPair rows).1
    (markedTowerLevelLiteralPackedMask (rows.map LevelSlotSignature.absorbed)) present slots 1 [] cache.source with
  | error payload => simp only [source,markedTowerStatUpperLeaf]
  | ok run => simp only [source,markedTowerStatUpperLeaf]

theorem marked_tower_stat_leaf_accumulate_ENTIRE_append
    (coefficient : List LevelSlotSignature → Int) (first second : List MarkedTowerStatExecutedLeaf)
    (prior : MarkedTowerStatTable MarkedTowerStatLevelKey) :
    markedTowerStatLeafAccumulate coefficient (first++second) prior=
      markedTowerStatLeafAccumulate coefficient second (markedTowerStatLeafAccumulate coefficient first prior) := by
  induction first generalizing prior with
  | nil => rfl
  | cons leaf leaves ih => exact ih _

noncomputable def markedTowerStatStateFold {A Cache : Type}
    (visit : A → MarkedTowerStatTable MarkedTowerStatLevelKey → Cache → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatLevelKey×Cache)) :
    List A → MarkedTowerStatTable MarkedTowerStatLevelKey → Cache → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatLevelKey×Cache)
  | [],prior,cache => .ok (prior,cache)
  | a::rest,prior,cache => match visit a prior cache with
    | .error payload => .error payload
    | .ok first => markedTowerStatStateFold visit rest first.1 first.2

theorem marked_tower_stat_state_fold_ENTIRE_stream_fusion
    {A Cache : Type} (coefficient : List LevelSlotSignature → Int)
    (stream : A → Cache → Except MarkedTowerStatRawFFError (List MarkedTowerStatExecutedLeaf×Cache))
    (visit : A → MarkedTowerStatTable MarkedTowerStatLevelKey → Cache → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatLevelKey×Cache))
    (xs : List A)
    (same : ∀ a∈xs,∀ prior cache,(prior.map Prod.fst).Nodup → visit a prior cache=
      match stream a cache with
      | .error payload => .error payload
      | .ok run => .ok (markedTowerStatLeafAccumulate coefficient run.1 prior,run.2))
    (prior : MarkedTowerStatTable MarkedTowerStatLevelKey) (cache : Cache) (unique : (prior.map Prod.fst).Nodup) :
    markedTowerStatStateFold visit xs prior cache=
      match markedTowerStatStateFlatMap stream xs cache with
      | .error payload => .error payload
      | .ok run => .ok (markedTowerStatLeafAccumulate coefficient run.1 prior,run.2) := by
  induction xs generalizing prior cache with
  | nil => rfl
  | cons a rest ih =>
    rw [markedTowerStatStateFold,same a List.mem_cons_self prior cache unique,markedTowerStatStateFlatMap]
    cases found : stream a cache with
    | error payload => rfl
    | ok first =>
      dsimp only
      rw [ih (fun b member => same b (List.mem_cons_of_mem a member)) _ _
        (marked_tower_stat_upper_leaves_ENTIRE_unique coefficient first.1 prior unique)]
      cases later : markedTowerStatStateFlatMap stream rest first.2 with
      | error payload => rfl
      | ok later =>
        dsimp only
        rw [marked_tower_stat_leaf_accumulate_ENTIRE_append]

/-- The actual accumulator is mutated immediately at each accepted
leaf. Queries see the cache returned by the preceding native branch. -/
noncomputable def markedTowerStatUpperAccDFS {K V : Type}
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (coefficient : List LevelSlotSignature → Int) :
    Nat → Nat → Nat → Nat → Nat → Bool → Option LevelSlotSignature →
      List LevelSlotSignature → List (MarkedTowerStatTable MarkedTowerStatMappedKey) →
      MarkedTowerStatTable MarkedTowerStatLevelKey → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
        (MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V)
  | 0,size,mu,chi,phi,present,_,rows,slots,prior,cache =>
      if mu=0 ∧ chi=0 ∧ size-bitValue present=phi then
        markedTowerStatUpperLeafAt rows size present slots (coefficient rows) prior cache
      else .ok (prior,cache)
  | left+1,size,mu,chi,phi,present,previous,rows,slots,prior,cache =>
      markedTowerStatStateFold (fun signature acc current =>
        match slotQuery signature current with
        | .error payload => .error payload
        | .ok queried => if queried.1=[] then .ok (acc,queried.2) else
          markedTowerStatUpperAccDFS slotQuery coefficient left (size-signature.size)
            (mu-signature.markCount) (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
            (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)
            (rows++[signature]) (slots++[queried.1]) acc queried.2)
        (markedTowerLevelLiteralSourceSteps size mu chi phi present previous) prior cache

/-- Literal equality of entire accumulator/cache states, including
errors, order and zero rows, without a graph/count/child-correctness premise. -/
theorem marked_tower_stat_upper_acc_DFS_ENTIRE_stream_fusion
    {K V : Type}
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (coefficient : List LevelSlotSignature → Int) (left size mu chi phi : Nat) (present : Bool)
    (previous : Option LevelSlotSignature) (rows : List LevelSlotSignature)
    (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey))
    (prior : MarkedTowerStatTable MarkedTowerStatLevelKey) (cache : MarkedTowerStatUpperContext K V)
    (unique : (prior.map Prod.fst).Nodup) :
    markedTowerStatUpperAccDFS slotQuery coefficient left size mu chi phi present previous rows slots prior cache=
      match markedTowerStatUpperDFS slotQuery left size mu chi phi present previous rows slots cache with
      | .error payload => .error payload
      | .ok run => .ok (markedTowerStatLeafAccumulate coefficient run.1 prior,run.2) := by
  induction left generalizing size mu chi phi present previous rows slots prior cache with
  | zero =>
    by_cases terminal : mu=0 ∧ chi=0 ∧ size-bitValue present=phi
    · rw [markedTowerStatUpperAccDFS,ite_eq_left terminal,markedTowerStatUpperDFS,ite_eq_left terminal,
        marked_tower_stat_upper_leaf_at_ENTIRE_stream_fusion _ _ _ _ _ prior cache unique]
      cases source : markedTowerStatUpperLeaf rows size present slots cache with
      | error payload => rfl
      | ok run => rfl
    · rw [markedTowerStatUpperAccDFS,ite_eq_right terminal,markedTowerStatUpperDFS,ite_eq_right terminal]
      rfl
  | succ left ih =>
    let steps := markedTowerLevelLiteralSourceSteps size mu chi phi present previous
    let stream : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
        (List MarkedTowerStatExecutedLeaf×MarkedTowerStatUpperContext K V) := fun signature current =>
      match slotQuery signature current with
      | .error payload => .error payload
      | .ok queried => if queried.1=[] then .ok ([],queried.2) else
          markedTowerStatUpperDFS slotQuery left (size-signature.size)
            (mu-signature.markCount) (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
            (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)
            (rows++[signature]) (slots++[queried.1]) queried.2
    let visit : LevelSlotSignature → MarkedTowerStatTable MarkedTowerStatLevelKey → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
        (MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V) := fun signature acc current =>
      match slotQuery signature current with
      | .error payload => .error payload
      | .ok queried => if queried.1=[] then .ok (acc,queried.2) else
          markedTowerStatUpperAccDFS slotQuery coefficient left (size-signature.size)
            (mu-signature.markCount) (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
            (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)
            (rows++[signature]) (slots++[queried.1]) acc queried.2
    change markedTowerStatStateFold visit steps prior cache=
      match markedTowerStatStateFlatMap stream steps cache with
      | .error payload => .error payload
      | .ok run => .ok (markedTowerStatLeafAccumulate coefficient run.1 prior,run.2)
    have hypotheses : ∀ signature∈steps,∀ acc current,(acc.map Prod.fst).Nodup → visit signature acc current=
        match stream signature current with
        | .error payload => .error payload
        | .ok run => .ok (markedTowerStatLeafAccumulate coefficient run.1 acc,run.2) := by
      intro signature member acc current distinct
      dsimp only [visit,stream]
      cases query : slotQuery signature current with
      | error payload => rfl
      | ok queried =>
        dsimp only
        by_cases empty : queried.1=[]
        · rw [ite_eq_left empty,ite_eq_left empty]
          rfl
        · rw [ite_eq_right empty,ite_eq_right empty]
          exact ih _ _ _ _ _ _ _ _ _ _ distinct
    have fusion := marked_tower_stat_state_fold_ENTIRE_stream_fusion coefficient stream visit steps (by
      intro signature member acc current distinct
      have equality := hypotheses signature member acc current distinct
      cases hit : stream signature current with
      | error payload => simpa only [hit] using equality
      | ok run => simpa only [hit] using equality) prior cache unique
    cases source : markedTowerStatStateFlatMap stream steps cache with
    | error payload => simpa only [source] using fusion
    | ok run => simpa only [source] using fusion

theorem marked_tower_stat_state_fold_ENTIRE_congr
    {A Cache : Type}
    (first second : A → MarkedTowerStatTable MarkedTowerStatLevelKey → Cache → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatLevelKey×Cache))
    (xs : List A) (same : ∀ a∈xs,∀ prior cache,first a prior cache=second a prior cache)
    (prior : MarkedTowerStatTable MarkedTowerStatLevelKey) (cache : Cache) :
    markedTowerStatStateFold first xs prior cache=markedTowerStatStateFold second xs prior cache := by
  induction xs generalizing prior cache with
  | nil => rfl
  | cons a rest ih =>
    rw [markedTowerStatStateFold,markedTowerStatStateFold,same a List.mem_cons_self]
    cases hit : second a prior cache with
    | error payload => rfl
    | ok run => exact ih (fun b member => same b (List.mem_cons_of_mem a member)) run.1 run.2

noncomputable def markedTowerStatUpperLiteralLeaf {K V : Type}
    (c size embedded required : Nat) (present : Bool)
    (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey)) (scale : Int)
    (prior : MarkedTowerStatTable MarkedTowerStatLevelKey) (cache : MarkedTowerStatUpperContext K V) :
    Except MarkedTowerStatRawFFError (MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V) :=
  match markedTowerStatLeafSource c size embedded required present slots scale prior cache.source with
  | .error payload => .error payload
  | .ok run => .ok (run.1,{cache with source:=run.2})

/-- Literal source recursion: c is fixed, wacc is updated at each
step, BOTH masks use native OR/shift updates, and acc mutates at each leaf. -/
noncomputable def markedTowerStatUpperWaccDFS {K V : Type}
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V)) (c : Nat) :
    Nat → Nat → Nat → Nat → Nat → Bool → Option LevelSlotSignature →
      List LevelSlotSignature → List (MarkedTowerStatTable MarkedTowerStatMappedKey) → Nat → Nat → Nat →
      MarkedTowerStatTable MarkedTowerStatLevelKey → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
        (MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V)
  | 0,size,mu,chi,phi,present,_,rows,slots,embedded,required,wacc,prior,cache =>
      if mu=0 ∧ chi=0 ∧ size-bitValue present=phi then
        markedTowerStatUpperLiteralLeaf c size embedded required present slots
          ((wacc : Int)*(Factorial c / markedTowerLevelLiteralCounterFactor rows : Nat)) prior cache
      else .ok (prior,cache)
  | left+1,size,mu,chi,phi,present,previous,rows,slots,embedded,required,wacc,prior,cache =>
      markedTowerStatStateFold (fun signature acc current =>
        match slotQuery signature current with
        | .error payload => .error payload
        | .ok queried => if queried.1=[] then .ok (acc,queried.2) else
          markedTowerStatUpperWaccDFS slotQuery c left (size-signature.size)
            (mu-signature.markCount) (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
            (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)
            (rows++[signature]) (slots++[queried.1])
            (embedded ||| (bitValue (levelSlotRootMarkFlag signature.rootColor || levelSlotRootChildFlag signature.rootColor) <<< rows.length))
            (required ||| (bitValue signature.absorbed <<< rows.length))
            (wacc*markedTowerLevelLiteralLabelFactor mu chi phi signature) acc queried.2)
        (markedTowerLevelLiteralSourceSteps size mu chi phi present previous) prior cache

/-- Exact operational normalization of source wacc, both masks, fixed c,
all residual label stocks and the in-place accumulator. No child-census
or graph grammar premise is needed for this equality. -/
theorem marked_tower_stat_upper_wacc_DFS_ENTIRE_accumulator_execution
    {K V : Type}
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (originalSize originalMu originalChi : Nat) (originalReturn : Bool) (c : Nat)
    (left size mu chi phi : Nat) (present : Bool) (previous : Option LevelSlotSignature)
    (rows : List LevelSlotSignature) (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey))
    (embedded required wacc : Nat) (prior : MarkedTowerStatTable MarkedTowerStatLevelKey) (cache : MarkedTowerStatUpperContext K V)
    (count : rows.length+left=c)
    (marks : mu=originalMu-(rows.map LevelSlotSignature.markCount).sum)
    (children : chi=originalChi-(rows.map LevelSlotSignature.childCount).sum)
    (frees : phi=(originalSize-originalMu-originalChi-bitValue originalReturn)-(rows.map levelSlotSignatureFiller).sum)
    (weight : wacc=markedTowerLevelLiteralWordLabelProduct originalMu originalChi
      (originalSize-originalMu-originalChi-bitValue originalReturn) originalReturn rows)
    (masks : (embedded,required)=markedTowerLevelLiteralMaskPair rows) :
    markedTowerStatUpperWaccDFS slotQuery c left size mu chi phi present previous rows slots embedded required wacc prior cache=
      markedTowerStatUpperAccDFS slotQuery (markedTowerStatUpperLeafCoefficient originalSize originalMu originalChi originalReturn c)
        left size mu chi phi present previous rows slots prior cache := by
  induction left generalizing size mu chi phi present previous rows slots embedded required wacc prior cache with
  | zero =>
    have actualCount : c=rows.length := by omega
    have embeddedSame : embedded=(markedTowerLevelLiteralMaskPair rows).1 := congrArg Prod.fst masks
    have requiredSame : required=(markedTowerLevelLiteralMaskPair rows).2 := congrArg Prod.snd masks
    by_cases terminal : mu=0 ∧ chi=0 ∧ size-bitValue present=phi
    · rw [markedTowerStatUpperWaccDFS,ite_eq_left terminal,markedTowerStatUpperAccDFS,ite_eq_left terminal,
        actualCount,embeddedSame,requiredSame,weight,marked_tower_stat_upper_wacc_ENTIRE_leaf_scale]
      rfl
    · rw [markedTowerStatUpperWaccDFS,ite_eq_right terminal,markedTowerStatUpperAccDFS,ite_eq_right terminal]
  | succ left ih =>
    rw [markedTowerStatUpperWaccDFS,markedTowerStatUpperAccDFS]
    apply marked_tower_stat_state_fold_ENTIRE_congr
    intro signature member acc current
    cases query : slotQuery signature current with
    | error payload => rfl
    | ok queried =>
      dsimp only
      by_cases empty : queried.1=[]
      · rw [ite_eq_left empty,ite_eq_left empty]
      · rw [ite_eq_right empty,ite_eq_right empty]
        have nextCount : (rows++[signature]).length+left=c := by simp only [List.length_append,List.length_cons,List.length_nil] ;omega
        have nextMarks : mu-signature.markCount=originalMu-((rows++[signature]).map LevelSlotSignature.markCount).sum := by
          simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
          omega
        have nextChildren : chi-signature.childCount=originalChi-((rows++[signature]).map LevelSlotSignature.childCount).sum := by
          simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
          omega
        have nextFrees : phi-levelSlotSignatureFiller signature=(originalSize-originalMu-originalChi-bitValue originalReturn)-
            ((rows++[signature]).map levelSlotSignatureFiller).sum := by
          simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
          omega
        have nextWeight : wacc*markedTowerLevelLiteralLabelFactor mu chi phi signature=
            markedTowerLevelLiteralWordLabelProduct originalMu originalChi
              (originalSize-originalMu-originalChi-bitValue originalReturn) originalReturn (rows++[signature]) := by
          rw [weight,marked_tower_stat_upper_wacc_ENTIRE_prefix_update,←marks,←children,←frees]
        have nextMasks : (embedded ||| (bitValue (levelSlotRootMarkFlag signature.rootColor || levelSlotRootChildFlag signature.rootColor) <<< rows.length),
            required ||| (bitValue signature.absorbed <<< rows.length))=markedTowerLevelLiteralMaskPair (rows++[signature]) := by
          rw [marked_tower_level_literal_masks_ENTIRE_source_append,←congrArg Prod.fst masks,←congrArg Prod.snd masks]
        exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ nextCount nextMarks nextChildren nextFrees nextWeight nextMasks

noncomputable def markedTowerStatUpperNativeTmp {K V : Type}
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (size mu chi : Nat) (present : Bool) (c : Nat) (cache : MarkedTowerStatUpperContext K V) :
    Except MarkedTowerStatRawFFError (MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V) :=
  if mu+chi+bitValue present≤size ∧ c≤size then
    markedTowerStatUpperWaccDFS slotQuery c c size mu chi (size-mu-chi-bitValue present) present none [] [] 0 0 1 [] cache
  else .ok ([],cache)

theorem marked_tower_stat_upper_native_tmp_ENTIRE_stream_execution
    {K V : Type}
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (size mu chi : Nat) (present : Bool) (c : Nat) (cache : MarkedTowerStatUpperContext K V) :
    markedTowerStatUpperNativeTmp slotQuery size mu chi present c cache=
      markedTowerStatUpperTmp slotQuery size mu chi present c cache := by
  unfold markedTowerStatUpperNativeTmp markedTowerStatUpperTmp
  by_cases legal : mu+chi+bitValue present≤size ∧ c≤size
  · rw [ite_eq_left legal,ite_eq_left legal,
      marked_tower_stat_upper_wacc_DFS_ENTIRE_accumulator_execution slotQuery size mu chi present c c size mu chi
        (size-mu-chi-bitValue present) present none [] [] 0 0 1 [] cache
        (by simp) (by simp) (by simp) (by simp) rfl rfl,
      marked_tower_stat_upper_acc_DFS_ENTIRE_stream_fusion slotQuery _ c size mu chi (size-mu-chi-bitValue present)
        present none [] [] [] cache List.nodup_nil] <;> rfl
  · rw [ite_eq_right legal,ite_eq_right legal]

noncomputable def markedTowerStatUpperNativeLayer {K V : Type}
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (size mu chi : Nat) (present : Bool) (c : Nat) (cache : MarkedTowerStatUpperContext K V) :
    Except MarkedTowerStatUpperError (MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V) :=
  match markedTowerStatUpperNativeTmp slotQuery size mu chi present c cache with
  | .error payload => .error (.inl payload)
  | .ok run => match markedTowerStatUpperDivideRows (Factorial c : Int) run.1 [] with
    | .error key => .error (.inr ((size,mu,chi,present),c,key))
    | .ok table => .ok (table,run.2)

theorem marked_tower_stat_upper_native_layer_ENTIRE_literal_execution
    {K V : Type}
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (size mu chi : Nat) (present : Bool) (c : Nat) (cache : MarkedTowerStatUpperContext K V) :
    markedTowerStatUpperNativeLayer slotQuery size mu chi present c cache=
      markedTowerStatUpperLayer slotQuery size mu chi present c cache := by
  unfold markedTowerStatUpperNativeLayer
  rw [marked_tower_stat_upper_native_tmp_ENTIRE_stream_execution]
  rfl

/-- The literal in-place source inherits the ENTIRE original
physical census and assertions, with its actual cache state retained. -/
theorem marked_tower_stat_upper_native_layer_ENTIRE_original_stratum_dictionary
    {K V : Type} {W : Type u} {h : W} (vertices : FiniteListing W) {marks children : W → Prop} {ret : Option W}
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat) (arity : c≤vertices.elements.length-1)
    (models : MarkedTowerStatUpperMemo → Prop)
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<vertices.elements.length-1 → ∀ cache,models cache.memo →
      ∃ queried,slotQuery signature cache=.ok queried ∧
        (∀ component obs,markedTowerStatTableObservation component queried.1 obs=
          weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature)
            (markedTowerStatMappedObserve component obs)) ∧
        (queried.1=[] ↔ markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature=[]) ∧ models queried.2.memo)
    (cache : MarkedTowerStatUpperContext K V) (valid : models cache.memo) :
    ∃ tmp run,
      markedTowerStatUpperNativeTmp slotQuery (vertices.elements.length-1) (selectionSize vertices.elements marks)
        (selectionSize vertices.elements children) ret.isSome c cache=.ok tmp ∧
      (∀ entry∈tmp.1,∀ component,markedTowerStatResultComponent component entry.2%(Factorial c : Int)=0) ∧
      markedTowerStatUpperNativeLayer slotQuery (vertices.elements.length-1) (selectionSize vertices.elements marks)
        (selectionSize vertices.elements children) ret.isSome c cache=.ok run ∧
      run.2=tmp.2 ∧ (run.1.map Prod.fst).Nodup ∧ models run.2.memo ∧
      ∀ component observe,markedTowerStatTableObservation component run.1 observe=
        weightedTableObservation (markedTowerRawQuotientTable (Factorial c)
          (markedTowerRefinedPrunedColdTmp markedTowerRefinedPrunedColdValue (vertices.elements.length-1)
            (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome c))
          (markedTowerStatLevelObserve component observe) := by
  simpa only [marked_tower_stat_upper_native_tmp_ENTIRE_stream_execution,
    marked_tower_stat_upper_native_layer_ENTIRE_literal_execution] using
    marked_tower_stat_upper_layer_ENTIRE_original_stratum_dictionary vertices colors c arity models slotQuery slotCorrect cache valid

/-- The literal in-place source inherits the ENTIRE original
physical census and assertions, with its actual cache state retained. -/
theorem marked_tower_stat_upper_native_layer_ENTIRE_original_graph_getters
    {K V : Type} {W : Type u} {h : W} (vertices : FiniteListing W) {marks children : W → Prop} {ret : Option W}
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat) (arity : c≤vertices.elements.length-1)
    (models : MarkedTowerStatUpperMemo → Prop)
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<vertices.elements.length-1 → ∀ cache,models cache.memo →
      ∃ queried,slotQuery signature cache=.ok queried ∧
        (∀ component obs,markedTowerStatTableObservation component queried.1 obs=
          weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature)
            (markedTowerStatMappedObserve component obs)) ∧
        (queried.1=[] ↔ markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature=[]) ∧ models queried.2.memo)
    (cache : MarkedTowerStatUpperContext K V) (valid : models cache.memo) :
    ∃ run,markedTowerStatUpperNativeLayer slotQuery (vertices.elements.length-1) (selectionSize vertices.elements marks)
        (selectionSize vertices.elements children) ret.isSome c cache=.ok run ∧
      (run.1.map Prod.fst).Nodup ∧ models run.2.memo ∧
      (∀ wanted component,markedTowerStatResultComponent component (markedTowerStatTableGet wanted run.1)=
        ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
          (fun graph => if levelMarkedGraphConeCount vertices graph=c then
            markedTowerStatLevelObserve component
              (fun key => @ite Int (key=wanted) (Classical.propDecidable _) 1 0)
              (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph) else 0)).sum) ∧
      ∀ wanted,(markedTowerStatTableGet wanted run.1).1=
        (finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret)
          (fun graph => levelMarkedGraphConeCount vertices graph=c ∧
            markedTowerStatLevelCompress (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph)=wanted)⟩ : Int) := by
  simpa only [marked_tower_stat_upper_native_tmp_ENTIRE_stream_execution,
    marked_tower_stat_upper_native_layer_ENTIRE_literal_execution] using
    marked_tower_stat_upper_layer_ENTIRE_original_graph_getters vertices colors c arity models slotQuery slotCorrect cache valid

theorem marked_tower_stat_upper_native_layer_ENTIRE_invalid_empty
    {K V : Type}
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (size mu chi : Nat) (present : Bool) (c : Nat) (cache : MarkedTowerStatUpperContext K V)
    (invalid : ¬(mu+chi+bitValue present≤size ∧ c≤size)) :
    markedTowerStatUpperNativeLayer slotQuery size mu chi present c cache=.ok ([],cache) := by
  rw [marked_tower_stat_upper_native_layer_ENTIRE_literal_execution]
  exact marked_tower_stat_upper_layer_ENTIRE_invalid_empty slotQuery size mu chi present c cache invalid

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u

/-- Precisely the local population and nonempty root-color conditions
that the actual source's slot generator supplies. -/
def MarkedTowerStatSlotEligible (signature : LevelSlotSignature) : Prop :=
  0<signature.size ∧ signature.markCount+signature.childCount+bitValue signature.absorbed≤signature.size ∧
    0<levelSlotRootChoiceCount signature.rootColor signature.markCount signature.childCount (levelSlotSignatureFiller signature)

theorem marked_tower_stat_slot_ENTIRE_source_eligible
    (size mu chi phi : Nat) (present : Bool) (previous : Option LevelSlotSignature)
    (signature : LevelSlotSignature) (member : signature∈markedTowerLevelLiteralSourceSteps size mu chi phi present previous) :
    MarkedTowerStatSlotEligible signature := by
  have step := (marked_tower_level_literal_slot_types_ENTIRE_membership size mu chi present signature).mp (List.mem_filter.mp member).1
  exact ⟨step.1,step.2.2.2.2.1,step.2.2.2.2.2.2⟩

theorem marked_tower_stat_slot_ENTIRE_child_physical_budget
    (signature : LevelSlotSignature) (eligible : MarkedTowerStatSlotEligible signature) :
    levelSlotRecursiveMarkBudget signature+levelSlotRecursiveChildBudget signature+bitValue signature.absorbed≤signature.size-1 ∧
    ((levelSlotRecursiveMarkBudget signature : Nat) : Int)=(signature.markCount : Int)-(bitValue (levelSlotRootMarkFlag signature.rootColor) : Int) ∧
    ((levelSlotRecursiveChildBudget signature : Nat) : Int)=(signature.childCount : Int)-(bitValue (levelSlotRootChildFlag signature.rootColor) : Int) := by
  rcases eligible with ⟨positive,population,entry⟩
  cases color : signature.rootColor <;>
    simp only [levelSlotRecursiveMarkBudget,levelSlotRecursiveChildBudget,color,levelSlotRootMarkFlag,
      levelSlotRootChildFlag,levelSlotRootChoiceCount,levelSlotSignatureFiller,bitValue] at * <;> omega

/-- A genuine original-domain graph for EVERY legal independent label
stock. Its physical return remains an actual distinct, nonmarked label. -/
noncomputable def markedTowerStatOriginalStar
    {W : Type u} {h : W} (vertices : FiniteListing W) {marks children : W → Prop} {ret : Option W}
    (colors : LevelSlotColorSpec h marks children ret) : LevelMarkedFlatGraph W h (fun a => marks a ∨ children a) ret := by
  let tree := starParentTree h
  refine ⟨doubledTree tree,?_,?_,doubled_tree_strong tree,?_,doubled_tree_loopless tree,?_,?_⟩
  · intro a selected
    exact selected.elim (colors.markNonroot a) (colors.childNonroot a)
  · intro r returned
    have proper := colors.properReturn r returned
    exact ⟨Ne.symm proper.1,fun selected => selected.elim proper.2.1 proper.2.2⟩
  · intro a b edge path
    rcases edge.2.2 with first | second
    · exact edge.1 first.2
    · exact edge.2.1 second.2
  · intro a selected
    exact doubled_tree_everywhere tree vertices.elements vertices.complete a
  · intro r returned
    have proper := colors.properReturn r returned
    let center : {v : W // v≠r} := ⟨h,Ne.symm proper.1⟩
    have enter : ∀ v : {v : W // v≠r},Reach (inducedRelation (doubledTree tree) (fun v => v≠r)) center v := by
      intro v
      by_cases same : v.val=h
      · have eq : v=center := Subtype.ext same
        rw [eq]
        exact Reach.refl
      · exact reach_edge (Or.inl ⟨same,rfl⟩)
    have leave : ∀ v : {v : W // v≠r},Reach (inducedRelation (doubledTree tree) (fun v => v≠r)) v center := by
      intro v
      by_cases same : v.val=h
      · have eq : v=center := Subtype.ext same
        rw [eq]
        exact Reach.refl
      · exact reach_edge (Or.inr ⟨same,rfl⟩)
    refine ⟨fun a b => reach_trans (leave a) (enter b),?_⟩
    intro v
    constructor
    · intro edge
      rcases edge with first | second
      · exact False.elim (proper.1 first.2)
      · exact second.2
    · intro same
      exact Or.inr ⟨proper.1,same⟩

theorem marked_tower_stat_original_stock_ENTIRE_positive
    {W : Type u} {h : W} (vertices : FiniteListing W) {marks children : W → Prop} {ret : Option W}
    (colors : LevelSlotColorSpec h marks children ret) :
    0<weightedTableObservation (markedTowerRefinedOriginalKeyStock (h:=h) vertices marks children ret) (fun _ => 1) := by
  let population := levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret
  have inside := population.complete (markedTowerStatOriginalStar vertices colors)
  have nonempty : 0<population.elements.length := by
    cases listed : population.elements with
    | nil => rw [listed] at inside;cases inside
    | cons a rest => simp only [List.length_cons];omega
  rw [marked_tower_refined_original_stock_ENTIRE_observation,finite_listing_ones_integer]
  rw [cardinality_from_listing _ population]
  omega

theorem marked_tower_stat_original_mapped_stock_ENTIRE_positive
    {W : Type u} {h : W} (vertices : FiniteListing W) {marks children : W → Prop} {ret : Option W}
    (colors : LevelSlotColorSpec h marks children ret) (color : LevelSlotRootColor) :
    0<weightedTableObservation (markedTowerRefinedMappedSlotRun color
      (markedTowerRefinedOriginalKeyStock (h:=h) vertices marks children ret)) (fun _ => 1) := by
  rw [marked_tower_refined_mapped_slot_ENTIRE_original_physical_observation]
  let population := markedTowerLevelPhysicalMappedChoiceListing vertices h marks children ret
  let graph := markedTowerStatOriginalStar vertices colors
  let choice : MarkedTowerLevelPhysicalMappedChoice vertices h marks children ret := ⟨graph,⟨true,fun _ => rfl⟩⟩
  have inside := population.complete choice
  have nonempty : 0<population.elements.length := by
    cases listed : population.elements with
    | nil => rw [listed] at inside;cases inside
    | cons a rest => simp only [List.length_cons];omega
  rw [finite_listing_ones_integer]
  rw [cardinality_from_listing _ population]
  omega

theorem marked_tower_stat_reference_mapped_ENTIRE_eligible_positive
    (signature : LevelSlotSignature) (eligible : MarkedTowerStatSlotEligible signature) :
    0<weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature) (fun _ => 1) := by
  have legal := (marked_tower_stat_slot_ENTIRE_child_physical_budget signature eligible).1
  let size := signature.size-1
  let mu := levelSlotRecursiveMarkBudget signature
  let chi := levelSlotRecursiveChildBudget signature
  let present := signature.absorbed
  have numeric := (marked_tower_refined_pruned_cold_value_ENTIRE_dictionary size mu chi present legal).2.2
  have transform := marked_tower_refined_mapped_slot_ENTIRE_observation signature.rootColor
    (markedTowerRefinedPrunedColdValue size mu chi present) (fun _ => (1 : Int))
  change 0<weightedTableObservation (markedTowerRefinedMappedSlotRun signature.rootColor
    (markedTowerRefinedPrunedColdValue size mu chi present)) (fun _ => 1)
  rw [transform,weighted_table_lookup_observation_ext _ _ numeric]
  rw [←marked_tower_refined_mapped_slot_ENTIRE_observation signature.rootColor (markedTowerRefinedNumericOriginalStock size mu chi present) (fun _ => (1 : Int))]
  exact marked_tower_stat_original_mapped_stock_ENTIRE_positive
    (levelNumericInputListing size mu chi present) (levelNumericInputColorSpec size mu chi present) signature.rootColor

theorem marked_tower_stat_mapped_ENTIRE_eligible_nonempty
    (signature : LevelSlotSignature) (eligible : MarkedTowerStatSlotEligible signature)
    (table : MarkedTowerStatTable MarkedTowerStatMappedKey)
    (census : ∀ component observe,markedTowerStatTableObservation component table observe=
      weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature)
        (markedTowerStatMappedObserve component observe)) :
    table≠[] ∧ markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature≠[] := by
  have positive := marked_tower_stat_reference_mapped_ENTIRE_eligible_positive signature eligible
  have scalar := census none (fun _ => 1)
  have consumer : markedTowerStatMappedObserve none (fun _ => (1 : Int))=(fun _ => (1 : Int)) := rfl
  rw [consumer] at scalar
  constructor
  · intro empty
    rw [empty] at scalar
    change 0= _ at scalar
    omega
  · intro empty
    rw [empty] at positive
    change 0<(0 : Int) at positive
    omega

theorem marked_tower_stat_upper_DFS_ENTIRE_eligible_complete_word_execution
    {K V : Type}
    (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (bound : Nat) (originalReturn : Bool) (models : MarkedTowerStatUpperMemo → Prop)
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<bound → MarkedTowerStatSlotEligible signature → ∀ cache,models cache.memo →
      ∃ queried,slotQuery signature cache=.ok queried ∧
        (∀ component obs,markedTowerStatTableObservation component queried.1 obs=
          weightedTableObservation (markedTowerRefinedRecursiveMappedSlot child signature) (markedTowerStatMappedObserve component obs)) ∧
        (queried.1=[] ↔ markedTowerRefinedRecursiveMappedSlot child signature=[]) ∧ models queried.2.memo)
    (component : MarkedTowerStatResultSlot) (observe : MarkedTowerStatLevelKey → Int)
    (coefficient : List LevelSlotSignature → Int)
    (left size mu chi phi : Nat) (present : Bool) (previous : Option LevelSlotSignature)
    (chosen : List LevelSlotSignature) (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey))
    (stock : List (MarkedTowerStatTable MarkedTowerStatMappedKey×FiniteWeightedTable MarkedTowerRefinedMappedSlotKey))
    (seedNew : stock.map Prod.fst=slots) (seedOld : stock.map Prod.snd=chosen.map (markedTowerRefinedRecursiveMappedSlot child))
    (inputs : ∀ pair∈stock,∀ comp obs,markedTowerStatTableObservation comp pair.1 obs=
      weightedTableObservation pair.2 (markedTowerStatMappedObserve comp obs))
    (cache : MarkedTowerStatUpperContext K V) (valid : models cache.memo)
    (sizeInvariant : size=bound-(chosen.map LevelSlotSignature.size).sum)
    (returnInvariant : bitValue present=bitValue originalReturn-(chosen.map (fun sig => bitValue sig.absorbed)).sum)
    (budget : size=mu+chi+phi+bitValue present) :
    ∃ run,markedTowerStatUpperDFS slotQuery left size mu chi phi present previous chosen slots cache=.ok run ∧
      run.1.map (fun leaf => coefficient leaf.1*markedTowerStatTableObservation component leaf.2 observe)=
        (markedTowerRefinedPrunedColdDFS child left size mu chi phi present previous).map
          (fun rest => let leaf := markedTowerRefinedCompletePrefixLeaf child bound originalReturn (chosen++rest)
            coefficient leaf.1*weightedTableObservation leaf.2 (markedTowerStatLevelObserve component observe)) ∧
      models run.2.memo := by
  induction left generalizing size mu chi phi present previous chosen slots stock cache with
  | zero =>
    by_cases terminal : mu=0 ∧ chi=0 ∧ size-bitValue present=phi
    · have free : bitValue present≤size := by omega
      obtain ⟨leaf,source⟩ := marked_tower_stat_upper_leaf_ENTIRE_success chosen size present free slots cache
      have schedule := marked_tower_stat_upper_leaf_ENTIRE_native_schedule chosen size present slots cache leaf source
      have actual : markedTowerStatLeafSource chosen.length size (markedTowerLevelLiteralMaskPair chosen).1
          (markedTowerLevelLiteralPackedMask (chosen.map LevelSlotSignature.absorbed)) present (stock.map Prod.fst) 1 [] cache.source=.ok (leaf.1,leaf.2.source) := by
        rw [seedNew]
        exact schedule.2
      have bridge := marked_tower_stat_leaf_ENTIRE_source_complete_word_dictionary chosen.length size
        (markedTowerLevelLiteralMaskPair chosen).1 (markedTowerLevelLiteralPackedMask (chosen.map LevelSlotSignature.absorbed))
        present free stock inputs cache.source (leaf.1,leaf.2.source) actual component observe
      have returnSame : decide (bitValue originalReturn-(chosen.map (fun sig => bitValue sig.absorbed)).sum=1)=present := by
        rw [←returnInvariant,marked_tower_level_bool_ENTIRE_recover]
      have value : markedTowerStatTableObservation component leaf.1 observe=
          weightedTableObservation (markedTowerRefinedCompletePrefixLeaf child bound originalReturn chosen).2
            (markedTowerStatLevelObserve component observe) := by
        unfold markedTowerRefinedCompletePrefixLeaf markedTowerRefinedExecutedLeafTable
        rw [←sizeInvariant,returnSame]
        rw [seedOld] at bridge
        exact bridge
      refine ⟨([(chosen,leaf.1)],leaf.2),?_,?_,?_⟩
      · rw [markedTowerStatUpperDFS,ite_eq_left terminal,source]
      · rw [markedTowerRefinedPrunedColdDFS,ite_eq_left terminal]
        simp only [List.map_cons,List.map_nil,List.append_nil]
        change [coefficient chosen*markedTowerStatTableObservation component leaf.1 observe]=
          [coefficient chosen*weightedTableObservation (markedTowerRefinedCompletePrefixLeaf child bound originalReturn chosen).2 (markedTowerStatLevelObserve component observe)]
        rw [value]
      · rw [schedule.1]
        exact valid
    · refine ⟨([],cache),?_,?_,valid⟩
      · rw [markedTowerStatUpperDFS,ite_eq_right terminal]
      · rw [markedTowerRefinedPrunedColdDFS,ite_eq_right terminal]
        rfl
  | succ left ih =>
    let steps := markedTowerLevelLiteralSourceSteps size mu chi phi present previous
    let visit : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
        (List MarkedTowerStatExecutedLeaf×MarkedTowerStatUpperContext K V) := fun signature current =>
      match slotQuery signature current with
      | .error payload => .error payload
      | .ok queried => if queried.1=[] then .ok ([],queried.2) else
          markedTowerStatUpperDFS slotQuery left (size-signature.size)
            (mu-signature.markCount) (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
            (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)
            (chosen++[signature]) (slots++[queried.1]) queried.2
    let measure := fun leaf : MarkedTowerStatExecutedLeaf => coefficient leaf.1*markedTowerStatTableObservation component leaf.2 observe
    let emit := fun signature =>
      if markedTowerRefinedRecursiveMappedSlot child signature=[] then [] else
        (markedTowerRefinedPrunedColdDFS child left (size-signature.size) (mu-signature.markCount)
          (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
          (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)).map
          (fun rest => let leaf := markedTowerRefinedCompletePrefixLeaf child bound originalReturn (chosen++signature::rest)
            coefficient leaf.1*weightedTableObservation leaf.2 (markedTowerStatLevelObserve component observe))
    have visits : ∀ signature∈steps,∀ current,models current.memo → ∃ run,visit signature current=.ok run ∧
        run.1.map measure=emit signature ∧ models run.2.memo := by
      intro signature member current good
      have step := (marked_tower_level_literal_slot_types_ENTIRE_membership size mu chi present signature).mp
        (List.mem_filter.mp member).1
      have smaller : signature.size-1<bound := by have := Nat.sub_le bound (chosen.map LevelSlotSignature.size).sum; omega
      obtain ⟨queried,query,observations,emptyIff,nextModels⟩ := slotCorrect signature step.1 smaller
        (marked_tower_stat_slot_ENTIRE_source_eligible size mu chi phi present previous signature member) current good
      dsimp only [visit,emit]
      rw [query]
      dsimp only
      by_cases empty : markedTowerRefinedRecursiveMappedSlot child signature=[]
      · rw [ite_eq_left empty,ite_eq_left (emptyIff.mpr empty)]
        exact ⟨([],queried.2),rfl,rfl,nextModels⟩
      · rw [ite_eq_right empty,ite_eq_right (fun e => empty (emptyIff.mp e))]
        have nextSize : size-signature.size=bound-((chosen++[signature]).map LevelSlotSignature.size).sum := by
          simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
          omega
        have nextReturn : bitValue (markedTowerLevelRemainingReturn present signature.absorbed)=
            bitValue originalReturn-((chosen++[signature]).map (fun sig => bitValue sig.absorbed)).sum := by
          rw [marked_tower_level_remaining_return_ENTIRE_bit present signature.absorbed step.2.2.2.2.2.1]
          simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
          omega
        let nextStock := stock++[(queried.1,markedTowerRefinedRecursiveMappedSlot child signature)]
        have nextNew : nextStock.map Prod.fst=slots++[queried.1] := by simp only [nextStock,List.map_append,List.map_cons,List.map_nil,seedNew]
        have nextOld : nextStock.map Prod.snd=(chosen++[signature]).map (markedTowerRefinedRecursiveMappedSlot child) := by
          simp only [nextStock,List.map_append,List.map_cons,List.map_nil,seedOld]
        have nextInput : ∀ pair∈nextStock,∀ comp obs,markedTowerStatTableObservation comp pair.1 obs=
            weightedTableObservation pair.2 (markedTowerStatMappedObserve comp obs) := by
          intro pair inside comp obs
          rcases List.mem_append.mp inside with old | new
          · exact inputs pair old comp obs
          · have same := List.mem_singleton.mp new
            subst pair
            exact observations comp obs
        have nextBudget := marked_tower_level_literal_step_ENTIRE_budget size mu chi phi present previous budget signature member
        obtain ⟨result,execution,values,finalModels⟩ := ih (size-signature.size) (mu-signature.markCount)
          (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
          (markedTowerLevelRemainingReturn present signature.absorbed) (some signature) (chosen++[signature])
          (slots++[queried.1]) nextStock nextNew nextOld nextInput queried.2 nextModels nextSize nextReturn nextBudget
        exact ⟨result,execution,by simpa only [List.append_assoc,List.singleton_append] using values,finalModels⟩
    obtain ⟨result,execution,values,finalModels⟩ := marked_tower_stat_state_flatMap_ENTIRE_measured_execution
      (fun current => models current.memo) visit measure emit steps visits cache valid
    refine ⟨result,execution,values.trans ?_,finalModels⟩
    rw [markedTowerRefinedPrunedColdDFS,List.map_flatMap]
    apply congrArg (fun f => steps.flatMap f)
    funext signature
    dsimp only [emit]
    split <;> simp only [List.map_nil,List.map_map,Function.comp_def]

theorem marked_tower_stat_upper_tmp_ENTIRE_eligible_complete_word_census
    {K V : Type} (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (size mu chi : Nat) (present : Bool) (c : Nat) (guard : mu+chi+bitValue present≤size) (arity : c≤size)
    (models : MarkedTowerStatUpperMemo → Prop)
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<size → MarkedTowerStatSlotEligible signature → ∀ cache,models cache.memo →
      ∃ queried,slotQuery signature cache=.ok queried ∧
        (∀ component obs,markedTowerStatTableObservation component queried.1 obs=
          weightedTableObservation (markedTowerRefinedRecursiveMappedSlot child signature) (markedTowerStatMappedObserve component obs)) ∧
        (queried.1=[] ↔ markedTowerRefinedRecursiveMappedSlot child signature=[]) ∧ models queried.2.memo)
    (cache : MarkedTowerStatUpperContext K V) (valid : models cache.memo)
    (component : MarkedTowerStatResultSlot) (observe : MarkedTowerStatLevelKey → Int) :
    ∃ run,markedTowerStatUpperTmp slotQuery size mu chi present c cache=.ok run ∧
      markedTowerStatTableObservation component run.1 observe=
        weightedTableObservation (markedTowerRefinedPrunedColdTmp child size mu chi present c)
          (markedTowerStatLevelObserve component observe) ∧
      (run.1.map Prod.fst).Nodup ∧ models run.2.memo := by
  let coefficient := markedTowerStatUpperLeafCoefficient size mu chi present c
  have budget : size=mu+chi+(size-mu-chi-bitValue present)+bitValue present := by omega
  obtain ⟨dfs,execution,values,finalModels⟩ := marked_tower_stat_upper_DFS_ENTIRE_eligible_complete_word_execution child size present models
    slotQuery slotCorrect component observe coefficient c size mu chi (size-mu-chi-bitValue present) present none [] [] []
    rfl rfl (by intro pair member;cases member) cache valid (by simp) (by simp) budget
  let table := markedTowerStatLeafAccumulate coefficient dfs.1 []
  refine ⟨(table,dfs.2),?_,?_,marked_tower_stat_upper_leaves_ENTIRE_unique coefficient dfs.1 [] List.nodup_nil,finalModels⟩
  · rw [markedTowerStatUpperTmp,ite_eq_left ⟨guard,arity⟩,execution]
  · rw [marked_tower_stat_upper_leaves_ENTIRE_observation]
    change 0+_= _
    rw [Int.zero_add,values]
    unfold markedTowerRefinedPrunedColdTmp
    rw [weighted_table_compact_observation,marked_tower_source_table_ENTIRE_flatMap_observation]
    simp only [weighted_table_scale_observation,List.nil_append]
    apply congrArg List.sum
    apply List.map_congr_left
    intro rows member
    have literal : rows∈markedTowerLevelLiteralDescriptorDFS c size mu chi (size-mu-chi-bitValue present) present none := by
      rw [marked_tower_refined_pruned_cold_DFS_ENTIRE_filter] at member
      exact (List.mem_filter.mp member).1
    have length := marked_tower_level_literal_DFS_ENTIRE_length _ _ _ _ _ _ _ rows literal
    have positive := marked_tower_level_literal_DFS_ENTIRE_positive _ _ _ _ _ _ _ rows literal
    change coefficient rows*_= _
    rw [marked_tower_refined_complete_prefix_ENTIRE_cold_word child size present rows positive,length]
    rfl

theorem marked_tower_stat_upper_layer_ENTIRE_eligible_original_stratum_dictionary
    {K V : Type} {W : Type u} {h : W} (vertices : FiniteListing W) {marks children : W → Prop} {ret : Option W}
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat) (arity : c≤vertices.elements.length-1)
    (models : MarkedTowerStatUpperMemo → Prop)
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<vertices.elements.length-1 → MarkedTowerStatSlotEligible signature → ∀ cache,models cache.memo →
      ∃ queried,slotQuery signature cache=.ok queried ∧
        (∀ component obs,markedTowerStatTableObservation component queried.1 obs=
          weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature)
            (markedTowerStatMappedObserve component obs)) ∧
        (queried.1=[] ↔ markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature=[]) ∧ models queried.2.memo)
    (cache : MarkedTowerStatUpperContext K V) (valid : models cache.memo) :
    ∃ tmp run,
      markedTowerStatUpperTmp slotQuery (vertices.elements.length-1) (selectionSize vertices.elements marks)
        (selectionSize vertices.elements children) ret.isSome c cache=.ok tmp ∧
      (∀ entry∈tmp.1,∀ component,markedTowerStatResultComponent component entry.2%(Factorial c : Int)=0) ∧
      markedTowerStatUpperLayer slotQuery (vertices.elements.length-1) (selectionSize vertices.elements marks)
        (selectionSize vertices.elements children) ret.isSome c cache=.ok run ∧
      run.2=tmp.2 ∧ (run.1.map Prod.fst).Nodup ∧ models run.2.memo ∧
      ∀ component observe,markedTowerStatTableObservation component run.1 observe=
        weightedTableObservation (markedTowerRawQuotientTable (Factorial c)
          (markedTowerRefinedPrunedColdTmp markedTowerRefinedPrunedColdValue (vertices.elements.length-1)
            (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome c))
          (markedTowerStatLevelObserve component observe) := by
  let size := vertices.elements.length-1
  let mu := selectionSize vertices.elements marks
  let chi := selectionSize vertices.elements children
  let oldTmp := markedTowerRefinedPrunedColdTmp markedTowerRefinedPrunedColdValue size mu chi ret.isSome c
  let quotient := markedTowerRawQuotientTable (Factorial c) oldTmp
  have guard : mu+chi+bitValue ret.isSome≤size := level_marked_input_numeric_guard vertices colors
  obtain ⟨tmp,source,value,distinct,finalModels⟩ := marked_tower_stat_upper_tmp_ENTIRE_eligible_complete_word_census
    markedTowerRefinedPrunedColdValue size mu chi ret.isSome c guard arity models slotQuery slotCorrect cache valid none (fun _ => 0)
  have recursive : ∀ bound,bound<size → ∀ m x returned,m+x+bitValue returned≤bound → ∀ key,
      weightedTableLookup (markedTowerRefinedPrunedColdValue bound m x returned) key=
        weightedTableLookup (markedTowerRefinedNumericOriginalStock bound m x returned) key := by
    intro bound smaller m x returned legal key
    exact marked_tower_refined_pruned_cold_recursive_ENTIRE_original_coefficient (bound+1) bound m x returned (Nat.lt_succ_self _) legal key
  have census : ∀ component observe,markedTowerStatTableObservation component tmp.1 observe=
      (Factorial c : Int)*weightedTableObservation quotient (markedTowerStatLevelObserve component observe) := by
    intro component observe
    obtain ⟨other,execution,observations,unique,good⟩ := marked_tower_stat_upper_tmp_ENTIRE_eligible_complete_word_census
      markedTowerRefinedPrunedColdValue size mu chi ret.isSome c guard arity models slotQuery slotCorrect cache valid component observe
    have same := Except.ok.inj (source.symm.trans execution)
    rw [←same] at observations
    exact observations.trans (marked_tower_stat_upper_reference_tmp_ENTIRE_original_factorial
      vertices colors markedTowerRefinedPrunedColdValue recursive c (markedTowerStatLevelObserve component observe))
  have remainders : ∀ entry∈tmp.1,∀ component,markedTowerStatResultComponent component entry.2%(Factorial c : Int)=0 := by
    intro entry member component
    rw [←marked_tower_stat_upper_table_ENTIRE_entry_observation tmp.1 distinct entry member component,census]
    exact Int.mul_emod_right _ _
  obtain ⟨result,division,unique,observations⟩ := marked_tower_stat_upper_divide_ENTIRE_success (Factorial c : Int) tmp.1 [] remainders List.nodup_nil
  refine ⟨tmp,(result,tmp.2),source,remainders,?_,rfl,unique,finalModels,?_⟩
  · rw [markedTowerStatUpperLayer,source]
    dsimp only
    rw [division]
  · intro component observe
    have exactCount := observations component observe
    change (Factorial c : Int)*markedTowerStatTableObservation component result observe=(Factorial c : Int)*0+_ at exactCount
    rw [Int.mul_zero,Int.zero_add,census] at exactCount
    have nonzero : (Factorial c : Int)≠0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt (factorial_positive c))
    have cancel := congrArg (fun value : Int => value/(Factorial c : Int)) exactCount
    rw [Int.mul_ediv_cancel_left _ nonzero,Int.mul_ediv_cancel_left _ nonzero] at cancel
    exact cancel

theorem marked_tower_stat_upper_layer_ENTIRE_eligible_original_graph_population
    {K V : Type} {W : Type u} {h : W} (vertices : FiniteListing W) {marks children : W → Prop} {ret : Option W}
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat) (arity : c≤vertices.elements.length-1)
    (models : MarkedTowerStatUpperMemo → Prop)
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<vertices.elements.length-1 → MarkedTowerStatSlotEligible signature → ∀ cache,models cache.memo →
      ∃ queried,slotQuery signature cache=.ok queried ∧
        (∀ component obs,markedTowerStatTableObservation component queried.1 obs=
          weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature)
            (markedTowerStatMappedObserve component obs)) ∧
        (queried.1=[] ↔ markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature=[]) ∧ models queried.2.memo)
    (cache : MarkedTowerStatUpperContext K V) (valid : models cache.memo) :
    ∃ run,markedTowerStatUpperLayer slotQuery (vertices.elements.length-1) (selectionSize vertices.elements marks)
        (selectionSize vertices.elements children) ret.isSome c cache=.ok run ∧
      (run.1.map Prod.fst).Nodup ∧ models run.2.memo ∧
      ∀ component observe,markedTowerStatTableObservation component run.1 observe=
        ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
          (fun graph => if levelMarkedGraphConeCount vertices graph=c then
            markedTowerStatLevelObserve component observe (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph) else 0)).sum := by
  obtain ⟨tmp,run,numerator,remainders,execution,state,unique,good,census⟩ :=
    marked_tower_stat_upper_layer_ENTIRE_eligible_original_stratum_dictionary vertices colors c arity models slotQuery slotCorrect cache valid
  refine ⟨run,execution,unique,good,?_⟩
  intro component observe
  exact (census component observe).trans ((marked_tower_stat_upper_reference_layer_ENTIRE_original_cone_stock vertices colors c _).trans
    (marked_tower_stat_upper_original_cone_stock_ENTIRE_observation vertices marks children ret c _))

theorem marked_tower_stat_upper_layer_ENTIRE_eligible_original_graph_getters
    {K V : Type} {W : Type u} {h : W} (vertices : FiniteListing W) {marks children : W → Prop} {ret : Option W}
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat) (arity : c≤vertices.elements.length-1)
    (models : MarkedTowerStatUpperMemo → Prop)
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<vertices.elements.length-1 → MarkedTowerStatSlotEligible signature → ∀ cache,models cache.memo →
      ∃ queried,slotQuery signature cache=.ok queried ∧
        (∀ component obs,markedTowerStatTableObservation component queried.1 obs=
          weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature)
            (markedTowerStatMappedObserve component obs)) ∧
        (queried.1=[] ↔ markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature=[]) ∧ models queried.2.memo)
    (cache : MarkedTowerStatUpperContext K V) (valid : models cache.memo) :
    ∃ run,markedTowerStatUpperLayer slotQuery (vertices.elements.length-1) (selectionSize vertices.elements marks)
        (selectionSize vertices.elements children) ret.isSome c cache=.ok run ∧
      (run.1.map Prod.fst).Nodup ∧ models run.2.memo ∧
      (∀ wanted component,markedTowerStatResultComponent component (markedTowerStatTableGet wanted run.1)=
        ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
          (fun graph => if levelMarkedGraphConeCount vertices graph=c then
            markedTowerStatLevelObserve component
              (fun key => @ite Int (key=wanted) (Classical.propDecidable _) 1 0)
              (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph) else 0)).sum) ∧
      ∀ wanted,(markedTowerStatTableGet wanted run.1).1=
        (finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret)
          (fun graph => levelMarkedGraphConeCount vertices graph=c ∧
            markedTowerStatLevelCompress (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph)=wanted)⟩ : Int) := by
  obtain ⟨run,source,unique,good,census⟩ := marked_tower_stat_upper_layer_ENTIRE_eligible_original_graph_population
    vertices colors c arity models slotQuery slotCorrect cache valid
  have getters : ∀ wanted component,markedTowerStatResultComponent component (markedTowerStatTableGet wanted run.1)=
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
        (fun graph => if levelMarkedGraphConeCount vertices graph=c then
          markedTowerStatLevelObserve component (fun key => @ite Int (key=wanted) (Classical.propDecidable _) 1 0)
            (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph) else 0)).sum := by
    intro wanted component
    rw [marked_tower_stat_upper_ENTIRE_get_observation run.1 unique]
    exact census component _
  refine ⟨run,source,unique,good,getters,?_⟩
  intro wanted
  have scalar := getters wanted none
  simp only [markedTowerStatResultComponent,markedTowerStatLevelObserve,markedTowerStatProfileComponent,Int.one_mul] at scalar
  refine scalar.trans ?_
  have filtered := weighted_subtype_sum_integer (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret)
    (fun graph => levelMarkedGraphConeCount vertices graph=c ∧
      markedTowerStatLevelCompress (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph)=wanted)
    (fun _ => (1 : Int))
  refine Eq.trans ?_ (filtered.symm.trans (finite_listing_ones_integer _))
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  by_cases cone : levelMarkedGraphConeCount vertices graph=c <;>
    by_cases key : markedTowerStatLevelCompress (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph)=wanted <;>
      simp only [cone,key,true_and,false_and,ite_true,ite_false]

abbrev MarkedTowerStatUpperLevelQuery (K V : Type) := Nat → Nat → Nat → Bool →
  MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
    (MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V)

/-- Stored mapped values come from the actual child query and literal
mapped computation. Lower-level native evidence is retained separately
from the census derived from it. -/
def MarkedTowerStatMappedNative {K V : Type} (query : MarkedTowerStatUpperLevelQuery K V)
    (levelNative : MarkedTowerLevelRawCacheKey → MarkedTowerStatTable MarkedTowerStatLevelKey → Prop)
    (signature : LevelSlotSignature) (table : MarkedTowerStatTable MarkedTowerStatMappedKey) : Prop :=
  ∃ before run,query (signature.size-1) (levelSlotRecursiveMarkBudget signature)
      (levelSlotRecursiveChildBudget signature) signature.absorbed before=.ok run ∧
    levelNative (signature.size-1,levelSlotRecursiveMarkBudget signature,levelSlotRecursiveChildBudget signature,signature.absorbed) run.1 ∧
    table=markedTowerStatMappedRun signature.rootColor run.1

def MarkedTowerStatUpperMemoNative {K V : Type} (query : MarkedTowerStatUpperLevelQuery K V)
    (levelNative : MarkedTowerLevelRawCacheKey → MarkedTowerStatTable MarkedTowerStatLevelKey → Prop)
    (layerNative : (MarkedTowerLevelRawCacheKey×Nat) → MarkedTowerStatTable MarkedTowerStatLevelKey → Prop)
    (memo : MarkedTowerStatUpperMemo) : Prop :=
  MarkedTowerSourceMemoModels (MarkedTowerStatMappedNative query levelNative) memo.mapped ∧
    MarkedTowerSourceMemoModels levelNative memo.levels ∧ MarkedTowerSourceMemoModels layerNative memo.layers

noncomputable def markedTowerStatUpperStoreMapped {K V : Type}
    (signature : LevelSlotSignature) (table : MarkedTowerStatTable MarkedTowerStatMappedKey) (cache : MarkedTowerStatUpperContext K V) :
    MarkedTowerStatUpperContext K V :=
  {cache with memo:={cache.memo with mapped:=markedTowerSourceMemoStore signature table cache.memo.mapped}}

noncomputable def markedTowerStatUpperMappedNatCached {K V : Type}
    (query : MarkedTowerStatUpperLevelQuery K V) (signature : LevelSlotSignature) (cache : MarkedTowerStatUpperContext K V) :
    Except MarkedTowerStatRawFFError (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V) :=
  match markedTowerSourceMemoFind signature cache.memo.mapped with
  | some table => .ok (table,cache)
  | none => match query (signature.size-1) (levelSlotRecursiveMarkBudget signature)
      (levelSlotRecursiveChildBudget signature) signature.absorbed cache with
    | .error payload => .error payload
    | .ok run =>
      let table := markedTowerStatMappedRun signature.rootColor run.1
      .ok (table,markedTowerStatUpperStoreMapped signature table run.2)

theorem marked_tower_stat_upper_memo_ENTIRE_empty_native
    {K V : Type} (query : MarkedTowerStatUpperLevelQuery K V)
    (levelNative : MarkedTowerLevelRawCacheKey → MarkedTowerStatTable MarkedTowerStatLevelKey → Prop)
    (layerNative : (MarkedTowerLevelRawCacheKey×Nat) → MarkedTowerStatTable MarkedTowerStatLevelKey → Prop) :
    MarkedTowerStatUpperMemoNative query levelNative layerNative ⟨[],[],[]⟩ :=
  ⟨marked_tower_source_memo_ENTIRE_empty _,marked_tower_source_memo_ENTIRE_empty _,marked_tower_source_memo_ENTIRE_empty _⟩

theorem marked_tower_stat_upper_mapped_ENTIRE_hit_full_state
    {K V : Type} (query : MarkedTowerStatUpperLevelQuery K V) (signature : LevelSlotSignature)
    (cache : MarkedTowerStatUpperContext K V) (table : MarkedTowerStatTable MarkedTowerStatMappedKey)
    (found : markedTowerSourceMemoFind signature cache.memo.mapped=some table) :
    markedTowerStatUpperMappedNatCached query signature cache=.ok (table,cache) := by
  simp only [markedTowerStatUpperMappedNatCached,found]

theorem marked_tower_stat_upper_mapped_ENTIRE_miss_schedule
    {K V : Type} (query : MarkedTowerStatUpperLevelQuery K V) (signature : LevelSlotSignature)
    (cache : MarkedTowerStatUpperContext K V) (missing : markedTowerSourceMemoFind signature cache.memo.mapped=none) :
    markedTowerStatUpperMappedNatCached query signature cache=
      match query (signature.size-1) (levelSlotRecursiveMarkBudget signature) (levelSlotRecursiveChildBudget signature) signature.absorbed cache with
      | .error payload => .error payload
      | .ok run => let table := markedTowerStatMappedRun signature.rootColor run.1
          .ok (table,markedTowerStatUpperStoreMapped signature table run.2) := by
  simp only [markedTowerStatUpperMappedNatCached,missing]

theorem marked_tower_stat_upper_mapped_store_ENTIRE_native
    {K V : Type} (query : MarkedTowerStatUpperLevelQuery K V)
    (levelNative : MarkedTowerLevelRawCacheKey → MarkedTowerStatTable MarkedTowerStatLevelKey → Prop)
    (layerNative : (MarkedTowerLevelRawCacheKey×Nat) → MarkedTowerStatTable MarkedTowerStatLevelKey → Prop)
    (cache : MarkedTowerStatUpperContext K V) (models : MarkedTowerStatUpperMemoNative query levelNative layerNative cache.memo)
    (signature : LevelSlotSignature) (table : MarkedTowerStatTable MarkedTowerStatMappedKey)
    (native : MarkedTowerStatMappedNative query levelNative signature table) :
    MarkedTowerStatUpperMemoNative query levelNative layerNative (markedTowerStatUpperStoreMapped signature table cache).memo :=
  ⟨marked_tower_source_memo_ENTIRE_store _ _ _ _ models.1 native,models.2⟩

theorem marked_tower_stat_upper_mapped_native_ENTIRE_eligible_census
    {K V : Type} (query : MarkedTowerStatUpperLevelQuery K V)
    (levelNative : MarkedTowerLevelRawCacheKey → MarkedTowerStatTable MarkedTowerStatLevelKey → Prop) (bound : Nat)
    (lowerSound : ∀ size,size<bound → ∀ mu chi present,mu+chi+bitValue present≤size → ∀ table,
      levelNative (size,mu,chi,present) table → ∀ component observe,markedTowerStatTableObservation component table observe=
        weightedTableObservation (markedTowerRefinedPrunedColdValue size mu chi present) (markedTowerStatLevelObserve component observe))
    (signature : LevelSlotSignature) (smaller : signature.size-1<bound) (eligible : MarkedTowerStatSlotEligible signature)
    (table : MarkedTowerStatTable MarkedTowerStatMappedKey) (native : MarkedTowerStatMappedNative query levelNative signature table) :
    ∀ component observe,markedTowerStatTableObservation component table observe=
      weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature)
        (markedTowerStatMappedObserve component observe) := by
  obtain ⟨before,run,execution,child,value⟩ := native
  rw [value]
  intro component observe
  exact marked_tower_stat_mapped_ENTIRE_full_profile_transport signature.rootColor run.1 _
    (lowerSound _ smaller _ _ _ (marked_tower_stat_slot_ENTIRE_child_physical_budget signature eligible).1 run.1 child) component observe

/-- The actual reachable mapped cache derives the ENTIRE recursive
observation/emptiness contract from native lower-level evidence. A hit
skips the child; a miss retains its COMPLETE returned context before store. -/
theorem marked_tower_stat_upper_mapped_ENTIRE_eligible_native_call
    {K V : Type} (query : MarkedTowerStatUpperLevelQuery K V)
    (levelNative : MarkedTowerLevelRawCacheKey → MarkedTowerStatTable MarkedTowerStatLevelKey → Prop)
    (layerNative : (MarkedTowerLevelRawCacheKey×Nat) → MarkedTowerStatTable MarkedTowerStatLevelKey → Prop) (bound : Nat)
    (lowerSound : ∀ size,size<bound → ∀ mu chi present,mu+chi+bitValue present≤size → ∀ table,
      levelNative (size,mu,chi,present) table → ∀ component observe,markedTowerStatTableObservation component table observe=
        weightedTableObservation (markedTowerRefinedPrunedColdValue size mu chi present) (markedTowerStatLevelObserve component observe))
    (lowerCall : ∀ size,size<bound → ∀ mu chi present,mu+chi+bitValue present≤size → ∀ cache,
      MarkedTowerStatUpperMemoNative query levelNative layerNative cache.memo → ∃ run,
      query size mu chi present cache=.ok run ∧ levelNative (size,mu,chi,present) run.1 ∧
        MarkedTowerStatUpperMemoNative query levelNative layerNative run.2.memo)
    (signature : LevelSlotSignature) (smaller : signature.size-1<bound) (eligible : MarkedTowerStatSlotEligible signature)
    (cache : MarkedTowerStatUpperContext K V) (models : MarkedTowerStatUpperMemoNative query levelNative layerNative cache.memo) :
    ∃ run,markedTowerStatUpperMappedNatCached query signature cache=.ok run ∧
      MarkedTowerStatMappedNative query levelNative signature run.1 ∧
      (∀ component observe,markedTowerStatTableObservation component run.1 observe=
        weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature)
          (markedTowerStatMappedObserve component observe)) ∧
      (run.1=[] ↔ markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature=[]) ∧
      MarkedTowerStatUpperMemoNative query levelNative layerNative run.2.memo := by
  cases found : markedTowerSourceMemoFind signature cache.memo.mapped with
  | some table =>
    have native := marked_tower_source_memo_ENTIRE_find _ _ _ models.1 table found
    have census := marked_tower_stat_upper_mapped_native_ENTIRE_eligible_census query levelNative bound lowerSound signature smaller eligible table native
    have nonempty := marked_tower_stat_mapped_ENTIRE_eligible_nonempty signature eligible table census
    exact ⟨(table,cache),marked_tower_stat_upper_mapped_ENTIRE_hit_full_state query signature cache table found,native,census,
      ⟨fun empty => False.elim (nonempty.1 empty),fun empty => False.elim (nonempty.2 empty)⟩,models⟩
  | none =>
    obtain ⟨child,execution,childNative,childModels⟩ := lowerCall _ smaller _ _ _
      (marked_tower_stat_slot_ENTIRE_child_physical_budget signature eligible).1 cache models
    let table := markedTowerStatMappedRun signature.rootColor child.1
    have native : MarkedTowerStatMappedNative query levelNative signature table := ⟨cache,child,execution,childNative,rfl⟩
    have census := marked_tower_stat_upper_mapped_native_ENTIRE_eligible_census query levelNative bound lowerSound signature smaller eligible table native
    have nonempty := marked_tower_stat_mapped_ENTIRE_eligible_nonempty signature eligible table census
    refine ⟨(table,markedTowerStatUpperStoreMapped signature table child.2),?_,native,census,
      ⟨fun empty => False.elim (nonempty.1 empty),fun empty => False.elim (nonempty.2 empty)⟩,
      marked_tower_stat_upper_mapped_store_ENTIRE_native query levelNative layerNative child.2 childModels signature table native⟩
    rw [marked_tower_stat_upper_mapped_ENTIRE_miss_schedule query signature cache found,execution]

theorem marked_tower_stat_upper_mapped_store_ENTIRE_child_context
    {K V : Type} (signature : LevelSlotSignature) (table : MarkedTowerStatTable MarkedTowerStatMappedKey)
    (cache : MarkedTowerStatUpperContext K V) :
    (markedTowerStatUpperStoreMapped signature table cache).source=cache.source ∧
      (markedTowerStatUpperStoreMapped signature table cache).memo.levels=cache.memo.levels ∧
      (markedTowerStatUpperStoreMapped signature table cache).memo.layers=cache.memo.layers ∧
      markedTowerSourceMemoFind signature (markedTowerStatUpperStoreMapped signature table cache).memo.mapped=some table :=
  ⟨rfl,rfl,rfl,marked_tower_source_memo_ENTIRE_stored_find _ _ _⟩

theorem marked_tower_stat_upper_mapped_ENTIRE_stored
    {K V : Type} (query : MarkedTowerStatUpperLevelQuery K V) (signature : LevelSlotSignature)
    (cache : MarkedTowerStatUpperContext K V) (run : MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V)
    (execution : markedTowerStatUpperMappedNatCached query signature cache=.ok run) :
    markedTowerSourceMemoFind signature run.2.memo.mapped=some run.1 := by
  dsimp only [markedTowerStatUpperMappedNatCached] at execution
  split at execution
  next table found =>
    have same := Except.ok.inj execution
    rw [←same]
    exact found
  next missing =>
    split at execution
    next payload failed => cases execution
    next child successful =>
      have same := Except.ok.inj execution
      rw [←same]
      exact (marked_tower_stat_upper_mapped_store_ENTIRE_child_context _ _ _).2.2.2

theorem marked_tower_stat_upper_mapped_ENTIRE_repeat_full_state
    {K V : Type} (query : MarkedTowerStatUpperLevelQuery K V) (signature : LevelSlotSignature)
    (cache : MarkedTowerStatUpperContext K V) (run : MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V)
    (execution : markedTowerStatUpperMappedNatCached query signature cache=.ok run) :
    markedTowerStatUpperMappedNatCached query signature run.2=.ok run :=
  marked_tower_stat_upper_mapped_ENTIRE_hit_full_state query signature run.2 run.1
    (marked_tower_stat_upper_mapped_ENTIRE_stored query signature cache run execution)

theorem marked_tower_stat_upper_divide_ENTIRE_success_all_remainders
    (d : Int) (rows prior result : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (execution : markedTowerStatUpperDivideRows d rows prior=.ok result) :
    ∀ entry∈rows,∀ component,markedTowerStatResultComponent component entry.2%d=0 := by
  induction rows generalizing prior with
  | nil => intro entry member;cases member
  | cons entry entries ih =>
    by_cases divisible : MarkedTowerStatUpperValueDivisible d entry.2
    · rw [markedTowerStatUpperDivideRows,ite_eq_left divisible] at execution
      intro row member component
      rcases List.mem_cons.mp member with same | later
      · subst row
        cases component with
        | none => exact divisible.1
        | some shot => cases shot with | false => exact divisible.2.1 | true => exact divisible.2.2
      · exact ih _ execution row later component
    · rw [markedTowerStatUpperDivideRows,ite_eq_right divisible] at execution
      cases execution

theorem marked_tower_stat_upper_native_layer_ENTIRE_success_actual_assertions
    {K V : Type}
    (slotQuery : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (size mu chi : Nat) (present : Bool) (c : Nat) (cache : MarkedTowerStatUpperContext K V)
    (run : MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V)
    (execution : markedTowerStatUpperNativeLayer slotQuery size mu chi present c cache=.ok run) :
    ∃ tmp,markedTowerStatUpperNativeTmp slotQuery size mu chi present c cache=.ok tmp ∧ run.2=tmp.2 ∧
      ∀ entry∈tmp.1,∀ component,markedTowerStatResultComponent component entry.2%(Factorial c : Int)=0 := by
  dsimp only [markedTowerStatUpperNativeLayer] at execution
  split at execution
  next payload failed => cases execution
  next tmp successful =>
    split at execution
    next key failed => cases execution
    next table divided =>
      have same := Except.ok.inj execution
      rw [←same]
      exact ⟨tmp,successful,rfl,marked_tower_stat_upper_divide_ENTIRE_success_all_remainders _ _ [] table divided⟩

/-- ENTIRE literal parent PROGRAM body with the ACTUAL mapped LRU.
The remaining hypotheses concern strictly smaller native LEVEL queries;
no arbitrary mapped count or empty-test oracle is supplied by the caller. -/
theorem marked_tower_stat_upper_parent_ENTIRE_actual_mapped_native_original_getters
    {K V : Type} {W : Type u} {h : W} (vertices : FiniteListing W) {marks children : W → Prop} {ret : Option W}
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat) (arity : c≤vertices.elements.length-1)
    (query : MarkedTowerStatUpperLevelQuery K V)
    (levelNative : MarkedTowerLevelRawCacheKey → MarkedTowerStatTable MarkedTowerStatLevelKey → Prop)
    (layerNative : (MarkedTowerLevelRawCacheKey×Nat) → MarkedTowerStatTable MarkedTowerStatLevelKey → Prop)
    (lowerSound : ∀ size,size<vertices.elements.length-1 → ∀ mu chi present,mu+chi+bitValue present≤size → ∀ table,
      levelNative (size,mu,chi,present) table → ∀ component observe,markedTowerStatTableObservation component table observe=
        weightedTableObservation (markedTowerRefinedPrunedColdValue size mu chi present) (markedTowerStatLevelObserve component observe))
    (lowerCall : ∀ size,size<vertices.elements.length-1 → ∀ mu chi present,mu+chi+bitValue present≤size → ∀ cache,
      MarkedTowerStatUpperMemoNative query levelNative layerNative cache.memo → ∃ run,
      query size mu chi present cache=.ok run ∧ levelNative (size,mu,chi,present) run.1 ∧
        MarkedTowerStatUpperMemoNative query levelNative layerNative run.2.memo)
    (cache : MarkedTowerStatUpperContext K V) (models : MarkedTowerStatUpperMemoNative query levelNative layerNative cache.memo) :
    ∃ tmp run,markedTowerStatUpperNativeTmp (markedTowerStatUpperMappedNatCached query)
        (vertices.elements.length-1) (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome c cache=.ok tmp ∧
      (∀ entry∈tmp.1,∀ component,markedTowerStatResultComponent component entry.2%(Factorial c : Int)=0) ∧
      markedTowerStatUpperNativeLayer (markedTowerStatUpperMappedNatCached query)
        (vertices.elements.length-1) (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome c cache=.ok run ∧
      run.2=tmp.2 ∧ (run.1.map Prod.fst).Nodup ∧ MarkedTowerStatUpperMemoNative query levelNative layerNative run.2.memo ∧
      (∀ wanted component,markedTowerStatResultComponent component (markedTowerStatTableGet wanted run.1)=
        ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
          (fun graph => if levelMarkedGraphConeCount vertices graph=c then markedTowerStatLevelObserve component
            (fun key => @ite Int (key=wanted) (Classical.propDecidable _) 1 0)
              (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph) else 0)).sum) ∧
      ∀ wanted,(markedTowerStatTableGet wanted run.1).1=
        (finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret)
          (fun graph => levelMarkedGraphConeCount vertices graph=c ∧
            markedTowerStatLevelCompress (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph)=wanted)⟩ : Int) := by
  have slotCorrect : ∀ signature,0<signature.size → signature.size-1<vertices.elements.length-1 → MarkedTowerStatSlotEligible signature → ∀ current,
      MarkedTowerStatUpperMemoNative query levelNative layerNative current.memo → ∃ run,
        markedTowerStatUpperMappedNatCached query signature current=.ok run ∧
          (∀ component observe,markedTowerStatTableObservation component run.1 observe=
            weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature)
              (markedTowerStatMappedObserve component observe)) ∧
          (run.1=[] ↔ markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature=[]) ∧
          MarkedTowerStatUpperMemoNative query levelNative layerNative run.2.memo := by
    intro signature positive smaller eligible current good
    obtain ⟨run,source,native,census,empty,valid⟩ := marked_tower_stat_upper_mapped_ENTIRE_eligible_native_call
      query levelNative layerNative (vertices.elements.length-1) lowerSound lowerCall signature smaller eligible current good
    exact ⟨run,source,census,empty,valid⟩
  obtain ⟨run,source,unique,good,getters,mass⟩ := marked_tower_stat_upper_layer_ENTIRE_eligible_original_graph_getters
    vertices colors c arity (MarkedTowerStatUpperMemoNative query levelNative layerNative)
      (markedTowerStatUpperMappedNatCached query) slotCorrect cache models
  have actual : markedTowerStatUpperNativeLayer (markedTowerStatUpperMappedNatCached query)
      (vertices.elements.length-1) (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome c cache=.ok run := by
    rw [marked_tower_stat_upper_native_layer_ENTIRE_literal_execution]
    exact source
  obtain ⟨tmp,numerator,state,remainders⟩ := marked_tower_stat_upper_native_layer_ENTIRE_success_actual_assertions
    (markedTowerStatUpperMappedNatCached query) _ _ _ _ c cache run actual
  exact ⟨tmp,run,numerator,remainders,actual,state,unique,good,getters,mass⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u

abbrev MarkedTowerStatUpperLayerQuery (K V : Type) := Nat → Nat → Nat → Bool → Nat →
  MarkedTowerStatUpperContext K V → Except MarkedTowerStatUpperError
    (MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V)

noncomputable def markedTowerStatUpperStoreLayer {K V : Type}
    (key : MarkedTowerLevelRawCacheKey×Nat) (table : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (cache : MarkedTowerStatUpperContext K V) : MarkedTowerStatUpperContext K V :=
  {cache with memo:={cache.memo with layers:=markedTowerSourceMemoStore key table cache.memo.layers}}

noncomputable def markedTowerStatUpperStoreLevel {K V : Type}
    (key : MarkedTowerLevelRawCacheKey) (table : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (cache : MarkedTowerStatUpperContext K V) : MarkedTowerStatUpperContext K V :=
  {cache with memo:={cache.memo with levels:=markedTowerSourceMemoStore key table cache.memo.levels}}

noncomputable def markedTowerStatUpperLayerNatCached {K V : Type}
    (query : MarkedTowerStatUpperLevelQuery K V) (size mu chi : Nat) (present : Bool) (c : Nat)
    (cache : MarkedTowerStatUpperContext K V) :
    Except MarkedTowerStatUpperError (MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V) :=
  match markedTowerSourceMemoFind ((size,mu,chi,present),c) cache.memo.layers with
  | some table => .ok (table,cache)
  | none => match markedTowerStatUpperNativeLayer (markedTowerStatUpperMappedNatCached query) size mu chi present c cache with
    | .error payload => .error payload
    | .ok run => .ok (run.1,markedTowerStatUpperStoreLayer ((size,mu,chi,present),c) run.1 run.2)

noncomputable def markedTowerStatUpperLevelLoop {K V : Type}
    (query : MarkedTowerStatUpperLayerQuery K V) (size mu chi : Nat) (present : Bool) :
    List (Fin (size+1)) → MarkedTowerStatTable MarkedTowerStatLevelKey → MarkedTowerStatUpperContext K V →
      Except MarkedTowerStatUpperError (MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V)
  | [],prior,cache => .ok (prior,cache)
  | c::rest,prior,cache => match query size mu chi present c.val cache with
    | .error payload => .error payload
    | .ok run => markedTowerStatUpperLevelLoop query size mu chi present rest (markedTowerStatTableAccumulate 1 run.1 prior) run.2

noncomputable def markedTowerStatUpperLevelBody {K V : Type}
    (query : MarkedTowerStatUpperLayerQuery K V) (size mu chi : Nat) (present : Bool)
    (cache : MarkedTowerStatUpperContext K V) :
    Except MarkedTowerStatUpperError (MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V) :=
  if mu+chi+bitValue present≤size then
    markedTowerStatUpperLevelLoop query size mu chi present (finListing (size+1)).elements [] cache
  else .ok ([],cache)

noncomputable def markedTowerStatUpperLevelNatCached {K V : Type}
    (query : MarkedTowerStatUpperLevelQuery K V) (size mu chi : Nat) (present : Bool)
    (cache : MarkedTowerStatUpperContext K V) :
    Except MarkedTowerStatUpperError (MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V) :=
  match markedTowerSourceMemoFind (size,mu,chi,present) cache.memo.levels with
  | some table => .ok (table,cache)
  | none => match markedTowerStatUpperLevelBody (markedTowerStatUpperLayerNatCached query) size mu chi present cache with
    | .error payload => .error payload
    | .ok run => .ok (run.1,markedTowerStatUpperStoreLevel (size,mu,chi,present) run.1 run.2)

noncomputable def markedTowerStatUpperReferenceLayer (size mu chi : Nat) (present : Bool) (c : Nat) :
    FiniteWeightedTable MarkedTowerRefinedLevelRawKey :=
  markedTowerRawQuotientTable (Factorial c)
    (markedTowerRefinedPrunedColdTmp markedTowerRefinedPrunedColdValue size mu chi present c)

end ReducibleFlow.Formal
