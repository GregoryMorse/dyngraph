module
public import TowerOriginalIndependentPhysicalGraft
import all Init.Data.Int.Bitwise.Basic
import all Init.Data.Repr
public import DoubledTrees
public import TowerOriginalRawWholeSourceCallerPart02
import all TowerOriginalRawWholeSourceCallerPart02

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
namespace ReducibleFlow.Formal
open Classical

theorem marked_tower_stat_population_ENTIRE_reference_snoc
    (targets : Nat) (eligible : Bool) (slot : MarkedTowerStatMatrixSlot)
    (queries : List MarkedTowerStatPopulationQuery) (query : MarkedTowerStatPopulationQuery)
    (prior : FiniteWeightedTable MarkedTowerStatCategoryKey) :
    markedTowerStatPopulationReferenceLoop targets eligible slot (queries++[query]) prior=
      markedTowerStatConvolution (markedTowerStatPopulationReferenceLoop targets eligible slot queries prior)
        (markedTowerStatCategoryComponent (markedTowerStatAddedSlot query.1 slot)
          (markedTowerStatCategoryTransitions query.1.val query.2 targets eligible)) := by
  induction queries generalizing prior with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.cons_append,markedTowerStatPopulationReferenceLoop]
    exact ih _

theorem marked_tower_stat_population_ENTIRE_reference_append_one
    (targets : Nat) (eligible : Bool) (slot : MarkedTowerStatMatrixSlot)
    (doneQueries : List MarkedTowerStatPopulationQuery) (query : MarkedTowerStatPopulationQuery) :
    markedTowerStatPopulationReference targets eligible (doneQueries++[query]) slot=
      markedTowerStatConvolution (markedTowerStatPopulationReference targets eligible doneQueries slot)
        (markedTowerStatCategoryComponent (markedTowerStatAddedSlot query.1 slot)
          (markedTowerStatCategoryTransitions query.1.val query.2 targets eligible)) :=
  marked_tower_stat_population_ENTIRE_reference_snoc targets eligible slot doneQueries query _

/-- Before its physical input category is processed, a distinguished-row
product is the ordinary mass product on the same independent stock. -/
theorem marked_tower_stat_population_ENTIRE_reference_absent
    (targets : Nat) (eligible : Bool) (queries : List MarkedTowerStatPopulationQuery)
    (row column : Fin 4) (absent : row∉queries.map Prod.fst)
    (prior : FiniteWeightedTable MarkedTowerStatCategoryKey) :
    markedTowerStatPopulationReferenceLoop targets eligible (some (row,column)) queries prior=
      markedTowerStatPopulationReferenceLoop targets eligible none queries prior := by
  induction queries generalizing prior with
  | nil => rfl
  | cons query queries ih =>
    have different : row≠query.1 := fun same => absent (by simp only [List.map_cons,List.mem_cons];exact Or.inl same)
    have rest : row∉queries.map Prod.fst := fun member => absent (List.mem_cons_of_mem _ member)
    simp only [markedTowerStatPopulationReferenceLoop,markedTowerStatAddedSlot,ite_eq_right different]
    exact ih rest _

def MarkedTowerStatSlotActive (queries : List MarkedTowerStatPopulationQuery) (slot : MarkedTowerStatMatrixSlot) : Prop :=
  match slot with | none => True | some pair => pair.1∈queries.map Prod.fst

def MarkedTowerStatPopulationPrefixModels (targets : Nat) (eligible : Bool)
    (doneQueries : List MarkedTowerStatPopulationQuery) (states : MarkedTowerStatPopulationTable) : Prop :=
  ∀ slot observe,weightedTableObservation (markedTowerStatPopulationComponent slot states) observe=
    if MarkedTowerStatSlotActive doneQueries slot then
      weightedTableObservation (markedTowerStatPopulationReference targets eligible doneQueries slot) observe else 0

theorem marked_tower_stat_population_ENTIRE_initial_models (targets : Nat) (eligible : Bool) :
    MarkedTowerStatPopulationPrefixModels targets eligible [] markedTowerStatPopulationInitial := by
  intro slot observe
  cases slot <;> simp [markedTowerStatPopulationInitial,markedTowerStatPopulationComponent,markedTowerStatMatrixComponent,
    MarkedTowerStatSlotActive,markedTowerStatPopulationReference,markedTowerStatPopulationReferenceLoop,weightedTableObservation]

theorem marked_tower_stat_population_ENTIRE_active_models
    (targets : Nat) (eligible : Bool) (doneQueries : List MarkedTowerStatPopulationQuery)
    (states : MarkedTowerStatPopulationTable) (models : MarkedTowerStatPopulationPrefixModels targets eligible doneQueries states)
    (slot : MarkedTowerStatMatrixSlot) (active : MarkedTowerStatSlotActive doneQueries slot) (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation (markedTowerStatPopulationComponent slot states) observe=
      weightedTableObservation (markedTowerStatPopulationReference targets eligible doneQueries slot) observe := by
  have original := models slot observe
  rw [ite_eq_left active] at original
  exact original

theorem marked_tower_stat_population_ENTIRE_inactive_models
    (targets : Nat) (eligible : Bool) (doneQueries : List MarkedTowerStatPopulationQuery)
    (states : MarkedTowerStatPopulationTable) (models : MarkedTowerStatPopulationPrefixModels targets eligible doneQueries states)
    (slot : MarkedTowerStatMatrixSlot) (inactive : ¬MarkedTowerStatSlotActive doneQueries slot) (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation (markedTowerStatPopulationComponent slot states) observe=0 := by
  have original := models slot observe
  rw [ite_eq_right inactive] at original
  exact original

/-- Actual prefix order discharges the source row-replacement condition.
All mass and sixteen matrix components are retained jointly. -/
theorem marked_tower_stat_population_ENTIRE_step_models
    (targets : Nat) (eligible : Bool) (doneQueries : List MarkedTowerStatPopulationQuery)
    (query : MarkedTowerStatPopulationQuery) (fresh : query.1∉doneQueries.map Prod.fst)
    (states : MarkedTowerStatPopulationTable) (models : MarkedTowerStatPopulationPrefixModels targets eligible doneQueries states) :
    MarkedTowerStatPopulationPrefixModels targets eligible (doneQueries++[query]) (markedTowerStatPopulationStep query targets eligible states) := by
  intro slot observe
  rw [marked_tower_stat_population_ENTIRE_step_observation,marked_tower_stat_population_ENTIRE_convolution_observation]
  cases slot with
  | none =>
    rw [ite_eq_left (show MarkedTowerStatSlotActive (doneQueries++[query]) none from True.intro)]
    rw [marked_tower_stat_population_ENTIRE_reference_append_one,marked_tower_stat_population_ENTIRE_convolution_observation]
    simpa only [markedTowerStatPriorSlot,markedTowerStatAddedSlot] using
      marked_tower_stat_population_ENTIRE_active_models targets eligible doneQueries states models none True.intro (fun key => weightedTableObservation (markedTowerStatCategoryComponent none
        (markedTowerStatCategoryTransitions query.1.val query.2 targets eligible)) (fun other => observe (markedTowerStatKeyAdd key other)))
  | some pair =>
    rcases pair with ⟨row,column⟩
    by_cases same : row=query.1
    · subst row
      have active : MarkedTowerStatSlotActive (doneQueries++[query]) (some (query.1,column)) := by
        simp only [MarkedTowerStatSlotActive,List.map_append,List.map_singleton,List.mem_append,List.mem_singleton]
        exact Or.inr trivial
      rw [ite_eq_left active,marked_tower_stat_population_ENTIRE_reference_append_one,
        marked_tower_stat_population_ENTIRE_convolution_observation]
      rw [show markedTowerStatPopulationReference targets eligible doneQueries (some (query.1,column))=
        markedTowerStatPopulationReference targets eligible doneQueries none from
          marked_tower_stat_population_ENTIRE_reference_absent targets eligible doneQueries query.1 column fresh _]
      simpa only [markedTowerStatPriorSlot,markedTowerStatAddedSlot,ite_true] using
        marked_tower_stat_population_ENTIRE_active_models targets eligible doneQueries states models none True.intro (fun key => weightedTableObservation (markedTowerStatCategoryComponent (some column)
          (markedTowerStatCategoryTransitions query.1.val query.2 targets eligible)) (fun other => observe (markedTowerStatKeyAdd key other)))
    · by_cases present : row∈doneQueries.map Prod.fst
      · have active : MarkedTowerStatSlotActive (doneQueries++[query]) (some (row,column)) := by
          simp only [MarkedTowerStatSlotActive,List.map_append,List.map_singleton,List.mem_append,List.mem_singleton]
          exact Or.inl present
        rw [ite_eq_left active,marked_tower_stat_population_ENTIRE_reference_append_one,
          marked_tower_stat_population_ENTIRE_convolution_observation]
        simpa only [markedTowerStatPriorSlot,markedTowerStatAddedSlot,ite_eq_right same] using
          marked_tower_stat_population_ENTIRE_active_models targets eligible doneQueries states models (some (row,column)) present (fun key => weightedTableObservation (markedTowerStatCategoryComponent none
            (markedTowerStatCategoryTransitions query.1.val query.2 targets eligible)) (fun other => observe (markedTowerStatKeyAdd key other)))
      · have inactive : ¬MarkedTowerStatSlotActive (doneQueries++[query]) (some (row,column)) := by
          simp only [MarkedTowerStatSlotActive,List.map_append,List.map_singleton,List.mem_append,List.mem_singleton]
          intro member
          exact member.elim present same
        rw [ite_eq_right inactive]
        simpa only [markedTowerStatPriorSlot,markedTowerStatAddedSlot,ite_eq_right same] using
          marked_tower_stat_population_ENTIRE_inactive_models targets eligible doneQueries states models (some (row,column)) present (fun key => weightedTableObservation (markedTowerStatCategoryComponent none
            (markedTowerStatCategoryTransitions query.1.val query.2 targets eligible)) (fun other => observe (markedTowerStatKeyAdd key other)))

/-- Every prefix condition is derived from the actual duplicate-free
input category word. No matrix-row condition is supplied to execution. -/
theorem marked_tower_stat_population_ENTIRE_loop_models
    (targets : Nat) (eligible : Bool) (queries doneQueries : List MarkedTowerStatPopulationQuery)
    (distinct : ((doneQueries++queries).map Prod.fst).Nodup) (states : MarkedTowerStatPopulationTable)
    (models : MarkedTowerStatPopulationPrefixModels targets eligible doneQueries states) :
    MarkedTowerStatPopulationPrefixModels targets eligible (doneQueries++queries)
      (markedTowerStatPopulationLoop targets eligible queries states) := by
  induction queries generalizing doneQueries states with
  | nil => simpa only [markedTowerStatPopulationLoop,List.append_nil] using models
  | cons query queries ih =>
    have split : (doneQueries.map Prod.fst++query.1::queries.map Prod.fst).Nodup := by
      simpa only [List.map_append,List.map_cons] using distinct
    have fresh : query.1∉doneQueries.map Prod.fst := fun member =>
      (List.nodup_append.mp split).2.2 query.1 member query.1 List.mem_cons_self rfl
    have next : (((doneQueries++[query])++queries).map Prod.fst).Nodup := by
      simpa only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append] using split
    have continued := ih (doneQueries++[query]) next (markedTowerStatPopulationStep query targets eligible states)
      (marked_tower_stat_population_ENTIRE_step_models targets eligible doneQueries query fresh states models)
    simpa only [markedTowerStatPopulationLoop,List.append_assoc,List.cons_append,List.nil_append] using continued

/-- ENTIRE actual four-category population matrix has its independent
category-product interpretation at every full joint output key and every
matrix entry, for ALL four population sizes/target/eligibility inputs. -/
theorem marked_tower_stat_population_ENTIRE_all_components
    (counts : Fin 4 → Nat) (targets : Nat) (eligible : Bool)
    (slot : MarkedTowerStatMatrixSlot) (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation (markedTowerStatPopulationComponent slot
      (markedTowerStatPopulationTransitions counts targets eligible)) observe=
      weightedTableObservation (markedTowerStatPopulationReference targets eligible (markedTowerStatPopulationQueries counts) slot) observe := by
  have distinct : ((markedTowerStatPopulationQueries counts).map Prod.fst).Nodup := by
    unfold markedTowerStatPopulationQueries
    rw [List.map_map]
    change (List.map id (finListing 4).elements).Nodup
    rw [List.map_id]
    exact (finListing 4).nodup
  have modeled := marked_tower_stat_population_ENTIRE_loop_models targets eligible (markedTowerStatPopulationQueries counts) []
    (by simpa only [List.nil_append] using distinct) markedTowerStatPopulationInitial
    (marked_tower_stat_population_ENTIRE_initial_models targets eligible)
  have active : MarkedTowerStatSlotActive (markedTowerStatPopulationQueries counts) slot := by
    cases slot with
    | none => trivial
    | some pair =>
      change pair.1∈((finListing 4).elements.map (fun category => (category,counts category))).map Prod.fst
      rw [List.map_map]
      change pair.1∈List.map id (finListing 4).elements
      rw [List.map_id]
      exact (finListing 4).complete pair.1
  simpa only [List.nil_append,ite_eq_left active,markedTowerStatPopulationTransitions] using modeled slot observe

/-- Independent labeled category stocks. Mass uses ALL labels; a power
component distinguishes one label and independently assigns all others. -/
noncomputable def markedTowerStatPopulationLabeledCategory (category : Nat) :
    Nat → Nat → Bool → Option (Fin 4) → FiniteWeightedTable MarkedTowerStatCategoryKey
  | 0,_,_,slot => [(([0,0,0,0],0),match slot with | none => 1 | some _ => 0)]
  | n+1,targets,eligible,slot =>
    let cells := markedTowerStatCategoryCells category targets eligible
    let classes := finListing cells.length
    let cell := fun i : Fin cells.length => cells[i.val]'i.isLt
    match slot with
    | none =>
      (generalPiListing (finListing (n+1)) (fun _ => classes)).elements.map (fun tags =>
        (markedTowerStatCellKey classes cell (fun i => (colorPopulationVector (finListing (n+1)) tags i).val),
          ((finListing (n+1)).elements.map (fun v => ((cell (tags v)).mass : Int))).prod))
    | some output =>
      classes.elements.flatMap (fun chosen =>
        (generalPiListing (finListing n) (fun _ => classes)).elements.map (fun tags =>
          (markedTowerStatCellKey classes cell
            (markedTowerStatRaiseCounts (fun i => (colorPopulationVector (finListing n) tags i).val) chosen),
            ((finListing n).elements.map (fun v => ((cell (tags v)).mass : Int))).prod*
              ((cell chosen).power : Int)*(if (cell chosen).category=output then 1 else 0))))

theorem marked_tower_stat_population_ENTIRE_category_labeled
    (category multiplicity targets : Nat) (eligible : Bool) (slot : Option (Fin 4))
    (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation (markedTowerStatCategoryComponent slot
      (markedTowerStatCategoryTransitions category multiplicity targets eligible)) observe=
      weightedTableObservation (markedTowerStatPopulationLabeledCategory category multiplicity targets eligible slot) observe := by
  cases multiplicity with
  | zero => cases slot <;> rfl
  | succ n =>
    cases slot with
    | none =>
      have mass := marked_tower_stat_category_ENTIRE_actual_mass category n targets eligible observe
      simpa only [markedTowerStatPopulationLabeledCategory,weightedTableObservation,List.map_map,Function.comp_def] using mass
    | some output =>
      have power := marked_tower_stat_category_ENTIRE_actual_power category n targets eligible output observe
      simp only [markedTowerStatPopulationLabeledCategory]
      rw [marked_tower_source_table_ENTIRE_flatMap_observation]
      simpa only [weightedTableObservation,List.map_map,Function.comp_def,Int.mul_assoc] using power

noncomputable def markedTowerStatPopulationLabeledLoop (targets : Nat) (eligible : Bool) (slot : MarkedTowerStatMatrixSlot) :
    List MarkedTowerStatPopulationQuery → FiniteWeightedTable MarkedTowerStatCategoryKey → FiniteWeightedTable MarkedTowerStatCategoryKey
  | [],prior => prior
  | query::queries,prior => markedTowerStatPopulationLabeledLoop targets eligible slot queries
      (markedTowerStatConvolution prior (markedTowerStatPopulationLabeledCategory query.1.val query.2 targets eligible
        (markedTowerStatAddedSlot query.1 slot)))

noncomputable def markedTowerStatPopulationLabeledProduct (counts : Fin 4 → Nat) (targets : Nat) (eligible : Bool)
    (slot : MarkedTowerStatMatrixSlot) : FiniteWeightedTable MarkedTowerStatCategoryKey :=
  markedTowerStatPopulationLabeledLoop targets eligible slot (markedTowerStatPopulationQueries counts) [(([0,0,0,0],0),1)]

theorem marked_tower_stat_population_ENTIRE_convolution_congr
    (first other second next : FiniteWeightedTable MarkedTowerStatCategoryKey)
    (firstSame : ∀ observe,weightedTableObservation first observe=weightedTableObservation other observe)
    (secondSame : ∀ observe,weightedTableObservation second observe=weightedTableObservation next observe)
    (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation (markedTowerStatConvolution first second) observe=
      weightedTableObservation (markedTowerStatConvolution other next) observe := by
  rw [marked_tower_stat_population_ENTIRE_convolution_observation,marked_tower_stat_population_ENTIRE_convolution_observation]
  rw [firstSame]
  apply weighted_table_observation_congr
  intro key
  exact secondSame (fun secondKey => observe (markedTowerStatKeyAdd key secondKey))

theorem marked_tower_stat_population_ENTIRE_labeled_loop
    (targets : Nat) (eligible : Bool) (slot : MarkedTowerStatMatrixSlot) (queries : List MarkedTowerStatPopulationQuery)
    (first second : FiniteWeightedTable MarkedTowerStatCategoryKey)
    (same : ∀ observe,weightedTableObservation first observe=weightedTableObservation second observe)
    (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation (markedTowerStatPopulationReferenceLoop targets eligible slot queries first) observe=
      weightedTableObservation (markedTowerStatPopulationLabeledLoop targets eligible slot queries second) observe := by
  induction queries generalizing first second with
  | nil => exact same observe
  | cons query queries ih =>
    exact ih _ _ (fun consume => marked_tower_stat_population_ENTIRE_convolution_congr first second _ _ same
      (fun consume => marked_tower_stat_population_ENTIRE_category_labeled query.1.val query.2 targets eligible _ consume) consume)

/-- END-TO-END all four actual source classes: scalar mass and EVERY
matrix entry are the complete independent labeled category-cell product,
with all four populations and emitted shots retained jointly. -/
theorem marked_tower_stat_population_ENTIRE_labeled_components
    (counts : Fin 4 → Nat) (targets : Nat) (eligible : Bool)
    (slot : MarkedTowerStatMatrixSlot) (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation (markedTowerStatPopulationComponent slot
      (markedTowerStatPopulationTransitions counts targets eligible)) observe=
      weightedTableObservation (markedTowerStatPopulationLabeledProduct counts targets eligible slot) observe :=
  (marked_tower_stat_population_ENTIRE_all_components counts targets eligible slot observe).trans
    (marked_tower_stat_population_ENTIRE_labeled_loop targets eligible slot (markedTowerStatPopulationQueries counts)
      _ _ (fun _ => rfl) observe)

/-- Literal four-input linear map used by _ffdp_stat_apply. -/
def markedTowerStatPopulationApply (sums : Fin 4 → Int) (matrix : MarkedTowerStatMatrix) (output : Fin 4) : Int :=
  ((finListing 4).elements.map (fun input => sums input*matrix input output)).sum

def markedTowerStatPopulationAppliedTable (sums : Fin 4 → Int) (output : Fin 4) (table : MarkedTowerStatPopulationTable) :
    FiniteWeightedTable MarkedTowerStatCategoryKey := table.map (fun row => (row.1,markedTowerStatPopulationApply sums row.2.2 output))

theorem marked_tower_stat_population_ENTIRE_literal_apply
    (sums : Fin 4 → Int) (matrix : MarkedTowerStatMatrix) (output : Fin 4) :
    markedTowerStatPopulationApply sums matrix output=
      sums 0*matrix 0 output+sums 1*matrix 1 output+sums 2*matrix 2 output+sums 3*matrix 3 output := by
  change sums 0*matrix 0 output+(sums 1*matrix 1 output+(sums 2*matrix 2 output+(sums 3*matrix 3 output+0)))=_
  omega

theorem marked_tower_stat_population_ENTIRE_apply_observation
    (sums : Fin 4 → Int) (output : Fin 4) (table : MarkedTowerStatPopulationTable) (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation (markedTowerStatPopulationAppliedTable sums output table) observe=
      ((finListing 4).elements.map (fun input => sums input*
        weightedTableObservation (markedTowerStatPopulationComponent (some (input,output)) table) observe)).sum := by
  unfold markedTowerStatPopulationAppliedTable weightedTableObservation
  simp only [List.map_map,Function.comp_def,markedTowerStatPopulationApply]
  have expand := congrArg List.sum (List.map_congr_left (l:=table) (fun row _ =>
    (sum_map_mul_right_integer (finListing 4).elements (observe row.1) (fun input => sums input*row.2.2 input output)).symm))
  rw [expand,sum_map_exchange_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro input _
  rw [←sum_map_mul_left_integer]
  simp only [markedTowerStatPopulationComponent,List.map_map,Function.comp_def,markedTowerStatMatrixComponent]
  apply congrArg List.sum
  apply List.map_congr_left
  intro row _
  exact Int.mul_assoc _ _ _

/-- Arbitrary actual input sums use the SAME source matrix. No equality
of positive degrees or supplied population/power grammar is needed. -/
theorem marked_tower_stat_population_ENTIRE_applied_labeled_product
    (counts : Fin 4 → Nat) (targets : Nat) (eligible : Bool) (sums : Fin 4 → Int)
    (output : Fin 4) (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation (markedTowerStatPopulationAppliedTable sums output
      (markedTowerStatPopulationTransitions counts targets eligible)) observe=
      ((finListing 4).elements.map (fun input => sums input*
        weightedTableObservation (markedTowerStatPopulationLabeledProduct counts targets eligible (some (input,output))) observe)).sum := by
  rw [marked_tower_stat_population_ENTIRE_apply_observation]
  apply congrArg List.sum
  apply List.map_congr_left
  intro input _
  rw [marked_tower_stat_population_ENTIRE_labeled_components]

/-- Actual mass/matrix dictionary positions depend on first key occurrence,
including zero masses and zero rows. Every matrix field shares these keys. -/
theorem marked_tower_stat_population_ENTIRE_dictionary
    (rows : MarkedTowerStatPopulationTable) :
    let table := markedTowerStatPopulationAddLoop rows []
    (table.map Prod.fst).Nodup ∧ table.map Prod.fst=markedTowerSourceFirstKeys (rows.map Prod.fst) [] ∧
      ∀ key,key∈table.map Prod.fst ↔ key∈rows.map Prod.fst := by
  have projected := congrArg (List.map Prod.fst) (marked_tower_stat_population_ENTIRE_add_loop_component none rows [])
  have keys : (markedTowerStatPopulationAddLoop rows []).map Prod.fst=
      (markedTowerSourceOrderedCellLoop 1 (markedTowerStatPopulationComponent none rows) []).map Prod.fst := by
    simpa only [markedTowerStatPopulationComponent,List.map_map,Function.comp_def,List.map_nil] using projected
  refine ⟨?_,?_,?_⟩
  · rw [keys]
    exact marked_tower_source_cell_loop_ENTIRE_unique 1 _ [] List.nodup_nil
  · rw [keys,marked_tower_source_cell_loop_ENTIRE_ordered_keys]
    simp only [markedTowerStatPopulationComponent,List.map_map,Function.comp_def,List.map_nil]
  · intro key
    rw [keys,marked_tower_source_cell_loop_ENTIRE_key_support]
    simp only [markedTowerStatPopulationComponent,List.map_map,Function.comp_def,List.map_nil,List.not_mem_nil,false_or]

theorem marked_tower_stat_population_ENTIRE_loop_unique
    (targets : Nat) (eligible : Bool) (queries : List MarkedTowerStatPopulationQuery)
    (prior : MarkedTowerStatPopulationTable) (unique : (prior.map Prod.fst).Nodup) :
    ((markedTowerStatPopulationLoop targets eligible queries prior).map Prod.fst).Nodup := by
  induction queries generalizing prior with
  | nil => exact unique
  | cons query queries ih =>
    exact ih (markedTowerStatPopulationStep query targets eligible prior)
      (marked_tower_stat_population_ENTIRE_dictionary _).1

/-- Source values at a literal dictionary entry are recovered by its
unique raw key, simultaneously for every matrix or mass component. -/
theorem marked_tower_stat_population_ENTIRE_entry_component
    (slot : MarkedTowerStatMatrixSlot) (table : MarkedTowerStatPopulationTable) (unique : (table.map Prod.fst).Nodup)
    (entry : MarkedTowerStatCategoryKey×MarkedTowerStatPopulationValue) (member : entry∈table) :
    weightedTableLookup (markedTowerStatPopulationComponent slot table) entry.1=markedTowerStatMatrixComponent slot entry.2 := by
  have projectedUnique : ((markedTowerStatPopulationComponent slot table).map Prod.fst).Nodup := by
    simpa only [markedTowerStatPopulationComponent,List.map_map,Function.comp_def] using unique
  exact marked_tower_source_table_ENTIRE_entry_lookup _ projectedUnique (entry.1,markedTowerStatMatrixComponent slot entry.2)
    (List.mem_map.mpr ⟨entry,member,rfl⟩)

/-- EVERY unprocessed physical input row is literally zero in EVERY
actual source dictionary entry. The condition is derived from its full
executed prefix, not assumed by the source row-replacement theorem. -/
theorem marked_tower_stat_population_ENTIRE_unprocessed_row
    (targets : Nat) (eligible : Bool) (queries : List MarkedTowerStatPopulationQuery)
    (distinct : (queries.map Prod.fst).Nodup) (row column : Fin 4) (absent : row∉queries.map Prod.fst)
    (entry : MarkedTowerStatCategoryKey×MarkedTowerStatPopulationValue)
    (member : entry∈markedTowerStatPopulationLoop targets eligible queries markedTowerStatPopulationInitial) :
    entry.2.2 row column=0 := by
  have modeled := marked_tower_stat_population_ENTIRE_loop_models targets eligible queries []
    (by simpa only [List.nil_append] using distinct) markedTowerStatPopulationInitial
    (marked_tower_stat_population_ENTIRE_initial_models targets eligible)
  have frame : MarkedTowerStatPopulationPrefixModels targets eligible queries
      (markedTowerStatPopulationLoop targets eligible queries markedTowerStatPopulationInitial) := by
    simpa only [List.nil_append] using modeled
  have unique := marked_tower_stat_population_ENTIRE_loop_unique targets eligible queries markedTowerStatPopulationInitial (by simp [markedTowerStatPopulationInitial])
  have lookup := marked_tower_stat_population_ENTIRE_entry_component (some (row,column)) _ unique entry member
  have empty : weightedTableLookup (markedTowerStatPopulationComponent (some (row,column))
      (markedTowerStatPopulationLoop targets eligible queries markedTowerStatPopulationInitial)) entry.1=0 := by
    unfold weightedTableLookup
    apply marked_tower_stat_population_ENTIRE_inactive_models targets eligible queries _ frame (some (row,column)) absent
  exact lookup.symm.trans empty

/-- Exact source key order and support at EACH actual four-class stage. -/
theorem marked_tower_stat_population_ENTIRE_step_dictionary
    (query : MarkedTowerStatPopulationQuery) (targets : Nat) (eligible : Bool) (prior : MarkedTowerStatPopulationTable) :
    let rows := markedTowerStatPopulationRawStep query.1 query.2 targets eligible prior
    let table := markedTowerStatPopulationStep query targets eligible prior
    (table.map Prod.fst).Nodup ∧ table.map Prod.fst=markedTowerSourceFirstKeys (rows.map Prod.fst) [] ∧
      ∀ key,key∈table.map Prod.fst ↔ key∈rows.map Prod.fst :=
  marked_tower_stat_population_ENTIRE_dictionary _

theorem marked_tower_stat_population_ENTIRE_actual_unique
    (counts : Fin 4 → Nat) (targets : Nat) (eligible : Bool) :
    ((markedTowerStatPopulationTransitions counts targets eligible).map Prod.fst).Nodup :=
  marked_tower_stat_population_ENTIRE_loop_unique targets eligible _ markedTowerStatPopulationInitial (by simp [markedTowerStatPopulationInitial])

/-- All actual output count tuples have four coordinates. No default
array access in key addition is justified by a supplied shape premise. -/
theorem marked_tower_stat_population_ENTIRE_step_key_width
    (query : MarkedTowerStatPopulationQuery) (targets : Nat) (eligible : Bool) (prior : MarkedTowerStatPopulationTable)
    (entry : MarkedTowerStatCategoryKey×MarkedTowerStatPopulationValue)
    (member : entry∈markedTowerStatPopulationStep query targets eligible prior) : entry.1.1.length=4 := by
  have keyMember := (marked_tower_stat_population_ENTIRE_step_dictionary query targets eligible prior).2.2 entry.1
    |>.mp (List.mem_map.mpr ⟨entry,member,rfl⟩)
  obtain ⟨raw,inside,same⟩ := List.mem_map.mp keyMember
  obtain ⟨previous,_,addedInside⟩ := List.mem_flatMap.mp inside
  obtain ⟨added,_,rfl⟩ := List.mem_map.mp addedInside
  have width : (markedTowerStatPopulationCombine query.1 previous added).1.1.length=4 := List.length_ofFn
  exact (congrArg (fun key : MarkedTowerStatCategoryKey => key.1.length) same).symm.trans width

theorem marked_tower_stat_population_ENTIRE_loop_key_width
    (targets : Nat) (eligible : Bool) (queries : List MarkedTowerStatPopulationQuery) (prior : MarkedTowerStatPopulationTable)
    (width : ∀ entry∈prior,entry.1.1.length=4) :
    ∀ entry∈markedTowerStatPopulationLoop targets eligible queries prior,entry.1.1.length=4 := by
  induction queries generalizing prior with
  | nil => exact width
  | cons query queries ih =>
    exact ih _ (fun entry member => marked_tower_stat_population_ENTIRE_step_key_width query targets eligible prior entry member)

theorem marked_tower_stat_population_ENTIRE_actual_key_width
    (counts : Fin 4 → Nat) (targets : Nat) (eligible : Bool) :
    ∀ entry∈markedTowerStatPopulationTransitions counts targets eligible,entry.1.1.length=4 := by
  apply marked_tower_stat_population_ENTIRE_loop_key_width
  intro entry member
  have same := List.mem_singleton.mp member
  subst entry
  rfl

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- A source ordinal overwrite is the complete reduced cell-population
word, with every other position and the original order retained. -/
theorem marked_tower_stat_lower_ENTIRE_reduced_word
    {I : Type} [DecidableEq I] (labels : List I) (distinct : labels.Nodup) (chosen : I) (member : chosen∈labels)
    (counts : I → Nat) :
    labels.map (markedTowerStatLowerCounts counts chosen)=
      (labels.map counts).set (labels.idxOf chosen) (counts chosen-1) := by
  apply List.ext_getElem
  · simp only [List.length_map,List.length_set]
  · intro index first second
    have bound : index<labels.length := by simpa only [List.length_map] using first
    have chosenBound := List.idxOf_lt_length_of_mem member
    simp only [List.getElem_map,List.getElem_set]
    by_cases same : labels[index]=chosen
    · have position : labels.idxOf chosen=index := by
        rw [←same]
        exact distinct.idxOf_getElem index bound
      simp only [markedTowerStatLowerCounts,same,ite_true,position]
    · have position : labels.idxOf chosen≠index := by
        intro equal
        have read := List.getElem_idxOf chosenBound
        exact same (by simpa only [equal] using read)
      simp only [markedTowerStatLowerCounts,ite_eq_right same,ite_eq_right position]

noncomputable def markedTowerStatLiteralReducedParts {I : Type} [DecidableEq I]
    (classes : FiniteListing I) (total : Nat) (parts : NumericCompositionRow total classes) (chosen : I) : List Nat :=
  let position := classes.elements.idxOf chosen
  have bound : position<parts.val.length := by
    rw [((numeric_weak_compositions_mem classes.elements.length total parts.val).mp parts.property).1]
    exact List.idxOf_lt_length_of_mem (classes.complete chosen)
  parts.val.set position (parts.val[position]'bound-1)

theorem marked_tower_stat_lower_ENTIRE_reduced_parts_coordinates
    {I : Type} [DecidableEq I] (classes : FiniteListing I) (total : Nat)
    (parts : NumericCompositionRow total classes) (chosen : I) :
    markedTowerStatLiteralReducedParts classes total parts chosen=
      classes.elements.map (markedTowerStatLowerCounts
        (fun i => ((numericCompositionPopulation total classes parts).val i).val) chosen) := by
  have word := marked_tower_stat_lower_ENTIRE_reduced_word classes.elements classes.nodup chosen (classes.complete chosen)
    (fun i => ((numericCompositionPopulation total classes parts).val i).val)
  have coordinates := numeric_composition_vector_parts total classes parts
  change classes.elements.map (fun i => ((numericCompositionPopulation total classes parts).val i).val)=parts.val at coordinates
  rw [coordinates] at word
  exact word.symm

/-- One actual chosen-index multinomial query. Its returned value feeds
the power coefficient before the next index can query the shared LRU. -/
noncomputable def markedTowerStatLowerPoint {I : Type} [DecidableEq I]
    (classes : FiniteListing I) (n : Nat) (cell : I → MarkedTowerStatCell)
    (parts : NumericCompositionRow (n+1) classes) (chosen : I) (stock : MarkedTowerRefinedSourceLowerStock) :
    Int×MarkedTowerRefinedSourceLowerStock :=
  let counts := numericCompositionPopulation (n+1) classes parts
  let reduced := markedTowerStatLiteralReducedParts classes (n+1) parts chosen
  let run := markedTowerRefinedSourceLowerMultinomial n reduced stock
  let other := (classes.elements.map (fun i => (cell i).mass^
    markedTowerStatLowerCounts (fun i => (counts.val i).val) chosen i)).prod
  (((run.1*(cell chosen).power*other : Nat) : Int),run.2)

theorem marked_tower_stat_lower_ENTIRE_point_value
    {I : Type} [DecidableEq I] (classes : FiniteListing I) (n : Nat) (cell : I → MarkedTowerStatCell)
    (parts : NumericCompositionRow (n+1) classes) (chosen : I) (stock : MarkedTowerRefinedSourceLowerStock) :
    (markedTowerStatLowerPoint classes n cell parts chosen stock).1=
      markedTowerStatReducedCoefficient classes n (fun i => (cell i).mass) (fun i => (cell i).power)
        (fun i => ((numericCompositionPopulation (n+1) classes parts).val i).val) chosen := by
  unfold markedTowerStatLowerPoint markedTowerStatReducedCoefficient
  dsimp only
  rw [marked_tower_refined_source_lower_ENTIRE_multinomial,marked_tower_stat_lower_ENTIRE_reduced_parts_coordinates]
  simp only [Int.natCast_mul]
  ac_rfl

/-- Source chosen-index order and positive-count skip. The actual
multinomial LRU state is passed immediately to the following index. -/
noncomputable def markedTowerStatLowerPowerLoop {I : Type} [DecidableEq I]
    (classes : FiniteListing I) (n : Nat) (cell : I → MarkedTowerStatCell) (parts : NumericCompositionRow (n+1) classes) :
    List I → (Fin 4 → Int) → MarkedTowerRefinedSourceLowerStock → (Fin 4 → Int)×MarkedTowerRefinedSourceLowerStock
  | [],prior,stock => (prior,stock)
  | chosen::choices,prior,stock =>
    if 0<((numericCompositionPopulation (n+1) classes parts).val chosen).val then
      let point := markedTowerStatLowerPoint classes n cell parts chosen stock
      markedTowerStatLowerPowerLoop classes n cell parts choices
        (fun output => prior output+point.1*(if (cell chosen).category=output then 1 else 0)) point.2
    else markedTowerStatLowerPowerLoop classes n cell parts choices prior stock

theorem marked_tower_stat_lower_ENTIRE_power_loop_value
    {I : Type} [DecidableEq I] (classes : FiniteListing I) (n : Nat) (cell : I → MarkedTowerStatCell)
    (parts : NumericCompositionRow (n+1) classes) (choices : List I) (prior : Fin 4 → Int)
    (stock : MarkedTowerRefinedSourceLowerStock) :
    (markedTowerStatLowerPowerLoop classes n cell parts choices prior stock).1=
      fun output => prior output+(choices.map (fun chosen =>
        if 0<((numericCompositionPopulation (n+1) classes parts).val chosen).val then
          markedTowerStatReducedCoefficient classes n (fun i => (cell i).mass) (fun i => (cell i).power)
            (fun i => ((numericCompositionPopulation (n+1) classes parts).val i).val) chosen*
              (if (cell chosen).category=output then 1 else 0) else 0)).sum := by
  induction choices generalizing prior stock with
  | nil => funext output;simp [markedTowerStatLowerPowerLoop]
  | cons chosen choices ih =>
    by_cases positive : 0<((numericCompositionPopulation (n+1) classes parts).val chosen).val
    · simp only [markedTowerStatLowerPowerLoop,ite_eq_left positive]
      rw [ih]
      funext output
      rw [marked_tower_stat_lower_ENTIRE_point_value]
      simp only [List.map_cons,List.sum_cons,ite_eq_left positive,Int.add_assoc]
    · simp only [markedTowerStatLowerPowerLoop,ite_eq_right positive]
      rw [ih]
      funext output
      simp only [List.map_cons,List.sum_cons,ite_eq_right positive,Int.zero_add]

/-- Real per-composition source row: mass multinomial first, then all
power-row multinomials, before the row may be merged into the dictionary. -/
noncomputable def markedTowerStatLowerRow {I : Type} [DecidableEq I]
    (classes : FiniteListing I) (n : Nat) (cell : I → MarkedTowerStatCell)
    (parts : NumericCompositionRow (n+1) classes) (stock : MarkedTowerRefinedSourceLowerStock) :
    (MarkedTowerStatCategoryKey×MarkedTowerStatCategoryValue)×MarkedTowerRefinedSourceLowerStock :=
  let counts := numericCompositionPopulation (n+1) classes parts
  let mass := markedTowerRefinedSourceLowerMultinomial (n+1) parts.val stock
  let factor := mass.1*(classes.elements.map (fun i => (cell i).mass^(counts.val i).val)).prod
  let powers := markedTowerStatLowerPowerLoop classes n cell parts classes.elements (fun _ => 0) mass.2
  ((markedTowerStatCellKey classes cell (fun i => (counts.val i).val),((factor : Int),powers.1)),powers.2)

theorem marked_tower_stat_lower_ENTIRE_row_value
    {I : Type} [DecidableEq I] (classes : FiniteListing I) (n : Nat) (cell : I → MarkedTowerStatCell)
    (parts : NumericCompositionRow (n+1) classes) (stock : MarkedTowerRefinedSourceLowerStock) :
    (markedTowerStatLowerRow classes n cell parts stock).1=
      let counts := numericCompositionPopulation (n+1) classes parts
      (markedTowerStatCellKey classes cell (fun i => (counts.val i).val),
        ((numericWeightedPopulationRowWeight (n+1) classes (fun i => (cell i).mass) counts : Int),
          markedTowerStatCategoryPowerRow classes n cell counts)) := by
  unfold markedTowerStatLowerRow
  dsimp only
  rw [marked_tower_refined_source_lower_ENTIRE_multinomial,marked_tower_stat_lower_ENTIRE_power_loop_value]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · have coordinates := numeric_composition_vector_parts (n+1) classes parts
    change classes.elements.map (fun i => ((numericCompositionPopulation (n+1) classes parts).val i).val)=parts.val at coordinates
    simp only [numericWeightedPopulationRowWeight,numericPopulationParts]
    rw [coordinates]
  · funext output
    simp only [Int.zero_add,markedTowerStatCategoryPowerRow]

/-- Actual row arithmetic, vector dictionary write, then next source row.
Only the immediately returned arithmetic-helper state is used. -/
noncomputable def markedTowerStatLowerRowLoop {I : Type} [DecidableEq I]
    (classes : FiniteListing I) (n : Nat) (cell : I → MarkedTowerStatCell) :
    List (NumericCompositionRow (n+1) classes) → MarkedTowerStatCategoryTable → MarkedTowerRefinedSourceLowerStock →
      MarkedTowerStatCategoryTable×MarkedTowerRefinedSourceLowerStock
  | [],prior,stock => (prior,stock)
  | parts::rows,prior,stock =>
    let first := markedTowerStatLowerRow classes n cell parts stock
    markedTowerStatLowerRowLoop classes n cell rows (markedTowerStatCategoryInsert first.1 prior) first.2

theorem marked_tower_stat_lower_ENTIRE_row_loop_value
    {I : Type} [DecidableEq I] (classes : FiniteListing I) (n : Nat) (cell : I → MarkedTowerStatCell)
    (rows : List (NumericCompositionRow (n+1) classes)) (prior : MarkedTowerStatCategoryTable) (stock : MarkedTowerRefinedSourceLowerStock) :
    (markedTowerStatLowerRowLoop classes n cell rows prior stock).1=
      markedTowerStatCategoryLoop (rows.map (fun parts =>
        let counts := numericCompositionPopulation (n+1) classes parts
        (markedTowerStatCellKey classes cell (fun i => (counts.val i).val),
          ((numericWeightedPopulationRowWeight (n+1) classes (fun i => (cell i).mass) counts : Int),
            markedTowerStatCategoryPowerRow classes n cell counts)))) prior := by
  induction rows generalizing prior stock with
  | nil => rfl
  | cons parts rows ih =>
    simp only [markedTowerStatLowerRowLoop,ih,List.map_cons,markedTowerStatCategoryLoop]
    rw [marked_tower_stat_lower_ENTIRE_row_value]

/-- Literal category miss with the SAME shared composition/multinomial
LRUs as all scalar/exact callers. Zero multiplicity skips both helpers. -/
noncomputable def markedTowerStatLowerCategory (category : Nat) :
    Nat → Nat → Bool → MarkedTowerRefinedSourceLowerStock → MarkedTowerStatCategoryTable×MarkedTowerRefinedSourceLowerStock
  | 0,_,_,stock => ([(([0,0,0,0],0),(1,fun _ => 0))],stock)
  | n+1,targets,eligible,stock =>
    let cells := markedTowerStatCategoryCells category targets eligible
    let classes := finListing cells.length
    let comps := markedTowerRefinedSourceLowerCompositions (n+1) cells.length stock
    let rows := markedTowerRefinedSourceLowerRows (n+1) classes comps.1 (by
      rw [fin_listing_length]
      exact marked_tower_refined_source_lower_ENTIRE_compositions (n+1) cells.length stock)
    markedTowerStatLowerRowLoop classes n (fun i => cells[i.val]'i.isLt) rows [] comps.2

theorem marked_tower_stat_lower_ENTIRE_category_value
    (category multiplicity targets : Nat) (eligible : Bool) (stock : MarkedTowerRefinedSourceLowerStock) :
    (markedTowerStatLowerCategory category multiplicity targets eligible stock).1=
      markedTowerStatCategoryTransitions category multiplicity targets eligible := by
  cases multiplicity with
  | zero => rfl
  | succ n =>
    dsimp only [markedTowerStatLowerCategory]
    rw [marked_tower_stat_lower_ENTIRE_row_loop_value,marked_tower_refined_source_lower_ENTIRE_rows]
    simp only [markedTowerStatCategoryTransitions,markedTowerStatCategoryRawRows,numericPopulationRowListing,List.map_map,Function.comp_def]

theorem marked_tower_stat_lower_ENTIRE_power_loop_cones
    {I : Type} [DecidableEq I] (classes : FiniteListing I) (n : Nat) (cell : I → MarkedTowerStatCell)
    (parts : NumericCompositionRow (n+1) classes) (choices : List I) (prior : Fin 4 → Int) (stock : MarkedTowerRefinedSourceLowerStock) :
    (markedTowerStatLowerPowerLoop classes n cell parts choices prior stock).2.cones=stock.cones := by
  induction choices generalizing prior stock with
  | nil => rfl
  | cons chosen choices ih =>
    dsimp only [markedTowerStatLowerPowerLoop]
    split
    · exact (ih _ _).trans rfl
    · exact ih _ _

theorem marked_tower_stat_lower_ENTIRE_row_cones
    {I : Type} [DecidableEq I] (classes : FiniteListing I) (n : Nat) (cell : I → MarkedTowerStatCell)
    (parts : NumericCompositionRow (n+1) classes) (stock : MarkedTowerRefinedSourceLowerStock) :
    (markedTowerStatLowerRow classes n cell parts stock).2.cones=stock.cones :=
  (marked_tower_stat_lower_ENTIRE_power_loop_cones classes n cell parts classes.elements (fun _ => 0)
    (markedTowerRefinedSourceLowerMultinomial (n+1) parts.val stock).2).trans rfl

theorem marked_tower_stat_lower_ENTIRE_row_loop_cones
    {I : Type} [DecidableEq I] (classes : FiniteListing I) (n : Nat) (cell : I → MarkedTowerStatCell)
    (rows : List (NumericCompositionRow (n+1) classes)) (prior : MarkedTowerStatCategoryTable) (stock : MarkedTowerRefinedSourceLowerStock) :
    (markedTowerStatLowerRowLoop classes n cell rows prior stock).2.cones=stock.cones := by
  induction rows generalizing prior stock with
  | nil => rfl
  | cons parts rows ih =>
    exact (ih _ _).trans (marked_tower_stat_lower_ENTIRE_row_cones classes n cell parts stock)

theorem marked_tower_stat_lower_ENTIRE_category_cones
    (category multiplicity targets : Nat) (eligible : Bool) (stock : MarkedTowerRefinedSourceLowerStock) :
    (markedTowerStatLowerCategory category multiplicity targets eligible stock).2.cones=stock.cones := by
  cases multiplicity with
  | zero => rfl
  | succ n => exact (marked_tower_stat_lower_ENTIRE_row_loop_cones _ n _ _ [] _).trans rfl

abbrev MarkedTowerStatCategoryMemoKey := Nat×Nat×Nat×Bool
abbrev MarkedTowerStatPopulationMemoKey := (Nat×Nat×Nat×Nat)×Nat×Bool

def markedTowerStatFourRead (counts : Nat×Nat×Nat×Nat) (input : Fin 4) : Nat :=
  match input.val with | 0 => counts.1 | 1 => counts.2.1 | 2 => counts.2.2.1 | _ => counts.2.2.2

def markedTowerStatFourWrite (counts : Fin 4 → Nat) : Nat×Nat×Nat×Nat := (counts 0,counts 1,counts 2,counts 3)

theorem marked_tower_stat_cached_ENTIRE_four_coordinates (counts : Fin 4 → Nat) :
    markedTowerStatFourRead (markedTowerStatFourWrite counts)=counts := by
  funext input
  have possible : input.val=0 ∨ input.val=1 ∨ input.val=2 ∨ input.val=3 := by have bound := input.isLt;omega
  rcases possible with same | same | same | same
  · have point : input=0 := Fin.ext same;rw [point];rfl
  · have point : input=1 := Fin.ext same;rw [point];rfl
  · have point : input=2 := Fin.ext same;rw [point];rfl
  · have point : input=3 := Fin.ext same;rw [point];rfl

noncomputable def markedTowerStatCategoryMemoAnswer (key : MarkedTowerStatCategoryMemoKey) : MarkedTowerStatCategoryTable :=
  markedTowerStatCategoryTransitions key.1 key.2.1 key.2.2.1 key.2.2.2

noncomputable def markedTowerStatPopulationMemoAnswer (key : MarkedTowerStatPopulationMemoKey) : MarkedTowerStatPopulationTable :=
  markedTowerStatPopulationTransitions (markedTowerStatFourRead key.1) key.2.1 key.2.2

/-- Two real statistical helper LRUs and the shared SEVEN globals.
The tree/stat-c0 LRUs are separate subsequent interfaces. -/
structure MarkedTowerStatHelperContext where
  categories : MarkedTowerRefinedSourceLowerLRU MarkedTowerStatCategoryMemoKey MarkedTowerStatCategoryTable markedTowerStatCategoryMemoAnswer
  populations : MarkedTowerRefinedSourceLowerLRU MarkedTowerStatPopulationMemoKey MarkedTowerStatPopulationTable markedTowerStatPopulationMemoAnswer
  helpers : MarkedTowerRefinedSourceLiteralGlobalStock

noncomputable def markedTowerStatHelperCold (helpers : MarkedTowerRefinedSourceLiteralGlobalStock) : MarkedTowerStatHelperContext :=
  ⟨markedTowerRefinedSourceLowerCold _ _ _,markedTowerRefinedSourceLowerCold _ _ _,helpers⟩

/-- Actual statistical category LRU. Hits skip all arithmetic; misses
store the genuine returned raw dictionary after interleaved helper calls. -/
noncomputable def markedTowerStatCategoryCached (key : MarkedTowerStatCategoryMemoKey) (cache : MarkedTowerStatHelperContext) :
    MarkedTowerStatCategoryTable×MarkedTowerStatHelperContext :=
  match markedTowerSourceMemoFind key cache.categories.rows with
  | some table => (table,cache)
  | none =>
    let run := markedTowerStatLowerCategory key.1 key.2.1 key.2.2.1 key.2.2.2 cache.helpers.lower.scalar
    have exactValue : run.1=markedTowerStatCategoryMemoAnswer key := marked_tower_stat_lower_ENTIRE_category_value _ _ _ _ _
    (run.1,{cache with
      categories:=⟨markedTowerSourceMemoStore key run.1 cache.categories.rows,
        marked_tower_source_memo_ENTIRE_store _ _ _ _ cache.categories.models exactValue⟩
      helpers:={cache.helpers with lower:={cache.helpers.lower with scalar:=run.2}}})

theorem marked_tower_stat_cached_ENTIRE_category_value
    (key : MarkedTowerStatCategoryMemoKey) (cache : MarkedTowerStatHelperContext) :
    (markedTowerStatCategoryCached key cache).1=markedTowerStatCategoryMemoAnswer key := by
  unfold markedTowerStatCategoryCached
  cases found : markedTowerSourceMemoFind key cache.categories.rows with
  | some table => exact marked_tower_source_memo_ENTIRE_find _ _ _ cache.categories.models _ found
  | none => exact marked_tower_stat_lower_ENTIRE_category_value _ _ _ _ _


theorem marked_tower_stat_cached_ENTIRE_add_loop_append
    (first second prior : MarkedTowerStatPopulationTable) :
    markedTowerStatPopulationAddLoop (first++second) prior=
      markedTowerStatPopulationAddLoop second (markedTowerStatPopulationAddLoop first prior) := by
  induction first generalizing prior with
  | nil => rfl
  | cons row rows ih =>
    simp only [List.cons_append,markedTowerStatPopulationAddLoop]
    exact ih _

/-- Actual prior-state outer loop. The category query is inside this
loop and its complete returned context feeds the next source prior row. -/
noncomputable def markedTowerStatCachedPriorLoop (query : MarkedTowerStatPopulationQuery) (targets : Nat) (eligible : Bool) :
    MarkedTowerStatPopulationTable → MarkedTowerStatPopulationTable → MarkedTowerStatHelperContext →
      MarkedTowerStatPopulationTable×MarkedTowerStatHelperContext
  | [],next,cache => (next,cache)
  | prior::priors,next,cache =>
    let added := markedTowerStatCategoryCached (query.1.val,query.2,targets,eligible) cache
    let written := markedTowerStatPopulationAddLoop (added.1.map (markedTowerStatPopulationCombine query.1 prior)) next
    markedTowerStatCachedPriorLoop query targets eligible priors written added.2

theorem marked_tower_stat_cached_ENTIRE_prior_loop_value
    (query : MarkedTowerStatPopulationQuery) (targets : Nat) (eligible : Bool)
    (priors next : MarkedTowerStatPopulationTable) (cache : MarkedTowerStatHelperContext) :
    (markedTowerStatCachedPriorLoop query targets eligible priors next cache).1=
      markedTowerStatPopulationAddLoop (markedTowerStatPopulationRawStep query.1 query.2 targets eligible priors) next := by
  induction priors generalizing next cache with
  | nil => rfl
  | cons prior priors ih =>
    simp only [markedTowerStatCachedPriorLoop,ih,marked_tower_stat_cached_ENTIRE_category_value,
      markedTowerStatCategoryMemoAnswer,markedTowerStatPopulationRawStep,List.flatMap_cons]
    rw [marked_tower_stat_cached_ENTIRE_add_loop_append]

/-- Four actual category stages, each using its returned matrix dictionary
and whole helper context before the following stage begins. -/
noncomputable def markedTowerStatCachedPopulationLoop (targets : Nat) (eligible : Bool) :
    List MarkedTowerStatPopulationQuery → MarkedTowerStatPopulationTable → MarkedTowerStatHelperContext →
      MarkedTowerStatPopulationTable×MarkedTowerStatHelperContext
  | [],prior,cache => (prior,cache)
  | query::queries,prior,cache =>
    let stage := markedTowerStatCachedPriorLoop query targets eligible prior [] cache
    markedTowerStatCachedPopulationLoop targets eligible queries stage.1 stage.2

theorem marked_tower_stat_cached_ENTIRE_population_loop_value
    (targets : Nat) (eligible : Bool) (queries : List MarkedTowerStatPopulationQuery)
    (prior : MarkedTowerStatPopulationTable) (cache : MarkedTowerStatHelperContext) :
    (markedTowerStatCachedPopulationLoop targets eligible queries prior cache).1=
      markedTowerStatPopulationLoop targets eligible queries prior := by
  induction queries generalizing prior cache with
  | nil => rfl
  | cons query queries ih =>
    simp only [markedTowerStatCachedPopulationLoop,ih,marked_tower_stat_cached_ENTIRE_prior_loop_value,
      markedTowerStatPopulationLoop,markedTowerStatPopulationStep]

/-- Actual population LRU on the complete ordered four-count tuple,
target count and return eligibility. A hit skips every category query. -/
noncomputable def markedTowerStatPopulationCached (key : MarkedTowerStatPopulationMemoKey) (cache : MarkedTowerStatHelperContext) :
    MarkedTowerStatPopulationTable×MarkedTowerStatHelperContext :=
  match markedTowerSourceMemoFind key cache.populations.rows with
  | some table => (table,cache)
  | none =>
    let run := markedTowerStatCachedPopulationLoop key.2.1 key.2.2
      (markedTowerStatPopulationQueries (markedTowerStatFourRead key.1)) markedTowerStatPopulationInitial cache
    have exactValue : run.1=markedTowerStatPopulationMemoAnswer key :=
      marked_tower_stat_cached_ENTIRE_population_loop_value _ _ _ _ _
    (run.1,{run.2 with
      populations:=⟨markedTowerSourceMemoStore key run.1 run.2.populations.rows,
        marked_tower_source_memo_ENTIRE_store _ _ _ _ run.2.populations.models exactValue⟩})

theorem marked_tower_stat_cached_ENTIRE_population_value
    (key : MarkedTowerStatPopulationMemoKey) (cache : MarkedTowerStatHelperContext) :
    (markedTowerStatPopulationCached key cache).1=markedTowerStatPopulationMemoAnswer key := by
  unfold markedTowerStatPopulationCached
  cases found : markedTowerSourceMemoFind key cache.populations.rows with
  | some table => exact marked_tower_source_memo_ENTIRE_find _ _ _ cache.populations.models _ found
  | none => exact marked_tower_stat_cached_ENTIRE_population_loop_value _ _ _ _ _


theorem marked_tower_stat_cached_ENTIRE_four_literal_tuple (counts : Nat×Nat×Nat×Nat) :
    markedTowerStatFourWrite (markedTowerStatFourRead counts)=counts := by
  rcases counts with ⟨a,b,c,d⟩
  rfl

/-- Five genuinely shared globals that neither statistical helper may
change. The two arithmetic LRUs retain their actual interleaved histories. -/
def MarkedTowerStatHelperGlobalsRetained (before after : MarkedTowerStatHelperContext) : Prop :=
  after.helpers.lower.scalar.cones=before.helpers.lower.scalar.cones ∧
  after.helpers.lower.focusData=before.helpers.lower.focusData ∧
  after.helpers.lower.masks=before.helpers.lower.masks ∧
  after.helpers.autos=before.helpers.autos ∧ after.helpers.shapes=before.helpers.shapes

theorem marked_tower_stat_cached_ENTIRE_globals_retained_refl (cache : MarkedTowerStatHelperContext) :
    MarkedTowerStatHelperGlobalsRetained cache cache := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem marked_tower_stat_cached_ENTIRE_globals_retained_trans
    {first second third : MarkedTowerStatHelperContext}
    (earlier : MarkedTowerStatHelperGlobalsRetained first second) (later : MarkedTowerStatHelperGlobalsRetained second third) :
    MarkedTowerStatHelperGlobalsRetained first third :=
  ⟨later.1.trans earlier.1,later.2.1.trans earlier.2.1,later.2.2.1.trans earlier.2.2.1,
    later.2.2.2.1.trans earlier.2.2.2.1,later.2.2.2.2.trans earlier.2.2.2.2⟩

theorem marked_tower_stat_cached_ENTIRE_category_globals
    (key : MarkedTowerStatCategoryMemoKey) (cache : MarkedTowerStatHelperContext) :
    MarkedTowerStatHelperGlobalsRetained cache (markedTowerStatCategoryCached key cache).2 := by
  unfold markedTowerStatCategoryCached
  cases found : markedTowerSourceMemoFind key cache.categories.rows with
  | some table => exact marked_tower_stat_cached_ENTIRE_globals_retained_refl cache
  | none => exact ⟨marked_tower_stat_lower_ENTIRE_category_cones _ _ _ _ _,rfl,rfl,rfl,rfl⟩

theorem marked_tower_stat_cached_ENTIRE_category_population_retained
    (key : MarkedTowerStatCategoryMemoKey) (cache : MarkedTowerStatHelperContext) :
    (markedTowerStatCategoryCached key cache).2.populations=cache.populations := by
  unfold markedTowerStatCategoryCached
  cases markedTowerSourceMemoFind key cache.categories.rows <;> rfl

theorem marked_tower_stat_cached_ENTIRE_prior_loop_globals
    (query : MarkedTowerStatPopulationQuery) (targets : Nat) (eligible : Bool)
    (priors next : MarkedTowerStatPopulationTable) (cache : MarkedTowerStatHelperContext) :
    MarkedTowerStatHelperGlobalsRetained cache (markedTowerStatCachedPriorLoop query targets eligible priors next cache).2 := by
  induction priors generalizing next cache with
  | nil => exact marked_tower_stat_cached_ENTIRE_globals_retained_refl cache
  | cons prior priors ih =>
    exact marked_tower_stat_cached_ENTIRE_globals_retained_trans
      (marked_tower_stat_cached_ENTIRE_category_globals _ cache) (ih _ _)

theorem marked_tower_stat_cached_ENTIRE_prior_loop_population_retained
    (query : MarkedTowerStatPopulationQuery) (targets : Nat) (eligible : Bool)
    (priors next : MarkedTowerStatPopulationTable) (cache : MarkedTowerStatHelperContext) :
    (markedTowerStatCachedPriorLoop query targets eligible priors next cache).2.populations=cache.populations := by
  induction priors generalizing next cache with
  | nil => rfl
  | cons prior priors ih => exact (ih _ _).trans (marked_tower_stat_cached_ENTIRE_category_population_retained _ cache)

theorem marked_tower_stat_cached_ENTIRE_population_loop_globals
    (targets : Nat) (eligible : Bool) (queries : List MarkedTowerStatPopulationQuery)
    (prior : MarkedTowerStatPopulationTable) (cache : MarkedTowerStatHelperContext) :
    MarkedTowerStatHelperGlobalsRetained cache (markedTowerStatCachedPopulationLoop targets eligible queries prior cache).2 := by
  induction queries generalizing prior cache with
  | nil => exact marked_tower_stat_cached_ENTIRE_globals_retained_refl cache
  | cons query queries ih =>
    exact marked_tower_stat_cached_ENTIRE_globals_retained_trans
      (marked_tower_stat_cached_ENTIRE_prior_loop_globals query targets eligible prior [] cache) (ih _ _)

theorem marked_tower_stat_cached_ENTIRE_population_loop_population_retained
    (targets : Nat) (eligible : Bool) (queries : List MarkedTowerStatPopulationQuery)
    (prior : MarkedTowerStatPopulationTable) (cache : MarkedTowerStatHelperContext) :
    (markedTowerStatCachedPopulationLoop targets eligible queries prior cache).2.populations=cache.populations := by
  induction queries generalizing prior cache with
  | nil => rfl
  | cons query queries ih => exact (ih _ _).trans (marked_tower_stat_cached_ENTIRE_prior_loop_population_retained query targets eligible prior [] cache)

theorem marked_tower_stat_cached_ENTIRE_population_globals
    (key : MarkedTowerStatPopulationMemoKey) (cache : MarkedTowerStatHelperContext) :
    MarkedTowerStatHelperGlobalsRetained cache (markedTowerStatPopulationCached key cache).2 := by
  unfold markedTowerStatPopulationCached
  cases found : markedTowerSourceMemoFind key cache.populations.rows with
  | some table => exact marked_tower_stat_cached_ENTIRE_globals_retained_refl cache
  | none => exact marked_tower_stat_cached_ENTIRE_population_loop_globals _ _ _ _ _

theorem marked_tower_stat_cached_ENTIRE_category_hit
    (key : MarkedTowerStatCategoryMemoKey) (cache : MarkedTowerStatHelperContext) (table : MarkedTowerStatCategoryTable)
    (found : markedTowerSourceMemoFind key cache.categories.rows=some table) :
    markedTowerStatCategoryCached key cache=(table,cache) := by
  unfold markedTowerStatCategoryCached
  rw [found]

theorem marked_tower_stat_cached_ENTIRE_category_returned_stored
    (key : MarkedTowerStatCategoryMemoKey) (cache : MarkedTowerStatHelperContext) :
    let run := markedTowerStatCategoryCached key cache
    markedTowerSourceMemoFind key run.2.categories.rows=some run.1 := by
  unfold markedTowerStatCategoryCached
  cases found : markedTowerSourceMemoFind key cache.categories.rows with
  | some table => exact found
  | none => exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_stat_cached_ENTIRE_category_repeat
    (key : MarkedTowerStatCategoryMemoKey) (cache : MarkedTowerStatHelperContext) :
    let run := markedTowerStatCategoryCached key cache
    markedTowerStatCategoryCached key run.2=run :=
  marked_tower_stat_cached_ENTIRE_category_hit key _ _ (marked_tower_stat_cached_ENTIRE_category_returned_stored key cache)

theorem marked_tower_stat_cached_ENTIRE_population_hit
    (key : MarkedTowerStatPopulationMemoKey) (cache : MarkedTowerStatHelperContext) (table : MarkedTowerStatPopulationTable)
    (found : markedTowerSourceMemoFind key cache.populations.rows=some table) :
    markedTowerStatPopulationCached key cache=(table,cache) := by
  unfold markedTowerStatPopulationCached
  rw [found]

theorem marked_tower_stat_cached_ENTIRE_population_returned_stored
    (key : MarkedTowerStatPopulationMemoKey) (cache : MarkedTowerStatHelperContext) :
    let run := markedTowerStatPopulationCached key cache
    markedTowerSourceMemoFind key run.2.populations.rows=some run.1 := by
  unfold markedTowerStatPopulationCached
  cases found : markedTowerSourceMemoFind key cache.populations.rows with
  | some table => exact found
  | none => exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_stat_cached_ENTIRE_population_repeat
    (key : MarkedTowerStatPopulationMemoKey) (cache : MarkedTowerStatHelperContext) :
    let run := markedTowerStatPopulationCached key cache
    markedTowerStatPopulationCached key run.2=run :=
  marked_tower_stat_cached_ENTIRE_population_hit key _ _ (marked_tower_stat_cached_ENTIRE_population_returned_stored key cache)

theorem marked_tower_stat_lower_ENTIRE_category_zero_execution
    (category targets : Nat) (eligible : Bool) (stock : MarkedTowerRefinedSourceLowerStock) :
    markedTowerStatLowerCategory category 0 targets eligible stock=([(([0,0,0,0],0),(1,fun _ => 0))],stock) := rfl

theorem marked_tower_stat_cached_ENTIRE_category_zero_helpers
    (category targets : Nat) (eligible : Bool) (cache : MarkedTowerStatHelperContext) :
    (markedTowerStatCategoryCached (category,0,targets,eligible) cache).2.helpers=cache.helpers := by
  unfold markedTowerStatCategoryCached
  cases markedTowerSourceMemoFind (category,0,targets,eligible) cache.categories.rows <;> rfl

/-- Genuine startup of both statistical helper LRUs and all seven shared
globals. Every stored-value model is derived from the empty source arrays. -/
noncomputable def markedTowerStatHelperAllCold : MarkedTowerStatHelperContext :=
  markedTowerStatHelperCold markedTowerRefinedSourceLiteralGlobalCold

/-- Full raw source population result, without sorting or dropping zero
fields/keys, at arbitrary warm histories and in particular genuine startup. -/
theorem marked_tower_stat_cached_ENTIRE_actual_population
    (counts : Fin 4 → Nat) (targets : Nat) (eligible : Bool) (cache : MarkedTowerStatHelperContext) :
    (markedTowerStatPopulationCached (markedTowerStatFourWrite counts,targets,eligible) cache).1=
      markedTowerStatPopulationTransitions counts targets eligible := by
  rw [marked_tower_stat_cached_ENTIRE_population_value]
  simp only [markedTowerStatPopulationMemoAnswer,marked_tower_stat_cached_ENTIRE_four_coordinates]

/-- Actual two-LRU execution is joined to the COMPLETE independent
labeled-cell product for scalar mass and all sixteen matrix entries. -/
theorem marked_tower_stat_cached_ENTIRE_labeled_components
    (counts : Fin 4 → Nat) (targets : Nat) (eligible : Bool) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatMatrixSlot) (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation (markedTowerStatPopulationComponent slot
      (markedTowerStatPopulationCached (markedTowerStatFourWrite counts,targets,eligible) cache).1) observe=
      weightedTableObservation (markedTowerStatPopulationLabeledProduct counts targets eligible slot) observe := by
  rw [marked_tower_stat_cached_ENTIRE_actual_population]
  exact marked_tower_stat_population_ENTIRE_labeled_components counts targets eligible slot observe

/-- Literal source Apply on the returned cached matrix, for arbitrary
signed cohort sums, is the same independent complete labeled-cell product. -/
theorem marked_tower_stat_cached_ENTIRE_applied_labeled_product
    (counts : Fin 4 → Nat) (targets : Nat) (eligible : Bool) (cache : MarkedTowerStatHelperContext)
    (sums : Fin 4 → Int) (output : Fin 4) (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation (markedTowerStatPopulationAppliedTable sums output
      (markedTowerStatPopulationCached (markedTowerStatFourWrite counts,targets,eligible) cache).1) observe=
      ((finListing 4).elements.map (fun input => sums input*
        weightedTableObservation (markedTowerStatPopulationLabeledProduct counts targets eligible (some (input,output))) observe)).sum := by
  rw [marked_tower_stat_cached_ENTIRE_actual_population]
  exact marked_tower_stat_population_ENTIRE_applied_labeled_product counts targets eligible sums output observe

/-- END-TO-END cold startup derives raw values, every joint component,
source key uniqueness/width and preservation of the five untouched globals.
Tree/stat-c0 and physical incoming-power extraction remain separate gates. -/
theorem marked_tower_stat_cached_ENTIRE_cold_population
    (counts : Fin 4 → Nat) (targets : Nat) (eligible : Bool) :
    let run := markedTowerStatPopulationCached (markedTowerStatFourWrite counts,targets,eligible) markedTowerStatHelperAllCold
    run.1=markedTowerStatPopulationTransitions counts targets eligible ∧
    (run.1.map Prod.fst).Nodup ∧ (∀ entry∈run.1,entry.1.1.length=4) ∧
    MarkedTowerStatHelperGlobalsRetained markedTowerStatHelperAllCold run.2 ∧
    (∀ slot observe,weightedTableObservation (markedTowerStatPopulationComponent slot run.1) observe=
      weightedTableObservation (markedTowerStatPopulationLabeledProduct counts targets eligible slot) observe) ∧
    markedTowerStatPopulationCached (markedTowerStatFourWrite counts,targets,eligible) run.2=run := by
  refine ⟨marked_tower_stat_cached_ENTIRE_actual_population counts targets eligible _,?_,?_,
    marked_tower_stat_cached_ENTIRE_population_globals _ _,
    marked_tower_stat_cached_ENTIRE_labeled_components counts targets eligible _,
    marked_tower_stat_cached_ENTIRE_population_repeat _ _⟩
  · rw [marked_tower_stat_cached_ENTIRE_actual_population]
    exact marked_tower_stat_population_ENTIRE_actual_unique counts targets eligible
  · rw [marked_tower_stat_cached_ENTIRE_actual_population]
    exact marked_tower_stat_population_ENTIRE_actual_key_width counts targets eligible

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Independent value at one actual source label and values at ALL other
physical labels, with both maps retaining the original vertex identities. -/
noncomputable def markedTowerStatPointSlotLabels {V I : Type} (point : V) :
    LabelIso (V → I) (I×({v : V // v≠point} → I)) where
  forward := fun values => (values point,fun v => values v.val)
  backward := fun pair => joinPiSlot point pair.1 pair.2
  left_inverse := by
    intro values
    funext v
    by_cases same : v=point
    · subst v;exact join_pi_slot_at _ _ _
    · exact join_pi_slot_other _ _ _ ⟨v,same⟩
  right_inverse := by
    intro pair
    refine Prod.ext ?_ ?_
    · exact join_pi_slot_at (B:=fun _ : V => I) point pair.1 pair.2
    · funext v
      exact join_pi_slot_other (B:=fun _ : V => I) point pair.1 pair.2 v

theorem marked_tower_stat_physical_ENTIRE_point_sum_nat
    {V : Type} (vertices : FiniteListing V) (point : V) (weight : V → Nat) :
    (vertices.elements.map weight).sum=weight point+
      ((subtypeListing vertices (fun v => v≠point)).elements.map (fun v => weight v.val)).sum := by
  rw [weighted_subtype_sum]
  have expanded := congrArg List.sum (List.map_congr_left (l:=vertices.elements) (fun v _ =>
    show weight v=(if v=point then weight point else 0)+(if v≠point then weight v else 0) from by
      by_cases same : v=point <;> simp [same]))
  rw [sum_map_add_weights,sum_map_single_weight vertices.nodup point (vertices.complete point)] at expanded
  exact expanded

theorem marked_tower_stat_physical_ENTIRE_single_product
    {V : Type} [DecidableEq V] (vertices : List V) (distinct : vertices.Nodup) (point : V) (member : point∈vertices) (weight : Int) :
    (vertices.map (fun v => if v=point then weight else 1)).prod=weight := by
  induction vertices with
  | nil => cases member
  | cons v rest ih =>
    obtain ⟨absent,unique⟩ := List.nodup_cons.mp distinct
    by_cases same : v=point
    · subst v
      have neutral : rest.map (fun v => if v=point then weight else 1)=rest.map (fun _ => (1 : Int)) := by
        apply List.map_congr_left
        intro v inside
        exact ite_eq_right (fun (equal : v=point) => absent (equal ▸ inside))
      simp only [List.map_cons,List.prod_cons,ite_true,neutral,list_product_ones_integer,Int.mul_one]
    · have inside : point∈rest := (List.mem_cons.mp member).resolve_left (Ne.symm same)
      simp only [List.map_cons,List.prod_cons,ite_eq_right same,Int.one_mul]
      exact ih unique inside

theorem marked_tower_stat_physical_ENTIRE_sum_ones {V : Type} (vertices : List V) :
    (vertices.map (fun _ => (1 : Nat))).sum=vertices.length := by
  induction vertices with
  | nil => rfl
  | cons v rest ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_comm]

theorem marked_tower_stat_physical_ENTIRE_point_product
    {V : Type} (vertices : FiniteListing V) (point : V) (weight : V → Int) :
    (vertices.elements.map weight).prod=weight point*
      ((subtypeListing vertices (fun v => v≠point)).elements.map (fun v => weight v.val)).prod := by
  rw [weighted_subtype_product_integer]
  have expanded := congrArg List.prod (List.map_congr_left (l:=vertices.elements) (fun v _ =>
    show weight v=(if v=point then weight point else 1)*(if v≠point then weight v else 1) from by
      by_cases same : v=point <;> simp [same]))
  rw [product_map_mul_integer,marked_tower_stat_physical_ENTIRE_single_product vertices.elements vertices.nodup point (vertices.complete point)] at expanded
  exact expanded

theorem marked_tower_stat_physical_ENTIRE_other_population
    {V I : Type} [DecidableEq V] [DecidableEq I] (vertices : FiniteListing V) (point : V) (tags : V → I) :
    (fun i => (colorPopulationVector vertices tags i).val)=
      markedTowerStatRaiseCounts
        (fun i => (colorPopulationVector (subtypeListing vertices (fun v => v≠point)) (fun v => tags v.val) i).val) (tags point) := by
  funext i
  change (subtypeListing vertices (fun v => tags v=i)).elements.length=
    (subtypeListing (subtypeListing vertices (fun v => v≠point)) (fun v => tags v.val=i)).elements.length+
      (if i=tags point then 1 else 0)
  rw [selection_size_listing,selection_size_listing,bipartite_selection_degree_sum,bipartite_selection_degree_sum]
  rw [marked_tower_stat_physical_ENTIRE_point_sum_nat vertices point]
  by_cases same : tags point=i
  · simp only [same,ite_true]
    omega
  · simp only [ite_eq_right same,ite_eq_right (Ne.symm same)]
    omega

/-- Actual label count equals one distinguished label plus every other
physical source; this is derived from the listing, never assumed. -/
theorem marked_tower_stat_physical_ENTIRE_other_count
    {V : Type} (vertices : FiniteListing V) (point : V) :
    vertices.elements.length=(subtypeListing vertices (fun v => v≠point)).elements.length+1 := by
  have split := marked_tower_stat_physical_ENTIRE_point_sum_nat vertices point (fun _ => 1)
  simpa only [marked_tower_stat_physical_ENTIRE_sum_ones,Nat.add_comm] using split

/-- A fixed actual vertex contributes cell power while every other
physical vertex contributes ordinary mass. The full joint output is kept. -/
theorem marked_tower_stat_physical_ENTIRE_point_cell_sum
    {V I : Type} [DecidableEq V] [DecidableEq I]
    (vertices : FiniteListing V) (point : V) (classes : FiniteListing I)
    (cell : I → MarkedTowerStatCell) (output : Fin 4) (observe : MarkedTowerStatCategoryKey → Int) :
    ((generalPiListing vertices (fun _ => classes)).elements.map (fun tags =>
      (vertices.elements.map (fun v =>
        if v=point then ((cell (tags v)).power : Int) else ((cell (tags v)).mass : Int))).prod*
      ((if (cell (tags point)).category=output then 1 else 0)*
        observe (markedTowerStatCellKey classes cell (fun i => (colorPopulationVector vertices tags i).val))))).sum=
      weightedTableObservation (markedTowerStatCategoryComponent (some output)
        (markedTowerStatCategoryLoop
          (markedTowerStatCategoryRawRows classes (subtypeListing vertices (fun v => v≠point)).elements.length cell) [])) observe := by
  let others := subtypeListing vertices (fun v => v≠point)
  let first := fun tags : V → I =>
    (vertices.elements.map (fun v => if v=point then ((cell (tags v)).power : Int) else ((cell (tags v)).mass : Int))).prod*
      ((if (cell (tags point)).category=output then 1 else 0)*
        observe (markedTowerStatCellKey classes cell (fun i => (colorPopulationVector vertices tags i).val)))
  let second := fun pair : I×({v : V // v≠point} → I) =>
    (others.elements.map (fun v => ((cell (pair.2 v)).mass : Int))).prod*
      (((cell pair.1).power : Int)*((if (cell pair.1).category=output then 1 else 0)*
        observe (markedTowerStatCellKey classes cell
          (markedTowerStatRaiseCounts (fun i => (colorPopulationVector others pair.2 i).val) pair.1))))
  have moved := weighted_sum_relabel_integer (generalPiListing vertices (fun _ => classes))
    (productListing classes (generalPiListing others (fun _ => classes))) (markedTowerStatPointSlotLabels point)
    first second (by
      intro tags
      dsimp only [first,second,markedTowerStatPointSlotLabels]
      rw [marked_tower_stat_physical_ENTIRE_point_product vertices point]
      simp only [ite_true]
      have rest : (others.elements.map (fun v =>
          if v.val=point then ((cell (tags v.val)).power : Int) else ((cell (tags v.val)).mass : Int))).prod=
          (others.elements.map (fun v => ((cell (tags v.val)).mass : Int))).prod := by
        apply congrArg List.prod
        apply List.map_congr_left
        intro v _
        exact ite_eq_right v.property
      rw [rest,marked_tower_stat_physical_ENTIRE_other_population vertices point tags]
      dsimp only [others]
      ac_rfl)
  change (List.map first _).sum=_
  rw [moved,weighted_product_sum_integer]
  rw [marked_tower_stat_category_ENTIRE_loop_observation]
  simp only [markedTowerStatCategoryRawRows,List.map_map,Function.comp_def,markedTowerStatValueComponent]
  rw [marked_tower_stat_category_ENTIRE_power_rows_pointed]
  exact (marked_tower_stat_point_ENTIRE_power_assignments others classes (fun i => (cell i).mass) (fun i => (cell i).power)
    (fun counts chosen => (if (cell chosen).category=output then 1 else 0)*observe (markedTowerStatCellKey classes cell counts))).symm


/-- Each actual source label has the SAME complete source coefficient,
without identifying the labels or assuming equal incoming powers. -/
theorem marked_tower_stat_physical_ENTIRE_cached_category_point
    {V : Type} [DecidableEq V] (vertices : FiniteListing V) (point : V)
    (category targets : Nat) (eligible : Bool) (cache : MarkedTowerStatHelperContext)
    (output : Fin 4) (observe : MarkedTowerStatCategoryKey → Int) :
    let cells := markedTowerStatCategoryCells category targets eligible
    let classes := finListing cells.length
    let cell := fun i : Fin cells.length => cells[i.val]'i.isLt
    ((generalPiListing vertices (fun _ => classes)).elements.map (fun tags =>
      (vertices.elements.map (fun v =>
        if v=point then ((cell (tags v)).power : Int) else ((cell (tags v)).mass : Int))).prod*
        ((if (cell (tags point)).category=output then 1 else 0)*
          observe (markedTowerStatCellKey classes cell (fun i => (colorPopulationVector vertices tags i).val))))).sum=
      weightedTableObservation (markedTowerStatCategoryComponent (some output)
        (markedTowerStatCategoryCached (category,vertices.elements.length,targets,eligible) cache).1) observe := by
  dsimp only
  rw [marked_tower_stat_cached_ENTIRE_category_value]
  dsimp only [markedTowerStatCategoryMemoAnswer]
  conv =>
    rhs
    rw [marked_tower_stat_physical_ENTIRE_other_count vertices point]
  dsimp only [markedTowerStatCategoryTransitions]
  exact marked_tower_stat_physical_ENTIRE_point_cell_sum vertices point _ _ output observe

/-- Literal physical subset sums retain the zero/nonzero distinction
jointly with arbitrary continuations, for mass AND nonreturn-degree powers. -/
theorem marked_tower_stat_physical_ENTIRE_subset_split
    {T : Type} (targets : FiniteListing T) (base : Nat) (observe : Bool → Int) :
    ((predicateListing targets.elements targets.complete).elements.map (fun selected =>
      (base : Int)^selectionSize targets.elements selected*
        observe (decide (selectionSize targets.elements selected=0)))).sum=
      observe true+((1+(base : Int))^targets.elements.length-1)*observe false := by
  change ((uniqueList (predicateCandidates targets.elements)).map _).sum=_
  rw [uniqueList_eq_of_nodup (predicateCandidates_nodup targets.nodup)]
  let weight := fun selected : T → Prop => (base : Int)^selectionSize targets.elements selected
  have total := marked_tower_stat_category_ENTIRE_subset_power targets base
  have nonempty := marked_tower_stat_category_ENTIRE_nonempty_subset_power targets base
  have split : (predicateCandidates targets.elements).map weight=
      (predicateCandidates targets.elements).map (fun selected =>
        (if selectionSize targets.elements selected=0 then weight selected else 0)+
        (if selectionSize targets.elements selected=0 then 0 else weight selected)) := by
    apply List.map_congr_left
    intro selected _
    by_cases empty : selectionSize targets.elements selected=0 <;> simp only [empty,ite_true,ite_false,Int.add_zero,Int.zero_add]
  have zero : ((predicateCandidates targets.elements).map (fun selected =>
      if selectionSize targets.elements selected=0 then weight selected else 0)).sum=1 := by
    have counted := congrArg List.sum split
    rw [sum_map_add_integer] at counted
    change _=_+((predicateCandidates targets.elements).map (fun selected =>
      if selectionSize targets.elements selected=0 then 0 else (base : Int)^selectionSize targets.elements selected)).sum at counted
    rw [nonempty,total] at counted
    omega
  have terms : (fun selected : T → Prop => weight selected*observe (decide (selectionSize targets.elements selected=0)))=
      (fun selected => (if selectionSize targets.elements selected=0 then weight selected else 0)*observe true+
        (if selectionSize targets.elements selected=0 then 0 else weight selected)*observe false) := by
    funext selected
    by_cases empty : selectionSize targets.elements selected=0 <;>
      simp only [empty,decide_true,decide_false,ite_true,ite_false,Int.zero_mul,Int.add_zero,Int.zero_add]
  change ((predicateCandidates targets.elements).map (fun selected => weight selected*observe _)).sum=_
  rw [terms,sum_map_add_integer,sum_map_mul_right_integer,sum_map_mul_right_integer,zero,Int.one_mul]
  exact congrArg (fun value : Int => observe true+value*observe false) nonempty


noncomputable def markedTowerStatPhysicalRowTag {T : Type} (targets : FiniteListing T)
    (zero shot : Bool) {eligible : Bool} (row : LayerOutgoingRow T eligible) : Fin 4×Bool :=
  (markedTowerStatCategoryIndex (shot || row.val.2)
    (zero && decide (selectionSize targets.elements row.val.1=0)),row.val.2)

theorem marked_tower_stat_physical_ENTIRE_category_flags (zero shot : Bool) :
    decide (2≤(markedTowerStatCategoryIndex shot zero).val)=shot ∧
    decide ((markedTowerStatCategoryIndex shot zero).val%2=0)=zero := by
  cases zero <;> cases shot <;> decide

/-- Exact physical subset contribution with its post-update zero flag.
The return bit only changes the category/shot observation, never the power. -/
theorem marked_tower_stat_physical_ENTIRE_edge_kernel
    {T : Type} (targets : FiniteListing T) (base : Nat) (zero shot bit : Bool) (observe : (Fin 4×Bool) → Int) :
    ((predicateListing targets.elements targets.complete).elements.map (fun selected =>
      (base : Int)^selectionSize targets.elements selected*
        observe (markedTowerStatCategoryIndex shot (zero && decide (selectionSize targets.elements selected=0)),bit))).sum=
      if zero then observe (markedTowerStatCategoryIndex shot true,bit)+
        ((1+(base : Int))^targets.elements.length-1)*observe (markedTowerStatCategoryIndex shot false,bit)
      else (1+(base : Int))^targets.elements.length*observe (markedTowerStatCategoryIndex shot false,bit) := by
  cases zero with
  | true =>
    simp only [Bool.true_and,ite_true]
    exact marked_tower_stat_physical_ENTIRE_subset_split targets base (fun z => observe (markedTowerStatCategoryIndex shot z,bit))
  | false =>
    simp only [Bool.false_and]
    rw [sum_map_mul_right_integer]
    apply congrArg (fun value : Int => value*observe (markedTowerStatCategoryIndex shot false,bit))
    change ((uniqueList (predicateCandidates targets.elements)).map _).sum=_
    rw [uniqueList_eq_of_nodup (predicateCandidates_nodup targets.nodup)]
    exact marked_tower_stat_category_ENTIRE_subset_power targets base

/-- Literal source outgoing-row enumeration: ALL physical nonreturn
subsets crossed with exactly the permitted return-bit choices. -/
theorem marked_tower_stat_physical_ENTIRE_row_bit_split
    {T : Type} (targets : FiniteListing T) (base : Nat) (zero shot eligible : Bool)
    (observe : (Fin 4×Bool) → Int) :
    ((layerOutgoingRowListing targets eligible).elements.map (fun row =>
      (base : Int)^selectionSize targets.elements row.val.1*observe (markedTowerStatPhysicalRowTag targets zero shot row))).sum=
      ((predicateListing targets.elements targets.complete).elements.map (fun selected =>
        (base : Int)^selectionSize targets.elements selected*
          observe (markedTowerStatCategoryIndex shot (zero && decide (selectionSize targets.elements selected=0)),false))).sum+
      (if eligible then ((predicateListing targets.elements targets.complete).elements.map (fun selected =>
        (base : Int)^selectionSize targets.elements selected*
          observe (markedTowerStatCategoryIndex true (zero && decide (selectionSize targets.elements selected=0)),true))).sum else 0) := by
  unfold layerOutgoingRowListing markedTowerStatPhysicalRowTag
  rw [weighted_subtype_sum_integer
    (productListing (predicateListing targets.elements targets.complete) boolListing)
    (fun choice => choice.2=true → eligible=true)
    (fun choice => (base : Int)^selectionSize targets.elements choice.1*
      observe (markedTowerStatCategoryIndex (shot || choice.2)
        (zero && decide (selectionSize targets.elements choice.1=0)),choice.2)),weighted_product_sum_integer]
  cases eligible <;> simp [boolListing,Bool.or_false,Bool.or_true,sum_map_add_integer]

/-- Full actual single-source physical row measure equals the literal
source coarse-cell measure, for mass and for degree power, jointly with
output category AND emitted return shot. -/
theorem marked_tower_stat_physical_ENTIRE_row_kernel
    {T : Type} (targets : FiniteListing T) (zero shot eligible power : Bool)
    (observe : (Fin 4×Bool) → Int) :
    ((layerOutgoingRowListing targets (layerRefinedProductionReturnEligible shot eligible)).elements.map (fun row =>
      ((if power then 3 else 1 : Nat) : Int)^selectionSize targets.elements row.val.1*
        observe (markedTowerStatPhysicalRowTag targets zero shot row))).sum=
      ((markedTowerStatCategoryCells (markedTowerStatCategoryIndex shot zero).val targets.elements.length eligible).map
        (fun cell => ((if power then cell.power else cell.mass : Nat) : Int)*observe (cell.category,cell.returnBit))).sum := by
  rw [marked_tower_stat_physical_ENTIRE_row_bit_split]
  simp only [marked_tower_stat_physical_ENTIRE_edge_kernel]
  have flags := marked_tower_stat_physical_ENTIRE_category_flags zero shot
  simp only [markedTowerStatCategoryCells,flags.1,flags.2]
  have two : 1≤2^targets.elements.length := by have positive := Nat.two_pow_pos targets.elements.length;omega
  have four : 1≤4^targets.elements.length := by have positive : 0<4^targets.elements.length := Nat.pow_pos (by decide);omega
  cases zero <;> cases shot <;> cases eligible <;> cases power <;>
    by_cases nonempty : 0<targets.elements.length <;>
    simp [layerRefinedProductionReturnEligible,nonempty,Int.natCast_sub two,Int.natCast_sub four,Int.natCast_pow]
  all_goals try omega
  all_goals have empty : targets.elements.length=0 := by omega
  all_goals simp [empty]


theorem marked_tower_stat_physical_ENTIRE_indexed_sum
    {I : Type} (cells : List I) (weight : I → Int) :
    ((finListing cells.length).elements.map (fun i => weight (cells[i.val]'i.isLt))).sum=(cells.map weight).sum := by
  have read : (finListing cells.length).elements.map (fun i => cells[i.val]'i.isLt)=cells := by
    simp only [finListing,List.finRange,List.map_ofFn,Function.comp_def,List.ofFn_getElem]
  have moved := congrArg (fun xs : List I => (xs.map weight).sum) read
  simpa only [List.map_map,Function.comp_def] using moved

/-- The whole physical row product, with any selected physical power
coordinates, has the same unrestricted joint measure as the literal
source cells. No labeled target subset is omitted by coarse compression. -/
theorem marked_tower_stat_physical_ENTIRE_assignment_cells
    {V T : Type} (vertices : FiniteListing V) (targets : FiniteListing T) (zero shot eligible : Bool)
    (powers : V → Bool) (observe : (V → Fin 4×Bool) → Int) :
    let cells := markedTowerStatCategoryCells (markedTowerStatCategoryIndex shot zero).val targets.elements.length eligible
    let classes := finListing cells.length
    let cell := fun i : Fin cells.length => cells[i.val]'i.isLt
    ((generalPiListing vertices (fun _ => layerOutgoingRowListing targets
      (layerRefinedProductionReturnEligible shot eligible))).elements.map (fun rows =>
        (vertices.elements.map (fun v =>
          ((if powers v then 3 else 1 : Nat) : Int)^selectionSize targets.elements (rows v).val.1)).prod*
            observe (fun v => markedTowerStatPhysicalRowTag targets zero shot (rows v)))).sum=
      ((generalPiListing vertices (fun _ => classes)).elements.map (fun tags =>
        (vertices.elements.map (fun v => ((if powers v then (cell (tags v)).power else (cell (tags v)).mass : Nat) : Int))).prod*
          observe (fun v => ((cell (tags v)).category,(cell (tags v)).returnBit)))).sum := by
  classical
  let cells := markedTowerStatCategoryCells (markedTowerStatCategoryIndex shot zero).val targets.elements.length eligible
  let classes := finListing cells.length
  let cell := fun i : Fin cells.length => cells[i.val]'i.isLt
  let tags := productListing (finListing 4) boolListing
  have physical := weighted_pi_tag_grouping_integer vertices
    (fun _ => layerOutgoingRowListing targets (layerRefinedProductionReturnEligible shot eligible))
    (fun _ => tags) (fun _ => markedTowerStatPhysicalRowTag targets zero shot)
    (fun v row => ((if powers v then 3 else 1 : Nat) : Int)^selectionSize targets.elements row.val.1) observe
  have coarse := weighted_pi_tag_grouping_integer vertices (fun _ => classes) (fun _ => tags)
    (fun _ i => ((cell i).category,(cell i).returnBit))
    (fun v i => ((if powers v then (cell i).power else (cell i).mass : Nat) : Int)) observe
  refine physical.trans (Eq.trans ?_ coarse.symm)
  apply congrArg List.sum
  apply List.map_congr_left
  intro labels _
  apply congrArg (fun factor : Int => factor*observe labels)
  apply congrArg List.prod
  apply List.map_congr_left
  intro v _
  have localKernel := marked_tower_stat_physical_ENTIRE_row_kernel targets zero shot eligible (powers v)
    (fun pair => if pair=labels v then 1 else 0)
  have maskedPhysical :
      ((layerOutgoingRowListing targets (layerRefinedProductionReturnEligible shot eligible)).elements.map
        (fun row => if markedTowerStatPhysicalRowTag targets zero shot row=labels v then
          ((if powers v then 3 else 1 : Nat) : Int)^selectionSize targets.elements row.val.1 else 0)).sum=
      ((layerOutgoingRowListing targets (layerRefinedProductionReturnEligible shot eligible)).elements.map
        (fun row => ((if powers v then 3 else 1 : Nat) : Int)^selectionSize targets.elements row.val.1*
          (if markedTowerStatPhysicalRowTag targets zero shot row=labels v then 1 else 0))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro row _
    by_cases same : markedTowerStatPhysicalRowTag targets zero shot row=labels v <;> simp only [same,ite_true,ite_false,Int.mul_one,Int.mul_zero]
  have maskedCells : (cells.map (fun c => ((if powers v then c.power else c.mass : Nat) : Int)*
      (if (c.category,c.returnBit)=labels v then 1 else 0))).sum=
      (cells.map (fun c => if (c.category,c.returnBit)=labels v then
        ((if powers v then c.power else c.mass : Nat) : Int) else 0)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro c _
    by_cases same : (c.category,c.returnBit)=labels v <;> simp only [same,ite_true,ite_false,Int.mul_one,Int.mul_zero]
  have indexed := (marked_tower_stat_physical_ENTIRE_indexed_sum cells (fun c =>
    if (c.category,c.returnBit)=labels v then ((if powers v then c.power else c.mass : Nat) : Int) else 0)).symm
  refine Eq.trans ?_ ((maskedPhysical.trans (localKernel.trans (maskedCells.trans indexed))).trans ?_)
  · apply congrArg List.sum
    apply List.map_congr_left
    intro row _
    by_cases same : markedTowerStatPhysicalRowTag targets zero shot row=labels v <;> simp only [same,ite_true,ite_false]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro index _
    by_cases same : ((cell index).category,(cell index).returnBit)=labels v
    all_goals dsimp only [cell] at same ⊢
    all_goals simp only [same,ite_true,ite_false]

noncomputable def markedTowerStatPhysicalAssignmentKey {V : Type} (vertices : FiniteListing V)
    (tags : V → Fin 4×Bool) : MarkedTowerStatCategoryKey :=
  (List.ofFn (fun output : Fin 4 => selectionSize vertices.elements (fun v => (tags v).1=output)),
    (vertices.elements.map (fun v => bitValue (tags v).2)).sum)

theorem marked_tower_stat_physical_ENTIRE_assignment_key
    {V I : Type} [DecidableEq V] [DecidableEq I] (vertices : FiniteListing V) (classes : FiniteListing I) (cell : I → MarkedTowerStatCell) (tags : V → I) :
    markedTowerStatPhysicalAssignmentKey vertices (fun v => ((cell (tags v)).category,(cell (tags v)).returnBit))=
      markedTowerStatCellKey classes cell (fun i => (colorPopulationVector vertices tags i).val) := by
  unfold markedTowerStatPhysicalAssignmentKey markedTowerStatCellKey
  dsimp only
  refine Prod.ext ?_ ?_
  · dsimp only
    apply congrArg List.ofFn
    funext output
    refine (color_population_observation_histogram vertices classes tags (fun i => (cell i).category) output).trans ?_
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    by_cases same : (cell i).category=output <;> simp only [same,ite_true,ite_false]
  · have grouped := color_population_weighted_sum vertices classes tags (fun i => bitValue (cell i).returnBit)
    change (vertices.elements.map (fun v => bitValue (cell (tags v)).returnBit)).sum=_
    refine grouped.trans ?_
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    exact Nat.mul_comm _ _

/-- Actual outgoing edge choices at one distinguished PHYSICAL label
produce the exact cached category coefficient, jointly with every output
population and emitted return edge. The return edge never multiplies 3. -/
theorem marked_tower_stat_physical_ENTIRE_actual_category_point
    {V T : Type} [DecidableEq V] (vertices : FiniteListing V) (point : V) (targets : FiniteListing T)
    (zero shot eligible : Bool) (cache : MarkedTowerStatHelperContext) (output : Fin 4)
    (observe : MarkedTowerStatCategoryKey → Int) :
    ((generalPiListing vertices (fun _ => layerOutgoingRowListing targets
      (layerRefinedProductionReturnEligible shot eligible))).elements.map (fun rows =>
        (3 : Int)^selectionSize targets.elements (rows point).val.1*
          ((if (markedTowerStatPhysicalRowTag targets zero shot (rows point)).1=output then 1 else 0)*
            observe (markedTowerStatPhysicalAssignmentKey vertices
              (fun v => markedTowerStatPhysicalRowTag targets zero shot (rows v)))))).sum=
      weightedTableObservation (markedTowerStatCategoryComponent (some output)
        (markedTowerStatCategoryCached ((markedTowerStatCategoryIndex shot zero).val,
          vertices.elements.length,targets.elements.length,eligible) cache).1) observe := by
  let cells := markedTowerStatCategoryCells (markedTowerStatCategoryIndex shot zero).val targets.elements.length eligible
  let classes := finListing cells.length
  let cell := fun i : Fin cells.length => cells[i.val]'i.isLt
  have grouped := marked_tower_stat_physical_ENTIRE_assignment_cells vertices targets zero shot eligible
    (fun v => decide (v=point)) (fun labels =>
      (if (labels point).1=output then 1 else 0)*observe (markedTowerStatPhysicalAssignmentKey vertices labels))
  have products : ∀ rows : V → LayerOutgoingRow T (layerRefinedProductionReturnEligible shot eligible),
      (vertices.elements.map (fun v => ((if decide (v=point) then 3 else 1 : Nat) : Int)^
        selectionSize targets.elements (rows v).val.1)).prod=(3 : Int)^selectionSize targets.elements (rows point).val.1 := by
    intro rows
    have terms : (fun v : V => ((if decide (v=point) then 3 else 1 : Nat) : Int)^
        selectionSize targets.elements (rows v).val.1)=
        (fun v => if v=point then (3 : Int)^selectionSize targets.elements (rows point).val.1 else 1) := by
      funext v
      by_cases same : v=point <;> simp [same,Int.one_pow]
    rw [terms]
    exact marked_tower_stat_physical_ENTIRE_single_product vertices.elements vertices.nodup point (vertices.complete point) _
  simp only [products] at grouped
  refine grouped.trans ?_
  have pointCoefficient := marked_tower_stat_physical_ENTIRE_cached_category_point vertices point
    (markedTowerStatCategoryIndex shot zero).val targets.elements.length eligible cache output observe
  refine Eq.trans ?_ pointCoefficient
  apply congrArg List.sum
  apply List.map_congr_left
  intro labels _
  rw [marked_tower_stat_physical_ENTIRE_assignment_key vertices classes cell labels]
  apply congrArg (fun factor : Int => factor*((if (cell (labels point)).category=output then 1 else 0)*
    observe (markedTowerStatCellKey classes cell (fun i => (colorPopulationVector vertices labels i).val))))
  apply congrArg List.prod
  apply List.map_congr_left
  intro v _
  by_cases same : v=point <;> simp [same]


/-- Complete physical-category power extraction at arbitrary incoming
weights. The source population is the actual physical listing length. -/
theorem marked_tower_stat_physical_ENTIRE_actual_category_input_powers
    {V T : Type} [DecidableEq V] (vertices : FiniteListing V) (targets : FiniteListing T)
    (zero shot eligible : Bool) (cache : MarkedTowerStatHelperContext) (incoming : V → Int)
    (output : Fin 4) (observe : MarkedTowerStatCategoryKey → Int) :
    ((generalPiListing vertices (fun _ => layerOutgoingRowListing targets
      (layerRefinedProductionReturnEligible shot eligible))).elements.map (fun rows =>
        (vertices.elements.map (fun point => incoming point*((3 : Int)^selectionSize targets.elements (rows point).val.1*
          (if (markedTowerStatPhysicalRowTag targets zero shot (rows point)).1=output then 1 else 0)))).sum*
            observe (markedTowerStatPhysicalAssignmentKey vertices
              (fun v => markedTowerStatPhysicalRowTag targets zero shot (rows v))))).sum=
      (vertices.elements.map incoming).sum*weightedTableObservation (markedTowerStatCategoryComponent (some output)
        (markedTowerStatCategoryCached ((markedTowerStatCategoryIndex shot zero).val,
          vertices.elements.length,targets.elements.length,eligible) cache).1) observe := by
  let assignments := generalPiListing vertices (fun _ => layerOutgoingRowListing targets
    (layerRefinedProductionReturnEligible shot eligible))
  let term := fun (point : V) (rows : V → LayerOutgoingRow T (layerRefinedProductionReturnEligible shot eligible)) =>
    (3 : Int)^selectionSize targets.elements (rows point).val.1*
      (if (markedTowerStatPhysicalRowTag targets zero shot (rows point)).1=output then 1 else 0)
  let consume := fun rows : V → LayerOutgoingRow T (layerRefinedProductionReturnEligible shot eligible) =>
    observe (markedTowerStatPhysicalAssignmentKey vertices (fun v => markedTowerStatPhysicalRowTag targets zero shot (rows v)))
  let coefficient := weightedTableObservation (markedTowerStatCategoryComponent (some output)
    (markedTowerStatCategoryCached ((markedTowerStatCategoryIndex shot zero).val,
      vertices.elements.length,targets.elements.length,eligible) cache).1) observe
  have perpoint : ∀ point,(assignments.elements.map (fun rows => term point rows*consume rows)).sum=coefficient := by
    intro point
    simpa only [term,consume,Int.mul_assoc] using
      marked_tower_stat_physical_ENTIRE_actual_category_point vertices point targets zero shot eligible cache output observe
  change (assignments.elements.map (fun rows =>
    (vertices.elements.map (fun point => incoming point*term point rows)).sum*consume rows)).sum=
      (vertices.elements.map incoming).sum*coefficient
  calc
    _ = (assignments.elements.map (fun rows =>
        (vertices.elements.map (fun point => incoming point*(term point rows*consume rows))).sum)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro rows _
      rw [←sum_map_mul_right_integer]
      apply congrArg List.sum
      apply List.map_congr_left
      intro point _
      exact Int.mul_assoc _ _ _
    _ = (vertices.elements.map (fun point =>
        (assignments.elements.map (fun rows => incoming point*(term point rows*consume rows))).sum)).sum :=
      sum_map_exchange_integer _ _ _
    _ = (vertices.elements.map (fun point => incoming point*coefficient)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro point _
      rw [sum_map_mul_left_integer,perpoint]
    _ = _ := sum_map_mul_right_integer _ _ _

noncomputable def markedTowerStatInputCategory (tag : Nat×Bool) : Fin 4 :=
  markedTowerStatCategoryIndex tag.2 (decide (tag.1=0))

def markedTowerStatInputShot (category : Fin 4) : Bool := decide (2≤category.val)
def markedTowerStatInputZero (category : Fin 4) : Bool := decide (category.val%2=0)

theorem marked_tower_stat_physical_ENTIRE_input_category_inverse (category : Fin 4) :
    markedTowerStatCategoryIndex (markedTowerStatInputShot category) (markedTowerStatInputZero category)=category := by
  have possible : category.val=0 ∨ category.val=1 ∨ category.val=2 ∨ category.val=3 := by have bound := category.isLt;omega
  rcases possible with same | same | same | same
  · have point : category=0 := Fin.ext same;rw [point];rfl
  · have point : category=1 := Fin.ext same;rw [point];rfl
  · have point : category=2 := Fin.ext same;rw [point];rfl
  · have point : category=3 := Fin.ext same;rw [point];rfl

theorem marked_tower_stat_physical_ENTIRE_actual_fiber_shot
    {V : Type} (tag : V → Nat×Bool) (category : Fin 4) (v : TagFiber (fun v => markedTowerStatInputCategory (tag v)) category) :
    (tag v.val).2=markedTowerStatInputShot category := by
  have flags := (marked_tower_stat_physical_ENTIRE_category_flags (decide ((tag v.val).1=0)) (tag v.val).2).1
  have same := congrArg markedTowerStatInputShot v.property
  exact flags.symm.trans same

theorem marked_tower_stat_physical_ENTIRE_actual_fiber_zero
    {V : Type} (tag : V → Nat×Bool) (category : Fin 4) (v : TagFiber (fun v => markedTowerStatInputCategory (tag v)) category) :
    decide ((tag v.val).1=0)=markedTowerStatInputZero category := by
  have flags := (marked_tower_stat_physical_ENTIRE_category_flags (decide ((tag v.val).1=0)) (tag v.val).2).2
  have same := congrArg markedTowerStatInputZero v.property
  exact flags.symm.trans same

/-- Both actual row maps on a physical input-category fiber. Positive
degrees stay attached to their original vertices and need not agree. -/
noncomputable def markedTowerStatPhysicalFiberRowsLabels
    {V T : Type} (tag : V → Nat×Bool) (category : Fin 4) (eligible : Bool) :
    LabelIso
      (LayerRefinedProductionSourceRows T
        (fun v : TagFiber (fun v => markedTowerStatInputCategory (tag v)) category => tag v.val) eligible)
      (TagFiber (fun v => markedTowerStatInputCategory (tag v)) category →
        LayerOutgoingRow T (layerRefinedProductionReturnEligible (markedTowerStatInputShot category) eligible)) where
  forward rows v := ⟨(rows v).val,by
    rw [←marked_tower_stat_physical_ENTIRE_actual_fiber_shot tag category v]
    exact (rows v).property⟩
  backward rows v := ⟨(rows v).val,by
    rw [marked_tower_stat_physical_ENTIRE_actual_fiber_shot tag category v]
    exact (rows v).property⟩
  left_inverse rows := funext (fun _ => Subtype.ext rfl)
  right_inverse rows := funext (fun _ => Subtype.ext rfl)

theorem marked_tower_stat_physical_ENTIRE_updated_category
    {T : Type} (targets : FiniteListing T) (tag : Nat×Bool) (eligible : Bool)
    (row : LayerOutgoingRow T (layerRefinedProductionReturnEligible tag.2 eligible)) :
    markedTowerStatInputCategory (layerRefinedLiteralRowClass targets tag.1 tag.2 eligible row)=
      (markedTowerStatPhysicalRowTag targets (decide (tag.1=0)) tag.2 row).1 := by
  unfold markedTowerStatInputCategory layerRefinedLiteralRowClass markedTowerStatPhysicalRowTag
  dsimp only
  apply congrArg (markedTowerStatCategoryIndex (tag.2 || row.val.2))
  by_cases old : tag.1=0 <;> by_cases added : selectionSize targets.elements row.val.1=0 <;>
    simp [old,added]

/-- Exact physical row coordinates through BOTH actual fiber maps. -/
theorem marked_tower_stat_physical_ENTIRE_actual_fiber_row_tag
    {V T : Type} (targets : FiniteListing T) (tag : V → Nat×Bool) (category : Fin 4) (eligible : Bool)
    (rows : LayerRefinedProductionSourceRows T
      (fun v : TagFiber (fun v => markedTowerStatInputCategory (tag v)) category => tag v.val) eligible)
    (v : TagFiber (fun v => markedTowerStatInputCategory (tag v)) category) :
    (markedTowerStatInputCategory (layerRefinedLiteralRowClass targets (tag v.val).1 (tag v.val).2 eligible (rows v)),(rows v).val.2)=
      markedTowerStatPhysicalRowTag targets (markedTowerStatInputZero category) (markedTowerStatInputShot category)
        ((markedTowerStatPhysicalFiberRowsLabels tag category eligible).forward rows v) := by
  rw [marked_tower_stat_physical_ENTIRE_updated_category]
  unfold markedTowerStatPhysicalRowTag
  dsimp only [markedTowerStatPhysicalFiberRowsLabels]
  rw [marked_tower_stat_physical_ENTIRE_actual_fiber_zero tag category v]
  refine Prod.ext ?_ rfl
  exact congrArg (fun b : Bool => markedTowerStatCategoryIndex (b || (rows v).val.2)
    (markedTowerStatInputZero category && decide (selectionSize targets.elements (rows v).val.1=0)))
      (marked_tower_stat_physical_ENTIRE_actual_fiber_shot tag category v)


/-- END-TO-END on EACH fiber derived from the actual physical old
nonreturn-degree/shot map. BOTH physical row inverses retain all labels;
the exact cached source row transforms the sum of the individual powers,
keeping every joint output population and added return shot. -/
theorem marked_tower_stat_physical_ENTIRE_actual_fiber_degree_powers
    {V T : Type} [DecidableEq V] (sources : FiniteListing V) (targets : FiniteListing T)
    (tag : V → Nat×Bool) (category : Fin 4) (eligible : Bool) (cache : MarkedTowerStatHelperContext)
    (output : Fin 4) (observe : MarkedTowerStatCategoryKey → Int) :
    let vertices := tagFiberListing sources (fun v => markedTowerStatInputCategory (tag v)) category
    let tags := fun v : TagFiber (fun v => markedTowerStatInputCategory (tag v)) category => tag v.val
    ((layerRefinedProductionSourceRowsListing vertices targets tags eligible).elements.map (fun rows =>
      (vertices.elements.map (fun v =>
        (3 : Int)^((tags v).1+selectionSize targets.elements (rows v).val.1)*
          (if markedTowerStatInputCategory (layerRefinedLiteralRowClass targets (tags v).1 (tags v).2 eligible (rows v))=output
            then 1 else 0))).sum*
        observe (markedTowerStatPhysicalAssignmentKey vertices (fun v =>
          (markedTowerStatInputCategory (layerRefinedLiteralRowClass targets (tags v).1 (tags v).2 eligible (rows v)),
            (rows v).val.2))))).sum=
      (vertices.elements.map (fun v => (3 : Int)^(tags v).1)).sum*
        weightedTableObservation (markedTowerStatCategoryComponent (some output)
          (markedTowerStatCategoryCached (category.val,vertices.elements.length,targets.elements.length,eligible) cache).1) observe := by
  let vertices := tagFiberListing sources (fun v => markedTowerStatInputCategory (tag v)) category
  let tags := fun v : TagFiber (fun v => markedTowerStatInputCategory (tag v)) category => tag v.val
  let iso := markedTowerStatPhysicalFiberRowsLabels (T:=T) tag category eligible
  let first := fun rows : LayerRefinedProductionSourceRows T tags eligible =>
    (vertices.elements.map (fun v =>
      (3 : Int)^((tags v).1+selectionSize targets.elements (rows v).val.1)*
        (if markedTowerStatInputCategory (layerRefinedLiteralRowClass targets (tags v).1 (tags v).2 eligible (rows v))=output
          then 1 else 0))).sum*
      observe (markedTowerStatPhysicalAssignmentKey vertices (fun v =>
        (markedTowerStatInputCategory (layerRefinedLiteralRowClass targets (tags v).1 (tags v).2 eligible (rows v)),(rows v).val.2)))
  let second := fun rows : TagFiber (fun v => markedTowerStatInputCategory (tag v)) category →
      LayerOutgoingRow T (layerRefinedProductionReturnEligible (markedTowerStatInputShot category) eligible) =>
    (vertices.elements.map (fun v => (3 : Int)^(tags v).1*((3 : Int)^selectionSize targets.elements (rows v).val.1*
      (if (markedTowerStatPhysicalRowTag targets (markedTowerStatInputZero category) (markedTowerStatInputShot category) (rows v)).1=output
        then 1 else 0)))).sum*
      observe (markedTowerStatPhysicalAssignmentKey vertices (fun v =>
        markedTowerStatPhysicalRowTag targets (markedTowerStatInputZero category) (markedTowerStatInputShot category) (rows v)))
  have moved := weighted_sum_relabel_integer (layerRefinedProductionSourceRowsListing vertices targets tags eligible)
    (generalPiListing vertices (fun _ => layerOutgoingRowListing targets
      (layerRefinedProductionReturnEligible (markedTowerStatInputShot category) eligible))) iso first second (by
      intro rows
      have coordinates := fun v => marked_tower_stat_physical_ENTIRE_actual_fiber_row_tag targets tag category eligible rows v
      have key := congrArg (markedTowerStatPhysicalAssignmentKey vertices) (funext coordinates)
      dsimp only [first,second]
      rw [key]
      apply congrArg (fun value : Int => value*observe (markedTowerStatPhysicalAssignmentKey vertices
        (fun v => markedTowerStatPhysicalRowTag targets (markedTowerStatInputZero category) (markedTowerStatInputShot category) (iso.forward rows v))))
      apply congrArg List.sum
      apply List.map_congr_left
      intro v _
      have categoryCoordinate := congrArg Prod.fst (coordinates v)
      dsimp only at categoryCoordinate
      rw [←categoryCoordinate]
      change (3 : Int)^((tags v).1+selectionSize targets.elements (rows v).val.1)*(if _ then 1 else 0)=
        (3 : Int)^(tags v).1*((3 : Int)^selectionSize targets.elements (rows v).val.1*(if _ then 1 else 0))
      rw [Int.pow_add,Int.mul_assoc])
  have executed := marked_tower_stat_physical_ENTIRE_actual_category_input_powers vertices targets
    (markedTowerStatInputZero category) (markedTowerStatInputShot category) eligible cache
    (fun v => (3 : Int)^(tags v).1) output observe
  rw [marked_tower_stat_physical_ENTIRE_input_category_inverse category] at executed
  exact moved.trans executed


/-- Whole mass kernel on arbitrary physical labels, including the empty
physical category. No nonempty-fiber premise is supplied to the caller. -/
theorem marked_tower_stat_physical_ENTIRE_cached_category_mass
    {V : Type} [DecidableEq V] (vertices : FiniteListing V) (category targets : Nat) (eligible : Bool)
    (cache : MarkedTowerStatHelperContext) (observe : MarkedTowerStatCategoryKey → Int) :
    let cells := markedTowerStatCategoryCells category targets eligible
    let classes := finListing cells.length
    let cell := fun i : Fin cells.length => cells[i.val]'i.isLt
    ((generalPiListing vertices (fun _ => classes)).elements.map (fun tags =>
      (vertices.elements.map (fun v => ((cell (tags v)).mass : Int))).prod*
        observe (markedTowerStatCellKey classes cell (fun i => (colorPopulationVector vertices tags i).val)))).sum=
      weightedTableObservation (markedTowerStatCategoryComponent none
        (markedTowerStatCategoryCached (category,vertices.elements.length,targets,eligible) cache).1) observe := by
  let cells := markedTowerStatCategoryCells category targets eligible
  let classes := finListing cells.length
  let cell := fun i : Fin cells.length => cells[i.val]'i.isLt
  by_cases zero : vertices.elements.length=0
  · have size := zero
    have empty : vertices.elements=[] := by cases listed : vertices.elements with
      | nil => rfl
      | cons v rest => simp only [listed,List.length_cons] at size;omega
    have absent : ∀ v : V,False := by intro v;have member := vertices.complete v;rw [empty] at member;cases member
    let initial : V → Fin cells.length := fun v => False.elim (absent v)
    let iso : LabelIso (V → Fin cells.length) Unit :=
      ⟨(fun _ => ()),(fun _ => initial),(fun _ => funext (fun v => False.elim (absent v))),
        (fun value => by cases value;rfl)⟩
    let weight := fun tags : V → Fin cells.length =>
      (vertices.elements.map (fun v => ((cell (tags v)).mass : Int))).prod*
        observe (markedTowerStatCellKey classes cell (fun i => (colorPopulationVector vertices tags i).val))
    have equality : ∀ tags : V → Fin cells.length,tags=initial := fun _ => funext (fun v => False.elim (absent v))
    have moved := weighted_sum_relabel_integer (generalPiListing vertices (fun _ => classes)) unitListing iso weight
      (fun _ => weight initial) (fun tags => congrArg weight (equality tags))
    have counts : ∀ i,(colorPopulationVector vertices initial i).val=0 := by
      intro i
      have bound := (colorPopulationVector vertices initial i).isLt
      omega
    rw [marked_tower_stat_cached_ENTIRE_category_value]
    dsimp only [markedTowerStatCategoryMemoAnswer]
    conv => rhs;rw [size]
    have zeros : (classes.elements.map (fun _ => (0 : Nat))).sum=0 := by
      induction classes.elements with
      | nil => rfl
      | cons i rest ih => simp only [List.map_cons,List.sum_cons,ih,Nat.zero_add]
    have simplified : weight initial=observe ([0,0,0,0],0) := by
      dsimp only [weight]
      simp [markedTowerStatCellKey,counts,empty,zeros]
    have actual := moved.trans (by simpa only [unitListing,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] using simplified)
    simpa only [markedTowerStatCategoryTransitions,markedTowerStatCategoryComponent,markedTowerStatValueComponent,
      weightedTableObservation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.one_mul,Int.add_zero] using actual
  · let n := vertices.elements.length-1
    have size : vertices.elements.length=n+1 := by omega
    have assigned := marked_tower_stat_point_ENTIRE_mass_assignments vertices classes (fun i => (cell i).mass)
      (fun counts => observe (markedTowerStatCellKey classes cell counts))
    refine assigned.symm.trans ?_
    rw [marked_tower_stat_cached_ENTIRE_category_value]
    dsimp only [markedTowerStatCategoryMemoAnswer]
    conv => rhs;rw [size]
    dsimp only [markedTowerStatCategoryTransitions]
    rw [marked_tower_stat_category_ENTIRE_loop_observation]
    simp only [markedTowerStatCategoryRawRows,List.map_map,Function.comp_def,markedTowerStatValueComponent]
    conv => lhs;rw [size]


/-- Scalar companion on the SAME physical outgoing row stock and SAME
full joint output key, including empty source and target populations. -/
theorem marked_tower_stat_physical_ENTIRE_actual_category_mass
    {V T : Type} [DecidableEq V] (vertices : FiniteListing V) (targets : FiniteListing T)
    (zero shot eligible : Bool) (cache : MarkedTowerStatHelperContext) (observe : MarkedTowerStatCategoryKey → Int) :
    ((generalPiListing vertices (fun _ => layerOutgoingRowListing targets
      (layerRefinedProductionReturnEligible shot eligible))).elements.map (fun rows =>
        observe (markedTowerStatPhysicalAssignmentKey vertices
          (fun v => markedTowerStatPhysicalRowTag targets zero shot (rows v))))).sum=
      weightedTableObservation (markedTowerStatCategoryComponent none
        (markedTowerStatCategoryCached ((markedTowerStatCategoryIndex shot zero).val,
          vertices.elements.length,targets.elements.length,eligible) cache).1) observe := by
  let cells := markedTowerStatCategoryCells (markedTowerStatCategoryIndex shot zero).val targets.elements.length eligible
  let classes := finListing cells.length
  let cell := fun i : Fin cells.length => cells[i.val]'i.isLt
  have grouped := marked_tower_stat_physical_ENTIRE_assignment_cells vertices targets zero shot eligible
    (fun _ => false) (fun labels => observe (markedTowerStatPhysicalAssignmentKey vertices labels))
  simp only [Bool.false_eq_true,ite_false,Int.natCast_one,Int.one_pow,list_product_ones_integer,Int.one_mul] at grouped
  refine grouped.trans (Eq.trans ?_ (marked_tower_stat_physical_ENTIRE_cached_category_mass vertices
    (markedTowerStatCategoryIndex shot zero).val targets.elements.length eligible cache observe))
  apply congrArg List.sum
  apply List.map_congr_left
  intro labels _
  rw [marked_tower_stat_physical_ENTIRE_assignment_key vertices classes cell labels]

/-- ENTIRE physical mass on EACH actual old-tag category fiber. The
caller supplies neither a population grammar nor a homogeneous degree;
all counts are derived from its literal old-degree/return-bit map. -/
theorem marked_tower_stat_physical_ENTIRE_actual_fiber_mass
    {V T : Type} [DecidableEq V] (sources : FiniteListing V) (targets : FiniteListing T)
    (tag : V → Nat×Bool) (category : Fin 4) (eligible : Bool) (cache : MarkedTowerStatHelperContext)
    (observe : MarkedTowerStatCategoryKey → Int) :
    let vertices := tagFiberListing sources (fun v => markedTowerStatInputCategory (tag v)) category
    let tags := fun v : TagFiber (fun v => markedTowerStatInputCategory (tag v)) category => tag v.val
    ((layerRefinedProductionSourceRowsListing vertices targets tags eligible).elements.map (fun rows =>
      observe (markedTowerStatPhysicalAssignmentKey vertices (fun v =>
        (markedTowerStatInputCategory (layerRefinedLiteralRowClass targets (tags v).1 (tags v).2 eligible (rows v)),
          (rows v).val.2))))).sum=
      weightedTableObservation (markedTowerStatCategoryComponent none
        (markedTowerStatCategoryCached (category.val,vertices.elements.length,targets.elements.length,eligible) cache).1) observe := by
  let vertices := tagFiberListing sources (fun v => markedTowerStatInputCategory (tag v)) category
  let tags := fun v : TagFiber (fun v => markedTowerStatInputCategory (tag v)) category => tag v.val
  let iso := markedTowerStatPhysicalFiberRowsLabels (T:=T) tag category eligible
  let first := fun rows : LayerRefinedProductionSourceRows T tags eligible =>
    observe (markedTowerStatPhysicalAssignmentKey vertices (fun v =>
      (markedTowerStatInputCategory (layerRefinedLiteralRowClass targets (tags v).1 (tags v).2 eligible (rows v)),(rows v).val.2)))
  let second := fun rows : TagFiber (fun v => markedTowerStatInputCategory (tag v)) category →
      LayerOutgoingRow T (layerRefinedProductionReturnEligible (markedTowerStatInputShot category) eligible) =>
    observe (markedTowerStatPhysicalAssignmentKey vertices (fun v =>
      markedTowerStatPhysicalRowTag targets (markedTowerStatInputZero category) (markedTowerStatInputShot category) (rows v)))
  have moved := weighted_sum_relabel_integer (layerRefinedProductionSourceRowsListing vertices targets tags eligible)
    (generalPiListing vertices (fun _ => layerOutgoingRowListing targets
      (layerRefinedProductionReturnEligible (markedTowerStatInputShot category) eligible))) iso first second (by
      intro rows
      exact congrArg (fun labels => observe (markedTowerStatPhysicalAssignmentKey vertices labels))
        (funext (fun v => marked_tower_stat_physical_ENTIRE_actual_fiber_row_tag targets tag category eligible rows v)))
  have executed := marked_tower_stat_physical_ENTIRE_actual_category_mass vertices targets
    (markedTowerStatInputZero category) (markedTowerStatInputShot category) eligible cache observe
  rw [marked_tower_stat_physical_ENTIRE_input_category_inverse category] at executed
  exact moved.trans executed

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev MarkedTowerStatPhysicalFiberParts {V T : Type} (tag : V → Nat×Bool) (eligible : Bool) :=
  ∀ category : Fin 4,LayerRefinedProductionSourceRows T
    (fun v : TagFiber (fun v => markedTowerStatInputCategory (tag v)) category => tag v.val) eligible

/-- BOTH whole actual row/independent four-fiber maps. Every source,
subset and return bit retains its ORIGINAL physical identity. -/
noncomputable def markedTowerStatWholePhysicalFiberLabels {V T : Type} (tag : V → Nat×Bool) (eligible : Bool) :
    LabelIso (LayerRefinedProductionSourceRows T tag eligible) (MarkedTowerStatPhysicalFiberParts (T:=T) tag eligible) where
  forward rows _ v := rows v.val
  backward parts v := parts (markedTowerStatInputCategory (tag v)) ⟨v,rfl⟩
  left_inverse _ := rfl
  right_inverse := by
    intro parts
    funext category v
    rcases v with ⟨v,same⟩
    cases same
    rfl

/-- Exact dependent four-coordinate product, without imposing equal
fiber types, nonempty populations or new physical label orderings. -/
noncomputable def markedTowerStatFourPiLabels (B : Fin 4 → Type) :
    LabelIso (∀ c,B c) (B 0×B 1×B 2×B 3) where
  forward values := (values 0,values 1,values 2,values 3)
  backward values := Fin.cases values.1 (Fin.cases values.2.1 (Fin.cases values.2.2.1 (Fin.cases values.2.2.2 (fun i => Fin.elim0 i))))
  left_inverse := by
    intro values
    funext category
    have possible : category.val=0 ∨ category.val=1 ∨ category.val=2 ∨ category.val=3 := by have bound := category.isLt;omega
    rcases possible with same | same | same | same
    · have point : category=0 := Fin.ext same;rw [point];rfl
    · have point : category=1 := Fin.ext same;rw [point];rfl
    · have point : category=2 := Fin.ext same;rw [point];rfl
    · have point : category=3 := Fin.ext same;rw [point];rfl
  right_inverse _ := rfl

noncomputable def markedTowerStatWholePhysicalFourLabels {V T : Type} (tag : V → Nat×Bool) (eligible : Bool) :=
  (markedTowerStatWholePhysicalFiberLabels (T:=T) tag eligible).trans
    (markedTowerStatFourPiLabels (fun c => LayerRefinedProductionSourceRows T
      (fun v : TagFiber (fun v => markedTowerStatInputCategory (tag v)) c => tag v.val) eligible))

theorem marked_tower_stat_whole_physical_ENTIRE_sum_fibers_nat
    {V I : Type} [DecidableEq I] (vertices : FiniteListing V) (classes : FiniteListing I)
    (tag : V → I) (weight : V → Nat) :
    (vertices.elements.map weight).sum=
      (classes.elements.map (fun i => ((tagFiberListing vertices tag i).elements.map (fun v => weight v.val)).sum)).sum := by
  have grouped := weighted_tag_grouping_nat vertices.elements classes tag weight (fun _ => 1)
  simp only [Nat.mul_one] at grouped
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  exact (weighted_subtype_sum vertices (fun v => tag v=i) weight).symm

theorem marked_tower_stat_whole_physical_ENTIRE_sum_fibers_int
    {V I : Type} (vertices : FiniteListing V) (classes : FiniteListing I)
    (tag : V → I) (weight : V → Int) :
    (vertices.elements.map weight).sum=
      (classes.elements.map (fun i => ((tagFiberListing vertices tag i).elements.map (fun v => weight v.val)).sum)).sum := by
  classical
  have grouped := weighted_tag_grouping_integer vertices.elements classes tag weight (fun _ => 1)
  simp only [Int.mul_one] at grouped
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  exact (weighted_subtype_sum_integer vertices (fun v => tag v=i) weight).symm

theorem marked_tower_stat_whole_physical_ENTIRE_selection_fibers
    {V I : Type} [DecidableEq I] (vertices : FiniteListing V) (classes : FiniteListing I)
    (tag : V → I) (selected : V → Prop) :
    selectionSize vertices.elements selected=
      (classes.elements.map (fun i => selectionSize (tagFiberListing vertices tag i).elements (fun v => selected v.val))).sum := by
  have grouped := marked_tower_stat_whole_physical_ENTIRE_sum_fibers_nat vertices classes tag
    (fun v => if selected v then 1 else 0)
  simpa only [bipartite_selection_degree_sum] using grouped

theorem marked_tower_stat_whole_physical_ENTIRE_four_sum_nat (weight : Fin 4 → Nat) :
    ((finListing 4).elements.map weight).sum=weight 0+weight 1+weight 2+weight 3 := by
  change weight 0+(weight 1+(weight 2+(weight 3+0)))=_
  omega

theorem marked_tower_stat_whole_physical_ENTIRE_four_sum_int (weight : Fin 4 → Int) :
    ((finListing 4).elements.map weight).sum=weight 0+weight 1+weight 2+weight 3 := by
  change weight 0+(weight 1+(weight 2+(weight 3+0)))=_
  omega

noncomputable def markedTowerStatWholePhysicalRowTag {V T : Type} (targets : FiniteListing T) (tag : V → Nat×Bool)
    (eligible : Bool) (rows : LayerRefinedProductionSourceRows T tag eligible) (v : V) : Fin 4×Bool :=
  (markedTowerStatInputCategory (layerRefinedLiteralRowClass targets (tag v).1 (tag v).2 eligible (rows v)),(rows v).val.2)

noncomputable def markedTowerStatWholePhysicalKey {V T : Type} (sources : FiniteListing V) (targets : FiniteListing T)
    (tag : V → Nat×Bool) (eligible : Bool) (rows : LayerRefinedProductionSourceRows T tag eligible) : MarkedTowerStatCategoryKey :=
  markedTowerStatPhysicalAssignmentKey sources (fun v => markedTowerStatWholePhysicalRowTag targets tag eligible rows v)

noncomputable def markedTowerStatWholePhysicalPowers {V T : Type} (sources : FiniteListing V) (targets : FiniteListing T)
    (tag : V → Nat×Bool) (eligible : Bool) (rows : LayerRefinedProductionSourceRows T tag eligible) (output : Fin 4) : Int :=
  (sources.elements.map (fun v => (3 : Int)^((tag v).1+selectionSize targets.elements (rows v).val.1)*
    (if (markedTowerStatWholePhysicalRowTag targets tag eligible rows v).1=output then 1 else 0))).sum

noncomputable def markedTowerStatPhysicalInputCounts {V : Type} (sources : FiniteListing V) (tag : V → Nat×Bool) (c : Fin 4) : Nat :=
  (tagFiberListing sources (fun v => markedTowerStatInputCategory (tag v)) c).elements.length

noncomputable def markedTowerStatPhysicalInputPowers {V : Type} (sources : FiniteListing V) (tag : V → Nat×Bool) (c : Fin 4) : Int :=
  ((tagFiberListing sources (fun v => markedTowerStatInputCategory (tag v)) c).elements.map (fun v => (3 : Int)^(tag v.val).1)).sum

noncomputable def markedTowerStatKeyFour (a b c d : MarkedTowerStatCategoryKey) : MarkedTowerStatCategoryKey :=
  markedTowerStatKeyAdd (markedTowerStatKeyAdd (markedTowerStatKeyAdd a b) c) d

theorem marked_tower_stat_whole_physical_ENTIRE_key_add_coordinates
    (first second : MarkedTowerStatCategoryKey) (i : Fin 4) :
    (markedTowerStatKeyAdd first second).1[i.val]?.getD 0=first.1[i.val]?.getD 0+second.1[i.val]?.getD 0 := by
  simp only [markedTowerStatKeyAdd,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]

theorem marked_tower_stat_whole_physical_ENTIRE_key_coordinates
    {V : Type} (vertices : FiniteListing V) (tags : V → Fin 4×Bool) (i : Fin 4) :
    (markedTowerStatPhysicalAssignmentKey vertices tags).1[i.val]?.getD 0=
      selectionSize vertices.elements (fun v => (tags v).1=i) := by
  simp only [markedTowerStatPhysicalAssignmentKey,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]

/-- ALL four actual source fibers recover the ENTIRE original output
key, in the actual source category order and with every return shot. -/
theorem marked_tower_stat_whole_physical_ENTIRE_four_key
    {V T : Type} [DecidableEq V] (sources : FiniteListing V) (targets : FiniteListing T)
    (tag : V → Nat×Bool) (eligible : Bool) (rows : LayerRefinedProductionSourceRows T tag eligible) :
    let vertices := fun c => tagFiberListing sources (fun v => markedTowerStatInputCategory (tag v)) c
    let tags := fun c (v : TagFiber (fun v => markedTowerStatInputCategory (tag v)) c) => tag v.val
    let parts := (markedTowerStatWholePhysicalFiberLabels (T:=T) tag eligible).forward rows
    markedTowerStatWholePhysicalKey sources targets tag eligible rows=
      markedTowerStatKeyFour
        (markedTowerStatWholePhysicalKey (vertices 0) targets (tags 0) eligible (parts 0))
        (markedTowerStatWholePhysicalKey (vertices 1) targets (tags 1) eligible (parts 1))
        (markedTowerStatWholePhysicalKey (vertices 2) targets (tags 2) eligible (parts 2))
        (markedTowerStatWholePhysicalKey (vertices 3) targets (tags 3) eligible (parts 3)) := by
  let vertices := fun c => tagFiberListing sources (fun v => markedTowerStatInputCategory (tag v)) c
  let tags := fun c (v : TagFiber (fun v => markedTowerStatInputCategory (tag v)) c) => tag v.val
  let parts := (markedTowerStatWholePhysicalFiberLabels (T:=T) tag eligible).forward rows
  have count (i : Fin 4) := marked_tower_stat_whole_physical_ENTIRE_selection_fibers sources (finListing 4)
    (fun v => markedTowerStatInputCategory (tag v))
    (fun v => (markedTowerStatWholePhysicalRowTag targets tag eligible rows v).1=i)
  have shots := marked_tower_stat_whole_physical_ENTIRE_sum_fibers_nat sources (finListing 4)
    (fun v => markedTowerStatInputCategory (tag v)) (fun v => bitValue (rows v).val.2)
  refine Prod.ext ?_ ?_
  · unfold markedTowerStatWholePhysicalKey markedTowerStatPhysicalAssignmentKey
    dsimp only [markedTowerStatKeyFour,markedTowerStatKeyAdd]
    apply congrArg List.ofFn
    funext i
    rcases i with ⟨index,bound⟩
    simp only [List.getElem?_ofFn,dite_eq_left bound,Option.getD_some]
    have original := count ⟨index,bound⟩
    rw [marked_tower_stat_whole_physical_ENTIRE_four_sum_nat] at original
    dsimp only [vertices,tags,parts,markedTowerStatWholePhysicalFiberLabels,markedTowerStatWholePhysicalRowTag] at original ⊢
    omega
  · dsimp only [markedTowerStatWholePhysicalKey,markedTowerStatPhysicalAssignmentKey,markedTowerStatKeyFour,markedTowerStatKeyAdd]
    rw [marked_tower_stat_whole_physical_ENTIRE_four_sum_nat] at shots
    dsimp only [vertices,tags,parts,markedTowerStatWholePhysicalFiberLabels,markedTowerStatWholePhysicalRowTag] at shots ⊢
    exact shots.trans (by omega)

/-- ALL four actual fibers recover every updated power sum of the SAME
whole physical row. Individual positive degrees are retained throughout. -/
theorem marked_tower_stat_whole_physical_ENTIRE_four_powers
    {V T : Type} [DecidableEq V] (sources : FiniteListing V) (targets : FiniteListing T)
    (tag : V → Nat×Bool) (eligible : Bool) (rows : LayerRefinedProductionSourceRows T tag eligible) (output : Fin 4) :
    let vertices := fun c => tagFiberListing sources (fun v => markedTowerStatInputCategory (tag v)) c
    let tags := fun c (v : TagFiber (fun v => markedTowerStatInputCategory (tag v)) c) => tag v.val
    let parts := (markedTowerStatWholePhysicalFiberLabels (T:=T) tag eligible).forward rows
    markedTowerStatWholePhysicalPowers sources targets tag eligible rows output=
      markedTowerStatWholePhysicalPowers (vertices 0) targets (tags 0) eligible (parts 0) output+
      markedTowerStatWholePhysicalPowers (vertices 1) targets (tags 1) eligible (parts 1) output+
      markedTowerStatWholePhysicalPowers (vertices 2) targets (tags 2) eligible (parts 2) output+
      markedTowerStatWholePhysicalPowers (vertices 3) targets (tags 3) eligible (parts 3) output := by
  let vertices := fun c => tagFiberListing sources (fun v => markedTowerStatInputCategory (tag v)) c
  let tags := fun c (v : TagFiber (fun v => markedTowerStatInputCategory (tag v)) c) => tag v.val
  let parts := (markedTowerStatWholePhysicalFiberLabels (T:=T) tag eligible).forward rows
  let weight := fun v : V => (3 : Int)^((tag v).1+selectionSize targets.elements (rows v).val.1)*
    (if (markedTowerStatWholePhysicalRowTag targets tag eligible rows v).1=output then 1 else 0)
  have coordinate (c : Fin 4) : ((vertices c).elements.map (fun v => weight v.val)).sum=
      markedTowerStatWholePhysicalPowers (vertices c) targets (tags c) eligible (parts c) output := by
    unfold markedTowerStatWholePhysicalPowers
    apply congrArg List.sum
    apply List.map_congr_left
    intro v _
    dsimp only [weight,tags,parts,markedTowerStatWholePhysicalFiberLabels,markedTowerStatWholePhysicalRowTag]
    by_cases same : markedTowerStatInputCategory (layerRefinedLiteralRowClass targets (tag v.val).1 (tag v.val).2 eligible (rows v.val))=output <;>
      simp only [same,ite_true,ite_false]
  have grouped := marked_tower_stat_whole_physical_ENTIRE_sum_fibers_int sources (finListing 4)
    (fun v => markedTowerStatInputCategory (tag v)) weight
  rw [marked_tower_stat_whole_physical_ENTIRE_four_sum_int] at grouped
  change _=((vertices 0).elements.map (fun v => weight v.val)).sum+
    ((vertices 1).elements.map (fun v => weight v.val)).sum+
    ((vertices 2).elements.map (fun v => weight v.val)).sum+
    ((vertices 3).elements.map (fun v => weight v.val)).sum at grouped
  rw [coordinate 0,coordinate 1,coordinate 2,coordinate 3] at grouped
  exact grouped


noncomputable def markedTowerStatPhysicalFiberWeight {V T : Type} (sources : FiniteListing V) (targets : FiniteListing T)
    (tag : V → Nat×Bool) (eligible : Bool) (category : Fin 4) (slot : MarkedTowerStatMatrixSlot)
    (rows : LayerRefinedProductionSourceRows T
      (fun v : TagFiber (fun v => markedTowerStatInputCategory (tag v)) category => tag v.val) eligible) : Int :=
  match slot with
  | none => 1
  | some pair => if category=pair.1 then
      markedTowerStatWholePhysicalPowers (tagFiberListing sources (fun v => markedTowerStatInputCategory (tag v)) category)
        targets (fun v => tag v.val) eligible rows pair.2 else 1

noncomputable def markedTowerStatPhysicalFiberTable {V T : Type} (sources : FiniteListing V) (targets : FiniteListing T)
    (tag : V → Nat×Bool) (eligible : Bool) (category : Fin 4) (slot : MarkedTowerStatMatrixSlot) :
    FiniteWeightedTable MarkedTowerStatCategoryKey :=
  let vertices := tagFiberListing sources (fun v => markedTowerStatInputCategory (tag v)) category
  let tags := fun v : TagFiber (fun v => markedTowerStatInputCategory (tag v)) category => tag v.val
  (layerRefinedProductionSourceRowsListing vertices targets tags eligible).elements.map (fun rows =>
    (markedTowerStatWholePhysicalKey vertices targets tags eligible rows,
      markedTowerStatPhysicalFiberWeight sources targets tag eligible category slot rows))

noncomputable def markedTowerStatPhysicalFiberFactor {V : Type} (sources : FiniteListing V) (tag : V → Nat×Bool)
    (slot : MarkedTowerStatMatrixSlot) (category : Fin 4) : Int :=
  match slot with | none => 1 | some pair => if category=pair.1 then markedTowerStatPhysicalInputPowers sources tag category else 1

/-- Actual independent physical-fiber measure equals the SAME source
component, scaled only by that fiber's genuine individual input powers. -/
theorem marked_tower_stat_whole_physical_ENTIRE_fiber_component
    {V T : Type} [DecidableEq V] (sources : FiniteListing V) (targets : FiniteListing T)
    (tag : V → Nat×Bool) (eligible : Bool) (category : Fin 4) (slot : MarkedTowerStatMatrixSlot)
    (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation (markedTowerStatPhysicalFiberTable sources targets tag eligible category slot) observe=
      markedTowerStatPhysicalFiberFactor sources tag slot category*
        weightedTableObservation (markedTowerStatCategoryComponent (markedTowerStatAddedSlot category slot)
          (markedTowerStatCategoryTransitions category.val (markedTowerStatPhysicalInputCounts sources tag category)
            targets.elements.length eligible)) observe := by
  cases slot with
  | none =>
    have physical := marked_tower_stat_physical_ENTIRE_actual_fiber_mass sources targets tag category eligible markedTowerStatHelperAllCold observe
    dsimp only at physical
    rw [marked_tower_stat_cached_ENTIRE_category_value] at physical
    simpa only [markedTowerStatPhysicalFiberTable,markedTowerStatPhysicalFiberWeight,markedTowerStatPhysicalFiberFactor,
      markedTowerStatAddedSlot,markedTowerStatPhysicalInputCounts,markedTowerStatWholePhysicalKey,markedTowerStatWholePhysicalRowTag,
      markedTowerStatCategoryMemoAnswer,weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul] using physical
  | some pair =>
    by_cases same : category=pair.1
    · have physical := marked_tower_stat_physical_ENTIRE_actual_fiber_degree_powers sources targets tag category eligible markedTowerStatHelperAllCold pair.2 observe
      dsimp only at physical
      rw [marked_tower_stat_cached_ENTIRE_category_value] at physical
      simp only [markedTowerStatPhysicalFiberTable,markedTowerStatPhysicalFiberWeight,markedTowerStatPhysicalFiberFactor,
        markedTowerStatAddedSlot,markedTowerStatPhysicalInputCounts,markedTowerStatPhysicalInputPowers,
        markedTowerStatWholePhysicalKey,markedTowerStatWholePhysicalRowTag,markedTowerStatWholePhysicalPowers,
        markedTowerStatCategoryMemoAnswer,weightedTableObservation,List.map_map,Function.comp_def,
        ite_eq_left same,ite_eq_left same.symm] at physical ⊢
      refine Eq.trans ?_ physical
      apply congrArg List.sum
      apply List.map_congr_left
      intro rows _
      apply congrArg (fun coefficient : Int => coefficient*observe (markedTowerStatPhysicalAssignmentKey
        (tagFiberListing sources (fun v => markedTowerStatInputCategory (tag v)) category) (fun v =>
          (markedTowerStatInputCategory (layerRefinedLiteralRowClass targets (tag v.val).1 (tag v.val).2 eligible (rows v)),(rows v).val.2))))
      apply congrArg List.sum
      apply List.map_congr_left
      intro v _
      by_cases sameOutput : markedTowerStatInputCategory (layerRefinedLiteralRowClass targets (tag v.val).1 (tag v.val).2 eligible (rows v))=pair.2 <;>
        simp only [sameOutput,ite_true,ite_false]

    · have physical := marked_tower_stat_physical_ENTIRE_actual_fiber_mass sources targets tag category eligible markedTowerStatHelperAllCold observe
      dsimp only at physical
      rw [marked_tower_stat_cached_ENTIRE_category_value] at physical
      simpa only [markedTowerStatPhysicalFiberTable,markedTowerStatPhysicalFiberWeight,markedTowerStatPhysicalFiberFactor,
        markedTowerStatAddedSlot,markedTowerStatPhysicalInputCounts,markedTowerStatWholePhysicalKey,markedTowerStatWholePhysicalRowTag,
        markedTowerStatCategoryMemoAnswer,weightedTableObservation,List.map_map,Function.comp_def,
        ite_eq_right same,ite_eq_right (Ne.symm same),Int.one_mul] using physical

noncomputable def markedTowerStatIndependentFiberLoop
    (kernel : Fin 4 → FiniteWeightedTable MarkedTowerStatCategoryKey) :
    List (Fin 4) → FiniteWeightedTable MarkedTowerStatCategoryKey → FiniteWeightedTable MarkedTowerStatCategoryKey
  | [],prior => prior
  | category::categories,prior => markedTowerStatIndependentFiberLoop kernel categories (markedTowerStatConvolution prior (kernel category))

theorem marked_tower_stat_whole_physical_ENTIRE_observe_multiple
    (table : FiniteWeightedTable MarkedTowerStatCategoryKey) (coefficient : Int) (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation table (fun key => coefficient*observe key)=coefficient*weightedTableObservation table observe := by
  unfold weightedTableObservation
  have terms := congrArg List.sum (List.map_congr_left (l:=table) (fun entry _ =>
    show entry.2*(coefficient*observe entry.1)=coefficient*(entry.2*observe entry.1) from by ac_rfl))
  exact terms.trans (sum_map_mul_left_integer _ _ _)

theorem marked_tower_stat_whole_physical_ENTIRE_convolution_factors
    (first second next added : FiniteWeightedTable MarkedTowerStatCategoryKey) (a b : Int)
    (firstModels : ∀ observe,weightedTableObservation first observe=a*weightedTableObservation second observe)
    (addedModels : ∀ observe,weightedTableObservation next observe=b*weightedTableObservation added observe)
    (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation (markedTowerStatConvolution first next) observe=
      (a*b)*weightedTableObservation (markedTowerStatConvolution second added) observe := by
  rw [marked_tower_stat_population_ENTIRE_convolution_observation,firstModels,
    marked_tower_stat_population_ENTIRE_convolution_observation]
  have changed := weighted_table_observation_congr second _ _
    (fun key => addedModels (fun other => observe (markedTowerStatKeyAdd key other)))
  rw [changed,marked_tower_stat_whole_physical_ENTIRE_observe_multiple,Int.mul_assoc]

/-- Full arbitrary-fiber product, including its true varying mass/power
factor, against the existing source component reference. -/
theorem marked_tower_stat_whole_physical_ENTIRE_independent_loop
    {V T : Type} [DecidableEq V] (sources : FiniteListing V) (targets : FiniteListing T)
    (tag : V → Nat×Bool) (eligible : Bool) (slot : MarkedTowerStatMatrixSlot) (categories : List (Fin 4))
    (first second : FiniteWeightedTable MarkedTowerStatCategoryKey) (coefficient : Int)
    (models : ∀ observe,weightedTableObservation first observe=coefficient*weightedTableObservation second observe)
    (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation (markedTowerStatIndependentFiberLoop
      (fun c => markedTowerStatPhysicalFiberTable sources targets tag eligible c slot) categories first) observe=
      (coefficient*(categories.map (markedTowerStatPhysicalFiberFactor sources tag slot)).prod)*
        weightedTableObservation (markedTowerStatPopulationReferenceLoop targets.elements.length eligible slot
          (categories.map (fun c => (c,markedTowerStatPhysicalInputCounts sources tag c))) second) observe := by
  induction categories generalizing first second coefficient with
  | nil => simpa only [markedTowerStatIndependentFiberLoop,List.map_nil,List.prod_nil,Int.mul_one,
      markedTowerStatPopulationReferenceLoop] using models observe
  | cons c categories ih =>
    have nextModels := marked_tower_stat_whole_physical_ENTIRE_convolution_factors first second _ _ coefficient
      (markedTowerStatPhysicalFiberFactor sources tag slot c) models
      (fun consume => marked_tower_stat_whole_physical_ENTIRE_fiber_component sources targets tag eligible c slot consume)
    have continued := ih _ _ _ nextModels
    simpa only [markedTowerStatIndependentFiberLoop,markedTowerStatPopulationReferenceLoop,List.map_cons,List.prod_cons,
      Int.mul_assoc] using continued


noncomputable def markedTowerStatPhysicalWholeFactor {V : Type} (sources : FiniteListing V) (tag : V → Nat×Bool)
    (slot : MarkedTowerStatMatrixSlot) : Int :=
  match slot with | none => 1 | some pair => markedTowerStatPhysicalInputPowers sources tag pair.1

theorem marked_tower_stat_whole_physical_ENTIRE_factor_product
    {V : Type} (sources : FiniteListing V) (tag : V → Nat×Bool) (slot : MarkedTowerStatMatrixSlot) :
    ((finListing 4).elements.map (markedTowerStatPhysicalFiberFactor sources tag slot)).prod=
      markedTowerStatPhysicalWholeFactor sources tag slot := by
  cases slot with
  | none => exact list_product_ones_integer _
  | some pair =>
    have terms : markedTowerStatPhysicalFiberFactor sources tag (some pair)=
        (fun c => if c=pair.1 then markedTowerStatPhysicalInputPowers sources tag pair.1 else 1) := by
      funext c
      by_cases same : c=pair.1 <;> simp only [markedTowerStatPhysicalFiberFactor,same,ite_true,ite_false]
    rw [terms]
    exact marked_tower_stat_physical_ENTIRE_single_product _ (finListing 4).nodup pair.1 ((finListing 4).complete _) _

/-- ALL independent actual physical category stocks are joined to the
SAME genuine cached whole population matrix, for scalar mass and every
input/output moment, with the original individual input powers derived. -/
theorem marked_tower_stat_whole_physical_ENTIRE_independent_cached_population
    {V T : Type} [DecidableEq V] (sources : FiniteListing V) (targets : FiniteListing T)
    (tag : V → Nat×Bool) (eligible : Bool) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatMatrixSlot) (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation (markedTowerStatIndependentFiberLoop
      (fun c => markedTowerStatPhysicalFiberTable sources targets tag eligible c slot)
      (finListing 4).elements [(([0,0,0,0],0),1)]) observe=
      markedTowerStatPhysicalWholeFactor sources tag slot*
        weightedTableObservation (markedTowerStatPopulationComponent slot
          (markedTowerStatPopulationCached
            (markedTowerStatFourWrite (markedTowerStatPhysicalInputCounts sources tag),targets.elements.length,eligible) cache).1) observe := by
  have product := marked_tower_stat_whole_physical_ENTIRE_independent_loop sources targets tag eligible slot
    (finListing 4).elements [(([0,0,0,0],0),1)] [(([0,0,0,0],0),1)] 1 (fun _ => (Int.one_mul _).symm) observe
  rw [marked_tower_stat_whole_physical_ENTIRE_factor_product,Int.one_mul] at product
  rw [marked_tower_stat_cached_ENTIRE_actual_population]
  have represented := marked_tower_stat_population_ENTIRE_all_components
    (markedTowerStatPhysicalInputCounts sources tag) targets.elements.length eligible slot observe
  exact product.trans (congrArg (fun value : Int => markedTowerStatPhysicalWholeFactor sources tag slot*value) represented.symm)

theorem marked_tower_stat_whole_physical_ENTIRE_four_product_int (weight : Fin 4 → Int) :
    ((finListing 4).elements.map weight).prod=weight 0*weight 1*weight 2*weight 3 := by
  change weight 0*(weight 1*(weight 2*(weight 3*1)))=_
  simp only [Int.mul_one,Int.mul_assoc]

/-- Mass uses unit weight on the whole original row; a matrix moment
uses the selected actual INPUT fiber, retaining every physical label. -/
noncomputable def markedTowerStatWholePhysicalWeight {V T : Type} (sources : FiniteListing V) (targets : FiniteListing T)
    (tag : V → Nat×Bool) (eligible : Bool) (slot : MarkedTowerStatMatrixSlot)
    (rows : LayerRefinedProductionSourceRows T tag eligible) : Int :=
  match slot with
  | none => 1
  | some pair =>
    markedTowerStatWholePhysicalPowers (tagFiberListing sources (fun v => markedTowerStatInputCategory (tag v)) pair.1)
      targets (fun v => tag v.val) eligible ((markedTowerStatWholePhysicalFiberLabels tag eligible).forward rows pair.1) pair.2

theorem marked_tower_stat_whole_physical_ENTIRE_weight_product
    {V T : Type} [DecidableEq V] (sources : FiniteListing V) (targets : FiniteListing T)
    (tag : V → Nat×Bool) (eligible : Bool) (slot : MarkedTowerStatMatrixSlot)
    (rows : LayerRefinedProductionSourceRows T tag eligible) :
    ((finListing 4).elements.map (fun c => markedTowerStatPhysicalFiberWeight sources targets tag eligible c slot
      ((markedTowerStatWholePhysicalFiberLabels tag eligible).forward rows c))).prod=
      markedTowerStatWholePhysicalWeight sources targets tag eligible slot rows := by
  cases slot with
  | none => exact list_product_ones_integer _
  | some pair =>
    let weights := fun c => markedTowerStatWholePhysicalPowers
      (tagFiberListing sources (fun v => markedTowerStatInputCategory (tag v)) c) targets (fun v => tag v.val) eligible
      ((markedTowerStatWholePhysicalFiberLabels tag eligible).forward rows c) pair.2
    have terms : (fun c => markedTowerStatPhysicalFiberWeight sources targets tag eligible c (some pair)
        ((markedTowerStatWholePhysicalFiberLabels tag eligible).forward rows c))=
        (fun c => if c=pair.1 then weights pair.1 else 1) := by
      funext c
      by_cases same : c=pair.1
      · subst c;rfl
      · simp only [markedTowerStatPhysicalFiberWeight,ite_eq_right same]
    rw [terms]
    exact marked_tower_stat_physical_ENTIRE_single_product _ (finListing 4).nodup pair.1 ((finListing 4).complete _) _

theorem marked_tower_stat_whole_physical_ENTIRE_zero_key
    {V T : Type} (sources : FiniteListing V) (targets : FiniteListing T) (tag : V → Nat×Bool)
    (eligible : Bool) (rows : LayerRefinedProductionSourceRows T tag eligible) :
    markedTowerStatKeyAdd ([0,0,0,0],0) (markedTowerStatWholePhysicalKey sources targets tag eligible rows)=
      markedTowerStatWholePhysicalKey sources targets tag eligible rows := by
  change markedTowerStatKeyAdd (List.ofFn (fun _ : Fin 4 => 0),0) _=_
  unfold markedTowerStatKeyAdd markedTowerStatWholePhysicalKey markedTowerStatPhysicalAssignmentKey
  dsimp only
  refine Prod.ext ?_ (Nat.zero_add _)
  dsimp only
  apply congrArg List.ofFn
  funext i
  simp only [List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some,Nat.zero_add]


/-- The independent four physical row stocks enumerate the WHOLE
actual source-row carrier through BOTH inverse maps, with its complete
joint key and scalar/pointed power weight. -/
theorem marked_tower_stat_whole_physical_ENTIRE_four_stock
    {V T : Type} [DecidableEq V] (sources : FiniteListing V) (targets : FiniteListing T)
    (tag : V → Nat×Bool) (eligible : Bool) (slot : MarkedTowerStatMatrixSlot)
    (observe : MarkedTowerStatCategoryKey → Int) :
    let vertices := fun c => tagFiberListing sources (fun v => markedTowerStatInputCategory (tag v)) c
    let tags := fun c (v : TagFiber (fun v => markedTowerStatInputCategory (tag v)) c) => tag v.val
    let lists := fun c => layerRefinedProductionSourceRowsListing (vertices c) targets (tags c) eligible
    let weight := fun c rows => markedTowerStatPhysicalFiberWeight sources targets tag eligible c slot rows
    let key := fun c rows => markedTowerStatWholePhysicalKey (vertices c) targets (tags c) eligible rows
    ((layerRefinedProductionSourceRowsListing sources targets tag eligible).elements.map (fun rows =>
      markedTowerStatWholePhysicalWeight sources targets tag eligible slot rows*
        observe (markedTowerStatWholePhysicalKey sources targets tag eligible rows))).sum=
      ((productListing (lists 0) (productListing (lists 1) (productListing (lists 2) (lists 3)))).elements.map (fun values =>
        (weight 0 values.1*weight 1 values.2.1*weight 2 values.2.2.1*weight 3 values.2.2.2)*
          observe (markedTowerStatKeyFour (key 0 values.1) (key 1 values.2.1) (key 2 values.2.2.1) (key 3 values.2.2.2)))).sum := by
  let vertices := fun c => tagFiberListing sources (fun v => markedTowerStatInputCategory (tag v)) c
  let tags := fun c (v : TagFiber (fun v => markedTowerStatInputCategory (tag v)) c) => tag v.val
  let lists := fun c => layerRefinedProductionSourceRowsListing (vertices c) targets (tags c) eligible
  let weight := fun c rows => markedTowerStatPhysicalFiberWeight sources targets tag eligible c slot rows
  let key := fun c rows => markedTowerStatWholePhysicalKey (vertices c) targets (tags c) eligible rows
  let first := fun rows : LayerRefinedProductionSourceRows T tag eligible =>
    markedTowerStatWholePhysicalWeight sources targets tag eligible slot rows*observe (markedTowerStatWholePhysicalKey sources targets tag eligible rows)
  let second := fun values : LayerRefinedProductionSourceRows T (tags 0) eligible×
      LayerRefinedProductionSourceRows T (tags 1) eligible×LayerRefinedProductionSourceRows T (tags 2) eligible×
      LayerRefinedProductionSourceRows T (tags 3) eligible =>
    (weight 0 values.1*weight 1 values.2.1*weight 2 values.2.2.1*weight 3 values.2.2.2)*
      observe (markedTowerStatKeyFour (key 0 values.1) (key 1 values.2.1) (key 2 values.2.2.1) (key 3 values.2.2.2))
  exact weighted_sum_relabel_integer (layerRefinedProductionSourceRowsListing sources targets tag eligible)
    (productListing (lists 0) (productListing (lists 1) (productListing (lists 2) (lists 3))))
    (markedTowerStatWholePhysicalFourLabels tag eligible) first second (by
      intro rows
      have weights := marked_tower_stat_whole_physical_ENTIRE_weight_product sources targets tag eligible slot rows
      rw [marked_tower_stat_whole_physical_ENTIRE_four_product_int] at weights
      have keys := marked_tower_stat_whole_physical_ENTIRE_four_key sources targets tag eligible rows
      dsimp only at keys
      dsimp only [first,second,markedTowerStatWholePhysicalFourLabels,LabelIso.trans,markedTowerStatFourPiLabels]
      rw [←weights,keys])

/-- Full independent product order is the original physical row census,
not a restricted grammar, prefix, marginal or callback population. -/
theorem marked_tower_stat_whole_physical_ENTIRE_row_stock_product
    {V T : Type} [DecidableEq V] (sources : FiniteListing V) (targets : FiniteListing T)
    (tag : V → Nat×Bool) (eligible : Bool) (slot : MarkedTowerStatMatrixSlot)
    (observe : MarkedTowerStatCategoryKey → Int) :
    ((layerRefinedProductionSourceRowsListing sources targets tag eligible).elements.map (fun rows =>
      markedTowerStatWholePhysicalWeight sources targets tag eligible slot rows*
        observe (markedTowerStatWholePhysicalKey sources targets tag eligible rows))).sum=
      weightedTableObservation (markedTowerStatIndependentFiberLoop
        (fun c => markedTowerStatPhysicalFiberTable sources targets tag eligible c slot)
        (finListing 4).elements [(([0,0,0,0],0),1)]) observe := by
  rw [marked_tower_stat_whole_physical_ENTIRE_four_stock]
  rw [show (finListing 4).elements=[0,1,2,3] from rfl]
  dsimp only [markedTowerStatIndependentFiberLoop]
  simp only [marked_tower_stat_population_ENTIRE_convolution_observation]
  simp only [markedTowerStatPhysicalFiberTable,weightedTableObservation,List.map_map,Function.comp_def,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.one_mul,Int.add_zero]
  simp only [marked_tower_stat_whole_physical_ENTIRE_zero_key]
  simp only [weighted_product_sum_integer,markedTowerStatKeyFour,Int.mul_assoc,sum_map_mul_left_integer]


/-- END-TO-END ENTIRE actual physical row census, scalar and every
input/output moment, through the actual population LRU with the literal
derived four populations and actual individual input power sums. -/
theorem marked_tower_stat_whole_physical_ENTIRE_cached_row_census
    {V T : Type} [DecidableEq V] (sources : FiniteListing V) (targets : FiniteListing T)
    (tag : V → Nat×Bool) (eligible : Bool) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatMatrixSlot) (observe : MarkedTowerStatCategoryKey → Int) :
    ((layerRefinedProductionSourceRowsListing sources targets tag eligible).elements.map (fun rows =>
      markedTowerStatWholePhysicalWeight sources targets tag eligible slot rows*
        observe (markedTowerStatWholePhysicalKey sources targets tag eligible rows))).sum=
      markedTowerStatPhysicalWholeFactor sources tag slot*
        weightedTableObservation (markedTowerStatPopulationComponent slot
          (markedTowerStatPopulationCached
            (markedTowerStatFourWrite (markedTowerStatPhysicalInputCounts sources tag),targets.elements.length,eligible) cache).1) observe :=
  (marked_tower_stat_whole_physical_ENTIRE_row_stock_product sources targets tag eligible slot observe).trans
    (marked_tower_stat_whole_physical_ENTIRE_independent_cached_population sources targets tag eligible cache slot observe)

theorem marked_tower_stat_whole_physical_ENTIRE_cached_mass
    {V T : Type} [DecidableEq V] (sources : FiniteListing V) (targets : FiniteListing T)
    (tag : V → Nat×Bool) (eligible : Bool) (cache : MarkedTowerStatHelperContext)
    (observe : MarkedTowerStatCategoryKey → Int) :
    ((layerRefinedProductionSourceRowsListing sources targets tag eligible).elements.map (fun rows =>
      observe (markedTowerStatWholePhysicalKey sources targets tag eligible rows))).sum=
      weightedTableObservation (markedTowerStatPopulationComponent none
        (markedTowerStatPopulationCached
          (markedTowerStatFourWrite (markedTowerStatPhysicalInputCounts sources tag),targets.elements.length,eligible) cache).1) observe := by
  simpa only [markedTowerStatWholePhysicalWeight,markedTowerStatPhysicalWholeFactor,Int.one_mul] using
    marked_tower_stat_whole_physical_ENTIRE_cached_row_census sources targets tag eligible cache none observe

/-- Whole physical updated degree-power is the sum of the FOUR actual
input-fiber contributions; no class loses its original physical labels. -/
theorem marked_tower_stat_whole_physical_ENTIRE_component_power_sum
    {V T : Type} [DecidableEq V] (sources : FiniteListing V) (targets : FiniteListing T)
    (tag : V → Nat×Bool) (eligible : Bool) (rows : LayerRefinedProductionSourceRows T tag eligible) (output : Fin 4) :
    markedTowerStatWholePhysicalPowers sources targets tag eligible rows output=
      ((finListing 4).elements.map (fun input =>
        markedTowerStatWholePhysicalWeight sources targets tag eligible (some (input,output)) rows)).sum := by
  rw [marked_tower_stat_whole_physical_ENTIRE_four_sum_int]
  exact marked_tower_stat_whole_physical_ENTIRE_four_powers sources targets tag eligible rows output

/-- ENTIRE actual physical transition power sums use the SAME cached
matrix and the literal source Apply, with actual varying positive degrees,
full joint output counts/return shots and no supplied population grammar. -/
theorem marked_tower_stat_whole_physical_ENTIRE_cached_apply
    {V T : Type} [DecidableEq V] (sources : FiniteListing V) (targets : FiniteListing T)
    (tag : V → Nat×Bool) (eligible : Bool) (cache : MarkedTowerStatHelperContext)
    (output : Fin 4) (observe : MarkedTowerStatCategoryKey → Int) :
    ((layerRefinedProductionSourceRowsListing sources targets tag eligible).elements.map (fun rows =>
      markedTowerStatWholePhysicalPowers sources targets tag eligible rows output*
        observe (markedTowerStatWholePhysicalKey sources targets tag eligible rows))).sum=
      weightedTableObservation (markedTowerStatPopulationAppliedTable (markedTowerStatPhysicalInputPowers sources tag) output
        (markedTowerStatPopulationCached
          (markedTowerStatFourWrite (markedTowerStatPhysicalInputCounts sources tag),targets.elements.length,eligible) cache).1) observe := by
  let assignments := layerRefinedProductionSourceRowsListing sources targets tag eligible
  let term := fun (input : Fin 4) (rows : LayerRefinedProductionSourceRows T tag eligible) =>
    markedTowerStatWholePhysicalWeight sources targets tag eligible (some (input,output)) rows
  let consume := fun rows : LayerRefinedProductionSourceRows T tag eligible =>
    observe (markedTowerStatWholePhysicalKey sources targets tag eligible rows)
  have expanded : (assignments.elements.map (fun rows =>
      markedTowerStatWholePhysicalPowers sources targets tag eligible rows output*consume rows)).sum=
      ((finListing 4).elements.map (fun input => (assignments.elements.map (fun rows => term input rows*consume rows)).sum)).sum := by
    simp only [marked_tower_stat_whole_physical_ENTIRE_component_power_sum,←sum_map_mul_right_integer]
    exact sum_map_exchange_integer _ _ _
  rw [expanded,marked_tower_stat_population_ENTIRE_apply_observation]
  apply congrArg List.sum
  apply List.map_congr_left
  intro input _
  exact marked_tower_stat_whole_physical_ENTIRE_cached_row_census sources targets tag eligible cache (some (input,output)) observe

/-- Genuine all-global cold startup gives mass AND ALL4 physical power
components on the SAME complete row stock and full output key. The source
history, empty populations and target-zero cases require no hypotheses. -/
theorem marked_tower_stat_whole_physical_ENTIRE_cold_statistics
    {V T : Type} [DecidableEq V] (sources : FiniteListing V) (targets : FiniteListing T)
    (tag : V → Nat×Bool) (eligible : Bool) (observe : MarkedTowerStatCategoryKey → Int) :
    let run := markedTowerStatPopulationCached
      (markedTowerStatFourWrite (markedTowerStatPhysicalInputCounts sources tag),targets.elements.length,eligible) markedTowerStatHelperAllCold
    ((layerRefinedProductionSourceRowsListing sources targets tag eligible).elements.map (fun rows =>
      observe (markedTowerStatWholePhysicalKey sources targets tag eligible rows))).sum=
      weightedTableObservation (markedTowerStatPopulationComponent none run.1) observe ∧
    (∀ output,((layerRefinedProductionSourceRowsListing sources targets tag eligible).elements.map (fun rows =>
      markedTowerStatWholePhysicalPowers sources targets tag eligible rows output*
        observe (markedTowerStatWholePhysicalKey sources targets tag eligible rows))).sum=
      weightedTableObservation (markedTowerStatPopulationAppliedTable (markedTowerStatPhysicalInputPowers sources tag) output run.1) observe) ∧
    MarkedTowerStatHelperGlobalsRetained markedTowerStatHelperAllCold run.2 ∧
    markedTowerStatPopulationCached
      (markedTowerStatFourWrite (markedTowerStatPhysicalInputCounts sources tag),targets.elements.length,eligible) run.2=run :=
  ⟨marked_tower_stat_whole_physical_ENTIRE_cached_mass sources targets tag eligible markedTowerStatHelperAllCold observe,
    (fun output => marked_tower_stat_whole_physical_ENTIRE_cached_apply sources targets tag eligible markedTowerStatHelperAllCold output observe),
    marked_tower_stat_cached_ENTIRE_population_globals _ _,marked_tower_stat_cached_ENTIRE_population_repeat _ _⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Native cohort subset degree is exactly the ACTUAL graph-source
nonreturn increment, on the existing selected-regime physical row maps. -/
theorem marked_tower_stat_cohort_ENTIRE_actual_row_degree
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (active : cohort≠.unplaced)
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value)
    (source : {f // LayerRefinedProductionCohortSource plan cohort f})
    (row : LayerCurrentSourceTargets plan selected.val regimes source.val → Prop) :
    selectionSize (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes cohort).elements
      ((layerRefinedProductionActualCohortRowLabels plan selected regimes cohort active source value returns).forward row).val.1=
      (layerCurrentDegreeTag cones frees plan selected.val regimes source.val row).1.val := by
  have moved := layer_refined_production_outgoing_targets_degree
    (subtypeListing (layerCurrentSourceTargetListing cones frees plan selected.val regimes source.val)
      (LayerCurrentSourcePhysical plan selected.val regimes source.val))
    (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes cohort)
    (layerRefinedProductionCohortTargetLabels plan selected.val regimes cohort active source) _ _
    (layer_refined_production_cohort_old_shot_eligible plan selected regimes cohort active source value returns)
    ((layerCurrentSourceRowLabels plan selected.val regimes source.val).forward row)
  exact moved.symm

theorem marked_tower_stat_cohort_ENTIRE_actual_row_shot
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (active : cohort≠.unplaced)
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value)
    (source : {f // LayerRefinedProductionCohortSource plan cohort f})
    (row : LayerCurrentSourceTargets plan selected.val regimes source.val → Prop) :
    ((layerRefinedProductionActualCohortRowLabels plan selected regimes cohort active source value returns).forward row).val.2=
      (layerCurrentDegreeTag cones frees plan selected.val regimes source.val row).2 := rfl

theorem marked_tower_stat_cohort_ENTIRE_shot_counter_add (count : Nat) (bit : Bool) :
    decide (count+bitValue bit≠0)=(decide (count≠0) || bit) := by
  by_cases zero : count=0 <;> cases bit <;> simp [zero,bitValue]

/-- Literal updated physical degree/shot coordinates, BEFORE any
population compression or aggregate cache model is introduced. -/
noncomputable def markedTowerStatActualCohortUpdatedTag
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (value : LayerTrackedValues F)
    (rows : LayerRefinedProductionActualCohortRows plan selected.val regimes cohort)
    (source : {f // LayerRefinedProductionCohortSource plan cohort f}) : Nat×Bool :=
  let cell := layerCurrentDegreeTag cones frees plan selected.val regimes source.val (rows source)
  (value.degree source.val+cell.1.val,decide (value.returnShots source.val+bitValue cell.2≠0))

theorem marked_tower_stat_cohort_ENTIRE_actual_updated_tag
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (active : cohort≠.unplaced)
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value)
    (rows : LayerRefinedProductionActualCohortRows plan selected.val regimes cohort)
    (source : {f // LayerRefinedProductionCohortSource plan cohort f}) :
    markedTowerStatActualCohortUpdatedTag cones frees plan selected regimes cohort value rows source=
      layerRefinedLiteralRowClass
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes cohort)
        (layerRefinedProductionTrackedSourceTag value source.val).1 (layerRefinedProductionTrackedSourceTag value source.val).2
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes cohort)
        ((layerRefinedProductionActualCohortRowsLabels plan selected regimes cohort active value returns).forward rows source) := by
  unfold markedTowerStatActualCohortUpdatedTag layerRefinedLiteralRowClass
  dsimp only [layerRefinedProductionActualCohortRowsLabels,dependentPiFiberwiseLabels,layerRefinedProductionTrackedSourceTag]
  rw [marked_tower_stat_cohort_ENTIRE_actual_row_degree cones frees plan selected regimes cohort active value returns source,
    marked_tower_stat_cohort_ENTIRE_actual_row_shot cones frees plan selected regimes cohort active value returns source,
    marked_tower_stat_cohort_ENTIRE_shot_counter_add]

/-- The SAME actual degree/shot update is the raw tracked graph update
for every original selected-regime row, with its original physical pins. -/
theorem marked_tower_stat_cohort_ENTIRE_raw_tracked_update
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes)
    (cohort : LayerPlacementCohort) (source : {f // LayerRefinedProductionCohortSource plan cohort f}) :
    markedTowerStatActualCohortUpdatedTag cones frees plan selected regimes cohort value (fun source => rows source.val) source=
      layerRefinedProductionTrackedSourceTag
        (layerRawTrackedNext cones frees plan selected (layerCurrentRowsConfiguration plan selected regimes enabled rows) value) source.val := by
  rw [layer_current_degree_values_raw cones frees plan selected regimes enabled rows value]
  rfl

noncomputable def markedTowerStatActualCohortKey
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (value : LayerTrackedValues F)
    (rows : LayerRefinedProductionActualCohortRows plan selected.val regimes cohort) : MarkedTowerStatCategoryKey :=
  markedTowerStatPhysicalAssignmentKey (layerRefinedProductionCohortSourceListing frees plan cohort) (fun source =>
    (markedTowerStatInputCategory (markedTowerStatActualCohortUpdatedTag cones frees plan selected regimes cohort value rows source),
      (layerCurrentDegreeTag cones frees plan selected.val regimes source.val (rows source)).2))

noncomputable def markedTowerStatActualCohortPowers
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (value : LayerTrackedValues F)
    (rows : LayerRefinedProductionActualCohortRows plan selected.val regimes cohort) (output : Fin 4) : Int :=
  ((layerRefinedProductionCohortSourceListing frees plan cohort).elements.map (fun source =>
    (3 : Int)^(markedTowerStatActualCohortUpdatedTag cones frees plan selected regimes cohort value rows source).1*
      (if markedTowerStatInputCategory (markedTowerStatActualCohortUpdatedTag cones frees plan selected regimes cohort value rows source)=output then 1 else 0))).sum

theorem marked_tower_stat_cohort_ENTIRE_actual_key_coordinates
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (active : cohort≠.unplaced)
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value)
    (rows : LayerRefinedProductionActualCohortRows plan selected.val regimes cohort) :
    markedTowerStatActualCohortKey cones frees plan selected regimes cohort value rows=
      markedTowerStatWholePhysicalKey (layerRefinedProductionCohortSourceListing frees plan cohort)
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes cohort)
        (fun source => layerRefinedProductionTrackedSourceTag value source.val)
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes cohort)
        ((layerRefinedProductionActualCohortRowsLabels plan selected regimes cohort active value returns).forward rows) := by
  unfold markedTowerStatActualCohortKey markedTowerStatWholePhysicalKey
  apply congrArg (markedTowerStatPhysicalAssignmentKey _)
  funext source
  unfold markedTowerStatWholePhysicalRowTag
  rw [marked_tower_stat_cohort_ENTIRE_actual_updated_tag cones frees plan selected regimes cohort active value returns rows source]
  exact Prod.ext rfl (marked_tower_stat_cohort_ENTIRE_actual_row_shot cones frees plan selected regimes cohort active value returns source (rows source)).symm

theorem marked_tower_stat_cohort_ENTIRE_actual_power_coordinates
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (active : cohort≠.unplaced)
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value)
    (rows : LayerRefinedProductionActualCohortRows plan selected.val regimes cohort) (output : Fin 4) :
    markedTowerStatActualCohortPowers cones frees plan selected regimes cohort value rows output=
      markedTowerStatWholePhysicalPowers (layerRefinedProductionCohortSourceListing frees plan cohort)
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes cohort)
        (fun source => layerRefinedProductionTrackedSourceTag value source.val)
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes cohort)
        ((layerRefinedProductionActualCohortRowsLabels plan selected regimes cohort active value returns).forward rows) output := by
  unfold markedTowerStatActualCohortPowers markedTowerStatWholePhysicalPowers
  apply congrArg List.sum
  apply List.map_congr_left
  intro source _
  rw [marked_tower_stat_cohort_ENTIRE_actual_updated_tag cones frees plan selected regimes cohort active value returns rows source]
  rfl


noncomputable def markedTowerStatActualCohortQuery
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (value : LayerTrackedValues F) : MarkedTowerStatPopulationMemoKey :=
  (markedTowerStatFourWrite (markedTowerStatPhysicalInputCounts (layerRefinedProductionCohortSourceListing frees plan cohort)
    (fun source => layerRefinedProductionTrackedSourceTag value source.val)),
    (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes cohort).elements.length,
    layerRefinedProductionCohortReturnEligible plan selected.val regimes cohort)

noncomputable def markedTowerStatActualCohortInputPowers
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (cohort : LayerPlacementCohort)
    (value : LayerTrackedValues F) : Fin 4 → Int :=
  markedTowerStatPhysicalInputPowers (layerRefinedProductionCohortSourceListing frees plan cohort)
    (fun source => layerRefinedProductionTrackedSourceTag value source.val)

/-- Complete ORIGINAL selected-regime actual cohort row census under
its genuine derived target/eligibility/population cache key. -/
theorem marked_tower_stat_cohort_ENTIRE_actual_cached_mass
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (active : cohort≠.unplaced)
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value)
    (cache : MarkedTowerStatHelperContext) (observe : MarkedTowerStatCategoryKey → Int) :
    ((layerRefinedProductionActualCohortRowsListing cones frees plan selected.val regimes cohort).elements.map (fun rows =>
      observe (markedTowerStatActualCohortKey cones frees plan selected regimes cohort value rows))).sum=
      weightedTableObservation (markedTowerStatPopulationComponent none
        (markedTowerStatPopulationCached (markedTowerStatActualCohortQuery cones frees plan selected regimes cohort value) cache).1) observe := by
  let sources := layerRefinedProductionCohortSourceListing frees plan cohort
  let targets := layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes cohort
  let tag := fun source : {f // LayerRefinedProductionCohortSource plan cohort f} => layerRefinedProductionTrackedSourceTag value source.val
  let eligible := layerRefinedProductionCohortReturnEligible plan selected.val regimes cohort
  have transported := weighted_sum_relabel_integer
    (layerRefinedProductionActualCohortRowsListing cones frees plan selected.val regimes cohort)
    (layerRefinedProductionSourceRowsListing sources targets tag eligible)
    (layerRefinedProductionActualCohortRowsLabels plan selected regimes cohort active value returns)
    (fun rows => observe (markedTowerStatActualCohortKey cones frees plan selected regimes cohort value rows))
    (fun rows => observe (markedTowerStatWholePhysicalKey sources targets tag eligible rows))
    (fun rows => congrArg observe (marked_tower_stat_cohort_ENTIRE_actual_key_coordinates cones frees plan selected regimes cohort active value returns rows))
  exact transported.trans (marked_tower_stat_whole_physical_ENTIRE_cached_mass sources targets tag eligible cache observe)

/-- ALL4 actual original cohort powers use the SAME real population
cache and Apply. The tracked graph degrees/return increments are retained,
not supplied by a coarse population or homogeneous-degree premise. -/
theorem marked_tower_stat_cohort_ENTIRE_actual_cached_powers
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (active : cohort≠.unplaced)
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value)
    (cache : MarkedTowerStatHelperContext) (output : Fin 4) (observe : MarkedTowerStatCategoryKey → Int) :
    ((layerRefinedProductionActualCohortRowsListing cones frees plan selected.val regimes cohort).elements.map (fun rows =>
      markedTowerStatActualCohortPowers cones frees plan selected regimes cohort value rows output*
        observe (markedTowerStatActualCohortKey cones frees plan selected regimes cohort value rows))).sum=
      weightedTableObservation (markedTowerStatPopulationAppliedTable
        (markedTowerStatActualCohortInputPowers frees plan cohort value) output
        (markedTowerStatPopulationCached (markedTowerStatActualCohortQuery cones frees plan selected regimes cohort value) cache).1) observe := by
  let sources := layerRefinedProductionCohortSourceListing frees plan cohort
  let targets := layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes cohort
  let tag := fun source : {f // LayerRefinedProductionCohortSource plan cohort f} => layerRefinedProductionTrackedSourceTag value source.val
  let eligible := layerRefinedProductionCohortReturnEligible plan selected.val regimes cohort
  have transported := weighted_sum_relabel_integer
    (layerRefinedProductionActualCohortRowsListing cones frees plan selected.val regimes cohort)
    (layerRefinedProductionSourceRowsListing sources targets tag eligible)
    (layerRefinedProductionActualCohortRowsLabels plan selected regimes cohort active value returns)
    (fun rows => markedTowerStatActualCohortPowers cones frees plan selected regimes cohort value rows output*
      observe (markedTowerStatActualCohortKey cones frees plan selected regimes cohort value rows))
    (fun rows => markedTowerStatWholePhysicalPowers sources targets tag eligible rows output*
      observe (markedTowerStatWholePhysicalKey sources targets tag eligible rows)) (by
        intro rows
        rw [marked_tower_stat_cohort_ENTIRE_actual_power_coordinates cones frees plan selected regimes cohort active value returns rows,
          marked_tower_stat_cohort_ENTIRE_actual_key_coordinates cones frees plan selected regimes cohort active value returns rows])
  exact transported.trans (marked_tower_stat_whole_physical_ENTIRE_cached_apply sources targets tag eligible cache output observe)

/-- Literal old-row Apply materialization before entering the previous
row loop, preserving the actual returned OLD matrix dictionary order. -/
noncomputable def markedTowerStatOldAppliedRows (sums : Fin 4 → Int) (table : MarkedTowerStatPopulationTable) : MarkedTowerStatCategoryTable :=
  table.map (fun row => (row.1,(row.2.1,fun output => markedTowerStatPopulationApply sums row.2.2 output)))

noncomputable def markedTowerStatBothRow (mass : Int) (previousSums : Fin 4 → Int)
    (previous : MarkedTowerStatCategoryKey×MarkedTowerStatPopulationValue)
    (old : MarkedTowerStatCategoryKey×MarkedTowerStatCategoryValue) : MarkedTowerStatCategoryKey×MarkedTowerStatCategoryValue :=
  (markedTowerStatKeyAdd previous.1 old.1,(mass*previous.2.1*old.2.1,
    fun output => markedTowerStatPopulationApply previousSums previous.2.2 output*old.2.1+old.2.2 output*previous.2.1))

/-- Actual previous outer/old inner source word. Old rows have already
been materialized, so their Apply is shared across ALL previous rows. -/
noncomputable def markedTowerStatBothRows (mass : Int) (previousSums oldSums : Fin 4 → Int)
    (previous old : MarkedTowerStatPopulationTable) : MarkedTowerStatCategoryTable :=
  let oldRows := markedTowerStatOldAppliedRows oldSums old
  previous.flatMap (fun row => oldRows.map (markedTowerStatBothRow mass previousSums row))

/-- Actual statistical call order: PREVIOUS query, then OLD query on
its immediately returned WHOLE helper context, then old Apply materialization
and actual previous/old row loops. No cached history is hoisted or replaced. -/
noncomputable def markedTowerStatBothCached (mass : Int) (previousSums oldSums : Fin 4 → Int)
    (previousKey oldKey : MarkedTowerStatPopulationMemoKey) (cache : MarkedTowerStatHelperContext) :
    MarkedTowerStatCategoryTable×MarkedTowerStatHelperContext :=
  let previous := markedTowerStatPopulationCached previousKey cache
  let old := markedTowerStatPopulationCached oldKey previous.2
  (markedTowerStatBothRows mass previousSums oldSums previous.1 old.1,old.2)

theorem marked_tower_stat_cohort_ENTIRE_both_cached_value
    (mass : Int) (previousSums oldSums : Fin 4 → Int) (previousKey oldKey : MarkedTowerStatPopulationMemoKey)
    (cache : MarkedTowerStatHelperContext) :
    (markedTowerStatBothCached mass previousSums oldSums previousKey oldKey cache).1=
      markedTowerStatBothRows mass previousSums oldSums (markedTowerStatPopulationMemoAnswer previousKey)
        (markedTowerStatPopulationMemoAnswer oldKey) := by
  dsimp only [markedTowerStatBothCached]
  rw [marked_tower_stat_cached_ENTIRE_population_value,marked_tower_stat_cached_ENTIRE_population_value]

theorem marked_tower_stat_cohort_ENTIRE_both_cached_globals
    (mass : Int) (previousSums oldSums : Fin 4 → Int) (previousKey oldKey : MarkedTowerStatPopulationMemoKey)
    (cache : MarkedTowerStatHelperContext) :
    MarkedTowerStatHelperGlobalsRetained cache (markedTowerStatBothCached mass previousSums oldSums previousKey oldKey cache).2 :=
  marked_tower_stat_cached_ENTIRE_globals_retained_trans
    (marked_tower_stat_cached_ENTIRE_population_globals previousKey cache)
    (marked_tower_stat_cached_ENTIRE_population_globals oldKey _)


theorem marked_tower_stat_cohort_ENTIRE_both_rows_mass
    (mass : Int) (previousSums oldSums : Fin 4 → Int) (previous old : MarkedTowerStatPopulationTable)
    (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation (markedTowerStatCategoryComponent none
      (markedTowerStatBothRows mass previousSums oldSums previous old)) observe=
      mass*weightedTableObservation (markedTowerStatConvolution (markedTowerStatPopulationComponent none previous)
        (markedTowerStatPopulationComponent none old)) observe := by
  rw [marked_tower_stat_population_ENTIRE_convolution_observation]
  simp only [markedTowerStatBothRows,markedTowerStatOldAppliedRows,markedTowerStatCategoryComponent,
    markedTowerStatPopulationComponent,weightedTableObservation,List.map_map,Function.comp_def,markedTowerStatValueComponent,
    markedTowerStatMatrixComponent]
  rw [flat_map_weight_sum_integer]
  simp only [List.map_map,Function.comp_def,markedTowerStatBothRow,Int.mul_assoc,sum_map_mul_left_integer]

theorem marked_tower_stat_cohort_ENTIRE_both_rows_powers
    (mass : Int) (previousSums oldSums : Fin 4 → Int) (previous old : MarkedTowerStatPopulationTable)
    (output : Fin 4) (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation (markedTowerStatCategoryComponent (some output)
      (markedTowerStatBothRows mass previousSums oldSums previous old)) observe=
      weightedTableObservation (markedTowerStatConvolution (markedTowerStatPopulationAppliedTable previousSums output previous)
        (markedTowerStatPopulationComponent none old)) observe+
      weightedTableObservation (markedTowerStatConvolution (markedTowerStatPopulationComponent none previous)
        (markedTowerStatPopulationAppliedTable oldSums output old)) observe := by
  simp only [marked_tower_stat_population_ENTIRE_convolution_observation]
  simp only [markedTowerStatBothRows,markedTowerStatOldAppliedRows,markedTowerStatCategoryComponent,
    markedTowerStatPopulationComponent,markedTowerStatPopulationAppliedTable,weightedTableObservation,
    List.map_map,Function.comp_def,markedTowerStatValueComponent,markedTowerStatMatrixComponent]
  rw [flat_map_weight_sum_integer]
  simp only [List.map_map,Function.comp_def,markedTowerStatBothRow,Int.add_mul,sum_map_add_integer]
  congr 1
  · simp only [Int.mul_assoc,sum_map_mul_left_integer]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro previousRow _
    rw [←sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro oldRow _
    ac_rfl

/-- All independent physical row-pair assignments, with unrestricted
joint key observation, transport through their actual weighted kernels. -/
theorem marked_tower_stat_cohort_ENTIRE_product_kernels
    {A B : Type} (first : FiniteListing A) (second : FiniteListing B)
    (firstKey : A → MarkedTowerStatCategoryKey) (secondKey : B → MarkedTowerStatCategoryKey)
    (firstWeight : A → Int) (secondWeight : B → Int)
    (firstTable secondTable : FiniteWeightedTable MarkedTowerStatCategoryKey)
    (firstModels : ∀ observe,(first.elements.map (fun a => firstWeight a*observe (firstKey a))).sum=
      weightedTableObservation firstTable observe)
    (secondModels : ∀ observe,(second.elements.map (fun b => secondWeight b*observe (secondKey b))).sum=
      weightedTableObservation secondTable observe) (observe : MarkedTowerStatCategoryKey → Int) :
    ((productListing first second).elements.map (fun pair =>
      (firstWeight pair.1*secondWeight pair.2)*observe (markedTowerStatKeyAdd (firstKey pair.1) (secondKey pair.2)))).sum=
      weightedTableObservation (markedTowerStatConvolution firstTable secondTable) observe := by
  rw [weighted_product_sum_integer,marked_tower_stat_population_ENTIRE_convolution_observation]
  have nested : ∀ a,(second.elements.map (fun b =>
      (firstWeight a*secondWeight b)*observe (markedTowerStatKeyAdd (firstKey a) (secondKey b)))).sum=
      firstWeight a*weightedTableObservation secondTable (fun key => observe (markedTowerStatKeyAdd (firstKey a) key)) := by
    intro a
    simp only [Int.mul_assoc,sum_map_mul_left_integer]
    exact congrArg (fun value : Int => firstWeight a*value)
      (secondModels (fun key => observe (markedTowerStatKeyAdd (firstKey a) key)))
  simp only [nested]
  exact firstModels (fun key => weightedTableObservation secondTable (fun other => observe (markedTowerStatKeyAdd key other)))


theorem marked_tower_stat_cohort_ENTIRE_filter_other_find
    {K A : Type} (key wanted : K) (different : wanted≠key) (rows : List (K×A)) :
    markedTowerSourceMemoFind wanted (rows.filter (fun entry => decide (entry.1≠key)))=
      markedTowerSourceMemoFind wanted rows := by
  induction rows with
  | nil => rfl
  | cons entry rows ih =>
    rw [List.filter_cons]
    by_cases keep : decide (entry.1≠key)=true
    · rw [ite_eq_left keep,markedTowerSourceMemoFind,markedTowerSourceMemoFind]
      by_cases found : entry.1=wanted
      · rw [ite_eq_left found,ite_eq_left found]
      · rw [ite_eq_right found,ite_eq_right found]
        exact ih
    · have removed : entry.1=key := by
        apply Classical.byContradiction
        intro differentEntry
        exact keep (decide_eq_true differentEntry)
      have other : entry.1≠wanted := fun same => different (same.symm.trans removed)
      rw [ite_eq_right keep,markedTowerSourceMemoFind,ite_eq_right other]
      exact ih

theorem marked_tower_stat_cohort_ENTIRE_store_other_find
    {K A : Type} (key wanted : K) (different : wanted≠key) (value : A) (rows : List (K×A)) :
    markedTowerSourceMemoFind wanted (markedTowerSourceMemoStore key value rows)=markedTowerSourceMemoFind wanted rows := by
  unfold markedTowerSourceMemoStore
  rw [markedTowerSourceMemoFind,ite_eq_right (Ne.symm different)]
  exact marked_tower_stat_cohort_ENTIRE_filter_other_find key wanted different rows

/-- A population query retains EVERY existing literal population-cache
answer. A miss cannot overwrite the queried old key because that key was
already found; all intermediate category stages retain the whole cache. -/
theorem marked_tower_stat_cohort_ENTIRE_population_preserves_find
    (key wanted : MarkedTowerStatPopulationMemoKey) (cache : MarkedTowerStatHelperContext)
    (table : MarkedTowerStatPopulationTable) (stored : markedTowerSourceMemoFind wanted cache.populations.rows=some table) :
    markedTowerSourceMemoFind wanted (markedTowerStatPopulationCached key cache).2.populations.rows=some table := by
  unfold markedTowerStatPopulationCached
  cases found : markedTowerSourceMemoFind key cache.populations.rows with
  | some value => exact stored
  | none =>
    have different : wanted≠key := by
      intro same
      subst wanted
      rw [found] at stored
      cases stored
    dsimp only
    rw [marked_tower_stat_cohort_ENTIRE_store_other_find _ _ different,
      marked_tower_stat_cached_ENTIRE_population_loop_population_retained]
    exact stored

/-- BOTH actual keys are present after the sequential call, including
when the previous and old FULL tuple keys coincide. -/
theorem marked_tower_stat_cohort_ENTIRE_both_cached_stored
    (mass : Int) (previousSums oldSums : Fin 4 → Int) (previousKey oldKey : MarkedTowerStatPopulationMemoKey)
    (cache : MarkedTowerStatHelperContext) :
    let run := markedTowerStatBothCached mass previousSums oldSums previousKey oldKey cache
    markedTowerSourceMemoFind previousKey run.2.populations.rows=some (markedTowerStatPopulationMemoAnswer previousKey) ∧
    markedTowerSourceMemoFind oldKey run.2.populations.rows=some (markedTowerStatPopulationMemoAnswer oldKey) := by
  have previous := marked_tower_stat_cached_ENTIRE_population_returned_stored previousKey cache
  dsimp only at previous
  rw [marked_tower_stat_cached_ENTIRE_population_value] at previous
  have held := marked_tower_stat_cohort_ENTIRE_population_preserves_find oldKey previousKey _ _ previous
  have old := marked_tower_stat_cached_ENTIRE_population_returned_stored oldKey (markedTowerStatPopulationCached previousKey cache).2
  dsimp only at old
  rw [marked_tower_stat_cached_ENTIRE_population_value] at old
  exact ⟨held,old⟩

theorem marked_tower_stat_cohort_ENTIRE_both_cached_repeat
    (mass : Int) (previousSums oldSums : Fin 4 → Int) (previousKey oldKey : MarkedTowerStatPopulationMemoKey)
    (cache : MarkedTowerStatHelperContext) :
    let run := markedTowerStatBothCached mass previousSums oldSums previousKey oldKey cache
    markedTowerStatBothCached mass previousSums oldSums previousKey oldKey run.2=run := by
  let run := markedTowerStatBothCached mass previousSums oldSums previousKey oldKey cache
  have stored := marked_tower_stat_cohort_ENTIRE_both_cached_stored mass previousSums oldSums previousKey oldKey cache
  have previousHit := marked_tower_stat_cached_ENTIRE_population_hit previousKey run.2 _ stored.1
  have oldHit := marked_tower_stat_cached_ENTIRE_population_hit oldKey run.2 _ stored.2
  change markedTowerStatBothCached mass previousSums oldSums previousKey oldKey run.2=run
  calc
    _ = (markedTowerStatBothRows mass previousSums oldSums (markedTowerStatPopulationMemoAnswer previousKey)
        (markedTowerStatPopulationMemoAnswer oldKey),run.2) := by
      unfold markedTowerStatBothCached
      rw [previousHit]
      dsimp only
      rw [oldHit]
    _ = _ := Prod.ext (marked_tower_stat_cohort_ENTIRE_both_cached_value mass previousSums oldSums previousKey oldKey cache).symm rfl


theorem marked_tower_stat_cohort_ENTIRE_apply_multiple
    (coefficient : Int) (sums : Fin 4 → Int) (matrix : MarkedTowerStatMatrix) (output : Fin 4) :
    markedTowerStatPopulationApply (fun i => coefficient*sums i) matrix output=
      coefficient*markedTowerStatPopulationApply sums matrix output := by
  unfold markedTowerStatPopulationApply
  simp only [Int.mul_assoc,sum_map_mul_left_integer]

theorem marked_tower_stat_cohort_ENTIRE_applied_table_multiple
    (coefficient : Int) (sums : Fin 4 → Int) (table : MarkedTowerStatPopulationTable)
    (output : Fin 4) (observe : MarkedTowerStatCategoryKey → Int) :
    weightedTableObservation (markedTowerStatPopulationAppliedTable (fun i => coefficient*sums i) output table) observe=
      coefficient*weightedTableObservation (markedTowerStatPopulationAppliedTable sums output table) observe := by
  simp only [markedTowerStatPopulationAppliedTable,weightedTableObservation,List.map_map,Function.comp_def,
    marked_tower_stat_cohort_ENTIRE_apply_multiple,Int.mul_assoc,sum_map_mul_left_integer]

/-- Arbitrary signed source branch weights scale the ACTUAL individual
cohort powers, preserving the same cache history and physical graph rows. -/
theorem marked_tower_stat_cohort_ENTIRE_actual_cached_scaled_powers
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (active : cohort≠.unplaced)
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value)
    (coefficient : Int) (cache : MarkedTowerStatHelperContext) (output : Fin 4) (observe : MarkedTowerStatCategoryKey → Int) :
    ((layerRefinedProductionActualCohortRowsListing cones frees plan selected.val regimes cohort).elements.map (fun rows =>
      (coefficient*markedTowerStatActualCohortPowers cones frees plan selected regimes cohort value rows output)*
        observe (markedTowerStatActualCohortKey cones frees plan selected regimes cohort value rows))).sum=
      weightedTableObservation (markedTowerStatPopulationAppliedTable
        (fun i => coefficient*markedTowerStatActualCohortInputPowers frees plan cohort value i) output
        (markedTowerStatPopulationCached (markedTowerStatActualCohortQuery cones frees plan selected regimes cohort value) cache).1) observe := by
  rw [marked_tower_stat_cohort_ENTIRE_applied_table_multiple,←marked_tower_stat_cohort_ENTIRE_actual_cached_powers
    cones frees plan selected regimes cohort active value returns cache output observe]
  simp only [Int.mul_assoc,sum_map_mul_left_integer]

noncomputable def markedTowerStatActualBothRowsListing
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime) :=
  productListing
    (layerRefinedProductionActualCohortRowsListing cones frees plan selected.val regimes .previous)
    (layerRefinedProductionActualCohortRowsListing cones frees plan selected.val regimes .older)

noncomputable def markedTowerStatActualBothCached
    {C F : Type} (mass : Int) (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (value : LayerTrackedValues F) (cache : MarkedTowerStatHelperContext) :=
  markedTowerStatBothCached mass
    (fun i => mass*markedTowerStatActualCohortInputPowers frees plan .previous value i)
    (fun i => mass*markedTowerStatActualCohortInputPowers frees plan .older value i)
    (markedTowerStatActualCohortQuery cones frees plan selected regimes .previous value)
    (markedTowerStatActualCohortQuery cones frees plan selected regimes .older value) cache

/-- ENTIRE actual original previous/old physical row-pair stock, with
all joint output populations and added return shots, counts under the
literal sequential two-cache-call source mass product at ANY signed weight. -/
theorem marked_tower_stat_cohort_ENTIRE_actual_both_cached_mass
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value)
    (mass : Int) (cache : MarkedTowerStatHelperContext) (observe : MarkedTowerStatCategoryKey → Int) :
    ((markedTowerStatActualBothRowsListing cones frees plan selected regimes).elements.map (fun rows =>
      mass*observe (markedTowerStatKeyAdd
        (markedTowerStatActualCohortKey cones frees plan selected regimes .previous value rows.1)
        (markedTowerStatActualCohortKey cones frees plan selected regimes .older value rows.2)))).sum=
      weightedTableObservation (markedTowerStatCategoryComponent none
        (markedTowerStatActualBothCached mass cones frees plan selected regimes value cache).1) observe := by
  let previous := markedTowerStatPopulationCached (markedTowerStatActualCohortQuery cones frees plan selected regimes .previous value) cache
  let old := markedTowerStatPopulationCached (markedTowerStatActualCohortQuery cones frees plan selected regimes .older value) previous.2
  have product := marked_tower_stat_cohort_ENTIRE_product_kernels
    (layerRefinedProductionActualCohortRowsListing cones frees plan selected.val regimes .previous)
    (layerRefinedProductionActualCohortRowsListing cones frees plan selected.val regimes .older)
    (markedTowerStatActualCohortKey cones frees plan selected regimes .previous value)
    (markedTowerStatActualCohortKey cones frees plan selected regimes .older value)
    (fun _ => 1) (fun _ => 1) (markedTowerStatPopulationComponent none previous.1) (markedTowerStatPopulationComponent none old.1)
    (fun consume => by simpa only [Int.one_mul] using (marked_tower_stat_cohort_ENTIRE_actual_cached_mass
      cones frees plan selected regimes .previous (by decide) value returns cache consume))
    (fun consume => by simpa only [Int.one_mul] using (marked_tower_stat_cohort_ENTIRE_actual_cached_mass
      cones frees plan selected regimes .older (by decide) value returns previous.2 consume)) observe
  simp only [Int.one_mul] at product
  rw [sum_map_mul_left_integer]
  dsimp only [markedTowerStatActualBothCached,markedTowerStatBothCached]
  rw [marked_tower_stat_cohort_ENTIRE_both_rows_mass]
  exact congrArg (fun value : Int => mass*value) product

/-- ALL4 updated physical previous/old powers use the actual source
merged-sum formula, with BOTH independent populations and sequential full
cache state. Individual graph degrees survive every signed source branch. -/
theorem marked_tower_stat_cohort_ENTIRE_actual_both_cached_powers
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value)
    (mass : Int) (cache : MarkedTowerStatHelperContext) (output : Fin 4) (observe : MarkedTowerStatCategoryKey → Int) :
    ((markedTowerStatActualBothRowsListing cones frees plan selected regimes).elements.map (fun rows =>
      (mass*(markedTowerStatActualCohortPowers cones frees plan selected regimes .previous value rows.1 output+
        markedTowerStatActualCohortPowers cones frees plan selected regimes .older value rows.2 output))*
          observe (markedTowerStatKeyAdd
            (markedTowerStatActualCohortKey cones frees plan selected regimes .previous value rows.1)
            (markedTowerStatActualCohortKey cones frees plan selected regimes .older value rows.2)))).sum=
      weightedTableObservation (markedTowerStatCategoryComponent (some output)
        (markedTowerStatActualBothCached mass cones frees plan selected regimes value cache).1) observe := by
  let previous := markedTowerStatPopulationCached (markedTowerStatActualCohortQuery cones frees plan selected regimes .previous value) cache
  let old := markedTowerStatPopulationCached (markedTowerStatActualCohortQuery cones frees plan selected regimes .older value) previous.2
  let previousRows := layerRefinedProductionActualCohortRowsListing cones frees plan selected.val regimes .previous
  let oldRows := layerRefinedProductionActualCohortRowsListing cones frees plan selected.val regimes .older
  let previousKey := markedTowerStatActualCohortKey cones frees plan selected regimes .previous value
  let oldKey := markedTowerStatActualCohortKey cones frees plan selected regimes .older value
  let previousPower := fun rows => mass*markedTowerStatActualCohortPowers cones frees plan selected regimes .previous value rows output
  let oldPower := fun rows => mass*markedTowerStatActualCohortPowers cones frees plan selected regimes .older value rows output
  let previousSums := fun i => mass*markedTowerStatActualCohortInputPowers frees plan .previous value i
  let oldSums := fun i => mass*markedTowerStatActualCohortInputPowers frees plan .older value i
  have first := marked_tower_stat_cohort_ENTIRE_product_kernels previousRows oldRows previousKey oldKey previousPower (fun _ => 1)
    (markedTowerStatPopulationAppliedTable previousSums output previous.1) (markedTowerStatPopulationComponent none old.1)
    (fun consume => marked_tower_stat_cohort_ENTIRE_actual_cached_scaled_powers cones frees plan selected regimes .previous
      (by decide) value returns mass cache output consume)
    (fun consume => by simpa only [Int.one_mul] using (marked_tower_stat_cohort_ENTIRE_actual_cached_mass
      cones frees plan selected regimes .older (by decide) value returns previous.2 consume)) observe
  have second := marked_tower_stat_cohort_ENTIRE_product_kernels previousRows oldRows previousKey oldKey (fun _ => 1) oldPower
    (markedTowerStatPopulationComponent none previous.1) (markedTowerStatPopulationAppliedTable oldSums output old.1)
    (fun consume => by simpa only [Int.one_mul] using (marked_tower_stat_cohort_ENTIRE_actual_cached_mass
      cones frees plan selected regimes .previous (by decide) value returns cache consume))
    (fun consume => marked_tower_stat_cohort_ENTIRE_actual_cached_scaled_powers cones frees plan selected regimes .older
      (by decide) value returns mass previous.2 output consume) observe
  dsimp only [markedTowerStatActualBothCached,markedTowerStatBothCached]
  rw [marked_tower_stat_cohort_ENTIRE_both_rows_powers]
  rw [←first,←second,←sum_map_add_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows _
  dsimp only [previousPower,oldPower,previousKey,oldKey]
  rw [Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul]


/-- Genuine cold execution of the ORIGINAL selected-regime previous/old
physical product has its complete joint mass, ALL4 weighted updated powers,
whole shared-global frame and exact repeated sequential-call state. -/
theorem marked_tower_stat_cohort_ENTIRE_actual_both_cold_statistics
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value)
    (mass : Int) (observe : MarkedTowerStatCategoryKey → Int) :
    let run := markedTowerStatActualBothCached mass cones frees plan selected regimes value markedTowerStatHelperAllCold
    ((markedTowerStatActualBothRowsListing cones frees plan selected regimes).elements.map (fun rows =>
      mass*observe (markedTowerStatKeyAdd
        (markedTowerStatActualCohortKey cones frees plan selected regimes .previous value rows.1)
        (markedTowerStatActualCohortKey cones frees plan selected regimes .older value rows.2)))).sum=
      weightedTableObservation (markedTowerStatCategoryComponent none run.1) observe ∧
    (∀ output,((markedTowerStatActualBothRowsListing cones frees plan selected regimes).elements.map (fun rows =>
      (mass*(markedTowerStatActualCohortPowers cones frees plan selected regimes .previous value rows.1 output+
        markedTowerStatActualCohortPowers cones frees plan selected regimes .older value rows.2 output))*
          observe (markedTowerStatKeyAdd
            (markedTowerStatActualCohortKey cones frees plan selected regimes .previous value rows.1)
            (markedTowerStatActualCohortKey cones frees plan selected regimes .older value rows.2)))).sum=
      weightedTableObservation (markedTowerStatCategoryComponent (some output) run.1) observe) ∧
    MarkedTowerStatHelperGlobalsRetained markedTowerStatHelperAllCold run.2 ∧
    markedTowerStatActualBothCached mass cones frees plan selected regimes value run.2=run :=
  ⟨marked_tower_stat_cohort_ENTIRE_actual_both_cached_mass cones frees plan selected regimes value returns mass markedTowerStatHelperAllCold observe,
    (fun output => marked_tower_stat_cohort_ENTIRE_actual_both_cached_powers cones frees plan selected regimes value returns mass markedTowerStatHelperAllCold output observe),
    marked_tower_stat_cohort_ENTIRE_both_cached_globals _ _ _ _ _ _,
    marked_tower_stat_cohort_ENTIRE_both_cached_repeat _ _ _ _ _ _⟩

end ReducibleFlow.Formal

-- FR642: original raw successor statistics and literal ordered StateAdd branch.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The successor older physical stock is EXACTLY the disjoint old
previous/older stock, at every actual selection and arbitrary weight. -/
theorem marked_tower_stat_successor_ENTIRE_older_sum_nat
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (weight : F → Nat) :
    ((layerRefinedProductionCohortSourceListing frees (layerSelectionSuccessor plan selected) .older).elements.map
      (fun source => weight source.val)).sum=
      ((layerRefinedProductionCohortSourceListing frees plan .previous).elements.map (fun source => weight source.val)).sum+
      ((layerRefinedProductionCohortSourceListing frees plan .older).elements.map (fun source => weight source.val)).sum := by
  unfold layerRefinedProductionCohortSourceListing
  rw [weighted_subtype_sum,weighted_subtype_sum,weighted_subtype_sum,←sum_map_add_weights]
  apply congrArg List.sum
  apply List.map_congr_left
  intro source _
  have actual := (layer_refined_production_next_older_source plan selected source).trans
    (layer_refined_production_placed_cohort_split plan source)
  by_cases previous : LayerRefinedProductionCohortSource plan .previous source
  · have older : ¬LayerRefinedProductionCohortSource plan .older source :=
      fun old => layer_refined_production_cohort_sources_disjoint plan source old previous
    simp only [ite_eq_left (actual.mpr (Or.inl previous)),ite_eq_left previous,ite_eq_right older,Nat.add_zero]
  · by_cases older : LayerRefinedProductionCohortSource plan .older source
    · simp only [ite_eq_left (actual.mpr (Or.inr older)),ite_eq_right previous,ite_eq_left older,Nat.zero_add]
    · have absent := fun member => (actual.mp member).elim previous older
      simp only [ite_eq_right absent,ite_eq_right previous,ite_eq_right older,Nat.zero_add]

theorem marked_tower_stat_successor_ENTIRE_older_sum_int
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (weight : F → Int) :
    ((layerRefinedProductionCohortSourceListing frees (layerSelectionSuccessor plan selected) .older).elements.map
      (fun source => weight source.val)).sum=
      ((layerRefinedProductionCohortSourceListing frees plan .previous).elements.map (fun source => weight source.val)).sum+
      ((layerRefinedProductionCohortSourceListing frees plan .older).elements.map (fun source => weight source.val)).sum := by
  unfold layerRefinedProductionCohortSourceListing
  rw [weighted_subtype_sum_integer,weighted_subtype_sum_integer,weighted_subtype_sum_integer,←sum_map_add_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro source _
  have actual := (layer_refined_production_next_older_source plan selected source).trans
    (layer_refined_production_placed_cohort_split plan source)
  by_cases previous : LayerRefinedProductionCohortSource plan .previous source
  · have older : ¬LayerRefinedProductionCohortSource plan .older source :=
      fun old => layer_refined_production_cohort_sources_disjoint plan source old previous
    simp only [ite_eq_left (actual.mpr (Or.inl previous)),ite_eq_left previous,ite_eq_right older,Int.add_zero]
  · by_cases older : LayerRefinedProductionCohortSource plan .older source
    · simp only [ite_eq_left (actual.mpr (Or.inr older)),ite_eq_right previous,ite_eq_left older,Int.zero_add]
    · have absent := fun member => (actual.mp member).elim previous older
      simp only [ite_eq_right absent,ite_eq_right previous,ite_eq_right older,Int.zero_add]

noncomputable def markedTowerStatCohortCounts {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (cohort : LayerPlacementCohort) (output : Fin 4) : Nat :=
  selectionSize (layerRefinedProductionCohortSourceListing frees plan cohort).elements
    (fun source => markedTowerStatInputCategory (layerRefinedProductionTrackedSourceTag value source.val)=output)

/-- Physical input words derive their literal four coordinates from
the same original cohort, not a separately supplied numeric population. -/
theorem marked_tower_stat_successor_ENTIRE_cohort_count_coordinates
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (cohort : LayerPlacementCohort) :
    markedTowerStatPhysicalInputCounts (layerRefinedProductionCohortSourceListing frees plan cohort)
      (fun source => layerRefinedProductionTrackedSourceTag value source.val)=markedTowerStatCohortCounts frees plan value cohort := by
  funext output
  exact selection_size_listing _ _

theorem marked_tower_stat_successor_ENTIRE_cohort_power_coordinates
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (cohort : LayerPlacementCohort) (output : Fin 4) :
    markedTowerStatActualCohortInputPowers frees plan cohort value output=
      ((layerRefinedProductionCohortSourceListing frees plan cohort).elements.map (fun source =>
        (3 : Int)^value.degree source.val*
          (if markedTowerStatInputCategory (layerRefinedProductionTrackedSourceTag value source.val)=output then 1 else 0))).sum := by
  unfold markedTowerStatActualCohortInputPowers markedTowerStatPhysicalInputPowers
  have filtered := weighted_subtype_sum_integer (layerRefinedProductionCohortSourceListing frees plan cohort)
    (fun source => markedTowerStatInputCategory (layerRefinedProductionTrackedSourceTag value source.val)=output)
    (fun source => (3 : Int)^value.degree source.val)
  refine filtered.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro source _
  by_cases same : markedTowerStatInputCategory (layerRefinedProductionTrackedSourceTag value source.val)=output <;>
    simp only [same,ite_true,ite_false,Int.mul_one,Int.mul_zero]

/-- New previous sources are the actually selected physical frees and
all have actual degree/shot zero. Empty selections are included. -/
theorem marked_tower_stat_successor_ENTIRE_fresh_counts
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (zero : LayerRefinedProductionPreviousZero plan value) (output : Fin 4) :
    markedTowerStatCohortCounts frees plan value .previous output=
      if output=0 then (layerRefinedProductionCohortSourceListing frees plan .previous).elements.length else 0 := by
  unfold markedTowerStatCohortCounts
  have tags : ∀ source : {f // LayerRefinedProductionCohortSource plan .previous f},
      markedTowerStatInputCategory (layerRefinedProductionTrackedSourceTag value source.val)=0 := by
    intro source
    rw [layer_refined_production_previous_tag_zero plan value zero source.val source.property.2]
    rfl
  by_cases same : output=0
  · simp [tags,same,selectionSize]
  · have absent : (0 : Fin 4)≠output := Ne.symm same
    simp [tags,absent,same,selectionSize]

theorem marked_tower_stat_successor_ENTIRE_fresh_powers
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (zero : LayerRefinedProductionPreviousZero plan value) (output : Fin 4) :
    markedTowerStatActualCohortInputPowers frees plan .previous value output=
      if output=0 then ((layerRefinedProductionCohortSourceListing frees plan .previous).elements.length : Int) else 0 := by
  rw [marked_tower_stat_successor_ENTIRE_cohort_power_coordinates]
  have degrees : ∀ source : {f // LayerRefinedProductionCohortSource plan .previous f},value.degree source.val=0 :=
    fun source => (zero source.val source.property.2).1
  have tags : ∀ source : {f // LayerRefinedProductionCohortSource plan .previous f},
      markedTowerStatInputCategory (layerRefinedProductionTrackedSourceTag value source.val)=0 := by
    intro source
    rw [layer_refined_production_previous_tag_zero plan value zero source.val source.property.2]
    rfl
  by_cases same : output=0
  · simp only [degrees,tags,same,ite_true,Int.pow_zero,Int.one_mul]
    change ((_ : List {f // LayerRefinedProductionCohortSource plan .previous f}).map (fun _ => ((1 : Nat) : Int))).sum=_
    rw [sum_map_nat_cast,marked_tower_stat_physical_ENTIRE_sum_ones]
  · have absent : (0 : Fin 4)≠output := Ne.symm same
    simp only [degrees,tags,ite_eq_right absent,ite_eq_right same,Int.pow_zero,Int.one_mul,sum_map_zero_integer]

/-- Fresh ALL4 coordinates are DERIVED for the raw successor graph,
using the original idle-source invariant and actual source selections. -/
theorem marked_tower_stat_successor_ENTIRE_raw_fresh_statistics
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) (output : Fin 4) :
    let next := layerSelectionSuccessor plan selected
    let after := layerRawTrackedNext cones frees plan selected (layerCurrentRowsConfiguration plan selected regimes enabled rows) value
    let fresh := selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source)
    markedTowerStatCohortCounts frees next after .previous output=(if output=0 then fresh else 0) ∧
    markedTowerStatActualCohortInputPowers frees next .previous after output=(if output=0 then (fresh : Int) else 0) := by
  dsimp only
  rw [layer_current_degree_values_raw]
  have zero := layer_refined_production_raw_child_previous_zero cones frees plan selected regimes value idle rows
  have counts := marked_tower_stat_successor_ENTIRE_fresh_counts frees (layerSelectionSuccessor plan selected) _ zero output
  have powers := marked_tower_stat_successor_ENTIRE_fresh_powers frees (layerSelectionSuccessor plan selected) _ zero output
  rw [layer_refined_production_selection_previous_count] at counts powers
  exact ⟨counts,powers⟩


theorem marked_tower_stat_successor_ENTIRE_older_selection
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (chosen : F → Prop) :
    selectionSize (layerRefinedProductionCohortSourceListing frees (layerSelectionSuccessor plan selected) .older).elements
      (fun source => chosen source.val)=
      selectionSize (layerRefinedProductionCohortSourceListing frees plan .previous).elements (fun source => chosen source.val)+
      selectionSize (layerRefinedProductionCohortSourceListing frees plan .older).elements (fun source => chosen source.val) := by
  have split := marked_tower_stat_successor_ENTIRE_older_sum_nat frees plan selected (fun source => if chosen source then 1 else 0)
  simpa only [bipartite_selection_degree_sum] using split

noncomputable def markedTowerStatActualFullRowOutput
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (value : LayerTrackedValues F) (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) : MarkedTowerStatCategoryKey :=
  markedTowerStatKeyAdd
    (markedTowerStatActualCohortKey cones frees plan selected regimes .previous value (fun source => rows source.val))
    (markedTowerStatActualCohortKey cones frees plan selected regimes .older value (fun source => rows source.val))

/-- The actual source output counts are the raw SUCCESSOR older
physical populations, preserving every original graph label and shot. -/
theorem marked_tower_stat_successor_ENTIRE_raw_older_counts
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) (output : Fin 4) :
    markedTowerStatCohortCounts frees (layerSelectionSuccessor plan selected)
      (layerRawTrackedNext cones frees plan selected (layerCurrentRowsConfiguration plan selected regimes enabled rows) value) .older output=
      (markedTowerStatActualFullRowOutput cones frees plan selected regimes value rows).1[output.val]?.getD 0 := by
  rw [layer_current_degree_values_raw]
  unfold markedTowerStatActualFullRowOutput
  rw [marked_tower_stat_whole_physical_ENTIRE_key_add_coordinates]
  have first := marked_tower_stat_whole_physical_ENTIRE_key_coordinates
    (layerRefinedProductionCohortSourceListing frees plan .previous)
    (fun source => (markedTowerStatInputCategory (markedTowerStatActualCohortUpdatedTag cones frees plan selected regimes .previous value
      (fun source => rows source.val) source),(layerCurrentDegreeTag cones frees plan selected.val regimes source.val (rows source.val)).2)) output
  have second := marked_tower_stat_whole_physical_ENTIRE_key_coordinates
    (layerRefinedProductionCohortSourceListing frees plan .older)
    (fun source => (markedTowerStatInputCategory (markedTowerStatActualCohortUpdatedTag cones frees plan selected regimes .older value
      (fun source => rows source.val) source),(layerCurrentDegreeTag cones frees plan selected.val regimes source.val (rows source.val)).2)) output
  change _=(markedTowerStatPhysicalAssignmentKey _ _).1[output.val]?.getD 0+(markedTowerStatPhysicalAssignmentKey _ _).1[output.val]?.getD 0
  rw [first,second]
  exact marked_tower_stat_successor_ENTIRE_older_selection frees plan selected
    (fun source => markedTowerStatInputCategory (layerRefinedProductionTrackedSourceTag
      (layerRefinedProductionSourceRowsValues cones frees plan selected regimes value rows) source)=output)

/-- The actual source merged powers are ALL4 raw successor older
physical power sums, retaining each original nonreturn degree. -/
theorem marked_tower_stat_successor_ENTIRE_raw_older_powers
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) (output : Fin 4) :
    markedTowerStatActualCohortInputPowers frees (layerSelectionSuccessor plan selected) .older
      (layerRawTrackedNext cones frees plan selected (layerCurrentRowsConfiguration plan selected regimes enabled rows) value) output=
      markedTowerStatActualCohortPowers cones frees plan selected regimes .previous value (fun source => rows source.val) output+
      markedTowerStatActualCohortPowers cones frees plan selected regimes .older value (fun source => rows source.val) output := by
  rw [layer_current_degree_values_raw,marked_tower_stat_successor_ENTIRE_cohort_power_coordinates]
  exact marked_tower_stat_successor_ENTIRE_older_sum_int frees plan selected
    (fun source => (3 : Int)^(layerRefinedProductionSourceRowsValues cones frees plan selected regimes value rows).degree source*
      (if markedTowerStatInputCategory (layerRefinedProductionTrackedSourceTag
        (layerRefinedProductionSourceRowsValues cones frees plan selected regimes value rows) source)=output then 1 else 0))

theorem marked_tower_stat_successor_ENTIRE_raw_return_indegree
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    layerTrackedReturnIndegree frees
      (layerRawTrackedNext cones frees plan selected (layerCurrentRowsConfiguration plan selected regimes enabled rows) value)=
      layerTrackedReturnIndegree frees value+(markedTowerStatActualFullRowOutput cones frees plan selected regimes value rows).2 := by
  rw [layer_current_degree_values_raw]
  exact layer_refined_production_source_rows_return_indegree cones frees plan selected regimes value rows

abbrev MarkedTowerStatCountWord := Nat×Nat×Nat×Nat
abbrev MarkedTowerStatStateKey := Nat×Nat×MarkedTowerStatCountWord×MarkedTowerStatCountWord×Nat×Nat×Nat×Nat×Nat
abbrev MarkedTowerStatStateValue := Int×(Fin 4 → Int)×(Fin 4 → Int)
abbrev MarkedTowerStatStateSlot := Option (Bool×Fin 4)

def markedTowerStatListFour (word : List Nat) : MarkedTowerStatCountWord :=
  (word[0]?.getD 0,word[1]?.getD 0,word[2]?.getD 0,word[3]?.getD 0)

theorem marked_tower_stat_successor_ENTIRE_list_four_coordinates (counts : Fin 4 → Nat) :
    markedTowerStatListFour (List.ofFn counts)=markedTowerStatFourWrite counts := rfl

/-- Literal full9-field native statistical key derived from the actual
physical graph prefix. Accumulated d/rin/rd remain explicit coordinates. -/
noncomputable def markedTowerStatPhysicalStateKey
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) :
    MarkedTowerStatStateKey :=
  ((markedTowerRefinedSourceDPMaskCode cones.elements (fun c => decide (layerPlacementCohort plan (.inl c)=.previous))).val,
   (markedTowerRefinedSourceDPMaskCode cones.elements (fun c => decide (layerPlacementCohort plan (.inl c)=.older))).val,
   markedTowerStatFourWrite (markedTowerStatCohortCounts frees plan value .previous),
   markedTowerStatFourWrite (markedTowerStatCohortCounts frees plan value .older),
   (layerRefinedProductionCohortSourceListing frees plan .unplaced).elements.length,
   layerRefinedProductionLiteralReturnStatus plan,value.direct,layerTrackedReturnIndegree frees value,value.returnDirect)

noncomputable def markedTowerStatPhysicalStateValue
    {C F : Type} (mass : Int) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) : MarkedTowerStatStateValue :=
  (mass,(fun output => mass*markedTowerStatActualCohortInputPowers frees plan .previous value output),
    (fun output => mass*markedTowerStatActualCohortInputPowers frees plan .older value output))

/-- The complete native successor key emitted from the SAME original
physical selected-regime branch and actual merged output population.
Every counter coordinate and independent population is retained. -/
noncomputable def markedTowerStatActualStateEmit
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (value : LayerTrackedValues F) (key : MarkedTowerStatCategoryKey) : MarkedTowerStatStateKey :=
  let next := layerSelectionSuccessor plan selected
  let fresh := selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source)
  ((markedTowerRefinedSourceDPMaskCode cones.elements (fun c => decide (layerPlacementCohort next (.inl c)=.previous))).val,
   (markedTowerRefinedSourceDPMaskCode cones.elements (fun c => decide (layerPlacementCohort next (.inl c)=.older))).val,
   (fresh,0,0,0),markedTowerStatListFour key.1,
   (layerRefinedProductionCohortSourceListing frees next .unplaced).elements.length,
   layerRefinedProductionLiteralReturnStatus next,
   value.direct+selectionSize (layerNextTargetListing cones frees selected.val).elements
     (fun target => layerRegimeDirectBit (regimes target)=true),
   layerTrackedReturnIndegree frees value+key.2,
   value.returnDirect+layerNextReturnRowCount cones frees plan selected (fun target => layerRegimeDirectBit (regimes target)=true))

/-- Complete nine-value successor payload: mass, ALL4 new-previous
powers and ALL4 merged older powers, BEFORE signed state addition. -/
noncomputable def markedTowerStatPayload (fresh : Nat) (value : MarkedTowerStatCategoryValue) : MarkedTowerStatStateValue :=
  (value.1,(fun output => if output=0 then value.1*(fresh : Int) else 0),value.2)

def markedTowerStatStateComponent (slot : MarkedTowerStatStateSlot) (value : MarkedTowerStatStateValue) : Int :=
  match slot with | none => value.1 | some pair => if pair.1 then value.2.1 pair.2 else value.2.2 pair.2


/-- All NINE literal key coordinates equal the actual raw successor
physical graph state, with no desired-population grammar hypothesis. -/
theorem marked_tower_stat_successor_ENTIRE_raw_state_key
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    markedTowerStatPhysicalStateKey cones frees (layerSelectionSuccessor plan selected)
      (layerRawTrackedNext cones frees plan selected (layerCurrentRowsConfiguration plan selected regimes enabled rows) value)=
      markedTowerStatActualStateEmit cones frees plan selected regimes value
        (markedTowerStatActualFullRowOutput cones frees plan selected regimes value rows) := by
  let next := layerSelectionSuccessor plan selected
  let after := layerRawTrackedNext cones frees plan selected (layerCurrentRowsConfiguration plan selected regimes enabled rows) value
  let fresh := selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source)
  have previousCounts : markedTowerStatCohortCounts frees next after .previous=(fun output => if output=0 then fresh else 0) := by
    funext output
    exact (marked_tower_stat_successor_ENTIRE_raw_fresh_statistics cones frees plan selected regimes enabled value idle rows output).1
  have previousWord : markedTowerStatFourWrite (markedTowerStatCohortCounts frees next after .previous)=(fresh,0,0,0) := by
    rw [previousCounts]
    rfl
  have olderWord : markedTowerStatFourWrite (markedTowerStatCohortCounts frees next after .older)=
      markedTowerStatListFour (markedTowerStatActualFullRowOutput cones frees plan selected regimes value rows).1 := by
    unfold markedTowerStatFourWrite markedTowerStatListFour
    rw [marked_tower_stat_successor_ENTIRE_raw_older_counts cones frees plan selected regimes enabled value rows 0,
      marked_tower_stat_successor_ENTIRE_raw_older_counts cones frees plan selected regimes enabled value rows 1,
      marked_tower_stat_successor_ENTIRE_raw_older_counts cones frees plan selected regimes enabled value rows 2,
      marked_tower_stat_successor_ENTIRE_raw_older_counts cones frees plan selected regimes enabled value rows 3]
    rfl
  have direct : after.direct=value.direct+selectionSize (layerNextTargetListing cones frees selected.val).elements
      (fun target => layerRegimeDirectBit (regimes target)=true) := by
    dsimp only [after]
    rw [layer_current_degree_values_raw]
    rfl
  have returnDirect : after.returnDirect=value.returnDirect+layerNextReturnRowCount cones frees plan selected
      (fun target => layerRegimeDirectBit (regimes target)=true) := by
    dsimp only [after]
    rw [layer_current_degree_values_raw]
    rfl
  dsimp only [markedTowerStatPhysicalStateKey,markedTowerStatActualStateEmit]
  rw [previousWord,olderWord,direct,returnDirect,
    marked_tower_stat_successor_ENTIRE_raw_return_indegree cones frees plan selected regimes enabled value rows]

/-- Complete physical successor mass, fresh ALL4 powers and old ALL4
powers agree with the source nine-value payload on EACH original row. -/
theorem marked_tower_stat_successor_ENTIRE_raw_state_value
    {C F : Type} (mass : Int) (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    markedTowerStatPhysicalStateValue mass frees (layerSelectionSuccessor plan selected)
      (layerRawTrackedNext cones frees plan selected (layerCurrentRowsConfiguration plan selected regimes enabled rows) value)=
      markedTowerStatPayload (selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source))
        (mass,fun output => mass*(markedTowerStatActualCohortPowers cones frees plan selected regimes .previous value
          (fun source => rows source.val) output+markedTowerStatActualCohortPowers cones frees plan selected regimes .older value
          (fun source => rows source.val) output)) := by
  unfold markedTowerStatPhysicalStateValue markedTowerStatPayload
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext output
    dsimp only [Prod.fst,Prod.snd]
    rw [(marked_tower_stat_successor_ENTIRE_raw_fresh_statistics cones frees plan selected regimes enabled value idle rows output).2]
    by_cases same : output=0 <;> simp only [same,ite_true,ite_false,Int.mul_zero]
  · funext output
    dsimp only [Prod.fst,Prod.snd]
    rw [marked_tower_stat_successor_ENTIRE_raw_older_powers cones frees plan selected regimes enabled value rows output]

def markedTowerStatStateZero : MarkedTowerStatStateValue := (0,fun _ => 0,fun _ => 0)

def markedTowerStatStateMerge (scale : Int) (before added : MarkedTowerStatStateValue) : MarkedTowerStatStateValue :=
  (before.1+scale*added.1,(fun output => before.2.1 output+scale*added.2.1 output),
    (fun output => before.2.2 output+scale*added.2.2 output))

/-- Literal truthiness guard on precisely the NINE original integers. -/
def markedTowerStatStateLive (value : MarkedTowerStatStateValue) : Bool :=
  decide (value.1≠0) || (decide (value.2.1 0≠0) || (decide (value.2.1 1≠0) || (decide (value.2.1 2≠0) ||
    (decide (value.2.1 3≠0) || (decide (value.2.2 0≠0) || (decide (value.2.2 1≠0) ||
    (decide (value.2.2 2≠0) || decide (value.2.2 3≠0))))))))

def markedTowerStatStateSlots : List MarkedTowerStatStateSlot :=
  [none,some (true,0),some (true,1),some (true,2),some (true,3),
    some (false,0),some (false,1),some (false,2),some (false,3)]

theorem marked_tower_stat_state_ENTIRE_slots_complete (slot : MarkedTowerStatStateSlot) : slot∈markedTowerStatStateSlots := by
  cases slot with
  | none => exact List.mem_cons_self
  | some pair =>
    rcases pair with ⟨side,output⟩
    have possible : output.val=0 ∨ output.val=1 ∨ output.val=2 ∨ output.val=3 := by have bound := output.isLt;omega
    rcases possible with same | same | same | same
    · have point : output=0 := Fin.ext same;cases side <;> simp [point,markedTowerStatStateSlots]
    · have point : output=1 := Fin.ext same;cases side <;> simp [point,markedTowerStatStateSlots]
    · have point : output=2 := Fin.ext same;cases side <;> simp [point,markedTowerStatStateSlots]
    · have point : output=3 := Fin.ext same;cases side <;> simp [point,markedTowerStatStateSlots]

theorem marked_tower_stat_state_ENTIRE_live_any (value : MarkedTowerStatStateValue) :
    markedTowerStatStateLive value=markedTowerStatStateSlots.any (fun slot => decide (markedTowerStatStateComponent slot value≠0)) := by
  by_cases massZero : value.1=0 <;>
    simp [markedTowerStatStateLive,markedTowerStatStateSlots,markedTowerStatStateComponent,massZero]

theorem marked_tower_stat_state_ENTIRE_dead_component
    (value : MarkedTowerStatStateValue) (dead : ¬markedTowerStatStateLive value=true) (slot : MarkedTowerStatStateSlot) :
    markedTowerStatStateComponent slot value=0 := by
  apply Classical.byContradiction
  intro nonzero
  have live : markedTowerStatStateLive value=true := by
    rw [marked_tower_stat_state_ENTIRE_live_any]
    exact List.any_eq_true.mpr ⟨slot,marked_tower_stat_state_ENTIRE_slots_complete slot,decide_eq_true nonzero⟩
  exact dead live

theorem marked_tower_stat_state_ENTIRE_merge_component
    (scale : Int) (before added : MarkedTowerStatStateValue) (slot : MarkedTowerStatStateSlot) :
    markedTowerStatStateComponent slot (markedTowerStatStateMerge scale before added)=
      markedTowerStatStateComponent slot before+scale*markedTowerStatStateComponent slot added := by
  cases slot with
  | none => rfl
  | some pair => rcases pair with ⟨side,output⟩; cases side <;> rfl

abbrev MarkedTowerStatStateTable := List (MarkedTowerStatStateKey×MarkedTowerStatStateValue)

/-- Actual ordered dictionary write: an existing key keeps its position,
an ALL9-zero value deletes it, and a fresh live key appends at the end. -/
noncomputable def markedTowerStatStateAdd (key : MarkedTowerStatStateKey) (value : MarkedTowerStatStateValue) (scale : Int) :
    MarkedTowerStatStateTable → MarkedTowerStatStateTable
  | [] =>
    let merged := markedTowerStatStateMerge scale markedTowerStatStateZero value
    if markedTowerStatStateLive merged then [(key,merged)] else []
  | entry::rest =>
    if entry.1=key then
      let merged := markedTowerStatStateMerge scale entry.2 value
      if markedTowerStatStateLive merged then (key,merged)::rest else rest
    else entry::markedTowerStatStateAdd key value scale rest

def markedTowerStatStateObservation (slot : MarkedTowerStatStateSlot) (table : MarkedTowerStatStateTable)
    (observe : MarkedTowerStatStateKey → Int) : Int :=
  (table.map (fun entry => markedTowerStatStateComponent slot entry.2*observe entry.1)).sum

/-- ENTIRE signed state write semantics for EVERY component under
any joint observation of ALL9 original key fields. All9-zero deletion
is safe for every power field, even when scalar mass alone cancels. -/
theorem marked_tower_stat_state_ENTIRE_add_observation
    (key : MarkedTowerStatStateKey) (value : MarkedTowerStatStateValue) (scale : Int)
    (table : MarkedTowerStatStateTable) (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot (markedTowerStatStateAdd key value scale table) observe=
      markedTowerStatStateObservation slot table observe+scale*markedTowerStatStateComponent slot value*observe key := by
  induction table with
  | nil =>
    dsimp only [markedTowerStatStateAdd]
    split
    · simp only [markedTowerStatStateObservation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Int.add_zero,Int.zero_add,marked_tower_stat_state_ENTIRE_merge_component]
      have initial : markedTowerStatStateComponent slot markedTowerStatStateZero=0 := by
        cases slot with
        | none => rfl
        | some pair => rcases pair with ⟨side,output⟩; cases side <;> rfl
      rw [initial,Int.zero_add]
    · rename_i dead
      have zero := marked_tower_stat_state_ENTIRE_dead_component _ dead slot
      rw [marked_tower_stat_state_ENTIRE_merge_component] at zero
      have initial : markedTowerStatStateComponent slot markedTowerStatStateZero=0 := by cases slot with
        | none => rfl
        | some pair => rcases pair with ⟨side,output⟩; cases side <;> rfl
      rw [initial,Int.zero_add] at zero
      simp only [markedTowerStatStateObservation,List.map_nil,List.sum_nil,Int.zero_add,zero,Int.zero_mul]
  | cons entry rest ih =>
    by_cases same : entry.1=key
    · simp only [markedTowerStatStateAdd,ite_eq_left same]
      split
      · simp only [markedTowerStatStateObservation,List.map_cons,List.sum_cons,marked_tower_stat_state_ENTIRE_merge_component,Int.add_mul]
        rw [same]
        omega
      · rename_i dead
        have zero := marked_tower_stat_state_ENTIRE_dead_component _ dead slot
        rw [marked_tower_stat_state_ENTIRE_merge_component] at zero
        simp only [markedTowerStatStateObservation,List.map_cons,List.sum_cons]
        rw [same]
        have product := congrArg (fun n : Int => n*observe key) zero
        rw [Int.add_mul,Int.zero_mul] at product
        omega
    · simp only [markedTowerStatStateAdd,ite_eq_right same,markedTowerStatStateObservation,List.map_cons,List.sum_cons]
      change _+markedTowerStatStateObservation slot (markedTowerStatStateAdd key value scale rest) observe=_
      rw [ih]
      change _+(_+_)=(_+_)+_
      exact (Int.add_assoc _ _ _).symm


/-- Execute the source row word in order, applying its signed branch
coefficient AFTER forming each complete fresh/older payload. -/
noncomputable def markedTowerStatStateAddRows (emit : MarkedTowerStatCategoryKey → MarkedTowerStatStateKey)
    (fresh : Nat) (scale : Int) : MarkedTowerStatCategoryTable → MarkedTowerStatStateTable → MarkedTowerStatStateTable
  | [],prior => prior
  | row::rows,prior => markedTowerStatStateAddRows emit fresh scale rows
      (markedTowerStatStateAdd (emit row.1) (markedTowerStatPayload fresh row.2) scale prior)

theorem marked_tower_stat_state_ENTIRE_rows_observation
    (emit : MarkedTowerStatCategoryKey → MarkedTowerStatStateKey) (fresh : Nat) (scale : Int)
    (rows : MarkedTowerStatCategoryTable) (prior : MarkedTowerStatStateTable)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot (markedTowerStatStateAddRows emit fresh scale rows prior) observe=
      markedTowerStatStateObservation slot prior observe+
        scale*(rows.map (fun row => markedTowerStatStateComponent slot (markedTowerStatPayload fresh row.2)*observe (emit row.1))).sum := by
  induction rows generalizing prior with
  | nil => simp only [markedTowerStatStateAddRows,List.map_nil,List.sum_nil,Int.mul_zero,Int.add_zero]
  | cons row rows ih =>
    rw [markedTowerStatStateAddRows,ih,marked_tower_stat_state_ENTIRE_add_observation]
    simp only [List.map_cons,List.sum_cons,Int.mul_add,Int.mul_assoc]
    omega

def markedTowerStatStateSlotInput : MarkedTowerStatStateSlot → Option (Fin 4)
  | none => none
  | some pair => if pair.1 then none else some pair.2

noncomputable def markedTowerStatStateSlotFactor (fresh : Nat) : MarkedTowerStatStateSlot → Int
  | none => 1
  | some pair => if pair.1 then (if pair.2=0 then fresh else 0) else 1

theorem marked_tower_stat_state_ENTIRE_payload_component
    (fresh : Nat) (slot : MarkedTowerStatStateSlot) (value : MarkedTowerStatCategoryValue) :
    markedTowerStatStateComponent slot (markedTowerStatPayload fresh value)=
      markedTowerStatStateSlotFactor fresh slot*markedTowerStatValueComponent (markedTowerStatStateSlotInput slot) value := by
  cases slot with
  | none => exact (Int.one_mul _).symm
  | some pair =>
    rcases pair with ⟨side,output⟩
    cases side
    · exact (Int.one_mul _).symm
    · by_cases zero : output=0
      · simp [markedTowerStatStateComponent,markedTowerStatPayload,markedTowerStatStateSlotFactor,
          markedTowerStatStateSlotInput,markedTowerStatValueComponent,zero,Int.mul_comm]
      · simp [markedTowerStatStateComponent,markedTowerStatPayload,markedTowerStatStateSlotFactor,
          markedTowerStatStateSlotInput,markedTowerStatValueComponent,zero]

/-- ENTIRE actual row-pair census through the real sequential helper
calls for an arbitrary source payload coordinate and complete emitted key. -/
theorem marked_tower_stat_successor_ENTIRE_cached_payload_census
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value)
    (mass : Int) (cache : MarkedTowerStatHelperContext) (fresh : Nat)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatCategoryKey → Int) :
    ((markedTowerStatActualBothRowsListing cones frees plan selected regimes).elements.map (fun rows =>
      markedTowerStatStateComponent slot (markedTowerStatPayload fresh
        (mass,fun output => mass*(markedTowerStatActualCohortPowers cones frees plan selected regimes .previous value rows.1 output+
          markedTowerStatActualCohortPowers cones frees plan selected regimes .older value rows.2 output)))*
      observe (markedTowerStatKeyAdd
        (markedTowerStatActualCohortKey cones frees plan selected regimes .previous value rows.1)
        (markedTowerStatActualCohortKey cones frees plan selected regimes .older value rows.2)))).sum=
    ((markedTowerStatActualBothCached mass cones frees plan selected regimes value cache).1.map (fun row =>
      markedTowerStatStateComponent slot (markedTowerStatPayload fresh row.2)*observe row.1)).sum := by
  have components (index : Option (Fin 4)) :
      ((markedTowerStatActualBothRowsListing cones frees plan selected regimes).elements.map (fun rows =>
        markedTowerStatValueComponent index
          (mass,fun output => mass*(markedTowerStatActualCohortPowers cones frees plan selected regimes .previous value rows.1 output+
            markedTowerStatActualCohortPowers cones frees plan selected regimes .older value rows.2 output))*
        observe (markedTowerStatKeyAdd
          (markedTowerStatActualCohortKey cones frees plan selected regimes .previous value rows.1)
          (markedTowerStatActualCohortKey cones frees plan selected regimes .older value rows.2)))).sum=
      ((markedTowerStatActualBothCached mass cones frees plan selected regimes value cache).1.map
        (fun row => markedTowerStatValueComponent index row.2*observe row.1)).sum := by
    cases index with
    | none => simpa only [markedTowerStatValueComponent,markedTowerStatCategoryComponent,
        weightedTableObservation,List.map_map,Function.comp_def] using
        (marked_tower_stat_cohort_ENTIRE_actual_both_cached_mass cones frees plan selected regimes value returns mass cache observe)
    | some output => simpa only [markedTowerStatValueComponent,markedTowerStatCategoryComponent,
        weightedTableObservation,List.map_map,Function.comp_def] using
        (marked_tower_stat_cohort_ENTIRE_actual_both_cached_powers cones frees plan selected regimes value returns mass cache output observe)
  simp only [marked_tower_stat_state_ENTIRE_payload_component,Int.mul_assoc,sum_map_mul_left_integer]
  exact congrArg (fun n : Int => markedTowerStatStateSlotFactor fresh slot*n) (components (markedTowerStatStateSlotInput slot))

/-- The mathematical branch is the ENTIRE original physical source-row
stock, including the uniquely blocked unplaced and pinned-return rows.
Its raw successor graph snapshots equal the actual cached source payload
word for EVERY component and joint observation of ALL9 key coordinates. -/
theorem marked_tower_stat_successor_ENTIRE_original_raw_cached_census
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (mass : Int) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
      (LayerNextProfiles plan selected.val) regimes).elements.map (fun rows =>
      let after := layerRawTrackedNext cones frees plan selected (layerCurrentRowsConfiguration plan selected regimes enabled rows) value
      markedTowerStatStateComponent slot (markedTowerStatPhysicalStateValue mass frees (layerSelectionSuccessor plan selected) after)*
        observe (markedTowerStatPhysicalStateKey cones frees (layerSelectionSuccessor plan selected) after))).sum=
    ((markedTowerStatActualBothCached mass cones frees plan selected regimes value cache).1.map (fun row =>
      markedTowerStatStateComponent slot (markedTowerStatPayload
        (selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source)) row.2)*
        observe (markedTowerStatActualStateEmit cones frees plan selected regimes value row.1))).sum := by
  calc
    _ = ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
      (LayerNextProfiles plan selected.val) regimes).elements.map (fun rows =>
      markedTowerStatStateComponent slot (markedTowerStatPayload
        (selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source))
        (mass,fun output => mass*(markedTowerStatActualCohortPowers cones frees plan selected regimes .previous value
          (fun source => rows source.val) output+markedTowerStatActualCohortPowers cones frees plan selected regimes .older value
          (fun source => rows source.val) output)))*
        observe (markedTowerStatActualStateEmit cones frees plan selected regimes value
          (markedTowerStatActualFullRowOutput cones frees plan selected regimes value rows)))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro rows _
      dsimp only
      rw [marked_tower_stat_successor_ENTIRE_raw_state_key cones frees plan selected regimes enabled value idle rows,
        marked_tower_stat_successor_ENTIRE_raw_state_value mass cones frees plan selected regimes enabled value idle rows]
    _ = _ := (layer_refined_production_full_source_rows_cohort_sum cones frees plan selected.val regimes
      (fun rows => markedTowerStatStateComponent slot (markedTowerStatPayload
        (selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source))
        (mass,fun output => mass*(markedTowerStatActualCohortPowers cones frees plan selected regimes .previous value rows.1 output+
          markedTowerStatActualCohortPowers cones frees plan selected regimes .older value rows.2 output)))*
        observe (markedTowerStatActualStateEmit cones frees plan selected regimes value (markedTowerStatKeyAdd
          (markedTowerStatActualCohortKey cones frees plan selected regimes .previous value rows.1)
          (markedTowerStatActualCohortKey cones frees plan selected regimes .older value rows.2))))).trans
      (marked_tower_stat_successor_ENTIRE_cached_payload_census cones frees plan selected regimes value returns mass cache
        (selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source)) slot
        (fun key => observe (markedTowerStatActualStateEmit cones frees plan selected regimes value key)))

/-- Run the actual helper/cache word and source StateAdd loop. -/
noncomputable def markedTowerStatActualBranchCached
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (value : LayerTrackedValues F) (mass scale : Int) (cache : MarkedTowerStatHelperContext)
    (prior : MarkedTowerStatStateTable) : MarkedTowerStatStateTable×MarkedTowerStatHelperContext :=
  let run := markedTowerStatActualBothCached mass cones frees plan selected regimes value cache
  (markedTowerStatStateAddRows (markedTowerStatActualStateEmit cones frees plan selected regimes value)
    (selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source)) scale run.1 prior,run.2)

/-- Load-bearing whole original graph-branch to literal cached ordered
StateAdd correspondence. Arbitrary signed incoming mass and branch scale,
ALL9 payload coordinates and unrestricted observations of ALL9 state-key
fields survive the genuine original independent physical source stock. -/
theorem marked_tower_stat_successor_ENTIRE_original_branch_state_add
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (mass scale : Int) (cache : MarkedTowerStatHelperContext)
    (prior : MarkedTowerStatStateTable) (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatActualBranchCached cones frees plan selected regimes value mass scale cache prior).1 observe=
      markedTowerStatStateObservation slot prior observe+
      scale*((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
        (LayerNextProfiles plan selected.val) regimes).elements.map (fun rows =>
        let after := layerRawTrackedNext cones frees plan selected (layerCurrentRowsConfiguration plan selected regimes enabled rows) value
        markedTowerStatStateComponent slot (markedTowerStatPhysicalStateValue mass frees (layerSelectionSuccessor plan selected) after)*
          observe (markedTowerStatPhysicalStateKey cones frees (layerSelectionSuccessor plan selected) after))).sum := by
  dsimp only [markedTowerStatActualBranchCached]
  rw [marked_tower_stat_state_ENTIRE_rows_observation,
    ←marked_tower_stat_successor_ENTIRE_original_raw_cached_census cones frees plan selected regimes enabled value idle returns mass cache slot observe]


/-- The source dictionary invariant from its genuine empty startup:
unique complete keys and no stored ALL9-zero payload. -/
def MarkedTowerStatStateTableValid (table : MarkedTowerStatStateTable) : Prop :=
  (table.map Prod.fst).Nodup ∧ ∀ entry∈table,markedTowerStatStateLive entry.2=true

theorem marked_tower_stat_state_ENTIRE_add_key_origin
    (key : MarkedTowerStatStateKey) (value : MarkedTowerStatStateValue) (scale : Int)
    (table : MarkedTowerStatStateTable) (wanted : MarkedTowerStatStateKey)
    (member : wanted∈(markedTowerStatStateAdd key value scale table).map Prod.fst) :
    wanted=key ∨ wanted∈table.map Prod.fst := by
  induction table with
  | nil =>
    dsimp only [markedTowerStatStateAdd] at member
    split at member
    · exact Or.inl (by simpa using member)
    · simp only [List.map_nil,List.not_mem_nil] at member
  | cons entry rest ih =>
    by_cases same : entry.1=key
    · rw [markedTowerStatStateAdd,ite_eq_left same] at member
      dsimp only at member
      split at member
      · simp only [List.map_cons,List.mem_cons] at member
        rcases member with here | there
        · exact Or.inl here
        · exact Or.inr (List.mem_cons_of_mem _ there)
      · exact Or.inr (List.mem_cons_of_mem _ member)
    · rw [markedTowerStatStateAdd,ite_eq_right same] at member
      simp only [List.map_cons,List.mem_cons] at member
      rcases member with here | there
      · exact Or.inr (List.mem_cons.mpr (Or.inl here))
      · rcases ih there with inserted | old
        · exact Or.inl inserted
        · exact Or.inr (List.mem_cons_of_mem _ old)

theorem marked_tower_stat_state_ENTIRE_add_valid
    (key : MarkedTowerStatStateKey) (value : MarkedTowerStatStateValue) (scale : Int)
    (table : MarkedTowerStatStateTable) (valid : MarkedTowerStatStateTableValid table) :
    MarkedTowerStatStateTableValid (markedTowerStatStateAdd key value scale table) := by
  induction table with
  | nil =>
    dsimp only [markedTowerStatStateAdd]
    split
    · rename_i live
      refine ⟨by simp,?_⟩
      intro item member
      have same := List.mem_singleton.mp member
      subst item
      exact live
    · exact ⟨by simp,fun entry member => False.elim (List.not_mem_nil member)⟩
  | cons entry rest ih =>
    have keys := List.nodup_cons.mp valid.1
    have restValid : MarkedTowerStatStateTableValid rest :=
      ⟨keys.2,fun item member => valid.2 item (List.mem_cons_of_mem _ member)⟩
    by_cases same : entry.1=key
    · rw [markedTowerStatStateAdd,ite_eq_left same]
      dsimp only
      split
      · rename_i live
        refine ⟨List.nodup_cons.mpr ⟨?_,keys.2⟩,?_⟩
        · simpa only [←same] using keys.1
        · intro item member
          rcases List.mem_cons.mp member with here | there
          · subst item;exact live
          · exact restValid.2 item there
      · exact restValid
    · rw [markedTowerStatStateAdd,ite_eq_right same]
      have next := ih restValid
      refine ⟨List.nodup_cons.mpr ⟨?_,next.1⟩,?_⟩
      · intro member
        rcases marked_tower_stat_state_ENTIRE_add_key_origin key value scale rest entry.1 member with inserted | old
        · exact same inserted
        · exact keys.1 old
      · intro item member
        rcases List.mem_cons.mp member with here | there
        · subst item;exact valid.2 entry (List.mem_cons_self)
        · exact next.2 item there

theorem marked_tower_stat_state_ENTIRE_rows_valid
    (emit : MarkedTowerStatCategoryKey → MarkedTowerStatStateKey) (fresh : Nat) (scale : Int)
    (rows : MarkedTowerStatCategoryTable) (prior : MarkedTowerStatStateTable)
    (valid : MarkedTowerStatStateTableValid prior) :
    MarkedTowerStatStateTableValid (markedTowerStatStateAddRows emit fresh scale rows prior) := by
  induction rows generalizing prior with
  | nil => exact valid
  | cons row rows ih => exact ih _ (marked_tower_stat_state_ENTIRE_add_valid _ _ _ prior valid)

/-- An absent full key appends a live payload at the END. This is
ordinary source dict order, rather than the helper LRU's prepend order. -/
theorem marked_tower_stat_state_ENTIRE_fresh_append
    (key : MarkedTowerStatStateKey) (value : MarkedTowerStatStateValue) (scale : Int)
    (table : MarkedTowerStatStateTable) (absent : key∉table.map Prod.fst) :
    markedTowerStatStateAdd key value scale table=
      table++(if markedTowerStatStateLive (markedTowerStatStateMerge scale markedTowerStatStateZero value)
        then [(key,markedTowerStatStateMerge scale markedTowerStatStateZero value)] else []) := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    have different : entry.1≠key := by intro same;exact absent (List.mem_cons.mpr (Or.inl same.symm))
    have restAbsent : key∉rest.map Prod.fst := fun member => absent (List.mem_cons_of_mem _ member)
    rw [markedTowerStatStateAdd,ite_eq_right different,ih restAbsent]
    rfl

/-- Updating/deleting an existing key preserves every other position;
a later reinsert follows fresh_append and occurs at the END. -/
theorem marked_tower_stat_state_ENTIRE_existing_position
    (key : MarkedTowerStatStateKey) (value before : MarkedTowerStatStateValue) (scale : Int)
    (front back : MarkedTowerStatStateTable) (absent : key∉front.map Prod.fst) :
    markedTowerStatStateAdd key value scale (front++(key,before)::back)=
      front++(if markedTowerStatStateLive (markedTowerStatStateMerge scale before value)
        then (key,markedTowerStatStateMerge scale before value)::back else back) := by
  induction front with
  | nil => simp only [List.nil_append,markedTowerStatStateAdd,ite_true]
  | cons entry rest ih =>
    have different : entry.1≠key := by intro same;exact absent (List.mem_cons.mpr (Or.inl same.symm))
    have restAbsent : key∉rest.map Prod.fst := fun member => absent (List.mem_cons_of_mem _ member)
    simp only [List.cons_append,markedTowerStatStateAdd,ite_eq_right different]
    rw [ih restAbsent]

/-- Genuine all-helper-cold branch execution joins the ENTIRE original
physical source family to the actual ordered StateAdd result, all NINE
payload/key coordinates, unique live full keys and whole helper frame.
Repeat-call cache equality is literal even for arbitrary signed scales. -/
theorem marked_tower_stat_successor_ENTIRE_original_cold_branch
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (mass scale : Int) :
    let run := markedTowerStatActualBranchCached cones frees plan selected regimes value mass scale markedTowerStatHelperAllCold []
    (∀ slot observe,markedTowerStatStateObservation slot run.1 observe=
      scale*((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
        (LayerNextProfiles plan selected.val) regimes).elements.map (fun rows =>
        let after := layerRawTrackedNext cones frees plan selected (layerCurrentRowsConfiguration plan selected regimes enabled rows) value
        markedTowerStatStateComponent slot (markedTowerStatPhysicalStateValue mass frees (layerSelectionSuccessor plan selected) after)*
          observe (markedTowerStatPhysicalStateKey cones frees (layerSelectionSuccessor plan selected) after))).sum) ∧
    MarkedTowerStatStateTableValid run.1 ∧
    MarkedTowerStatHelperGlobalsRetained markedTowerStatHelperAllCold run.2 ∧
    markedTowerStatActualBranchCached cones frees plan selected regimes value mass scale run.2 []=run := by
  refine ⟨?_,?_,?_,?_⟩
  · intro slot observe
    simpa only [markedTowerStatStateObservation,List.map_nil,List.sum_nil,Int.zero_add] using
      (marked_tower_stat_successor_ENTIRE_original_branch_state_add cones frees plan selected regimes enabled value idle returns
        mass scale markedTowerStatHelperAllCold [] slot observe)
  · exact marked_tower_stat_state_ENTIRE_rows_valid _ _ _ _ [] ⟨by simp,fun entry member => False.elim (List.not_mem_nil member)⟩
  · exact (marked_tower_stat_cohort_ENTIRE_actual_both_cold_statistics cones frees plan selected regimes value returns mass (fun _ => 0)).2.2.1
  · dsimp only [markedTowerStatActualBranchCached]
    rw [show markedTowerStatActualBothCached mass cones frees plan selected regimes value
      (markedTowerStatActualBothCached mass cones frees plan selected regimes value markedTowerStatHelperAllCold).2=
        markedTowerStatActualBothCached mass cones frees plan selected regimes value markedTowerStatHelperAllCold from
      marked_tower_stat_cohort_ENTIRE_both_cached_repeat _ _ _ _ _ _]

end ReducibleFlow.Formal

-- FR643: complete original fresh-allocated numeric statistical stage and strict physical layer routing.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Literal integer OR of the original finite cone-mask words. -/
theorem marked_tower_stat_stage_ENTIRE_mask_or
    {C : Type} (cones : List C) (first second : C → Bool) :
    (markedTowerRefinedSourceDPMaskCode cones (fun c => first c || second c)).val=
      (markedTowerRefinedSourceDPMaskCode cones first).val ||| (markedTowerRefinedSourceDPMaskCode cones second).val := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [markedTowerRefinedSourceDPMaskCode,marked_tower_level_packed_mask_ENTIRE_bits,Nat.testBit_or,List.getElem?_map]
  cases cones[i]? <;> rfl

/-- The return slot can be selected only once. Thus the ORIGINAL
physical additive counter is exactly the source bitwise-OR update. -/
theorem marked_tower_stat_stage_ENTIRE_return_direct_or
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F)
    (returns : LayerReturnCounterInvariant plan value) (chosen : {v : Sum C F // selected.val v} → Prop) :
    value.returnDirect+layerNextReturnRowCount cones frees plan selected chosen=
      value.returnDirect ||| layerNextReturnRowCount cones frees plan selected chosen := by
  by_cases placed : LayerReturnPlaced plan
  · rw [layer_next_return_row_count_zero_placed cones frees plan selected chosen placed,Nat.add_zero,Nat.or_zero]
  · rw [returns.direct.2 placed,Nat.zero_add,Nat.zero_or]

theorem marked_tower_stat_stage_ENTIRE_return_status_word (picked : Bool) (status : Nat) :
    (if picked then 2 else status)=(if picked || decide (status=2) then 2 else status) := by
  cases picked <;> by_cases same : status=2 <;> simp [same]

/-- Source numeric nine-field successor word, derived solely from the
parent masks/counters, actual selection counts and incoming summary. -/
noncomputable def markedTowerStatSelectedNumericEmit
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary) (key : MarkedTowerStatCategoryKey) : MarkedTowerStatStateKey :=
  ((markedTowerRefinedSourceDPMaskCode cones.elements (fun c => decide (selected.val (.inl c)))).val,
   (markedTowerRefinedSourceDPMaskCode cones.elements (fun c => decide (layerPlacementCohort plan (.inl c)=.previous))).val |||
     (markedTowerRefinedSourceDPMaskCode cones.elements (fun c => decide (layerPlacementCohort plan (.inl c)=.older))).val,
   (selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source),0,0,0),
   markedTowerStatListFour key.1,
   (layerRefinedProductionCohortSourceListing frees plan .unplaced).elements.length-
     selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source),
   if layerSelectionReturnBit plan selected.val || decide (layerRefinedProductionLiteralReturnStatus plan=2)
     then 2 else layerRefinedProductionLiteralReturnStatus plan,
   value.direct+summary.direct,layerTrackedReturnIndegree frees value+key.2,value.returnDirect ||| summary.returnDirect)

/-- ALL source numeric mask/depletion/return/counter fields equal the
actual physical original selected-regime emission, with no new premise. -/
theorem marked_tower_stat_stage_ENTIRE_actual_numeric_emit
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value) (key : MarkedTowerStatCategoryKey) :
    markedTowerStatActualStateEmit cones frees plan selected regimes value key=
      markedTowerStatSelectedNumericEmit cones frees plan selected value
        (layerPlainRegimeSummary cones frees plan selected regimes) key := by
  have previous : (fun c => decide (layerPlacementCohort (layerSelectionSuccessor plan selected) (.inl c)=.previous))=
      (fun c => decide (selected.val (.inl c))) := funext (layer_refined_production_selection_previous_cones plan selected)
  have older : (fun c => decide (layerPlacementCohort (layerSelectionSuccessor plan selected) (.inl c)=.older))=
      (fun c => decide (layerPlacementCohort plan (.inl c)=.previous) || decide (layerPlacementCohort plan (.inl c)=.older)) :=
    funext (layer_refined_production_selection_older_cones plan selected)
  unfold markedTowerStatActualStateEmit markedTowerStatSelectedNumericEmit layerPlainRegimeSummary
  dsimp only
  rw [previous,older,marked_tower_stat_stage_ENTIRE_mask_or,
    layer_refined_production_selection_unplaced_count,layer_refined_production_selection_return_status,
    marked_tower_stat_stage_ENTIRE_return_status_word,
    marked_tower_stat_stage_ENTIRE_return_direct_or cones frees plan selected value returns]

/-- Source previous query then old query, using the complete actual
input counts/powers and ONLY the six incoming numeric summary fields. -/
noncomputable def markedTowerStatSummaryBothCached
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (mass : Int) (summary : LayerPlainRegimeSummary) (cache : MarkedTowerStatHelperContext) :=
  markedTowerStatBothCached mass
    (fun i => mass*markedTowerStatActualCohortInputPowers frees plan .previous value i)
    (fun i => mass*markedTowerStatActualCohortInputPowers frees plan .older value i)
    (markedTowerStatFourWrite (markedTowerStatCohortCounts frees plan value .previous),summary.previousTargets,summary.previousReturn)
    (markedTowerStatFourWrite (markedTowerStatCohortCounts frees plan value .older),summary.olderTargets,summary.olderReturn) cache

theorem marked_tower_stat_stage_ENTIRE_actual_summary_execution
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (value : LayerTrackedValues F) (mass : Int) (cache : MarkedTowerStatHelperContext) :
    markedTowerStatActualBothCached mass cones frees plan selected regimes value cache=
      markedTowerStatSummaryBothCached frees plan value mass (layerPlainRegimeSummary cones frees plan selected regimes) cache := by
  unfold markedTowerStatActualBothCached markedTowerStatSummaryBothCached markedTowerStatActualCohortQuery
  rw [marked_tower_stat_successor_ENTIRE_cohort_count_coordinates,
    marked_tower_stat_successor_ENTIRE_cohort_count_coordinates,
    (layer_refined_production_cohort_summary_targets cones frees plan selected regimes).1,
    (layer_refined_production_cohort_summary_targets cones frees plan selected regimes).2,
    (layer_refined_production_cohort_summary_return cones frees plan selected regimes).1,
    (layer_refined_production_cohort_summary_return cones frees plan selected regimes).2]

/-- Numeric summary branch executes the complete actual helper word
and ordered nine-component writes at its own immediately incoming cache. -/
noncomputable def markedTowerStatSummaryBranchCached
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass scale : Int)
    (summary : LayerPlainRegimeSummary) (cache : MarkedTowerStatHelperContext) (prior : MarkedTowerStatStateTable) :=
  let run := markedTowerStatSummaryBothCached frees plan value mass summary cache
  (markedTowerStatStateAddRows (markedTowerStatSelectedNumericEmit cones frees plan selected value summary)
    (selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source)) scale run.1 prior,run.2)

theorem marked_tower_stat_stage_ENTIRE_actual_summary_branch
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value)
    (mass scale : Int) (cache : MarkedTowerStatHelperContext) (prior : MarkedTowerStatStateTable) :
    markedTowerStatActualBranchCached cones frees plan selected regimes value mass scale cache prior=
      markedTowerStatSummaryBranchCached cones frees plan selected value mass scale
        (layerPlainRegimeSummary cones frees plan selected regimes) cache prior := by
  have emit := funext (marked_tower_stat_stage_ENTIRE_actual_numeric_emit cones frees plan selected regimes value returns)
  unfold markedTowerStatActualBranchCached markedTowerStatSummaryBranchCached
  rw [marked_tower_stat_stage_ENTIRE_actual_summary_execution,emit]

/-- Complete original graph-source-row census after replacing its
physical emission by ALL source numeric mask and counter operations. -/
theorem marked_tower_stat_stage_ENTIRE_original_numeric_branch
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (mass scale : Int) (cache : MarkedTowerStatHelperContext)
    (prior : MarkedTowerStatStateTable) (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatSummaryBranchCached cones frees plan selected value mass scale
        (layerPlainRegimeSummary cones frees plan selected regimes) cache prior).1 observe=
      markedTowerStatStateObservation slot prior observe+
      scale*((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
        (LayerNextProfiles plan selected.val) regimes).elements.map (fun rows =>
        let after := layerRawTrackedNext cones frees plan selected (layerCurrentRowsConfiguration plan selected regimes enabled rows) value
        markedTowerStatStateComponent slot (markedTowerStatPhysicalStateValue mass frees (layerSelectionSuccessor plan selected) after)*
          observe (markedTowerStatPhysicalStateKey cones frees (layerSelectionSuccessor plan selected) after))).sum := by
  rw [←marked_tower_stat_stage_ENTIRE_actual_summary_branch cones frees plan selected regimes value returns]
  exact marked_tower_stat_successor_ENTIRE_original_branch_state_add cones frees plan selected regimes enabled value idle returns
    mass scale cache prior slot observe


/-- Cache-independent COMPLETE statistical row word, obtained from a
real all-helper-cold call rather than a supplied correctness callback. -/
theorem marked_tower_stat_stage_ENTIRE_summary_value_independent
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (mass : Int) (summary : LayerPlainRegimeSummary) (cache other : MarkedTowerStatHelperContext) :
    (markedTowerStatSummaryBothCached frees plan value mass summary cache).1=
      (markedTowerStatSummaryBothCached frees plan value mass summary other).1 := by
  unfold markedTowerStatSummaryBothCached
  rw [marked_tower_stat_cohort_ENTIRE_both_cached_value,marked_tower_stat_cohort_ENTIRE_both_cached_value]

noncomputable def markedTowerStatSummaryCensus
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass : Int)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) (summary : LayerPlainRegimeSummary) : Int :=
  ((markedTowerStatSummaryBothCached frees plan value mass summary markedTowerStatHelperAllCold).1.map (fun row =>
    markedTowerStatStateComponent slot (markedTowerStatPayload
      (selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source)) row.2)*
      observe (markedTowerStatSelectedNumericEmit cones frees plan selected value summary row.1))).sum

theorem marked_tower_stat_stage_ENTIRE_summary_branch_observation
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass scale : Int)
    (summary : LayerPlainRegimeSummary) (cache : MarkedTowerStatHelperContext) (prior : MarkedTowerStatStateTable)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatSummaryBranchCached cones frees plan selected value mass scale summary cache prior).1 observe=
      markedTowerStatStateObservation slot prior observe+
        scale*markedTowerStatSummaryCensus cones frees plan selected value mass slot observe summary := by
  dsimp only [markedTowerStatSummaryBranchCached]
  rw [marked_tower_stat_state_ENTIRE_rows_observation,
    marked_tower_stat_stage_ENTIRE_summary_value_independent frees plan value mass summary cache markedTowerStatHelperAllCold]
  rfl

noncomputable def markedTowerStatOriginalSelectedCensus
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass : Int)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) : Int :=
  ((layerEnabledRegimeAssignmentListing (layerNextTargetListing cones frees selected.val)
    (LayerNextProfiles plan selected.val)).elements.map (fun regimes =>
    layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes.val*
      ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
        (LayerNextProfiles plan selected.val) regimes.val).elements.map (fun rows =>
        let after := layerRawTrackedNext cones frees plan selected
          (layerCurrentRowsConfiguration plan selected regimes.val regimes.property rows) value
        markedTowerStatStateComponent slot (markedTowerStatPhysicalStateValue mass frees (layerSelectionSuccessor plan selected) after)*
          observe (markedTowerStatPhysicalStateKey cones frees (layerSelectionSuccessor plan selected) after))).sum)).sum

theorem marked_tower_stat_stage_ENTIRE_original_summary_census
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (mass : Int)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatOriginalSelectedCensus cones frees plan selected value mass slot observe=
      ((layerEnabledRegimeAssignmentListing (layerNextTargetListing cones frees selected.val)
        (LayerNextProfiles plan selected.val)).elements.map (fun regimes =>
        layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes.val*
          markedTowerStatSummaryCensus cones frees plan selected value mass slot observe
            (layerPlainRegimeSummary cones frees plan selected regimes.val))).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro regimes _
  apply congrArg (fun n : Int => layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes.val*n)
  rw [marked_tower_stat_successor_ENTIRE_original_raw_cached_census cones frees plan selected regimes.val regimes.property value idle returns
    mass markedTowerStatHelperAllCold slot observe,marked_tower_stat_stage_ENTIRE_actual_summary_execution]
  simp only [marked_tower_stat_stage_ENTIRE_actual_numeric_emit cones frees plan selected regimes.val value returns]
  rfl

/-- Exact numeric source order: cone regime, four-composition, return
term. Signs and the picker multinomial stay in each literal row weight. -/
noncomputable def markedTowerStatNumericJobs (plain single late fresh : Nat) (pickedReturn : Bool) :
    FiniteWeightedTable LayerPlainRegimeSummary :=
  weightedTableBind (markedTowerRefinedSourceConeRegimes plain single late) (fun cone =>
    weightedTableBind (markedTowerRefinedSourceExpandFreshRows fresh) (fun row =>
      weightedTablePushforward (markedTowerRefinedSourceExpandSummary cone (fun code => (row.val code).val))
        (layerReturnPickerTable pickedReturn)))

theorem marked_tower_stat_stage_ENTIRE_numeric_jobs_observation
    (plain single late fresh : Nat) (pickedReturn : Bool) (consume : LayerPlainRegimeSummary → Int) :
    weightedTableObservation (markedTowerStatNumericJobs plain single late fresh pickedReturn) consume=
      ((numericPopulationRowListing fresh layerOutgoingCellClasses).elements.map (fun row =>
        (numericSequentialMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val : Int)*
          layerNumericPacketTransition plain single late pickedReturn (fun code => (row.val code).val) consume)).sum := by
  rw [markedTowerStatNumericJobs,weighted_table_bind_observation,
    marked_tower_refined_source_expand_ENTIRE_cone_regimes_observation]
  simp only [weighted_table_bind_observation,weighted_table_pushforward_observation]
  rw [weighted_table_observation_exchange]
  rw [marked_tower_refined_source_expand_ENTIRE_fresh_row_observation]
  simp only [layerPlainProductionFreshRowTable,weightedTableObservation,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro row _
  apply congrArg (fun n : Int => (numericSequentialMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val : Int)*n)
  change AlternatingSign (layerFreshPacketPinned (fun code => (row.val code).val))*
    weightedTableObservation (layerConePickerGroups plain single late) (fun cone =>
      weightedTableObservation (layerReturnPickerTable pickedReturn) (fun ret =>
        consume (markedTowerRefinedSourceExpandSummary cone (fun code => (row.val code).val) ret)))=_
  unfold layerNumericPacketTransition
  rw [←marked_tower_source_table_ENTIRE_observation_mul_left]
  apply weighted_table_observation_congr
  intro cone
  rw [←marked_tower_source_table_ENTIRE_observation_mul_left]
  rfl

/-- ENTIRE original signed graph layer at one actual physical next
selection, with every enabled incoming regime, becomes the real source
cone/composition/return row word and its complete numeric key consumer. -/
theorem marked_tower_stat_stage_ENTIRE_original_numeric_jobs
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (later : plan.depth≠0) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (returns : LayerReturnCounterInvariant plan value)
    (mass : Int) (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatOriginalSelectedCensus cones frees plan selected value mass slot observe=
      weightedTableObservation (markedTowerStatNumericJobs
        (layerConePickerKindCount .plain (layerSelectedConeProfileKinds cones plan selected))
        (layerConePickerKindCount .single (layerSelectedConeProfileKinds cones plan selected))
        (layerConePickerKindCount .late (layerSelectedConeProfileKinds cones plan selected))
        (layerRegimeFreshListing frees plan selected).elements.length
        (decide (0<(layerSelectedReturnListing frees plan selected).elements.length)))
        (markedTowerStatSummaryCensus cones frees plan selected value mass slot observe) := by
  rw [marked_tower_stat_stage_ENTIRE_original_summary_census cones frees plan selected value idle returns,
    layer_signed_summary_incoming_compositions cones frees plan selected later,
    marked_tower_stat_stage_ENTIRE_numeric_jobs_observation]

/-- Actual signed source branch loop. A zero scale skips BOTH helper
queries and state writes; every nonzero row consumes the complete cache
returned immediately by its predecessor. -/
noncomputable def markedTowerStatSummaryJobLoop
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass labelScale : Int) :
    FiniteWeightedTable LayerPlainRegimeSummary → MarkedTowerStatStateTable → MarkedTowerStatHelperContext →
      MarkedTowerStatStateTable×MarkedTowerStatHelperContext
  | [],prior,cache => (prior,cache)
  | job::jobs,prior,cache =>
    let scale := labelScale*job.2
    if scale=0 then markedTowerStatSummaryJobLoop cones frees plan selected value mass labelScale jobs prior cache
    else
      let run := markedTowerStatSummaryBranchCached cones frees plan selected value mass scale job.1 cache prior
      markedTowerStatSummaryJobLoop cones frees plan selected value mass labelScale jobs run.1 run.2

theorem marked_tower_stat_stage_ENTIRE_job_loop_observation
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass labelScale : Int)
    (jobs : FiniteWeightedTable LayerPlainRegimeSummary) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatSummaryJobLoop cones frees plan selected value mass labelScale jobs prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+
        labelScale*weightedTableObservation jobs (markedTowerStatSummaryCensus cones frees plan selected value mass slot observe) := by
  induction jobs generalizing prior cache with
  | nil => simp only [markedTowerStatSummaryJobLoop,weightedTableObservation,List.map_nil,List.sum_nil,Int.mul_zero,Int.add_zero]
  | cons job jobs ih =>
    dsimp only [markedTowerStatSummaryJobLoop]
    by_cases zero : labelScale*job.2=0
    · rw [ite_eq_left zero,ih]
      simp only [weightedTableObservation,List.map_cons,List.sum_cons,Int.mul_add,←Int.mul_assoc,zero,Int.zero_mul,Int.zero_add]
    · rw [ite_eq_right zero,ih,marked_tower_stat_stage_ENTIRE_summary_branch_observation]
      simp only [weightedTableObservation,List.map_cons,List.sum_cons,Int.mul_add,Int.mul_assoc]
      omega


/-- Replace ONLY the actual shared arithmetic-helper stock. Statistical
category/population LRUs and all other globals retain their real histories. -/
def markedTowerStatStageWithScalar (cache : MarkedTowerStatHelperContext) (scalar : MarkedTowerRefinedSourceLowerStock) :
    MarkedTowerStatHelperContext :=
  {cache with helpers:={cache.helpers with lower:={cache.helpers.lower with scalar:=scalar}}}

noncomputable def markedTowerStatStageRowJobs (fresh : Nat) (pickedReturn : Bool) (cone : LayerConePickerKey×Int)
    (row : NumericPopulationRow fresh layerOutgoingCellClasses) (multinomial : Nat) : FiniteWeightedTable LayerPlainRegimeSummary :=
  (layerReturnPickerTable pickedReturn).map (fun ret =>
    (markedTowerRefinedSourceExpandSummary cone.1 (fun code => (row.val code).val) ret.1,
      cone.2*(AlternatingSign (layerFreshPacketPinned (fun code => (row.val code).val))*(multinomial : Int)*ret.2)))

/-- Source comp-row loop: the multinomial query occurs INSIDE each
composition row, and its returned cache precedes every return/helper call. -/
noncomputable def markedTowerStatStageFreshLoop
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass labelScale : Int)
    (fresh : Nat) (pickedReturn : Bool) (cone : LayerConePickerKey×Int) :
    List (NumericPopulationRow fresh layerOutgoingCellClasses) → MarkedTowerStatStateTable → MarkedTowerStatHelperContext →
      MarkedTowerStatStateTable×MarkedTowerStatHelperContext
  | [],prior,cache => (prior,cache)
  | row::rows,prior,cache =>
    let weight := markedTowerRefinedSourceLowerMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val
      cache.helpers.lower.scalar
    let run := markedTowerStatSummaryJobLoop cones frees plan selected value mass labelScale
      (markedTowerStatStageRowJobs fresh pickedReturn cone row weight.1) prior (markedTowerStatStageWithScalar cache weight.2)
    markedTowerStatStageFreshLoop cones frees plan selected value mass labelScale fresh pickedReturn cone rows run.1 run.2

theorem marked_tower_stat_stage_ENTIRE_fresh_loop_observation
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass labelScale : Int)
    (fresh : Nat) (pickedReturn : Bool) (cone : LayerConePickerKey×Int)
    (rows : List (NumericPopulationRow fresh layerOutgoingCellClasses))
    (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatStageFreshLoop cones frees plan selected value mass labelScale fresh pickedReturn cone rows prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+
        labelScale*weightedTableObservation (rows.flatMap (fun row => markedTowerStatStageRowJobs fresh pickedReturn cone row
          (numericSequentialMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val)))
          (markedTowerStatSummaryCensus cones frees plan selected value mass slot observe) := by
  induction rows generalizing prior cache with
  | nil => simp only [markedTowerStatStageFreshLoop,List.flatMap_nil,weightedTableObservation,List.map_nil,List.sum_nil,Int.mul_zero,Int.add_zero]
  | cons row rows ih =>
    dsimp only [markedTowerStatStageFreshLoop]
    rw [ih,marked_tower_stat_stage_ENTIRE_job_loop_observation,marked_tower_refined_source_lower_ENTIRE_multinomial,
      List.flatMap_cons,weighted_table_observation_append,Int.mul_add]
    omega

/-- Actual cone outer loop: compositions are queried anew for EACH
cone row before that cone's physical/statistical branch execution. -/
noncomputable def markedTowerStatStageConeLoop
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass labelScale : Int)
    (fresh : Nat) (pickedReturn : Bool) :
    FiniteWeightedTable LayerConePickerKey → MarkedTowerStatStateTable → MarkedTowerStatHelperContext →
      MarkedTowerStatStateTable×MarkedTowerStatHelperContext
  | [],prior,cache => (prior,cache)
  | cone::remaining,prior,cache =>
    let comps := markedTowerRefinedSourceLowerCompositions fresh layerOutgoingCellClasses.elements.length cache.helpers.lower.scalar
    let rows := (markedTowerRefinedSourceLowerRows fresh layerOutgoingCellClasses comps.1
      (marked_tower_refined_source_lower_ENTIRE_compositions _ _ cache.helpers.lower.scalar)).map
        (numericCompositionPopulation fresh layerOutgoingCellClasses)
    let run := markedTowerStatStageFreshLoop cones frees plan selected value mass labelScale fresh pickedReturn cone rows prior
      (markedTowerStatStageWithScalar cache comps.2)
    markedTowerStatStageConeLoop cones frees plan selected value mass labelScale fresh pickedReturn remaining run.1 run.2

theorem marked_tower_stat_stage_ENTIRE_cone_loop_observation
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass labelScale : Int)
    (fresh : Nat) (pickedReturn : Bool) (coneRows : FiniteWeightedTable LayerConePickerKey)
    (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatStageConeLoop cones frees plan selected value mass labelScale fresh pickedReturn coneRows prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+
        labelScale*weightedTableObservation (coneRows.flatMap (fun cone =>
          (numericPopulationRowListing fresh layerOutgoingCellClasses).elements.flatMap (fun row =>
            markedTowerStatStageRowJobs fresh pickedReturn cone row
              (numericSequentialMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val))))
          (markedTowerStatSummaryCensus cones frees plan selected value mass slot observe) := by
  induction coneRows generalizing prior cache with
  | nil => simp only [markedTowerStatStageConeLoop,List.flatMap_nil,weightedTableObservation,List.map_nil,List.sum_nil,Int.mul_zero,Int.add_zero]
  | cons cone rest ih =>
    dsimp only [markedTowerStatStageConeLoop]
    rw [ih,marked_tower_stat_stage_ENTIRE_fresh_loop_observation,marked_tower_refined_source_lower_ENTIRE_rows,
      List.flatMap_cons,weighted_table_observation_append,Int.mul_add]
    change (_+_)+_=_+(_+_)
    exact Int.add_assoc _ _ _

theorem marked_tower_stat_stage_ENTIRE_raw_jobs_word
    (plain single late fresh : Nat) (pickedReturn : Bool) :
    (markedTowerRefinedSourceConeRegimes plain single late).flatMap (fun cone =>
      (numericPopulationRowListing fresh layerOutgoingCellClasses).elements.flatMap (fun row =>
        markedTowerStatStageRowJobs fresh pickedReturn cone row
          (numericSequentialMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val)))=
      markedTowerStatNumericJobs plain single late fresh pickedReturn := by
  simp only [markedTowerStatStageRowJobs,markedTowerStatNumericJobs,markedTowerRefinedSourceExpandFreshRows,
    weightedTableBind,weightedTableScale,weightedTablePushforward,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]

/-- Actual numeric statistical stage: cone LRU, interleaved comp and
multinomial LRUs, return terms/skip-zero, real population/category LRUs,
Apply and ordered StateAdd, retaining the complete returned context. -/
noncomputable def markedTowerStatStageCached
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass labelScale : Int)
    (plain single late fresh : Nat) (pickedReturn : Bool) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext) :=
  let coneRows := markedTowerRefinedSourceLowerCones plain single late cache.helpers.lower.scalar
  markedTowerStatStageConeLoop cones frees plan selected value mass labelScale fresh pickedReturn coneRows.1 prior
    (markedTowerStatStageWithScalar cache coneRows.2)

theorem marked_tower_stat_stage_ENTIRE_cached_observation
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass labelScale : Int)
    (plain single late fresh : Nat) (pickedReturn : Bool) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatStageCached cones frees plan selected value mass labelScale plain single late fresh pickedReturn prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+
        labelScale*weightedTableObservation (markedTowerStatNumericJobs plain single late fresh pickedReturn)
          (markedTowerStatSummaryCensus cones frees plan selected value mass slot observe) := by
  dsimp only [markedTowerStatStageCached]
  rw [marked_tower_stat_stage_ENTIRE_cone_loop_observation,marked_tower_refined_source_lower_ENTIRE_cones,
    marked_tower_stat_stage_ENTIRE_raw_jobs_word]

/-- Load-bearing ALL incoming-regime/original-source-row census through
one actual noninitial statistical numeric stage, on its genuine current
cache, preserving signed mass/scale and every full state coordinate. -/
theorem marked_tower_stat_stage_ENTIRE_original_cached_layer
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (later : plan.depth≠0) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (returns : LayerReturnCounterInvariant plan value)
    (mass labelScale : Int) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatStageCached cones frees plan selected value mass labelScale
        (layerConePickerKindCount .plain (layerSelectedConeProfileKinds cones plan selected))
        (layerConePickerKindCount .single (layerSelectedConeProfileKinds cones plan selected))
        (layerConePickerKindCount .late (layerSelectedConeProfileKinds cones plan selected))
        (layerRegimeFreshListing frees plan selected).elements.length
        (decide (0<(layerSelectedReturnListing frees plan selected).elements.length)) prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+
        labelScale*markedTowerStatOriginalSelectedCensus cones frees plan selected value mass slot observe := by
  rw [marked_tower_stat_stage_ENTIRE_cached_observation,
    ←marked_tower_stat_stage_ENTIRE_original_numeric_jobs cones frees plan selected later value idle returns]


/-- Actual physical fresh selections in the same original fiber have
the same numerical fresh count, without identifying their vertex labels. -/
theorem marked_tower_stat_stage_ENTIRE_fresh_family_count
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (actual : LayerFreshSelectionFamily frees plan base) :
    selectionSize frees.elements (fun source => actual.val.val (.inr source) ∧ plan.ret≠some source)=
      selectionSize frees.elements (fun source => base.val (.inr source) ∧ plan.ret≠some source) := by
  rw [←layer_regime_fresh_listing_count,←layer_regime_fresh_listing_count,
    ←layer_fresh_selected_count_regime,←layer_fresh_selected_count_regime]
  exact actual.property.2.2

theorem marked_tower_stat_stage_ENTIRE_fresh_family_cone_kinds
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (actual : LayerFreshSelectionFamily frees plan base) :
    layerSelectedConeProfileKinds cones plan actual.val=layerSelectedConeProfileKinds cones plan base := by
  have masks : (fun c => actual.val.val (.inl c))=(fun c => base.val (.inl c)) :=
    funext (fun c => propext (actual.property.1 c))
  unfold layerSelectedConeProfileKinds layerSelectedConePickerListing layerSelectedConePickerProfiles LayerNextProfiles
  dsimp only
  rw [masks]

theorem marked_tower_stat_stage_ENTIRE_fresh_family_return_present
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (actual : LayerFreshSelectionFamily frees plan base) :
    decide (0<(layerSelectedReturnListing frees plan actual.val).elements.length)=
      decide (0<(layerSelectedReturnListing frees plan base).elements.length) := by
  have masks : (fun f => actual.val.val (.inr f) ∧ plan.ret=some f)=(fun f => base.val (.inr f) ∧ plan.ret=some f) := by
    funext f
    apply propext
    exact ⟨fun hit => ⟨(actual.property.2.1 f hit.2).mp hit.1,hit.2⟩,
      fun hit => ⟨(actual.property.2.1 f hit.2).mpr hit.1,hit.2⟩⟩
  unfold layerSelectedReturnListing
  rw [selection_size_listing,selection_size_listing,masks]

theorem marked_tower_stat_stage_ENTIRE_fresh_family_numeric_emit
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (actual : LayerFreshSelectionFamily frees plan base)
    (value : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (key : MarkedTowerStatCategoryKey) :
    markedTowerStatSelectedNumericEmit cones frees plan actual.val value summary key=
      markedTowerStatSelectedNumericEmit cones frees plan base value summary key := by
  have masks : (fun c => actual.val.val (.inl c))=(fun c => base.val (.inl c)) :=
    funext (fun c => propext (actual.property.1 c))
  have returns : layerSelectionReturnBit plan actual.val.val=layerSelectionReturnBit plan base.val :=
    (congrArg (fun tag => tag.1.2) ((layer_fresh_selection_key_eq_iff_family frees plan base actual.val).mpr actual.property)).symm
  have bits : (fun c => decide (actual.val.val (.inl c)))=(fun c => decide (base.val (.inl c))) := by
    funext c
    rw [congrFun masks c]
  unfold markedTowerStatSelectedNumericEmit
  rw [bits,returns,marked_tower_stat_stage_ENTIRE_fresh_family_count frees plan base actual]

theorem marked_tower_stat_stage_ENTIRE_fresh_family_census
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (later : plan.depth≠0) (actual : LayerFreshSelectionFamily frees plan base)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (mass : Int)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatOriginalSelectedCensus cones frees plan actual.val value mass slot observe=
      markedTowerStatOriginalSelectedCensus cones frees plan base value mass slot observe := by
  have fresh : (layerRegimeFreshListing frees plan actual.val).elements.length=(layerRegimeFreshListing frees plan base).elements.length := by
    rw [←layer_fresh_selected_count_regime,←layer_fresh_selected_count_regime]
    exact actual.property.2.2
  have consumer : markedTowerStatSummaryCensus cones frees plan actual.val value mass slot observe=
      markedTowerStatSummaryCensus cones frees plan base value mass slot observe := by
    funext summary
    unfold markedTowerStatSummaryCensus
    rw [marked_tower_stat_stage_ENTIRE_fresh_family_count frees plan base actual]
    simp only [marked_tower_stat_stage_ENTIRE_fresh_family_numeric_emit cones frees plan base actual]
  rw [marked_tower_stat_stage_ENTIRE_original_numeric_jobs cones frees plan actual.val later value idle returns,
    marked_tower_stat_stage_ENTIRE_original_numeric_jobs cones frees plan base later value idle returns,
    marked_tower_stat_stage_ENTIRE_fresh_family_cone_kinds cones frees plan base actual,fresh,
    marked_tower_stat_stage_ENTIRE_fresh_family_return_present frees plan base actual,consumer]

/-- The source fresh-label binomial is the count of the ENTIRE
independent original physical next-selection fiber, retaining every
source-row, regime, individual graph degree and full output key. -/
theorem marked_tower_stat_stage_ENTIRE_original_fresh_fiber_sum
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (later : plan.depth≠0) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (returns : LayerReturnCounterInvariant plan value) (mass : Int)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    ((layerFreshSelectionFamilyListing cones frees plan base).elements.map (fun actual =>
      markedTowerStatOriginalSelectedCensus cones frees plan actual.val value mass slot observe)).sum=
      (Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) (layerFreshSelectedCount frees plan base.val) : Int)*
        markedTowerStatOriginalSelectedCensus cones frees plan base value mass slot observe := by
  have constant := congrArg List.sum (List.map_congr_left
    (l:=(layerFreshSelectionFamilyListing cones frees plan base).elements)
    (fun actual _ => marked_tower_stat_stage_ENTIRE_fresh_family_census cones frees plan base later actual value idle returns mass slot observe))
  refine constant.trans ?_
  rw [finite_listing_constant_integer,layer_fresh_selection_family_count cones frees plan base,Int.mul_comm]

theorem marked_tower_stat_stage_ENTIRE_unplaced_population
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F) :
    (layerRefinedProductionCohortSourceListing frees plan .unplaced).elements.length=
      selectionSize frees.elements (LayerFreshAllowed plan) := by
  rw [layerRefinedProductionCohortSourceListing,selection_size_listing]
  apply congrArg (selectionSize frees.elements)
  funext source
  apply propext
  unfold LayerRefinedProductionCohortSource LayerFreshAllowed
  rw [layer_placement_cohort_unplaced]
  exact and_comm

/-- Whole actual source numeric stage with its TRUE binomial factor
counts EVERY original physical fresh-label allocation, enabled signed
incoming regime and source-row configuration, at arbitrary signed mass
and under every ALL9-component/full9-key joint observation. -/
theorem marked_tower_stat_stage_ENTIRE_original_fresh_allocated_cached_layer
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (later : plan.depth≠0) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (returns : LayerReturnCounterInvariant plan value)
    (mass : Int) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatStageCached cones frees plan base value mass
        (Binomial (layerRefinedProductionCohortSourceListing frees plan .unplaced).elements.length
          (layerRegimeFreshListing frees plan base).elements.length)
        (layerConePickerKindCount .plain (layerSelectedConeProfileKinds cones plan base))
        (layerConePickerKindCount .single (layerSelectedConeProfileKinds cones plan base))
        (layerConePickerKindCount .late (layerSelectedConeProfileKinds cones plan base))
        (layerRegimeFreshListing frees plan base).elements.length
        (decide (0<(layerSelectedReturnListing frees plan base).elements.length)) prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+
        ((layerFreshSelectionFamilyListing cones frees plan base).elements.map (fun actual =>
          markedTowerStatOriginalSelectedCensus cones frees plan actual.val value mass slot observe)).sum := by
  rw [marked_tower_stat_stage_ENTIRE_original_cached_layer cones frees plan base later value idle returns,
    marked_tower_stat_stage_ENTIRE_original_fresh_fiber_sum cones frees plan base later value idle returns,
    marked_tower_stat_stage_ENTIRE_unplaced_population,←layer_fresh_selected_count_regime]


/-- The selected return is a separate original singleton population,
so its physical listing length is precisely the source pr bit. -/
theorem marked_tower_stat_stage_ENTIRE_return_population_bit
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :
    (layerSelectedReturnListing frees plan selected).elements.length=bitValue (layerSelectionReturnBit plan selected.val) := by
  have one := selection_size_unique_bit_indicator (layerSelectedReturnListing frees plan selected) (fun _ => True)
    (fun a b _ _ => layer_selected_return_unique plan selected a b)
  have full : selectionSize (layerSelectedReturnListing frees plan selected).elements (fun _ => True)=
      (layerSelectedReturnListing frees plan selected).elements.length := by
    simpa only [ite_true] using (selection_size_constant_test (layerSelectedReturnListing frees plan selected) True)
  have same : decide (∃ r : LayerSelectedReturnVertex plan selected,True)=layerSelectionReturnBit plan selected.val := by
    apply Bool.eq_iff_iff.mpr
    simp only [layerSelectionReturnBit,decide_eq_true_eq]
    exact ⟨fun ⟨r,_⟩ => ⟨r.val,r.property.2,r.property.1⟩,
      fun ⟨r,named,chosen⟩ => ⟨⟨r,chosen,named⟩,True.intro⟩⟩
  rw [full,same] at one
  exact one

/-- Literal source increment len(selected)+kf+pr is the number of
actual new physical nodes, with the pinned return counted separately. -/
theorem marked_tower_stat_stage_ENTIRE_original_increment
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) :
    (layerNextTargetListing cones frees selected.val).elements.length=
      (layerSelectedConePickerListing cones plan selected).elements.length+
        (layerRegimeFreshListing frees plan selected).elements.length+bitValue (layerSelectionReturnBit plan selected.val) := by
  have split := layer_target_packet_sum cones frees plan selected (fun _ => 1)
  simp only [marked_tower_stat_physical_ENTIRE_sum_ones] at split
  rw [marked_tower_stat_stage_ENTIRE_return_population_bit] at split
  omega

/-- Every original next layer writes STRICTLY forward within the
actual c+ff+1 layer array. No recursive-order substitute is introduced. -/
theorem marked_tower_stat_stage_ENTIRE_original_forward_routing
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) :
    (layerPlacedNodeListing cones frees (layerSelectionSuccessor plan selected)).elements.length=
      (layerPlacedNodeListing cones frees plan).elements.length+
        ((layerSelectedConePickerListing cones plan selected).elements.length+
          (layerRegimeFreshListing frees plan selected).elements.length+bitValue (layerSelectionReturnBit plan selected.val)) ∧
    (layerPlacedNodeListing cones frees plan).elements.length<
      (layerPlacedNodeListing cones frees (layerSelectionSuccessor plan selected)).elements.length ∧
    (layerPlacedNodeListing cones frees (layerSelectionSuccessor plan selected)).elements.length<
      cones.elements.length+frees.elements.length+1 := by
  have count := layer_prefix_next_target_count cones frees plan selected.val selected.property.1 selected.property.2.1
  have positive := finite_listing_positive (layerNextTargetListing cones frees selected.val)
    (show {v : Sum C F // selected.val v} from ⟨Classical.choose selected.property.2.2,Classical.choose_spec selected.property.2.2⟩)
  have bound : (layerPlacedNodeListing cones frees (layerSelectionSuccessor plan selected)).elements.length≤
      cones.elements.length+frees.elements.length := by
    rw [layerPlacedNodeListing,selection_size_listing]
    unfold selectionSize
    calc
      _ ≤ (sumListing cones frees).elements.length := List.length_filter_le _ _
      _ = _ := by simp only [sumListing,List.length_append,List.length_map]
  change (layerPlacedNodeListing cones frees (layerSelectionSuccessor plan selected)).elements.length=
    (layerPlacedNodeListing cones frees plan).elements.length+(layerNextTargetListing cones frees selected.val).elements.length at count
  rw [marked_tower_stat_stage_ENTIRE_original_increment] at count positive
  exact ⟨count,by omega,by omega⟩


theorem marked_tower_stat_stage_ENTIRE_summary_branch_valid
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass scale : Int)
    (summary : LayerPlainRegimeSummary) (cache : MarkedTowerStatHelperContext) (prior : MarkedTowerStatStateTable)
    (valid : MarkedTowerStatStateTableValid prior) :
    MarkedTowerStatStateTableValid
      (markedTowerStatSummaryBranchCached cones frees plan selected value mass scale summary cache prior).1 :=
  marked_tower_stat_state_ENTIRE_rows_valid _ _ _ _ prior valid

theorem marked_tower_stat_stage_ENTIRE_job_loop_valid
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass labelScale : Int)
    (jobs : FiniteWeightedTable LayerPlainRegimeSummary) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (valid : MarkedTowerStatStateTableValid prior) :
    MarkedTowerStatStateTableValid
      (markedTowerStatSummaryJobLoop cones frees plan selected value mass labelScale jobs prior cache).1 := by
  induction jobs generalizing prior cache with
  | nil => exact valid
  | cons job jobs ih =>
    dsimp only [markedTowerStatSummaryJobLoop]
    split
    · exact ih prior cache valid
    · exact ih _ _ (marked_tower_stat_stage_ENTIRE_summary_branch_valid _ _ _ _ _ _ _ _ _ _ valid)

theorem marked_tower_stat_stage_ENTIRE_fresh_loop_valid
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass labelScale : Int)
    (fresh : Nat) (pickedReturn : Bool) (cone : LayerConePickerKey×Int)
    (rows : List (NumericPopulationRow fresh layerOutgoingCellClasses))
    (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext) (valid : MarkedTowerStatStateTableValid prior) :
    MarkedTowerStatStateTableValid
      (markedTowerStatStageFreshLoop cones frees plan selected value mass labelScale fresh pickedReturn cone rows prior cache).1 := by
  induction rows generalizing prior cache with
  | nil => exact valid
  | cons row rows ih => exact ih _ _ (marked_tower_stat_stage_ENTIRE_job_loop_valid _ _ _ _ _ _ _ _ _ _ valid)

theorem marked_tower_stat_stage_ENTIRE_cone_loop_valid
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass labelScale : Int)
    (fresh : Nat) (pickedReturn : Bool) (coneRows : FiniteWeightedTable LayerConePickerKey)
    (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext) (valid : MarkedTowerStatStateTableValid prior) :
    MarkedTowerStatStateTableValid
      (markedTowerStatStageConeLoop cones frees plan selected value mass labelScale fresh pickedReturn coneRows prior cache).1 := by
  induction coneRows generalizing prior cache with
  | nil => exact valid
  | cons cone rest ih => exact ih _ _ (marked_tower_stat_stage_ENTIRE_fresh_loop_valid _ _ _ _ _ _ _ _ _ _ _ _ _ valid)

theorem marked_tower_stat_stage_ENTIRE_cached_valid
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass labelScale : Int)
    (plain single late fresh : Nat) (pickedReturn : Bool) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (valid : MarkedTowerStatStateTableValid prior) :
    MarkedTowerStatStateTableValid
      (markedTowerStatStageCached cones frees plan selected value mass labelScale plain single late fresh pickedReturn prior cache).1 :=
  marked_tower_stat_stage_ENTIRE_cone_loop_valid _ _ _ _ _ _ _ _ _ _ _ _ valid

/-- Genuine cold startup of the complete numeric incoming stage counts
ALL original physical allocations/regimes/source rows, with full keys
and ALL9 payload components, and yields a unique live-key dictionary.
The whole forward statistical tree is a subsequent, separate obligation. -/
theorem marked_tower_stat_stage_ENTIRE_original_fresh_allocated_cold_layer
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (later : plan.depth≠0) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (returns : LayerReturnCounterInvariant plan value) (mass : Int) :
    let run := markedTowerStatStageCached cones frees plan base value mass
      (Binomial (layerRefinedProductionCohortSourceListing frees plan .unplaced).elements.length
        (layerRegimeFreshListing frees plan base).elements.length)
      (layerConePickerKindCount .plain (layerSelectedConeProfileKinds cones plan base))
      (layerConePickerKindCount .single (layerSelectedConeProfileKinds cones plan base))
      (layerConePickerKindCount .late (layerSelectedConeProfileKinds cones plan base))
      (layerRegimeFreshListing frees plan base).elements.length
      (decide (0<(layerSelectedReturnListing frees plan base).elements.length)) [] markedTowerStatHelperAllCold
    (∀ slot observe,markedTowerStatStateObservation slot run.1 observe=
      ((layerFreshSelectionFamilyListing cones frees plan base).elements.map (fun actual =>
        markedTowerStatOriginalSelectedCensus cones frees plan actual.val value mass slot observe)).sum) ∧
      MarkedTowerStatStateTableValid run.1 := by
  constructor
  · intro slot observe
    simpa only [markedTowerStatStateObservation,List.map_nil,List.sum_nil,Int.zero_add] using
      (marked_tower_stat_stage_ENTIRE_original_fresh_allocated_cached_layer cones frees plan base later value idle returns mass
        [] markedTowerStatHelperAllCold slot observe)
  · exact marked_tower_stat_stage_ENTIRE_cached_valid _ _ _ _ _ _ _ _ _ _ _ _ [] markedTowerStatHelperAllCold ⟨by simp,fun entry member => False.elim (List.not_mem_nil member)⟩

end ReducibleFlow.Formal

-- FR644: original root-only statistical branch, both-phase physical fiber census and literal startup.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- No hidden physical source degree/return bit enters the first layer. -/
theorem marked_tower_stat_initial_ENTIRE_root_only_counters
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (first : plan.depth=0) (selected : LayerNextSelection plan) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) :
    ∀ source,
      (layerRawTrackedNext cones frees plan selected (layerRootOnlyConfiguration (LayerNextProfiles plan selected.val)) value).degree source=0 ∧
      (layerRawTrackedNext cones frees plan selected (layerRootOnlyConfiguration (LayerNextProfiles plan selected.val)) value).returnShots source=0 := by
  intro source
  rw [layer_plain_root_only_degree,layer_plain_root_only_return_shots]
  exact layer_refined_production_initial_source_counters plan first value idle source

theorem marked_tower_stat_initial_ENTIRE_empty_mask
    {C : Type} (cones : List C) : (markedTowerRefinedSourceDPMaskCode cones (fun _ => false)).val=0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [markedTowerRefinedSourceDPMaskCode,marked_tower_level_packed_mask_ENTIRE_bits,List.getElem?_map]
  cases cones[i]? <;> simp

/-- The literal first-branch key, with independent physical unplaced
population and pinned return retained in all nine coordinates. -/
noncomputable def markedTowerStatInitialNumericEmit
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) : MarkedTowerStatStateKey :=
  ((markedTowerRefinedSourceDPMaskCode cones.elements (fun c => decide (selected.val (.inl c)))).val,
   0,(selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source),0,0,0),(0,0,0,0),
   (layerRefinedProductionCohortSourceListing frees plan .unplaced).elements.length-
     selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source),
   if layerSelectionReturnBit plan selected.val then 2 else layerRefinedProductionLiteralReturnStatus plan,
   value.direct+((layerSelectedConePickerListing cones plan selected).elements.length+
     (layerRegimeFreshListing frees plan selected).elements.length+bitValue (layerSelectionReturnBit plan selected.val)),
   layerTrackedReturnIndegree frees value,value.returnDirect ||| bitValue (layerSelectionReturnBit plan selected.val))

noncomputable def markedTowerStatInitialPayload (fresh : Nat) (mass : Int) : MarkedTowerStatStateValue :=
  (mass,(fun output => if output=0 then mass*(fresh : Int) else 0),fun _ => 0)

/-- Complete actual raw first-graph key equals the actual source key;
root edges, return pin, masks and physical stocks are all derived. -/
theorem marked_tower_stat_initial_ENTIRE_raw_key
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (first : plan.depth=0) (selected : LayerNextSelection plan) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (returns : LayerReturnCounterInvariant plan value) :
    markedTowerStatPhysicalStateKey cones frees (layerSelectionSuccessor plan selected)
      (layerRawTrackedNext cones frees plan selected (layerRootOnlyConfiguration (LayerNextProfiles plan selected.val)) value)=
      markedTowerStatInitialNumericEmit cones frees plan selected value := by
  let next := layerSelectionSuccessor plan selected
  let after := layerRawTrackedNext cones frees plan selected (layerRootOnlyConfiguration (LayerNextProfiles plan selected.val)) value
  have allZero := marked_tower_stat_initial_ENTIRE_root_only_counters cones frees plan first selected value idle
  have zero : LayerRefinedProductionPreviousZero next after := fun source _ => allZero source
  have previous : markedTowerStatFourWrite (markedTowerStatCohortCounts frees next after .previous)=
      (selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source),0,0,0) := by
    have counts : markedTowerStatCohortCounts frees next after .previous=(fun output => if output=0 then
        selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source) else 0) := by
      funext output
      rw [marked_tower_stat_successor_ENTIRE_fresh_counts frees next after zero]
      dsimp only [next]
      rw [layer_refined_production_selection_previous_count]
    rw [counts]
    rfl
  have older : markedTowerStatFourWrite (markedTowerStatCohortCounts frees next after .older)=(0,0,0,0) := by
    dsimp only [next]
    unfold markedTowerStatFourWrite markedTowerStatCohortCounts
    simp only [layer_refined_production_initial_older_empty frees plan first selected,selectionSize,List.filter_nil,List.length_nil]
  have previousMask : (fun c => decide (layerPlacementCohort next (.inl c)=.previous))=(fun c => decide (selected.val (.inl c))) :=
    funext (layer_refined_production_selection_previous_cones plan selected)
  have olderMask : (fun c => decide (layerPlacementCohort next (.inl c)=.older))=(fun _ => false) := by
    funext c
    rw [layer_refined_production_selection_older_cones,layer_refined_production_root_cohort plan first]
    rfl
  have shots : after.returnShots=value.returnShots := funext (layer_plain_root_only_return_shots cones frees plan selected value)
  have rin : layerTrackedReturnIndegree frees after=layerTrackedReturnIndegree frees value := by
    unfold layerTrackedReturnIndegree
    rw [shots]
  have oldReturn : value.returnDirect=0 := returns.direct.2 (by
    rintro ⟨r,named,placed⟩
    rw [layer_refined_production_root_position_zero plan first] at placed
    omega)
  have rd : after.returnDirect=value.returnDirect ||| bitValue (layerSelectionReturnBit plan selected.val) := by
    rw [layer_plain_root_only_return_direct,oldReturn,Nat.zero_add,Nat.zero_or]
  have direct : after.direct=value.direct+((layerSelectedConePickerListing cones plan selected).elements.length+
      (layerRegimeFreshListing frees plan selected).elements.length+bitValue (layerSelectionReturnBit plan selected.val)) := by
    rw [layer_plain_root_only_direct,marked_tower_stat_stage_ENTIRE_original_increment]
  dsimp only [markedTowerStatPhysicalStateKey,markedTowerStatInitialNumericEmit]
  rw [previous,older,previousMask,olderMask,marked_tower_stat_initial_ENTIRE_empty_mask,
    layer_refined_production_selection_unplaced_count,layer_refined_production_selection_return_status,direct,rin,rd]

/-- ALL9 weighted payload integers of the raw root-only graph agree
with the source mass, fresh powers and zero older powers. -/
theorem marked_tower_stat_initial_ENTIRE_raw_payload
    {C F : Type} (mass : Int) (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (first : plan.depth=0) (selected : LayerNextSelection plan) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) :
    markedTowerStatPhysicalStateValue mass frees (layerSelectionSuccessor plan selected)
      (layerRawTrackedNext cones frees plan selected (layerRootOnlyConfiguration (LayerNextProfiles plan selected.val)) value)=
      markedTowerStatInitialPayload (selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source)) mass := by
  let next := layerSelectionSuccessor plan selected
  let after := layerRawTrackedNext cones frees plan selected (layerRootOnlyConfiguration (LayerNextProfiles plan selected.val)) value
  have zero : LayerRefinedProductionPreviousZero next after := fun source _ =>
    marked_tower_stat_initial_ENTIRE_root_only_counters cones frees plan first selected value idle source
  unfold markedTowerStatPhysicalStateValue markedTowerStatInitialPayload
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext output
    dsimp only [Prod.fst,Prod.snd]
    rw [marked_tower_stat_successor_ENTIRE_fresh_powers frees next after zero,
      layer_refined_production_selection_previous_count]
    by_cases same : output=0 <;> simp only [same,ite_true,ite_false,Int.mul_zero]
  · funext output
    dsimp only [Prod.fst,Prod.snd]
    rw [marked_tower_stat_successor_ENTIRE_cohort_power_coordinates]
    simp only [layer_refined_production_initial_older_empty frees plan first selected,List.map_nil,List.sum_nil,Int.mul_zero]

/-- ENTIRE first-layer signed regime/source-row stock reduces through
the original sieve and actual first-column graph theorem, not a chosen
numerical grammar, to the literal source root-only key/payload. -/
theorem marked_tower_stat_initial_ENTIRE_original_selected_census
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (first : plan.depth=0) (selected : LayerNextSelection plan) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (returns : LayerReturnCounterInvariant plan value)
    (mass : Int) (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatOriginalSelectedCensus cones frees plan selected value mass slot observe=
      markedTowerStatStateComponent slot (markedTowerStatInitialPayload
        (selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source)) mass)*
        observe (markedTowerStatInitialNumericEmit cones frees plan selected value) := by
  change layerNextSignedRowsSum cones frees plan selected (fun config =>
    markedTowerStatStateComponent slot (markedTowerStatPhysicalStateValue mass frees (layerSelectionSuccessor plan selected)
      (layerRawTrackedNext cones frees plan selected config value))*
      observe (markedTowerStatPhysicalStateKey cones frees (layerSelectionSuccessor plan selected)
        (layerRawTrackedNext cones frees plan selected config value)))=_
  have boundary := layer_next_first_weighted_sum cones frees plan selected.val selected.property.1 selected.property.2.1 first
    (fun config => markedTowerStatStateComponent slot (markedTowerStatPhysicalStateValue mass frees (layerSelectionSuccessor plan selected)
      (layerRawTrackedNext cones frees plan selected config value))*
      observe (markedTowerStatPhysicalStateKey cones frees (layerSelectionSuccessor plan selected)
        (layerRawTrackedNext cones frees plan selected config value)))
  rw [layer_next_signed_rows_sum_good,boundary,
    marked_tower_stat_initial_ENTIRE_raw_key cones frees plan first selected value idle returns,
    marked_tower_stat_initial_ENTIRE_raw_payload mass cones frees plan first selected value idle]


/-- Changing the independent fresh physical labels preserves the
ENTIRE initial emitted key, including its actual node increment. -/
theorem marked_tower_stat_initial_ENTIRE_fresh_family_emit
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (actual : LayerFreshSelectionFamily frees plan base) (value : LayerTrackedValues F) :
    markedTowerStatInitialNumericEmit cones frees plan actual.val value=markedTowerStatInitialNumericEmit cones frees plan base value := by
  have predicates : (fun c => actual.val.val (.inl c))=(fun c => base.val (.inl c)) :=
    funext (fun c => propext (actual.property.1 c))
  have masks : (fun c => decide (actual.val.val (.inl c)))=(fun c => decide (base.val (.inl c))) := by
    funext c
    rw [congrFun predicates c]
  have returned : layerSelectionReturnBit plan actual.val.val=layerSelectionReturnBit plan base.val :=
    (congrArg (fun tag => tag.1.2) ((layer_fresh_selection_key_eq_iff_family frees plan base actual.val).mpr actual.property)).symm
  have coneCount := congrArg List.length (marked_tower_stat_stage_ENTIRE_fresh_family_cone_kinds cones frees plan base actual)
  simp only [layerSelectedConeProfileKinds,List.length_map] at coneCount
  have freshCount : (layerRegimeFreshListing frees plan actual.val).elements.length=(layerRegimeFreshListing frees plan base).elements.length := by
    rw [←layer_fresh_selected_count_regime,←layer_fresh_selected_count_regime]
    exact actual.property.2.2
  unfold markedTowerStatInitialNumericEmit
  rw [masks,returned,coneCount,freshCount,marked_tower_stat_stage_ENTIRE_fresh_family_count frees plan base actual]

theorem marked_tower_stat_initial_ENTIRE_fresh_family_census
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (first : plan.depth=0) (base : LayerNextSelection plan) (actual : LayerFreshSelectionFamily frees plan base)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (mass : Int)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatOriginalSelectedCensus cones frees plan actual.val value mass slot observe=
      markedTowerStatOriginalSelectedCensus cones frees plan base value mass slot observe := by
  rw [marked_tower_stat_initial_ENTIRE_original_selected_census cones frees plan first actual.val value idle returns,
    marked_tower_stat_initial_ENTIRE_original_selected_census cones frees plan first base value idle returns,
    marked_tower_stat_initial_ENTIRE_fresh_family_emit cones frees plan base actual,
    marked_tower_stat_stage_ENTIRE_fresh_family_count frees plan base actual]

/-- ENTIRE actual physical fresh-allocation fiber in BOTH phases has
its genuine binomial census, before any whole-prefix aggregation. -/
theorem marked_tower_stat_selection_ENTIRE_original_fresh_fiber_sum
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (mass : Int)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    ((layerFreshSelectionFamilyListing cones frees plan base).elements.map (fun actual =>
      markedTowerStatOriginalSelectedCensus cones frees plan actual.val value mass slot observe)).sum=
      (Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) (layerFreshSelectedCount frees plan base.val) : Int)*
        markedTowerStatOriginalSelectedCensus cones frees plan base value mass slot observe := by
  by_cases first : plan.depth=0
  · have constant := congrArg List.sum (List.map_congr_left
      (l:=(layerFreshSelectionFamilyListing cones frees plan base).elements)
      (fun actual _ => marked_tower_stat_initial_ENTIRE_fresh_family_census cones frees plan first base actual value idle returns mass slot observe))
    refine constant.trans ?_
    rw [finite_listing_constant_integer,layer_fresh_selection_family_count cones frees plan base,Int.mul_comm]
  · exact marked_tower_stat_stage_ENTIRE_original_fresh_fiber_sum cones frees plan base first value idle returns mass slot observe

theorem marked_tower_stat_initial_ENTIRE_payload_scaled_mass
    (fresh : Nat) (mass coefficient : Int) (slot : MarkedTowerStatStateSlot) :
    markedTowerStatStateComponent slot (markedTowerStatInitialPayload fresh (mass*coefficient))=
      coefficient*markedTowerStatStateComponent slot (markedTowerStatInitialPayload fresh mass) := by
  cases slot with
  | none => exact Int.mul_comm _ _
  | some pair =>
    rcases pair with ⟨side,output⟩
    cases side
    · exact (Int.mul_zero _).symm
    · by_cases same : output=0
      · simp only [markedTowerStatStateComponent,markedTowerStatInitialPayload,ite_true,same]
        ac_rfl
      · simp [markedTowerStatStateComponent,markedTowerStatInitialPayload,same]

/-- Literal source initial branch: new_mass=mass*comb(u,kf), then a
single ordinary StateAdd at scale ONE. It performs no helper query. -/
noncomputable def markedTowerStatInitialBranchCached
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass : Int)
    (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext) :
    MarkedTowerStatStateTable×MarkedTowerStatHelperContext :=
  let fresh := selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source)
  let weight := Binomial (layerRefinedProductionCohortSourceListing frees plan .unplaced).elements.length fresh
  (markedTowerStatStateAdd (markedTowerStatInitialNumericEmit cones frees plan selected value)
    (markedTowerStatInitialPayload fresh (mass*(weight : Int))) 1 prior,cache)

/-- Complete first-branch source write equals the ENTIRE original
physical fresh-allocation/enabled-regime/source-row fiber census,
including every component and arbitrary joint full-key observation. -/
theorem marked_tower_stat_initial_ENTIRE_original_fresh_allocated_cached_layer
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (first : plan.depth=0) (base : LayerNextSelection plan) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (returns : LayerReturnCounterInvariant plan value)
    (mass : Int) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatInitialBranchCached cones frees plan base value mass prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+
        ((layerFreshSelectionFamilyListing cones frees plan base).elements.map (fun actual =>
          markedTowerStatOriginalSelectedCensus cones frees plan actual.val value mass slot observe)).sum := by
  dsimp only [markedTowerStatInitialBranchCached]
  rw [marked_tower_stat_state_ENTIRE_add_observation,Int.one_mul,marked_tower_stat_initial_ENTIRE_payload_scaled_mass,
    marked_tower_stat_selection_ENTIRE_original_fresh_fiber_sum cones frees plan base value idle returns,
    marked_tower_stat_initial_ENTIRE_original_selected_census cones frees plan first base value idle returns,
    marked_tower_stat_stage_ENTIRE_unplaced_population,
    layer_fresh_selected_count_regime,layer_regime_fresh_listing_count,Int.mul_assoc]

/-- Both actual source branches, keeping their distinct helper
histories. Each consumes the same original physical selection fiber. -/
noncomputable def markedTowerStatAllocatedSelectionCached
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass : Int)
    (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext) :
    MarkedTowerStatStateTable×MarkedTowerStatHelperContext :=
  if plan.depth=0 then markedTowerStatInitialBranchCached cones frees plan selected value mass prior cache
  else markedTowerStatStageCached cones frees plan selected value mass
    (Binomial (layerRefinedProductionCohortSourceListing frees plan .unplaced).elements.length
      (layerRegimeFreshListing frees plan selected).elements.length)
    (layerConePickerKindCount .plain (layerSelectedConeProfileKinds cones plan selected))
    (layerConePickerKindCount .single (layerSelectedConeProfileKinds cones plan selected))
    (layerConePickerKindCount .late (layerSelectedConeProfileKinds cones plan selected))
    (layerRegimeFreshListing frees plan selected).elements.length
    (decide (0<(layerSelectedReturnListing frees plan selected).elements.length)) prior cache

/-- Load-bearing complete original physical next-selection fiber to
BOTH actual cached statistical source phases. No finite prefix or
assumed coarse grammar supplies its populations or binomial factors. -/
theorem marked_tower_stat_selection_ENTIRE_original_allocated_execution
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (returns : LayerReturnCounterInvariant plan value)
    (mass : Int) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatAllocatedSelectionCached cones frees plan base value mass prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+
        ((layerFreshSelectionFamilyListing cones frees plan base).elements.map (fun actual =>
          markedTowerStatOriginalSelectedCensus cones frees plan actual.val value mass slot observe)).sum := by
  unfold markedTowerStatAllocatedSelectionCached
  split
  · rename_i first
    exact marked_tower_stat_initial_ENTIRE_original_fresh_allocated_cached_layer cones frees plan first base value idle returns mass prior cache slot observe
  · rename_i later
    exact marked_tower_stat_stage_ENTIRE_original_fresh_allocated_cached_layer cones frees plan base later value idle returns mass prior cache slot observe

theorem marked_tower_stat_selection_ENTIRE_allocated_valid
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (value : LayerTrackedValues F) (mass : Int)
    (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext) (valid : MarkedTowerStatStateTableValid prior) :
    MarkedTowerStatStateTableValid
      (markedTowerStatAllocatedSelectionCached cones frees plan base value mass prior cache).1 := by
  unfold markedTowerStatAllocatedSelectionCached
  split
  · exact marked_tower_stat_state_ENTIRE_add_valid _ _ _ prior valid
  · exact marked_tower_stat_stage_ENTIRE_cached_valid _ _ _ _ _ _ _ _ _ _ _ _ prior cache valid


/-- The four actual statistical classes partition the SAME original
physical cohort. Degree and return-shot populations remain independent. -/
theorem marked_tower_stat_prefix_ENTIRE_cohort_total
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (cohort : LayerPlacementCohort) :
    markedTowerStatCohortCounts frees plan value cohort 0+markedTowerStatCohortCounts frees plan value cohort 1+
      markedTowerStatCohortCounts frees plan value cohort 2+markedTowerStatCohortCounts frees plan value cohort 3=
      (layerRefinedProductionCohortSourceListing frees plan cohort).elements.length := by
  have total := color_population_vector_total (layerRefinedProductionCohortSourceListing frees plan cohort) (finListing 4)
    (fun source => markedTowerStatInputCategory (layerRefinedProductionTrackedSourceTag value source.val))
  have coordinates (output : Fin 4) :
      (colorPopulationVector (layerRefinedProductionCohortSourceListing frees plan cohort)
        (fun source => markedTowerStatInputCategory (layerRefinedProductionTrackedSourceTag value source.val)) output).val=
        markedTowerStatCohortCounts frees plan value cohort output := selection_size_listing _ _
  have four : (finListing 4).elements=[0,1,2,3] := rfl
  rw [four] at total
  simp only [coordinates,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at total
  omega

/-- Literal Python any on the exact four nonnegative source counts. -/
def markedTowerStatCountWordAny (word : MarkedTowerStatCountWord) : Bool :=
  decide (word.1≠0) || (decide (word.2.1≠0) || (decide (word.2.2.1≠0) || decide (word.2.2.2≠0)))

theorem marked_tower_stat_prefix_ENTIRE_any_counts_false
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (cohort : LayerPlacementCohort) :
    markedTowerStatCountWordAny (markedTowerStatFourWrite (markedTowerStatCohortCounts frees plan value cohort))=false ↔
      (layerRefinedProductionCohortSourceListing frees plan cohort).elements.length=0 := by
  have total := marked_tower_stat_prefix_ENTIRE_cohort_total frees plan value cohort
  dsimp only [markedTowerStatCountWordAny,markedTowerStatFourWrite]
  simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not,not_not]
  omega

/-- Original zero-degree/zero-shot startup in the full physical
prefix domain; all four input class words and all eight powers vanish. -/
theorem marked_tower_stat_initial_ENTIRE_original_startup
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (first : plan.depth=0) :
    markedTowerStatPhysicalStateKey cones frees plan (layerZeroTrackedValues F)=
      (0,0,(0,0,0,0),(0,0,0,0),
        (layerRefinedProductionCohortSourceListing frees plan .unplaced).elements.length,
        layerRefinedProductionLiteralReturnStatus plan,0,0,0) ∧
    markedTowerStatPhysicalStateValue 1 frees plan (layerZeroTrackedValues F)=
      (1,fun _ => 0,fun _ => 0) := by
  have empty (cohort : LayerPlacementCohort) (active : cohort≠.unplaced) :
      (layerRefinedProductionCohortSourceListing frees plan cohort).elements=[] :=
    List.length_eq_zero_iff.mp (layer_refined_production_root_cohort_count frees plan first cohort active)
  have counts (cohort : LayerPlacementCohort) (active : cohort≠.unplaced) :
      markedTowerStatCohortCounts frees plan (layerZeroTrackedValues F) cohort=(fun _ => 0) := by
    funext output
    unfold markedTowerStatCohortCounts
    rw [empty cohort active]
    rfl
  have powers (cohort : LayerPlacementCohort) (active : cohort≠.unplaced) :
      markedTowerStatActualCohortInputPowers frees plan cohort (layerZeroTrackedValues F)=(fun _ => 0) := by
    funext output
    rw [marked_tower_stat_successor_ENTIRE_cohort_power_coordinates,empty cohort active]
    rfl
  have masks (cohort : LayerPlacementCohort) (active : cohort≠.unplaced) :
      (fun c => decide (layerPlacementCohort plan (.inl c)=cohort))=(fun _ => false) := by
    funext c
    rw [layer_refined_production_root_cohort plan first]
    simp only [Ne.symm active,decide_false]
  constructor
  · unfold markedTowerStatPhysicalStateKey
    rw [counts .previous (by decide),counts .older (by decide),masks .previous (by decide),masks .older (by decide),
      marked_tower_stat_initial_ENTIRE_empty_mask]
    have rin : layerTrackedReturnIndegree frees (layerZeroTrackedValues F)=0 :=
      layer_refined_production_initial_stored_shots frees plan first (layerZeroTrackedValues F) (layer_zero_idle_source_counter_invariant plan)
    rw [rin]
    rfl
  · unfold markedTowerStatPhysicalStateValue
    rw [powers .previous (by decide),powers .older (by decide)]
    rfl


/-- Literal first/no-previous tests on the source key fields. -/
def markedTowerStatFirstWord (previousMask olderMask : Nat) (previous older : MarkedTowerStatCountWord) (returnStatus : Nat) : Bool :=
  decide (previousMask ||| olderMask=0) && (!markedTowerStatCountWordAny previous &&
    (!markedTowerStatCountWordAny older && decide (returnStatus≠2)))

def markedTowerStatNoPreviousWord (first : Bool) (previous : MarkedTowerStatCountWord) : Bool :=
  !first && !markedTowerStatCountWordAny previous

/-- The no-previous-free source guard tests the actual original
physical stock, including its empty case, rather than a proxy count. -/
theorem marked_tower_stat_prefix_ENTIRE_no_previous_word
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (first : Bool) :
    markedTowerStatNoPreviousWord first (markedTowerStatFourWrite (markedTowerStatCohortCounts frees plan value .previous))=true ↔
      first=false ∧ (layerRefinedProductionCohortSourceListing frees plan .previous).elements.length=0 := by
  simp only [markedTowerStatNoPreviousWord,Bool.and_eq_true,Bool.not_eq_true',
    marked_tower_stat_prefix_ENTIRE_any_counts_false]

/-- The virtual-return pin is one actual member of the independent
free stock. Its subtraction from ff is derived for BOTH return options. -/
theorem marked_tower_stat_initial_ENTIRE_ordinary_population
    {F : Type} (frees : FiniteListing F) (ret : Option F) :
    (layerRefinedProductionPhysicalSourceListing frees ret).elements.length=frees.elements.length-bitValue ret.isSome := by
  rw [layerRefinedProductionPhysicalSourceListing,selection_size_listing]
  cases ret with
  | none =>
    have full := selection_size_constant_test frees True
    change selectionSize frees.elements (fun source => (none : Option F)≠some source)=frees.elements.length
    have masks : (fun source : F => (none : Option F)≠some source)=(fun _ => True) := by funext source;simp
    rw [masks]
    simpa only [ite_true] using full
  | some point =>
    have partition := selection_size_complement frees.elements (fun f => f=point)
    have single : selectionSize frees.elements (fun f => f=point)=1 := by
      simpa only [and_true,decide_true,bitValue] using (selection_size_at_point frees point (fun _ => True))
    have masks : (fun f => some point≠some f)=(fun f => f≠point) := by
      funext f
      apply propext
      exact ⟨fun different same => different (congrArg some same.symm),
        fun different same => different (Option.some.inj same).symm⟩
    rw [masks]
    simp only [Option.isSome_some,bitValue]
    change selectionSize frees.elements (fun f => f≠point)+selectionSize frees.elements (fun f => f=point)=frees.elements.length at partition
    rw [single] at partition
    omega

/-- Complete literal source startup, with nf=ff-rflag, correct separate
return status, scalar mass ONE and all eight powers ZERO. Its first test
is derived from the original independent physical root prefix. -/
theorem marked_tower_stat_initial_ENTIRE_literal_startup
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (first : plan.depth=0) :
    markedTowerStatPhysicalStateKey cones frees plan (layerZeroTrackedValues F)=
      (0,0,(0,0,0,0),(0,0,0,0),frees.elements.length-bitValue plan.ret.isSome,
        if plan.ret.isSome then 1 else 0,0,0,0) ∧
    markedTowerStatPhysicalStateValue 1 frees plan (layerZeroTrackedValues F)=(1,fun _ => 0,fun _ => 0) ∧
    markedTowerStatFirstWord 0 0 (0,0,0,0) (0,0,0,0) (if plan.ret.isSome then 1 else 0)=true := by
  have startup := marked_tower_stat_initial_ENTIRE_original_startup cones frees plan first
  refine ⟨?_,startup.2,?_⟩
  · rw [startup.1,layer_refined_production_root_unplaced_physical frees plan first,
      marked_tower_stat_initial_ENTIRE_ordinary_population,layer_refined_production_root_return_status plan first]
  · cases plan.ret <;> rfl

/-- Genuine source initial dictionary starts with exactly ONE live
physical root state. No memo or statistic correctness premise is used. -/
theorem marked_tower_stat_initial_ENTIRE_startup_dictionary_valid
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) :
    MarkedTowerStatStateTableValid
      [(markedTowerStatPhysicalStateKey cones frees plan (layerZeroTrackedValues F),
        markedTowerStatPhysicalStateValue 1 frees plan (layerZeroTrackedValues F))] := by
  refine ⟨by simp,?_⟩
  intro entry member
  have same := List.mem_singleton.mp member
  subst entry
  rfl

end ReducibleFlow.Formal

-- FR645: unrestricted nine-input statistical stage and original equal-signature physical-family aggregation.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Generic source emission depends on ALL9 input KEY fields, never
on the input scalar/power payload. Ordinary and return stocks stay separate. -/
noncomputable def markedTowerStatAggregateEmit (parent : MarkedTowerStatStateKey)
    (selectedMask fresh : Nat) (pickedReturn : Bool) (summary : LayerPlainRegimeSummary)
    (key : MarkedTowerStatCategoryKey) : MarkedTowerStatStateKey :=
  let (previousMask,olderMask,_previousCounts,_olderCounts,unplaced,rstat,d,rin,rd) := parent
  (selectedMask,previousMask ||| olderMask,(fresh,0,0,0),markedTowerStatListFour key.1,unplaced-fresh,
    if pickedReturn || decide (rstat=2) then 2 else rstat,d+summary.direct,rin+key.2,rd ||| summary.returnDirect)

/-- Actual source two-cache call with unrestricted NINE incoming
signed integers, including mass-zero states with nonzero powers. -/
noncomputable def markedTowerStatAggregateBothCached (parent : MarkedTowerStatStateKey)
    (input : MarkedTowerStatStateValue) (summary : LayerPlainRegimeSummary) (cache : MarkedTowerStatHelperContext) :=
  markedTowerStatBothCached input.1 input.2.1 input.2.2
    (parent.2.2.1,summary.previousTargets,summary.previousReturn)
    (parent.2.2.2.1,summary.olderTargets,summary.olderReturn) cache

theorem marked_tower_stat_aggregate_ENTIRE_physical_emit
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary) (key : MarkedTowerStatCategoryKey) :
    markedTowerStatAggregateEmit (markedTowerStatPhysicalStateKey cones frees plan value)
      (markedTowerRefinedSourceDPMaskCode cones.elements (fun c => decide (selected.val (.inl c)))).val
      (selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source))
      (layerSelectionReturnBit plan selected.val) summary key=
        markedTowerStatSelectedNumericEmit cones frees plan selected value summary key := rfl

theorem marked_tower_stat_aggregate_ENTIRE_physical_both
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (mass : Int) (summary : LayerPlainRegimeSummary) (cache : MarkedTowerStatHelperContext) :
    markedTowerStatAggregateBothCached (markedTowerStatPhysicalStateKey cones frees plan value)
      (markedTowerStatPhysicalStateValue mass frees plan value) summary cache=
        markedTowerStatSummaryBothCached frees plan value mass summary cache := rfl

def markedTowerStatAggregateInputAdd (first second : MarkedTowerStatStateValue) : MarkedTowerStatStateValue :=
  markedTowerStatStateMerge 1 first second

/-- Literal matrix Apply is linear in every one of its four signed
incoming coordinates; no positivity or scalar-mass premise occurs. -/
theorem marked_tower_stat_aggregate_ENTIRE_apply_add
    (first second : Fin 4 → Int) (matrix : MarkedTowerStatMatrix) (output : Fin 4) :
    markedTowerStatPopulationApply (fun i => first i+second i) matrix output=
      markedTowerStatPopulationApply first matrix output+markedTowerStatPopulationApply second matrix output := by
  simp only [markedTowerStatPopulationApply,Int.add_mul,sum_map_add_integer]

noncomputable def markedTowerStatAggregateMergedValue (input : MarkedTowerStatStateValue)
    (previous old : MarkedTowerStatCategoryKey×MarkedTowerStatPopulationValue) : MarkedTowerStatCategoryValue :=
  (input.1*previous.2.1*old.2.1,fun output =>
    markedTowerStatPopulationApply input.2.1 previous.2.2 output*old.2.1+
      markedTowerStatPopulationApply input.2.2 old.2.2 output*previous.2.1)

theorem marked_tower_stat_aggregate_ENTIRE_merged_add
    (first second : MarkedTowerStatStateValue) (previous old : MarkedTowerStatCategoryKey×MarkedTowerStatPopulationValue)
    (slot : Option (Fin 4)) :
    markedTowerStatValueComponent slot (markedTowerStatAggregateMergedValue (markedTowerStatAggregateInputAdd first second) previous old)=
      markedTowerStatValueComponent slot (markedTowerStatAggregateMergedValue first previous old)+
        markedTowerStatValueComponent slot (markedTowerStatAggregateMergedValue second previous old) := by
  cases slot with
  | none => simp only [markedTowerStatValueComponent,markedTowerStatAggregateMergedValue,markedTowerStatAggregateInputAdd,
      markedTowerStatStateMerge,Int.one_mul,Int.add_mul]
  | some output =>
    dsimp only [markedTowerStatValueComponent,markedTowerStatAggregateMergedValue,markedTowerStatAggregateInputAdd,markedTowerStatStateMerge]
    simp only [Int.one_mul,marked_tower_stat_aggregate_ENTIRE_apply_add,Int.add_mul]
    omega

theorem marked_tower_stat_aggregate_ENTIRE_payload_add
    (fresh : Nat) (first second : MarkedTowerStatStateValue)
    (previous old : MarkedTowerStatCategoryKey×MarkedTowerStatPopulationValue) (slot : MarkedTowerStatStateSlot) :
    markedTowerStatStateComponent slot (markedTowerStatPayload fresh
      (markedTowerStatAggregateMergedValue (markedTowerStatAggregateInputAdd first second) previous old))=
      markedTowerStatStateComponent slot (markedTowerStatPayload fresh (markedTowerStatAggregateMergedValue first previous old))+
        markedTowerStatStateComponent slot (markedTowerStatPayload fresh (markedTowerStatAggregateMergedValue second previous old)) := by
  simp only [marked_tower_stat_state_ENTIRE_payload_component,marked_tower_stat_aggregate_ENTIRE_merged_add,Int.mul_add]

/-- Complete source previous-outer/old-inner joint observation,
retaining EVERY full key and every signed mass/power input coordinate. -/
theorem marked_tower_stat_aggregate_ENTIRE_both_word
    (input : MarkedTowerStatStateValue) (previous old : MarkedTowerStatPopulationTable)
    (fresh : Nat) (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatCategoryKey → Int) :
    ((markedTowerStatBothRows input.1 input.2.1 input.2.2 previous old).map (fun row =>
      markedTowerStatStateComponent slot (markedTowerStatPayload fresh row.2)*observe row.1)).sum=
      (previous.map (fun p => (old.map (fun o =>
        markedTowerStatStateComponent slot (markedTowerStatPayload fresh (markedTowerStatAggregateMergedValue input p o))*
          observe (markedTowerStatKeyAdd p.1 o.1))).sum)).sum := by
  simp only [markedTowerStatBothRows,markedTowerStatOldAppliedRows,flat_map_weight_sum_integer,List.map_map,Function.comp_def,
    markedTowerStatBothRow,markedTowerStatAggregateMergedValue]

/-- The actual complete helper result is additive in ALL9 input
integers, with no scalar division and no mass-nonzero assumption. -/
theorem marked_tower_stat_aggregate_ENTIRE_cached_add
    (parent : MarkedTowerStatStateKey) (first second : MarkedTowerStatStateValue) (summary : LayerPlainRegimeSummary)
    (cache : MarkedTowerStatHelperContext) (fresh : Nat) (slot : MarkedTowerStatStateSlot)
    (observe : MarkedTowerStatCategoryKey → Int) :
    ((markedTowerStatAggregateBothCached parent (markedTowerStatAggregateInputAdd first second) summary cache).1.map (fun row =>
      markedTowerStatStateComponent slot (markedTowerStatPayload fresh row.2)*observe row.1)).sum=
      ((markedTowerStatAggregateBothCached parent first summary cache).1.map (fun row =>
        markedTowerStatStateComponent slot (markedTowerStatPayload fresh row.2)*observe row.1)).sum+
      ((markedTowerStatAggregateBothCached parent second summary cache).1.map (fun row =>
        markedTowerStatStateComponent slot (markedTowerStatPayload fresh row.2)*observe row.1)).sum := by
  unfold markedTowerStatAggregateBothCached
  dsimp only [markedTowerStatBothCached]
  rw [marked_tower_stat_aggregate_ENTIRE_both_word,marked_tower_stat_aggregate_ENTIRE_both_word,marked_tower_stat_aggregate_ENTIRE_both_word]
  simp only [marked_tower_stat_aggregate_ENTIRE_payload_add,Int.add_mul,sum_map_add_integer]

noncomputable def markedTowerStatAggregateSummaryCensus (parent : MarkedTowerStatStateKey)
    (input : MarkedTowerStatStateValue) (selectedMask fresh : Nat) (pickedReturn : Bool)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) (summary : LayerPlainRegimeSummary) : Int :=
  ((markedTowerStatAggregateBothCached parent input summary markedTowerStatHelperAllCold).1.map (fun row =>
    markedTowerStatStateComponent slot (markedTowerStatPayload fresh row.2)*
      observe (markedTowerStatAggregateEmit parent selectedMask fresh pickedReturn summary row.1))).sum

/-- Real cached source branch with unrestricted input payload. -/
noncomputable def markedTowerStatAggregateBranchCached (parent : MarkedTowerStatStateKey) (input : MarkedTowerStatStateValue)
    (selectedMask fresh : Nat) (pickedReturn : Bool) (scale : Int) (summary : LayerPlainRegimeSummary)
    (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext) :
    MarkedTowerStatStateTable×MarkedTowerStatHelperContext :=
  let run := markedTowerStatAggregateBothCached parent input summary cache
  (markedTowerStatStateAddRows (markedTowerStatAggregateEmit parent selectedMask fresh pickedReturn summary)
    fresh scale run.1 prior,run.2)

theorem marked_tower_stat_aggregate_ENTIRE_branch_observation
    (parent : MarkedTowerStatStateKey) (input : MarkedTowerStatStateValue) (selectedMask fresh : Nat) (pickedReturn : Bool)
    (scale : Int) (summary : LayerPlainRegimeSummary) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatAggregateBranchCached parent input selectedMask fresh pickedReturn scale summary prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+
        scale*markedTowerStatAggregateSummaryCensus parent input selectedMask fresh pickedReturn slot observe summary := by
  dsimp only [markedTowerStatAggregateBranchCached]
  rw [marked_tower_stat_state_ENTIRE_rows_observation]
  unfold markedTowerStatAggregateSummaryCensus markedTowerStatAggregateBothCached
  rw [marked_tower_stat_cohort_ENTIRE_both_cached_value,marked_tower_stat_cohort_ENTIRE_both_cached_value]

theorem marked_tower_stat_aggregate_ENTIRE_branch_physical_execution
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass scale : Int)
    (summary : LayerPlainRegimeSummary) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext) :
    markedTowerStatAggregateBranchCached (markedTowerStatPhysicalStateKey cones frees plan value)
      (markedTowerStatPhysicalStateValue mass frees plan value)
      (markedTowerRefinedSourceDPMaskCode cones.elements (fun c => decide (selected.val (.inl c)))).val
      (selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source))
      (layerSelectionReturnBit plan selected.val) scale summary prior cache=
        markedTowerStatSummaryBranchCached cones frees plan selected value mass scale summary cache prior := rfl


noncomputable def markedTowerStatAggregateJobLoop (parent : MarkedTowerStatStateKey) (input : MarkedTowerStatStateValue)
    (selectedMask fresh : Nat) (pickedReturn : Bool) (labelScale : Int) :
    FiniteWeightedTable LayerPlainRegimeSummary → MarkedTowerStatStateTable → MarkedTowerStatHelperContext →
      MarkedTowerStatStateTable×MarkedTowerStatHelperContext
  | [],prior,cache => (prior,cache)
  | job::jobs,prior,cache =>
    let scale := labelScale*job.2
    if scale=0 then markedTowerStatAggregateJobLoop parent input selectedMask fresh pickedReturn labelScale jobs prior cache
    else
      let run := markedTowerStatAggregateBranchCached parent input selectedMask fresh pickedReturn scale job.1 prior cache
      markedTowerStatAggregateJobLoop parent input selectedMask fresh pickedReturn labelScale jobs run.1 run.2

theorem marked_tower_stat_aggregate_ENTIRE_job_loop_observation
    (parent : MarkedTowerStatStateKey) (input : MarkedTowerStatStateValue) (selectedMask fresh : Nat) (pickedReturn : Bool)
    (labelScale : Int) (jobs : FiniteWeightedTable LayerPlainRegimeSummary) (prior : MarkedTowerStatStateTable)
    (cache : MarkedTowerStatHelperContext) (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatAggregateJobLoop parent input selectedMask fresh pickedReturn labelScale jobs prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+
        labelScale*weightedTableObservation jobs (markedTowerStatAggregateSummaryCensus parent input selectedMask fresh pickedReturn slot observe) := by
  induction jobs generalizing prior cache with
  | nil => simp only [markedTowerStatAggregateJobLoop,weightedTableObservation,List.map_nil,List.sum_nil,Int.mul_zero,Int.add_zero]
  | cons job jobs ih =>
    dsimp only [markedTowerStatAggregateJobLoop]
    by_cases zero : labelScale*job.2=0
    · rw [ite_eq_left zero,ih]
      simp only [weightedTableObservation,List.map_cons,List.sum_cons,Int.mul_add,←Int.mul_assoc,zero,Int.zero_mul,Int.zero_add]
    · rw [ite_eq_right zero,ih,marked_tower_stat_aggregate_ENTIRE_branch_observation]
      simp only [weightedTableObservation,List.map_cons,List.sum_cons,Int.mul_add,Int.mul_assoc]
      omega

noncomputable def markedTowerStatAggregateFreshLoop (parent : MarkedTowerStatStateKey) (input : MarkedTowerStatStateValue)
    (selectedMask fresh : Nat) (pickedReturn : Bool) (labelScale : Int) (cone : LayerConePickerKey×Int) :
    List (NumericPopulationRow fresh layerOutgoingCellClasses) → MarkedTowerStatStateTable → MarkedTowerStatHelperContext →
      MarkedTowerStatStateTable×MarkedTowerStatHelperContext
  | [],prior,cache => (prior,cache)
  | row::rows,prior,cache =>
    let weight := markedTowerRefinedSourceLowerMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val cache.helpers.lower.scalar
    let run := markedTowerStatAggregateJobLoop parent input selectedMask fresh pickedReturn labelScale
      (markedTowerStatStageRowJobs fresh pickedReturn cone row weight.1) prior (markedTowerStatStageWithScalar cache weight.2)
    markedTowerStatAggregateFreshLoop parent input selectedMask fresh pickedReturn labelScale cone rows run.1 run.2

theorem marked_tower_stat_aggregate_ENTIRE_fresh_loop_observation
    (parent : MarkedTowerStatStateKey) (input : MarkedTowerStatStateValue) (selectedMask fresh : Nat) (pickedReturn : Bool)
    (labelScale : Int) (cone : LayerConePickerKey×Int) (rows : List (NumericPopulationRow fresh layerOutgoingCellClasses))
    (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatAggregateFreshLoop parent input selectedMask fresh pickedReturn labelScale cone rows prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+
        labelScale*weightedTableObservation (rows.flatMap (fun row => markedTowerStatStageRowJobs fresh pickedReturn cone row
          (numericSequentialMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val)))
          (markedTowerStatAggregateSummaryCensus parent input selectedMask fresh pickedReturn slot observe) := by
  induction rows generalizing prior cache with
  | nil => simp only [markedTowerStatAggregateFreshLoop,List.flatMap_nil,weightedTableObservation,List.map_nil,List.sum_nil,Int.mul_zero,Int.add_zero]
  | cons row rows ih =>
    dsimp only [markedTowerStatAggregateFreshLoop]
    rw [ih,marked_tower_stat_aggregate_ENTIRE_job_loop_observation,marked_tower_refined_source_lower_ENTIRE_multinomial,
      List.flatMap_cons,weighted_table_observation_append,Int.mul_add]
    omega

noncomputable def markedTowerStatAggregateConeLoop (parent : MarkedTowerStatStateKey) (input : MarkedTowerStatStateValue)
    (selectedMask fresh : Nat) (pickedReturn : Bool) (labelScale : Int) :
    FiniteWeightedTable LayerConePickerKey → MarkedTowerStatStateTable → MarkedTowerStatHelperContext →
      MarkedTowerStatStateTable×MarkedTowerStatHelperContext
  | [],prior,cache => (prior,cache)
  | cone::remaining,prior,cache =>
    let comps := markedTowerRefinedSourceLowerCompositions fresh layerOutgoingCellClasses.elements.length cache.helpers.lower.scalar
    let rows := (markedTowerRefinedSourceLowerRows fresh layerOutgoingCellClasses comps.1
      (marked_tower_refined_source_lower_ENTIRE_compositions _ _ cache.helpers.lower.scalar)).map
        (numericCompositionPopulation fresh layerOutgoingCellClasses)
    let run := markedTowerStatAggregateFreshLoop parent input selectedMask fresh pickedReturn labelScale cone rows prior
      (markedTowerStatStageWithScalar cache comps.2)
    markedTowerStatAggregateConeLoop parent input selectedMask fresh pickedReturn labelScale remaining run.1 run.2

theorem marked_tower_stat_aggregate_ENTIRE_cone_loop_observation
    (parent : MarkedTowerStatStateKey) (input : MarkedTowerStatStateValue) (selectedMask fresh : Nat) (pickedReturn : Bool)
    (labelScale : Int) (coneRows : FiniteWeightedTable LayerConePickerKey) (prior : MarkedTowerStatStateTable)
    (cache : MarkedTowerStatHelperContext) (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatAggregateConeLoop parent input selectedMask fresh pickedReturn labelScale coneRows prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+
        labelScale*weightedTableObservation (coneRows.flatMap (fun cone =>
          (numericPopulationRowListing fresh layerOutgoingCellClasses).elements.flatMap (fun row =>
            markedTowerStatStageRowJobs fresh pickedReturn cone row
              (numericSequentialMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val))))
          (markedTowerStatAggregateSummaryCensus parent input selectedMask fresh pickedReturn slot observe) := by
  induction coneRows generalizing prior cache with
  | nil => simp only [markedTowerStatAggregateConeLoop,List.flatMap_nil,weightedTableObservation,List.map_nil,List.sum_nil,Int.mul_zero,Int.add_zero]
  | cons cone rest ih =>
    dsimp only [markedTowerStatAggregateConeLoop]
    rw [ih,marked_tower_stat_aggregate_ENTIRE_fresh_loop_observation,marked_tower_refined_source_lower_ENTIRE_rows,
      List.flatMap_cons,weighted_table_observation_append,Int.mul_add]
    change (_+_)+_=_+(_+_)
    exact Int.add_assoc _ _ _

/-- Entire literal noninitial numeric source stage accepts arbitrary
NINE signed input integers and retains the real interleaved helper state. -/
noncomputable def markedTowerStatAggregateStageCached (parent : MarkedTowerStatStateKey) (input : MarkedTowerStatStateValue)
    (selectedMask fresh : Nat) (pickedReturn : Bool) (labelScale : Int) (plain single late : Nat)
    (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext) :
    MarkedTowerStatStateTable×MarkedTowerStatHelperContext :=
  let coneRows := markedTowerRefinedSourceLowerCones plain single late cache.helpers.lower.scalar
  markedTowerStatAggregateConeLoop parent input selectedMask fresh pickedReturn labelScale coneRows.1 prior
    (markedTowerStatStageWithScalar cache coneRows.2)

theorem marked_tower_stat_aggregate_ENTIRE_stage_observation
    (parent : MarkedTowerStatStateKey) (input : MarkedTowerStatStateValue) (selectedMask fresh : Nat) (pickedReturn : Bool)
    (labelScale : Int) (plain single late : Nat) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatAggregateStageCached parent input selectedMask fresh pickedReturn labelScale plain single late prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+
        labelScale*weightedTableObservation (markedTowerStatNumericJobs plain single late fresh pickedReturn)
          (markedTowerStatAggregateSummaryCensus parent input selectedMask fresh pickedReturn slot observe) := by
  dsimp only [markedTowerStatAggregateStageCached]
  rw [marked_tower_stat_aggregate_ENTIRE_cone_loop_observation,marked_tower_refined_source_lower_ENTIRE_cones,
    marked_tower_stat_stage_ENTIRE_raw_jobs_word]

/-- No stage write discards a live pointed power merely because its
scalar mass vanishes. All loops retain the original dictionary invariant. -/
theorem marked_tower_stat_aggregate_ENTIRE_branch_valid
    (parent : MarkedTowerStatStateKey) (input : MarkedTowerStatStateValue) (selectedMask fresh : Nat) (pickedReturn : Bool)
    (scale : Int) (summary : LayerPlainRegimeSummary) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (valid : MarkedTowerStatStateTableValid prior) :
    MarkedTowerStatStateTableValid
      (markedTowerStatAggregateBranchCached parent input selectedMask fresh pickedReturn scale summary prior cache).1 :=
  marked_tower_stat_state_ENTIRE_rows_valid _ _ _ _ prior valid


theorem marked_tower_stat_aggregate_ENTIRE_job_physical_execution
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass labelScale : Int)
    (jobs : FiniteWeightedTable LayerPlainRegimeSummary) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext) :
    markedTowerStatAggregateJobLoop (markedTowerStatPhysicalStateKey cones frees plan value)
      (markedTowerStatPhysicalStateValue mass frees plan value)
      (markedTowerRefinedSourceDPMaskCode cones.elements (fun c => decide (selected.val (.inl c)))).val
      (selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source))
      (layerSelectionReturnBit plan selected.val) labelScale jobs prior cache=
        markedTowerStatSummaryJobLoop cones frees plan selected value mass labelScale jobs prior cache := by
  induction jobs generalizing prior cache with
  | nil => rfl
  | cons job jobs ih =>
    dsimp only [markedTowerStatAggregateJobLoop,markedTowerStatSummaryJobLoop]
    by_cases zero : labelScale*job.2=0
    · rw [ite_eq_left zero,ite_eq_left zero]
      exact ih _ _
    · rw [ite_eq_right zero,ite_eq_right zero,marked_tower_stat_aggregate_ENTIRE_branch_physical_execution]
      exact ih _ _

theorem marked_tower_stat_aggregate_ENTIRE_fresh_physical_execution
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass labelScale : Int) (cone : LayerConePickerKey×Int)
    (rows : List (NumericPopulationRow (selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source))
      layerOutgoingCellClasses)) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext) :
    markedTowerStatAggregateFreshLoop (markedTowerStatPhysicalStateKey cones frees plan value)
      (markedTowerStatPhysicalStateValue mass frees plan value)
      (markedTowerRefinedSourceDPMaskCode cones.elements (fun c => decide (selected.val (.inl c)))).val
      (selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source))
      (layerSelectionReturnBit plan selected.val) labelScale cone rows prior cache=
        markedTowerStatStageFreshLoop cones frees plan selected value mass labelScale
          (selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source))
          (layerSelectionReturnBit plan selected.val) cone rows prior cache := by
  induction rows generalizing prior cache with
  | nil => rfl
  | cons row rows ih =>
    dsimp only [markedTowerStatAggregateFreshLoop,markedTowerStatStageFreshLoop]
    rw [marked_tower_stat_aggregate_ENTIRE_job_physical_execution]
    exact ih _ _

theorem marked_tower_stat_aggregate_ENTIRE_cone_physical_execution
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass labelScale : Int)
    (coneRows : FiniteWeightedTable LayerConePickerKey) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext) :
    markedTowerStatAggregateConeLoop (markedTowerStatPhysicalStateKey cones frees plan value)
      (markedTowerStatPhysicalStateValue mass frees plan value)
      (markedTowerRefinedSourceDPMaskCode cones.elements (fun c => decide (selected.val (.inl c)))).val
      (selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source))
      (layerSelectionReturnBit plan selected.val) labelScale coneRows prior cache=
        markedTowerStatStageConeLoop cones frees plan selected value mass labelScale
          (selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source))
          (layerSelectionReturnBit plan selected.val) coneRows prior cache := by
  induction coneRows generalizing prior cache with
  | nil => rfl
  | cons cone rest ih =>
    dsimp only [markedTowerStatAggregateConeLoop,markedTowerStatStageConeLoop]
    rw [marked_tower_stat_aggregate_ENTIRE_fresh_physical_execution]
    exact ih _ _

theorem marked_tower_stat_aggregate_ENTIRE_stage_physical_execution
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass labelScale : Int)
    (plain single late : Nat) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext) :
    markedTowerStatAggregateStageCached (markedTowerStatPhysicalStateKey cones frees plan value)
      (markedTowerStatPhysicalStateValue mass frees plan value)
      (markedTowerRefinedSourceDPMaskCode cones.elements (fun c => decide (selected.val (.inl c)))).val
      (selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source))
      (layerSelectionReturnBit plan selected.val) labelScale plain single late prior cache=
        markedTowerStatStageCached cones frees plan selected value mass labelScale plain single late
          (selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source))
          (layerSelectionReturnBit plan selected.val) prior cache := by
  dsimp only [markedTowerStatAggregateStageCached,markedTowerStatStageCached]
  rw [marked_tower_stat_aggregate_ENTIRE_cone_physical_execution]

/-- The actual singleton return population determines the native pr
argument of the generic runtime, independently of degree classes. -/
theorem marked_tower_stat_aggregate_ENTIRE_physical_return_argument
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :
    decide (0<(layerSelectedReturnListing frees plan selected).elements.length)=layerSelectionReturnBit plan selected.val := by
  rw [marked_tower_stat_stage_ENTIRE_return_population_bit]
  cases layerSelectionReturnBit plan selected.val <;> rfl

/-- Load-bearing generic ALL9-input runtime is the actual full
original physical fresh-allocation/regime/source-row census when fed
its genuine graph-derived full key and signed physical payload. The
entire returned cache equality above retains the literal helper history. -/
theorem marked_tower_stat_aggregate_ENTIRE_original_fresh_allocated_stage
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (later : plan.depth≠0) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (returns : LayerReturnCounterInvariant plan value)
    (mass : Int) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatAggregateStageCached (markedTowerStatPhysicalStateKey cones frees plan value)
        (markedTowerStatPhysicalStateValue mass frees plan value)
        (markedTowerRefinedSourceDPMaskCode cones.elements (fun c => decide (base.val (.inl c)))).val
        (selectionSize frees.elements (fun source => base.val (.inr source) ∧ plan.ret≠some source))
        (layerSelectionReturnBit plan base.val)
        (Binomial (layerRefinedProductionCohortSourceListing frees plan .unplaced).elements.length
          (selectionSize frees.elements (fun source => base.val (.inr source) ∧ plan.ret≠some source)))
        (layerConePickerKindCount .plain (layerSelectedConeProfileKinds cones plan base))
        (layerConePickerKindCount .single (layerSelectedConeProfileKinds cones plan base))
        (layerConePickerKindCount .late (layerSelectedConeProfileKinds cones plan base)) prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+
        ((layerFreshSelectionFamilyListing cones frees plan base).elements.map (fun actual =>
          markedTowerStatOriginalSelectedCensus cones frees plan actual.val value mass slot observe)).sum := by
  rw [marked_tower_stat_aggregate_ENTIRE_stage_physical_execution]
  simpa only [layer_regime_fresh_listing_count,marked_tower_stat_aggregate_ENTIRE_physical_return_argument] using
    (marked_tower_stat_stage_ENTIRE_original_fresh_allocated_cached_layer cones frees plan base later value idle returns mass prior cache slot observe)

noncomputable def markedTowerStatAggregateInputSum : List MarkedTowerStatStateValue → MarkedTowerStatStateValue
  | [] => markedTowerStatStateZero
  | input::inputs => markedTowerStatAggregateInputAdd input (markedTowerStatAggregateInputSum inputs)

theorem marked_tower_stat_aggregate_ENTIRE_summary_add
    (parent : MarkedTowerStatStateKey) (first second : MarkedTowerStatStateValue) (selectedMask fresh : Nat)
    (pickedReturn : Bool) (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) (summary : LayerPlainRegimeSummary) :
    markedTowerStatAggregateSummaryCensus parent (markedTowerStatAggregateInputAdd first second) selectedMask fresh pickedReturn slot observe summary=
      markedTowerStatAggregateSummaryCensus parent first selectedMask fresh pickedReturn slot observe summary+
        markedTowerStatAggregateSummaryCensus parent second selectedMask fresh pickedReturn slot observe summary :=
  marked_tower_stat_aggregate_ENTIRE_cached_add parent first second summary markedTowerStatHelperAllCold fresh slot
    (fun key => observe (markedTowerStatAggregateEmit parent selectedMask fresh pickedReturn summary key))

theorem marked_tower_stat_aggregate_ENTIRE_summary_zero
    (parent : MarkedTowerStatStateKey) (selectedMask fresh : Nat) (pickedReturn : Bool)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) (summary : LayerPlainRegimeSummary) :
    markedTowerStatAggregateSummaryCensus parent markedTowerStatStateZero selectedMask fresh pickedReturn slot observe summary=0 := by
  unfold markedTowerStatAggregateSummaryCensus markedTowerStatAggregateBothCached
  dsimp only [markedTowerStatBothCached]
  rw [marked_tower_stat_aggregate_ENTIRE_both_word markedTowerStatStateZero _ _ fresh slot
    (fun key => observe (markedTowerStatAggregateEmit parent selectedMask fresh pickedReturn summary key))]
  have zero (previous old : MarkedTowerStatCategoryKey×MarkedTowerStatPopulationValue) :
      markedTowerStatAggregateMergedValue markedTowerStatStateZero previous old=(0,fun _ => 0) := by
    simp only [markedTowerStatAggregateMergedValue,markedTowerStatStateZero,Int.zero_mul,markedTowerStatPopulationApply,
      sum_map_zero_integer,Int.add_zero]
  simp only [zero,marked_tower_stat_state_ENTIRE_payload_component]
  have component : markedTowerStatValueComponent (markedTowerStatStateSlotInput slot) (0,fun _ => 0)=0 := by
    cases markedTowerStatStateSlotInput slot <;> rfl
  simp only [component,Int.mul_zero,Int.zero_mul,sum_map_zero_integer]

theorem marked_tower_stat_aggregate_ENTIRE_summary_sum
    (parent : MarkedTowerStatStateKey) (inputs : List MarkedTowerStatStateValue) (selectedMask fresh : Nat)
    (pickedReturn : Bool) (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) (summary : LayerPlainRegimeSummary) :
    markedTowerStatAggregateSummaryCensus parent (markedTowerStatAggregateInputSum inputs) selectedMask fresh pickedReturn slot observe summary=
      (inputs.map (fun input => markedTowerStatAggregateSummaryCensus parent input selectedMask fresh pickedReturn slot observe summary)).sum := by
  induction inputs with
  | nil => exact marked_tower_stat_aggregate_ENTIRE_summary_zero _ _ _ _ _ _ _
  | cons input inputs ih =>
    rw [markedTowerStatAggregateInputSum,marked_tower_stat_aggregate_ENTIRE_summary_add,ih,List.map_cons,List.sum_cons]

/-- ENTIRE literal noninitial source stage is additive over every
finite family of arbitrary signed NINE-component input payloads under
the SAME complete source key/job, including mass-zero live vectors. -/
theorem marked_tower_stat_aggregate_ENTIRE_finite_input_stage
    (parent : MarkedTowerStatStateKey) (inputs : List MarkedTowerStatStateValue) (selectedMask fresh : Nat)
    (pickedReturn : Bool) (labelScale : Int) (plain single late : Nat) (prior : MarkedTowerStatStateTable)
    (cache : MarkedTowerStatHelperContext) (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatAggregateStageCached parent (markedTowerStatAggregateInputSum inputs)
        selectedMask fresh pickedReturn labelScale plain single late prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+
        (inputs.map (fun input => markedTowerStatStateObservation slot
          (markedTowerStatAggregateStageCached parent input selectedMask fresh pickedReturn labelScale plain single late
            [] cache).1 observe)).sum := by
  simp only [marked_tower_stat_aggregate_ENTIRE_stage_observation]
  simp only [markedTowerStatStateObservation,List.map_nil,List.sum_nil,Int.zero_add]
  apply congrArg (fun n : Int => markedTowerStatStateObservation slot prior observe+n)
  simp only [weightedTableObservation,marked_tower_stat_aggregate_ENTIRE_summary_sum,←sum_map_mul_left_integer]
  rw [sum_map_exchange_integer]


/-- Full parent key AND literal numeric branch parameters. Physical
prefixes are grouped only when every one of these coordinates agrees. -/
abbrev MarkedTowerStatAggregateSignature := MarkedTowerStatStateKey×Nat×Nat×Bool×Nat×Nat×Nat

noncomputable def markedTowerStatPhysicalStageSignature
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F) : MarkedTowerStatAggregateSignature :=
  (markedTowerStatPhysicalStateKey cones frees plan value,
    (markedTowerRefinedSourceDPMaskCode cones.elements (fun c => decide (selected.val (.inl c)))).val,
    selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source),
    layerSelectionReturnBit plan selected.val,
    layerConePickerKindCount .plain (layerSelectedConeProfileKinds cones plan selected),
    layerConePickerKindCount .single (layerSelectedConeProfileKinds cones plan selected),
    layerConePickerKindCount .late (layerSelectedConeProfileKinds cones plan selected))

/-- The native aggregate call derives its binomial from its OWN full
parent key and actual fresh count, rather than a supplied coefficient. -/
noncomputable def markedTowerStatAggregateSignatureCached (signature : MarkedTowerStatAggregateSignature)
    (input : MarkedTowerStatStateValue) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext) :=
  let (parent,selectedMask,fresh,pickedReturn,plain,single,late) := signature
  markedTowerStatAggregateStageCached parent input selectedMask fresh pickedReturn
    (Binomial parent.2.2.2.2.1 fresh) plain single late prior cache

theorem marked_tower_stat_aggregate_ENTIRE_signature_input_sum
    (signature : MarkedTowerStatAggregateSignature) (inputs : List MarkedTowerStatStateValue)
    (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatAggregateSignatureCached signature (markedTowerStatAggregateInputSum inputs) prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+
        (inputs.map (fun input => markedTowerStatStateObservation slot
          (markedTowerStatAggregateSignatureCached signature input [] cache).1 observe)).sum := by
  rcases signature with ⟨parent,selectedMask,fresh,pickedReturn,plain,single,late⟩
  exact marked_tower_stat_aggregate_ENTIRE_finite_input_stage _ _ _ _ _ _ _ _ _ _ _ _ _

theorem marked_tower_stat_aggregate_ENTIRE_signature_original_census
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (later : plan.depth≠0) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (returns : LayerReturnCounterInvariant plan value)
    (mass : Int) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatAggregateSignatureCached (markedTowerStatPhysicalStageSignature cones frees plan base value)
        (markedTowerStatPhysicalStateValue mass frees plan value) prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+
        ((layerFreshSelectionFamilyListing cones frees plan base).elements.map (fun actual =>
          markedTowerStatOriginalSelectedCensus cones frees plan actual.val value mass slot observe)).sum :=
  marked_tower_stat_aggregate_ENTIRE_original_fresh_allocated_stage cones frees plan base later value idle returns mass prior cache slot observe

/-- Load-bearing arbitrary finite family of ORIGINAL physical prefixes
sharing the complete numeric source branch signature. Their individual
signed physical payloads aggregate into NINE integers; the actual one
aggregate cached stage counts ALL original physical fresh allocations,
enabled signed regimes and source-row configurations of EVERY member.
No scalar division, mass positivity or desired population grammar occurs. -/
theorem marked_tower_stat_aggregate_ENTIRE_original_physical_family
    {H C F : Type} [DecidableEq F] (family : FiniteListing H) (cones : FiniteListing C) (frees : FiniteListing F)
    (plans : H → LayerPrefixPlan C F) (selected : ∀ h,LayerNextSelection (plans h)) (values : H → LayerTrackedValues F)
    (weights : H → Int) (later : ∀ h,(plans h).depth≠0)
    (idle : ∀ h,LayerIdleSourceCounterInvariant (plans h) (values h))
    (returns : ∀ h,LayerReturnCounterInvariant (plans h) (values h))
    (signature : MarkedTowerStatAggregateSignature)
    (same : ∀ h,markedTowerStatPhysicalStageSignature cones frees (plans h) (selected h) (values h)=signature)
    (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatAggregateSignatureCached signature
        (markedTowerStatAggregateInputSum (family.elements.map (fun h =>
          markedTowerStatPhysicalStateValue (weights h) frees (plans h) (values h)))) prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+
        (family.elements.map (fun h =>
          ((layerFreshSelectionFamilyListing cones frees (plans h) (selected h)).elements.map (fun actual =>
            markedTowerStatOriginalSelectedCensus cones frees (plans h) actual.val (values h) (weights h) slot observe)).sum)).sum := by
  rw [marked_tower_stat_aggregate_ENTIRE_signature_input_sum,List.map_map]
  apply congrArg (fun n : Int => markedTowerStatStateObservation slot prior observe+n)
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  have original := marked_tower_stat_aggregate_ENTIRE_signature_original_census cones frees (plans h) (selected h) (later h)
    (values h) (idle h) (returns h) (weights h) [] cache slot observe
  rw [same h] at original
  simpa only [Function.comp_def,markedTowerStatStateObservation,List.map_nil,List.sum_nil,Int.zero_add] using original

theorem marked_tower_stat_aggregate_ENTIRE_job_loop_valid
    (parent : MarkedTowerStatStateKey) (input : MarkedTowerStatStateValue) (selectedMask fresh : Nat) (pickedReturn : Bool)
    (labelScale : Int) (jobs : FiniteWeightedTable LayerPlainRegimeSummary) (prior : MarkedTowerStatStateTable)
    (cache : MarkedTowerStatHelperContext) (valid : MarkedTowerStatStateTableValid prior) :
    MarkedTowerStatStateTableValid
      (markedTowerStatAggregateJobLoop parent input selectedMask fresh pickedReturn labelScale jobs prior cache).1 := by
  induction jobs generalizing prior cache with
  | nil => exact valid
  | cons job jobs ih =>
    dsimp only [markedTowerStatAggregateJobLoop]
    split
    · exact ih prior cache valid
    · exact ih _ _ (marked_tower_stat_aggregate_ENTIRE_branch_valid _ _ _ _ _ _ _ _ _ valid)

theorem marked_tower_stat_aggregate_ENTIRE_fresh_loop_valid
    (parent : MarkedTowerStatStateKey) (input : MarkedTowerStatStateValue) (selectedMask fresh : Nat) (pickedReturn : Bool)
    (labelScale : Int) (cone : LayerConePickerKey×Int) (rows : List (NumericPopulationRow fresh layerOutgoingCellClasses))
    (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext) (valid : MarkedTowerStatStateTableValid prior) :
    MarkedTowerStatStateTableValid
      (markedTowerStatAggregateFreshLoop parent input selectedMask fresh pickedReturn labelScale cone rows prior cache).1 := by
  induction rows generalizing prior cache with
  | nil => exact valid
  | cons row rows ih => exact ih _ _ (marked_tower_stat_aggregate_ENTIRE_job_loop_valid _ _ _ _ _ _ _ _ _ valid)

theorem marked_tower_stat_aggregate_ENTIRE_cone_loop_valid
    (parent : MarkedTowerStatStateKey) (input : MarkedTowerStatStateValue) (selectedMask fresh : Nat) (pickedReturn : Bool)
    (labelScale : Int) (coneRows : FiniteWeightedTable LayerConePickerKey) (prior : MarkedTowerStatStateTable)
    (cache : MarkedTowerStatHelperContext) (valid : MarkedTowerStatStateTableValid prior) :
    MarkedTowerStatStateTableValid
      (markedTowerStatAggregateConeLoop parent input selectedMask fresh pickedReturn labelScale coneRows prior cache).1 := by
  induction coneRows generalizing prior cache with
  | nil => exact valid
  | cons cone rest ih => exact ih _ _ (marked_tower_stat_aggregate_ENTIRE_fresh_loop_valid _ _ _ _ _ _ _ _ _ _ valid)

theorem marked_tower_stat_aggregate_ENTIRE_stage_valid
    (parent : MarkedTowerStatStateKey) (input : MarkedTowerStatStateValue) (selectedMask fresh : Nat) (pickedReturn : Bool)
    (labelScale : Int) (plain single late : Nat) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (valid : MarkedTowerStatStateTableValid prior) :
    MarkedTowerStatStateTableValid
      (markedTowerStatAggregateStageCached parent input selectedMask fresh pickedReturn labelScale plain single late prior cache).1 :=
  marked_tower_stat_aggregate_ENTIRE_cone_loop_valid _ _ _ _ _ _ _ _ _ valid


/-- The stored aggregate is exactly the signed sum in EACH original
mass/power coordinate, even when only its mass coordinate cancels. -/
theorem marked_tower_stat_aggregate_ENTIRE_input_sum_components
    (inputs : List MarkedTowerStatStateValue) (slot : MarkedTowerStatStateSlot) :
    markedTowerStatStateComponent slot (markedTowerStatAggregateInputSum inputs)=
      (inputs.map (markedTowerStatStateComponent slot)).sum := by
  induction inputs with
  | nil =>
    cases slot with
    | none => rfl
    | some pair => rcases pair with ⟨side,output⟩;cases side <;> rfl
  | cons input inputs ih =>
    rw [markedTowerStatAggregateInputSum,markedTowerStatAggregateInputAdd,marked_tower_stat_state_ENTIRE_merge_component,
      Int.one_mul,ih,List.map_cons,List.sum_cons]

end ReducibleFlow.Formal

-- FR646: literal first/no-prev/candidate schedule and whole original key/focus/record family aggregation.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Original physical cone coordinate read by the source integer mask. -/
noncomputable def markedTowerStatDecodeMask {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (mask : Nat) (cone : C) : Bool := mask.testBit (cones.elements.idxOf cone)

theorem marked_tower_stat_key_ENTIRE_decode_physical_mask
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (bits : C → Bool) :
    markedTowerStatDecodeMask cones (markedTowerRefinedSourceDPMaskCode cones.elements bits).val=bits := by
  funext cone
  have inverse := congrFun (marked_tower_refined_source_dp_ENTIRE_mask_word_inverse cones.elements
    ⟨bits,fun c _ => cones.complete c⟩) cone
  simpa only [markedTowerStatDecodeMask,markedTowerRefinedSourceDPMask,ite_eq_left (cones.complete cone)] using inverse

/-- Full parent key determines the selection-cache data. Older degree
positivity is grouped only AFTER counting both independent return-shot classes. -/
noncomputable def markedTowerStatKeyPlainCache {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (key : MarkedTowerStatStateKey) : LayerPlainProductionCacheData C :=
  let (previousMask,olderMask,previous,older,unplaced,rstat,_d,_rin,_rd) := key
  { previousCones:=markedTowerStatDecodeMask cones previousMask
    olderCones:=markedTowerStatDecodeMask cones olderMask
    previousPhysical:=previous.1+previous.2.1+previous.2.2.1+previous.2.2.2
    olderPhysical:=fun positive => if positive then older.2.1+older.2.2.2 else older.1+older.2.2.1
    unplacedPhysical:=unplaced
    returnStatus:=rstat }

/-- Exact two-class old physical populations derived from ALL4
original statistical populations, with both shot populations retained. -/
theorem marked_tower_stat_key_ENTIRE_physical_plain_counts
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (cohort : LayerPlacementCohort) (positive : Bool) :
    layerPlainPhysicalPopulation (layerPlainCountStateOfPlan frees plan value) cohort positive=
      markedTowerStatCohortCounts frees plan value cohort (if positive then 1 else 0)+
        markedTowerStatCohortCounts frees plan value cohort (if positive then 3 else 2) := by
  rw [layer_refined_production_plain_physical_population]
  let sources := layerRefinedProductionCohortSourceListing frees plan cohort
  have split := selection_size_test_partition sources.elements
    (fun source => layerDegreePositiveBit (value.degree source.val)=positive)
    (fun source => (layerRefinedProductionTrackedSourceTag value source.val).2=true)
  have low : (fun source : {f // LayerRefinedProductionCohortSource plan cohort f} =>
      ¬(layerRefinedProductionTrackedSourceTag value source.val).2=true ∧ layerDegreePositiveBit (value.degree source.val)=positive)=
      (fun source => markedTowerStatInputCategory (layerRefinedProductionTrackedSourceTag value source.val)=(if positive then 1 else 0)) := by
    funext source
    apply propext
    by_cases zero : value.degree source.val=0
    all_goals cases shot : decide (value.returnShots source.val≠0) <;> cases positive <;>
      simp [layerRefinedProductionTrackedSourceTag,markedTowerStatInputCategory,markedTowerStatCategoryIndex,
        layerDegreePositiveBit,bitValue,zero,shot]
  have high : (fun source : {f // LayerRefinedProductionCohortSource plan cohort f} =>
      (layerRefinedProductionTrackedSourceTag value source.val).2=true ∧ layerDegreePositiveBit (value.degree source.val)=positive)=
      (fun source => markedTowerStatInputCategory (layerRefinedProductionTrackedSourceTag value source.val)=(if positive then 3 else 2)) := by
    funext source
    apply propext
    by_cases zero : value.degree source.val=0
    all_goals cases shot : decide (value.returnShots source.val≠0) <;> cases positive <;>
      simp [layerRefinedProductionTrackedSourceTag,markedTowerStatInputCategory,markedTowerStatCategoryIndex,
        layerDegreePositiveBit,bitValue,zero,shot]
  rw [low,high] at split
  exact split

/-- Complete original physical prefix -> its key-only source selection
projection. Idle/newest-zero facts are genuine raw-prefix invariants;
older source degrees and independent shot classes remain unrestricted. -/
theorem marked_tower_stat_key_ENTIRE_original_plain_projection
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (previousZero : LayerRefinedProductionPreviousZero plan value) :
    markedTowerStatKeyPlainCache cones (markedTowerStatPhysicalStateKey cones frees plan value)=
      layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value) := by
  apply layer_plain_cache_data_ext
  · exact marked_tower_stat_key_ENTIRE_decode_physical_mask cones _
  · exact marked_tower_stat_key_ENTIRE_decode_physical_mask cones _
  · change markedTowerStatCohortCounts frees plan value .previous 0+markedTowerStatCohortCounts frees plan value .previous 1+
      markedTowerStatCohortCounts frees plan value .previous 2+markedTowerStatCohortCounts frees plan value .previous 3=
        layerPlainPhysicalPopulation (layerPlainCountStateOfPlan frees plan value) .previous false
    rw [marked_tower_stat_prefix_ENTIRE_cohort_total,
      layer_refined_production_plain_zero_cohort_population frees plan value .previous
        (fun source member => (previousZero source member.2).1)]
  · funext positive
    dsimp only [markedTowerStatKeyPlainCache,markedTowerStatPhysicalStateKey,layerPlainProductionCacheData,markedTowerStatFourWrite]
    cases positive with
    | false => exact (marked_tower_stat_key_ENTIRE_physical_plain_counts frees plan value .older false).symm
    | true => exact (marked_tower_stat_key_ENTIRE_physical_plain_counts frees plan value .older true).symm
  · change (layerRefinedProductionCohortSourceListing frees plan .unplaced).elements.length=
      layerPlainPhysicalPopulation (layerPlainCountStateOfPlan frees plan value) .unplaced false
    exact (layer_refined_production_plain_zero_cohort_population frees plan value .unplaced
      (fun source member => (idle source (Or.inl ((layer_placement_cohort_unplaced plan (.inr source)).mp member.2))).1)).symm
  · dsimp only [markedTowerStatKeyPlainCache,markedTowerStatPhysicalStateKey,layerPlainProductionCacheData]
    exact (layer_refined_production_plain_literal_return_status frees plan value idle).symm

/-- Value-level source record keeps the actual complete cone word,
fresh count and separate return bit, erasing only its Fin bound proof. -/
def markedTowerStatRecordWords {C : Type} {cache : LayerPlainProductionCacheData C}
    (records : List (LayerPlainProductionRawRecord cache)) : List ((C → Bool)×Nat×Bool) :=
  records.map (fun record => (record.1.1,record.2.val,record.1.2))

/-- Direct key-only entry to the protected source candidate/mask/kf/pr
schedule, with its full actual cone/focus and physical label populations. -/
noncomputable def markedTowerStatKeyRecords {C : Type} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (key : MarkedTowerStatStateKey) :=
  markedTowerStatRecordWords (markedTowerPlainSourceDPRecords cones focus (markedTowerStatKeyPlainCache cones key))

theorem marked_tower_stat_key_ENTIRE_original_records
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (previousZero : LayerRefinedProductionPreviousZero plan value) :
    markedTowerStatKeyRecords cones plan.focus (markedTowerStatPhysicalStateKey cones frees plan value)=
      markedTowerStatRecordWords
        (markedTowerPlainSourceDPRecords cones plan.focus (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value))) :=
  congrArg (fun cache => markedTowerStatRecordWords (markedTowerPlainSourceDPRecords cones plan.focus cache))
    (marked_tower_stat_key_ENTIRE_original_plain_projection cones frees plan value idle previousZero)


/-- Source packed OR is zero iff BOTH original cone words are empty. -/
theorem marked_tower_stat_key_ENTIRE_physical_masks_empty
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (first second : C → Bool) :
    ((markedTowerRefinedSourceDPMaskCode cones.elements first).val |||
      (markedTowerRefinedSourceDPMaskCode cones.elements second).val)=0 ↔
      ∀ c,first c=false ∧ second c=false := by
  rw [←marked_tower_stat_stage_ENTIRE_mask_or]
  constructor
  · intro zero c
    have point := congrArg (fun mask => markedTowerStatDecodeMask cones mask c) zero
    rw [congrFun (marked_tower_stat_key_ENTIRE_decode_physical_mask cones (fun c => first c || second c)) c] at point
    exact Bool.or_eq_false_iff.mp (by simpa only [markedTowerStatDecodeMask,Nat.zero_testBit] using point)
  · intro empty
    have masks : (fun c => first c || second c)=(fun _ => false) :=
      funext (fun c => Bool.or_eq_false_iff.mpr (empty c))
    rw [masks,marked_tower_stat_initial_ENTIRE_empty_mask]

theorem marked_tower_stat_key_ENTIRE_any_word_empty (counts : MarkedTowerStatCountWord) :
    markedTowerStatCountWordAny counts=false ↔ counts.1+counts.2.1+counts.2.2.1+counts.2.2.2=0 := by
  dsimp only [markedTowerStatCountWordAny]
  simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not,not_not]
  omega

/-- Literal numeric first predicate agrees with the protected selection
schedule on EVERY independently encoded cone word and four-population key. -/
theorem marked_tower_stat_key_ENTIRE_first_word_projection
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (previousMask olderMask : C → Bool)
    (previous older : MarkedTowerStatCountWord) (unplaced rstat d rin rd : Nat) :
    markedTowerStatFirstWord (markedTowerRefinedSourceDPMaskCode cones.elements previousMask).val
      (markedTowerRefinedSourceDPMaskCode cones.elements olderMask).val previous older rstat=
      markedTowerPlainSourceDPFirst cones (markedTowerStatKeyPlainCache cones
        ((markedTowerRefinedSourceDPMaskCode cones.elements previousMask).val,
          (markedTowerRefinedSourceDPMaskCode cones.elements olderMask).val,previous,older,unplaced,rstat,d,rin,rd)) := by
  dsimp only [markedTowerStatKeyPlainCache]
  rw [marked_tower_stat_key_ENTIRE_decode_physical_mask,marked_tower_stat_key_ENTIRE_decode_physical_mask]
  apply Bool.eq_iff_iff.mpr
  rw [marked_tower_plain_source_dp_ENTIRE_first_iff,marked_tower_plain_source_dp_ENTIRE_class_list_empty]
  dsimp only [markedTowerStatFirstWord]
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,marked_tower_stat_key_ENTIRE_any_word_empty]
  rw [marked_tower_stat_key_ENTIRE_physical_masks_empty]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  constructor
  · rintro ⟨masks,prev,old,ret⟩
    exact ⟨masks,prev,⟨by omega,by omega⟩,ret⟩
  · rintro ⟨masks,prev,⟨oldZero,oldPositive⟩,ret⟩
    exact ⟨masks,prev,by omega,ret⟩

noncomputable def markedTowerStatKeyFirst (key : MarkedTowerStatStateKey) : Bool :=
  markedTowerStatFirstWord key.1 key.2.1 key.2.2.1 key.2.2.2.1 key.2.2.2.2.2.1

noncomputable def markedTowerStatKeyNoPrevious (key : MarkedTowerStatStateKey) : Bool :=
  markedTowerStatNoPreviousWord (markedTowerStatKeyFirst key) key.2.2.1

theorem marked_tower_stat_key_ENTIRE_original_first_projection
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) :
    markedTowerStatKeyFirst (markedTowerStatPhysicalStateKey cones frees plan value)=
      markedTowerPlainSourceDPFirst cones (markedTowerStatKeyPlainCache cones (markedTowerStatPhysicalStateKey cones frees plan value)) :=
  marked_tower_stat_key_ENTIRE_first_word_projection cones _ _ _ _ _ _ _ _ _

/-- Original idle/newest invariants imply the ordinary selection guard.
No arbitrary older degree or independent shot population is discarded. -/
theorem marked_tower_stat_key_ENTIRE_original_population_guard
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (previousZero : LayerRefinedProductionPreviousZero plan value) :
    LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan value).populations := by
  intro tag positive forbidden
  obtain ⟨source,same⟩ := finite_tag_positive_fiber_witness frees
    (layerFreeCohortValueTag plan (fun item => layerDegreePositiveBit (value.degree item))) tag positive
  have cohort := congrArg (fun output : LayerPlainMergedSourceTag => output.1.1) same
  have marker := congrArg (fun output : LayerPlainMergedSourceTag => output.1.2) same
  have bit := congrArg (fun output : LayerPlainMergedSourceTag => output.2) same
  have zero : value.degree source=0 := by
    rcases forbidden with unplaced | previous | virtual
    · exact (idle source (Or.inl ((layer_placement_cohort_unplaced plan (.inr source)).mp (cohort.trans unplaced)))).1
    · exact (previousZero source (cohort.trans previous)).1
    · exact (idle source (Or.inr (of_decide_eq_true (marker.trans virtual)))).1
  change layerDegreePositiveBit (value.degree source)=tag.2 at bit
  rw [zero] at bit
  exact bit.symm

/-- The source's actual numeric first test recognizes EXACT original
zero depth on every genuinely occupied raw prefix. Artificial empty
historical layers are excluded by the already-proved reachability invariant. -/
theorem marked_tower_stat_key_ENTIRE_original_first_iff
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (previousZero : LayerRefinedProductionPreviousZero plan value)
    (occupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan value)) :
    markedTowerStatKeyFirst (markedTowerStatPhysicalStateKey cones frees plan value)=true ↔ plan.depth=0 := by
  rw [marked_tower_stat_key_ENTIRE_original_first_projection,
    marked_tower_stat_key_ENTIRE_original_plain_projection cones frees plan value idle previousZero,
    marked_tower_plain_source_dp_ENTIRE_first_native,layer_plain_cache_first_check_iff,
    layer_plain_actual_cache_first _ (marked_tower_stat_key_ENTIRE_original_population_guard frees plan value idle previousZero)]
  exact layer_plain_production_first_iff _ (marked_tower_stat_key_ENTIRE_original_population_guard frees plan value idle previousZero) occupied

/-- Full key and original focus determine all selected cone profile
kinds; the fresh physical source labels are never examined. -/
noncomputable def markedTowerStatKeyConeKinds {C : Type} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (key : MarkedTowerStatStateKey) (selectedMask : Nat) : List LayerConePickerKind :=
  layerPlainProductionCacheConeKinds cones focus (markedTowerStatKeyPlainCache cones key)
    (markedTowerStatDecodeMask cones selectedMask)

theorem marked_tower_stat_key_ENTIRE_original_cone_kinds
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (previousZero : LayerRefinedProductionPreviousZero plan value) :
    markedTowerStatKeyConeKinds cones plan.focus (markedTowerStatPhysicalStateKey cones frees plan value)
      (markedTowerRefinedSourceDPMaskCode cones.elements (fun c => decide (selected.val (.inl c)))).val=
      layerSelectedConeProfileKinds cones plan selected := by
  unfold markedTowerStatKeyConeKinds
  rw [marked_tower_stat_key_ENTIRE_original_plain_projection cones frees plan value idle previousZero,
    marked_tower_stat_key_ENTIRE_decode_physical_mask]
  have kinds : layerSelectedConeProfileKinds cones plan selected=
      ((layerSelectedConePickerListing cones plan selected).elements.map
        (fun c => layerPlainProductionCacheConeKind cones plan.focus
          (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)) c.val)) := by
    apply List.map_congr_left
    intro c _
    exact (layer_plain_cache_cone_kind_exact cones (layerPlainCountStateOfPlan frees plan value) c.val).symm
  rw [kinds]
  have values := congrArg (fun entries : List C => entries.map
    (layerPlainProductionCacheConeKind cones plan.focus (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value))))
    (subtype_listing_values cones (fun c => selected.val (.inl c)))
  rw [List.map_map] at values
  simp only [Function.comp_def] at values
  exact values.symm


theorem marked_tower_stat_key_ENTIRE_not_any_word (counts : MarkedTowerStatCountWord) :
    (!markedTowerStatCountWordAny counts)=decide (counts.1+counts.2.1+counts.2.2.1+counts.2.2.2=0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_true_eq]
  exact marked_tower_stat_key_ENTIRE_any_word_empty counts

theorem marked_tower_stat_key_ENTIRE_previous_count_test
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (key : MarkedTowerStatStateKey) :
    (!markedTowerStatCountWordAny key.2.2.1)=decide ((markedTowerStatKeyPlainCache cones key).previousPhysical=0) := by
  rcases key with ⟨previousMask,olderMask,previous,older,unplaced,rstat,d,rin,rd⟩
  exact marked_tower_stat_key_ENTIRE_not_any_word previous

/-- Exact same no-previous filter controls source cands, kfmax and pr. -/
theorem marked_tower_stat_key_ENTIRE_original_no_previous_projection
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) :
    markedTowerStatKeyNoPrevious (markedTowerStatPhysicalStateKey cones frees plan value)=
      markedTowerPlainSourceDPNoPrevious cones (markedTowerStatKeyPlainCache cones (markedTowerStatPhysicalStateKey cones frees plan value)) := by
  unfold markedTowerStatKeyNoPrevious markedTowerStatNoPreviousWord markedTowerPlainSourceDPNoPrevious
  rw [marked_tower_stat_key_ENTIRE_original_first_projection,
    marked_tower_stat_key_ENTIRE_previous_count_test cones (markedTowerStatPhysicalStateKey cones frees plan value)]

abbrev MarkedTowerStatKeyRecord := Nat×Nat×Bool

/-- Pack the exact source record word into its global selected-cone
integer mask, preserving the original scbits/kf/pr iteration order. -/
noncomputable def markedTowerStatKeyNumericRecords {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (key : MarkedTowerStatStateKey) : List MarkedTowerStatKeyRecord :=
  (markedTowerStatKeyRecords cones focus key).map (fun word =>
    ((markedTowerRefinedSourceDPMaskCode cones.elements word.1).val,word.2.1,word.2.2))

noncomputable def markedTowerStatPhysicalKeyRecord
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) : MarkedTowerStatKeyRecord :=
  ((markedTowerRefinedSourceDPMaskCode cones.elements (fun c => decide (selected.val (.inl c)))).val,
    selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source),
    layerSelectionReturnBit plan selected.val)

/-- Every numeric stage parameter is computed from ONLY the full
parent source key, fixed focus and selected native mask/kf/pr record. -/
noncomputable def markedTowerStatKeyStageSignature {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (key : MarkedTowerStatStateKey)
    (record : MarkedTowerStatKeyRecord) : MarkedTowerStatAggregateSignature :=
  let kinds := markedTowerStatKeyConeKinds cones focus key record.1
  (key,record.1,record.2.1,record.2.2,layerConePickerKindCount .plain kinds,
    layerConePickerKindCount .single kinds,layerConePickerKindCount .late kinds)

/-- Derive the ENTIRE signature equality from original physical key
and native record coordinates. No cone-profile-count equality is assumed. -/
theorem marked_tower_stat_key_ENTIRE_original_signature_factor
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (previousZero : LayerRefinedProductionPreviousZero plan value) :
    markedTowerStatKeyStageSignature cones plan.focus (markedTowerStatPhysicalStateKey cones frees plan value)
      (markedTowerStatPhysicalKeyRecord cones frees plan selected)=
        markedTowerStatPhysicalStageSignature cones frees plan selected value := by
  unfold markedTowerStatKeyStageSignature markedTowerStatPhysicalKeyRecord markedTowerStatPhysicalStageSignature
  dsimp only
  rw [marked_tower_stat_key_ENTIRE_original_cone_kinds cones frees plan selected value idle previousZero]

noncomputable def markedTowerStatKeyBranchCached {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (key : MarkedTowerStatStateKey) (record : MarkedTowerStatKeyRecord)
    (input : MarkedTowerStatStateValue) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext) :=
  markedTowerStatAggregateSignatureCached (markedTowerStatKeyStageSignature cones focus key record) input prior cache

/-- Key/focus/record-only runtime counts the COMPLETE original graph
next-selection fiber; no physical plan/value is passed to the runtime. -/
theorem marked_tower_stat_key_ENTIRE_original_branch_execution
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (later : plan.depth≠0) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (previousZero : LayerRefinedProductionPreviousZero plan value)
    (returns : LayerReturnCounterInvariant plan value) (mass : Int)
    (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatKeyBranchCached cones plan.focus (markedTowerStatPhysicalStateKey cones frees plan value)
        (markedTowerStatPhysicalKeyRecord cones frees plan base) (markedTowerStatPhysicalStateValue mass frees plan value) prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+
        ((layerFreshSelectionFamilyListing cones frees plan base).elements.map (fun actual =>
          markedTowerStatOriginalSelectedCensus cones frees plan actual.val value mass slot observe)).sum := by
  unfold markedTowerStatKeyBranchCached
  rw [marked_tower_stat_key_ENTIRE_original_signature_factor cones frees plan base value idle previousZero]
  exact marked_tower_stat_aggregate_ENTIRE_signature_original_census cones frees plan base later value idle returns mass prior cache slot observe

/-- Load-bearing whole original physical-prefix FAMILY aggregation
using ONLY equality of full parent key, fixed focus and actual native
selection record. All three cone-profile populations and the complete
stage signature are DERIVED, removing the earlier signature premise. -/
theorem marked_tower_stat_key_ENTIRE_original_parent_record_family
    {H C F : Type} [DecidableEq C] [DecidableEq F] (family : FiniteListing H) (cones : FiniteListing C) (frees : FiniteListing F)
    (plans : H → LayerPrefixPlan C F) (selected : ∀ h,LayerNextSelection (plans h)) (values : H → LayerTrackedValues F)
    (weights : H → Int) (later : ∀ h,(plans h).depth≠0)
    (idle : ∀ h,LayerIdleSourceCounterInvariant (plans h) (values h))
    (previousZero : ∀ h,LayerRefinedProductionPreviousZero (plans h) (values h))
    (returns : ∀ h,LayerReturnCounterInvariant (plans h) (values h))
    (focus : C → Option C) (key : MarkedTowerStatStateKey) (record : MarkedTowerStatKeyRecord)
    (sameFocus : ∀ h,(plans h).focus=focus)
    (sameKey : ∀ h,markedTowerStatPhysicalStateKey cones frees (plans h) (values h)=key)
    (sameRecord : ∀ h,markedTowerStatPhysicalKeyRecord cones frees (plans h) (selected h)=record)
    (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatKeyBranchCached cones focus key record
        (markedTowerStatAggregateInputSum (family.elements.map (fun h =>
          markedTowerStatPhysicalStateValue (weights h) frees (plans h) (values h)))) prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+
        (family.elements.map (fun h =>
          ((layerFreshSelectionFamilyListing cones frees (plans h) (selected h)).elements.map (fun actual =>
            markedTowerStatOriginalSelectedCensus cones frees (plans h) actual.val (values h) (weights h) slot observe)).sum)).sum := by
  have signatures : ∀ h,markedTowerStatPhysicalStageSignature cones frees (plans h) (selected h) (values h)=
      markedTowerStatKeyStageSignature cones focus key record := by
    intro h
    rw [←marked_tower_stat_key_ENTIRE_original_signature_factor cones frees (plans h) (selected h) (values h) (idle h) (previousZero h),
      sameFocus h,sameKey h,sameRecord h]
  exact marked_tower_stat_aggregate_ENTIRE_original_physical_family family cones frees plans selected values weights later idle returns
    (markedTowerStatKeyStageSignature cones focus key record) signatures prior cache slot observe


/-- Literal statistical candidate scan with the source numeric
first/no-previous test, not a supplied physical phase predicate. -/
noncomputable def markedTowerStatNativeCandidates {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (key : MarkedTowerStatStateKey) : List C :=
  let cache := markedTowerStatKeyPlainCache cones key
  cones.elements.filter (fun target =>
    decide (cache.previousCones target=false ∧ cache.olderCones target=false) &&
      (cones.elements.all (fun a => decide (focus a=some target → cache.previousCones a=true ∨ cache.olderCones a=true)) &&
        (!markedTowerStatKeyNoPrevious key || layerPlainProductionForcedPreviousCheck cones focus cache target)))

noncomputable def markedTowerStatNativeFreshMax {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (key : MarkedTowerStatStateKey) : Nat :=
  if markedTowerStatKeyNoPrevious key then 0 else (markedTowerStatKeyPlainCache cones key).unplacedPhysical

noncomputable def markedTowerStatNativeReturnBits {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (key : MarkedTowerStatStateKey) : List Bool :=
  if (markedTowerStatKeyPlainCache cones key).returnStatus=1 ∧ markedTowerStatKeyNoPrevious key=false
    then [false,true] else [false]

/-- Actual source scbits -> kf -> pr loop, before empty/initial skips. -/
noncomputable def markedTowerStatNativeRawWords {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (key : MarkedTowerStatStateKey) : List ((C → Bool)×Nat×Bool) :=
  let candidates := markedTowerStatNativeCandidates cones focus key
  (finListing (2^candidates.length)).elements.flatMap (fun mask =>
    (finListing (markedTowerStatNativeFreshMax cones key+1)).elements.flatMap (fun fresh =>
      (markedTowerStatNativeReturnBits cones key).map (fun pickedReturn =>
        (markedTowerRefinedSourceDPMask candidates mask,fresh.val,pickedReturn))))

noncomputable def markedTowerStatNativeWordCheck {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (key : MarkedTowerStatStateKey) (word : (C → Bool)×Nat×Bool) : Bool :=
  (cones.elements.any word.1 || (word.2.2 || decide (0<word.2.1))) &&
    (if markedTowerStatKeyFirst key then
      cones.elements.all (fun target => !word.1 target || cones.elements.all (fun a => decide (focus a≠some target)))
    else true)

/-- ENTIRE actual numeric source record word, retaining mask/fresh/pr
order, nonempty skip and literal first-layer focus-predecessor skip. -/
noncomputable def markedTowerStatNativeRecords {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (key : MarkedTowerStatStateKey) : List MarkedTowerStatKeyRecord :=
  ((markedTowerStatNativeRawWords cones focus key).filter (markedTowerStatNativeWordCheck cones focus key)).map (fun word =>
    ((markedTowerRefinedSourceDPMaskCode cones.elements word.1).val,word.2.1,word.2.2))

/-- The actual key-only candidate/rectangle population is the entire
protected source schedule, BEFORE any graph-census substitution. -/
theorem marked_tower_stat_key_ENTIRE_original_native_raw_word
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) :
    markedTowerStatNativeRawWords cones plan.focus (markedTowerStatPhysicalStateKey cones frees plan value)=
      markedTowerStatRecordWords (markedTowerPlainSourceDPRawRecords cones plan.focus
        (markedTowerStatKeyPlainCache cones (markedTowerStatPhysicalStateKey cones frees plan value))) := by
  have candidates : markedTowerStatNativeCandidates cones plan.focus (markedTowerStatPhysicalStateKey cones frees plan value)=
      markedTowerPlainSourceDPCandidates cones plan.focus
        (markedTowerStatKeyPlainCache cones (markedTowerStatPhysicalStateKey cones frees plan value)) := by
    unfold markedTowerStatNativeCandidates markedTowerPlainSourceDPCandidates markedTowerPlainSourceDPCandidateCheck
    rw [marked_tower_stat_key_ENTIRE_original_no_previous_projection]
  have fresh : markedTowerStatNativeFreshMax cones (markedTowerStatPhysicalStateKey cones frees plan value)=
      markedTowerPlainSourceDPFreshMax cones (markedTowerStatKeyPlainCache cones (markedTowerStatPhysicalStateKey cones frees plan value)) := by
    unfold markedTowerStatNativeFreshMax markedTowerPlainSourceDPFreshMax
    rw [marked_tower_stat_key_ENTIRE_original_no_previous_projection]
  have returns : markedTowerStatNativeReturnBits cones (markedTowerStatPhysicalStateKey cones frees plan value)=
      markedTowerPlainSourceDPReturnBits cones (markedTowerStatKeyPlainCache cones (markedTowerStatPhysicalStateKey cones frees plan value)) := by
    unfold markedTowerStatNativeReturnBits markedTowerPlainSourceDPReturnBits
    rw [marked_tower_stat_key_ENTIRE_original_no_previous_projection]
  rw [markedTowerStatNativeRawWords,candidates,fresh,returns,markedTowerStatRecordWords,
    marked_tower_plain_source_dp_ENTIRE_raw_record_loop_order]
  simp only [List.map_flatMap,List.map_map,Function.comp_def]

/-- ENTIRE literal statistical source schedule agrees in exact ORDER
and multiplicity with the protected original finite fed/legal record
stock, using the numeric first/no-prev predicates derived above. -/
theorem marked_tower_stat_key_ENTIRE_original_native_schedule
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) :
    markedTowerStatNativeRecords cones plan.focus (markedTowerStatPhysicalStateKey cones frees plan value)=
      markedTowerStatKeyNumericRecords cones plan.focus (markedTowerStatPhysicalStateKey cones frees plan value) := by
  unfold markedTowerStatNativeRecords markedTowerStatKeyNumericRecords markedTowerStatKeyRecords
  rw [marked_tower_stat_key_ENTIRE_original_native_raw_word]
  apply congrArg (fun words : List ((C → Bool)×Nat×Bool) => words.map
    (fun word => ((markedTowerRefinedSourceDPMaskCode cones.elements word.1).val,word.2.1,word.2.2)))
  unfold markedTowerStatRecordWords markedTowerPlainSourceDPRecords
  rw [List.filter_map]
  apply congrArg (List.map (fun record : LayerPlainProductionRawRecord
    (markedTowerStatKeyPlainCache cones (markedTowerStatPhysicalStateKey cones frees plan value)) => (record.1.1,record.2.val,record.1.2)))
  apply congrArg (fun test => (markedTowerPlainSourceDPRawRecords cones plan.focus
    (markedTowerStatKeyPlainCache cones (markedTowerStatPhysicalStateKey cones frees plan value))).filter test)
  funext record
  dsimp only [Function.comp_def,markedTowerStatNativeWordCheck,markedTowerPlainSourceDPNonemptyCheck,markedTowerPlainSourceDPInitialCheck]
  rw [marked_tower_stat_key_ENTIRE_original_first_projection]


/-- ENTIRE literal statistical source scan is exactly the ORIGINAL
physical-prefix fed/legal record stock, with its original order retained. -/
theorem marked_tower_stat_key_ENTIRE_original_native_records
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (previousZero : LayerRefinedProductionPreviousZero plan value) :
    markedTowerStatNativeRecords cones plan.focus (markedTowerStatPhysicalStateKey cones frees plan value)=
      (markedTowerStatRecordWords
        (markedTowerPlainSourceDPRecords cones plan.focus (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)))).map
          (fun word => ((markedTowerRefinedSourceDPMaskCode cones.elements word.1).val,word.2.1,word.2.2)) := by
  rw [marked_tower_stat_key_ENTIRE_original_native_schedule,markedTowerStatKeyNumericRecords,
    marked_tower_stat_key_ENTIRE_original_records cones frees plan value idle previousZero]

/-- No source record is omitted or introduced. Its numerical bound
proof is erased only after ORIGINAL selection legality and fed facts
are attached to the SAME physical cone/fresh/return data. -/
theorem marked_tower_stat_key_ENTIRE_original_native_record_support
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (previousZero : LayerRefinedProductionPreviousZero plan value) (numeric : MarkedTowerStatKeyRecord) :
    numeric∈markedTowerStatNativeRecords cones plan.focus (markedTowerStatPhysicalStateKey cones frees plan value) ↔
      ∃ record : LayerPlainProductionRawRecord (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)),
        ((markedTowerRefinedSourceDPMaskCode cones.elements record.1.1).val,record.2.val,record.1.2)=numeric ∧
        layerPlainProductionRecordCheck cones plan.focus (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)) record=true ∧
        layerPlainProductionFedRecordCheck cones plan.focus (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)) record=true := by
  rw [marked_tower_stat_key_ENTIRE_original_native_records cones frees plan value idle previousZero]
  simp only [markedTowerStatRecordWords,List.map_map,Function.comp_def,List.mem_map]
  constructor
  · rintro ⟨record,member,same⟩
    exact ⟨record,same,(marked_tower_plain_source_dp_ENTIRE_records_exact_member cones plan.focus _ record).mp member⟩
  · rintro ⟨record,same,legal,fed⟩
    exact ⟨record,(marked_tower_plain_source_dp_ENTIRE_records_exact_member cones plan.focus _ record).mpr ⟨legal,fed⟩,same⟩

/-- Integer encoding is faithful on the WHOLE original record data,
including fresh count and the separately pinned return bit. -/
theorem marked_tower_stat_key_ENTIRE_record_encoding_injective
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (cache : LayerPlainProductionCacheData C)
    (first second : LayerPlainProductionRawRecord cache)
    (same : ((markedTowerRefinedSourceDPMaskCode cones.elements first.1.1).val,first.2.val,first.1.2)=
      ((markedTowerRefinedSourceDPMaskCode cones.elements second.1.1).val,second.2.val,second.1.2)) : first=second := by
  have mask := congrArg Prod.fst same
  have bits := congrArg (markedTowerStatDecodeMask cones) mask
  rw [marked_tower_stat_key_ENTIRE_decode_physical_mask,marked_tower_stat_key_ENTIRE_decode_physical_mask] at bits
  exact Prod.ext (Prod.ext bits (congrArg (fun record => record.2.2) same))
    (Fin.ext (congrArg (fun record => record.2.1) same))

/-- Every original native source record occurs once, after all literal
source skips and integer-mask encoding, with no proxy deduplication. -/
theorem marked_tower_stat_key_ENTIRE_original_native_records_unique
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (previousZero : LayerRefinedProductionPreviousZero plan value) :
    (markedTowerStatNativeRecords cones plan.focus (markedTowerStatPhysicalStateKey cones frees plan value)).Nodup := by
  rw [marked_tower_stat_key_ENTIRE_original_native_records cones frees plan value idle previousZero]
  simp only [markedTowerStatRecordWords,List.map_map,Function.comp_def]
  apply nodup_map_on
    ((marked_tower_plain_source_dp_ENTIRE_raw_record_unique cones plan.focus
      (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value))).filter _)
  intro first _ second _ same
  exact marked_tower_stat_key_ENTIRE_record_encoding_injective cones _ first second same

end ReducibleFlow.Formal

-- FR647: genuine key-only both-phase original physical-family execution and complete unfed signed-zero pruning.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Source len(selected) is read from the original cone roster and
its literal global integer mask. No physical prefix is an input. -/
noncomputable def markedTowerStatKeySelectedCount {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (record : MarkedTowerStatKeyRecord) : Nat :=
  (cones.elements.filter (markedTowerStatDecodeMask cones record.1)).length

theorem marked_tower_stat_phase_ENTIRE_physical_selected_count
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) :
    markedTowerStatKeySelectedCount cones (markedTowerStatPhysicalKeyRecord cones frees plan selected)=
      (layerSelectedConePickerListing cones plan selected).elements.length := by
  dsimp only [markedTowerStatKeySelectedCount,markedTowerStatPhysicalKeyRecord]
  rw [marked_tower_stat_key_ENTIRE_decode_physical_mask]
  have count := congrArg List.length (subtype_listing_values cones (fun c => selected.val (.inl c)))
  simpa only [List.length_map,layerSelectedConePickerListing] using count.symm

/-- Literal numeric first-branch key, including parent placedc, full
physical depletion and the independently pinned return increment. -/
noncomputable def markedTowerStatKeyInitialEmit {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (parent : MarkedTowerStatStateKey) (record : MarkedTowerStatKeyRecord) : MarkedTowerStatStateKey :=
  let (previousMask,olderMask,_previous,_older,unplaced,rstat,d,rin,rd) := parent
  let (selectedMask,fresh,pickedReturn) := record
  (selectedMask,previousMask ||| olderMask,(fresh,0,0,0),(0,0,0,0),unplaced-fresh,
    if pickedReturn then 2 else rstat,d+(markedTowerStatKeySelectedCount cones record+fresh+bitValue pickedReturn),
    rin,rd ||| bitValue pickedReturn)

/-- Every initial emitted source-key field follows from the actual
original root prefix and selected physical cone/fresh/return data. -/
theorem marked_tower_stat_phase_ENTIRE_initial_physical_emit
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (first : plan.depth=0) (selected : LayerNextSelection plan) (value : LayerTrackedValues F) :
    markedTowerStatKeyInitialEmit cones (markedTowerStatPhysicalStateKey cones frees plan value)
      (markedTowerStatPhysicalKeyRecord cones frees plan selected)=markedTowerStatInitialNumericEmit cones frees plan selected value := by
  have masks (cohort : LayerPlacementCohort) (active : cohort≠.unplaced) :
      (fun c => decide (layerPlacementCohort plan (.inl c)=cohort))=(fun _ => false) := by
    funext c
    rw [layer_refined_production_root_cohort plan first]
    simp only [Ne.symm active,decide_false]
  have count := marked_tower_stat_phase_ENTIRE_physical_selected_count cones frees plan selected
  dsimp only [markedTowerStatKeyInitialEmit]
  rw [count]
  dsimp only [markedTowerStatPhysicalStateKey,markedTowerStatPhysicalKeyRecord,markedTowerStatInitialNumericEmit]
  rw [masks .previous (by decide),masks .older (by decide),marked_tower_stat_initial_ENTIRE_empty_mask,Nat.zero_or,
    layer_regime_fresh_listing_count]
  rfl

/-- The generic source first branch uses mass*comb(u,kf), performs one
StateAdd at scale ONE and returns the SAME helper context unchanged.
Its literal treatment of all nine arbitrary input integers is preserved. -/
noncomputable def markedTowerStatKeyInitialCached {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (key : MarkedTowerStatStateKey) (record : MarkedTowerStatKeyRecord)
    (input : MarkedTowerStatStateValue) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext) :
    MarkedTowerStatStateTable×MarkedTowerStatHelperContext :=
  let weight := Binomial key.2.2.2.2.1 record.2.1
  (markedTowerStatStateAdd (markedTowerStatKeyInitialEmit cones key record)
    (markedTowerStatInitialPayload record.2.1 (input.1*(weight : Int))) 1 prior,cache)

theorem marked_tower_stat_phase_ENTIRE_initial_physical_execution
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (first : plan.depth=0) (selected : LayerNextSelection plan) (value : LayerTrackedValues F) (mass : Int)
    (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext) :
    markedTowerStatKeyInitialCached cones (markedTowerStatPhysicalStateKey cones frees plan value)
      (markedTowerStatPhysicalKeyRecord cones frees plan selected) (markedTowerStatPhysicalStateValue mass frees plan value) prior cache=
        markedTowerStatInitialBranchCached cones frees plan selected value mass prior cache := by
  unfold markedTowerStatKeyInitialCached markedTowerStatInitialBranchCached
  rw [marked_tower_stat_phase_ENTIRE_initial_physical_emit cones frees plan first selected value]
  rfl

noncomputable def markedTowerStatKeyInitialCensus {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (key : MarkedTowerStatStateKey) (record : MarkedTowerStatKeyRecord)
    (input : MarkedTowerStatStateValue) (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) : Int :=
  markedTowerStatStateComponent slot (markedTowerStatInitialPayload record.2.1
    (input.1*(Binomial key.2.2.2.2.1 record.2.1 : Int)))*observe (markedTowerStatKeyInitialEmit cones key record)

theorem marked_tower_stat_phase_ENTIRE_initial_observation
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (key : MarkedTowerStatStateKey) (record : MarkedTowerStatKeyRecord)
    (input : MarkedTowerStatStateValue) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot (markedTowerStatKeyInitialCached cones key record input prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+markedTowerStatKeyInitialCensus cones key record input slot observe := by
  dsimp only [markedTowerStatKeyInitialCached]
  rw [marked_tower_stat_state_ENTIRE_add_observation,Int.one_mul]
  rfl

/-- Initial branch is exactly linear in incoming mass; its source
rule ignores incoming powers and derives all fresh powers itself. -/
theorem marked_tower_stat_phase_ENTIRE_initial_mass_factor
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (key : MarkedTowerStatStateKey) (record : MarkedTowerStatKeyRecord)
    (input : MarkedTowerStatStateValue) (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatKeyInitialCensus cones key record input slot observe=
      input.1*(markedTowerStatStateComponent slot (markedTowerStatInitialPayload record.2.1
        (Binomial key.2.2.2.2.1 record.2.1 : Int))*observe (markedTowerStatKeyInitialEmit cones key record)) := by
  unfold markedTowerStatKeyInitialCensus
  rw [Int.mul_comm input.1,marked_tower_stat_initial_ENTIRE_payload_scaled_mass,Int.mul_assoc]

/-- Genuine arbitrary finite input aggregation for the literal initial
branch. No incoming power is dropped by a mathematical assumption:
this is precisely the mass-only operation in the original source. -/
theorem marked_tower_stat_phase_ENTIRE_initial_input_sum
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (key : MarkedTowerStatStateKey) (record : MarkedTowerStatKeyRecord)
    (inputs : List MarkedTowerStatStateValue) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatKeyInitialCached cones key record (markedTowerStatAggregateInputSum inputs) prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+
        (inputs.map (fun input => markedTowerStatStateObservation slot
          (markedTowerStatKeyInitialCached cones key record input [] cache).1 observe)).sum := by
  simp only [marked_tower_stat_phase_ENTIRE_initial_observation]
  simp only [markedTowerStatStateObservation,List.map_nil,List.sum_nil,Int.zero_add]
  apply congrArg (fun n : Int => markedTowerStatStateObservation slot prior observe+n)
  simp only [marked_tower_stat_phase_ENTIRE_initial_mass_factor]
  have mass := marked_tower_stat_aggregate_ENTIRE_input_sum_components inputs none
  dsimp only [markedTowerStatStateComponent] at mass
  rw [mass,sum_map_mul_right_integer]
  rfl

/-- Actual native phase dispatcher uses ONLY the complete source key,
fixed focus, selected source record and arbitrary nine-integer payload. -/
noncomputable def markedTowerStatKeySelectionCached {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (key : MarkedTowerStatStateKey) (record : MarkedTowerStatKeyRecord)
    (input : MarkedTowerStatStateValue) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext) :
    MarkedTowerStatStateTable×MarkedTowerStatHelperContext :=
  if markedTowerStatKeyFirst key then markedTowerStatKeyInitialCached cones key record input prior cache
  else markedTowerStatKeyBranchCached cones focus key record input prior cache


/-- The literal key-only dispatcher counts the ENTIRE original
physical allocation/regime/source-row fiber in BOTH phases. First
versus later is DERIVED from the numeric key and genuine occupancy. -/
theorem marked_tower_stat_phase_ENTIRE_original_selection_execution
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (previousZero : LayerRefinedProductionPreviousZero plan value)
    (returns : LayerReturnCounterInvariant plan value)
    (occupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan value))
    (mass : Int) (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatKeySelectionCached cones plan.focus (markedTowerStatPhysicalStateKey cones frees plan value)
        (markedTowerStatPhysicalKeyRecord cones frees plan base) (markedTowerStatPhysicalStateValue mass frees plan value) prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+
        ((layerFreshSelectionFamilyListing cones frees plan base).elements.map (fun actual =>
          markedTowerStatOriginalSelectedCensus cones frees plan actual.val value mass slot observe)).sum := by
  have phase := marked_tower_stat_key_ENTIRE_original_first_iff cones frees plan value idle previousZero occupied
  unfold markedTowerStatKeySelectionCached
  by_cases first : markedTowerStatKeyFirst (markedTowerStatPhysicalStateKey cones frees plan value)=true
  · rw [ite_eq_left first,marked_tower_stat_phase_ENTIRE_initial_physical_execution cones frees plan (phase.mp first)]
    exact marked_tower_stat_initial_ENTIRE_original_fresh_allocated_cached_layer cones frees plan (phase.mp first) base value idle returns
      mass prior cache slot observe
  · rw [ite_eq_right first]
    have later : plan.depth≠0 := fun zero => first (phase.mpr zero)
    exact marked_tower_stat_key_ENTIRE_original_branch_execution cones frees plan base later value idle previousZero returns
      mass prior cache slot observe

/-- Entire real BOTH-phase numeric source call is additive over every
finite list of arbitrary signed nine-coordinate input payloads. It
uses the SAME full key/record phase decision on every summand. -/
theorem marked_tower_stat_phase_ENTIRE_selection_input_sum
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (key : MarkedTowerStatStateKey) (record : MarkedTowerStatKeyRecord) (inputs : List MarkedTowerStatStateValue)
    (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatKeySelectionCached cones focus key record (markedTowerStatAggregateInputSum inputs) prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+
        (inputs.map (fun input => markedTowerStatStateObservation slot
          (markedTowerStatKeySelectionCached cones focus key record input [] cache).1 observe)).sum := by
  by_cases first : markedTowerStatKeyFirst key=true
  · simp only [markedTowerStatKeySelectionCached,ite_eq_left first]
    exact marked_tower_stat_phase_ENTIRE_initial_input_sum cones key record inputs prior cache slot observe
  · simp only [markedTowerStatKeySelectionCached,ite_eq_right first,markedTowerStatKeyBranchCached]
    exact marked_tower_stat_aggregate_ENTIRE_signature_input_sum _ inputs prior cache slot observe

/-- Load-bearing native source BOTH-phase FAMILY census from ONLY
actual complete key/focus/native-record equality. Occupancy, idle,
newest-zero and return invariants come from original root/raw prefixes;
no later-depth or cone-profile/signature premise is supplied. Every
individual signed physical graph moment and source population survives. -/
theorem marked_tower_stat_phase_ENTIRE_original_parent_record_family
    {H C F : Type} [DecidableEq C] [DecidableEq F] (family : FiniteListing H) (cones : FiniteListing C) (frees : FiniteListing F)
    (plans : H → LayerPrefixPlan C F) (selected : ∀ h,LayerNextSelection (plans h)) (values : H → LayerTrackedValues F)
    (weights : H → Int) (idle : ∀ h,LayerIdleSourceCounterInvariant (plans h) (values h))
    (previousZero : ∀ h,LayerRefinedProductionPreviousZero (plans h) (values h))
    (returns : ∀ h,LayerReturnCounterInvariant (plans h) (values h))
    (occupied : ∀ h,LayerPlainCountOccupied (layerPlainCountStateOfPlan frees (plans h) (values h)))
    (focus : C → Option C) (key : MarkedTowerStatStateKey) (record : MarkedTowerStatKeyRecord)
    (sameFocus : ∀ h,(plans h).focus=focus)
    (sameKey : ∀ h,markedTowerStatPhysicalStateKey cones frees (plans h) (values h)=key)
    (sameRecord : ∀ h,markedTowerStatPhysicalKeyRecord cones frees (plans h) (selected h)=record)
    (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      (markedTowerStatKeySelectionCached cones focus key record
        (markedTowerStatAggregateInputSum (family.elements.map (fun h =>
          markedTowerStatPhysicalStateValue (weights h) frees (plans h) (values h)))) prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+
        (family.elements.map (fun h =>
          ((layerFreshSelectionFamilyListing cones frees (plans h) (selected h)).elements.map (fun actual =>
            markedTowerStatOriginalSelectedCensus cones frees (plans h) actual.val (values h) (weights h) slot observe)).sum)).sum := by
  rw [marked_tower_stat_phase_ENTIRE_selection_input_sum,List.map_map]
  apply congrArg (fun n : Int => markedTowerStatStateObservation slot prior observe+n)
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  have original := marked_tower_stat_phase_ENTIRE_original_selection_execution cones frees (plans h) (selected h) (values h)
    (idle h) (previousZero h) (returns h) (occupied h) (weights h) [] cache slot observe
  rw [sameFocus h,sameKey h,sameRecord h] at original
  simpa only [Function.comp_def,markedTowerStatStateObservation,List.map_nil,List.sum_nil,Int.zero_add] using original

/-- ALL9-zero deletion and unique live keys survive BOTH literal
source phases, even on arbitrary signed input payloads. -/
theorem marked_tower_stat_phase_ENTIRE_selection_valid
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (key : MarkedTowerStatStateKey) (record : MarkedTowerStatKeyRecord) (input : MarkedTowerStatStateValue)
    (prior : MarkedTowerStatStateTable) (cache : MarkedTowerStatHelperContext) (valid : MarkedTowerStatStateTableValid prior) :
    MarkedTowerStatStateTableValid (markedTowerStatKeySelectionCached cones focus key record input prior cache).1 := by
  unfold markedTowerStatKeySelectionCached
  split
  · exact marked_tower_stat_state_ENTIRE_add_valid _ _ _ prior valid
  · dsimp only [markedTowerStatKeyBranchCached,markedTowerStatAggregateSignatureCached,markedTowerStatKeyStageSignature]
    exact marked_tower_stat_aggregate_ENTIRE_stage_valid _ _ _ _ _ _ _ _ _ prior cache valid


/-- Good ORIGINAL columns force the literal fed condition when no
previous ordinary physical source exists. A placed virtual return is
kept separate and cannot supply the missing ordinary coverage. -/
theorem marked_tower_stat_phase_ENTIRE_original_unfed_good
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F)
    (previousZero : LayerRefinedProductionPreviousZero plan value) (later : 0<plan.depth)
    (empty : (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)).previousPhysical=0)
    (record : LayerPlainProductionRecord cones plan.focus (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)))
    (keyMatch : layerFreshSelectionKey frees plan selected=
      layerPlainProductionSelectionKey record.val.1.1 record.val.2.val record.val.1.2)
    (config : LayerGoodNextConfiguration plan selected.val) :
    layerPlainProductionUnfedRecordCheck cones plan.focus
      (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)) record.val=true := by
  have count := layer_refined_production_plain_zero_cohort_population frees plan value .previous
    (fun source member => (previousZero source member.2).1)
  change (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)).previousPhysical=
    (layerRefinedProductionCohortSourceListing frees plan .previous).elements.length at count
  have noPrevious : ∀ source,plan.ret≠some source →
      ¬(0<plan.position (.inr source) ∧ plan.position (.inr source)=plan.depth) := by
    intro source ordinary previous
    have positive := finite_listing_positive (layerRefinedProductionCohortSourceListing frees plan .previous)
      ⟨source,ordinary,(layer_placement_cohort_previous plan (.inr source)).mpr previous⟩
    omega
  have noFree := layer_next_no_physical_previous_selects_no_free plan selected.val later noPrevious config
  have components := layer_refined_production_selection_key_components frees plan selected
    record.val.1.1 record.val.2.val record.val.1.2 keyMatch
  have freshZero : selectionSize frees.elements (fun source => selected.val (.inr source) ∧ plan.ret≠some source)=0 :=
    (selection_size_zero_iff_absent frees _).mpr (fun source chosen => noFree source chosen.1)
  have noReturn : layerSelectionReturnBit plan selected.val=false := by simp [layerSelectionReturnBit,noFree]
  apply (layer_plain_unfed_record_check_iff cones plan.focus
    (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)) record.val).mpr
  refine ⟨components.2.1.symm.trans freshZero,components.2.2.symm.trans noReturn,?_⟩
  intro cone chosen
  have picked : selected.val (.inl cone) := of_decide_eq_true ((congrFun components.1 cone).trans chosen)
  obtain ⟨source,edge,previous⟩ := layer_next_no_physical_previous_forced plan selected.val later noPrevious config ⟨.inl cone,picked⟩
  simp only [layerPlainProductionForcedPreviousCheck,layer_plain_production_any_true,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨source,edge,?_⟩
  change decide (layerPlacementCohort plan (.inl source)=.previous)=true
  exact decide_eq_true ((layer_placement_cohort_previous plan (.inl source)).mpr previous)

/-- Every source-pruned original legal selection has NO good original
column configuration; zero contribution is derived rather than imposed
by restricting the manuscript graph domain to the desired source grammar. -/
theorem marked_tower_stat_phase_ENTIRE_original_rejected_no_good
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (previousZero : LayerRefinedProductionPreviousZero plan value)
    (occupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan value))
    (record : LayerPlainProductionRecord cones plan.focus (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)))
    (keyMatch : layerFreshSelectionKey frees plan selected=
      layerPlainProductionSelectionKey record.val.1.1 record.val.2.val record.val.1.2)
    (rejected : layerPlainProductionFedRecordCheck cones plan.focus
      (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)) record.val≠true)
    (config : LayerGoodNextConfiguration plan selected.val) : False := by
  have checks : layerPlainProductionCacheFirstCheck cones
      (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value))≠true ∧
      ¬0<(layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)).previousPhysical ∧
      layerPlainProductionUnfedRecordCheck cones plan.focus
        (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)) record.val≠true := by
    simp only [Ne,layerPlainProductionFedRecordCheck,Bool.or_eq_true,decide_eq_true_eq,not_or] at rejected
    exact ⟨rejected.1.1,rejected.1.2,rejected.2⟩
  have guard := marked_tower_stat_key_ENTIRE_original_population_guard frees plan value idle previousZero
  have phase : layerPlainProductionCacheFirstCheck cones
      (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value))=true ↔ plan.depth=0 := by
    rw [layer_plain_cache_first_check_iff,layer_plain_actual_cache_first _ guard]
    exact layer_plain_production_first_iff _ guard occupied
  have later : 0<plan.depth := by
    have nonzero : plan.depth≠0 := fun zero => checks.1 (phase.mpr zero)
    omega
  exact checks.2.2 (marked_tower_stat_phase_ENTIRE_original_unfed_good cones frees plan selected value previousZero later
    (by omega) record keyMatch config)

/-- Rejected original selections contribute ZERO for arbitrary full
configuration observations, not merely one scalar coefficient or prefix. -/
theorem marked_tower_stat_phase_ENTIRE_original_rejected_signed_zero
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (previousZero : LayerRefinedProductionPreviousZero plan value)
    (occupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan value))
    (record : LayerPlainProductionRecord cones plan.focus (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)))
    (keyMatch : layerFreshSelectionKey frees plan selected=
      layerPlainProductionSelectionKey record.val.1.1 record.val.2.val record.val.1.2)
    (rejected : layerPlainProductionFedRecordCheck cones plan.focus
      (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)) record.val≠true)
    (weight : LayerIncomingConfiguration (LayerNextProfiles plan selected.val) → Int) :
    layerNextSignedRowsSum cones frees plan selected weight=0 := by
  have empty : (layerGoodConfigurationListing (layerNextTargetListing cones frees selected.val) frees
      (LayerNextProfiles plan selected.val)).elements=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro config _
    exact marked_tower_stat_phase_ENTIRE_original_rejected_no_good cones frees plan selected value idle previousZero occupied
      record keyMatch rejected config
  rw [layer_next_signed_rows_sum_good,empty]
  rfl

/-- In particular ALL9 original raw successor statistics and EVERY
joint full-key observation vanish on each rejected original selection. -/
theorem marked_tower_stat_phase_ENTIRE_original_rejected_statistics_zero
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (previousZero : LayerRefinedProductionPreviousZero plan value)
    (occupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan value))
    (record : LayerPlainProductionRecord cones plan.focus (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)))
    (keyMatch : layerFreshSelectionKey frees plan selected=
      layerPlainProductionSelectionKey record.val.1.1 record.val.2.val record.val.1.2)
    (rejected : layerPlainProductionFedRecordCheck cones plan.focus
      (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)) record.val≠true)
    (mass : Int) (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatOriginalSelectedCensus cones frees plan selected value mass slot observe=0 := by
  change layerNextSignedRowsSum cones frees plan selected (fun config =>
    markedTowerStatStateComponent slot (markedTowerStatPhysicalStateValue mass frees (layerSelectionSuccessor plan selected)
      (layerRawTrackedNext cones frees plan selected config value))*
      observe (markedTowerStatPhysicalStateKey cones frees (layerSelectionSuccessor plan selected)
        (layerRawTrackedNext cones frees plan selected config value)))=0
  exact marked_tower_stat_phase_ENTIRE_original_rejected_signed_zero cones frees plan selected value idle previousZero occupied record keyMatch rejected _

/-- The COMPLETE physical fresh-label fiber of a pruned original
record vanishes, so the actual source pruning preserves the entire
independent physical source stock and every pointed statistic. -/
theorem marked_tower_stat_phase_ENTIRE_original_rejected_fiber_zero
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (previousZero : LayerRefinedProductionPreviousZero plan value)
    (occupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan value))
    (record : LayerPlainProductionRecord cones plan.focus (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)))
    (keyMatch : layerFreshSelectionKey frees plan base=
      layerPlainProductionSelectionKey record.val.1.1 record.val.2.val record.val.1.2)
    (rejected : layerPlainProductionFedRecordCheck cones plan.focus
      (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)) record.val≠true)
    (returns : LayerReturnCounterInvariant plan value) (mass : Int)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    ((layerFreshSelectionFamilyListing cones frees plan base).elements.map (fun actual =>
      markedTowerStatOriginalSelectedCensus cones frees plan actual.val value mass slot observe)).sum=0 := by
  rw [marked_tower_stat_selection_ENTIRE_original_fresh_fiber_sum cones frees plan base value idle returns,
    marked_tower_stat_phase_ENTIRE_original_rejected_statistics_zero cones frees plan base value idle previousZero occupied
      record keyMatch rejected mass slot observe,Int.mul_zero]

end ReducibleFlow.Formal

-- FR648: entire native record loop over actual indexed arrays and original all-selection physical stocks.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Complete source branch value at a genuinely cold helper context.
Every actual context gives this SAME value while retaining its own trace. -/
noncomputable def markedTowerStatKeySelectionCensus {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (key : MarkedTowerStatStateKey) (record : MarkedTowerStatKeyRecord)
    (input : MarkedTowerStatStateValue) (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) : Int :=
  markedTowerStatStateObservation slot
    (markedTowerStatKeySelectionCached cones focus key record input [] markedTowerStatHelperAllCold).1 observe

theorem marked_tower_stat_array_ENTIRE_selection_observation
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) (key : MarkedTowerStatStateKey)
    (record : MarkedTowerStatKeyRecord) (input : MarkedTowerStatStateValue) (prior : MarkedTowerStatStateTable)
    (cache : MarkedTowerStatHelperContext) (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot (markedTowerStatKeySelectionCached cones focus key record input prior cache).1 observe=
      markedTowerStatStateObservation slot prior observe+markedTowerStatKeySelectionCensus cones focus key record input slot observe := by
  unfold markedTowerStatKeySelectionCensus markedTowerStatKeySelectionCached
  by_cases first : markedTowerStatKeyFirst key=true
  · simp only [ite_eq_left first,marked_tower_stat_phase_ENTIRE_initial_observation]
    simp only [markedTowerStatStateObservation,List.map_nil,List.sum_nil,Int.zero_add]
  · simp only [ite_eq_right first,markedTowerStatKeyBranchCached,markedTowerStatAggregateSignatureCached,markedTowerStatKeyStageSignature]
    rw [marked_tower_stat_aggregate_ENTIRE_stage_observation,marked_tower_stat_aggregate_ENTIRE_stage_observation]
    simp only [markedTowerStatStateObservation,List.map_nil,List.sum_nil,Int.zero_add]

noncomputable def markedTowerStatKeyIncrement {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (record : MarkedTowerStatKeyRecord) : Nat :=
  markedTowerStatKeySelectedCount cones record+record.2.1+bitValue record.2.2

/-- The whole finite source layer array, with an ordered dictionary
at EVERY valid index; no destination index is erased or coalesced away. -/
abbrev MarkedTowerStatLayerArray (capacity : Nat) := Fin capacity → MarkedTowerStatStateTable

noncomputable def markedTowerStatLayerArraySet {capacity : Nat} (layers : MarkedTowerStatLayerArray capacity)
    (destination : Fin capacity) (table : MarkedTowerStatStateTable) : MarkedTowerStatLayerArray capacity :=
  fun index => if index=destination then table else layers index

/-- Actual source record loop: compute placed+increment, read THAT
dictionary, execute its branch with the immediately incoming helper
context, update ONLY that destination, then process the next record.
The bounds are supplied by ORIGINAL physical routing below. -/
noncomputable def markedTowerStatLayerRecordLoop {capacity : Nat} {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (key : MarkedTowerStatStateKey) (input : MarkedTowerStatStateValue)
    (placed : Nat) : (records : List MarkedTowerStatKeyRecord) →
    (∀ record∈records,placed+markedTowerStatKeyIncrement cones record<capacity) →
    MarkedTowerStatLayerArray capacity → MarkedTowerStatHelperContext →
      MarkedTowerStatLayerArray capacity×MarkedTowerStatHelperContext
  | [],_,layers,cache => (layers,cache)
  | record::records,inside,layers,cache =>
    let destination : Fin capacity := ⟨placed+markedTowerStatKeyIncrement cones record,inside record List.mem_cons_self⟩
    let run := markedTowerStatKeySelectionCached cones focus key record input (layers destination) cache
    markedTowerStatLayerRecordLoop cones focus key input placed records
      (fun r member => inside r (List.mem_cons_of_mem _ member))
      (markedTowerStatLayerArraySet layers destination run.1) run.2

/-- Source destination write preserves every other dictionary and its
literal stored order; its complete observed contribution goes only to
its ACTUAL placed+increment index. -/
theorem marked_tower_stat_array_ENTIRE_record_write
    {capacity : Nat} {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (key : MarkedTowerStatStateKey) (input : MarkedTowerStatStateValue) (placed : Nat) (record : MarkedTowerStatKeyRecord)
    (inside : placed+markedTowerStatKeyIncrement cones record<capacity) (layers : MarkedTowerStatLayerArray capacity)
    (cache : MarkedTowerStatHelperContext) (index : Fin capacity) (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    let destination : Fin capacity := ⟨placed+markedTowerStatKeyIncrement cones record,inside⟩
    markedTowerStatStateObservation slot
      (markedTowerStatLayerArraySet layers destination
        (markedTowerStatKeySelectionCached cones focus key record input (layers destination) cache).1 index) observe=
      markedTowerStatStateObservation slot (layers index) observe+
        (if placed+markedTowerStatKeyIncrement cones record=index.val
          then markedTowerStatKeySelectionCensus cones focus key record input slot observe else 0) := by
  dsimp only
  by_cases same : placed+markedTowerStatKeyIncrement cones record=index.val
  · have point : index=(⟨placed+markedTowerStatKeyIncrement cones record,inside⟩ : Fin capacity) := Fin.ext same.symm
    subst index
    simp only [markedTowerStatLayerArraySet,ite_true,marked_tower_stat_array_ENTIRE_selection_observation]
  · have different : index≠(⟨placed+markedTowerStatKeyIncrement cones record,inside⟩ : Fin capacity) :=
      fun equal => same (congrArg Fin.val equal).symm
    rw [markedTowerStatLayerArraySet,ite_eq_right different,ite_eq_right same,Int.add_zero]

/-- ENTIRE native ordered record loop over the ACTUAL finite array:
all nine statistics and every full-key observation are accumulated at
each exact destination, with actual cache state threaded record-by-record. -/
theorem marked_tower_stat_array_ENTIRE_record_loop_observation
    {capacity : Nat} {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (key : MarkedTowerStatStateKey) (input : MarkedTowerStatStateValue) (placed : Nat) (records : List MarkedTowerStatKeyRecord)
    (inside : ∀ record∈records,placed+markedTowerStatKeyIncrement cones record<capacity)
    (layers : MarkedTowerStatLayerArray capacity) (cache : MarkedTowerStatHelperContext) (index : Fin capacity)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      ((markedTowerStatLayerRecordLoop cones focus key input placed records inside layers cache).1 index) observe=
      markedTowerStatStateObservation slot (layers index) observe+
        (records.map (fun record => if placed+markedTowerStatKeyIncrement cones record=index.val
          then markedTowerStatKeySelectionCensus cones focus key record input slot observe else 0)).sum := by
  induction records generalizing layers cache with
  | nil => simp only [markedTowerStatLayerRecordLoop,List.map_nil,List.sum_nil,Int.add_zero]
  | cons record records ih =>
    dsimp only [markedTowerStatLayerRecordLoop]
    rw [ih,marked_tower_stat_array_ENTIRE_record_write,List.map_cons,List.sum_cons]
    omega


/-- BOTH independent original legal-record/class maps; the physical
fresh-label fiber is retained, rather than replaced by a count premise. -/
noncomputable def markedTowerStatOriginalRecordClassLabels
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (previousZero : LayerRefinedProductionPreviousZero plan value) :
    LabelIso (LayerPlainProductionRecord cones plan.focus (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)))
      (LayerFreshSelectionClass frees plan) :=
  (layerPlainProductionParameterLabels cones frees plan value idle
    (marked_tower_stat_key_ENTIRE_original_population_guard frees plan value idle previousZero)).trans
      (layerSelectionParameterClassLabels frees plan)

noncomputable def markedTowerStatOriginalRecordSample
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (previousZero : LayerRefinedProductionPreviousZero plan value)
    (record : LayerPlainProductionRecord cones plan.focus (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value))) :
    LayerNextSelection plan :=
  layerFreshSelectionClassSample frees plan ((markedTowerStatOriginalRecordClassLabels cones frees plan value idle previousZero).forward record)

theorem marked_tower_stat_array_ENTIRE_record_sample_key
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (previousZero : LayerRefinedProductionPreviousZero plan value)
    (record : LayerPlainProductionRecord cones plan.focus (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value))) :
    layerFreshSelectionKey frees plan (markedTowerStatOriginalRecordSample cones frees plan value idle previousZero record)=
      layerPlainProductionSelectionKey record.val.1.1 record.val.2.val record.val.1.2 :=
  layer_fresh_selection_class_sample frees plan _

theorem marked_tower_stat_array_ENTIRE_record_sample_numeric
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (previousZero : LayerRefinedProductionPreviousZero plan value)
    (record : LayerPlainProductionRecord cones plan.focus (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value))) :
    markedTowerStatPhysicalKeyRecord cones frees plan (markedTowerStatOriginalRecordSample cones frees plan value idle previousZero record)=
      ((markedTowerRefinedSourceDPMaskCode cones.elements record.val.1.1).val,record.val.2.val,record.val.1.2) := by
  have parts := layer_refined_production_selection_key_components frees plan
    (markedTowerStatOriginalRecordSample cones frees plan value idle previousZero record)
    record.val.1.1 record.val.2.val record.val.1.2
    (marked_tower_stat_array_ENTIRE_record_sample_key cones frees plan value idle previousZero record)
  dsimp only [markedTowerStatPhysicalKeyRecord]
  rw [parts.1,parts.2.1,parts.2.2]

/-- Arbitrary full physical selection observations partition over ALL
original legal records and their ENTIRE fresh-label fibers. No fed
restriction or class-constant weight is assumed. -/
theorem marked_tower_stat_array_ENTIRE_original_selection_partition
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (previousZero : LayerRefinedProductionPreviousZero plan value) (weight : LayerNextSelection plan → Int) :
    ((layerNextSelectionListing cones frees plan).elements.map weight).sum=
      ((layerPlainProductionRecordListing cones plan.focus (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value))).elements.map
        (fun record => ((layerFreshSelectionFamilyListing cones frees plan
          (markedTowerStatOriginalRecordSample cones frees plan value idle previousZero record)).elements.map (fun actual => weight actual.val)).sum)).sum := by
  letI : DecidableEq (LayerFreshSelectionClass frees plan) := fun a b => Classical.propDecidable (a=b)
  let classes := layerFreshSelectionClassListing cones frees plan
  let tag := layerFreshSelectionClassTag frees plan
  let classWeight := fun classIndex : LayerFreshSelectionClass frees plan =>
    ((layerFreshSelectionFamilyListing cones frees plan (layerFreshSelectionClassSample frees plan classIndex)).elements.map
      (fun actual => weight actual.val)).sum
  have partition := weighted_tag_grouping_integer (layerNextSelectionListing cones frees plan).elements classes tag weight (fun _ => 1)
  simp only [Int.mul_one] at partition
  have fibers : ∀ classIndex,
      (((layerNextSelectionListing cones frees plan).elements.map (fun selected => if tag selected=classIndex then weight selected else 0)).sum)=classWeight classIndex := by
    intro classIndex
    have subtype := weighted_subtype_sum_integer (layerNextSelectionListing cones frees plan) (fun selected => tag selected=classIndex) weight
    exact subtype.symm.trans (weighted_sum_relabel_integer _ _ (layerFreshSelectionFiberLabels frees plan classIndex)
      (fun actual => weight actual.val) (fun actual => weight actual.val) (fun _ => rfl))
  have records := weighted_sum_relabel_integer
    (layerPlainProductionRecordListing cones plan.focus (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value))) classes
    (markedTowerStatOriginalRecordClassLabels cones frees plan value idle previousZero)
    (fun record => ((layerFreshSelectionFamilyListing cones frees plan
      (markedTowerStatOriginalRecordSample cones frees plan value idle previousZero record)).elements.map (fun actual => weight actual.val)).sum)
    classWeight (fun _ => rfl)
  exact partition.trans (by
    simpa only using ((congrArg List.sum (List.map_congr_left (fun classIndex _ => fibers classIndex))).trans records.symm))

/-- The numeric destination is the original physical next-layer
cardinality, for EVERY actual next selection. -/
theorem marked_tower_stat_array_ENTIRE_original_destination
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) :
    (layerPlacedNodeListing cones frees plan).elements.length+
      markedTowerStatKeyIncrement cones (markedTowerStatPhysicalKeyRecord cones frees plan selected)=
        (layerPlacedNodeListing cones frees (layerSelectionSuccessor plan selected)).elements.length := by
  have route := (marked_tower_stat_stage_ENTIRE_original_forward_routing cones frees plan selected).1
  dsimp only [markedTowerStatKeyIncrement]
  rw [marked_tower_stat_phase_ENTIRE_physical_selected_count]
  dsimp only [markedTowerStatPhysicalKeyRecord]
  rw [layer_regime_fresh_listing_count] at route
  exact route.symm

/-- Original physical routing supplies every native source-array
bound and STRICTLY later destination; no desired grammar is assumed. -/
theorem marked_tower_stat_array_ENTIRE_original_native_routing
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (previousZero : LayerRefinedProductionPreviousZero plan value) :
    ∀ numeric∈markedTowerStatNativeRecords cones plan.focus (markedTowerStatPhysicalStateKey cones frees plan value),
      (layerPlacedNodeListing cones frees plan).elements.length<
        (layerPlacedNodeListing cones frees plan).elements.length+markedTowerStatKeyIncrement cones numeric ∧
      (layerPlacedNodeListing cones frees plan).elements.length+markedTowerStatKeyIncrement cones numeric<
        cones.elements.length+frees.elements.length+1 := by
  intro numeric member
  obtain ⟨raw,same,legal,_⟩ := (marked_tower_stat_key_ENTIRE_original_native_record_support cones frees plan value idle previousZero numeric).mp member
  let record : LayerPlainProductionRecord cones plan.focus (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)) := ⟨raw,legal⟩
  let selected := markedTowerStatOriginalRecordSample cones frees plan value idle previousZero record
  have physical : markedTowerStatPhysicalKeyRecord cones frees plan selected=numeric :=
    (marked_tower_stat_array_ENTIRE_record_sample_numeric cones frees plan value idle previousZero record).trans same
  rw [←physical,marked_tower_stat_array_ENTIRE_original_destination]
  exact (marked_tower_stat_stage_ENTIRE_original_forward_routing cones frees plan selected).2


/-- Arbitrary record values pass from the literal ordered native scan
to ALL original legal records whenever the genuinely rejected records
have zero value. The source order is kept by the actual execution. -/
theorem marked_tower_stat_array_ENTIRE_native_record_sum
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (previousZero : LayerRefinedProductionPreviousZero plan value) (weight : MarkedTowerStatKeyRecord → Int)
    (zero : ∀ record : LayerPlainProductionRecord cones plan.focus (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)),
      layerPlainProductionFedRecordCheck cones plan.focus (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)) record.val≠true →
        weight ((markedTowerRefinedSourceDPMaskCode cones.elements record.val.1.1).val,record.val.2.val,record.val.1.2)=0) :
    ((markedTowerStatNativeRecords cones plan.focus (markedTowerStatPhysicalStateKey cones frees plan value)).map weight).sum=
      ((layerPlainProductionRecordListing cones plan.focus (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value))).elements.map
        (fun record => weight ((markedTowerRefinedSourceDPMaskCode cones.elements record.val.1.1).val,record.val.2.val,record.val.1.2))).sum := by
  let cache := layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)
  let packed := fun record : LayerPlainProductionRawRecord cache =>
    ((markedTowerRefinedSourceDPMaskCode cones.elements record.1.1).val,record.2.val,record.1.2)
  have attached :
      ((markedTowerPlainSourceDPRecordListing cones plan.focus cache).elements.map (fun record => weight (packed record.val.val))).sum=
      ((markedTowerStatNativeRecords cones plan.focus (markedTowerStatPhysicalStateKey cones frees plan value)).map weight).sum := by
    rw [marked_tower_stat_key_ENTIRE_original_native_records cones frees plan value idle previousZero]
    dsimp only [markedTowerPlainSourceDPRecordListing,markedTowerStatRecordWords]
    simp only [List.map_map,Function.comp_def]
    have word := congrArg (fun records : List (LayerPlainProductionRawRecord cache) => (records.map (fun record => weight (packed record))).sum)
      (List.attach_map_subtype_val (markedTowerPlainSourceDPRecords cones plan.focus cache))
    simpa only [List.map_map,Function.comp_def] using word
  have order := permutation_sum_integer ((marked_tower_plain_source_dp_ENTIRE_records_native_permutation cones plan.focus cache).map
    (fun record => weight (packed record.val.val)))
  have values := congrArg (fun records : List (LayerPlainProductionRecord cones plan.focus cache) =>
      (records.map (fun record => weight (packed record.val))).sum)
    (computable_subtype_listing_values (layerPlainProductionRecordListing cones plan.focus cache)
      (fun record => layerPlainProductionFedRecordCheck cones plan.focus cache record.val=true))
  simp only [List.map_map,Function.comp_def] at values
  have filtered := marked_tower_refined_source_dp_ENTIRE_filtered_record_sum
    (layerPlainProductionRecordListing cones plan.focus cache).elements
    (fun record => decide (layerPlainProductionFedRecordCheck cones plan.focus cache record.val=true))
    (fun record => weight (packed record.val))
  simp only [decide_eq_true_eq] at filtered
  refine attached.symm.trans (order.trans (values.trans (filtered.trans ?_)))
  apply congrArg List.sum
  apply List.map_congr_left
  intro record _
  by_cases fed : layerPlainProductionFedRecordCheck cones plan.focus cache record.val=true
  · rw [ite_eq_left fed]
  · rw [ite_eq_right fed,zero record fed]

/-- ENTIRE key-only source branch is the original complete physical
fresh-label fiber for EVERY legal record, including records whose
original physical signed contribution is zero. -/
theorem marked_tower_stat_array_ENTIRE_original_record_census
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (previousZero : LayerRefinedProductionPreviousZero plan value) (returns : LayerReturnCounterInvariant plan value)
    (occupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan value))
    (mass : Int) (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int)
    (record : LayerPlainProductionRecord cones plan.focus (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value))) :
    markedTowerStatKeySelectionCensus cones plan.focus (markedTowerStatPhysicalStateKey cones frees plan value)
      ((markedTowerRefinedSourceDPMaskCode cones.elements record.val.1.1).val,record.val.2.val,record.val.1.2)
      (markedTowerStatPhysicalStateValue mass frees plan value) slot observe=
    ((layerFreshSelectionFamilyListing cones frees plan
      (markedTowerStatOriginalRecordSample cones frees plan value idle previousZero record)).elements.map (fun actual =>
        markedTowerStatOriginalSelectedCensus cones frees plan actual.val value mass slot observe)).sum := by
  have original := marked_tower_stat_phase_ENTIRE_original_selection_execution cones frees plan
    (markedTowerStatOriginalRecordSample cones frees plan value idle previousZero record)
    value idle previousZero returns occupied mass [] markedTowerStatHelperAllCold slot observe
  rw [marked_tower_stat_array_ENTIRE_record_sample_numeric] at original
  simpa only [markedTowerStatKeySelectionCensus,markedTowerStatStateObservation,List.map_nil,List.sum_nil,Int.zero_add] using original

/-- Destinations are constant on each genuine original fresh-label
fiber because the complete cone/fresh/return record is unchanged. -/
theorem marked_tower_stat_array_ENTIRE_original_fiber_destination
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (actual : LayerFreshSelectionFamily frees plan base) :
    (layerPlacedNodeListing cones frees (layerSelectionSuccessor plan actual.val)).elements.length=
      (layerPlacedNodeListing cones frees (layerSelectionSuccessor plan base)).elements.length := by
  have same := (layer_fresh_selection_key_eq_iff_family frees plan base actual.val).mpr actual.property
  have components := layer_refined_production_selection_key_components frees plan actual.val
    (fun c => decide (base.val (.inl c)))
    (selectionSize frees.elements (fun source => base.val (.inr source) ∧ plan.ret≠some source))
    (layerSelectionReturnBit plan base.val) (by
      rw [←same]
      apply Prod.ext
      · apply Prod.ext
        · funext c
          exact (decide_eq_true_eq (p := base.val (.inl c))).symm
        · rfl
      · exact (layer_fresh_selected_count_regime frees plan base).trans
          (layer_regime_fresh_listing_count frees plan base))
  have numeric : markedTowerStatPhysicalKeyRecord cones frees plan actual.val=markedTowerStatPhysicalKeyRecord cones frees plan base := by
    dsimp only [markedTowerStatPhysicalKeyRecord]
    rw [components.1,components.2.1,components.2.2]
  rw [←marked_tower_stat_array_ENTIRE_original_destination cones frees plan actual.val,
    ←marked_tower_stat_array_ENTIRE_original_destination cones frees plan base,numeric]

/-- The whole original physical selection census, with the real target
array index retained, is exactly the complete native-record census.
Rejected original records are removed only by their PROVED signed zero. -/
theorem marked_tower_stat_array_ENTIRE_original_selection_census
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (previousZero : LayerRefinedProductionPreviousZero plan value) (returns : LayerReturnCounterInvariant plan value)
    (occupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan value))
    (mass : Int) (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) (index : Nat) :
    ((markedTowerStatNativeRecords cones plan.focus (markedTowerStatPhysicalStateKey cones frees plan value)).map (fun record =>
      if (layerPlacedNodeListing cones frees plan).elements.length+markedTowerStatKeyIncrement cones record=index
      then markedTowerStatKeySelectionCensus cones plan.focus (markedTowerStatPhysicalStateKey cones frees plan value) record
        (markedTowerStatPhysicalStateValue mass frees plan value) slot observe else 0)).sum=
    ((layerNextSelectionListing cones frees plan).elements.map (fun selected =>
      if (layerPlacedNodeListing cones frees (layerSelectionSuccessor plan selected)).elements.length=index
      then markedTowerStatOriginalSelectedCensus cones frees plan selected value mass slot observe else 0)).sum := by
  rw [marked_tower_stat_array_ENTIRE_native_record_sum cones frees plan value idle previousZero _ (by
    intro record rejected
    rw [marked_tower_stat_array_ENTIRE_original_record_census cones frees plan value idle previousZero returns occupied]
    rw [marked_tower_stat_phase_ENTIRE_original_rejected_fiber_zero cones frees plan _ value idle previousZero occupied
      record (marked_tower_stat_array_ENTIRE_record_sample_key cones frees plan value idle previousZero record) rejected returns mass slot observe]
    split <;> rfl)]
  rw [marked_tower_stat_array_ENTIRE_original_selection_partition cones frees plan value idle previousZero]
  apply congrArg List.sum
  apply List.map_congr_left
  intro record _
  let base := markedTowerStatOriginalRecordSample cones frees plan value idle previousZero record
  have destination : (layerPlacedNodeListing cones frees plan).elements.length+
      markedTowerStatKeyIncrement cones ((markedTowerRefinedSourceDPMaskCode cones.elements record.val.1.1).val,record.val.2.val,record.val.1.2)=
      (layerPlacedNodeListing cones frees (layerSelectionSuccessor plan base)).elements.length := by
    rw [←marked_tower_stat_array_ENTIRE_record_sample_numeric cones frees plan value idle previousZero record]
    exact marked_tower_stat_array_ENTIRE_original_destination cones frees plan base
  rw [destination,marked_tower_stat_array_ENTIRE_original_record_census cones frees plan value idle previousZero returns occupied]
  by_cases same : (layerPlacedNodeListing cones frees (layerSelectionSuccessor plan base)).elements.length=index
  · rw [ite_eq_left same]
    apply congrArg List.sum
    apply List.map_congr_left
    intro actual _
    rw [marked_tower_stat_array_ENTIRE_original_fiber_destination,ite_eq_left same]
  · rw [ite_eq_right same]
    symm
    have zero : ∀ actual : LayerFreshSelectionFamily frees plan base,
        (if (layerPlacedNodeListing cones frees (layerSelectionSuccessor plan actual.val)).elements.length=index
          then markedTowerStatOriginalSelectedCensus cones frees plan actual.val value mass slot observe else 0)=0 := by
      intro actual
      rw [marked_tower_stat_array_ENTIRE_original_fiber_destination,ite_eq_right same]
    simp only [zero,sum_map_zero_integer]

/-- END-TO-END ENTIRE native record loop, on its ACTUAL finite source
array with actual sequential helper caches, counts ALL original next
physical selections at EACH genuine destination, in BOTH source phases.
All nine signed payload coordinates and the complete output key survive. -/
theorem marked_tower_stat_array_ENTIRE_original_record_loop
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (previousZero : LayerRefinedProductionPreviousZero plan value) (returns : LayerReturnCounterInvariant plan value)
    (occupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan value)) (mass : Int)
    (layers : MarkedTowerStatLayerArray (cones.elements.length+frees.elements.length+1)) (cache : MarkedTowerStatHelperContext)
    (index : Fin (cones.elements.length+frees.elements.length+1))
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      ((markedTowerStatLayerRecordLoop cones plan.focus (markedTowerStatPhysicalStateKey cones frees plan value)
        (markedTowerStatPhysicalStateValue mass frees plan value) (layerPlacedNodeListing cones frees plan).elements.length
        (markedTowerStatNativeRecords cones plan.focus (markedTowerStatPhysicalStateKey cones frees plan value))
        (fun record member => (marked_tower_stat_array_ENTIRE_original_native_routing cones frees plan value idle previousZero record member).2)
        layers cache).1 index) observe=
      markedTowerStatStateObservation slot (layers index) observe+
        ((layerNextSelectionListing cones frees plan).elements.map (fun selected =>
          if (layerPlacedNodeListing cones frees (layerSelectionSuccessor plan selected)).elements.length=index.val
          then markedTowerStatOriginalSelectedCensus cones frees plan selected value mass slot observe else 0)).sum := by
  rw [marked_tower_stat_array_ENTIRE_record_loop_observation,
    marked_tower_stat_array_ENTIRE_original_selection_census cones frees plan value idle previousZero returns occupied]


/-- An entire actual record scan preserves the LITERAL dictionary at
every untouched index, including entry order and zero-deletion history. -/
theorem marked_tower_stat_array_ENTIRE_record_loop_untouched
    {capacity : Nat} {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (key : MarkedTowerStatStateKey) (input : MarkedTowerStatStateValue) (placed : Nat) (records : List MarkedTowerStatKeyRecord)
    (inside : ∀ record∈records,placed+markedTowerStatKeyIncrement cones record<capacity)
    (layers : MarkedTowerStatLayerArray capacity) (cache : MarkedTowerStatHelperContext) (index : Fin capacity)
    (outside : ∀ record∈records,placed+markedTowerStatKeyIncrement cones record≠index.val) :
    (markedTowerStatLayerRecordLoop cones focus key input placed records inside layers cache).1 index=layers index := by
  induction records generalizing layers cache with
  | nil => rfl
  | cons record records ih =>
    dsimp only [markedTowerStatLayerRecordLoop]
    rw [ih _ _ _ (fun r member => outside r (List.mem_cons_of_mem _ member))]
    dsimp only [markedTowerStatLayerArraySet]
    apply ite_eq_right
    intro equal
    exact outside record List.mem_cons_self (congrArg Fin.val equal).symm

/-- The actual whole record scan preserves unique live keys and deletes
ONLY entries with all nine signed coordinates zero, at EVERY index. -/
theorem marked_tower_stat_array_ENTIRE_record_loop_valid
    {capacity : Nat} {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (key : MarkedTowerStatStateKey) (input : MarkedTowerStatStateValue) (placed : Nat) (records : List MarkedTowerStatKeyRecord)
    (inside : ∀ record∈records,placed+markedTowerStatKeyIncrement cones record<capacity)
    (layers : MarkedTowerStatLayerArray capacity) (cache : MarkedTowerStatHelperContext)
    (valid : ∀ index,MarkedTowerStatStateTableValid (layers index)) :
    ∀ index,MarkedTowerStatStateTableValid ((markedTowerStatLayerRecordLoop cones focus key input placed records inside layers cache).1 index) := by
  induction records generalizing layers cache with
  | nil => exact valid
  | cons record records ih =>
    dsimp only [markedTowerStatLayerRecordLoop]
    apply ih
    intro index
    dsimp only [markedTowerStatLayerArraySet]
    split
    · exact marked_tower_stat_phase_ENTIRE_selection_valid cones focus key record input _ cache (valid _)
    · exact valid index

/-- Original physical routing proves source iteration over a placed
layer cannot change THAT dictionary or ANY earlier dictionary. Hence
its literal dictionary iteration is stable during all outgoing writes. -/
theorem marked_tower_stat_array_ENTIRE_original_prefix_unchanged
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (previousZero : LayerRefinedProductionPreviousZero plan value) (mass : Int)
    (layers : MarkedTowerStatLayerArray (cones.elements.length+frees.elements.length+1)) (cache : MarkedTowerStatHelperContext)
    (index : Fin (cones.elements.length+frees.elements.length+1))
    (earlier : index.val≤(layerPlacedNodeListing cones frees plan).elements.length) :
    (markedTowerStatLayerRecordLoop cones plan.focus (markedTowerStatPhysicalStateKey cones frees plan value)
      (markedTowerStatPhysicalStateValue mass frees plan value) (layerPlacedNodeListing cones frees plan).elements.length
      (markedTowerStatNativeRecords cones plan.focus (markedTowerStatPhysicalStateKey cones frees plan value))
      (fun record member => (marked_tower_stat_array_ENTIRE_original_native_routing cones frees plan value idle previousZero record member).2)
      layers cache).1 index=layers index := by
  apply marked_tower_stat_array_ENTIRE_record_loop_untouched
  intro record member
  have later := (marked_tower_stat_array_ENTIRE_original_native_routing cones frees plan value idle previousZero record member).1
  omega


/-- Numeric mask routing uses EXACTLY len(S) from the actual source
candidate-filtered list, for every record in that literal raw schedule. -/
theorem marked_tower_stat_array_ENTIRE_source_increment
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRawRecord cache)
    (member : record∈markedTowerPlainSourceDPRawRecords cones focus cache) :
    markedTowerStatKeyIncrement cones
      ((markedTowerRefinedSourceDPMaskCode cones.elements record.1.1).val,record.2.val,record.1.2)=
        (markedTowerPlainSourceDPSelectedCones cones focus cache record.1.1).length+record.2.val+bitValue record.1.2 := by
  dsimp only [markedTowerStatKeyIncrement,markedTowerStatKeySelectedCount]
  rw [marked_tower_stat_key_ENTIRE_decode_physical_mask,
    marked_tower_plain_source_dp_ENTIRE_selected_cone_roster cones focus cache record member]

end ReducibleFlow.Formal

-- FR649: complete aggregated physical-family and actual dictionary-snapshot outgoing execution, with original integer terminal guard and signed all9-zero safety.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Complete native source record contribution at one ACTUAL array
index. The finite array execution retains its own ordered cache trace. -/
noncomputable def markedTowerStatNativeArrayCensus {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (key : MarkedTowerStatStateKey)
    (input : MarkedTowerStatStateValue) (placed index : Nat)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) : Int :=
  ((markedTowerStatNativeRecords cones focus key).map (fun record =>
    if placed+markedTowerStatKeyIncrement cones record=index
    then markedTowerStatKeySelectionCensus cones focus key record input slot observe else 0)).sum

/-- Complete indexed BOTH-phase scan is additive on arbitrary signed
nine-coordinate input lists, with the entire record schedule retained. -/
theorem marked_tower_stat_forward_ENTIRE_native_input_sum
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) (key : MarkedTowerStatStateKey)
    (inputs : List MarkedTowerStatStateValue) (placed index : Nat)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatNativeArrayCensus cones focus key (markedTowerStatAggregateInputSum inputs) placed index slot observe=
      (inputs.map (fun input => markedTowerStatNativeArrayCensus cones focus key input placed index slot observe)).sum := by
  unfold markedTowerStatNativeArrayCensus
  calc
    _ = ((markedTowerStatNativeRecords cones focus key).map (fun record =>
      (inputs.map (fun input => if placed+markedTowerStatKeyIncrement cones record=index
        then markedTowerStatKeySelectionCensus cones focus key record input slot observe else 0)).sum)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro record _
      by_cases here : placed+markedTowerStatKeyIncrement cones record=index
      · simp only [ite_eq_left here]
        have linear := marked_tower_stat_phase_ENTIRE_selection_input_sum cones focus key record inputs [] markedTowerStatHelperAllCold slot observe
        simpa only [markedTowerStatKeySelectionCensus,markedTowerStatStateObservation,List.map_nil,List.sum_nil,Int.zero_add] using linear
      · simp only [ite_eq_right here,sum_map_zero_integer]
    _ = _ := sum_map_exchange_integer _ _ _

/-- An ALL9-zero physical family has zero ENTIRE future record census.
No mass-only deletion rule is used. -/
theorem marked_tower_stat_forward_ENTIRE_native_zero
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) (key : MarkedTowerStatStateKey)
    (placed index : Nat) (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatNativeArrayCensus cones focus key markedTowerStatStateZero placed index slot observe=0 := by
  have empty := marked_tower_stat_forward_ENTIRE_native_input_sum cones focus key [] placed index slot observe
  simpa only [markedTowerStatAggregateInputSum,List.map_nil,List.sum_nil] using empty

/-- Live original aggregate payloads have a genuine physical member;
this derives source-row support without assuming a desired grammar. -/
theorem marked_tower_stat_forward_ENTIRE_live_family_nonempty
    {H : Type} (family : FiniteListing H) (inputs : H → MarkedTowerStatStateValue)
    (live : markedTowerStatStateLive (markedTowerStatAggregateInputSum (family.elements.map inputs))=true) : Nonempty H := by
  apply Classical.byContradiction
  intro absent
  have empty : family.elements=[] := List.eq_nil_iff_forall_not_mem.mpr (fun h _ => absent ⟨h⟩)
  simp only [empty,List.map_nil,markedTowerStatAggregateInputSum,markedTowerStatStateZero,markedTowerStatStateLive,
    ne_eq,not_true_eq_false,decide_false,Bool.false_or] at live
  cases live

/-- Complete native scan counts ALL original physical next selections
of EVERY member of a common actual full-key/placed-layer family.
No class/signature/phase premise or mass positivity is supplied. -/
theorem marked_tower_stat_forward_ENTIRE_original_parent_family_census
    {H C F : Type} [DecidableEq C] [DecidableEq F] (family : FiniteListing H) (cones : FiniteListing C) (frees : FiniteListing F)
    (plans : H → LayerPrefixPlan C F) (values : H → LayerTrackedValues F) (weights : H → Int)
    (idle : ∀ h,LayerIdleSourceCounterInvariant (plans h) (values h))
    (previousZero : ∀ h,LayerRefinedProductionPreviousZero (plans h) (values h))
    (returns : ∀ h,LayerReturnCounterInvariant (plans h) (values h))
    (occupied : ∀ h,LayerPlainCountOccupied (layerPlainCountStateOfPlan frees (plans h) (values h)))
    (focus : C → Option C) (key : MarkedTowerStatStateKey) (placed index : Nat)
    (sameFocus : ∀ h,(plans h).focus=focus)
    (sameKey : ∀ h,markedTowerStatPhysicalStateKey cones frees (plans h) (values h)=key)
    (samePlaced : ∀ h,(layerPlacedNodeListing cones frees (plans h)).elements.length=placed)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatNativeArrayCensus cones focus key
      (markedTowerStatAggregateInputSum (family.elements.map (fun h => markedTowerStatPhysicalStateValue (weights h) frees (plans h) (values h))))
      placed index slot observe=
      (family.elements.map (fun h => ((layerNextSelectionListing cones frees (plans h)).elements.map (fun selected =>
        if (layerPlacedNodeListing cones frees (layerSelectionSuccessor (plans h) selected)).elements.length=index
        then markedTowerStatOriginalSelectedCensus cones frees (plans h) selected (values h) (weights h) slot observe else 0)).sum)).sum := by
  rw [marked_tower_stat_forward_ENTIRE_native_input_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  have original := marked_tower_stat_array_ENTIRE_original_selection_census cones frees (plans h) (values h)
    (idle h) (previousZero h) (returns h) (occupied h) (weights h) slot observe index
  rw [sameFocus h,sameKey h,samePlaced h] at original
  exact original

/-- Cancellation of all nine aggregate coordinates implies zero ENTIRE
original physical successor census, even for nonempty signed families. -/
theorem marked_tower_stat_forward_ENTIRE_original_zero_family
    {H C F : Type} [DecidableEq C] [DecidableEq F] (family : FiniteListing H) (cones : FiniteListing C) (frees : FiniteListing F)
    (plans : H → LayerPrefixPlan C F) (values : H → LayerTrackedValues F) (weights : H → Int)
    (idle : ∀ h,LayerIdleSourceCounterInvariant (plans h) (values h))
    (previousZero : ∀ h,LayerRefinedProductionPreviousZero (plans h) (values h))
    (returns : ∀ h,LayerReturnCounterInvariant (plans h) (values h))
    (occupied : ∀ h,LayerPlainCountOccupied (layerPlainCountStateOfPlan frees (plans h) (values h)))
    (focus : C → Option C) (key : MarkedTowerStatStateKey) (placed index : Nat)
    (sameFocus : ∀ h,(plans h).focus=focus)
    (sameKey : ∀ h,markedTowerStatPhysicalStateKey cones frees (plans h) (values h)=key)
    (samePlaced : ∀ h,(layerPlacedNodeListing cones frees (plans h)).elements.length=placed)
    (zero : markedTowerStatAggregateInputSum (family.elements.map (fun h => markedTowerStatPhysicalStateValue (weights h) frees (plans h) (values h)))=
      markedTowerStatStateZero)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    (family.elements.map (fun h => ((layerNextSelectionListing cones frees (plans h)).elements.map (fun selected =>
      if (layerPlacedNodeListing cones frees (layerSelectionSuccessor (plans h) selected)).elements.length=index
      then markedTowerStatOriginalSelectedCensus cones frees (plans h) selected (values h) (weights h) slot observe else 0)).sum)).sum=0 := by
  have familyCount := marked_tower_stat_forward_ENTIRE_original_parent_family_census family cones frees plans values weights
    idle previousZero returns occupied focus key placed index sameFocus sameKey samePlaced slot observe
  rw [zero,marked_tower_stat_forward_ENTIRE_native_zero] at familyCount
  exact familyCount.symm

/-- ENTIRE actual indexed source scan for a LIVE dictionary row counts
EVERY original physical parent in its full-key family. A real physical
member and all strict bounds are DERIVED from the live payload. -/
theorem marked_tower_stat_forward_ENTIRE_original_live_family_execution
    {H C F : Type} [DecidableEq C] [DecidableEq F] (family : FiniteListing H) (cones : FiniteListing C) (frees : FiniteListing F)
    (plans : H → LayerPrefixPlan C F) (values : H → LayerTrackedValues F) (weights : H → Int)
    (idle : ∀ h,LayerIdleSourceCounterInvariant (plans h) (values h))
    (previousZero : ∀ h,LayerRefinedProductionPreviousZero (plans h) (values h))
    (returns : ∀ h,LayerReturnCounterInvariant (plans h) (values h))
    (occupied : ∀ h,LayerPlainCountOccupied (layerPlainCountStateOfPlan frees (plans h) (values h)))
    (focus : C → Option C) (key : MarkedTowerStatStateKey) (placed : Nat)
    (sameFocus : ∀ h,(plans h).focus=focus)
    (sameKey : ∀ h,markedTowerStatPhysicalStateKey cones frees (plans h) (values h)=key)
    (samePlaced : ∀ h,(layerPlacedNodeListing cones frees (plans h)).elements.length=placed)
    (live : markedTowerStatStateLive (markedTowerStatAggregateInputSum
      (family.elements.map (fun h => markedTowerStatPhysicalStateValue (weights h) frees (plans h) (values h))))=true)
    (layers : MarkedTowerStatLayerArray (cones.elements.length+frees.elements.length+1)) (cache : MarkedTowerStatHelperContext)
    (index : Fin (cones.elements.length+frees.elements.length+1)) (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    ∃ inside : ∀ record∈markedTowerStatNativeRecords cones focus key,placed+markedTowerStatKeyIncrement cones record<cones.elements.length+frees.elements.length+1,
      (∀ record∈markedTowerStatNativeRecords cones focus key,placed<placed+markedTowerStatKeyIncrement cones record) ∧
      markedTowerStatStateObservation slot
        ((markedTowerStatLayerRecordLoop cones focus key
          (markedTowerStatAggregateInputSum (family.elements.map (fun h => markedTowerStatPhysicalStateValue (weights h) frees (plans h) (values h))))
          placed (markedTowerStatNativeRecords cones focus key) inside layers cache).1 index) observe=
        markedTowerStatStateObservation slot (layers index) observe+
          (family.elements.map (fun h => ((layerNextSelectionListing cones frees (plans h)).elements.map (fun selected =>
            if (layerPlacedNodeListing cones frees (layerSelectionSuccessor (plans h) selected)).elements.length=index.val
            then markedTowerStatOriginalSelectedCensus cones frees (plans h) selected (values h) (weights h) slot observe else 0)).sum)).sum := by
  let witness : H := Classical.choice (marked_tower_stat_forward_ENTIRE_live_family_nonempty family _ live)
  have routing := marked_tower_stat_array_ENTIRE_original_native_routing cones frees (plans witness) (values witness) (idle witness) (previousZero witness)
  rw [sameFocus witness,sameKey witness,samePlaced witness] at routing
  refine ⟨fun record member => (routing record member).2,fun record member => (routing record member).1,?_⟩
  rw [marked_tower_stat_array_ENTIRE_record_loop_observation]
  exact congrArg (fun n : Int => markedTowerStatStateObservation slot (layers index) observe+n)
    (marked_tower_stat_forward_ENTIRE_original_parent_family_census family cones frees plans values weights idle previousZero returns occupied
      focus key placed index.val sameFocus sameKey samePlaced slot observe)


/-- Literal complete source cone mask. -/
theorem marked_tower_stat_forward_ENTIRE_full_mask_value
    {C : Type} (cones : List C) :
    (markedTowerRefinedSourceDPMaskCode cones (fun _ => true)).val=2^cones.length-1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [markedTowerRefinedSourceDPMaskCode,marked_tower_level_packed_mask_ENTIRE_bits,Nat.testBit_two_pow_sub_one,List.getElem?_map]
  by_cases inside : i<cones.length
  · simp [inside]
  · simp [inside]

theorem marked_tower_stat_forward_ENTIRE_full_mask_iff
    {C : Type} [DecidableEq C] (cones : FiniteListing C) (word : C → Bool) :
    (markedTowerRefinedSourceDPMaskCode cones.elements word).val=2^cones.elements.length-1 ↔ ∀ c,word c=true := by
  rw [←marked_tower_stat_forward_ENTIRE_full_mask_value cones.elements]
  constructor
  · intro same
    have bits := congrArg (markedTowerStatDecodeMask cones) same
    rw [marked_tower_stat_key_ENTIRE_decode_physical_mask,marked_tower_stat_key_ENTIRE_decode_physical_mask] at bits
    exact fun c => congrFun bits c
  · intro all
    have same : word=(fun _ => true) := funext all
    rw [same]

/-- The real statistical source terminal test uses the INTEGER OR
and exact allc=(1<<c)-1, plus unplaced and pending-return status. -/
noncomputable def markedTowerStatKeyTerminal {C : Type} (cones : FiniteListing C) (key : MarkedTowerStatStateKey) : Bool :=
  decide (key.1 ||| key.2.1=2^cones.elements.length-1 ∧ key.2.2.2.2.1=0 ∧ key.2.2.2.2.2.1≠1)

/-- On every ORIGINAL encoded key, the literal integer terminal test
is exactly the protected source's physical terminal predicate. -/
theorem marked_tower_stat_forward_ENTIRE_original_terminal_projection
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) :
    markedTowerStatKeyTerminal cones (markedTowerStatPhysicalStateKey cones frees plan value)=
      markedTowerPlainSourceDPTerminal cones (markedTowerStatKeyPlainCache cones (markedTowerStatPhysicalStateKey cones frees plan value)) := by
  dsimp only [markedTowerStatKeyTerminal,markedTowerStatPhysicalStateKey,markedTowerPlainSourceDPTerminal,markedTowerStatKeyPlainCache]
  rw [marked_tower_stat_key_ENTIRE_decode_physical_mask,marked_tower_stat_key_ENTIRE_decode_physical_mask]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,layer_plain_production_all_true]
  rw [←marked_tower_stat_stage_ENTIRE_mask_or,marked_tower_stat_forward_ENTIRE_full_mask_iff]

/-- Terminal source rows perform NO outgoing helper requests: their
ENTIRE literal native record schedule is empty. -/
theorem marked_tower_stat_forward_ENTIRE_original_terminal_records_empty
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (previousZero : LayerRefinedProductionPreviousZero plan value)
    (terminal : markedTowerStatKeyTerminal cones (markedTowerStatPhysicalStateKey cones frees plan value)=true) :
    markedTowerStatNativeRecords cones plan.focus (markedTowerStatPhysicalStateKey cones frees plan value)=[] := by
  rw [marked_tower_stat_forward_ENTIRE_original_terminal_projection,
    marked_tower_stat_key_ENTIRE_original_plain_projection cones frees plan value idle previousZero] at terminal
  rw [marked_tower_stat_key_ENTIRE_original_native_records cones frees plan value idle previousZero,
    marked_tower_plain_source_dp_ENTIRE_terminal_records_empty cones plan.focus _ terminal]
  rfl

/-- ACTUAL array/helper projection of source dictionary iteration:
read the literal ordered snapshot, skip outgoing work at terminal rows,
otherwise execute each row's entire record scan, threading the context.
Terminal result-dictionary emission is a separate remaining obligation. -/
noncomputable def markedTowerStatLayerOutgoingEntryLoop {capacity : Nat} {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (placed : Nat) :
    (entries : MarkedTowerStatStateTable) →
    (∀ entry∈entries,∀ record∈markedTowerStatNativeRecords cones focus entry.1,
      placed+markedTowerStatKeyIncrement cones record<capacity) →
    MarkedTowerStatLayerArray capacity → MarkedTowerStatHelperContext →
      MarkedTowerStatLayerArray capacity×MarkedTowerStatHelperContext
  | [],_,layers,cache => (layers,cache)
  | entry::entries,inside,layers,cache =>
    let run := if markedTowerStatKeyTerminal cones entry.1 then (layers,cache)
      else markedTowerStatLayerRecordLoop cones focus entry.1 entry.2 placed (markedTowerStatNativeRecords cones focus entry.1)
        (inside entry List.mem_cons_self) layers cache
    markedTowerStatLayerOutgoingEntryLoop cones focus placed entries
      (fun row member => inside row (List.mem_cons_of_mem _ member)) run.1 run.2

/-- ENTIRE ordered dictionary iteration retains EACH actual target
index and exact row-to-row helper context; all9 observations add. -/
theorem marked_tower_stat_forward_ENTIRE_outgoing_entry_loop_observation
    {capacity : Nat} {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) (placed : Nat)
    (entries : MarkedTowerStatStateTable)
    (inside : ∀ entry∈entries,∀ record∈markedTowerStatNativeRecords cones focus entry.1,placed+markedTowerStatKeyIncrement cones record<capacity)
    (layers : MarkedTowerStatLayerArray capacity) (cache : MarkedTowerStatHelperContext) (index : Fin capacity)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    markedTowerStatStateObservation slot
      ((markedTowerStatLayerOutgoingEntryLoop cones focus placed entries inside layers cache).1 index) observe=
      markedTowerStatStateObservation slot (layers index) observe+
        (entries.map (fun entry => if markedTowerStatKeyTerminal cones entry.1 then 0
          else markedTowerStatNativeArrayCensus cones focus entry.1 entry.2 placed index.val slot observe)).sum := by
  induction entries generalizing layers cache with
  | nil => simp only [markedTowerStatLayerOutgoingEntryLoop,List.map_nil,List.sum_nil,Int.add_zero]
  | cons entry entries ih =>
    dsimp only [markedTowerStatLayerOutgoingEntryLoop]
    rw [ih,List.map_cons,List.sum_cons]
    by_cases terminal : markedTowerStatKeyTerminal cones entry.1=true
    · simp only [ite_eq_left terminal,Int.zero_add]
    · simp only [ite_eq_right terminal]
      rw [marked_tower_stat_array_ENTIRE_record_loop_observation]
      change (_+_)+_= _+(_+_)
      exact Int.add_assoc _ _ _

/-- ALL current/earlier literal dictionaries survive ENTIRE outgoing
entry iteration, establishing stable source dictionary traversal. -/
theorem marked_tower_stat_forward_ENTIRE_outgoing_prefix_unchanged
    {capacity : Nat} {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) (placed : Nat)
    (entries : MarkedTowerStatStateTable)
    (inside : ∀ entry∈entries,∀ record∈markedTowerStatNativeRecords cones focus entry.1,placed+markedTowerStatKeyIncrement cones record<capacity)
    (later : ∀ entry∈entries,∀ record∈markedTowerStatNativeRecords cones focus entry.1,placed<placed+markedTowerStatKeyIncrement cones record)
    (layers : MarkedTowerStatLayerArray capacity) (cache : MarkedTowerStatHelperContext) (index : Fin capacity)
    (earlier : index.val≤placed) :
    (markedTowerStatLayerOutgoingEntryLoop cones focus placed entries inside layers cache).1 index=layers index := by
  induction entries generalizing layers cache with
  | nil => rfl
  | cons entry entries ih =>
    dsimp only [markedTowerStatLayerOutgoingEntryLoop]
    rw [ih _ (fun row member => later row (List.mem_cons_of_mem _ member))]
    by_cases terminal : markedTowerStatKeyTerminal cones entry.1=true
    · simp only [ite_eq_left terminal]
    · simp only [ite_eq_right terminal]
      apply marked_tower_stat_array_ENTIRE_record_loop_untouched
      intro record member
      have forward := later entry List.mem_cons_self record member
      omega

/-- The whole ACTUAL outgoing dictionary iteration preserves all
unique live keys, including signed zero-mass pointed payloads. -/
theorem marked_tower_stat_forward_ENTIRE_outgoing_entry_loop_valid
    {capacity : Nat} {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) (placed : Nat)
    (entries : MarkedTowerStatStateTable)
    (inside : ∀ entry∈entries,∀ record∈markedTowerStatNativeRecords cones focus entry.1,placed+markedTowerStatKeyIncrement cones record<capacity)
    (layers : MarkedTowerStatLayerArray capacity) (cache : MarkedTowerStatHelperContext)
    (valid : ∀ index,MarkedTowerStatStateTableValid (layers index)) :
    ∀ index,MarkedTowerStatStateTableValid ((markedTowerStatLayerOutgoingEntryLoop cones focus placed entries inside layers cache).1 index) := by
  induction entries generalizing layers cache with
  | nil => exact valid
  | cons entry entries ih =>
    dsimp only [markedTowerStatLayerOutgoingEntryLoop]
    apply ih
    by_cases terminal : markedTowerStatKeyTerminal cones entry.1=true
    · simpa only [ite_eq_left terminal] using valid
    · simp only [ite_eq_right terminal]
      exact marked_tower_stat_array_ENTIRE_record_loop_valid cones focus entry.1 entry.2 placed _ _ layers cache valid


/-- END-TO-END one ENTIRE actual placed-layer dictionary iteration.
The snapshot is literally layers[placed], with ALL stored live rows in
source order. Each row's complete physical family supplies its nine
payloads; genuine invariants derive all physical routing and phase
facts. The loop counts EVERY member's ALL next selections at EACH
actual destination, retains exact helper history, preserves ALL earlier
literal dictionaries, and keeps unique live keys throughout the array.
Constructing this representation for every layer from startup remains
the whole-prefix obligation; it is NOT assumed as a graph grammar. -/
theorem marked_tower_stat_forward_ENTIRE_original_dictionary_snapshot_execution
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (focus : C → Option C)
    (layers : MarkedTowerStatLayerArray (cones.elements.length+frees.elements.length+1))
    (placed index : Fin (cones.elements.length+frees.elements.length+1))
    (H : (MarkedTowerStatStateKey×MarkedTowerStatStateValue) → Type)
    (families : ∀ entry,FiniteListing (H entry))
    (plans : ∀ entry,H entry → LayerPrefixPlan C F) (values : ∀ entry,H entry → LayerTrackedValues F) (weights : ∀ entry,H entry → Int)
    (idle : ∀ entry∈layers placed,∀ h,LayerIdleSourceCounterInvariant (plans entry h) (values entry h))
    (previousZero : ∀ entry∈layers placed,∀ h,LayerRefinedProductionPreviousZero (plans entry h) (values entry h))
    (returns : ∀ entry∈layers placed,∀ h,LayerReturnCounterInvariant (plans entry h) (values entry h))
    (occupied : ∀ entry∈layers placed,∀ h,LayerPlainCountOccupied (layerPlainCountStateOfPlan frees (plans entry h) (values entry h)))
    (sameFocus : ∀ entry∈layers placed,∀ h,(plans entry h).focus=focus)
    (sameKey : ∀ entry∈layers placed,∀ h,markedTowerStatPhysicalStateKey cones frees (plans entry h) (values entry h)=entry.1)
    (samePlaced : ∀ entry∈layers placed,∀ h,(layerPlacedNodeListing cones frees (plans entry h)).elements.length=placed.val)
    (samePayload : ∀ entry∈layers placed,entry.2=markedTowerStatAggregateInputSum ((families entry).elements.map (fun h =>
      markedTowerStatPhysicalStateValue (weights entry h) frees (plans entry h) (values entry h))))
    (valid : ∀ i,MarkedTowerStatStateTableValid (layers i)) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    ∃ inside : ∀ entry∈layers placed,∀ record∈markedTowerStatNativeRecords cones focus entry.1,
        placed.val+markedTowerStatKeyIncrement cones record<cones.elements.length+frees.elements.length+1,
      (∀ entry∈layers placed,∀ record∈markedTowerStatNativeRecords cones focus entry.1,
        placed.val<placed.val+markedTowerStatKeyIncrement cones record) ∧
      (∀ earlier : Fin (cones.elements.length+frees.elements.length+1),earlier.val≤placed.val →
        (markedTowerStatLayerOutgoingEntryLoop cones focus placed.val (layers placed) inside layers cache).1 earlier=layers earlier) ∧
      (∀ i,MarkedTowerStatStateTableValid
        ((markedTowerStatLayerOutgoingEntryLoop cones focus placed.val (layers placed) inside layers cache).1 i)) ∧
      markedTowerStatStateObservation slot
        ((markedTowerStatLayerOutgoingEntryLoop cones focus placed.val (layers placed) inside layers cache).1 index) observe=
        markedTowerStatStateObservation slot (layers index) observe+
          ((layers placed).map (fun entry => ((families entry).elements.map (fun h =>
            ((layerNextSelectionListing cones frees (plans entry h)).elements.map (fun selected =>
              if (layerPlacedNodeListing cones frees (layerSelectionSuccessor (plans entry h) selected)).elements.length=index.val
              then markedTowerStatOriginalSelectedCensus cones frees (plans entry h) selected (values entry h) (weights entry h) slot observe else 0)).sum)).sum)).sum := by
  have supported : ∀ entry∈layers placed,Nonempty (H entry) := by
    intro entry member
    apply marked_tower_stat_forward_ENTIRE_live_family_nonempty (families entry)
    rw [←samePayload entry member]
    exact (valid placed).2 entry member
  have routing : ∀ entry∈layers placed,∀ record∈markedTowerStatNativeRecords cones focus entry.1,
      placed.val<placed.val+markedTowerStatKeyIncrement cones record ∧
      placed.val+markedTowerStatKeyIncrement cones record<cones.elements.length+frees.elements.length+1 := by
    intro entry member
    let witness : H entry := Classical.choice (supported entry member)
    have route := marked_tower_stat_array_ENTIRE_original_native_routing cones frees (plans entry witness) (values entry witness)
      (idle entry member witness) (previousZero entry member witness)
    rw [sameFocus entry member witness,sameKey entry member witness,samePlaced entry member witness] at route
    exact route
  let inside := fun entry member record recordMember => (routing entry member record recordMember).2
  have later := fun entry member record recordMember => (routing entry member record recordMember).1
  refine ⟨inside,later,?_,?_,?_⟩
  · intro earlier bound
    exact marked_tower_stat_forward_ENTIRE_outgoing_prefix_unchanged cones focus placed.val (layers placed) inside later layers cache earlier bound
  · exact marked_tower_stat_forward_ENTIRE_outgoing_entry_loop_valid cones focus placed.val (layers placed) inside layers cache valid
  · rw [marked_tower_stat_forward_ENTIRE_outgoing_entry_loop_observation]
    apply congrArg (fun n : Int => markedTowerStatStateObservation slot (layers index) observe+n)
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry member
    have count := marked_tower_stat_forward_ENTIRE_original_parent_family_census (families entry) cones frees
      (plans entry) (values entry) (weights entry) (idle entry member) (previousZero entry member) (returns entry member) (occupied entry member)
      focus entry.1 placed.val index.val (sameFocus entry member) (sameKey entry member) (samePlaced entry member) slot observe
    rw [←samePayload entry member] at count
    by_cases terminal : markedTowerStatKeyTerminal cones entry.1=true
    · rw [ite_eq_left terminal,←count]
      let witness : H entry := Classical.choice (supported entry member)
      have done : markedTowerStatKeyTerminal cones (markedTowerStatPhysicalStateKey cones frees (plans entry witness) (values entry witness))=true := by
        rw [sameKey entry member witness]
        exact terminal
      have empty := marked_tower_stat_forward_ENTIRE_original_terminal_records_empty cones frees (plans entry witness) (values entry witness)
        (idle entry member witness) (previousZero entry member witness) done
      rw [sameFocus entry member witness,sameKey entry member witness] at empty
      simp only [markedTowerStatNativeArrayCensus,empty,List.map_nil,List.sum_nil]
    · rw [ite_eq_right terminal]
      exact count

end ReducibleFlow.Formal

-- FR650: complete independent physical-stock moments, omitted signed fibers, actual outgoing invariant preservation on good edge columns, and literal startup array.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Equality in EVERY actual mass/pointed coordinate determines the
complete signed source payload, including zero-mass live vectors. -/
theorem marked_tower_stat_moments_ENTIRE_payload_ext
    (first second : MarkedTowerStatStateValue)
    (same : ∀ slot,markedTowerStatStateComponent slot first=markedTowerStatStateComponent slot second) : first=second := by
  apply Prod.ext (same none)
  apply Prod.ext
  · exact funext (fun output => same (some (true,output)))
  · exact funext (fun output => same (some (false,output)))

/-- Independent whole physical stock, tested against EVERY full-key
observation in ALL nine payload coordinates. This is an induction
invariant, not a definition of the manuscript graph population. -/
def MarkedTowerStatPhysicalMomentAgreement {H : Type} (family : FiniteListing H)
    (keys : H → MarkedTowerStatStateKey) (inputs : H → MarkedTowerStatStateValue)
    (table : MarkedTowerStatStateTable) : Prop :=
  ∀ slot observe,markedTowerStatStateObservation slot table observe=
    (family.elements.map (fun h => markedTowerStatStateComponent slot (inputs h)*observe (keys h))).sum

noncomputable def markedTowerStatPhysicalKeyFiber {H : Type} (family : FiniteListing H)
    (keys : H → MarkedTowerStatStateKey) (wanted : MarkedTowerStatStateKey) : FiniteListing {h : H // keys h=wanted} :=
  subtypeListing family (fun h => keys h=wanted)

noncomputable def markedTowerStatPhysicalKeyFiberInput {H : Type} (family : FiniteListing H)
    (keys : H → MarkedTowerStatStateKey) (inputs : H → MarkedTowerStatStateValue) (wanted : MarkedTowerStatStateKey) : MarkedTowerStatStateValue :=
  markedTowerStatAggregateInputSum ((markedTowerStatPhysicalKeyFiber family keys wanted).elements.map (fun h => inputs h.val))

theorem marked_tower_stat_moments_ENTIRE_fiber_component
    {H : Type} (family : FiniteListing H) (keys : H → MarkedTowerStatStateKey) (inputs : H → MarkedTowerStatStateValue)
    (wanted : MarkedTowerStatStateKey) (slot : MarkedTowerStatStateSlot) :
    markedTowerStatStateComponent slot (markedTowerStatPhysicalKeyFiberInput family keys inputs wanted)=
      (family.elements.map (fun h => markedTowerStatStateComponent slot (inputs h)*(if keys h=wanted then 1 else 0))).sum := by
  rw [markedTowerStatPhysicalKeyFiberInput,marked_tower_stat_aggregate_ENTIRE_input_sum_components,List.map_map]
  simp only [Function.comp_def]
  rw [markedTowerStatPhysicalKeyFiber,weighted_subtype_sum_integer family (fun h => keys h=wanted) (fun h => markedTowerStatStateComponent slot (inputs h))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  by_cases same : keys h=wanted <;> simp [same]

/-- A missing full source key has zero observed coordinate. -/
theorem marked_tower_stat_moments_ENTIRE_missing_key_observation
    (table : MarkedTowerStatStateTable) (wanted : MarkedTowerStatStateKey)
    (absent : wanted∉table.map Prod.fst) (slot : MarkedTowerStatStateSlot) :
    markedTowerStatStateObservation slot table (fun key => if key=wanted then 1 else 0)=0 := by
  unfold markedTowerStatStateObservation
  have zero : ∀ entry∈table,markedTowerStatStateComponent slot entry.2*(if entry.1=wanted then 1 else 0)=0 := by
    intro entry member
    have different : entry.1≠wanted := fun same => absent (List.mem_map.mpr ⟨entry,member,same⟩)
    rw [ite_eq_right different,Int.mul_zero]
  exact (congrArg List.sum (List.map_congr_left zero)).trans (sum_map_zero_integer _)

/-- A stored full source key reads its UNIQUE actual payload, with
no positivity or choice of dictionary order. -/
theorem marked_tower_stat_moments_ENTIRE_stored_key_observation
    (table : MarkedTowerStatStateTable) (unique : (table.map Prod.fst).Nodup)
    (entry : MarkedTowerStatStateKey×MarkedTowerStatStateValue) (member : entry∈table) (slot : MarkedTowerStatStateSlot) :
    markedTowerStatStateObservation slot table (fun key => if key=entry.1 then 1 else 0)=markedTowerStatStateComponent slot entry.2 := by
  induction table with
  | nil => cases member
  | cons first rest ih =>
    have clean := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with same | there
    · subst entry
      have zero := marked_tower_stat_moments_ENTIRE_missing_key_observation rest first.1 clean.1 slot
      change markedTowerStatStateComponent slot first.2*(if first.1=first.1 then 1 else 0)+
        markedTowerStatStateObservation slot rest (fun key => if key=first.1 then 1 else 0)=_
      simp only [ite_true,Int.mul_one,zero,Int.add_zero]
    · have different : first.1≠entry.1 := fun same => clean.1 (List.mem_map.mpr ⟨entry,there,same.symm⟩)
      change markedTowerStatStateComponent slot first.2*(if first.1=entry.1 then 1 else 0)+
        markedTowerStatStateObservation slot rest (fun key => if key=entry.1 then 1 else 0)=_
      rw [ite_eq_right different,Int.mul_zero,Int.zero_add]
      exact ih clean.2 there

/-- Source-row family equality is DERIVED from the ENTIRE independent
physical stock moment invariant, not supplied as a row callback. -/
theorem marked_tower_stat_moments_ENTIRE_stored_fiber_payload
    {H : Type} (family : FiniteListing H) (keys : H → MarkedTowerStatStateKey) (inputs : H → MarkedTowerStatStateValue)
    (table : MarkedTowerStatStateTable) (unique : (table.map Prod.fst).Nodup)
    (moments : MarkedTowerStatPhysicalMomentAgreement family keys inputs table)
    (entry : MarkedTowerStatStateKey×MarkedTowerStatStateValue) (member : entry∈table) :
    entry.2=markedTowerStatPhysicalKeyFiberInput family keys inputs entry.1 := by
  apply marked_tower_stat_moments_ENTIRE_payload_ext
  intro slot
  have point := moments slot (fun key => if key=entry.1 then 1 else 0)
  rw [marked_tower_stat_moments_ENTIRE_stored_key_observation table unique entry member slot] at point
  exact point.trans (marked_tower_stat_moments_ENTIRE_fiber_component family keys inputs entry.1 slot).symm

/-- EVERY omitted original full-key fiber has all NINE aggregate
coordinates zero, even when the physical fiber is nonempty and signed. -/
theorem marked_tower_stat_moments_ENTIRE_omitted_fiber_zero
    {H : Type} (family : FiniteListing H) (keys : H → MarkedTowerStatStateKey) (inputs : H → MarkedTowerStatStateValue)
    (table : MarkedTowerStatStateTable) (moments : MarkedTowerStatPhysicalMomentAgreement family keys inputs table)
    (wanted : MarkedTowerStatStateKey) (absent : wanted∉table.map Prod.fst) :
    markedTowerStatPhysicalKeyFiberInput family keys inputs wanted=markedTowerStatStateZero := by
  apply marked_tower_stat_moments_ENTIRE_payload_ext
  intro slot
  have point := moments slot (fun key => if key=wanted then 1 else 0)
  rw [marked_tower_stat_moments_ENTIRE_missing_key_observation table wanted absent slot] at point
  rw [marked_tower_stat_moments_ENTIRE_fiber_component]
  rw [←point]
  cases slot with
  | none => rfl
  | some pair => rcases pair with ⟨side,output⟩;cases side <;> rfl

/-- Any arbitrary-weight whole finite stock partitions over the ACTUAL
unique source keys provided every omitted physical-key fiber has zero
TOTAL weight. No individual physical term is assumed zero. -/
theorem marked_tower_stat_moments_ENTIRE_complete_stock_partition
    {H : Type} (family : FiniteListing H) (keys : H → MarkedTowerStatStateKey)
    (table : MarkedTowerStatStateTable) (unique : (table.map Prod.fst).Nodup) (weight : H → Int)
    (omitted : ∀ wanted,wanted∉table.map Prod.fst →
      ((markedTowerStatPhysicalKeyFiber family keys wanted).elements.map (fun h => weight h.val)).sum=0) :
    (table.map (fun entry => ((markedTowerStatPhysicalKeyFiber family keys entry.1).elements.map (fun h => weight h.val)).sum)).sum=
      (family.elements.map weight).sum := by
  let covered := fun h => keys h∈table.map Prod.fst
  have indicator : ∀ h, (table.map (fun entry => if keys h=entry.1 then weight h else 0)).sum=
      (if covered h then weight h else 0) := by
    intro h
    have words : (table.map (fun entry => if keys h=entry.1 then weight h else 0)).sum=
        ((table.map Prod.fst).map (fun key => if key=keys h then weight h else 0)).sum := by
      simp only [List.map_map,Function.comp_def]
      apply congrArg List.sum
      apply List.map_congr_left
      intro entry _
      by_cases same : keys h=entry.1
      · rw [ite_eq_left same,ite_eq_left same.symm]
      · rw [ite_eq_right same,ite_eq_right (Ne.symm same)]
    rw [words]
    by_cases present : covered h
    · rw [ite_eq_left present]
      exact sum_map_single_integer unique (keys h) present (weight h)
    · rw [ite_eq_right present]
      have zero : ∀ key∈table.map Prod.fst,(if key=keys h then weight h else 0)=0 := by
        intro key member
        rw [ite_eq_right (show key≠keys h from fun same => present (show keys h∈table.map Prod.fst from same ▸ member))]
      exact (congrArg List.sum (List.map_congr_left zero)).trans (sum_map_zero_integer _)
  have active : (table.map (fun entry => ((markedTowerStatPhysicalKeyFiber family keys entry.1).elements.map (fun h => weight h.val)).sum)).sum=
      (family.elements.map (fun h => if covered h then weight h else 0)).sum := by
    have fibers : ∀ entry : MarkedTowerStatStateKey×MarkedTowerStatStateValue,
        ((markedTowerStatPhysicalKeyFiber family keys entry.1).elements.map (fun h => weight h.val)).sum=
        (family.elements.map (fun h => if keys h=entry.1 then weight h else 0)).sum := by
      intro entry
      exact weighted_subtype_sum_integer family (fun h => keys h=entry.1) weight
    rw [congrArg List.sum (List.map_congr_left (l := table) (fun entry _ => fibers entry)),sum_map_exchange_integer]
    exact congrArg List.sum (List.map_congr_left (fun h _ => indicator h))
  have missing : (family.elements.map (fun h => if covered h then 0 else weight h)).sum=0 := by
    letI : DecidableEq (FiniteTagImage keys) := fun a b => Classical.propDecidable (a=b)
    have grouped := weighted_tag_grouping_integer family.elements (finiteTagImageListing family keys) (finiteTagImageTag keys)
      weight (fun tag => if tag.val∈table.map Prod.fst then 0 else 1)
    have first : (family.elements.map (fun h => if covered h then 0 else weight h)).sum=
        (family.elements.map (fun h => weight h*(if keys h∈table.map Prod.fst then 0 else 1))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro h _
      change (if covered h then 0 else weight h)=weight h*(if covered h then 0 else 1)
      by_cases yes : covered h
      · simp only [ite_eq_left yes,Int.mul_zero]
      · simp only [ite_eq_right yes,Int.mul_one]
    refine first.trans (grouped.trans ?_)
    have zero : ∀ tag : FiniteTagImage keys,
        (family.elements.map (fun h => if finiteTagImageTag keys h=tag then weight h else 0)).sum*
          (if tag.val∈table.map Prod.fst then 0 else 1)=0 := by
      intro tag
      by_cases present : tag.val∈table.map Prod.fst
      · rw [ite_eq_left present,Int.mul_zero]
      · rw [ite_eq_right present,Int.mul_one]
        have fiber := weighted_subtype_sum_integer family (fun h => keys h=tag.val) weight
        have raw : (family.elements.map (fun h => if finiteTagImageTag keys h=tag then weight h else 0)).sum=
            (family.elements.map (fun h => if keys h=tag.val then weight h else 0)).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro h _
          by_cases same : keys h=tag.val
          · rw [ite_eq_left same,ite_eq_left (Subtype.ext same)]
          · rw [ite_eq_right same,ite_eq_right (fun equal => same (congrArg Subtype.val equal))]
        exact raw.trans (fiber.symm.trans (omitted tag.val present))
    exact (congrArg List.sum (List.map_congr_left (fun tag _ => zero tag))).trans (sum_map_zero_integer _)
  have split : (family.elements.map weight).sum=
      (family.elements.map (fun h => if covered h then weight h else 0)).sum+
      (family.elements.map (fun h => if covered h then 0 else weight h)).sum := by
    rw [←sum_map_add_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro h _
    by_cases yes : covered h <;> simp [yes]
  rw [missing,Int.add_zero] at split
  exact active.trans split.symm


/-- END-TO-END complete-stock preservation step for ENTIRE actual
layers[placed] outgoing dictionary execution. The ONLY representation
premise is equality of ALL nine moments against the independent WHOLE
physical stock. Stored-row families, support, bounds, omitted-fiber
cancellation and source terminal skips are DERIVED, not supplied as
family callbacks. EVERY physical parent contributes its ALL original
next selections at EACH real target, even when its key is not stored. -/
theorem marked_tower_stat_moments_ENTIRE_original_complete_stock_execution
    {H C F : Type} [DecidableEq C] [DecidableEq F] (family : FiniteListing H) (cones : FiniteListing C) (frees : FiniteListing F)
    (plans : H → LayerPrefixPlan C F) (values : H → LayerTrackedValues F) (weights : H → Int)
    (idle : ∀ h,LayerIdleSourceCounterInvariant (plans h) (values h))
    (previousZero : ∀ h,LayerRefinedProductionPreviousZero (plans h) (values h))
    (returns : ∀ h,LayerReturnCounterInvariant (plans h) (values h))
    (occupied : ∀ h,LayerPlainCountOccupied (layerPlainCountStateOfPlan frees (plans h) (values h)))
    (focus : C → Option C) (layers : MarkedTowerStatLayerArray (cones.elements.length+frees.elements.length+1))
    (placed index : Fin (cones.elements.length+frees.elements.length+1))
    (sameFocus : ∀ h,(plans h).focus=focus)
    (samePlaced : ∀ h,(layerPlacedNodeListing cones frees (plans h)).elements.length=placed.val)
    (moments : MarkedTowerStatPhysicalMomentAgreement family
      (fun h => markedTowerStatPhysicalStateKey cones frees (plans h) (values h))
      (fun h => markedTowerStatPhysicalStateValue (weights h) frees (plans h) (values h)) (layers placed))
    (valid : ∀ i,MarkedTowerStatStateTableValid (layers i)) (cache : MarkedTowerStatHelperContext)
    (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    ∃ inside : ∀ entry∈layers placed,∀ record∈markedTowerStatNativeRecords cones focus entry.1,
        placed.val+markedTowerStatKeyIncrement cones record<cones.elements.length+frees.elements.length+1,
      (∀ entry∈layers placed,∀ record∈markedTowerStatNativeRecords cones focus entry.1,
        placed.val<placed.val+markedTowerStatKeyIncrement cones record) ∧
      (∀ earlier : Fin (cones.elements.length+frees.elements.length+1),earlier.val≤placed.val →
        (markedTowerStatLayerOutgoingEntryLoop cones focus placed.val (layers placed) inside layers cache).1 earlier=layers earlier) ∧
      (∀ i,MarkedTowerStatStateTableValid
        ((markedTowerStatLayerOutgoingEntryLoop cones focus placed.val (layers placed) inside layers cache).1 i)) ∧
      markedTowerStatStateObservation slot
        ((markedTowerStatLayerOutgoingEntryLoop cones focus placed.val (layers placed) inside layers cache).1 index) observe=
        markedTowerStatStateObservation slot (layers index) observe+
          (family.elements.map (fun h => ((layerNextSelectionListing cones frees (plans h)).elements.map (fun selected =>
            if (layerPlacedNodeListing cones frees (layerSelectionSuccessor (plans h) selected)).elements.length=index.val
            then markedTowerStatOriginalSelectedCensus cones frees (plans h) selected (values h) (weights h) slot observe else 0)).sum)).sum := by
  let keys := fun h => markedTowerStatPhysicalStateKey cones frees (plans h) (values h)
  let inputs := fun h => markedTowerStatPhysicalStateValue (weights h) frees (plans h) (values h)
  let fiber := fun entry : MarkedTowerStatStateKey×MarkedTowerStatStateValue => markedTowerStatPhysicalKeyFiber family keys entry.1
  have payload : ∀ entry∈layers placed,entry.2=markedTowerStatAggregateInputSum ((fiber entry).elements.map (fun h => inputs h.val)) := by
    intro entry member
    exact marked_tower_stat_moments_ENTIRE_stored_fiber_payload family keys inputs (layers placed) (valid placed).1 moments entry member
  have run := marked_tower_stat_forward_ENTIRE_original_dictionary_snapshot_execution cones frees focus layers placed index
    (fun entry => {h : H // keys h=entry.1}) fiber
    (fun _ h => plans h.val) (fun _ h => values h.val) (fun _ h => weights h.val)
    (fun _ _ h => idle h.val) (fun _ _ h => previousZero h.val) (fun _ _ h => returns h.val) (fun _ _ h => occupied h.val)
    (fun _ _ h => sameFocus h.val) (fun _ _ h => h.property) (fun _ _ h => samePlaced h.val)
    payload valid cache slot observe
  obtain ⟨inside,later,earlierStable,liveAfter,actual⟩ := run
  refine ⟨inside,later,earlierStable,liveAfter,actual.trans ?_⟩
  let future := fun h : H => ((layerNextSelectionListing cones frees (plans h)).elements.map (fun selected =>
    if (layerPlacedNodeListing cones frees (layerSelectionSuccessor (plans h) selected)).elements.length=index.val
    then markedTowerStatOriginalSelectedCensus cones frees (plans h) selected (values h) (weights h) slot observe else 0)).sum
  have omitted : ∀ wanted,wanted∉(layers placed).map Prod.fst →
      ((markedTowerStatPhysicalKeyFiber family keys wanted).elements.map (fun h => future h.val)).sum=0 := by
    intro wanted absent
    have zero := marked_tower_stat_moments_ENTIRE_omitted_fiber_zero family keys inputs (layers placed) moments wanted absent
    exact marked_tower_stat_forward_ENTIRE_original_zero_family (markedTowerStatPhysicalKeyFiber family keys wanted) cones frees
      (fun h => plans h.val) (fun h => values h.val) (fun h => weights h.val)
      (fun h => idle h.val) (fun h => previousZero h.val) (fun h => returns h.val) (fun h => occupied h.val)
      focus wanted placed.val index.val (fun h => sameFocus h.val) (fun h => h.property) (fun h => samePlaced h.val) zero slot observe
  exact congrArg (fun n : Int => markedTowerStatStateObservation slot (layers index) observe+n)
    (marked_tower_stat_moments_ENTIRE_complete_stock_partition family keys (layers placed) (valid placed).1 future omitted)


/-- Independent original physical successor stock: EVERY original
legal next selection and EVERY good original edge-column configuration.
It is NOT the numerical source record/regime/cache population. -/
abbrev MarkedTowerStatOriginalGoodChild {H C F : Type} (plans : H → LayerPrefixPlan C F) :=
  Sigma (fun h => Sigma (fun selected : LayerNextSelection (plans h) => LayerGoodNextConfiguration (plans h) selected.val))

noncomputable def markedTowerStatOriginalGoodChildListing
    {H C F : Type} (family : FiniteListing H) (cones : FiniteListing C) (frees : FiniteListing F)
    (plans : H → LayerPrefixPlan C F) : FiniteListing (MarkedTowerStatOriginalGoodChild plans) :=
  sigmaListing family (fun h => sigmaListing (layerNextSelectionListing cones frees (plans h))
    (fun selected => layerGoodConfigurationListing (layerNextTargetListing cones frees selected.val) frees (LayerNextProfiles (plans h) selected.val)))

noncomputable def markedTowerStatOriginalGoodChildPlan
    {H C F : Type} (plans : H → LayerPrefixPlan C F) (child : MarkedTowerStatOriginalGoodChild plans) : LayerPrefixPlan C F :=
  layerSelectionSuccessor (plans child.1) child.2.1

noncomputable def markedTowerStatOriginalGoodChildValues
    {H C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plans : H → LayerPrefixPlan C F)
    (values : H → LayerTrackedValues F) (child : MarkedTowerStatOriginalGoodChild plans) : LayerTrackedValues F :=
  layerRawTrackedNext cones frees (plans child.1) child.2.1 child.2.2.val (values child.1)

noncomputable def markedTowerStatOriginalGoodChildFiber
    {H C F : Type} (family : FiniteListing H) (cones : FiniteListing C) (frees : FiniteListing F)
    (plans : H → LayerPrefixPlan C F) (index : Nat) :
    FiniteListing {child : MarkedTowerStatOriginalGoodChild plans //
      (layerPlacedNodeListing cones frees (markedTowerStatOriginalGoodChildPlan plans child)).elements.length=index} :=
  subtypeListing (markedTowerStatOriginalGoodChildListing family cones frees plans) _

/-- Original signed source columns count the actual GOOD physical
edge-column stock at every real target index, for ALL9/full-key tests. -/
theorem marked_tower_stat_moments_ENTIRE_original_good_child_census
    {H C F : Type} (family : FiniteListing H) (cones : FiniteListing C) (frees : FiniteListing F)
    (plans : H → LayerPrefixPlan C F) (values : H → LayerTrackedValues F) (weights : H → Int)
    (index : Nat) (slot : MarkedTowerStatStateSlot) (observe : MarkedTowerStatStateKey → Int) :
    ((markedTowerStatOriginalGoodChildFiber family cones frees plans index).elements.map (fun child =>
      markedTowerStatStateComponent slot (markedTowerStatPhysicalStateValue (weights child.val.1) frees
        (markedTowerStatOriginalGoodChildPlan plans child.val) (markedTowerStatOriginalGoodChildValues cones frees plans values child.val))*
      observe (markedTowerStatPhysicalStateKey cones frees
        (markedTowerStatOriginalGoodChildPlan plans child.val) (markedTowerStatOriginalGoodChildValues cones frees plans values child.val)))).sum=
    (family.elements.map (fun h => ((layerNextSelectionListing cones frees (plans h)).elements.map (fun selected =>
      if (layerPlacedNodeListing cones frees (layerSelectionSuccessor (plans h) selected)).elements.length=index
      then markedTowerStatOriginalSelectedCensus cones frees (plans h) selected (values h) (weights h) slot observe else 0)).sum)).sum := by
  rw [markedTowerStatOriginalGoodChildFiber,weighted_subtype_sum_integer
    (markedTowerStatOriginalGoodChildListing family cones frees plans)
    (fun child => (layerPlacedNodeListing cones frees (markedTowerStatOriginalGoodChildPlan plans child)).elements.length=index)
    (fun child => markedTowerStatStateComponent slot (markedTowerStatPhysicalStateValue (weights child.1) frees
      (markedTowerStatOriginalGoodChildPlan plans child) (markedTowerStatOriginalGoodChildValues cones frees plans values child))*
      observe (markedTowerStatPhysicalStateKey cones frees (markedTowerStatOriginalGoodChildPlan plans child)
        (markedTowerStatOriginalGoodChildValues cones frees plans values child))),
    markedTowerStatOriginalGoodChildListing,weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  rw [weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  dsimp only [markedTowerStatOriginalGoodChildPlan,markedTowerStatOriginalGoodChildValues]
  by_cases target : (layerPlacedNodeListing cones frees (layerSelectionSuccessor (plans h) selected)).elements.length=index
  · simp only [ite_eq_left target]
    symm
    change layerNextSignedRowsSum cones frees (plans h) selected (fun config =>
      markedTowerStatStateComponent slot (markedTowerStatPhysicalStateValue (weights h) frees (layerSelectionSuccessor (plans h) selected)
        (layerRawTrackedNext cones frees (plans h) selected config (values h)))*
      observe (markedTowerStatPhysicalStateKey cones frees (layerSelectionSuccessor (plans h) selected)
        (layerRawTrackedNext cones frees (plans h) selected config (values h))))=_
    refine (layer_next_signed_rows_sum_good cones frees (plans h) selected _).trans ?_
    apply congrArg List.sum
    apply List.map_congr_left
    intro config _
    exact (ite_eq_left target).symm
  · rw [ite_eq_right target]
    have zero : ∀ config : LayerGoodNextConfiguration (plans h) selected.val,
        (if (layerPlacedNodeListing cones frees (layerSelectionSuccessor (plans h) selected)).elements.length=index
        then markedTowerStatStateComponent slot (markedTowerStatPhysicalStateValue (weights h) frees (layerSelectionSuccessor (plans h) selected)
          (layerRawTrackedNext cones frees (plans h) selected config.val (values h)))*
          observe (markedTowerStatPhysicalStateKey cones frees (layerSelectionSuccessor (plans h) selected)
            (layerRawTrackedNext cones frees (plans h) selected config.val (values h))) else 0)=0 := by
      intro config
      exact ite_eq_right target
    exact (congrArg List.sum (List.map_congr_left (fun config _ => zero config))).trans (sum_map_zero_integer _)

/-- Actual outgoing dictionary execution preserves the complete
physical moment invariant after adding the INDEPENDENT good-child
stock to the previous target stock. Neither target populations nor
source row families are assumed equal by a callback. This is the
load-bearing one-placed-layer invariant step for the whole forward loop. -/
theorem marked_tower_stat_moments_ENTIRE_original_good_stock_step
    {A H C F : Type} [DecidableEq C] [DecidableEq F] (family : FiniteListing H) (cones : FiniteListing C) (frees : FiniteListing F)
    (plans : H → LayerPrefixPlan C F) (values : H → LayerTrackedValues F) (weights : H → Int)
    (idle : ∀ h,LayerIdleSourceCounterInvariant (plans h) (values h))
    (previousZero : ∀ h,LayerRefinedProductionPreviousZero (plans h) (values h))
    (returns : ∀ h,LayerReturnCounterInvariant (plans h) (values h))
    (occupied : ∀ h,LayerPlainCountOccupied (layerPlainCountStateOfPlan frees (plans h) (values h)))
    (focus : C → Option C) (layers : MarkedTowerStatLayerArray (cones.elements.length+frees.elements.length+1))
    (placed index : Fin (cones.elements.length+frees.elements.length+1))
    (sameFocus : ∀ h,(plans h).focus=focus)
    (samePlaced : ∀ h,(layerPlacedNodeListing cones frees (plans h)).elements.length=placed.val)
    (moments : MarkedTowerStatPhysicalMomentAgreement family
      (fun h => markedTowerStatPhysicalStateKey cones frees (plans h) (values h))
      (fun h => markedTowerStatPhysicalStateValue (weights h) frees (plans h) (values h)) (layers placed))
    (oldStock : FiniteListing A) (oldKeys : A → MarkedTowerStatStateKey) (oldInputs : A → MarkedTowerStatStateValue)
    (oldMoments : MarkedTowerStatPhysicalMomentAgreement oldStock oldKeys oldInputs (layers index))
    (valid : ∀ i,MarkedTowerStatStateTableValid (layers i)) (cache : MarkedTowerStatHelperContext) :
    ∃ inside : ∀ entry∈layers placed,∀ record∈markedTowerStatNativeRecords cones focus entry.1,
        placed.val+markedTowerStatKeyIncrement cones record<cones.elements.length+frees.elements.length+1,
      MarkedTowerStatPhysicalMomentAgreement
        (sumListing oldStock (markedTowerStatOriginalGoodChildFiber family cones frees plans index.val))
        (fun point => match point with
          | .inl old => oldKeys old
          | .inr child => markedTowerStatPhysicalStateKey cones frees (markedTowerStatOriginalGoodChildPlan plans child.val)
              (markedTowerStatOriginalGoodChildValues cones frees plans values child.val))
        (fun point => match point with
          | .inl old => oldInputs old
          | .inr child => markedTowerStatPhysicalStateValue (weights child.val.1) frees (markedTowerStatOriginalGoodChildPlan plans child.val)
              (markedTowerStatOriginalGoodChildValues cones frees plans values child.val))
        ((markedTowerStatLayerOutgoingEntryLoop cones focus placed.val (layers placed) inside layers cache).1 index) := by
  obtain ⟨inside,_,_,_,_⟩ := marked_tower_stat_moments_ENTIRE_original_complete_stock_execution family cones frees plans values weights
    idle previousZero returns occupied focus layers placed index sameFocus samePlaced moments valid cache none (fun _ => 0)
  refine ⟨inside,?_⟩
  intro slot observe
  obtain ⟨insideAgain,_,_,_,execution⟩ := marked_tower_stat_moments_ENTIRE_original_complete_stock_execution family cones frees plans values weights
    idle previousZero returns occupied focus layers placed index sameFocus samePlaced moments valid cache slot observe
  change markedTowerStatStateObservation slot
    ((markedTowerStatLayerOutgoingEntryLoop cones focus placed.val (layers placed) insideAgain layers cache).1 index) observe=_
  rw [execution,oldMoments slot observe,←marked_tower_stat_moments_ENTIRE_original_good_child_census family cones frees plans values weights index.val slot observe]
  simp only [sumListing,List.map_append,List.sum_append,List.map_map,Function.comp_def]


/-- Literal source startup array: exactly layers[0] has one mass-one,
eight-zero-powers state; every other dictionary is genuinely empty.
The optional return is removed from ordinary nf but retains its own flag. -/
noncomputable def markedTowerStatSourceStartupArray
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (ret : Option F) :
    MarkedTowerStatLayerArray (cones.elements.length+frees.elements.length+1) :=
  fun index => if index.val=0 then
    [((0,0,(0,0,0,0),(0,0,0,0),frees.elements.length-bitValue ret.isSome,if ret.isSome then 1 else 0,0,0,0),
      (1,fun _ => 0,fun _ => 0))] else []

/-- The ENTIRE literal source startup array satisfies the independent
physical moment invariant: one genuine ORIGINAL empty prefix at index
zero, and NO physical prefix at any other index. No sample bound is used. -/
theorem marked_tower_stat_moments_ENTIRE_original_startup_array
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (first : plan.depth=0)
    (index : Fin (cones.elements.length+frees.elements.length+1)) :
    MarkedTowerStatPhysicalMomentAgreement (subtypeListing unitListing (fun _ : Unit => index.val=0))
      (fun _ => markedTowerStatPhysicalStateKey cones frees plan (layerZeroTrackedValues F))
      (fun _ => markedTowerStatPhysicalStateValue 1 frees plan (layerZeroTrackedValues F))
      (markedTowerStatSourceStartupArray cones frees plan.ret index) := by
  intro slot observe
  rw [weighted_subtype_sum_integer unitListing (fun _ : Unit => index.val=0)
    (fun _ => markedTowerStatStateComponent slot (markedTowerStatPhysicalStateValue 1 frees plan (layerZeroTrackedValues F))*
      observe (markedTowerStatPhysicalStateKey cones frees plan (layerZeroTrackedValues F)))]
  have actual := marked_tower_stat_initial_ENTIRE_literal_startup cones frees plan first
  rw [actual.1,actual.2.1]
  by_cases here : index.val=0
  · simp only [markedTowerStatSourceStartupArray,ite_eq_left here]
    rfl
  · simp only [markedTowerStatSourceStartupArray,ite_eq_right here]
    rfl

/-- All startup dictionaries satisfy the ACTUAL unique/live invariant. -/
theorem marked_tower_stat_moments_ENTIRE_original_startup_array_valid
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (first : plan.depth=0) :
    ∀ index,MarkedTowerStatStateTableValid (markedTowerStatSourceStartupArray cones frees plan.ret index) := by
  intro index
  have actual := marked_tower_stat_initial_ENTIRE_literal_startup cones frees plan first
  have valid := marked_tower_stat_initial_ENTIRE_startup_dictionary_valid cones frees plan
  rw [actual.1,actual.2.1] at valid
  by_cases here : index.val=0
  · simpa only [markedTowerStatSourceStartupArray,ite_eq_left here] using valid
  · simp only [markedTowerStatSourceStartupArray,ite_eq_right here]
    exact ⟨List.nodup_nil,fun entry member => False.elim (List.not_mem_nil member)⟩

end ReducibleFlow.Formal

-- FR651: actual edge-history guards/root/children, independent finite history stocks, complete all-placed physical moments, and deterministic source-only array/cache execution.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Every actual prefix edge history derives idle counters directly
from eligibility; no source regime or desired coarse grammar is given. -/
theorem marked_tower_stat_history_ENTIRE_idle
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (history : LayerGoodPrefixConfiguration plan) :
    LayerIdleSourceCounterInvariant plan (layerPrefixTrackedValues cones frees plan history) := by
  intro source idle
  have absent : ∀ target : LayerPlacedNode plan,¬(history.val target).val.freeSources source := by
    intro target edge
    have eligible := (history.val target).property source edge
    change 0<plan.position (.inr source) ∧ plan.position (.inr source)<plan.position target.val ∧ plan.ret≠some source at eligible
    rcases idle with unplaced | virtual
    · omega
    · exact eligible.2.2 virtual
  constructor
  · exact (selection_size_zero_iff_absent (layerPlacedNodeListing cones frees plan) _).mpr (fun target chosen => absent target chosen.2)
  · change (match plan.ret with | none => 0 | some r => layerPrefixReturnShotCount cones frees plan history source r)=0
    cases plan.ret with
    | none => rfl
    | some r => exact (selection_size_zero_iff_absent (layerPlacedNodeListing cones frees plan) _).mpr (fun target chosen => absent target chosen.2)

theorem marked_tower_stat_history_ENTIRE_previous_zero
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (history : LayerGoodPrefixConfiguration plan) :
    LayerRefinedProductionPreviousZero plan (layerPrefixTrackedValues cones frees plan history) := by
  intro source previous
  have newest := ((layer_placement_cohort_previous plan (.inr source)).mp previous).2
  refine ⟨layer_prefix_tracked_previous_degree_zero cones frees plan history source previous,?_⟩
  change (match plan.ret with | none => 0 | some r => layerPrefixReturnShotCount cones frees plan history source r)=0
  cases plan.ret with
  | none => rfl
  | some r => exact layer_prefix_newest_return_shot_zero cones frees plan history source r newest

theorem marked_tower_stat_history_ENTIRE_returns
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (history : LayerGoodPrefixConfiguration plan) :
    LayerReturnCounterInvariant plan (layerPrefixTrackedValues cones frees plan history) := by
  have noTarget : ¬LayerReturnPlaced plan → ∀ r,plan.ret=some r →
      ∀ target : LayerPlacedNode plan,¬target.val=.inr r := by
    intro absent r same target named
    exact absent ⟨r,same,named ▸ target.property⟩
  constructor
  · refine ⟨layer_prefix_tracked_return_direct_bound cones frees plan history,?_⟩
    intro absent
    change (match plan.ret with
      | none => 0
      | some r => selectionSize (layerPlacedNodeListing cones frees plan).elements
          (fun target => target.val=.inr r ∧ (history.val target).val.direct=true))=0
    cases same : plan.ret with
    | none => rfl
    | some r => exact (selection_size_zero_iff_absent _ _).mpr (fun target chosen => noTarget absent r same target chosen.1)
  · intro source
    refine ⟨layer_prefix_tracked_return_shot_bound cones frees plan history source,?_⟩
    intro absent
    change (match plan.ret with | none => 0 | some r => layerPrefixReturnShotCount cones frees plan history source r)=0
    cases same : plan.ret with
    | none => rfl
    | some r =>
      exact (selection_size_zero_iff_absent (layerPlacedNodeListing cones frees plan) _).mpr
        (fun target chosen => noTarget absent r same target chosen.1)

/-- Actual physical edge history, literal tracked counters, header and
return pins. Root/child constructors below DERIVE every field. -/
structure MarkedTowerStatOriginalPhysicalHistory
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (focus : C → Option C) (ret : Option F) where
  plan : LayerPrefixPlan C F
  history : LayerGoodPrefixConfiguration plan
  value : LayerTrackedValues F
  actual : value=layerPrefixTrackedValues cones frees plan history
  focus_pin : plan.focus=focus
  return_pin : plan.ret=ret
  occupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan value)

noncomputable def markedTowerStatOriginalEmptyHistory
    {C F : Type} (plan : LayerPrefixPlan C F) (first : plan.depth=0) : LayerGoodPrefixConfiguration plan := by
  have empty : ∀ target : LayerPlacedNode plan,False := fun target => by have bound := plan.bounded target.val;have positive := target.property;omega
  exact ⟨fun target => False.elim (empty target),fun target => False.elim (empty target)⟩

theorem marked_tower_stat_history_ENTIRE_root_values
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (first : plan.depth=0)
    (history : LayerGoodPrefixConfiguration plan) : layerPrefixTrackedValues cones frees plan history=layerZeroTrackedValues F := by
  have empty : (layerPlacedNodeListing cones frees plan).elements=[] := List.eq_nil_iff_forall_not_mem.mpr (by
    intro target _
    have bound := plan.bounded target.val
    have positive := target.property
    omega)
  apply layer_tracked_values_ext
  · simp only [layerPrefixTrackedValues,empty,selectionSize,List.filter_nil,List.length_nil,layerZeroTrackedValues]
  · cases same : plan.ret <;> simp only [layerPrefixTrackedValues,same,empty,selectionSize,List.filter_nil,List.length_nil,layerZeroTrackedValues]
  · funext source
    simp only [layerPrefixTrackedValues,layerPrefixFreeDegree,empty,selectionSize,List.filter_nil,List.length_nil,layerZeroTrackedValues]
  · funext source
    cases same : plan.ret <;> simp only [layerPrefixTrackedValues,layerPrefixReturnShotCount,same,empty,selectionSize,List.filter_nil,List.length_nil,layerZeroTrackedValues]

noncomputable def markedTowerStatOriginalPhysicalRoot
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (first : plan.depth=0) :
    MarkedTowerStatOriginalPhysicalHistory cones frees plan.focus plan.ret where
  plan := plan
  history := markedTowerStatOriginalEmptyHistory plan first
  value := layerZeroTrackedValues F
  actual := (marked_tower_stat_history_ENTIRE_root_values cones frees plan first _).symm
  focus_pin := rfl
  return_pin := rfl
  occupied := layer_refined_production_prefix_root_occupied frees plan _ first

noncomputable def markedTowerStatOriginalPhysicalChild
    {C F : Type} {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F}
    (parent : MarkedTowerStatOriginalPhysicalHistory cones frees focus ret) (selected : LayerNextSelection parent.plan)
    (config : LayerGoodNextConfiguration parent.plan selected.val) : MarkedTowerStatOriginalPhysicalHistory cones frees focus ret where
  plan := layerSelectionSuccessor parent.plan selected
  history := layerExtendPrefixHistory parent.plan selected parent.history config
  value := layerRawTrackedNext cones frees parent.plan selected config.val parent.value
  actual := by rw [parent.actual,layer_raw_tracked_next_good,←layer_prefix_tracked_extension]
  focus_pin := parent.focus_pin
  return_pin := parent.return_pin
  occupied := layer_refined_production_prefix_successor_occupied frees parent.plan selected _

/-- Finite independent physical history stock at one ACTUAL placed
cardinality. Names retain multiplicity; payloads are not deduplicated. -/
structure MarkedTowerStatOriginalHistoryStock
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (focus : C → Option C) (ret : Option F) (placed : Nat) where
  Index : Type
  listing : FiniteListing Index
  data : Index → MarkedTowerStatOriginalPhysicalHistory cones frees focus ret
  weights : Index → Int
  located : ∀ h,(layerPlacedNodeListing cones frees (data h).plan).elements.length=placed

noncomputable def MarkedTowerStatOriginalHistoryStock.keys
    {C F : Type} {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F} {placed : Nat}
    (stock : MarkedTowerStatOriginalHistoryStock cones frees focus ret placed) (h : stock.Index) : MarkedTowerStatStateKey :=
  markedTowerStatPhysicalStateKey cones frees (stock.data h).plan (stock.data h).value

noncomputable def MarkedTowerStatOriginalHistoryStock.inputs
    {C F : Type} {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F} {placed : Nat}
    (stock : MarkedTowerStatOriginalHistoryStock cones frees focus ret placed) (h : stock.Index) : MarkedTowerStatStateValue :=
  markedTowerStatPhysicalStateValue (stock.weights h) frees (stock.data h).plan (stock.data h).value


noncomputable def markedTowerStatOriginalRootStock
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (first : plan.depth=0) (index : Nat) :
    MarkedTowerStatOriginalHistoryStock cones frees plan.focus plan.ret index where
  Index := {u : Unit // index=0}
  listing := subtypeListing unitListing (fun _ => index=0)
  data _ := markedTowerStatOriginalPhysicalRoot cones frees plan first
  weights _ := 1
  located h := by
    change (layerPlacedNodeListing cones frees plan).elements.length=index
    have empty : (layerPlacedNodeListing cones frees plan).elements=[] := List.eq_nil_iff_forall_not_mem.mpr (by
      intro target _
      have bound := plan.bounded target.val
      have positive := target.property
      omega)
    rw [empty]
    exact h.property.symm

/-- Independent history-stock update: retain EVERY old physical
prefix and add EVERY original good child at its actual placed index.
Both tags and full edge histories remain; payload equality does not
identify or deduplicate physical histories. -/
noncomputable def MarkedTowerStatOriginalHistoryStock.advance
    {C F : Type} {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F} {placed index : Nat}
    (parent : MarkedTowerStatOriginalHistoryStock cones frees focus ret placed)
    (old : MarkedTowerStatOriginalHistoryStock cones frees focus ret index) :
    MarkedTowerStatOriginalHistoryStock cones frees focus ret index where
  Index := Sum old.Index {child : MarkedTowerStatOriginalGoodChild (fun h => (parent.data h).plan) //
    (layerPlacedNodeListing cones frees (markedTowerStatOriginalGoodChildPlan (fun h => (parent.data h).plan) child)).elements.length=index}
  listing := sumListing old.listing
    (markedTowerStatOriginalGoodChildFiber parent.listing cones frees (fun h => (parent.data h).plan) index)
  data := fun point => match point with
    | .inl h => old.data h
    | .inr child => markedTowerStatOriginalPhysicalChild (parent.data child.val.1) child.val.2.1 child.val.2.2
  weights := fun point => match point with
    | .inl h => old.weights h
    | .inr child => parent.weights child.val.1
  located := fun point => match point with
    | .inl h => old.located h
    | .inr child => child.property

/-- Every actual source layer advances the TRUE physical edge-history
stock invariant. All guards come from actual original history data;
no signature/phase/row-family correctness callback is supplied. -/
theorem marked_tower_stat_history_ENTIRE_stock_advance_moments
    {C F : Type} [DecidableEq C] [DecidableEq F] {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F}
    (layers : MarkedTowerStatLayerArray (cones.elements.length+frees.elements.length+1))
    (placed index : Fin (cones.elements.length+frees.elements.length+1))
    (parent : MarkedTowerStatOriginalHistoryStock cones frees focus ret placed.val)
    (old : MarkedTowerStatOriginalHistoryStock cones frees focus ret index.val)
    (parentMoments : MarkedTowerStatPhysicalMomentAgreement parent.listing parent.keys parent.inputs (layers placed))
    (oldMoments : MarkedTowerStatPhysicalMomentAgreement old.listing old.keys old.inputs (layers index))
    (valid : ∀ i,MarkedTowerStatStateTableValid (layers i)) (cache : MarkedTowerStatHelperContext) :
    ∃ inside : ∀ entry∈layers placed,∀ record∈markedTowerStatNativeRecords cones focus entry.1,
      placed.val+markedTowerStatKeyIncrement cones record<cones.elements.length+frees.elements.length+1,
      MarkedTowerStatPhysicalMomentAgreement (parent.advance old).listing (parent.advance old).keys (parent.advance old).inputs
        ((markedTowerStatLayerOutgoingEntryLoop cones focus placed.val (layers placed) inside layers cache).1 index) := by
  have idle : ∀ h,LayerIdleSourceCounterInvariant (parent.data h).plan (parent.data h).value := by
    intro h
    rw [(parent.data h).actual]
    exact marked_tower_stat_history_ENTIRE_idle cones frees _ _
  have previousZero : ∀ h,LayerRefinedProductionPreviousZero (parent.data h).plan (parent.data h).value := by
    intro h
    rw [(parent.data h).actual]
    exact marked_tower_stat_history_ENTIRE_previous_zero cones frees _ _
  have returns : ∀ h,LayerReturnCounterInvariant (parent.data h).plan (parent.data h).value := by
    intro h
    rw [(parent.data h).actual]
    exact marked_tower_stat_history_ENTIRE_returns cones frees _ _
  obtain ⟨inside,moments⟩ := marked_tower_stat_moments_ENTIRE_original_good_stock_step parent.listing cones frees
    (fun h => (parent.data h).plan) (fun h => (parent.data h).value) parent.weights idle previousZero returns
    (fun h => (parent.data h).occupied) focus layers placed index (fun h => (parent.data h).focus_pin) parent.located
    parentMoments old.listing old.keys old.inputs oldMoments valid cache
  refine ⟨inside,?_⟩
  intro slot observe
  refine (moments slot observe).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro point _
  cases point <;> rfl

/-- Proof-carrying state of the ACTUAL outgoing source array/cache,
with independently constructed original physical history stocks.
The complete moments/validity fields are DERIVED at root and each step. -/
structure MarkedTowerStatHistoryForwardState
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (focus : C → Option C) (ret : Option F) where
  layers : MarkedTowerStatLayerArray (cones.elements.length+frees.elements.length+1)
  cache : MarkedTowerStatHelperContext
  stocks : ∀ i : Fin (cones.elements.length+frees.elements.length+1),MarkedTowerStatOriginalHistoryStock cones frees focus ret i.val
  valid : ∀ i,MarkedTowerStatStateTableValid (layers i)
  moments : ∀ i,MarkedTowerStatPhysicalMomentAgreement (stocks i).listing (stocks i).keys (stocks i).inputs (layers i)

noncomputable def markedTowerStatHistoryForwardRoot
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (first : plan.depth=0) :
    MarkedTowerStatHistoryForwardState cones frees plan.focus plan.ret where
  layers := markedTowerStatSourceStartupArray cones frees plan.ret
  cache := markedTowerStatHelperAllCold
  stocks i := markedTowerStatOriginalRootStock cones frees plan first i.val
  valid := marked_tower_stat_moments_ENTIRE_original_startup_array_valid cones frees plan first
  moments i := marked_tower_stat_moments_ENTIRE_original_startup_array cones frees plan first i

/-- ONE actual placed-layer source iteration, with source array/cache
computed exclusively by the literal ordered outgoing entry loop. The
physical stocks supply only erased bound proofs; their independent
GOOD graph extensions prove the postcondition. -/
noncomputable def MarkedTowerStatHistoryForwardState.advance
    {C F : Type} [DecidableEq C] [DecidableEq F] {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F}
    (before : MarkedTowerStatHistoryForwardState cones frees focus ret)
    (placed : Fin (cones.elements.length+frees.elements.length+1)) : MarkedTowerStatHistoryForwardState cones frees focus ret := by
  let inside := Classical.choose (marked_tower_stat_history_ENTIRE_stock_advance_moments before.layers placed placed
    (before.stocks placed) (before.stocks placed) (before.moments placed) (before.moments placed) before.valid before.cache)
  let run := markedTowerStatLayerOutgoingEntryLoop cones focus placed.val (before.layers placed) inside before.layers before.cache
  refine ⟨run.1,run.2,(fun i => (before.stocks placed).advance (before.stocks i)),?_,?_⟩
  · exact marked_tower_stat_forward_ENTIRE_outgoing_entry_loop_valid cones focus placed.val (before.layers placed) inside before.layers before.cache before.valid
  · intro i
    obtain ⟨insideAgain,agreed⟩ := marked_tower_stat_history_ENTIRE_stock_advance_moments before.layers placed i
      (before.stocks placed) (before.stocks i) (before.moments placed) (before.moments i) before.valid before.cache
    exact agreed

/-- Whole source placed-index traversal, preserving the actual
array/helper context through every iteration. -/
noncomputable def markedTowerStatHistoryForwardFold
    {C F : Type} [DecidableEq C] [DecidableEq F] {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F} :
    List (Fin (cones.elements.length+frees.elements.length+1)) →
      MarkedTowerStatHistoryForwardState cones frees focus ret → MarkedTowerStatHistoryForwardState cones frees focus ret
  | [],state => state
  | index::indices,state => markedTowerStatHistoryForwardFold indices (state.advance index)

/-- ALL placed indices, exactly source enumerate(layers), for arbitrary
original cone/free populations. No bounded test prefix is substituted. -/
noncomputable def markedTowerStatHistoryForwardWhole
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (first : plan.depth=0) : MarkedTowerStatHistoryForwardState cones frees plan.focus plan.ret :=
  markedTowerStatHistoryForwardFold (finListing (cones.elements.length+frees.elements.length+1)).elements
    (markedTowerStatHistoryForwardRoot cones frees plan first)

/-- Load-bearing ALL-PLACED original physical edge-history invariant:
starting from the literal cold source startup, the ENTIRE real outgoing
array/cache loop represents the complete independently advanced good
physical-history stocks at EVERY target index, with ALL9/full-key
moments and unique live keys. Whole original graph/history bijection
and terminal RESULT emission remain separate obligations. -/
theorem marked_tower_stat_history_ENTIRE_all_placed_original_moments
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (first : plan.depth=0)
    (index : Fin (cones.elements.length+frees.elements.length+1)) :
    let run := markedTowerStatHistoryForwardWhole cones frees plan first
    MarkedTowerStatStateTableValid (run.layers index) ∧
      ∀ slot observe,markedTowerStatStateObservation slot (run.layers index) observe=
        ((run.stocks index).listing.elements.map (fun h =>
          markedTowerStatStateComponent slot ((run.stocks index).inputs h)*observe ((run.stocks index).keys h))).sum := by
  exact ⟨(markedTowerStatHistoryForwardWhole cones frees plan first).valid index,
    (markedTowerStatHistoryForwardWhole cones frees plan first).moments index⟩


/-- The child retains ALL actual old/new edge columns through the
protected independent physical graph-extension inverse pair. -/
theorem marked_tower_stat_history_ENTIRE_child_actual_columns
    {C F : Type} {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F}
    (parent : MarkedTowerStatOriginalPhysicalHistory cones frees focus ret) (selected : LayerNextSelection parent.plan)
    (config : LayerGoodNextConfiguration parent.plan selected.val) :
    (layerPrefixConfigurationExtensionLabels parent.plan selected.val selected.property.1 selected.property.2.1).forward
      (markedTowerStatOriginalPhysicalChild parent selected config).history=(parent.history,config) :=
  (layerPrefixConfigurationExtensionLabels parent.plan selected.val selected.property.1 selected.property.2.1).right_inverse _

/-- Erasing physical proof data leaves exactly ONE actual ordered
source dictionary iteration and its literal helper cache, with no
physical-family choice affecting the source output. -/
theorem marked_tower_stat_history_ENTIRE_advance_actual_source
    {C F : Type} [DecidableEq C] [DecidableEq F] {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F}
    (before : MarkedTowerStatHistoryForwardState cones frees focus ret) (placed : Fin (cones.elements.length+frees.elements.length+1)) :
    ∃ inside : ∀ entry∈before.layers placed,∀ record∈markedTowerStatNativeRecords cones focus entry.1,
      placed.val+markedTowerStatKeyIncrement cones record<cones.elements.length+frees.elements.length+1,
      (before.advance placed).layers=(markedTowerStatLayerOutgoingEntryLoop cones focus placed.val (before.layers placed) inside before.layers before.cache).1 ∧
      (before.advance placed).cache=(markedTowerStatLayerOutgoingEntryLoop cones focus placed.val (before.layers placed) inside before.layers before.cache).2 ∧
      ∀ i,(before.advance placed).stocks i=(before.stocks placed).advance (before.stocks i) := by
  refine ⟨Classical.choose (marked_tower_stat_history_ENTIRE_stock_advance_moments before.layers placed placed
    (before.stocks placed) (before.stocks placed) (before.moments placed) (before.moments placed) before.valid before.cache),rfl,rfl,fun _ => rfl⟩

/-- SOURCE-ONLY execution relation for outgoing array/cache traversal.
No physical history, moment invariant or mathematical stock is an
input. Each step executes the actual current dictionary in stored order.
Bound witnesses are erased proofs of real source-array indices. -/
inductive MarkedTowerStatOutgoingSourceRun {C : Type} [DecidableEq C]
    (capacity : Nat) (cones : FiniteListing C) (focus : C → Option C) :
    List (Fin capacity) → MarkedTowerStatLayerArray capacity → MarkedTowerStatHelperContext →
      MarkedTowerStatLayerArray capacity → MarkedTowerStatHelperContext → Prop
  | nil (layers : MarkedTowerStatLayerArray capacity) (cache : MarkedTowerStatHelperContext) :
      MarkedTowerStatOutgoingSourceRun capacity cones focus [] layers cache layers cache
  | next {indices : List (Fin capacity)} {layers afterLayers : MarkedTowerStatLayerArray capacity}
      {cache afterCache : MarkedTowerStatHelperContext} (index : Fin capacity)
      (inside : ∀ entry∈layers index,∀ record∈markedTowerStatNativeRecords cones focus entry.1,
        index.val+markedTowerStatKeyIncrement cones record<capacity)
      (remaining : MarkedTowerStatOutgoingSourceRun capacity cones focus indices
        (markedTowerStatLayerOutgoingEntryLoop cones focus index.val (layers index) inside layers cache).1
        (markedTowerStatLayerOutgoingEntryLoop cones focus index.val (layers index) inside layers cache).2 afterLayers afterCache) :
      MarkedTowerStatOutgoingSourceRun capacity cones focus (index::indices) layers cache afterLayers afterCache

/-- Physical-history folds execute the SOURCE-ONLY control relation,
including every intermediate helper context. -/
theorem marked_tower_stat_history_ENTIRE_fold_actual_source
    {C F : Type} [DecidableEq C] [DecidableEq F] {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F}
    (indices : List (Fin (cones.elements.length+frees.elements.length+1)))
    (before : MarkedTowerStatHistoryForwardState cones frees focus ret) :
    MarkedTowerStatOutgoingSourceRun (cones.elements.length+frees.elements.length+1) cones focus indices before.layers before.cache
      (markedTowerStatHistoryForwardFold indices before).layers (markedTowerStatHistoryForwardFold indices before).cache := by
  induction indices generalizing before with
  | nil => exact .nil _ _
  | cons index indices ih =>
    have tailRun := ih (before.advance index)
    obtain ⟨inside,layersSame,cacheSame,_⟩ := marked_tower_stat_history_ENTIRE_advance_actual_source before index
    rw [layersSame,cacheSame] at tailRun
    exact .next index inside tailRun

/-- The source control relation is deterministic on BOTH arrays and
cache histories; the physical proof stock cannot choose a different run. -/
theorem marked_tower_stat_history_ENTIRE_source_run_deterministic
    {C : Type} [DecidableEq C] {capacity : Nat} {cones : FiniteListing C} {focus : C → Option C}
    {indices : List (Fin capacity)} {layers firstLayers secondLayers : MarkedTowerStatLayerArray capacity}
    {cache firstCache secondCache : MarkedTowerStatHelperContext}
    (first : MarkedTowerStatOutgoingSourceRun capacity cones focus indices layers cache firstLayers firstCache)
    (second : MarkedTowerStatOutgoingSourceRun capacity cones focus indices layers cache secondLayers secondCache) :
    firstLayers=secondLayers ∧ firstCache=secondCache := by
  induction first generalizing secondLayers secondCache with
  | nil => cases second;exact ⟨rfl,rfl⟩
  | next index inside remaining ih =>
    cases second with
    | next _ _ remainingOther => exact ih remainingOther

/-- ENTIRE source enumerate(layers) traversal exists from its literal
cold startup and agrees with the independently advanced history stock.
This is ALL indices for arbitrary populations, not a finite sample. -/
theorem marked_tower_stat_history_ENTIRE_all_placed_actual_source
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (first : plan.depth=0) :
    MarkedTowerStatOutgoingSourceRun (cones.elements.length+frees.elements.length+1) cones plan.focus
      (finListing (cones.elements.length+frees.elements.length+1)).elements
      (markedTowerStatSourceStartupArray cones frees plan.ret) markedTowerStatHelperAllCold
      (markedTowerStatHistoryForwardWhole cones frees plan first).layers (markedTowerStatHistoryForwardWhole cones frees plan first).cache :=
  marked_tower_stat_history_ENTIRE_fold_actual_source _ (markedTowerStatHistoryForwardRoot cones frees plan first)

/-- Load-bearing entire SOURCE execution/physical graph-history join:
EVERY actual source-only all-placed run from cold startup has precisely
the proved array AND helper history, and EVERY final target dictionary
has ALL9/full-key moments of the actual independent good edge histories.
Original whole graph/history bijection and terminal output remain open. -/
theorem marked_tower_stat_history_ENTIRE_source_all_placed_original_history
    {C F : Type} [DecidableEq C] [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (first : plan.depth=0)
    (layers : MarkedTowerStatLayerArray (cones.elements.length+frees.elements.length+1)) (cache : MarkedTowerStatHelperContext)
    (execution : MarkedTowerStatOutgoingSourceRun (cones.elements.length+frees.elements.length+1) cones plan.focus
      (finListing (cones.elements.length+frees.elements.length+1)).elements
      (markedTowerStatSourceStartupArray cones frees plan.ret) markedTowerStatHelperAllCold layers cache) :
    layers=(markedTowerStatHistoryForwardWhole cones frees plan first).layers ∧
    cache=(markedTowerStatHistoryForwardWhole cones frees plan first).cache ∧
    ∀ index,MarkedTowerStatStateTableValid (layers index) ∧ ∀ slot observe,
      markedTowerStatStateObservation slot (layers index) observe=
        (((markedTowerStatHistoryForwardWhole cones frees plan first).stocks index).listing.elements.map (fun h =>
          markedTowerStatStateComponent slot (((markedTowerStatHistoryForwardWhole cones frees plan first).stocks index).inputs h)*
            observe (((markedTowerStatHistoryForwardWhole cones frees plan first).stocks index).keys h))).sum := by
  have exactRun := marked_tower_stat_history_ENTIRE_source_run_deterministic execution
    (marked_tower_stat_history_ENTIRE_all_placed_actual_source cones frees plan first)
  refine ⟨exactRun.1,exactRun.2,?_⟩
  rw [exactRun.1]
  exact marked_tower_stat_history_ENTIRE_all_placed_original_moments cones frees plan first

end ReducibleFlow.Formal

-- FR652: complete original terminal escape moments, actual previous/older physical pools, literal zero-retaining result writes and canonical actual-history-row caller.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def markedTowerStatEscapeBooleanListing {V : Type} [DecidableEq V] (vertices : FiniteListing V) : FiniteListing (V → Bool) :=
  computablePiListing vertices (fun _ => boolListing) (fun _ => false)

theorem marked_tower_stat_terminal_ENTIRE_boolean_count
    {V : Type} [DecidableEq V] (vertices : FiniteListing V) :
    finiteCardinality ⟨markedTowerStatEscapeBooleanListing vertices⟩=2^vertices.elements.length := by
  rw [cardinality_from_listing _ (markedTowerStatEscapeBooleanListing vertices),markedTowerStatEscapeBooleanListing,computable_pi_listing_length]
  change (vertices.elements.map (fun _ => 2)).prod=2^vertices.elements.length
  induction vertices.elements with
  | nil => rfl
  | cons v rest ih => simp only [List.map_cons,List.prod_cons,List.length_cons,ih,Nat.pow_succ,Nat.mul_comm]

theorem marked_tower_stat_terminal_ENTIRE_boolean_constant
    {V : Type} [DecidableEq V] (vertices : FiniteListing V) (weight : Int) :
    ((markedTowerStatEscapeBooleanListing vertices).elements.map (fun _ => weight)).sum=weight*(2 : Int)^vertices.elements.length := by
  rw [finite_listing_constant_integer,marked_tower_stat_terminal_ENTIRE_boolean_count,Int.natCast_pow]
  rfl

/-- One actual optional physical source and ALL independently chosen
other sources. The factor 2^(p-1) is derived from its literal roster. -/
theorem marked_tower_stat_terminal_ENTIRE_boolean_point
    {V : Type} [DecidableEq V] (vertices : FiniteListing V) (point : V) (weight : Bool → Int) :
    ((markedTowerStatEscapeBooleanListing vertices).elements.map (fun word => weight (word point))).sum=
      (weight false+weight true)*(2 : Int)^(vertices.elements.length-1) := by
  letI : DecidablePred (fun v : V => v≠point) := fun _ => Classical.propDecidable _
  let others := subtypeListing vertices (fun v => v≠point)
  have transport := weighted_sum_relabel_integer (markedTowerStatEscapeBooleanListing vertices)
    (productListing boolListing (markedTowerStatEscapeBooleanListing others)) (markedTowerStatPointSlotLabels point)
    (fun word => weight (word point)) (fun pair => weight pair.1) (fun _ => rfl)
  rw [weighted_product_sum_integer] at transport
  simp only [boolListing,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at transport
  change _=((markedTowerStatEscapeBooleanListing others).elements.map (fun _ => weight false)).sum+
    ((markedTowerStatEscapeBooleanListing others).elements.map (fun _ => weight true)).sum at transport
  rw [marked_tower_stat_terminal_ENTIRE_boolean_constant,marked_tower_stat_terminal_ENTIRE_boolean_constant,←Int.add_mul] at transport
  have count : others.elements.length=vertices.elements.length-1 := by
    have actual := marked_tower_stat_physical_ENTIRE_other_count vertices point
    rw [listing_length_independent _ others] at actual
    omega
  rw [count] at transport
  exact transport

/-- BOTH physical escape/optional-bit inverses preserve EACH actual
source identity. Zero-degree escapes are forced; every positive-degree
source has its own freely chosen Boolean bit. -/
noncomputable def markedTowerStatPhysicalEscapeBooleanLabels
    {V : Type} (value : LayerTrackedValues V) :
    LabelIso (LayerTrackedEscapeBits value) (LayerOptionalEscapeSource value → Bool) where
  forward escape source := escape.val source.val
  backward word := ⟨fun source => if zero : value.degree source=0 then true else word ⟨source,zero⟩,
    fun source zero => by simp only [dite_eq_left zero]⟩
  left_inverse escape := by
    apply Subtype.ext
    funext source
    by_cases zero : value.degree source=0
    · simp only [dite_eq_left zero,escape.property source zero]
    · simp only [dite_eq_right zero]
  right_inverse word := by
    funext source
    simp only [dite_eq_right source.property]

noncomputable def markedTowerStatTerminalPositiveFactor (positive : Nat) : Int :=
  if positive=0 then 0 else 4*(2 : Int)^(positive-1)

/-- Entire original physical escape population has exactly one free
bit per positive-degree physical source, not per coarse class. -/
theorem marked_tower_stat_terminal_ENTIRE_physical_escape_count
    {V : Type} [DecidableEq V] (vertices : FiniteListing V) (value : LayerTrackedValues V) :
    finiteCardinality ⟨layerTrackedEscapeListing vertices value⟩=
      2^(layerOptionalEscapeSourceListing vertices value).elements.length := by
  let labels := markedTowerStatPhysicalEscapeBooleanLabels value
  rw [cardinality_bijection _ ⟨markedTowerStatEscapeBooleanListing (layerOptionalEscapeSourceListing vertices value)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse,
    marked_tower_stat_terminal_ENTIRE_boolean_count]

/-- Every actual physical source contributes 3^(degree+escape).
Mandatory zero-degree escape gives 3; optional positive-degree escape
sums its TWO choices to 4*3^degree, with all other bits independent. -/
theorem marked_tower_stat_terminal_ENTIRE_physical_point_power
    {V : Type} [DecidableEq V] (vertices : FiniteListing V) (value : LayerTrackedValues V) (source : V) :
    ((layerTrackedEscapeListing vertices value).elements.map (fun escape => (3 : Int)^(value.degree source+bitValue (escape.val source)))).sum=
      if value.degree source=0 then 3*(2 : Int)^(layerOptionalEscapeSourceListing vertices value).elements.length
      else (3 : Int)^(value.degree source)*markedTowerStatTerminalPositiveFactor (layerOptionalEscapeSourceListing vertices value).elements.length := by
  by_cases zero : value.degree source=0
  · rw [ite_eq_left zero]
    have each : ∀ escape : LayerTrackedEscapeBits value,(3 : Int)^(value.degree source+bitValue (escape.val source))=3 := by
      intro escape
      rw [zero,escape.property source zero]
      rfl
    rw [congrArg List.sum (List.map_congr_left (fun escape _ => each escape)),finite_listing_constant_integer,
      marked_tower_stat_terminal_ENTIRE_physical_escape_count,Int.natCast_pow]
    rfl
  · rw [ite_eq_right zero]
    let point : LayerOptionalEscapeSource value := ⟨source,zero⟩
    have transport := weighted_sum_relabel_integer (layerTrackedEscapeListing vertices value)
      (markedTowerStatEscapeBooleanListing (layerOptionalEscapeSourceListing vertices value)) (markedTowerStatPhysicalEscapeBooleanLabels value)
      (fun escape => (3 : Int)^(value.degree source+bitValue (escape.val source)))
      (fun word => (3 : Int)^(value.degree source+bitValue (word point))) (fun _ => rfl)
    rw [marked_tower_stat_terminal_ENTIRE_boolean_point (layerOptionalEscapeSourceListing vertices value) point
      (fun bit => (3 : Int)^(value.degree source+bitValue bit))] at transport
    have pair : (3 : Int)^(value.degree source+bitValue false)+(3 : Int)^(value.degree source+bitValue true)=4*(3 : Int)^(value.degree source) := by
      change (3 : Int)^(value.degree source+0)+(3 : Int)^(value.degree source+1)=_
      rw [Nat.add_zero,Int.pow_succ]
      omega
    rw [pair] at transport
    have positive := finite_listing_positive (layerOptionalEscapeSourceListing vertices value) point
    rw [markedTowerStatTerminalPositiveFactor,ite_eq_right (by omega : (layerOptionalEscapeSourceListing vertices value).elements.length≠0)]
    exact transport.trans ((Int.mul_assoc _ _ _).trans (Int.mul_left_comm _ _ _))


/-- Conditional values do not depend on the implementation of their
decision proof. Used only to join existing independently elaborated
physical listings, without changing their populations or source code. -/
theorem marked_tower_stat_terminal_ENTIRE_conditional_canonical
    {A : Type} {P : Prop} [decision : Decidable P] (yes no : A) :
    (if P then yes else no)=@ite A P (Classical.propDecidable P) yes no := by
  exact congrArg (fun chosen : Decidable P => @ite A P chosen yes no) (Subsingleton.elim decision (Classical.propDecidable P))

theorem marked_tower_stat_terminal_ENTIRE_input_power_word
    {V : Type} (vertices : FiniteListing V) (tag : V → Nat×Bool) (category : Fin 4) :
    markedTowerStatPhysicalInputPowers vertices tag category=
      (vertices.elements.map (fun source => if markedTowerStatInputCategory (tag source)=category then (3 : Int)^(tag source).1 else 0)).sum := by
  exact weighted_subtype_sum_integer vertices (fun source => markedTowerStatInputCategory (tag source)=category)
    (fun source => (3 : Int)^(tag source).1)

/-- ENTIRE original physical escape family gives BOTH complete
return-shot-class power sums. Positive and zero populations remain
independent, and all actual nonreturn degrees are retained. -/
theorem marked_tower_stat_terminal_ENTIRE_physical_shot_power
    {V : Type} [DecidableEq V] (vertices : FiniteListing V) (value : LayerTrackedValues V) (shot : Bool) :
    ((layerTrackedEscapeListing vertices value).elements.map (fun escape =>
      (vertices.elements.map (fun source => if decide (value.returnShots source≠0)=shot
        then (3 : Int)^(value.degree source+bitValue (escape.val source)) else 0)).sum)).sum=
      markedTowerStatPhysicalInputPowers vertices (layerRefinedProductionTrackedSourceTag value) (if shot then 2 else 0)*
        (3*(2 : Int)^(layerOptionalEscapeSourceListing vertices value).elements.length)+
      markedTowerStatPhysicalInputPowers vertices (layerRefinedProductionTrackedSourceTag value) (if shot then 3 else 1)*
        markedTowerStatTerminalPositiveFactor (layerOptionalEscapeSourceListing vertices value).elements.length := by
  rw [sum_map_exchange_integer,marked_tower_stat_terminal_ENTIRE_input_power_word,marked_tower_stat_terminal_ENTIRE_input_power_word]
  have each : ∀ source : V,
      ((layerTrackedEscapeListing vertices value).elements.map (fun escape =>
        if decide (value.returnShots source≠0)=shot then (3 : Int)^(value.degree source+bitValue (escape.val source)) else 0)).sum=
      (if markedTowerStatInputCategory (layerRefinedProductionTrackedSourceTag value source)=(if shot then 2 else 0) then (3 : Int)^(value.degree source) else 0)*
        (3*(2 : Int)^(layerOptionalEscapeSourceListing vertices value).elements.length)+
      (if markedTowerStatInputCategory (layerRefinedProductionTrackedSourceTag value source)=(if shot then 3 else 1) then (3 : Int)^(value.degree source) else 0)*
        markedTowerStatTerminalPositiveFactor (layerOptionalEscapeSourceListing vertices value).elements.length := by
    intro source
    have pull : ((layerTrackedEscapeListing vertices value).elements.map (fun escape =>
        if decide (value.returnShots source≠0)=shot then (3 : Int)^(value.degree source+bitValue (escape.val source)) else 0)).sum=
        if decide (value.returnShots source≠0)=shot then
          ((layerTrackedEscapeListing vertices value).elements.map (fun escape => (3 : Int)^(value.degree source+bitValue (escape.val source)))).sum else 0 := by
      by_cases same : decide (value.returnShots source≠0)=shot
      · simp only [ite_eq_left same]
      · simp only [ite_eq_right same,sum_map_zero_integer]
    rw [pull,marked_tower_stat_terminal_ENTIRE_physical_point_power]
    cases named : decide (value.returnShots source≠0) <;> cases shot <;>
      by_cases zero : value.degree source=0 <;>
      simp [layerRefinedProductionTrackedSourceTag,markedTowerStatInputCategory,markedTowerStatCategoryIndex,bitValue,named,zero]
  rw [congrArg List.sum (List.map_congr_left (fun source _ => each source)),sum_map_add_integer,
    sum_map_mul_right_integer,sum_map_mul_right_integer]
  rfl


/-- Terminal depletion partitions the ENTIRE ordinary physical pool
into its actual previous and older rosters. Virtual return sources
remain excluded; every independent physical weight is retained. -/
theorem marked_tower_stat_terminal_ENTIRE_original_pool_sum
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (depleted : (layerRefinedProductionCohortSourceListing frees plan .unplaced).elements.length=0) (weight : F → Int) :
    ((layerRefinedProductionPhysicalSourceListing frees plan.ret).elements.map (fun source => weight source.val)).sum=
      ((layerRefinedProductionCohortSourceListing frees plan .previous).elements.map (fun source => weight source.val)).sum+
      ((layerRefinedProductionCohortSourceListing frees plan .older).elements.map (fun source => weight source.val)).sum := by
  have accounted : ∀ source,plan.ret≠some source →
      layerPlacementCohort plan (.inr source)=.previous ∨ layerPlacementCohort plan (.inr source)=.older := by
    intro source ordinary
    cases cohort : layerPlacementCohort plan (.inr source) with
    | previous => exact Or.inl rfl
    | older => exact Or.inr rfl
    | unplaced =>
      have positive := finite_listing_positive (layerRefinedProductionCohortSourceListing frees plan .unplaced) ⟨source,ordinary,cohort⟩
      omega
  dsimp only [layerRefinedProductionPhysicalSourceListing,layerRefinedProductionCohortSourceListing]
  rw [weighted_subtype_sum_integer frees (fun source => plan.ret≠some source) weight,
    weighted_subtype_sum_integer frees (LayerRefinedProductionCohortSource plan .previous) weight,
    weighted_subtype_sum_integer frees (LayerRefinedProductionCohortSource plan .older) weight,←sum_map_add_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro source _
  by_cases ordinary : plan.ret≠some source
  · rcases accounted source ordinary with previous | older
    · simp [LayerRefinedProductionCohortSource,ordinary,previous]
    · simp [LayerRefinedProductionCohortSource,ordinary,older]
  · simp [LayerRefinedProductionCohortSource,ordinary]

theorem marked_tower_stat_terminal_ENTIRE_original_pool_sum_nat
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (depleted : (layerRefinedProductionCohortSourceListing frees plan .unplaced).elements.length=0) (weight : F → Nat) :
    ((layerRefinedProductionPhysicalSourceListing frees plan.ret).elements.map (fun source => weight source.val)).sum=
      ((layerRefinedProductionCohortSourceListing frees plan .previous).elements.map (fun source => weight source.val)).sum+
      ((layerRefinedProductionCohortSourceListing frees plan .older).elements.map (fun source => weight source.val)).sum := by
  have integer := marked_tower_stat_terminal_ENTIRE_original_pool_sum frees plan depleted (fun source => (weight source : Int))
  simp only [sum_map_nat_cast] at integer
  omega

/-- Literal merged ALL4 power words are the ENTIRE original ordinary
physical powers at terminal depletion, including independent shot bits. -/
theorem marked_tower_stat_terminal_ENTIRE_original_pool_powers
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (depleted : (layerRefinedProductionCohortSourceListing frees plan .unplaced).elements.length=0) (output : Fin 4) :
    markedTowerStatPhysicalInputPowers (layerRefinedProductionPhysicalSourceListing frees plan.ret)
      (layerRefinedProductionTrackedSourceTag (layerRefinedProductionPhysicalValues plan.ret value)) output=
      markedTowerStatActualCohortInputPowers frees plan .previous value output+
        markedTowerStatActualCohortInputPowers frees plan .older value output := by
  have pool := marked_tower_stat_terminal_ENTIRE_original_pool_sum frees plan depleted (fun source =>
    if markedTowerStatInputCategory (layerRefinedProductionTrackedSourceTag value source)=output then (3 : Int)^(value.degree source) else 0)
  rw [marked_tower_stat_terminal_ENTIRE_input_power_word]
  dsimp only [markedTowerStatActualCohortInputPowers]
  rw [marked_tower_stat_terminal_ENTIRE_input_power_word,marked_tower_stat_terminal_ENTIRE_input_power_word]
  refine Eq.trans ?_ (pool.trans ?_)
  · apply congrArg List.sum
    apply List.map_congr_left
    intro source _
    dsimp only [layerRefinedProductionPhysicalValues,layerRefinedProductionTrackedSourceTag]
    first
    | rfl
    | split
      all_goals
        first
        | rfl
        | contradiction
        | split <;> first | rfl | contradiction
  · congr 1 <;> apply congrArg List.sum <;> apply List.map_congr_left
    all_goals
      intro source _
      dsimp only [layerRefinedProductionPhysicalValues,layerRefinedProductionTrackedSourceTag]
      first
      | rfl
      | split
        all_goals
          first
          | rfl
          | contradiction
          | split <;> first | rfl | contradiction

theorem marked_tower_stat_terminal_ENTIRE_input_count_word
    {V : Type} (vertices : FiniteListing V) (tag : V → Nat×Bool) (category : Fin 4) :
    markedTowerStatPhysicalInputCounts vertices tag category=
      (vertices.elements.map (fun source => if markedTowerStatInputCategory (tag source)=category then 1 else 0)).sum := by
  refine (selection_size_listing vertices (fun source => markedTowerStatInputCategory (tag source)=category)).trans ?_
  simpa only [marked_tower_stat_terminal_ENTIRE_conditional_canonical] using
    (bipartite_selection_degree_sum vertices.elements (fun source => markedTowerStatInputCategory (tag source)=category))

/-- Literal merged ALL4 count words equal the actual WHOLE physical
source populations, rather than independently supplied totals. -/
theorem marked_tower_stat_terminal_ENTIRE_original_pool_counts
    {C F : Type} (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (depleted : (layerRefinedProductionCohortSourceListing frees plan .unplaced).elements.length=0) (output : Fin 4) :
    markedTowerStatPhysicalInputCounts (layerRefinedProductionPhysicalSourceListing frees plan.ret)
      (layerRefinedProductionTrackedSourceTag (layerRefinedProductionPhysicalValues plan.ret value)) output=
      markedTowerStatCohortCounts frees plan value .previous output+markedTowerStatCohortCounts frees plan value .older output := by
  have pool := marked_tower_stat_terminal_ENTIRE_original_pool_sum_nat frees plan depleted (fun source =>
    if markedTowerStatInputCategory (layerRefinedProductionTrackedSourceTag value source)=output then 1 else 0)
  rw [marked_tower_stat_terminal_ENTIRE_input_count_word]
  dsimp only [markedTowerStatCohortCounts]
  rw [bipartite_selection_degree_sum,bipartite_selection_degree_sum]
  refine Eq.trans ?_ (pool.trans ?_)
  · apply congrArg List.sum
    apply List.map_congr_left
    intro source _
    dsimp only [layerRefinedProductionPhysicalValues,layerRefinedProductionTrackedSourceTag]
    first
    | rfl
    | split
      all_goals
        first
        | rfl
        | contradiction
        | split <;> first | rfl | contradiction
  · congr 1 <;> apply congrArg List.sum <;> apply List.map_congr_left
    all_goals
      intro source _
      dsimp only [layerRefinedProductionPhysicalValues,layerRefinedProductionTrackedSourceTag]
      exact marked_tower_stat_terminal_ENTIRE_conditional_canonical
        (P := markedTowerStatInputCategory (value.degree source.val,decide (value.returnShots source.val≠0))=output) (1 : Nat) 0

/-- The actual optional-escape exponent is EXACTLY count1+count3. -/
theorem marked_tower_stat_terminal_ENTIRE_physical_positive_count
    {V : Type} (vertices : FiniteListing V) (value : LayerTrackedValues V) :
    (layerOptionalEscapeSourceListing vertices value).elements.length=
      markedTowerStatPhysicalInputCounts vertices (layerRefinedProductionTrackedSourceTag value) 1+
      markedTowerStatPhysicalInputCounts vertices (layerRefinedProductionTrackedSourceTag value) 3 := by
  rw [layerOptionalEscapeSourceListing,selection_size_listing,bipartite_selection_degree_sum,
    marked_tower_stat_terminal_ENTIRE_input_count_word,marked_tower_stat_terminal_ENTIRE_input_count_word,←sum_map_add_weights]
  apply congrArg List.sum
  apply List.map_congr_left
  intro source _
  cases shot : decide (value.returnShots source≠0) <;> by_cases zero : value.degree source=0 <;>
    simp [layerRefinedProductionTrackedSourceTag,markedTowerStatInputCategory,markedTowerStatCategoryIndex,bitValue,shot,zero]


abbrev MarkedTowerStatResultKey := (Nat×Nat×Nat)×(Nat×Nat)
abbrev MarkedTowerStatResultValue := Int×Int×Int
abbrev MarkedTowerStatResultSlot := Option Bool
abbrev MarkedTowerStatResultTable := List (MarkedTowerStatResultKey×MarkedTowerStatResultValue)

def markedTowerStatTerminalCounts (key : MarkedTowerStatStateKey) (output : Fin 4) : Nat :=
  markedTowerStatFourRead key.2.2.1 output+markedTowerStatFourRead key.2.2.2.1 output

def markedTowerStatTerminalPowers (input : MarkedTowerStatStateValue) (output : Fin 4) : Int := input.2.1 output+input.2.2 output

def markedTowerStatResultComponent (slot : MarkedTowerStatResultSlot) (value : MarkedTowerStatResultValue) : Int :=
  match slot with | none => value.1 | some shot => if shot then value.2.2 else value.2.1

noncomputable def markedTowerStatTerminalResultKey (key : MarkedTowerStatStateKey) : MarkedTowerStatResultKey :=
  ((key.2.2.2.2.2.2.1,key.2.2.2.2.2.2.2.1,key.2.2.2.2.2.2.2.2),
    (markedTowerStatTerminalCounts key 0+markedTowerStatTerminalCounts key 1,
     markedTowerStatTerminalCounts key 2+markedTowerStatTerminalCounts key 3))

/-- Literal source terminal triple: all physical powers are 3^degree;
the actual optional-escape factor is FOUR times the other free bits. -/
noncomputable def markedTowerStatTerminalResultValue (key : MarkedTowerStatStateKey) (input : MarkedTowerStatStateValue) : MarkedTowerStatResultValue :=
  let positive := markedTowerStatTerminalCounts key 1+markedTowerStatTerminalCounts key 3
  let escape := (2 : Int)^positive
  let pointed := markedTowerStatTerminalPositiveFactor positive
  (input.1*escape,3*markedTowerStatTerminalPowers input 0*escape+markedTowerStatTerminalPowers input 1*pointed,
    3*markedTowerStatTerminalPowers input 2*escape+markedTowerStatTerminalPowers input 3*pointed)

noncomputable def markedTowerStatPhysicalEscapeComponent
    {V : Type} (vertices : FiniteListing V) (value : LayerTrackedValues V) (slot : MarkedTowerStatResultSlot) (escape : LayerTrackedEscapeBits value) : Int :=
  match slot with
  | none => 1
  | some shot => (vertices.elements.map (fun source => if decide (value.returnShots source≠0)=shot
      then (3 : Int)^(value.degree source+bitValue (escape.val source)) else 0)).sum

/-- Complete terminal counts AND all eight powers specialize to the
actual whole ordinary physical populations. Depletion is DERIVED
from the literal full-key terminal test. -/
theorem marked_tower_stat_terminal_ENTIRE_original_coordinates
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (terminal : markedTowerStatKeyTerminal cones (markedTowerStatPhysicalStateKey cones frees plan value)=true) (mass : Int) :
    markedTowerStatTerminalCounts (markedTowerStatPhysicalStateKey cones frees plan value)=
      markedTowerStatPhysicalInputCounts (layerRefinedProductionPhysicalSourceListing frees plan.ret)
        (layerRefinedProductionTrackedSourceTag (layerRefinedProductionPhysicalValues plan.ret value)) ∧
    markedTowerStatTerminalPowers (markedTowerStatPhysicalStateValue mass frees plan value)=
      (fun output => mass*markedTowerStatPhysicalInputPowers (layerRefinedProductionPhysicalSourceListing frees plan.ret)
        (layerRefinedProductionTrackedSourceTag (layerRefinedProductionPhysicalValues plan.ret value)) output) := by
  have fields := of_decide_eq_true terminal
  have depleted : (layerRefinedProductionCohortSourceListing frees plan .unplaced).elements.length=0 := fields.2.1
  constructor
  · funext output
    dsimp only [markedTowerStatTerminalCounts,markedTowerStatPhysicalStateKey]
    rw [marked_tower_stat_cached_ENTIRE_four_coordinates,marked_tower_stat_cached_ENTIRE_four_coordinates]
    exact (marked_tower_stat_terminal_ENTIRE_original_pool_counts frees plan value depleted output).symm
  · funext output
    dsimp only [markedTowerStatTerminalPowers,markedTowerStatPhysicalStateValue]
    rw [←Int.mul_add,←marked_tower_stat_terminal_ENTIRE_original_pool_powers frees plan value depleted output]

/-- ENTIRE original physical escape population gives the literal
native terminal triple in every component, for arbitrary signed mass. -/
theorem marked_tower_stat_terminal_ENTIRE_original_physical_value
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (terminal : markedTowerStatKeyTerminal cones (markedTowerStatPhysicalStateKey cones frees plan value)=true)
    (mass : Int) (slot : MarkedTowerStatResultSlot) :
    markedTowerStatResultComponent slot
      (markedTowerStatTerminalResultValue (markedTowerStatPhysicalStateKey cones frees plan value) (markedTowerStatPhysicalStateValue mass frees plan value))=
    ((layerTrackedEscapeListing (layerRefinedProductionPhysicalSourceListing frees plan.ret) (layerRefinedProductionPhysicalValues plan.ret value)).elements.map
      (fun escape => mass*markedTowerStatPhysicalEscapeComponent (layerRefinedProductionPhysicalSourceListing frees plan.ret)
        (layerRefinedProductionPhysicalValues plan.ret value) slot escape)).sum := by
  let vertices := layerRefinedProductionPhysicalSourceListing frees plan.ret
  let physical := layerRefinedProductionPhysicalValues plan.ret value
  have coordinates := marked_tower_stat_terminal_ENTIRE_original_coordinates cones frees plan value terminal mass
  have positive := marked_tower_stat_terminal_ENTIRE_physical_positive_count vertices physical
  cases slot with
  | none =>
    dsimp only [markedTowerStatResultComponent,markedTowerStatTerminalResultValue,markedTowerStatPhysicalStateValue,markedTowerStatPhysicalEscapeComponent]
    rw [coordinates.1,←positive]
    simp only [Int.mul_one]
    rw [finite_listing_constant_integer,marked_tower_stat_terminal_ENTIRE_physical_escape_count,Int.natCast_pow]
    rfl
  | some shot =>
    have component : ∀ key input,
        markedTowerStatResultComponent (some shot) (markedTowerStatTerminalResultValue key input)=
        3*markedTowerStatTerminalPowers input (if shot then 2 else 0)*
          (2 : Int)^(markedTowerStatTerminalCounts key 1+markedTowerStatTerminalCounts key 3)+
        markedTowerStatTerminalPowers input (if shot then 3 else 1)*
          markedTowerStatTerminalPositiveFactor (markedTowerStatTerminalCounts key 1+markedTowerStatTerminalCounts key 3) := by
      intro key input
      cases shot <;> rfl
    rw [component,coordinates.1,←positive,coordinates.2]
    change _=((layerTrackedEscapeListing vertices physical).elements.map (fun escape => mass*
      (vertices.elements.map (fun source => if decide (physical.returnShots source≠0)=shot
        then (3 : Int)^(physical.degree source+bitValue (escape.val source)) else 0)).sum)).sum
    rw [sum_map_mul_left_integer,marked_tower_stat_terminal_ENTIRE_physical_shot_power]
    simp only [Int.mul_add,Int.mul_assoc,Int.mul_left_comm]
    rfl

/-- All merged powers respect arbitrary signed nine-coordinate input
aggregation, not merely scalar mass aggregation. -/
theorem marked_tower_stat_terminal_ENTIRE_power_input_sum
    (inputs : List MarkedTowerStatStateValue) (output : Fin 4) :
    markedTowerStatTerminalPowers (markedTowerStatAggregateInputSum inputs) output=
      (inputs.map (fun input => markedTowerStatTerminalPowers input output)).sum := by
  have previous := marked_tower_stat_aggregate_ENTIRE_input_sum_components inputs (some (true,output))
  have older := marked_tower_stat_aggregate_ENTIRE_input_sum_components inputs (some (false,output))
  change (markedTowerStatAggregateInputSum inputs).2.1 output=(inputs.map (fun input => input.2.1 output)).sum at previous
  change (markedTowerStatAggregateInputSum inputs).2.2 output=(inputs.map (fun input => input.2.2 output)).sum at older
  unfold markedTowerStatTerminalPowers
  rw [previous,older,←sum_map_add_integer]

/-- ENTIRE native terminal triple is additive over arbitrary signed
ALL9 payload lists; every incoming pointed coordinate is preserved. -/
theorem marked_tower_stat_terminal_ENTIRE_value_input_sum
    (key : MarkedTowerStatStateKey) (inputs : List MarkedTowerStatStateValue) (slot : MarkedTowerStatResultSlot) :
    markedTowerStatResultComponent slot (markedTowerStatTerminalResultValue key (markedTowerStatAggregateInputSum inputs))=
      (inputs.map (fun input => markedTowerStatResultComponent slot (markedTowerStatTerminalResultValue key input))).sum := by
  cases slot with
  | none =>
    have mass := marked_tower_stat_aggregate_ENTIRE_input_sum_components inputs none
    change (markedTowerStatAggregateInputSum inputs).1=(inputs.map Prod.fst).sum at mass
    dsimp only [markedTowerStatTerminalResultValue,markedTowerStatResultComponent]
    rw [mass,←sum_map_mul_right_integer]
  | some shot =>
    have component : ∀ input,
        markedTowerStatResultComponent (some shot) (markedTowerStatTerminalResultValue key input)=
        3*markedTowerStatTerminalPowers input (if shot then 2 else 0)*
          (2 : Int)^(markedTowerStatTerminalCounts key 1+markedTowerStatTerminalCounts key 3)+
        markedTowerStatTerminalPowers input (if shot then 3 else 1)*
          markedTowerStatTerminalPositiveFactor (markedTowerStatTerminalCounts key 1+markedTowerStatTerminalCounts key 3) := by
      intro input
      cases shot <;> rfl
    simp only [component]
    rw [marked_tower_stat_terminal_ENTIRE_power_input_sum,marked_tower_stat_terminal_ENTIRE_power_input_sum,
      sum_map_add_integer,sum_map_mul_right_integer,sum_map_mul_right_integer,sum_map_mul_left_integer]


/-- Whole original F-stock escape statistic. The virtual return bit is
retained in its original domain, while ONLY ordinary physical sources
contribute powers, exactly as in the manuscript physical profiles. -/
noncomputable def markedTowerStatOriginalEscapeComponent
    {F : Type} (frees : FiniteListing F) (ret : Option F) (value : LayerTrackedValues F)
    (slot : MarkedTowerStatResultSlot) (escape : LayerTrackedEscapeBits value) : Int :=
  match slot with
  | none => 1
  | some shot => ((layerRefinedProductionPhysicalSourceListing frees ret).elements.map (fun source =>
      if decide (value.returnShots source.val≠0)=shot then (3 : Int)^(value.degree source.val+bitValue (escape.val source.val)) else 0)).sum

/-- BOTH full/ordinary escape inverses retain the mandatory virtual
return escape and join the literal source triple to the ENTIRE original
physical escape stock, not a substituted or truncated population. -/
theorem marked_tower_stat_terminal_ENTIRE_original_full_escape_value
    {C F : Type} [DecidableEq F] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value)
    (terminal : markedTowerStatKeyTerminal cones (markedTowerStatPhysicalStateKey cones frees plan value)=true)
    (mass : Int) (slot : MarkedTowerStatResultSlot) :
    markedTowerStatResultComponent slot
      (markedTowerStatTerminalResultValue (markedTowerStatPhysicalStateKey cones frees plan value) (markedTowerStatPhysicalStateValue mass frees plan value))=
    ((layerTrackedEscapeListing frees value).elements.map (fun escape => mass*markedTowerStatOriginalEscapeComponent frees plan.ret value slot escape)).sum := by
  have native := marked_tower_stat_terminal_ENTIRE_original_physical_value cones frees plan value terminal mass slot
  let labels := layerRefinedProductionPhysicalEscapeLabels plan.ret value (fun source virtual => idle source (Or.inr virtual))
  have physical := weighted_sum_relabel_integer (layerTrackedEscapeListing frees value)
    (layerTrackedEscapeListing (layerRefinedProductionPhysicalSourceListing frees plan.ret) (layerRefinedProductionPhysicalValues plan.ret value)) labels
    (fun escape => mass*markedTowerStatOriginalEscapeComponent frees plan.ret value slot escape)
    (fun escape => mass*markedTowerStatPhysicalEscapeComponent (layerRefinedProductionPhysicalSourceListing frees plan.ret)
      (layerRefinedProductionPhysicalValues plan.ret value) slot escape) (by intro escape;cases slot <;> rfl)
  exact native.trans physical.symm

def markedTowerStatResultMerge (scale : Int) (before added : MarkedTowerStatResultValue) : MarkedTowerStatResultValue :=
  (before.1+scale*added.1,before.2.1+scale*added.2.1,before.2.2+scale*added.2.2)

/-- Literal _f1qs_add ordered dictionary. Existing keys retain their
position; new keys append at END; ZERO triples are ALWAYS retained. -/
noncomputable def markedTowerStatResultAdd (key : MarkedTowerStatResultKey) (value : MarkedTowerStatResultValue) (scale : Int) :
    MarkedTowerStatResultTable → MarkedTowerStatResultTable
  | [] => [(key,markedTowerStatResultMerge scale (0,0,0) value)]
  | entry::entries => if entry.1=key then (key,markedTowerStatResultMerge scale entry.2 value)::entries
      else entry::markedTowerStatResultAdd key value scale entries

def markedTowerStatResultObservation (slot : MarkedTowerStatResultSlot) (table : MarkedTowerStatResultTable) (observe : MarkedTowerStatResultKey → Int) : Int :=
  (table.map (fun entry => markedTowerStatResultComponent slot entry.2*observe entry.1)).sum

theorem marked_tower_stat_terminal_ENTIRE_result_merge_component
    (scale : Int) (first second : MarkedTowerStatResultValue) (slot : MarkedTowerStatResultSlot) :
    markedTowerStatResultComponent slot (markedTowerStatResultMerge scale first second)=
      markedTowerStatResultComponent slot first+scale*markedTowerStatResultComponent slot second := by
  cases slot with
  | none => rfl
  | some shot => cases shot <;> rfl

/-- Complete native result write observation, with all three signed
components and full output key; no zero-deletion side condition. -/
theorem marked_tower_stat_terminal_ENTIRE_result_add_observation
    (key : MarkedTowerStatResultKey) (value : MarkedTowerStatResultValue) (scale : Int) (table : MarkedTowerStatResultTable)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatResultKey → Int) :
    markedTowerStatResultObservation slot (markedTowerStatResultAdd key value scale table) observe=
      markedTowerStatResultObservation slot table observe+scale*markedTowerStatResultComponent slot value*observe key := by
  induction table with
  | nil =>
    change markedTowerStatResultComponent slot (markedTowerStatResultMerge scale (0,0,0) value)*observe key+0=
      0+scale*markedTowerStatResultComponent slot value*observe key
    rw [marked_tower_stat_terminal_ENTIRE_result_merge_component]
    have zero : markedTowerStatResultComponent slot (0,0,0)=0 := by cases slot with | none => rfl | some shot => cases shot <;> rfl
    rw [zero,Int.zero_add,Int.zero_add,Int.add_zero]
  | cons entry entries ih =>
    by_cases same : entry.1=key
    · rw [markedTowerStatResultAdd,ite_eq_left same]
      change markedTowerStatResultComponent slot (markedTowerStatResultMerge scale entry.2 value)*observe key+
          markedTowerStatResultObservation slot entries observe=
        (markedTowerStatResultComponent slot entry.2*observe entry.1+markedTowerStatResultObservation slot entries observe)+
          scale*markedTowerStatResultComponent slot value*observe key
      rw [marked_tower_stat_terminal_ENTIRE_result_merge_component,same,Int.add_mul]
      omega
    · rw [markedTowerStatResultAdd,ite_eq_right same]
      change markedTowerStatResultComponent slot entry.2*observe entry.1+
          markedTowerStatResultObservation slot (markedTowerStatResultAdd key value scale entries) observe=
        (markedTowerStatResultComponent slot entry.2*observe entry.1+markedTowerStatResultObservation slot entries observe)+
          scale*markedTowerStatResultComponent slot value*observe key
      rw [ih]
      omega

/-- Exact Python result-key order, including when the added vector is
all zero or its signed coordinates cancel previous values to zero. -/
theorem marked_tower_stat_terminal_ENTIRE_result_add_key_order
    (key : MarkedTowerStatResultKey) (value : MarkedTowerStatResultValue) (scale : Int) (table : MarkedTowerStatResultTable) :
    (markedTowerStatResultAdd key value scale table).map Prod.fst=
      if key∈table.map Prod.fst then table.map Prod.fst else table.map Prod.fst++[key] := by
  induction table with
  | nil => simp [markedTowerStatResultAdd]
  | cons entry entries ih =>
    by_cases same : entry.1=key
    · simp [markedTowerStatResultAdd,same]
    · rw [markedTowerStatResultAdd,ite_eq_right same,List.map_cons,ih]
      by_cases present : key∈entries.map Prod.fst <;> simp [Ne.symm same,present]

/-- END-TO-END actual terminal RESULT write for an entire original
physical prefix family sharing a native full key. ALL original escape
choices and BOTH pointed shot classes are counted, with exact result
key and arbitrary signed masses. No supplied coarse grammar/profile or
escape factor supplies the count; physical histories derive all guards. -/
theorem marked_tower_stat_terminal_ENTIRE_original_family_result_write
    {H C F : Type} [DecidableEq F] (family : FiniteListing H) (cones : FiniteListing C) (frees : FiniteListing F)
    (focus : C → Option C) (ret : Option F) (histories : H → MarkedTowerStatOriginalPhysicalHistory cones frees focus ret)
    (weights : H → Int) (key : MarkedTowerStatStateKey)
    (sameKey : ∀ h,markedTowerStatPhysicalStateKey cones frees (histories h).plan (histories h).value=key)
    (terminal : markedTowerStatKeyTerminal cones key=true) (prior : MarkedTowerStatResultTable)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatResultKey → Int) :
    markedTowerStatResultObservation slot
      (markedTowerStatResultAdd (markedTowerStatTerminalResultKey key)
        (markedTowerStatTerminalResultValue key (markedTowerStatAggregateInputSum (family.elements.map (fun h =>
          markedTowerStatPhysicalStateValue (weights h) frees (histories h).plan (histories h).value)))) 1 prior) observe=
      markedTowerStatResultObservation slot prior observe+
        (family.elements.map (fun h => ((layerTrackedEscapeListing frees (histories h).value).elements.map (fun escape =>
          weights h*markedTowerStatOriginalEscapeComponent frees (histories h).plan.ret (histories h).value slot escape*
            observe (markedTowerStatTerminalResultKey key))).sum)).sum := by
  rw [marked_tower_stat_terminal_ENTIRE_result_add_observation,Int.one_mul,marked_tower_stat_terminal_ENTIRE_value_input_sum,
    List.map_map,←sum_map_mul_right_integer]
  apply congrArg (fun n : Int => markedTowerStatResultObservation slot prior observe+n)
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  have idle : LayerIdleSourceCounterInvariant (histories h).plan (histories h).value := by
    rw [(histories h).actual]
    exact marked_tower_stat_history_ENTIRE_idle cones frees _ _
  have done : markedTowerStatKeyTerminal cones (markedTowerStatPhysicalStateKey cones frees (histories h).plan (histories h).value)=true := by
    rw [sameKey h]
    exact terminal
  have physical := marked_tower_stat_terminal_ENTIRE_original_full_escape_value cones frees (histories h).plan (histories h).value idle done (weights h) slot
  rw [sameKey h] at physical
  dsimp only [Function.comp_def]
  rw [physical,←sum_map_mul_right_integer]

/-- Literal terminal RESULT emissions over the actual ordered current
dictionary. The full array/cache traversal is already protected; this
is its result-dictionary projection, with terminal-only writes. -/
noncomputable def markedTowerStatTerminalResultEntryLoop {C : Type} (cones : FiniteListing C) :
    MarkedTowerStatStateTable → MarkedTowerStatResultTable → MarkedTowerStatResultTable
  | [],prior => prior
  | entry::entries,prior => markedTowerStatTerminalResultEntryLoop cones entries
      (if markedTowerStatKeyTerminal cones entry.1 then
        markedTowerStatResultAdd (markedTowerStatTerminalResultKey entry.1) (markedTowerStatTerminalResultValue entry.1 entry.2) 1 prior else prior)

theorem marked_tower_stat_terminal_ENTIRE_result_entry_loop_observation
    {C : Type} (cones : FiniteListing C) (entries : MarkedTowerStatStateTable) (prior : MarkedTowerStatResultTable)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatResultKey → Int) :
    markedTowerStatResultObservation slot (markedTowerStatTerminalResultEntryLoop cones entries prior) observe=
      markedTowerStatResultObservation slot prior observe+
        (entries.map (fun entry => if markedTowerStatKeyTerminal cones entry.1 then
          markedTowerStatResultComponent slot (markedTowerStatTerminalResultValue entry.1 entry.2)*observe (markedTowerStatTerminalResultKey entry.1) else 0)).sum := by
  induction entries generalizing prior with
  | nil => simp only [markedTowerStatTerminalResultEntryLoop,List.map_nil,List.sum_nil,Int.add_zero]
  | cons entry entries ih =>
    dsimp only [markedTowerStatTerminalResultEntryLoop]
    rw [ih,List.map_cons,List.sum_cons]
    by_cases done : markedTowerStatKeyTerminal cones entry.1=true
    · rw [ite_eq_left done,ite_eq_left done,marked_tower_stat_terminal_ENTIRE_result_add_observation,Int.one_mul]
      omega
    · rw [ite_eq_right done,ite_eq_right done,Int.zero_add]


/-- Actual source terminal-row caller over the protected whole-history
forward invariant. The stored ALL9 row payload is joined to its
CANONICAL original physical key fiber by the moment theorem; neither
family support nor payload equality is assumed as a callback. The
literal zero-retaining result write counts EVERY original full-domain
escape of EVERY physical history represented by this actual row. -/
theorem marked_tower_stat_terminal_ENTIRE_actual_history_row_result
    {C F : Type} [DecidableEq F] {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F}
    (before : MarkedTowerStatHistoryForwardState cones frees focus ret)
    (index : Fin (cones.elements.length+frees.elements.length+1))
    (entry : MarkedTowerStatStateKey×MarkedTowerStatStateValue) (member : entry∈before.layers index)
    (terminal : markedTowerStatKeyTerminal cones entry.1=true) (prior : MarkedTowerStatResultTable)
    (slot : MarkedTowerStatResultSlot) (observe : MarkedTowerStatResultKey → Int) :
    markedTowerStatResultObservation slot
      (markedTowerStatResultAdd (markedTowerStatTerminalResultKey entry.1) (markedTowerStatTerminalResultValue entry.1 entry.2) 1 prior) observe=
      markedTowerStatResultObservation slot prior observe+
        ((markedTowerStatPhysicalKeyFiber (before.stocks index).listing (before.stocks index).keys entry.1).elements.map (fun h =>
          ((layerTrackedEscapeListing frees ((before.stocks index).data h.val).value).elements.map (fun escape =>
            (before.stocks index).weights h.val*
              markedTowerStatOriginalEscapeComponent frees ((before.stocks index).data h.val).plan.ret
                ((before.stocks index).data h.val).value slot escape*observe (markedTowerStatTerminalResultKey entry.1))).sum)).sum := by
  let stock := before.stocks index
  let family := markedTowerStatPhysicalKeyFiber stock.listing stock.keys entry.1
  have payload : entry.2=markedTowerStatAggregateInputSum (family.elements.map (fun h =>
      markedTowerStatPhysicalStateValue (stock.weights h.val) frees (stock.data h.val).plan (stock.data h.val).value)) :=
    marked_tower_stat_moments_ENTIRE_stored_fiber_payload stock.listing stock.keys stock.inputs (before.layers index)
      (before.valid index).1 (before.moments index) entry member
  rw [payload]
  exact marked_tower_stat_terminal_ENTIRE_original_family_result_write family cones frees focus ret
    (fun h => stock.data h.val) (fun h => stock.weights h.val) entry.1 (fun h => h.property) terminal prior slot observe

end ReducibleFlow.Formal

-- FR653: original physical terminal iff final placed index; literal interleaved source result/array/cache execution and whole independent history/escape census.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Literal source terminal status is equivalent to placement of
EVERY original physical cone/free vertex, including the separate
optional return label. No reconstructed numeric carrier is substituted. -/
theorem marked_tower_stat_result_ENTIRE_original_terminal_placed
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) :
    markedTowerStatKeyTerminal cones (markedTowerStatPhysicalStateKey cones frees plan value)=true ↔
      ∀ node : Sum C F,0<plan.position node := by
  have physical : markedTowerStatKeyTerminal cones (markedTowerStatPhysicalStateKey cones frees plan value)=true ↔
      (∀ cone,layerPlacementCohort plan (.inl cone)=.previous ∨ layerPlacementCohort plan (.inl cone)=.older) ∧
      (layerRefinedProductionCohortSourceListing frees plan .unplaced).elements.length=0 ∧
      layerRefinedProductionLiteralReturnStatus plan≠1 := by
    rw [marked_tower_stat_forward_ENTIRE_original_terminal_projection,
      marked_tower_plain_source_dp_ENTIRE_terminal_native,layer_plain_cache_terminal_check_iff]
    dsimp only [LayerPlainProductionCacheTerminal,markedTowerStatKeyPlainCache,markedTowerStatPhysicalStateKey]
    rw [marked_tower_stat_key_ENTIRE_decode_physical_mask,marked_tower_stat_key_ENTIRE_decode_physical_mask]
    simp only [decide_eq_true_eq]
  rw [physical]
  constructor
  · rintro ⟨conesPlaced,depleted,returnPlaced⟩ node
    cases node with
    | inl cone =>
      apply (layer_placement_cohort_active plan (.inl cone)).mp
      rcases conesPlaced cone with previous | older
      · rw [previous];decide
      · rw [older];decide
    | inr source =>
      apply Classical.byContradiction
      intro absent
      have zero : plan.position (.inr source)=0 := by omega
      by_cases ordinary : plan.ret≠some source
      · have positive := finite_listing_positive (layerRefinedProductionCohortSourceListing frees plan .unplaced)
          ⟨source,ordinary,(layer_placement_cohort_unplaced plan (.inr source)).mpr zero⟩
        omega
      · have virtual : plan.ret=some source := Classical.byContradiction ordinary
        have status : layerRefinedProductionLiteralReturnStatus plan=1 := by simp only [layerRefinedProductionLiteralReturnStatus,virtual,ite_eq_left zero]
        exact returnPlaced status
  · intro allPlaced
    refine ⟨?_,?_,?_⟩
    · intro cone
      have active := (layer_placement_cohort_active plan (.inl cone)).mpr (allPlaced (.inl cone))
      cases cohort : layerPlacementCohort plan (.inl cone) with
      | unplaced => exact False.elim (active cohort)
      | previous => exact Or.inl rfl
      | older => exact Or.inr rfl
    · have empty : (layerRefinedProductionCohortSourceListing frees plan .unplaced).elements=[] := List.eq_nil_iff_forall_not_mem.mpr (by
        intro source _
        have zero := (layer_placement_cohort_unplaced plan (.inr source.val)).mp source.property.2
        have positive := allPlaced (.inr source.val)
        omega)
      rw [empty]
      rfl
    · cases ret : plan.ret with
      | none => simp only [layerRefinedProductionLiteralReturnStatus,ret];decide
      | some source =>
        have positive := allPlaced (.inr source)
        have nonzero : plan.position (.inr source)≠0 := by omega
        simp only [layerRefinedProductionLiteralReturnStatus,ret,ite_eq_right nonzero]
        decide

/-- Terminality is EXACTLY the final actual placed cardinality. -/
theorem marked_tower_stat_result_ENTIRE_original_terminal_cardinality
    {C F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) :
    markedTowerStatKeyTerminal cones (markedTowerStatPhysicalStateKey cones frees plan value)=true ↔
      (layerPlacedNodeListing cones frees plan).elements.length=cones.elements.length+frees.elements.length := by
  rw [marked_tower_stat_result_ENTIRE_original_terminal_placed,layerPlacedNodeListing,selection_size_listing]
  have total : (sumListing cones frees).elements.length=cones.elements.length+frees.elements.length := by
    simp only [sumListing,List.length_append,List.length_map]
  rw [←total,selection_size_full_iff]

/-- Every LIVE actual source row has a genuine original physical
history in its canonical key fiber. Its stock location therefore
DERIVES terminal iff the current index is the final c+ff index. -/
theorem marked_tower_stat_result_ENTIRE_actual_row_terminal_last
    {C F : Type} [DecidableEq C] {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F}
    (state : MarkedTowerStatHistoryForwardState cones frees focus ret) (index : Fin (cones.elements.length+frees.elements.length+1))
    (entry : MarkedTowerStatStateKey×MarkedTowerStatStateValue) (member : entry∈state.layers index) :
    markedTowerStatKeyTerminal cones entry.1=true ↔ index.val=cones.elements.length+frees.elements.length := by
  let stock := state.stocks index
  let family := markedTowerStatPhysicalKeyFiber stock.listing stock.keys entry.1
  have payload : entry.2=markedTowerStatAggregateInputSum (family.elements.map (fun h => stock.inputs h.val)) :=
    marked_tower_stat_moments_ENTIRE_stored_fiber_payload stock.listing stock.keys stock.inputs (state.layers index)
      (state.valid index).1 (state.moments index) entry member
  have live : markedTowerStatStateLive (markedTowerStatAggregateInputSum (family.elements.map (fun h => stock.inputs h.val)))=true := by
    rw [←payload]
    exact (state.valid index).2 entry member
  let witness := Classical.choice (marked_tower_stat_forward_ENTIRE_live_family_nonempty family _ live)
  have same : markedTowerStatPhysicalStateKey cones frees (stock.data witness.val).plan (stock.data witness.val).value=entry.1 := witness.property
  have physical := marked_tower_stat_result_ENTIRE_original_terminal_cardinality cones frees (stock.data witness.val).plan (stock.data witness.val).value
  rw [same,stock.located witness.val] at physical
  exact physical

/-- Before the last index, the real terminal result loop performs NO
writes, preserving literal key order, zero triples and every prior value. -/
theorem marked_tower_stat_result_ENTIRE_no_terminal_entries
    {C : Type} (cones : FiniteListing C) (entries : MarkedTowerStatStateTable)
    (none : ∀ entry∈entries,markedTowerStatKeyTerminal cones entry.1≠true) (prior : MarkedTowerStatResultTable) :
    markedTowerStatTerminalResultEntryLoop cones entries prior=prior := by
  induction entries generalizing prior with
  | nil => rfl
  | cons entry entries ih =>
    rw [markedTowerStatTerminalResultEntryLoop,ite_eq_right (none entry List.mem_cons_self)]
    exact ih (fun row member => none row (List.mem_cons_of_mem _ member)) prior

theorem marked_tower_stat_result_ENTIRE_before_last_no_writes
    {C F : Type} [DecidableEq C] {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F}
    (state : MarkedTowerStatHistoryForwardState cones frees focus ret) (index : Fin (cones.elements.length+frees.elements.length+1))
    (earlier : index.val≠cones.elements.length+frees.elements.length) (prior : MarkedTowerStatResultTable) :
    markedTowerStatTerminalResultEntryLoop cones (state.layers index) prior=prior := by
  apply marked_tower_stat_result_ENTIRE_no_terminal_entries
  intro entry member terminal
  exact earlier ((marked_tower_stat_result_ENTIRE_actual_row_terminal_last state index entry member).mp terminal)

/-- All-terminal outgoing dictionary iteration makes NO helper
requests and preserves the actual WHOLE array/cache pair literally. -/
theorem marked_tower_stat_result_ENTIRE_terminal_outgoing_unchanged
    {capacity : Nat} {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) (placed : Nat)
    (entries : MarkedTowerStatStateTable)
    (inside : ∀ entry∈entries,∀ record∈markedTowerStatNativeRecords cones focus entry.1,placed+markedTowerStatKeyIncrement cones record<capacity)
    (done : ∀ entry∈entries,markedTowerStatKeyTerminal cones entry.1=true)
    (layers : MarkedTowerStatLayerArray capacity) (cache : MarkedTowerStatHelperContext) :
    markedTowerStatLayerOutgoingEntryLoop cones focus placed entries inside layers cache=(layers,cache) := by
  induction entries generalizing layers cache with
  | nil => rfl
  | cons entry entries ih =>
    dsimp only [markedTowerStatLayerOutgoingEntryLoop]
    rw [ite_eq_left (done entry List.mem_cons_self)]
    exact ih _ (fun row member => done row (List.mem_cons_of_mem _ member)) layers cache

/-- The actual final placed-layer advance has ALL rows terminal and
leaves BOTH source array and helper context unchanged. -/
theorem marked_tower_stat_result_ENTIRE_last_advance_unchanged
    {C F : Type} [DecidableEq C] [DecidableEq F] {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F}
    (state : MarkedTowerStatHistoryForwardState cones frees focus ret) :
    (state.advance (Fin.last (cones.elements.length+frees.elements.length))).layers=state.layers ∧
      (state.advance (Fin.last (cones.elements.length+frees.elements.length))).cache=state.cache := by
  let last := Fin.last (cones.elements.length+frees.elements.length)
  obtain ⟨inside,layersSame,cacheSame,_⟩ := marked_tower_stat_history_ENTIRE_advance_actual_source state last
  have terminal : ∀ entry∈state.layers last,markedTowerStatKeyTerminal cones entry.1=true := by
    intro entry member
    exact (marked_tower_stat_result_ENTIRE_actual_row_terminal_last state last entry member).mpr rfl
  have unchanged := marked_tower_stat_result_ENTIRE_terminal_outgoing_unchanged cones focus last.val (state.layers last) inside terminal state.layers state.cache
  rw [unchanged] at layersSame cacheSame
  exact ⟨layersSame,cacheSame⟩


/-- Literal SINGLE source dictionary pass, interleaving terminal
result writes with nonterminal record/helper execution in stored order.
No result postpass or reordered helper trace defines this function. -/
noncomputable def markedTowerStatSourceJointEntryLoop {capacity : Nat} {C : Type} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (placed : Nat) :
    (entries : MarkedTowerStatStateTable) →
    (∀ entry∈entries,∀ record∈markedTowerStatNativeRecords cones focus entry.1,
      placed+markedTowerStatKeyIncrement cones record<capacity) →
    MarkedTowerStatLayerArray capacity → MarkedTowerStatHelperContext → MarkedTowerStatResultTable →
      (MarkedTowerStatLayerArray capacity×MarkedTowerStatHelperContext)×MarkedTowerStatResultTable
  | [],_,layers,cache,prior => ((layers,cache),prior)
  | entry::entries,inside,layers,cache,prior =>
    let current := if markedTowerStatKeyTerminal cones entry.1 then
      ((layers,cache),markedTowerStatResultAdd (markedTowerStatTerminalResultKey entry.1) (markedTowerStatTerminalResultValue entry.1 entry.2) 1 prior)
      else (markedTowerStatLayerRecordLoop cones focus entry.1 entry.2 placed (markedTowerStatNativeRecords cones focus entry.1)
        (inside entry List.mem_cons_self) layers cache,prior)
    markedTowerStatSourceJointEntryLoop cones focus placed entries
      (fun row member => inside row (List.mem_cons_of_mem _ member)) current.1.1 current.1.2 current.2

/-- BOTH projections of the actual INTERLEAVED pass equal the protected
outgoing source/cache loop and literal terminal result emissions.
The identity is proved, not assumed as a postpass interpretation. -/
theorem marked_tower_stat_result_ENTIRE_joint_entry_projections
    {capacity : Nat} {C : Type} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) (placed : Nat)
    (entries : MarkedTowerStatStateTable)
    (inside : ∀ entry∈entries,∀ record∈markedTowerStatNativeRecords cones focus entry.1,placed+markedTowerStatKeyIncrement cones record<capacity)
    (layers : MarkedTowerStatLayerArray capacity) (cache : MarkedTowerStatHelperContext) (prior : MarkedTowerStatResultTable) :
    markedTowerStatSourceJointEntryLoop cones focus placed entries inside layers cache prior=
      (markedTowerStatLayerOutgoingEntryLoop cones focus placed entries inside layers cache,
        markedTowerStatTerminalResultEntryLoop cones entries prior) := by
  induction entries generalizing layers cache prior with
  | nil => rfl
  | cons entry entries ih =>
    dsimp only [markedTowerStatSourceJointEntryLoop,markedTowerStatLayerOutgoingEntryLoop,markedTowerStatTerminalResultEntryLoop]
    by_cases terminal : markedTowerStatKeyTerminal cones entry.1=true
    · simp only [ite_eq_left terminal]
      exact ih _ layers cache _
    · simp only [ite_eq_right terminal]
      exact ih _ _ _ prior

/-- Whole source traversal with result emissions BEFORE each layer
advance, retaining the actual current dictionary snapshot. -/
noncomputable def markedTowerStatHistoryResultFold
    {C F : Type} [DecidableEq C] [DecidableEq F] {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F} :
    List (Fin (cones.elements.length+frees.elements.length+1)) →
      MarkedTowerStatHistoryForwardState cones frees focus ret → MarkedTowerStatResultTable →
      MarkedTowerStatHistoryForwardState cones frees focus ret×MarkedTowerStatResultTable
  | [],state,prior => (state,prior)
  | index::indices,state,prior => markedTowerStatHistoryResultFold indices (state.advance index)
      (markedTowerStatTerminalResultEntryLoop cones (state.layers index) prior)

theorem marked_tower_stat_result_ENTIRE_fold_array_projection
    {C F : Type} [DecidableEq C] [DecidableEq F] {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F}
    (indices : List (Fin (cones.elements.length+frees.elements.length+1)))
    (state : MarkedTowerStatHistoryForwardState cones frees focus ret) (prior : MarkedTowerStatResultTable) :
    (markedTowerStatHistoryResultFold indices state prior).1=markedTowerStatHistoryForwardFold indices state := by
  induction indices generalizing state prior with
  | nil => rfl
  | cons index indices ih => exact ih _ _

theorem marked_tower_stat_result_ENTIRE_fold_append
    {C F : Type} [DecidableEq C] [DecidableEq F] {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F}
    (indices suffix : List (Fin (cones.elements.length+frees.elements.length+1)))
    (state : MarkedTowerStatHistoryForwardState cones frees focus ret) (prior : MarkedTowerStatResultTable) :
    markedTowerStatHistoryResultFold (indices++suffix) state prior=
      markedTowerStatHistoryResultFold suffix (markedTowerStatHistoryResultFold indices state prior).1 (markedTowerStatHistoryResultFold indices state prior).2 := by
  induction indices generalizing state prior with
  | nil => rfl
  | cons index indices ih => exact ih _ _

theorem marked_tower_stat_result_ENTIRE_outgoing_fold_append
    {C F : Type} [DecidableEq C] [DecidableEq F] {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F}
    (indices suffix : List (Fin (cones.elements.length+frees.elements.length+1)))
    (state : MarkedTowerStatHistoryForwardState cones frees focus ret) :
    markedTowerStatHistoryForwardFold (indices++suffix) state=
      markedTowerStatHistoryForwardFold suffix (markedTowerStatHistoryForwardFold indices state) := by
  induction indices generalizing state with
  | nil => rfl
  | cons index indices ih => exact ih _

end ReducibleFlow.Formal
