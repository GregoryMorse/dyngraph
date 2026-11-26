module
public import MarkedPermutationRestriction
public import FixedRootPermutationRestriction
public import TowerAncestorHistogramPrefix
public import MarkedTowerPlacementCoreShape
public import WeightedIntegerPiSums
public import StandaloneSelfcoreLift
public import MarkedTowerPlacementRootValidity
public import ComputablePopulationMatrices
public import OeisLabeledElectionExports
public import OeisStrongNoHeaderExports
public import PhysicalCoreInflationNativeWords
public import SelfcoreChainFixedProfileCount
public import ColoredLabelIsomorphisms
public import DoublyPointedLabels
public import SelfcoreLiteralNativeOwnerCoordinates
public import SelfcoreLiteralRecoveredTerminalData
public import SelfcoreChainLabelBijection
public import SelfcoreLiteralNativeWholeCodeInjectivity
public import SelfcoreWholeNativeOriginalBodyOrder
public import SelfcoreWholeChainOriginalBodyRecovery
public import SelfcoreWholeChainCanonicalReturnRecovery
public import SelfcoreWholeChainSourceMinimumRecovery
public import SelfcoreOriginalAncestorChainLevels
public import SelfcoreNativeChainCorePreservation
public import SelfcoreOriginalTerminalTaggedStateIso
public import SelfcoreOriginalCanonicalSourceOrderUnique
public import SelfcoreNativeAncestorPrefixStability
public import SelfcoreOriginalOuterACompletePinned
public import SelfcoreLiteralOuterAWholeRecovery
public import SelfcoreOriginalCanonicalNativeStepFactorization
public import SelfcoreOriginalCanonicalPhysicalPrefixUnique
public import SelfcoreOriginalCanonicalWholeRecoveryUnique
public import SelfcoreOriginalCanonicalCompleteSeedIsoUnique
public import SelfcoreOriginalOuterACompleteMatrixUnique
import all SelfcoreWholeMarkedMExtractionReadiness
public import SelfcoreWholeOriginalTerminalListingRecoveryPart02
import all SelfcoreWholeOriginalTerminalListingRecoveryPart02

@[expose] public section

-- FR388: original fixed-depth graph populations to actual-size physical mid.
namespace ReducibleFlow.Formal
open Classical

open Classical

open Classical

/-- The complete ORIGINAL graph domain count equals the literal source depth,
positive-ts, fatness and entry/single loops with its actual lf*A/mid rows. -/
theorem selfcore_original_WHOLE_ALL_orders_ENTIRE_literal_SOURCE_size_loops {V Other : Type}
    (vertices : FiniteListing V) {h m : V} (different : m≠h)
    (cache : StandaloneValidHeaderFMMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSharedCacheModels cache) :
    (finiteCardinality ⟨selfcoreOriginalWholeGraphListing vertices h m⟩ : Int)=
      selfcoreSourceLiteralSizeLoopCount vertices.elements.length cache := by
  have counted := selfcore_original_WHOLE_ALL_orders_ENTIRE_actual_SOURCE_size_rows vertices different cache valid
  have grouped : ((finListing vertices.elements.length).elements.map (fun depth =>
      (boolListing.elements.map (fun flag =>
        ((colorPopulationVectorListing (selfcoreChainOrdinaryListing vertices h m) (finListing (depth.val+2))).elements.map
          (fun counts => selfcoreSourceActualSizeRow vertices.elements.length depth.val flag
            (selfcoreSourceBlockSizes (fun i => (counts i).val)) cache)).sum)).sum)).sum=
      IntPrefixSum vertices.elements.length (fun depth => selfcoreSourceLiteralDepthSizeSum vertices.elements.length depth cache) := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro depth _
    exact selfcore_original_ALL_profiles_flags_actual_SOURCE_depth_loop vertices different depth.val cache valid
  rw [grouped] at counted
  have bounded := selfcore_fat_seed_listing_length_at_least_two vertices h ⟨m,different⟩
  have trim := int_prefix_sum_truncate
    (fun depth => selfcoreSourceLiteralDepthSizeSum vertices.elements.length depth cache)
    (vertices.elements.length-2) vertices.elements.length (by omega)
    (fun depth lower _ => selfcore_source_literal_depth_size_sum_ZERO_outside_loop
      vertices.elements.length depth bounded lower cache)
  rw [trim] at counted
  have shift : ∀ n start : Nat, ∀ f : Nat → Int,
      ((finListing n).elements.map (fun i => f (start+i.val)))=(List.range' start n).map f := by
    intro n start f
    induction n with
    | zero => rfl
    | succ n ih =>
      change ((List.finRange (n+1)).map _)=_
      rw [List.finRange_succ_last,List.map_append,List.map_map,List.map_singleton,
        List.range'_1_concat,List.map_append,List.map_singleton]
      simpa only [Function.comp_def,Fin.val_castSucc,Fin.val_last,finListing] using
        congrArg (fun xs => xs++[f (start+n)]) ih
  have word := shift (vertices.elements.length-2) 1
    (fun k => selfcoreSourceLiteralDepthSizeSum vertices.elements.length (k-1) cache)
  have shifted : IntPrefixSum (vertices.elements.length-2)
      (fun depth => selfcoreSourceLiteralDepthSizeSum vertices.elements.length depth cache)=
      ((List.range' 1 (vertices.elements.length-2)).map
        (fun k => selfcoreSourceLiteralDepthSizeSum vertices.elements.length (k-1) cache)).sum := by
    have points : ((finListing (vertices.elements.length-2)).elements.map
        (fun i => selfcoreSourceLiteralDepthSizeSum vertices.elements.length (1+i.val-1) cache))=
        (finListing (vertices.elements.length-2)).elements.map
          (fun i => selfcoreSourceLiteralDepthSizeSum vertices.elements.length i.val cache) := by
      apply List.map_congr_left
      intro i _
      have same : 1+i.val-1=i.val := by omega
      rw [same]
    rw [points] at word
    exact congrArg List.sum word
  rw [shifted] at counted
  exact counted


/-! FR394: Complete original graph count joined to the actual sequential selfcore memo/loop port. -/

theorem selfcore_source_dictionary_ENTIRE_lookup {K : Type} [DecidableEq K] (table : FiniteWeightedTable K)
    (unique : (table.map Prod.fst).Nodup) (key : K) :
    weightedTableLookup table key = (table.lookup key).getD 0 := by
  induction table with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨headKey, weight⟩
    have keys := List.nodup_cons.mp unique
    have later := ih keys.2
    change weight * (if headKey = key then 1 else 0) + weightedTableLookup tail key = _
    by_cases same : key = headKey
    · have absent : weightedTableLookup tail key = 0 := by
        have zero := List.map_congr_left (l := tail) (f := fun entry =>
          entry.2 * (if entry.1 = key then (1 : Int) else 0)) (g := fun _ => (0 : Int))
          (fun entry member => by
            have different : entry.1 ≠ key := by
              intro equal
              exact keys.1 (List.mem_map.mpr ⟨entry, member, equal.trans same⟩)
            rw [ite_eq_right different, Int.mul_zero])
        exact (congrArg List.sum zero).trans (sum_map_zero_integer tail)
      rw [absent]
      simp only [same, ite_true, Int.mul_one, Int.add_zero,
        List.lookup_cons, beq_self_eq_true, Option.getD_some]
    · simp only [ite_eq_right (Ne.symm same), Int.mul_zero, Int.zero_add,
        List.lookup_cons, beq_eq_false_iff_ne.mpr same]
      exact later



theorem selfcore_source_size_vector_ENTIRE_literal_lookup {depth : Nat}
    (row : List Nat) (size : row.length=depth+2) :
    selfcoreSourceSizeVector (fun i : Fin (depth+2) => row.getD i.val 0)=
      (fun index => (row[index]?.getD 1)-1) := by
  funext index
  unfold selfcoreSourceSizeVector
  by_cases bound : index<depth+2
  · rw [dite_eq_left bound]
    change row.getD index 0-1=row[index]?.getD 1-1
    rw [List.getD_eq_getElem?_getD]
    have actual : index<row.length := by omega
    rw [List.getElem?_eq_getElem actual]
    rfl
  · rw [dite_eq_right bound]
    have absent : row.length≤index := by omega
    rw [List.getElem?_eq_none absent]
    rfl

theorem selfcore_source_positive_row_actual_WHOLE_warm_mid_execution
    {Other : Type} (n depth : Nat) (row : List Nat) (size : row.length=depth+2)
    (flag : Bool) (degree : Nat) (state : StandaloneValidHeaderSelfcoreMidQueryState Other)
    (valid : StandaloneValidHeaderSelfcoreMidQueryModels state)
    (zero : StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet) :
    ∃ value updated, standaloneValidHeaderSelfcoreMidWholeQuery n (depth+1) (by omega)
      (fun index => (row[index]?.getD 1)-1) flag degree state=some (value,[degree],updated) ∧
      value=standaloneValidHeaderSelfcorePhysicalMidSum (depth+1)
        (selfcoreSourceSizeVector (fun i : Fin (depth+2) => row.getD i.val 0))
        flag (n+1) ⟨1,by omega⟩ [] [degree] ∧
      StandaloneValidHeaderSelfcoreMidQueryModels updated ∧
      StandaloneValidHeaderSelfcoreIsZeroCacheModels updated.alphabet := by
  rw [←selfcore_source_size_vector_ENTIRE_literal_lookup row size]
  exact standalone_valid_header_selfcore_mid_actual_WHOLE_physical_sum
    (depth+1) _ flag (n+1) ⟨1,by omega⟩ [] [degree] state valid zero

/-- Literal A.items loop, executing each mid with the preceding updated caches. -/
def selfcoreSourceActualAItems {Other : Type} (n depth : Nat) (row : List Nat) (flag : Bool) :
    FiniteWeightedTable Nat → StandaloneValidHeaderSelfcoreMidQueryState Other →
    Option (Int × StandaloneValidHeaderSelfcoreMidQueryState Other)
  | [],state => some (0,state)
  | entry::rest,state =>
    (standaloneValidHeaderSelfcoreMidWholeQuery n (depth+1) (by omega)
      (fun index => (row[index]?.getD 1)-1) flag entry.1 state).bind (fun child =>
      (selfcoreSourceActualAItems n depth row flag rest child.2.2).map
        (fun later => (entry.2*child.1+later.1,later.2)))

theorem selfcore_source_actual_A_items_WHOLE_execution_count_models
    {Other : Type} (n depth : Nat) (row : List Nat) (size : row.length=depth+2)
    (flag : Bool) (table : FiniteWeightedTable Nat)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other)
    (valid : StandaloneValidHeaderSelfcoreMidQueryModels state)
    (zero : StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet) :
    ∃ value updated, selfcoreSourceActualAItems n depth row flag table state=some (value,updated) ∧
      value=weightedTableObservation table (fun degree =>
        standaloneValidHeaderSelfcorePhysicalMidSum (depth+1)
          (selfcoreSourceSizeVector (fun i : Fin (depth+2) => row.getD i.val 0))
          flag (n+1) ⟨1,by omega⟩ [] [degree]) ∧
      StandaloneValidHeaderSelfcoreMidQueryModels updated ∧
      StandaloneValidHeaderSelfcoreIsZeroCacheModels updated.alphabet := by
  induction table generalizing state with
  | nil => exact ⟨0,state,rfl,rfl,valid,zero⟩
  | cons entry rest ih =>
    obtain ⟨child,next,executed,counted,models,boundary⟩ :=
      selfcore_source_positive_row_actual_WHOLE_warm_mid_execution n depth row size flag entry.1 state valid zero
    obtain ⟨later,updated,run,total,lastModels,lastBoundary⟩ := ih next models boundary
    refine ⟨entry.2*child+later,updated,?_,?_,lastModels,lastBoundary⟩
    · simp only [selfcoreSourceActualAItems,executed,Option.bind_some,run,Option.map_some]
    · simp only [weightedTableObservation,List.map_cons,List.sum_cons]
      rw [counted,total]
      rfl


theorem selfcore_source_A_table_ENTIRE_warm_observation {Other : Type} (s : Nat)
    (table : FiniteWeightedTable Nat) (unique : (table.map Prod.fst).Nodup)
    (getters : ∀ degree, (table.lookup degree).getD 0=(flatMarkedWholeDegreeShapeNative (s+2) degree : Int))
    (reference : StandaloneValidHeaderFMMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSharedCacheModels reference) (observe : Nat → Int) :
    weightedTableObservation table observe=
      weightedTableObservation (standaloneValidHeaderFMMASharedQuery s reference).1 observe := by
  apply weighted_table_lookup_observation_ext
  intro degree
  have referenceUnique : ((standaloneValidHeaderFMMASharedQuery s reference).1.map Prod.fst).Nodup :=
    standalone_valid_header_fmm_A_rows_query_unique (s+2) (flatMarkedShapes (s+2)) [] List.nodup_nil
      (standaloneValidHeaderFMMSharedProject reference)
  rw [selfcore_source_dictionary_ENTIRE_lookup table unique degree,
    selfcore_source_dictionary_ENTIRE_lookup _ referenceUnique degree,getters degree,
    (standalone_valid_header_fmm_A_shared_models s degree reference valid).1]

/-- Literal source lf without a profile-support guard. -/
def selfcoreSourceLiteralLabelFactor (n depth : Nat) (flag : Bool) (row : List Nat) : Int :=
  (numericSequentialMultinomial (n-2)
    (selfcoreSourceOrdinaryPools (fun i : Fin (depth+2) => row.getD i.val 0))*
    selfcoreSourceEntryDesignation flag (fun i : Fin (depth+2) => row.getD i.val 0) : Nat)

theorem selfcore_source_positive_composition_ENTIRE_literal_label_factor
    (n depth : Nat) (domain : 2≤n) (row : List Nat)
    (member : row∈selfcoreSourcePositiveCompositions (depth+2) n)
    (fat : 2≤row.getD (depth+1) 0) (flag : Bool) :
    selfcoreSourceLabelFactor n depth flag (fun i => row.getD i.val 0)=
      selfcoreSourceLiteralLabelFactor n depth flag row := by
  have shift : n-2+2=n := by omega
  let actual : SelfcoreSourcePositiveFatRow (n-2) depth :=
    ⟨row,by simpa only [shift] using member,fat⟩
  have pools := (selfcore_source_positive_row_ENTIRE_pool_facts actual).1
  change (selfcoreSourceOrdinaryPools (fun i : Fin (depth+2) => row.getD i.val 0)).sum=n-2 at pools
  unfold selfcoreSourceLabelFactor selfcoreSourceLiteralLabelFactor
  rw [ite_eq_left ⟨pools,fat⟩]

/-- Actual closed/A memo query followed by its literal items loop, sharing the
alphabet, mathematical table and context caches with every nested mid query. -/
def selfcoreSourceActualSizeRowQuery {Other : Type} (n depth : Nat) (row : List Nat) (flag : Bool)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other) :
    Option (Int × StandaloneValidHeaderSelfcoreMidQueryState Other) :=
  (standaloneValidHeaderSelfcoreTableQuery "A" ((row[0]?.getD 1)-1) state.alphabet state.tables).bind
    (fun result => match result.1 with
      | Sum.inr (Sum.inl table) =>
        (selfcoreSourceActualAItems n depth row flag table ⟨result.2.1,result.2.2,state.contexts⟩).map
          (fun later => (selfcoreSourceLiteralLabelFactor n depth flag row*later.1,later.2))
      | _ => none)

theorem selfcore_source_actual_size_row_WHOLE_execution_count_models
    {Other Reference : Type} (n depth : Nat) (domain : 2≤n) (row : List Nat)
    (member : row∈selfcoreSourcePositiveCompositions (depth+2) n)
    (fat : 2≤row.getD (depth+1) 0) (flag : Bool) (state : StandaloneValidHeaderSelfcoreMidQueryState Other)
    (valid : StandaloneValidHeaderSelfcoreMidQueryModels state)
    (zero : StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet)
    (reference : StandaloneValidHeaderFMMSharedCache Reference)
    (referenceValid : StandaloneValidHeaderFMMSharedCacheModels reference) :
    ∃ value updated, selfcoreSourceActualSizeRowQuery n depth row flag state=some (value,updated) ∧
      value=selfcoreSourceActualSizeRow n depth flag (fun i => row.getD i.val 0) reference ∧
      StandaloneValidHeaderSelfcoreMidQueryModels updated ∧
      StandaloneValidHeaderSelfcoreIsZeroCacheModels updated.alphabet := by
  have size := ((selfcore_source_positive_compositions_ENTIRE_membership (depth+2) n
    (by omega) (by omega) row).mp member).1
  have factor := selfcore_source_positive_composition_ENTIRE_literal_label_factor n depth domain row member fat flag
  have outer : row.getD 0 0-1=(row[0]?.getD 1)-1 := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show 0<row.length by omega)]
    rfl
  obtain ⟨payload,alphabet,tables,executed,counted,a,t⟩ :=
    standalone_valid_header_selfcore_five_kind_actual_memo_count_cache_models "A"
      ((row[0]?.getD 1)-1) (by simp) state.alphabet state.tables valid.1 valid.2.1
  simp only [StandaloneValidHeaderSelfcoreAlphabetValueModels,ite_true] at counted
  obtain ⟨table,same,unique,getters⟩ := counted
  have boundary := standalone_valid_header_selfcore_actual_table_query_preserves_Is_zero_boundary
    "A" ((row[0]?.getD 1)-1) state.alphabet state.tables zero payload alphabet tables executed
  let next : StandaloneValidHeaderSelfcoreMidQueryState Other := ⟨alphabet,tables,state.contexts⟩
  have nextValid : StandaloneValidHeaderSelfcoreMidQueryModels next := ⟨a,t,valid.2.2⟩
  obtain ⟨sub,updated,run,total,models,lastBoundary⟩ :=
    selfcore_source_actual_A_items_WHOLE_execution_count_models n depth row size flag table next nextValid boundary
  refine ⟨selfcoreSourceLiteralLabelFactor n depth flag row*sub,
    updated,?_,?_,models,lastBoundary⟩
  · simp only [selfcoreSourceActualSizeRowQuery,executed,Option.bind_some,same]
    change (selfcoreSourceActualAItems n depth row flag table next).map _=_
    rw [run]
    rfl
  · unfold selfcoreSourceActualSizeRow
    rw [total,factor]
    apply congrArg (fun value : Int => selfcoreSourceLiteralLabelFactor n depth flag row*value)
    change weightedTableObservation table _=weightedTableObservation
      (standaloneValidHeaderFMMASharedQuery (row.getD 0 0-1) reference).1 _
    rw [outer]
    exact selfcore_source_A_table_ENTIRE_warm_observation _ table unique getters reference referenceValid _


/-- Sequential literal accumulation with the state returned by each iteration. -/
def selfcoreSourceActualSumQuery {Item Other : Type}
    (query : Item → StandaloneValidHeaderSelfcoreMidQueryState Other →
      Option (Int × StandaloneValidHeaderSelfcoreMidQueryState Other)) :
    List Item → StandaloneValidHeaderSelfcoreMidQueryState Other →
      Option (Int × StandaloneValidHeaderSelfcoreMidQueryState Other)
  | [],state => some (0,state)
  | item::rest,state => (query item state).bind (fun first =>
      (selfcoreSourceActualSumQuery query rest first.2).map
        (fun later => (first.1+later.1,later.2)))

theorem selfcore_source_actual_sum_WHOLE_sequential_execution_models
    {Item Other : Type} (items : List Item)
    (query : Item → StandaloneValidHeaderSelfcoreMidQueryState Other →
      Option (Int × StandaloneValidHeaderSelfcoreMidQueryState Other)) (observe : Item → Int)
    (correct : ∀ item, item∈items → ∀ state : StandaloneValidHeaderSelfcoreMidQueryState Other,
      StandaloneValidHeaderSelfcoreMidQueryModels state →
      StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet →
      ∃ value updated, query item state=some (value,updated) ∧ value=observe item ∧
        StandaloneValidHeaderSelfcoreMidQueryModels updated ∧
        StandaloneValidHeaderSelfcoreIsZeroCacheModels updated.alphabet)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other)
    (valid : StandaloneValidHeaderSelfcoreMidQueryModels state)
    (zero : StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet) :
    ∃ value updated, selfcoreSourceActualSumQuery query items state=some (value,updated) ∧
      value=(items.map observe).sum ∧ StandaloneValidHeaderSelfcoreMidQueryModels updated ∧
      StandaloneValidHeaderSelfcoreIsZeroCacheModels updated.alphabet := by
  induction items generalizing state with
  | nil => exact ⟨0,state,rfl,rfl,valid,zero⟩
  | cons item rest ih =>
    obtain ⟨first,next,run,counted,models,boundary⟩ := correct item (by simp) state valid zero
    obtain ⟨later,updated,executed,total,lastModels,lastBoundary⟩ := ih
      (fun item member => correct item (List.mem_cons_of_mem _ member)) next models boundary
    refine ⟨first+later,updated,?_,?_,lastModels,lastBoundary⟩
    · simp only [selfcoreSourceActualSumQuery,run,Option.bind_some,executed,Option.map_some]
    · simp only [List.map_cons,List.sum_cons,counted,total]

def selfcoreSourceActualDepthQuery {Other : Type} (n depth : Nat)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other) :
    Option (Int × StandaloneValidHeaderSelfcoreMidQueryState Other) :=
  selfcoreSourceActualSumQuery
    (fun row state => if 2≤row.getD (depth+1) 0 then
      selfcoreSourceActualSumQuery (fun flag state => selfcoreSourceActualSizeRowQuery n depth row flag state)
        [true,false] state
      else some (0,state))
    (selfcoreSourcePositiveCompositions (depth+2) n) state

theorem selfcore_source_actual_depth_WHOLE_execution_count_models
    {Other Reference : Type} (n depth : Nat) (positive : 0<n)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other)
    (valid : StandaloneValidHeaderSelfcoreMidQueryModels state)
    (zero : StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet)
    (reference : StandaloneValidHeaderFMMSharedCache Reference)
    (referenceValid : StandaloneValidHeaderFMMSharedCacheModels reference) :
    ∃ value updated, selfcoreSourceActualDepthQuery n depth state=some (value,updated) ∧
      value=selfcoreSourceLiteralDepthSizeSum n depth reference ∧
      StandaloneValidHeaderSelfcoreMidQueryModels updated ∧
      StandaloneValidHeaderSelfcoreIsZeroCacheModels updated.alphabet := by
  unfold selfcoreSourceActualDepthQuery selfcoreSourceLiteralDepthSizeSum
  refine selfcore_source_actual_sum_WHOLE_sequential_execution_models _ _ _ ?_ state valid zero
  intro row member current models boundary
  by_cases fat : 2≤row.getD (depth+1) 0
  · simp only [ite_eq_left fat]
    have facts := (selfcore_source_positive_compositions_ENTIRE_membership (depth+2) n
      (by omega) positive row).mp member
    have bounded := selfcore_source_positive_list_length_bound row facts.2.2
    have domain : 2≤n := by rw [facts.1,facts.2.1] at bounded; omega
    refine selfcore_source_actual_sum_WHOLE_sequential_execution_models [true,false] _ _ ?_ current models boundary
    intro flag _ current models boundary
    exact selfcore_source_actual_size_row_WHOLE_execution_count_models n depth domain row member fat flag
      current models boundary reference referenceValid
  · simp only [ite_eq_right fat]
    exact ⟨0,current,rfl,rfl,models,boundary⟩

/-- Whole count_labeled_selfcores port: FL memo, ascending k, positive ts,
fat terminal filter, entry/single and A.items, all using updated shared caches. -/
def selfcoreSourceActualWholeQuery {Other : Type} (n : Nat)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other) :
    Option (Int × StandaloneValidHeaderSelfcoreMidQueryState Other) :=
  (standaloneValidHeaderSelfcoreTableQuery "FL" n state.alphabet state.tables).bind
    (fun result => match result.1 with
      | Sum.inr (Sum.inr flat) =>
        (selfcoreSourceActualSumQuery (fun k state => selfcoreSourceActualDepthQuery n (k-1) state)
          (List.range' 1 (n-2)) ⟨result.2.1,result.2.2,state.contexts⟩).map
            (fun later => (flat+later.1,later.2))
      | _ => none)

theorem selfcore_source_actual_WHOLE_execution_count_models
    {Other Reference : Type} (n : Nat) (domain : 2≤n)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other)
    (valid : StandaloneValidHeaderSelfcoreMidQueryModels state)
    (zero : StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet)
    (reference : StandaloneValidHeaderFMMSharedCache Reference)
    (referenceValid : StandaloneValidHeaderFMMSharedCacheModels reference) :
    ∃ value updated, selfcoreSourceActualWholeQuery n state=some (value,updated) ∧
      value=selfcoreSourceLiteralSizeLoopCount n reference ∧
      StandaloneValidHeaderSelfcoreMidQueryModels updated ∧
      StandaloneValidHeaderSelfcoreIsZeroCacheModels updated.alphabet := by
  obtain ⟨payload,alphabet,tables,executed,counted,a,t⟩ :=
    standalone_valid_header_selfcore_five_kind_actual_memo_count_cache_models "FL" n
      (by simp) state.alphabet state.tables valid.1 valid.2.1
  have same : payload=Sum.inr (Sum.inr (flatMarkedWholeShapeNative n : Int)) := by
    simpa [StandaloneValidHeaderSelfcoreAlphabetValueModels] using counted
  have boundary := standalone_valid_header_selfcore_actual_table_query_preserves_Is_zero_boundary
    "FL" n state.alphabet state.tables zero payload alphabet tables executed
  let next : StandaloneValidHeaderSelfcoreMidQueryState Other := ⟨alphabet,tables,state.contexts⟩
  have nextValid : StandaloneValidHeaderSelfcoreMidQueryModels next := ⟨a,t,valid.2.2⟩
  obtain ⟨sub,updated,run,total,models,lastBoundary⟩ :=
    selfcore_source_actual_sum_WHOLE_sequential_execution_models (List.range' 1 (n-2))
      (fun k state => selfcoreSourceActualDepthQuery n (k-1) state)
      (fun k => selfcoreSourceLiteralDepthSizeSum n (k-1) reference)
      (fun k _ state valid zero => selfcore_source_actual_depth_WHOLE_execution_count_models
        n (k-1) (by omega) state valid zero reference referenceValid) next nextValid boundary
  refine ⟨(flatMarkedWholeShapeNative n : Int)+sub,updated,?_,?_,models,lastBoundary⟩
  · simp only [selfcoreSourceActualWholeQuery,executed,Option.bind_some,same]
    change (selfcoreSourceActualSumQuery _ _ next).map _=_
    rw [run]
    rfl
  · unfold selfcoreSourceLiteralSizeLoopCount
    rw [total]

theorem selfcore_original_WHOLE_ALL_orders_actual_SOURCE_execution_count_cache
    {V Other : Type} (vertices : FiniteListing V) {h m : V} (different : m≠h)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other)
    (valid : StandaloneValidHeaderSelfcoreMidQueryModels state)
    (zero : StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet) :
    ∃ value updated, selfcoreSourceActualWholeQuery vertices.elements.length state=some (value,updated) ∧
      value=(finiteCardinality ⟨selfcoreOriginalWholeGraphListing vertices h m⟩ : Int) ∧
      StandaloneValidHeaderSelfcoreMidQueryModels updated ∧
      StandaloneValidHeaderSelfcoreIsZeroCacheModels updated.alphabet := by
  have domain := selfcore_fat_seed_listing_length_at_least_two vertices h ⟨m,different⟩
  obtain ⟨value,updated,run,counted,models,boundary⟩ := selfcore_source_actual_WHOLE_execution_count_models
    vertices.elements.length domain state valid zero
      ([] : StandaloneValidHeaderFMMSharedCache Unit) standalone_valid_header_fmm_shared_cold_cache_models
  refine ⟨value,updated,run,?_,models,boundary⟩
  exact counted.trans (selfcore_original_WHOLE_ALL_orders_ENTIRE_literal_SOURCE_size_loops
    vertices different ([] : StandaloneValidHeaderFMMSharedCache Unit)
      standalone_valid_header_fmm_shared_cold_cache_models).symm


theorem selfcore_original_WHOLE_ALL_orders_actual_SOURCE_cold_execution_count
    {V Other : Type} (vertices : FiniteListing V) {h m : V} (different : m≠h) :
    ∃ value updated, selfcoreSourceActualWholeQuery vertices.elements.length
      (⟨[],[],⟨[],[],[]⟩⟩ : StandaloneValidHeaderSelfcoreMidQueryState Other)=some (value,updated) ∧
      value=(finiteCardinality ⟨selfcoreOriginalWholeGraphListing vertices h m⟩ : Int) ∧
      StandaloneValidHeaderSelfcoreMidQueryModels updated ∧
      StandaloneValidHeaderSelfcoreIsZeroCacheModels updated.alphabet :=
  selfcore_original_WHOLE_ALL_orders_actual_SOURCE_execution_count_cache vertices different _
    ⟨standalone_valid_header_selfcore_alphabet_empty_state_models,standalone_valid_header_fmm_sm3_memo_cold_models,
      standalone_valid_header_selfcore_context_empty_owned,standalone_valid_header_selfcore_context_empty_unique_ids,
      standalone_valid_header_selfcore_cold_context_caches_models⟩
    standalone_valid_header_selfcore_Is_zero_empty_alphabet_models


/-! FR395: literal selfcore family and full signed/inclusive public selector/native interfaces. -/

def OeisLabeledSelfcoreKey : String := "labeled_reducible_selfcores"
def OeisLabeledSelfcoreName : String :=
  "Number of strongly connected digraphs on n labeled nodes, reducible as a flow graph rooted at node 1 and also rooted at node 2, in which every single-entry strongly connected region of the decomposition at node 1 avoiding node 2 is a single node."
def OeisLabeledSelfcoreOffset : Nat := 2

/-- Literal manuscript selfcore family: both fixed roots valid, and every
proper single-entry hierarchy region avoiding the second root is a singleton. -/
def OeisLabeledSelfcoreFamily (V : Type) (h m : V) :=
  {relation : V → V → Prop // Loopless relation ∧ Strong relation ∧
    OeisUniqueCycleHeaders relation h ∧ OeisUniqueCycleHeaders relation m ∧
    ∀ T b, HierarchyDescent relation (fun _ => True) h T b →
      ¬T h → ¬T m → ∃ q,T=fun r => r=q}

noncomputable def oeisLabeledSelfcoreFamilyListing {V : Type}
    (vertices : FiniteListing V) (h m : V) : FiniteListing (OeisLabeledSelfcoreFamily V h m) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _

theorem selfcore_original_WHOLE_shape_iff_literal_regions {V : Type}
    (vertices : FiniteListing V) (h m : V) (graph : StrongRootedGraph V h) :
    CoreSelfcoreShape (selfcoreOriginalTwoMarkGraphState vertices h m graph) ↔
      ∀T b, HierarchyDescent graph.val (fun _ => True) h T b →
        ¬T h → ¬T m → ∃q,T=fun r => r=q := by
  constructor
  · intro shape T b descent proper avoiding
    apply shape T b descent proper
    intro q member marked
    change q=h ∨ q=m at marked
    rcases marked with same | same
    · exact proper (same ▸ member)
    · exact avoiding (same ▸ member)
  · intro shape T b descent proper clean
    apply shape T b descent proper
    intro member
    exact clean m member (Or.inr rfl)

def extractOeisLabeledSelfcore {V : Type} (vertices : FiniteListing V) (h m : V)
    (graph : SelfcoreOriginalWholeGraphs vertices h m) : OeisLabeledSelfcoreFamily V h m :=
  ⟨graph.val.val,graph.val.property.2.1,graph.val.property.1,
    (oeis_unique_cycle_headers_hu_iff (graph.val.property.1 h)).mpr (collapse_hu graph.val.property.2.2),
    (oeis_unique_cycle_headers_hu_iff (graph.val.property.1 m)).mpr (collapse_hu graph.property.1),
    (selfcore_original_WHOLE_shape_iff_literal_regions vertices h m graph.val).mp graph.property.2⟩

noncomputable def compileOeisLabeledSelfcore {V : Type} (vertices : FiniteListing V) (h m : V)
    (graph : OeisLabeledSelfcoreFamily V h m) : SelfcoreOriginalWholeGraphs vertices h m := by
  let rooted : StrongRootedGraph V h := ⟨graph.val,graph.property.2.1,graph.property.1,
    (finite_collapse_iff_hu vertices.elements vertices.complete (graph.property.2.1 h)).mpr
      ((oeis_unique_cycle_headers_hu_iff (graph.property.2.1 h)).mp graph.property.2.2.1)⟩
  refine ⟨rooted,?_,?_⟩
  · exact (finite_collapse_iff_hu vertices.elements vertices.complete (graph.property.2.1 m)).mpr
      ((oeis_unique_cycle_headers_hu_iff (graph.property.2.1 m)).mp graph.property.2.2.2.1)
  · exact (selfcore_original_WHOLE_shape_iff_literal_regions vertices h m rooted).mpr graph.property.2.2.2.2

noncomputable def selfcoreOriginalLiteralFamilyLabels {V : Type}
    (vertices : FiniteListing V) (h m : V) :
    LabelIso (SelfcoreOriginalWholeGraphs vertices h m) (OeisLabeledSelfcoreFamily V h m) where
  forward := extractOeisLabeledSelfcore vertices h m
  backward := compileOeisLabeledSelfcore vertices h m
  left_inverse := by intro graph; apply Subtype.ext; apply Subtype.ext; rfl
  right_inverse := by intro graph; apply Subtype.ext; rfl

theorem selfcore_original_WHOLE_literal_family_count {V : Type}
    (vertices : FiniteListing V) (h m : V) :
    finiteCardinality ⟨selfcoreOriginalWholeGraphListing vertices h m⟩=
      finiteCardinality ⟨oeisLabeledSelfcoreFamilyListing vertices h m⟩ :=
  cardinality_bijection _ _ (extractOeisLabeledSelfcore vertices h m)
    (compileOeisLabeledSelfcore vertices h m)
    (selfcoreOriginalLiteralFamilyLabels vertices h m).left_inverse
    (selfcoreOriginalLiteralFamilyLabels vertices h m).right_inverse

noncomputable def OeisLabeledSelfcoreNumber (n : Nat) : Nat :=
  if domain : 2≤n then
    finiteCardinality ⟨oeisLabeledSelfcoreFamilyListing (finListing n)
      (⟨0,by omega⟩ : Fin n) (⟨1,by omega⟩ : Fin n)⟩
  else 0

def selfcoreSourceActualInitialState {Other : Type} : StandaloneValidHeaderSelfcoreMidQueryState Other :=
  ⟨[],[],⟨[],[],[]⟩⟩

theorem selfcore_source_actual_initial_state_models {Other : Type} :
    StandaloneValidHeaderSelfcoreMidQueryModels (selfcoreSourceActualInitialState (Other:=Other)) ∧
    StandaloneValidHeaderSelfcoreIsZeroCacheModels (selfcoreSourceActualInitialState (Other:=Other)).alphabet :=
  ⟨⟨standalone_valid_header_selfcore_alphabet_empty_state_models,standalone_valid_header_fmm_sm3_memo_cold_models,
    standalone_valid_header_selfcore_context_empty_owned,standalone_valid_header_selfcore_context_empty_unique_ids,
    standalone_valid_header_selfcore_cold_context_caches_models⟩,
    standalone_valid_header_selfcore_Is_zero_empty_alphabet_models⟩

theorem selfcore_source_actual_CANONICAL_ALL_orders_execution_count_models
    {Other : Type} (n : Nat) (domain : 2≤n)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other)
    (valid : StandaloneValidHeaderSelfcoreMidQueryModels state)
    (zero : StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet) :
    ∃ value updated, selfcoreSourceActualWholeQuery n state=some (value,updated) ∧
      value=(OeisLabeledSelfcoreNumber n : Int) ∧
      StandaloneValidHeaderSelfcoreMidQueryModels updated ∧
      StandaloneValidHeaderSelfcoreIsZeroCacheModels updated.alphabet := by
  let h : Fin n := ⟨0,by omega⟩
  let m : Fin n := ⟨1,by omega⟩
  have different : m≠h := by intro same; have := congrArg Fin.val same; dsimp [h,m] at this; omega
  have result := selfcore_original_WHOLE_ALL_orders_actual_SOURCE_execution_count_cache
    (finListing n) different state valid zero
  rw [fin_listing_length,selfcore_original_WHOLE_literal_family_count] at result
  simpa only [OeisLabeledSelfcoreNumber,dite_eq_left domain] using result

theorem selfcore_original_WHOLE_literal_family_ALL_physical_labels_count {V : Type}
    (vertices : FiniteListing V) {h m : V} (different : m≠h) :
    (finiteCardinality ⟨oeisLabeledSelfcoreFamilyListing vertices h m⟩ : Int)=
      (OeisLabeledSelfcoreNumber vertices.elements.length : Int) := by
  let state := selfcoreSourceActualInitialState (Other:=Unit)
  obtain ⟨first,firstState,firstRun,firstCount,_,_⟩ :=
    selfcore_original_WHOLE_ALL_orders_actual_SOURCE_execution_count_cache vertices different state
      selfcore_source_actual_initial_state_models.1 selfcore_source_actual_initial_state_models.2
  have domain := selfcore_fat_seed_listing_length_at_least_two vertices h ⟨m,different⟩
  obtain ⟨second,secondState,secondRun,secondCount,_,_⟩ :=
    selfcore_source_actual_CANONICAL_ALL_orders_execution_count_models vertices.elements.length domain state
      selfcore_source_actual_initial_state_models.1 selfcore_source_actual_initial_state_models.2
  have same := congrArg Prod.fst (Option.some.inj (firstRun.symm.trans secondRun))
  rw [selfcore_original_WHOLE_literal_family_count] at firstCount
  exact firstCount.symm.trans (same.trans secondCount)

/-- Inclusive tuple evaluation keeps the actual caches from the preceding term. -/
def selfcoreSourceActualCountRequests {Other : Type} :
    List Nat → StandaloneValidHeaderSelfcoreMidQueryState Other →
    Option (List Int × StandaloneValidHeaderSelfcoreMidQueryState Other)
  | [],state => some ([],state)
  | n::rest,state => (selfcoreSourceActualWholeQuery n state).bind (fun first =>
      (selfcoreSourceActualCountRequests rest first.2).map (fun later => (first.1::later.1,later.2)))

theorem selfcore_source_actual_ALL_count_requests_models
    {Other : Type} (orders : List Nat) (domain : ∀n,n∈orders → 2≤n)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other)
    (valid : StandaloneValidHeaderSelfcoreMidQueryModels state)
    (zero : StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet) :
    ∃ values updated, selfcoreSourceActualCountRequests orders state=some (values,updated) ∧
      values=orders.map (fun n => (OeisLabeledSelfcoreNumber n : Int)) ∧
      StandaloneValidHeaderSelfcoreMidQueryModels updated ∧
      StandaloneValidHeaderSelfcoreIsZeroCacheModels updated.alphabet := by
  induction orders generalizing state with
  | nil => exact ⟨[],state,rfl,rfl,valid,zero⟩
  | cons n rest ih =>
    obtain ⟨first,next,run,counted,models,boundary⟩ :=
      selfcore_source_actual_CANONICAL_ALL_orders_execution_count_models n (domain n (by simp)) state valid zero
    obtain ⟨later,updated,executed,total,lastModels,lastBoundary⟩ :=
      ih (fun n member => domain n (List.mem_cons_of_mem _ member)) next models boundary
    refine ⟨first::later,updated,?_,?_,lastModels,lastBoundary⟩
    · simp only [selfcoreSourceActualCountRequests,run,Option.bind_some,executed,Option.map_some]
    · rw [List.map_cons,counted,total]

def selfcoreSourceActualIntegerSequence {Other : Type} (nmax : Int)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other) :
    Option (List Int × StandaloneValidHeaderSelfcoreMidQueryState Other) :=
  if nmax<2 then some ([],state)
  else selfcoreSourceActualCountRequests (List.range' 2 (nmax.toNat-1)) state

theorem selfcore_source_actual_integer_ENTIRE_inclusive_range (nmax : Int) (n : Nat) :
    n∈List.range' 2 (nmax.toNat-1) ↔ 2≤n ∧ (n : Int)≤nmax := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i,inside,same⟩
    omega
  · intro bounds
    exact ⟨n-2,by omega,by omega⟩

theorem selfcore_source_actual_integer_ENTIRE_sequence_count_models
    {Other : Type} (nmax : Int) (state : StandaloneValidHeaderSelfcoreMidQueryState Other)
    (valid : StandaloneValidHeaderSelfcoreMidQueryModels state)
    (zero : StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet) :
    ∃ values updated, selfcoreSourceActualIntegerSequence nmax state=some (values,updated) ∧
      values=(List.range' 2 (nmax.toNat-1)).map (fun n => (OeisLabeledSelfcoreNumber n : Int)) ∧
      StandaloneValidHeaderSelfcoreMidQueryModels updated ∧
      StandaloneValidHeaderSelfcoreIsZeroCacheModels updated.alphabet := by
  by_cases small : nmax<2
  · rw [selfcoreSourceActualIntegerSequence,ite_eq_left small]
    have empty : nmax.toNat-1=0 := by omega
    rw [empty,List.range'_zero,List.map_nil]
    exact ⟨[],state,rfl,rfl,valid,zero⟩
  · rw [selfcoreSourceActualIntegerSequence,ite_eq_right small]
    apply selfcore_source_actual_ALL_count_requests_models _ ?_ state valid zero
    intro n member
    exact ((selfcore_source_actual_integer_ENTIRE_inclusive_range nmax n).mp member).1

/-- Count function's literal ValueError(n) branch below two. -/
def selfcoreSourceActualSignedCountQuery {Other : Type} (n : Int)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other) :
    Option (Except Int (Int × StandaloneValidHeaderSelfcoreMidQueryState Other)) :=
  if n<2 then some (.error n) else (selfcoreSourceActualWholeQuery n.toNat state).map Except.ok

theorem selfcore_source_actual_signed_count_invalid {Other : Type} (n : Int) (invalid : n<2)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other) :
    selfcoreSourceActualSignedCountQuery n state=some (.error n) := by
  rw [selfcoreSourceActualSignedCountQuery,ite_eq_left invalid]

theorem selfcore_source_actual_signed_count_valid {Other : Type} (n : Int) (domain : 2≤n)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other)
    (valid : StandaloneValidHeaderSelfcoreMidQueryModels state)
    (zero : StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet) :
    ∃ value updated, selfcoreSourceActualSignedCountQuery n state=some (.ok (value,updated)) ∧
      value=(OeisLabeledSelfcoreNumber n.toNat : Int) ∧
      StandaloneValidHeaderSelfcoreMidQueryModels updated ∧
      StandaloneValidHeaderSelfcoreIsZeroCacheModels updated.alphabet := by
  obtain ⟨value,updated,run,counted,models,boundary⟩ :=
    selfcore_source_actual_CANONICAL_ALL_orders_execution_count_models n.toNat (by omega) state valid zero
  refine ⟨value,updated,?_,counted,models,boundary⟩
  rw [selfcoreSourceActualSignedCountQuery,ite_eq_right (by omega),run]
  rfl

def selfcoreSourceActualSelectorSlice {Other : Type} (key : String) (nmax : Int)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other) :
    Option (Except String (List Int × StandaloneValidHeaderSelfcoreMidQueryState Other)) :=
  match standaloneValidHeaderSourceOffsets.lookup key with
  | none => some (.error ("unknown valid-header sequence: "++key))
  | some _ => if key="labeled_reducible_selfcores" then
      (selfcoreSourceActualIntegerSequence nmax state).map Except.ok else none

theorem selfcore_source_actual_literal_selector {Other : Type} (nmax : Int)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other) :
    selfcoreSourceActualSelectorSlice "labeled_reducible_selfcores" nmax state=
      (selfcoreSourceActualIntegerSequence nmax state).map Except.ok := by
  rw [selfcoreSourceActualSelectorSlice,standaloneValidHeaderSourceOffsets]
  rfl

theorem selfcore_source_actual_selector_BELOW_offset {Other : Type} (nmax : Int)
    (below : nmax<2) (state : StandaloneValidHeaderSelfcoreMidQueryState Other) :
    selfcoreSourceActualSelectorSlice "labeled_reducible_selfcores" nmax state=some (.ok ([],state)) := by
  rw [selfcore_source_actual_literal_selector,selfcoreSourceActualIntegerSequence,ite_eq_left below]
  rfl

theorem selfcore_source_actual_selector_known_other_slice {Other : Type} (key : String) (offset : Nat)
    (known : standaloneValidHeaderSourceOffsets.lookup key=some offset)
    (other : key≠"labeled_reducible_selfcores") (nmax : Int)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other) :
    selfcoreSourceActualSelectorSlice key nmax state=none := by
  rw [selfcoreSourceActualSelectorSlice,known,ite_eq_right other]

theorem selfcore_source_actual_unknown_selector {Other : Type} (key : String)
    (unknown : standaloneValidHeaderSourceOffsets.lookup key=none) (nmax : Int)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other) :
    selfcoreSourceActualSelectorSlice key nmax state=some (.error ("unknown valid-header sequence: "++key)) := by
  rw [selfcoreSourceActualSelectorSlice,unknown]

theorem selfcore_source_actual_ENTIRE_literal_selector_count_models
    {Other : Type} (nmax : Int) (state : StandaloneValidHeaderSelfcoreMidQueryState Other)
    (valid : StandaloneValidHeaderSelfcoreMidQueryModels state)
    (zero : StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet) :
    ∃ values updated, selfcoreSourceActualSelectorSlice "labeled_reducible_selfcores" nmax state=
      some (.ok (values,updated)) ∧
      values=(List.range' 2 (nmax.toNat-1)).map (fun n => (OeisLabeledSelfcoreNumber n : Int)) ∧
      StandaloneValidHeaderSelfcoreMidQueryModels updated ∧
      StandaloneValidHeaderSelfcoreIsZeroCacheModels updated.alphabet := by
  obtain ⟨values,updated,run,counted,models,boundary⟩ :=
    selfcore_source_actual_integer_ENTIRE_sequence_count_models nmax state valid zero
  refine ⟨values,updated,?_,counted,models,boundary⟩
  rw [selfcore_source_actual_literal_selector,run]
  rfl

def OeisLabeledSelfcoreNative (n : Nat) : Int :=
  ((selfcoreSourceActualWholeQuery n (selfcoreSourceActualInitialState (Other:=Unit))).map Prod.fst).getD 0

def OeisLabeledSelfcoreNativeTable (nmax : Int) : List Int :=
  ((selfcoreSourceActualIntegerSequence nmax (selfcoreSourceActualInitialState (Other:=Unit))).map Prod.fst).getD []

theorem selfcore_source_actual_ALL_orders_native_export (n : Nat) (domain : 2≤n) :
    OeisLabeledSelfcoreNative n=(OeisLabeledSelfcoreNumber n : Int) := by
  obtain ⟨value,updated,run,counted,models,boundary⟩ :=
    selfcore_source_actual_CANONICAL_ALL_orders_execution_count_models n domain _
      selfcore_source_actual_initial_state_models.1 selfcore_source_actual_initial_state_models.2
  rw [OeisLabeledSelfcoreNative,run]
  exact counted

theorem selfcore_source_actual_ENTIRE_native_table (nmax : Int) :
    OeisLabeledSelfcoreNativeTable nmax=(List.range' 2 (nmax.toNat-1)).map
      (fun n => (OeisLabeledSelfcoreNumber n : Int)) := by
  obtain ⟨values,updated,run,counted,models,boundary⟩ :=
    selfcore_source_actual_integer_ENTIRE_sequence_count_models nmax _
      selfcore_source_actual_initial_state_models.1 selfcore_source_actual_initial_state_models.2
  rw [OeisLabeledSelfcoreNativeTable,run]
  exact counted

theorem selfcore_source_actual_ENTIRE_native_table_length (nmax : Int) :
    (OeisLabeledSelfcoreNativeTable nmax).length=nmax.toNat-1 := by
  rw [selfcore_source_actual_ENTIRE_native_table,List.length_map,List.length_range']

theorem selfcore_source_actual_ENTIRE_native_table_getter (nmax : Int) (i : Nat)
    (within : i<nmax.toNat-1) :
    (OeisLabeledSelfcoreNativeTable nmax).getD i 0=(OeisLabeledSelfcoreNumber (i+2) : Int) := by
  rw [selfcore_source_actual_ENTIRE_native_table,
    ←List.getElem_eq_getD (h:=by simp only [List.length_map,List.length_range'];exact within),
    List.getElem_map,List.getElem_range']
  simp only [Nat.one_mul,Nat.add_comm 2]

theorem selfcore_source_actual_ENTIRE_native_table_default (nmax : Int) (i : Nat)
    (outside : nmax.toNat-1≤i) :
    (OeisLabeledSelfcoreNativeTable nmax).getD i 0=0 := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none
    (by rw [selfcore_source_actual_ENTIRE_native_table_length];exact outside)]
  rfl

theorem selfcore_source_actual_ALL_orders_native_literal_graph_export {V : Type}
    (vertices : FiniteListing V) {h m : V} (different : m≠h) :
    OeisLabeledSelfcoreNative vertices.elements.length=
      (finiteCardinality ⟨oeisLabeledSelfcoreFamilyListing vertices h m⟩ : Int) := by
  rw [selfcore_source_actual_ALL_orders_native_export _
    (selfcore_fat_seed_listing_length_at_least_two vertices h ⟨m,different⟩)]
  exact (selfcore_original_WHOLE_literal_family_ALL_physical_labels_count vertices different).symm

inductive ValidHeaderCompleteSelectorKey where
  | electionSome | electionEvery | strongSome | strongNo | strongTwo | selfcore

def validHeaderCompleteSelectorOffset : ValidHeaderCompleteSelectorKey → Nat
  | .strongTwo | .selfcore => 2
  | _ => 1

noncomputable def validHeaderCompleteSelectorNumber : ValidHeaderCompleteSelectorKey → Nat → Nat
  | .electionSome => OeisLabeledElectionNumber .some
  | .electionEvery => OeisLabeledElectionNumber .every
  | .strongSome => OeisStrongSomeHeaderNumber
  | .strongNo => OeisStrongNoHeaderNumber
  | .strongTwo => OeisStrongTwoHeadersNumber
  | .selfcore => OeisLabeledSelfcoreNumber

def validHeaderCompleteSelectorDictionary : List (String × ValidHeaderCompleteSelectorKey) :=
  [("labeled_reducible_digraphs_some",.electionSome),
   ("labeled_reducible_digraphs_every",.electionEvery),
   ("labeled_strong_some_valid_header",.strongSome),
   ("labeled_strong_no_valid_header",.strongNo),
   ("labeled_strong_two_valid_headers",.strongTwo),
   ("labeled_reducible_selfcores",.selfcore)]

theorem valid_header_complete_selector_literal_offsets :
    validHeaderCompleteSelectorDictionary.map (fun item => (item.1,validHeaderCompleteSelectorOffset item.2)) =
      standaloneValidHeaderSourceOffsets := rfl

structure ValidHeaderCompleteSelectorState (Other : Type) where
  elections : StandaloneValidHeaderElectionCountCaches
  strong : StandaloneValidHeaderNoStrongCaches
  selfcore : StandaloneValidHeaderSelfcoreMidQueryState Other

def ValidHeaderCompleteSelectorModels {Other : Type} (state : ValidHeaderCompleteSelectorState Other) : Prop :=
  StandaloneValidHeaderElectionCountCachesModels state.elections ∧
  StandaloneValidHeaderNoStrongModels state.strong ∧
  StandaloneValidHeaderSelfcoreMidQueryModels state.selfcore ∧
  StandaloneValidHeaderSelfcoreIsZeroCacheModels state.selfcore.alphabet

/-- SOME and TWO carry the same live strong caches used by NO. -/
def validHeaderCompleteSelectorQuery {Other : Type} (key : ValidHeaderCompleteSelectorKey) (nmax : Int)
    (state : ValidHeaderCompleteSelectorState Other) : Option (List Int × ValidHeaderCompleteSelectorState Other) :=
  match key with
  | .electionSome =>
    let result := oeisLabeledElectionIntegerSequence .some nmax state.elections
    some (result.1,{state with elections := result.2})
  | .electionEvery =>
    let result := oeisLabeledElectionIntegerSequence .every nmax state.elections
    some (result.1,{state with elections := result.2})
  | .strongSome =>
    let result := oeisStrongSomeHeaderIntegerSequence nmax state.strong.2
    some (result.1,{state with strong := (state.strong.1,result.2)})
  | .strongNo =>
    let result := oeisStrongNoHeaderIntegerSequence nmax state.strong
    some (result.1,{state with strong := result.2})
  | .strongTwo =>
    let result := oeisStrongTwoHeadersIntegerSequence nmax state.strong.2
    some (result.1,{state with strong := (state.strong.1,result.2)})
  | .selfcore => (selfcoreSourceActualIntegerSequence nmax state.selfcore).map
      (fun result => (result.1,{state with selfcore := result.2}))

theorem valid_header_complete_selector_ALL_six_execution_models {Other : Type}
    (key : ValidHeaderCompleteSelectorKey) (nmax : Int) (state : ValidHeaderCompleteSelectorState Other)
    (models : ValidHeaderCompleteSelectorModels state) :
    ∃ values updated, validHeaderCompleteSelectorQuery key nmax state=some (values,updated) ∧
      values=(List.range' (validHeaderCompleteSelectorOffset key)
        (nmax.toNat+1-validHeaderCompleteSelectorOffset key)).map
          (fun n => (validHeaderCompleteSelectorNumber key n : Int)) ∧
      ValidHeaderCompleteSelectorModels updated := by
  rcases models with ⟨elections,strong,selfcore,zero⟩
  have one : nmax.toNat+1-1=nmax.toNat := by omega
  have two : nmax.toNat+1-2=nmax.toNat-1 := by omega
  cases key with
  | electionSome =>
    have result := oeis_labeled_election_integer_sequence_models .some nmax state.elections elections
    refine ⟨_,_,rfl,?_,result.2,strong,selfcore,zero⟩
    simpa only [validHeaderCompleteSelectorOffset,validHeaderCompleteSelectorNumber,one] using result.1
  | electionEvery =>
    have result := oeis_labeled_election_integer_sequence_models .every nmax state.elections elections
    refine ⟨_,_,rfl,?_,result.2,strong,selfcore,zero⟩
    simpa only [validHeaderCompleteSelectorOffset,validHeaderCompleteSelectorNumber,one] using result.1
  | strongSome =>
    have result := oeis_strong_some_integer_sequence_models nmax state.strong.2 strong.2
    refine ⟨_,_,rfl,?_,elections,⟨strong.1,result.2⟩,selfcore,zero⟩
    simpa only [validHeaderCompleteSelectorOffset,validHeaderCompleteSelectorNumber,one] using result.1
  | strongNo =>
    have result := oeis_strong_no_integer_sequence_models nmax state.strong strong
    refine ⟨_,_,rfl,?_,elections,result.2,selfcore,zero⟩
    simpa only [validHeaderCompleteSelectorOffset,validHeaderCompleteSelectorNumber,one] using result.1
  | strongTwo =>
    have result := oeis_strong_two_integer_sequence_models nmax state.strong.2 strong.2
    refine ⟨_,_,rfl,?_,elections,⟨strong.1,result.2⟩,selfcore,zero⟩
    simpa only [validHeaderCompleteSelectorOffset,validHeaderCompleteSelectorNumber,two] using result.1
  | selfcore =>
    obtain ⟨values,updated,run,counted,valid,boundary⟩ :=
      selfcore_source_actual_integer_ENTIRE_sequence_count_models nmax state.selfcore selfcore zero
    refine ⟨values,{state with selfcore := updated},?_,?_,elections,strong,valid,boundary⟩
    · rw [validHeaderCompleteSelectorQuery,run]; rfl
    · simpa only [validHeaderCompleteSelectorOffset,validHeaderCompleteSelectorNumber,two] using counted

def validHeaderCompleteSelector {Other : Type} (name : String) (nmax : Int)
    (state : ValidHeaderCompleteSelectorState Other) :
    Option (Except String (List Int × ValidHeaderCompleteSelectorState Other)) :=
  match validHeaderCompleteSelectorDictionary.lookup name with
  | none => some (.error ("unknown valid-header sequence: "++name))
  | some key => (validHeaderCompleteSelectorQuery key nmax state).map Except.ok

theorem valid_header_complete_selector_dictionary_lookup (name : String) :
    standaloneValidHeaderSourceOffsets.lookup name =
      (validHeaderCompleteSelectorDictionary.lookup name).map validHeaderCompleteSelectorOffset := by
  have transport (items : List (String × ValidHeaderCompleteSelectorKey)) :
      (items.map (fun item => (item.1,validHeaderCompleteSelectorOffset item.2))).lookup name =
        (items.lookup name).map validHeaderCompleteSelectorOffset := by
    induction items with
    | nil => rfl
    | cons item rest ih =>
      change (match name == item.1 with
        | true => some (validHeaderCompleteSelectorOffset item.2)
        | false => (rest.map (fun item => (item.1,validHeaderCompleteSelectorOffset item.2))).lookup name) =
        (match name == item.1 with
        | true => some item.2
        | false => rest.lookup name).map validHeaderCompleteSelectorOffset
      cases name == item.1 with
      | false => exact ih
      | true => rfl
  rw [←valid_header_complete_selector_literal_offsets]
  exact transport _

theorem valid_header_complete_selector_ALL_literal_dictionary_execution {Other : Type}
    (name : String) (key : ValidHeaderCompleteSelectorKey)
    (known : validHeaderCompleteSelectorDictionary.lookup name=some key) (nmax : Int)
    (state : ValidHeaderCompleteSelectorState Other) (models : ValidHeaderCompleteSelectorModels state) :
    ∃ values updated, validHeaderCompleteSelector name nmax state=some (.ok (values,updated)) ∧
      values=(List.range' (validHeaderCompleteSelectorOffset key)
        (nmax.toNat+1-validHeaderCompleteSelectorOffset key)).map
          (fun n => (validHeaderCompleteSelectorNumber key n : Int)) ∧
      ValidHeaderCompleteSelectorModels updated := by
  obtain ⟨values,updated,run,counted,valid⟩ :=
    valid_header_complete_selector_ALL_six_execution_models key nmax state models
  refine ⟨values,updated,?_,counted,valid⟩
  simp only [validHeaderCompleteSelector,known,run,Option.map_some]

theorem valid_header_complete_selector_NO_missing_known_slice {Other : Type}
    (name : String) (offset : Nat) (known : standaloneValidHeaderSourceOffsets.lookup name=some offset)
    (nmax : Int) (state : ValidHeaderCompleteSelectorState Other)
    (models : ValidHeaderCompleteSelectorModels state) :
    ∃ key values updated, validHeaderCompleteSelectorDictionary.lookup name=some key ∧
      validHeaderCompleteSelectorOffset key=offset ∧
      validHeaderCompleteSelector name nmax state=some (.ok (values,updated)) ∧
      values=(List.range' offset (nmax.toNat+1-offset)).map
        (fun n => (validHeaderCompleteSelectorNumber key n : Int)) ∧
      ValidHeaderCompleteSelectorModels updated := by
  rw [valid_header_complete_selector_dictionary_lookup] at known
  cases found : validHeaderCompleteSelectorDictionary.lookup name with
  | none => simp only [found,Option.map_none] at known; cases known
  | some key =>
    have same : validHeaderCompleteSelectorOffset key=offset := by
      simpa only [found,Option.map_some,Option.some.injEq] using known
    obtain ⟨values,updated,run,counted,valid⟩ :=
      valid_header_complete_selector_ALL_literal_dictionary_execution name key found nmax state models
    exact ⟨key,values,updated,rfl,same,run,same ▸ counted,valid⟩

theorem valid_header_complete_selector_unknown_payload {Other : Type} (name : String)
    (unknown : standaloneValidHeaderSourceOffsets.lookup name=none) (nmax : Int)
    (state : ValidHeaderCompleteSelectorState Other) :
    validHeaderCompleteSelector name nmax state=some (.error ("unknown valid-header sequence: "++name)) := by
  rw [valid_header_complete_selector_dictionary_lookup] at unknown
  cases found : validHeaderCompleteSelectorDictionary.lookup name with
  | none => rw [validHeaderCompleteSelector,found]
  | some key => simp only [found,Option.map_some] at unknown; cases unknown

theorem valid_header_complete_selector_BELOW_offset_unchanged {Other : Type}
    (key : ValidHeaderCompleteSelectorKey) (nmax : Int)
    (below : nmax < (validHeaderCompleteSelectorOffset key : Int))
    (state : ValidHeaderCompleteSelectorState Other) :
    validHeaderCompleteSelectorQuery key nmax state=some ([],state) := by
  cases key with
  | electionSome =>
    change nmax < (1 : Int) at below
    simp only [validHeaderCompleteSelectorQuery,oeisLabeledElectionIntegerSequence,ite_eq_left below,Option.map_some]
  | electionEvery =>
    change nmax < (1 : Int) at below
    simp only [validHeaderCompleteSelectorQuery,oeisLabeledElectionIntegerSequence,ite_eq_left below,Option.map_some]
  | strongSome =>
    change nmax < (1 : Int) at below
    simp only [validHeaderCompleteSelectorQuery,oeisStrongSomeHeaderIntegerSequence,ite_eq_left below,Option.map_some]
  | strongNo =>
    change nmax < (1 : Int) at below
    simp only [validHeaderCompleteSelectorQuery,oeisStrongNoHeaderIntegerSequence,ite_eq_left below,Option.map_some]
  | strongTwo =>
    change nmax < (2 : Int) at below
    simp only [validHeaderCompleteSelectorQuery,oeisStrongTwoHeadersIntegerSequence,ite_eq_left below,Option.map_some]
  | selfcore =>
    change nmax < (2 : Int) at below
    simp only [validHeaderCompleteSelectorQuery,selfcoreSourceActualIntegerSequence,ite_eq_left below,Option.map_some]

def validHeaderCompleteSelectorRequests {Other : Type} :
    List (ValidHeaderCompleteSelectorKey × Int) → ValidHeaderCompleteSelectorState Other →
    Option (List (List Int) × ValidHeaderCompleteSelectorState Other)
  | [],state => some ([],state)
  | request::rest,state => (validHeaderCompleteSelectorQuery request.1 request.2 state).bind
      (fun first => (validHeaderCompleteSelectorRequests rest first.2).map
        (fun later => (first.1::later.1,later.2)))

theorem valid_header_complete_selector_ENTIRE_mixed_history_models {Other : Type}
    (requests : List (ValidHeaderCompleteSelectorKey × Int))
    (state : ValidHeaderCompleteSelectorState Other) (models : ValidHeaderCompleteSelectorModels state) :
    ∃ values updated, validHeaderCompleteSelectorRequests requests state=some (values,updated) ∧
      values=requests.map (fun request =>
        (List.range' (validHeaderCompleteSelectorOffset request.1)
          (request.2.toNat+1-validHeaderCompleteSelectorOffset request.1)).map
            (fun n => (validHeaderCompleteSelectorNumber request.1 n : Int))) ∧
      ValidHeaderCompleteSelectorModels updated := by
  induction requests generalizing state with
  | nil => exact ⟨[],state,rfl,rfl,models⟩
  | cons request rest ih =>
    obtain ⟨first,next,run,counted,valid⟩ :=
      valid_header_complete_selector_ALL_six_execution_models request.1 request.2 state models
    obtain ⟨later,updated,executed,total,lastModels⟩ := ih next valid
    refine ⟨first::later,updated,?_,?_,lastModels⟩
    · simp only [validHeaderCompleteSelectorRequests,run,Option.bind_some,executed,Option.map_some]
    · rw [List.map_cons,counted,total]

def validHeaderCompleteSelectorInitial {Other : Type} : ValidHeaderCompleteSelectorState Other :=
  ⟨standaloneValidHeaderElectionCountInitial,(([],[],[]),([],[],[],[],[],[],[],[])),
    selfcoreSourceActualInitialState⟩

theorem valid_header_complete_selector_initial_models {Other : Type} :
    ValidHeaderCompleteSelectorModels (validHeaderCompleteSelectorInitial (Other:=Other)) :=
  ⟨standalone_valid_header_election_count_initial_models,standalone_valid_header_no_strong_empty_models,
    selfcore_source_actual_initial_state_models.1,selfcore_source_actual_initial_state_models.2⟩


theorem valid_header_complete_selector_integer_ENTIRE_inclusive_range
    (key : ValidHeaderCompleteSelectorKey) (nmax : Int) (n : Nat) :
    n∈List.range' (validHeaderCompleteSelectorOffset key)
      (nmax.toNat+1-validHeaderCompleteSelectorOffset key) ↔
        validHeaderCompleteSelectorOffset key≤n ∧ (n : Int)≤nmax := by
  have positive : 1≤validHeaderCompleteSelectorOffset key := by cases key <;> decide
  rw [List.mem_range']
  constructor
  · rintro ⟨i,inside,same⟩; omega
  · intro bounds
    exact ⟨n-validHeaderCompleteSelectorOffset key,by omega,by omega⟩

def validHeaderCompleteSelectorNativeTable (key : ValidHeaderCompleteSelectorKey) (nmax : Int) : List Int :=
  ((validHeaderCompleteSelectorQuery key nmax (validHeaderCompleteSelectorInitial (Other:=Unit))).map Prod.fst).getD []

theorem valid_header_complete_selector_ALL_six_native_tables
    (key : ValidHeaderCompleteSelectorKey) (nmax : Int) :
    validHeaderCompleteSelectorNativeTable key nmax=
      (List.range' (validHeaderCompleteSelectorOffset key)
        (nmax.toNat+1-validHeaderCompleteSelectorOffset key)).map
          (fun n => (validHeaderCompleteSelectorNumber key n : Int)) := by
  obtain ⟨values,updated,run,counted,valid⟩ :=
    valid_header_complete_selector_ALL_six_execution_models key nmax _
      valid_header_complete_selector_initial_models
  rw [validHeaderCompleteSelectorNativeTable,run]
  exact counted

theorem valid_header_complete_selector_ALL_six_native_getters
    (key : ValidHeaderCompleteSelectorKey) (nmax : Int) (i : Nat)
    (within : i<nmax.toNat+1-validHeaderCompleteSelectorOffset key) :
    (validHeaderCompleteSelectorNativeTable key nmax).getD i 0=
      (validHeaderCompleteSelectorNumber key (i+validHeaderCompleteSelectorOffset key) : Int) := by
  rw [valid_header_complete_selector_ALL_six_native_tables,
    ←List.getElem_eq_getD (h:=by simp only [List.length_map,List.length_range'];exact within),
    List.getElem_map,List.getElem_range']
  simp only [Nat.one_mul,Nat.add_comm]

theorem valid_header_complete_selector_ALL_six_native_defaults
    (key : ValidHeaderCompleteSelectorKey) (nmax : Int) (i : Nat)
    (outside : nmax.toNat+1-validHeaderCompleteSelectorOffset key≤i) :
    (validHeaderCompleteSelectorNativeTable key nmax).getD i 0=0 := by
  rw [valid_header_complete_selector_ALL_six_native_tables,List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by simp only [List.length_map,List.length_range'];exact outside)]
  rfl


section OriginalCoreFibers
universe u
variable {V : Type u}

noncomputable def originalMarkedStrongCoreCodeLabels (vertices : FiniteListing V) (h : V) (marks : V → Prop) :
    LabelIso (OriginalMarkedStrongGraph V h marks) (PhysicalCorePresentationCode vertices h marks) where
  forward graph := physicalCorePresentationToCode (originalPhysicalCorePresentation vertices h marks graph)
  backward code := physicalCorePresentationGraph (physicalCorePresentationFromCode code)
  left_inverse := by
    intro graph
    rw [physical_core_presentation_code_roundtrip,original_physical_core_presentation_graph_roundtrip]
  right_inverse := by
    intro code
    rw [physical_core_family_presentation_roundtrip,physical_core_presentation_from_code_roundtrip]

def OriginalMarkedStrongCoreFiber {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) :=
  {graph : OriginalMarkedStrongGraph V h marks // originalPhysicalCoreDescriptor vertices h marks graph=core}

noncomputable def originalMarkedStrongCoreFiberListing {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) : FiniteListing (OriginalMarkedStrongCoreFiber core) :=
  subtypeListing (originalMarkedStrongGraphListing vertices h marks) _

noncomputable def originalMarkedStrongCoreFiberCodeLabels {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) :
    LabelIso (OriginalMarkedStrongCoreFiber core)
      {code : PhysicalCorePresentationCode vertices h marks // code.fst=core} where
  forward graph := ⟨(originalMarkedStrongCoreCodeLabels vertices h marks).forward graph.val,graph.property⟩
  backward code := ⟨(originalMarkedStrongCoreCodeLabels vertices h marks).backward code.val,by
    have same := congrArg Sigma.fst ((originalMarkedStrongCoreCodeLabels vertices h marks).right_inverse code.val)
    exact same.trans code.property⟩
  left_inverse := by intro graph; apply Subtype.ext; exact (originalMarkedStrongCoreCodeLabels vertices h marks).left_inverse graph.val
  right_inverse := by intro code; apply Subtype.ext; exact (originalMarkedStrongCoreCodeLabels vertices h marks).right_inverse code.val

/-- The fixed core uses an independently populated owner/cell stock. -/
def PhysicalCoreFiberCode {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) :=
  Sigma (fun owner : PhysicalCoreOwner core =>
    SingleEntryInflationData core.state.relation (physicalCoreOwnerFrame core owner).label
      (physicalCoreOwnerFrame core owner).entry)

noncomputable def physicalCoreFiberCodeListing {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) : FiniteListing (PhysicalCoreFiberCode core) :=
  sigmaListing (physicalCoreOwnerListing core) (fun owner => inflationDataListing (physicalCoreOwnerFrame core owner))

def physicalCoreFiberCodeLabels {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) :
    LabelIso {code : PhysicalCorePresentationCode vertices h marks // code.fst=core} (PhysicalCoreFiberCode core) where
  forward := fun code => code.property ▸ code.val.snd
  backward := fun cells => ⟨⟨core,cells⟩,rfl⟩
  left_inverse := by rintro ⟨⟨other,cells⟩,same⟩; cases same; rfl
  right_inverse := by intro cells; rfl

noncomputable def originalMarkedStrongCoreFiberLabels {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) :
    LabelIso (OriginalMarkedStrongCoreFiber core) (PhysicalCoreFiberCode core) :=
  (originalMarkedStrongCoreFiberCodeLabels core).trans (physicalCoreFiberCodeLabels core)

theorem original_marked_strong_FIXED_core_fiber_independent_code_count
    {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) :
    finiteCardinality ⟨originalMarkedStrongCoreFiberListing core⟩=
      finiteCardinality ⟨physicalCoreFiberCodeListing core⟩ :=
  cardinality_bijection _ _ (originalMarkedStrongCoreFiberLabels core).forward
    (originalMarkedStrongCoreFiberLabels core).backward
    (originalMarkedStrongCoreFiberLabels core).left_inverse (originalMarkedStrongCoreFiberLabels core).right_inverse

theorem original_marked_strong_FIXED_core_fiber_WHOLE_cell_count
    {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) :
    finiteCardinality ⟨originalMarkedStrongCoreFiberListing core⟩=
      ((physicalCoreOwnerListing core).elements.map (physicalCoreOwnerWeight core)).sum := by
  have outer := cardinality_sigma (physicalCoreOwnerListing core)
    (fun owner => ⟨inflationDataListing (physicalCoreOwnerFrame core owner)⟩)
    ⟨physicalCoreFiberCodeListing core⟩
  refine (original_marked_strong_FIXED_core_fiber_independent_code_count core).trans (outer.trans ?_)
  exact congrArg List.sum (List.map_congr_left (fun owner _ =>
    inflation_data_degree_count (physicalCoreOwnerFrame core owner)))

theorem original_marked_strong_FIXED_core_fiber_ENTIRE_multinomial_count
    {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) :
    (finiteCardinality ⟨originalMarkedStrongCoreFiberListing core⟩ : Int)=
      ((colorPopulationVectorListing (physicalCoreAddedLabelListing core) (inflationPositionListing core.state)).elements.map
        (fun counts => (colorPopulationVectorCoefficient (physicalCoreAddedLabelListing core)
          (inflationPositionListing core.state) counts : Int) *
          (canonicalInflationProfileWeight core.state (physicalCoreAddedLabelListing core) counts : Int))).sum :=
  (congrArg (fun n : Nat => (n : Int)) (original_marked_strong_FIXED_core_fiber_WHOLE_cell_count core)).trans
    (physical_core_owner_multinomial_sum core)

theorem original_marked_strong_FIXED_core_fiber_ENTIRE_native_terms [DecidableEq V]
    {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) :
    (finiteCardinality ⟨originalMarkedStrongCoreFiberListing core⟩ : Int)=
      ((colorPopulationVectorListing (physicalCoreAddedLabelListing core) (inflationPositionListing core.state)).elements.map
        (fun counts => physicalCoreInflationNativeTerm (standaloneValidHeaderElectionW vertices.elements.length)
          (physicalCoreAddedLabelListing core).elements.length
          ((inflationPositionListing core.state).elements.map (fun q => (counts q).val))
          (core.state.vertices.elements.map (fun q =>
            (inflationProfileCellSize core.state (physicalCoreAddedLabelListing core) counts q,
              graphOutDegree core.state.vertices core.state.relation q))))).sum := by
  apply (original_marked_strong_FIXED_core_fiber_ENTIRE_multinomial_count core).trans
  exact congrArg List.sum (List.map_congr_left (fun counts _ =>
    (physical_core_native_profile_term core counts).symm))


end OriginalCoreFibers

section CoreFiberNumericLoop
universe u
variable {V : Type u}
open Classical

/-- Numeric vertex words retain the FULL core outdegree, with a slot only
for a genuine singleton-clean inflatable position. -/
noncomputable def physicalCoreNumericCellSlots {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) : List (Option Nat × Nat) := by
  classical
  letI : BEq {q // CanonicalInflatablePosition core.state q} := instBEqOfDecidableEq
  exact core.state.vertices.elements.map (fun q =>
    (if position : CanonicalInflatablePosition core.state q then
      some ((inflationPositionListing core.state).elements.idxOf ⟨q,position⟩) else none,
      graphOutDegree core.state.vertices core.state.relation q))

def physicalCoreNumericCellCoordinates (row : List Nat) (slots : List (Option Nat × Nat)) : List (Nat × Nat) :=
  slots.map (fun cell => (match cell.1 with | none => 1 | some i => 1+row.getD i 0,cell.2))

/-- Pure numeric weak-composition loop: no graph cardinality or core
relation is inspected by this executable evaluator. -/
def physicalCoreNumericFiberEvaluate (bound added arity : Nat) (slots : List (Option Nat × Nat)) : Int :=
  ((numericWeakCompositions arity added).map (fun row =>
    physicalCoreInflationNativeTerm (standaloneValidHeaderElectionW bound) added row
      (physicalCoreNumericCellCoordinates row slots))).sum

theorem physical_core_numeric_composition_ENTIRE_cell_coordinates
    {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks)
    (row : NumericCompositionRow (physicalCoreAddedLabelListing core).elements.length
      (inflationPositionListing core.state)) :
    physicalCoreNumericCellCoordinates row.val (physicalCoreNumericCellSlots core)=
      core.state.vertices.elements.map (fun q =>
        (inflationProfileCellSize core.state (physicalCoreAddedLabelListing core)
          (numericCompositionVector (physicalCoreAddedLabelListing core).elements.length
            (inflationPositionListing core.state) row) q,
          graphOutDegree core.state.vertices core.state.relation q)) := by
  classical
  letI : BEq {q // CanonicalInflatablePosition core.state q} := instBEqOfDecidableEq
  unfold physicalCoreNumericCellCoordinates physicalCoreNumericCellSlots
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro q _
  unfold inflationProfileCellSize
  by_cases position : CanonicalInflatablePosition core.state q
  · rw [dite_eq_left position,dite_eq_left position]
    have bound : (inflationPositionListing core.state).elements.idxOf ⟨q,position⟩ < row.val.length := by
      rw [((numeric_weak_compositions_mem _ _ row.val).mp row.property).1]
      exact List.idxOf_lt_length_of_mem ((inflationPositionListing core.state).complete ⟨q,position⟩)
    change (1+row.val.getD ((inflationPositionListing core.state).elements.idxOf ⟨q,position⟩) 0,_) = _
    rw [←List.getElem_eq_getD (h:=bound)]
    simp only [numericCompositionVector]
  · rw [dite_eq_right position,dite_eq_right position]

theorem physical_core_numeric_composition_ENTIRE_native_term
    {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks)
    (row : NumericCompositionRow (physicalCoreAddedLabelListing core).elements.length
      (inflationPositionListing core.state)) :
    physicalCoreInflationNativeTerm (standaloneValidHeaderElectionW vertices.elements.length)
      (physicalCoreAddedLabelListing core).elements.length row.val
      (physicalCoreNumericCellCoordinates row.val (physicalCoreNumericCellSlots core)) =
    physicalCoreInflationNativeTerm (standaloneValidHeaderElectionW vertices.elements.length)
      (physicalCoreAddedLabelListing core).elements.length
      ((inflationPositionListing core.state).elements.map (fun q =>
        (numericCompositionVector (physicalCoreAddedLabelListing core).elements.length
          (inflationPositionListing core.state) row q).val))
      (core.state.vertices.elements.map (fun q =>
        (inflationProfileCellSize core.state (physicalCoreAddedLabelListing core)
          (numericCompositionVector (physicalCoreAddedLabelListing core).elements.length
            (inflationPositionListing core.state) row) q,
          graphOutDegree core.state.vertices core.state.relation q))) := by
  classical
  rw [numeric_composition_vector_parts,physical_core_numeric_composition_ENTIRE_cell_coordinates]

theorem original_marked_strong_FIXED_core_fiber_ENTIRE_numeric_loop
    {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) :
    physicalCoreNumericFiberEvaluate vertices.elements.length (physicalCoreAddedLabelListing core).elements.length
      (inflationPositionListing core.state).elements.length (physicalCoreNumericCellSlots core)=
      (finiteCardinality ⟨originalMarkedStrongCoreFiberListing core⟩ : Int) := by
  classical
  let extras := physicalCoreAddedLabelListing core
  let positions := inflationPositionListing core.state
  let weight := fun counts : NumericPopulationVector extras.elements.length {q // CanonicalInflatablePosition core.state q} =>
    physicalCoreInflationNativeTerm (standaloneValidHeaderElectionW vertices.elements.length) extras.elements.length
      (positions.elements.map (fun q => (counts q).val))
      (core.state.vertices.elements.map (fun q =>
        (inflationProfileCellSize core.state extras counts q,
          graphOutDegree core.state.vertices core.state.relation q)))
  have zero : ∀ counts, (positions.elements.map (fun q => (counts q).val)).sum ≠ extras.elements.length → weight counts=0 := by
    intro counts absent
    dsimp only [weight]
    unfold physicalCoreInflationNativeTerm physicalCoreInflationNativeCoefficient
    rw [ite_eq_right absent,Int.natCast_zero,Int.zero_mul]
  have supported := numeric_population_row_supported_sum extras.elements.length positions
    (colorPopulationVectorListing extras positions) weight zero
  have counted := original_marked_strong_FIXED_core_fiber_ENTIRE_native_terms core
  change (finiteCardinality ⟨originalMarkedStrongCoreFiberListing core⟩ : Int)=
    ((colorPopulationVectorListing extras positions).elements.map weight).sum at counted
  rw [supported] at counted
  have converted : ((numericPopulationRowListing extras.elements.length positions).elements.map (fun counts => weight counts.val)).sum =
      ((numericWeakCompositions positions.elements.length extras.elements.length).map (fun row =>
        physicalCoreInflationNativeTerm (standaloneValidHeaderElectionW vertices.elements.length) extras.elements.length row
          (physicalCoreNumericCellCoordinates row (physicalCoreNumericCellSlots core)))).sum := by
    unfold numericPopulationRowListing
    simp only [List.map_map,Function.comp_def]
    have terms : ((numericCompositionRowListing extras.elements.length positions).elements.map
        (fun row => weight (numericCompositionPopulation extras.elements.length positions row).val)) =
      ((numericCompositionRowListing extras.elements.length positions).elements.map (fun row =>
        physicalCoreInflationNativeTerm (standaloneValidHeaderElectionW vertices.elements.length) extras.elements.length row.val
          (physicalCoreNumericCellCoordinates row.val (physicalCoreNumericCellSlots core)))) := by
      apply List.map_congr_left
      intro row _
      exact (physical_core_numeric_composition_ENTIRE_native_term core row).symm
    rw [terms]
    unfold numericCompositionRowListing
    have raw := congrArg (fun rows : List (List Nat) => (rows.map (fun row =>
      physicalCoreInflationNativeTerm (standaloneValidHeaderElectionW vertices.elements.length) extras.elements.length row
        (physicalCoreNumericCellCoordinates row (physicalCoreNumericCellSlots core)))).sum)
      (List.attach_map_subtype_val (numericWeakCompositions positions.elements.length extras.elements.length))
    simpa only [List.map_map,Function.comp_def] using raw
  exact (counted.trans converted).symm

end CoreFiberNumericLoop

section OriginalCoreReductionClosure
universe u

theorem original_core_physical_outside_root_validity_iff (state : MarkedStrongState.{u})
    (root : state.carrier) (outside : ∀ region : CanonicalCleanRegion state, ¬ region.val.1 root) :
    T1T2Collapse state.relation root ↔
      T1T2Collapse (canonicalPhysicalEntryCore state).relation
        ((canonicalPhysicalInflationFrame state).label root) :=
  (canonical_clean_core_outside_validity_iff state root outside).trans
    (marked_state_root_validity_relabel (canonicalMarkedCleanCore state)
      (canonicalPhysicalEntryCore state) (canonicalEntryCoreGraphIso state)
      (canonicalMarkedCoreVertex state root))

theorem original_core_physical_EACH_mark_validity_iff (state : MarkedStrongState.{u})
    (a : state.carrier) (marked : state.marks a) :
    T1T2Collapse state.relation a ↔
      T1T2Collapse (canonicalPhysicalEntryCore state).relation
        ⟨a,canonical_core_mark_visible state a marked⟩ := by
  have moved := original_core_physical_outside_root_validity_iff state a
    (fun region member => region.property.1.2.2 a member marked)
  have fixed : (canonicalPhysicalInflationFrame state).label a =
      ⟨a,canonical_core_mark_visible state a marked⟩ :=
    Subtype.ext (canonical_physical_inflation_label_mark state a marked)
  rw [fixed] at moved
  exact moved

theorem original_core_physical_MAXIMAL_region_exact_entry_fiber (state : MarkedStrongState.{u})
    (region : CanonicalCleanRegion state) (a : state.carrier) :
    ((canonicalPhysicalInflationFrame state).label a).val = region.val.2 ↔ region.val.1 a := by
  have visible : CanonicalCoreVisible state region.val.2 := by
    intro other member
    have same := canonical_clean_region_overlap_eq state region other region.val.2
      (canonical_core_region_entry_in state region) member
    exact congrArg (fun r : CanonicalCleanRegion state => r.val.2) same
  have fixed : (canonicalPhysicalInflationFrame state).label region.val.2 = ⟨region.val.2,visible⟩ :=
    canonical_physical_inflation_label_fixes_visible state ⟨region.val.2,visible⟩
  have fiber := canonical_physical_inflation_fiber_iff state a ⟨region.val.2,visible⟩
  have exactRegion := canonical_marked_core_entry_fiber state region.val.1 region.val.2 a region.property
  constructor
  · intro same
    exact exactRegion.mp (fiber.mpr (Subtype.ext same))
  · intro member
    exact congrArg Subtype.val (fiber.mp (exactRegion.mpr member))

/-- The actual simultaneous maximal mark-free collapse, with every physical
header/mark retained and each original root-validity condition preserved. -/
theorem original_core_reduction_ENTIRE_physical_validity (state : MarkedStrongState.{u}) :
    quotientRelation state.relation (canonicalPhysicalInflationFrame state).label =
      (canonicalPhysicalEntryCore state).relation ∧
    ((canonicalPhysicalInflationFrame state).label state.header).val = state.header ∧
    (∀ region : CanonicalCleanRegion state, ∀ a,
      ((canonicalPhysicalInflationFrame state).label a).val = region.val.2 ↔ region.val.1 a) ∧
    (T1T2Collapse state.relation state.header ↔
      T1T2Collapse (canonicalPhysicalEntryCore state).relation
        ⟨state.header,canonical_core_header_visible state⟩) ∧
    (∀ a, ∀ marked : state.marks a,
      ((canonicalPhysicalInflationFrame state).label a).val = a ∧
      (T1T2Collapse state.relation a ↔
        T1T2Collapse (canonicalPhysicalEntryCore state).relation
          ⟨a,canonical_core_mark_visible state a marked⟩)) ∧
    (state.AllMarksValid ↔ (canonicalPhysicalEntryCore state).AllMarksValid) := by
  refine ⟨canonical_physical_inflation_quotient state,canonical_core_entry_label_header state,
    original_core_physical_MAXIMAL_region_exact_entry_fiber state,?_,?_,
    canonical_physical_entry_core_joint_validity state⟩
  · have moved := original_core_physical_outside_root_validity_iff state state.header
      (fun region member => region.property.1.2.1 member)
    have fixed : (canonicalPhysicalInflationFrame state).label state.header =
        ⟨state.header,canonical_core_header_visible state⟩ :=
      Subtype.ext (canonical_core_entry_label_header state)
    rw [fixed] at moved
    exact moved
  · intro a marked
    exact ⟨canonical_physical_inflation_label_mark state a marked,
      original_core_physical_EACH_mark_validity_iff state a marked⟩


/-- All clauses of the original core reduction on the actual fixed-header,
physical-mark graph domain, including both independent fiber inverses. -/
structure OriginalCoreReductionCertificate {V : Type u} (vertices : FiniteListing V)
    (h : V) (marks : V → Prop) (graph : OriginalMarkedStrongGraph V h marks) : Prop where
  quotient : quotientRelation graph.val
      (canonicalPhysicalInflationFrame (originalMarkedStrongState vertices h marks graph)).label =
    (canonicalPhysicalEntryCore (originalMarkedStrongState vertices h marks graph)).relation
  exactMaximal : ∀ region : CanonicalCleanRegion (originalMarkedStrongState vertices h marks graph), ∀ a,
    ((canonicalPhysicalInflationFrame (originalMarkedStrongState vertices h marks graph)).label a).val =
      region.val.2 ↔ region.val.1 a
  headerFixed : ((canonicalPhysicalInflationFrame (originalMarkedStrongState vertices h marks graph)).label h).val = h
  headerValidity : T1T2Collapse graph.val h ↔
    T1T2Collapse (canonicalPhysicalEntryCore (originalMarkedStrongState vertices h marks graph)).relation
      ⟨h,canonical_core_header_visible (originalMarkedStrongState vertices h marks graph)⟩
  eachMark : ∀ a, ∀ marked : marks a,
    ((canonicalPhysicalInflationFrame (originalMarkedStrongState vertices h marks graph)).label a).val = a ∧
    (T1T2Collapse graph.val a ↔
      T1T2Collapse (canonicalPhysicalEntryCore (originalMarkedStrongState vertices h marks graph)).relation
        ⟨a,canonical_core_mark_visible (originalMarkedStrongState vertices h marks graph) a marked⟩)
  graphInverse : ∀ g : OriginalMarkedStrongCoreFiber (originalPhysicalCoreDescriptor vertices h marks graph),
    (originalMarkedStrongCoreFiberLabels _).backward ((originalMarkedStrongCoreFiberLabels _).forward g) = g
  codeInverse : ∀ code : PhysicalCoreFiberCode (originalPhysicalCoreDescriptor vertices h marks graph),
    (originalMarkedStrongCoreFiberLabels _).forward ((originalMarkedStrongCoreFiberLabels _).backward code) = code
  independentCellCount : finiteCardinality ⟨originalMarkedStrongCoreFiberListing (originalPhysicalCoreDescriptor vertices h marks graph)⟩ =
    ((physicalCoreOwnerListing (originalPhysicalCoreDescriptor vertices h marks graph)).elements.map
      (physicalCoreOwnerWeight (originalPhysicalCoreDescriptor vertices h marks graph))).sum
  multinomialCount : let core := originalPhysicalCoreDescriptor vertices h marks graph
    (finiteCardinality ⟨originalMarkedStrongCoreFiberListing core⟩ : Int) =
      ((colorPopulationVectorListing (physicalCoreAddedLabelListing core) (inflationPositionListing core.state)).elements.map
        (fun counts => (colorPopulationVectorCoefficient (physicalCoreAddedLabelListing core)
          (inflationPositionListing core.state) counts : Int) *
          (canonicalInflationProfileWeight core.state (physicalCoreAddedLabelListing core) counts : Int))).sum
  entireNumericLoop : let core := originalPhysicalCoreDescriptor vertices h marks graph
    physicalCoreNumericFiberEvaluate vertices.elements.length (physicalCoreAddedLabelListing core).elements.length
      (inflationPositionListing core.state).elements.length (physicalCoreNumericCellSlots core) =
      (finiteCardinality ⟨originalMarkedStrongCoreFiberListing core⟩ : Int)

theorem original_core_reduction_ENTIRE_graph_fiber_certificate {V : Type u}
    (vertices : FiniteListing V) (h : V) (marks : V → Prop)
    (graph : OriginalMarkedStrongGraph V h marks) :
    OriginalCoreReductionCertificate vertices h marks graph := by
  let state := originalMarkedStrongState vertices h marks graph
  let core := originalPhysicalCoreDescriptor vertices h marks graph
  obtain ⟨quotient,header,maximal,headerValidity,eachMark,joint⟩ :=
    original_core_reduction_ENTIRE_physical_validity state
  exact ⟨quotient,maximal,header,headerValidity,eachMark,
    (originalMarkedStrongCoreFiberLabels core).left_inverse,
    (originalMarkedStrongCoreFiberLabels core).right_inverse,
    original_marked_strong_FIXED_core_fiber_WHOLE_cell_count core,
    original_marked_strong_FIXED_core_fiber_ENTIRE_multinomial_count core,
    original_marked_strong_FIXED_core_fiber_ENTIRE_numeric_loop core⟩

end OriginalCoreReductionClosure

section OriginalCoreExactPositionProduct
universe u v

theorem canonical_inflation_profile_EXACT_position_product (core : MarkedStrongState.{u})
    {A : Type v} (extras : FiniteListing A)
    (counts : ColorPopulationVector extras {q // CanonicalInflatablePosition core q}) :
    canonicalInflationProfileWeight core extras counts =
      ((inflationPositionListing core).elements.map (fun q =>
        StrongRootNumber (1+(counts q).val) * (2^(1+(counts q).val)-1)^
          graphOutDegree core.vertices core.relation q.val)).prod := by
  classical
  let weight := fun q => StrongRootNumber (inflationProfileCellSize core extras counts q) *
    (2^inflationProfileCellSize core extras counts q-1)^graphOutDegree core.vertices core.relation q
  have filtered := weighted_subtype_product core.vertices (CanonicalInflatablePosition core) weight
  have all : canonicalInflationProfileWeight core extras counts =
      (core.vertices.elements.map (fun q => if CanonicalInflatablePosition core q then weight q else 1)).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro q _
    change weight q = _
    by_cases position : CanonicalInflatablePosition core q
    · rw [if_pos position]
    · rw [if_neg position]
      dsimp only [weight]
      rw [inflationProfileCellSize,dite_eq_right position,strong_root_number_one]
      simp
  refine all.trans (filtered.symm.trans ?_)
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  dsimp only [weight]
  rw [inflationProfileCellSize,dite_eq_left q.property]

theorem original_marked_strong_FIXED_core_fiber_EXACT_position_multinomial
    {V : Type u} {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) :
    (finiteCardinality ⟨originalMarkedStrongCoreFiberListing core⟩ : Int) =
      ((colorPopulationVectorListing (physicalCoreAddedLabelListing core) (inflationPositionListing core.state)).elements.map
        (fun counts => (colorPopulationVectorCoefficient (physicalCoreAddedLabelListing core)
          (inflationPositionListing core.state) counts : Int) *
          ((((inflationPositionListing core.state).elements.map (fun q =>
            StrongRootNumber (1+(counts q).val) * (2^(1+(counts q).val)-1)^
              graphOutDegree core.state.vertices core.state.relation q.val)).prod : Nat) : Int))).sum := by
  rw [original_marked_strong_FIXED_core_fiber_ENTIRE_multinomial_count]
  exact congrArg List.sum (List.map_congr_left (fun counts _ =>
    congrArg (fun weight : Nat => (colorPopulationVectorCoefficient (physicalCoreAddedLabelListing core)
      (inflationPositionListing core.state) counts : Int)*(weight : Int))
      (canonical_inflation_profile_EXACT_position_product core.state (physicalCoreAddedLabelListing core) counts)))

end OriginalCoreExactPositionProduct

/-! Simultaneous independent sibling placements: full physical graph inverses,
all-root validity preservation and the literal scalar-lift product. The
recursive many-mark tree and label multinomial remain separate obligations. -/

def MarkedTowerSiblingData (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (ret : Option (MarkedLevelVertex state)) :=
  {data : SingleEntryInflationData (markedLevelRelation state) (markedLevelLabel state) (markedLevelEntry state) //
    data.internal = (markedTowerLevelData state loopless).internal ∧
    (∀ a r, ret = some r → (data.outgoing a r ↔ (markedTowerLevelData state loopless).outgoing a r)) ∧
    ∀ a, (∃ r, data.outgoing a r) ↔ ∃ r, (markedTowerLevelData state loopless).outgoing a r}

noncomputable def markedTowerSiblingAssemble (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (cells : ∀ q, MarkedTowerPlacementData state loopless q ret) :
    MarkedTowerSiblingData state loopless ret := by
  let base := markedTowerLevelData state loopless
  let data : SingleEntryInflationData (markedLevelRelation state) (markedLevelLabel state) (markedLevelEntry state) := {
    internal := base.internal
    internal_supported := base.internal_supported
    internal_loopless := base.internal_loopless
    internal_strong := base.internal_strong
    internal_hu := base.internal_hu
    outgoing := fun a r => (cells (markedLevelLabel state a)).val.outgoing a r
    outgoing_supported := by intro a r hit; exact (cells _).val.outgoing_supported a r hit
    outgoing_covered := by
      intro q r edge
      obtain ⟨a, member, hit⟩ := (cells q).val.outgoing_covered q r edge
      exact ⟨a, member, member.symm ▸ hit⟩ }
  exact ⟨data, rfl, fun a r returned => (cells _).property.2.2.1 a r returned,
    fun a => (cells _).property.2.2.2 a⟩

noncomputable def markedTowerSiblingExtract (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerSiblingData state loopless ret) (q : MarkedLevelVertex state) :
    MarkedTowerPlacementData state loopless q ret := by
  let base := markedTowerLevelData state loopless
  let patched : SingleEntryInflationData (markedLevelRelation state) (markedLevelLabel state) (markedLevelEntry state) := {
    internal := base.internal
    internal_supported := base.internal_supported
    internal_loopless := base.internal_loopless
    internal_strong := base.internal_strong
    internal_hu := base.internal_hu
    outgoing := fun a r => if markedLevelLabel state a = q then data.val.outgoing a r else base.outgoing a r
    outgoing_supported := by
      intro a r hit
      by_cases member : markedLevelLabel state a = q
      · exact data.val.outgoing_supported a r (by simpa only [ite_eq_left member] using hit)
      · exact base.outgoing_supported a r (by simpa only [ite_eq_right member] using hit)
    outgoing_covered := by
      intro s r edge
      by_cases same : s = q
      · obtain ⟨a, member, hit⟩ := data.val.outgoing_covered s r edge
        exact ⟨a, member, by simpa only [ite_eq_left (member.trans same)] using hit⟩
      · obtain ⟨a, member, hit⟩ := base.outgoing_covered s r edge
        exact ⟨a, member, by simpa only [ite_eq_right (fun equal => same (member.symm.trans equal))] using hit⟩ }
  refine ⟨patched, rfl, ?_, ?_, ?_⟩
  · intro a r absent
    simp only [patched, ite_eq_right absent, base]
  · intro a r returned
    by_cases member : markedLevelLabel state a = q
    · simpa only [patched, ite_eq_left member] using data.property.2.1 a r returned
    · simp only [patched, ite_eq_right member, base]
  · intro a
    by_cases member : markedLevelLabel state a = q
    · simpa only [patched, ite_eq_left member] using data.property.2.2 a
    · simp only [patched, ite_eq_right member, base]

theorem marked_tower_sibling_ENTIRE_data_roundtrip (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerSiblingData state loopless ret) :
    markedTowerSiblingAssemble state loopless ret (markedTowerSiblingExtract state loopless ret data) = data := by
  apply Subtype.ext
  apply single_entry_inflation_data_ext
  · exact data.property.1.symm
  · funext a r
    change (if markedLevelLabel state a = markedLevelLabel state a then data.val.outgoing a r else _) = _
    exact ite_eq_left rfl

theorem marked_tower_sibling_ENTIRE_cells_roundtrip (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (cells : ∀ q, MarkedTowerPlacementData state loopless q ret) :
    markedTowerSiblingExtract state loopless ret (markedTowerSiblingAssemble state loopless ret cells) = cells := by
  funext q
  apply Subtype.ext
  apply single_entry_inflation_data_ext
  · exact (cells q).property.1.symm
  · funext a r
    change (if markedLevelLabel state a = q then (cells (markedLevelLabel state a)).val.outgoing a r else
      (markedTowerLevelData state loopless).outgoing a r) = (cells q).val.outgoing a r
    by_cases member : markedLevelLabel state a = q
    · rw [ite_eq_left member, member]
    · rw [ite_eq_right member]
      exact propext ((cells q).property.2.1 a r member).symm

noncomputable def markedTowerSiblingCellsListing (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state)) :=
  generalPiListing (markedLevelVertices state) (fun q => markedTowerPlacementDataListing state loopless q ret)

noncomputable def markedTowerSiblingDataListing (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state)) :
    FiniteListing (MarkedTowerSiblingData state loopless ret) :=
  listingFromCover ((markedTowerSiblingCellsListing state loopless ret).elements.map
    (markedTowerSiblingAssemble state loopless ret)) (fun data => List.mem_map.mpr
      ⟨markedTowerSiblingExtract state loopless ret data,
        (markedTowerSiblingCellsListing state loopless ret).complete _,
        marked_tower_sibling_ENTIRE_data_roundtrip state loopless ret data⟩)

theorem marked_tower_sibling_ENTIRE_independent_lift_product (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state)) :
    (finiteCardinality ⟨markedTowerSiblingDataListing state loopless ret⟩ : Int) =
    ((markedLevelVertices state).elements.map (fun q => standaloneSelfcoreLift
      (levelActualNonReturnDegree (markedLevelVertices state) (markedLevelRelation state) ret q)
      (subtypeListing (markedTowerExitSources state loopless q)
        (fun a => MarkedTowerAboveExit state loopless ret a.val)).elements.length
      (subtypeListing (markedTowerExitSources state loopless q)
        (fun a => ¬ MarkedTowerAboveExit state loopless ret a.val)).elements.length)).prod := by
  have iso := cardinality_bijection ⟨markedTowerSiblingDataListing state loopless ret⟩
    ⟨markedTowerSiblingCellsListing state loopless ret⟩
    (markedTowerSiblingExtract state loopless ret) (markedTowerSiblingAssemble state loopless ret)
    (marked_tower_sibling_ENTIRE_data_roundtrip state loopless ret)
    (marked_tower_sibling_ENTIRE_cells_roundtrip state loopless ret)
  have pi := cardinality_pi_general (markedLevelVertices state)
    (fun q => ⟨markedTowerPlacementDataListing state loopless q ret⟩)
    ⟨markedTowerSiblingCellsListing state loopless ret⟩
  rw [iso, pi, ← product_map_nat_cast]
  exact congrArg List.prod (List.map_congr_left (fun q _ =>
    standalone_selfcore_lift_whole_tower_fiber state loopless q ret))

/-- An independently specified physical graph fiber: canonical single-entry
level frame, unchanged internal arcs, ancestor shots and vertex exit bits. -/
def MarkedTowerSiblingGraphs (state : MarkedStrongState.{u})
    (ret : Option (MarkedLevelVertex state)) :=
  {graph : SingleEntryInflationGraph (markedLevelRelation state) (markedLevelLabel state) (markedLevelEntry state) //
    (∀ a b, markedLevelLabel state a = markedLevelLabel state b → (graph.val a b ↔ state.relation a b)) ∧
    (∀ a r, ret = some r → markedLevelLabel state a ≠ r →
      (graph.val a (markedLevelEntry state r) ↔ state.relation a (markedLevelEntry state r))) ∧
    ∀ a, (∃ b, markedLevelLabel state a ≠ markedLevelLabel state b ∧ graph.val a b) ↔
      ∃ b, markedLevelLabel state a ≠ markedLevelLabel state b ∧ state.relation a b}

noncomputable def markedTowerSiblingGraphToData (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) : MarkedTowerSiblingData state loopless ret := by
  let data := singleEntryInflationGraphToData (fun q => (marked_level_entry_spec state q).1) graph.val
  refine ⟨data, ?_, ?_, ?_⟩
  · funext a b
    apply propext
    change (markedLevelLabel state a = markedLevelLabel state b ∧ graph.val.val a b) ↔
      markedLevelLabel state a = markedLevelLabel state b ∧ state.relation a b
    exact and_congr_right (graph.property.1 a b)
  · intro a r returned
    change (markedLevelLabel state a ≠ r ∧ graph.val.val a (markedLevelEntry state r)) ↔
      markedLevelLabel state a ≠ r ∧ state.relation a (markedLevelEntry state r)
    exact and_congr_right (graph.property.2.1 a r returned)
  · intro a
    have exits := marked_tower_data_exterior_exit_iff state data (markedLevelLabel state a) a rfl
    have restored := congrArg Subtype.val (single_entry_inflation_graph_roundtrip
      (fun q => (marked_level_entry_spec state q).1) (marked_level_relation_loopless state) graph.val)
    change singleEntryInflationRelation data = graph.val.val at restored
    rw [restored] at exits
    have original := marked_tower_child_exit_iff state loopless (markedLevelLabel state a) a rfl
    have flags := graph.property.2.2 a
    have commuted : (∃ b, ¬ (markedLevelLabel state b = markedLevelLabel state a) ∧ graph.val.val a b) ↔
        ∃ b, ¬ (markedLevelLabel state b = markedLevelLabel state a) ∧ state.relation a b := by
      simpa only [ne_comm] using flags
    exact exits.symm.trans (commuted.trans original.symm)

noncomputable def markedTowerSiblingDataToGraph (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerSiblingData state loopless ret) : MarkedTowerSiblingGraphs state ret := by
  let graph := singleEntryInflationDataToGraph (fun q => (marked_level_entry_spec state q).1)
    (marked_level_relation_loopless state) data.val
  have internal : ∀ a b, markedLevelLabel state a = markedLevelLabel state b →
      (graph.val a b ↔ state.relation a b) := by
    intro a b same
    have first := single_entry_inflation_internal_iff data.val a b
    have second := single_entry_inflation_internal_iff (markedTowerLevelData state loopless) a b
    rw [data.property.1] at first
    rw [marked_tower_original_relation_recovered] at second
    exact ⟨fun hit => (second.mpr (first.mp ⟨hit, same⟩)).1,
      fun hit => (first.mpr (second.mp ⟨hit, same⟩)).1⟩
  refine ⟨graph, internal, ?_, ?_⟩
  · intro a r returned different
    have first := single_entry_inflation_outgoing_iff data.val
      (fun q => (marked_level_entry_spec state q).1) (marked_level_relation_loopless state) a r
    have second := marked_tower_outgoing_physical_edge state loopless a r
    exact ⟨fun hit => (second.mp ((data.property.2.1 a r returned).mp (first.mp ⟨hit, different⟩))).2,
      fun hit => (first.mpr ((data.property.2.1 a r returned).mpr (second.mpr ⟨different, hit⟩))).1⟩
  · intro a
    have first := marked_tower_data_exterior_exit_iff state data.val (markedLevelLabel state a) a rfl
    have second := marked_tower_child_exit_iff state loopless (markedLevelLabel state a) a rfl
    have result := first.trans ((data.property.2.2 a).trans second)
    change (∃ b, ¬ (markedLevelLabel state b = markedLevelLabel state a) ∧ graph.val a b) ↔
      ∃ b, ¬ (markedLevelLabel state b = markedLevelLabel state a) ∧ state.relation a b at result
    simpa only [ne_comm] using result

theorem marked_tower_sibling_ENTIRE_physical_graph_roundtrip (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) :
    markedTowerSiblingDataToGraph state loopless ret (markedTowerSiblingGraphToData state loopless ret graph) = graph := by
  apply Subtype.ext
  exact single_entry_inflation_graph_roundtrip (fun q => (marked_level_entry_spec state q).1)
    (marked_level_relation_loopless state) graph.val

theorem marked_tower_sibling_ENTIRE_physical_data_roundtrip (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerSiblingData state loopless ret) :
    markedTowerSiblingGraphToData state loopless ret (markedTowerSiblingDataToGraph state loopless ret data) = data := by
  apply Subtype.ext
  exact single_entry_inflation_data_roundtrip (fun q => (marked_level_entry_spec state q).1)
    (marked_level_relation_loopless state) data.val

noncomputable def markedTowerSiblingGraphsListing (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state)) :
    FiniteListing (MarkedTowerSiblingGraphs state ret) :=
  listingFromCover ((markedTowerSiblingDataListing state loopless ret).elements.map
    (markedTowerSiblingDataToGraph state loopless ret)) (fun graph => List.mem_map.mpr
      ⟨markedTowerSiblingGraphToData state loopless ret graph,
        (markedTowerSiblingDataListing state loopless ret).complete _,
        marked_tower_sibling_ENTIRE_physical_graph_roundtrip state loopless ret graph⟩)

theorem marked_tower_sibling_ENTIRE_physical_graph_lift_product (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state)) :
    (finiteCardinality ⟨markedTowerSiblingGraphsListing state loopless ret⟩ : Int) =
    ((markedLevelVertices state).elements.map (fun q => standaloneSelfcoreLift
      (levelActualNonReturnDegree (markedLevelVertices state) (markedLevelRelation state) ret q)
      (subtypeListing (markedTowerExitSources state loopless q)
        (fun a => MarkedTowerAboveExit state loopless ret a.val)).elements.length
      (subtypeListing (markedTowerExitSources state loopless q)
        (fun a => ¬ MarkedTowerAboveExit state loopless ret a.val)).elements.length)).prod := by
  have count := cardinality_bijection ⟨markedTowerSiblingGraphsListing state loopless ret⟩
    ⟨markedTowerSiblingDataListing state loopless ret⟩ (markedTowerSiblingGraphToData state loopless ret)
    (markedTowerSiblingDataToGraph state loopless ret)
    (marked_tower_sibling_ENTIRE_physical_graph_roundtrip state loopless ret)
    (marked_tower_sibling_ENTIRE_physical_data_roundtrip state loopless ret)
  rw [count]
  exact marked_tower_sibling_ENTIRE_independent_lift_product state loopless ret

theorem marked_tower_sibling_ENTIRE_physical_ALL_return_relations (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) (q : MarkedLevelVertex state) :
    returnRelation graph.val.val (fun a => markedLevelLabel state a = q)
      ⟨markedLevelEntry state q, (marked_level_entry_spec state q).1⟩ =
    returnRelation state.relation (fun a => markedLevelLabel state a = q)
      ⟨markedLevelEntry state q, (marked_level_entry_spec state q).1⟩ := by
  funext a b
  apply propext
  cases a with
  | none => cases b <;> exact Iff.rfl
  | some a =>
    cases b with
    | some b => exact graph.property.1 a.val b.val (a.property.trans b.property.symm)
    | none =>
      have flags := graph.property.2.2 a.val
      change (∃ b, ¬ (markedLevelLabel state b = q) ∧ graph.val.val a.val b) ↔
        ∃ b, ¬ (markedLevelLabel state b = q) ∧ state.relation a.val b
      simpa only [a.property, ne_comm] using flags

theorem marked_tower_sibling_ENTIRE_strong_and_quotient (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) :
    Strong graph.val.val ∧ quotientRelation graph.val.val (markedLevelLabel state) = markedLevelRelation state := by
  let data := markedTowerSiblingGraphToData state loopless ret graph
  have restored := congrArg (fun g : MarkedTowerSiblingGraphs state ret => g.val.val)
    (marked_tower_sibling_ENTIRE_physical_graph_roundtrip state loopless ret graph)
  change singleEntryInflationRelation data.val = graph.val.val at restored
  refine ⟨?_, graph.val.property.2.2.2.2⟩
  rw [← restored]
  exact single_entry_inflation_strong data.val (fun q => (marked_level_entry_spec state q).1)
    (marked_level_relation_loopless state) (marked_level_strong state)

theorem marked_tower_sibling_ENTIRE_header_valid (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) : T1T2Collapse graph.val.val state.header := by
  let data := markedTowerSiblingGraphToData state loopless ret graph
  have restored := congrArg (fun g : MarkedTowerSiblingGraphs state ret => g.val.val)
    (marked_tower_sibling_ENTIRE_physical_graph_roundtrip state loopless ret graph)
  change singleEntryInflationRelation data.val = graph.val.val at restored
  rw [← restored]
  exact single_entry_inflation_reducible data.val state.vertices
    (fun q => (marked_level_entry_spec state q).1) (marked_level_relation_loopless state)
    (marked_level_strong state) state.header (fun w same => (marked_level_root_fiber state w).mp same)
    (marked_level_header_valid state)

noncomputable def markedTowerSiblingState (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) : MarkedStrongState.{u} where
  carrier := state.carrier
  vertices := state.vertices
  relation := graph.val.val
  header := state.header
  marks := state.marks
  strong := (marked_tower_sibling_ENTIRE_strong_and_quotient state loopless ret graph).1
  headerValid := marked_tower_sibling_ENTIRE_header_valid state loopless ret graph

theorem marked_tower_sibling_ENTIRE_deleted_path_projection (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) (a b : state.carrier)
    (path : Reach (deleteVertex (graph.val.val) state.header) a b) :
    Reach (deleteVertex (markedLevelRelation state) (markedLevelLabel state state.header))
      (markedLevelLabel state a) (markedLevelLabel state b) := by
  apply reach_map_skipping (markedLevelLabel state) ?_ path
  intro x y edge
  by_cases same : markedLevelLabel state x = markedLevelLabel state y
  · exact Or.inl same
  · refine Or.inr ⟨?_, ?_, ?_⟩
    · exact fun eq => edge.1 ((marked_level_root_fiber state x).mp eq)
    · exact fun eq => edge.2.1 ((marked_level_root_fiber state y).mp eq)
    · have quotient : quotientRelation (graph.val.val)
          (markedLevelLabel state) (markedLevelLabel state x) (markedLevelLabel state y) :=
        ⟨same, x, y, rfl, rfl, edge.2.2⟩
      rw [(marked_tower_sibling_ENTIRE_strong_and_quotient state loopless ret graph).2] at quotient
      exact quotient

theorem marked_tower_sibling_ENTIRE_deleted_scc_iff (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) (a b : state.carrier) :
    SameSCC (deleteVertex (graph.val.val) state.header) a b ↔
      markedLevelLabel state a = markedLevelLabel state b := by
  constructor
  · intro same
    exact acyclic_same_scc_eq (marked_level_flat state)
      ⟨marked_tower_sibling_ENTIRE_deleted_path_projection state loopless ret graph a b same.1,
        marked_tower_sibling_ENTIRE_deleted_path_projection state loopless ret graph b a same.2⟩
  · intro same
    by_cases root : markedLevelLabel state a = markedLevelLabel state state.header
    · have aEq := (marked_level_root_fiber state a).mp root
      have bEq := (marked_level_root_fiber state b).mp (same.symm.trans root)
      rw [aEq, bEq]
      exact sameSCC_refl _ _
    · have localPath : ∀ x y, markedLevelLabel state x = markedLevelLabel state a →
          markedLevelLabel state y = markedLevelLabel state a →
          Reach (deleteVertex (graph.val.val) state.header) x y := by
        intro x y hx hy
        have internal := graph.val.property.2.1 x y (hx.trans hy.symm)
        apply reach_mono ?_ internal
        intro s t edge
        refine ⟨?_, ?_, edge.2.2⟩
        · intro eq
          exact root (hx.symm.trans (edge.1.symm.trans (congrArg (markedLevelLabel state) eq)))
        · intro eq
          exact root (hx.symm.trans (edge.2.1.symm.trans (congrArg (markedLevelLabel state) eq)))
      exact ⟨localPath a b rfl same.symm, localPath b a same.symm rfl⟩

theorem marked_tower_sibling_ENTIRE_actual_SCCs_recovered (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) (t : state.carrier) :
    DeletedSCC (graph.val.val) state.header t =
      DeletedSCC state.relation state.header t := by
  funext a
  apply propext
  exact and_congr Iff.rfl ((marked_tower_sibling_ENTIRE_deleted_scc_iff state loopless ret graph t a).trans component_eq_iff)


theorem marked_tower_sibling_ENTIRE_entry_partition (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) :
    StrongEntryPartition graph.val.val (markedLevelLabel state) (markedLevelEntry state) :=
  ⟨fun q => (marked_level_entry_spec state q).1, graph.val.property.2.1,
    graph.val.property.2.2.1, graph.val.property.2.2.2.1⟩

noncomputable def markedTowerSiblingRecoveredPeelBlock (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) (t : state.carrier) (different : t ≠ state.header) :
    MarkedPeelBlock (markedTowerSiblingState state loopless ret graph) := by
  let assembled := markedTowerSiblingState state loopless ret graph
  let r := markedLevelLabel state t
  have entry := (marked_level_entry_spec state r).1
  have partition := marked_tower_sibling_ENTIRE_entry_partition state loopless ret graph
  have ports : ∀ a b, ¬ (markedLevelLabel state a = r) → markedLevelLabel state b = r →
      assembled.relation a b → b = markedLevelEntry state r := by
    intro a b outside inside edge
    exact (partition.commonEntry a b edge (fun same => outside (same.trans inside))).trans
      (congrArg (markedLevelEntry state) inside)
  have region : (fun a => markedLevelLabel state a = r) = DeletedSCC assembled.relation assembled.header t :=
    (marked_level_child_fiber state t different).trans
      (marked_tower_sibling_ENTIRE_actual_SCCs_recovered state loopless ret graph t).symm
  have sccPorts : ∀ a b, ¬ DeletedSCC assembled.relation assembled.header t a →
      DeletedSCC assembled.relation assembled.header t b → assembled.relation a b → b = markedLevelEntry state r := by
    rw [← region]
    exact ports
  refine ⟨(fun a => markedLevelLabel state a = r), ⟨markedLevelEntry state r, entry⟩,
    (fun member => different ((marked_level_root_fiber state t).mp member.symm)), ports, ?_, ?_⟩
  · intro a b ha hb
    have path := partition.fibers a b (ha.trans hb.symm)
    rw [ha] at path
    exact path
  · intro a b ha hb edge xs path
    have first := (Iff.of_eq (congrFun region a)).mp ha
    have second : ¬ DeletedSCC assembled.relation assembled.header t b :=
      fun member => hb ((Iff.of_eq (congrFun region b)).mpr member)
    exact (top_block_escape sccPorts ((Iff.of_eq (congrFun region (markedLevelEntry state r))).mp entry)
      first second edge path).2

/-- EVERY physical root, marked or not, has exactly its original validity
under any admissible independent current-level placement. -/
theorem marked_tower_sibling_ENTIRE_root_validity_iff (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) (x : state.carrier) :
    T1T2Collapse (graph.val.val) x ↔ T1T2Collapse state.relation x := by
  let assembled := markedTowerSiblingState state loopless ret graph
  by_cases root : x = state.header
  · rw [root]
    exact ⟨fun _ => state.headerValid, fun _ => assembled.headerValid⟩
  · let block := markedTowerSiblingRecoveredPeelBlock state loopless ret graph x root
    have oldSplit := marked_level_mark_peel_iff state x root
    have entryIff := strong_entry_partition_entry_validity_iff state.vertices
      (marked_tower_sibling_ENTIRE_entry_partition state loopless ret graph) assembled.strong (markedLevelLabel state x)
    rw [(marked_tower_sibling_ENTIRE_strong_and_quotient state loopless ret graph).2] at entryIff
    have blockIff := common_entry_header_quotient_iff assembled.vertices block.entry assembled.header
      block.commonEntry assembled.strong block.strong block.outsideHeader assembled.headerValid
    constructor
    · intro valid
      apply oldSplit.mpr
      have full := quotient_reducible state.vertices.elements state.vertices.complete
        (fun r => ⟨markedLevelEntry state r, (marked_level_entry_spec state r).1⟩)
        (marked_tower_sibling_ENTIRE_entry_partition state loopless ret graph).fibers (assembled.strong x) valid
      rw [(marked_tower_sibling_ENTIRE_strong_and_quotient state loopless ret graph).2] at full
      refine ⟨full, ?_⟩
      intro _
      have inner := ((peel_reducible_iff (E := assembled.relation) (S := block.region)
        (b := block.entry) (h := assembled.header) (x := ⟨x, rfl⟩) assembled.vertices.elements assembled.vertices.complete
        block.commonEntry assembled.strong block.strong block.outsideHeader block.escape).mp valid).2
      change T1T2Collapse (returnRelation (graph.val.val)
        (fun a => markedLevelLabel state a = markedLevelLabel state x)
        ⟨markedLevelEntry state (markedLevelLabel state x), (marked_level_entry_spec state _).1⟩) (some ⟨x, rfl⟩) at inner
      rw [marked_tower_sibling_ENTIRE_physical_ALL_return_relations state loopless ret graph] at inner
      exact inner
    · intro valid
      have split := oldSplit.mp valid
      have entryValid := entryIff.mpr split.1
      by_cases isEntry : x = markedLevelEntry state (markedLevelLabel state x)
      · exact isEntry.symm ▸ entryValid
      · have inner : T1T2Collapse (returnRelation assembled.relation block.region block.entry) (some ⟨x, rfl⟩) := by
          change T1T2Collapse (returnRelation (graph.val.val)
            (fun a => markedLevelLabel state a = markedLevelLabel state x)
            ⟨markedLevelEntry state (markedLevelLabel state x), (marked_level_entry_spec state _).1⟩) (some ⟨x, rfl⟩)
          rw [marked_tower_sibling_ENTIRE_physical_ALL_return_relations state loopless ret graph]
          exact split.2 isEntry
        exact (peel_reducible_iff (E := assembled.relation) (S := block.region)
        (b := block.entry) (h := assembled.header) (x := ⟨x, rfl⟩) assembled.vertices.elements assembled.vertices.complete
          block.commonEntry assembled.strong block.strong block.outsideHeader block.escape).mpr
          ⟨blockIff.mp entryValid, inner⟩

theorem marked_tower_sibling_ENTIRE_joint_validity_iff (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) :
    (markedTowerSiblingState state loopless ret graph).AllMarksValid ↔ state.AllMarksValid := by
  constructor
  · intro all x marked
    exact (marked_tower_sibling_ENTIRE_root_validity_iff state loopless ret graph x).mp (all x marked)
  · intro all x marked
    exact (marked_tower_sibling_ENTIRE_root_validity_iff state loopless ret graph x).mpr (all x marked)


theorem marked_tower_sibling_ENTIRE_valid_physical_graph_lift_product (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state)) :
    (finiteCardinality ⟨subtypeListing (markedTowerSiblingGraphsListing state loopless ret)
      (fun graph => (markedTowerSiblingState state loopless ret graph).AllMarksValid)⟩ : Int) =
    if state.AllMarksValid then
      ((markedLevelVertices state).elements.map (fun q => standaloneSelfcoreLift
        (levelActualNonReturnDegree (markedLevelVertices state) (markedLevelRelation state) ret q)
        (subtypeListing (markedTowerExitSources state loopless q)
          (fun a => MarkedTowerAboveExit state loopless ret a.val)).elements.length
        (subtypeListing (markedTowerExitSources state loopless q)
          (fun a => ¬ MarkedTowerAboveExit state loopless ret a.val)).elements.length)).prod
    else 0 := by
  have flags : (fun graph : MarkedTowerSiblingGraphs state ret =>
      (markedTowerSiblingState state loopless ret graph).AllMarksValid) =
      fun _ => state.AllMarksValid := by
    funext graph
    exact propext (marked_tower_sibling_ENTIRE_joint_validity_iff state loopless ret graph)
  rw [cardinality_from_listing _ (subtypeListing (markedTowerSiblingGraphsListing state loopless ret)
    (fun graph => (markedTowerSiblingState state loopless ret graph).AllMarksValid))]
  rw [selection_size_listing, flags]
  by_cases valid : state.AllMarksValid
  · rw [ite_eq_left valid]
    have all : selectionSize (markedTowerSiblingGraphsListing state loopless ret).elements
        (fun _ => state.AllMarksValid) = (markedTowerSiblingGraphsListing state loopless ret).elements.length := by
      simp [selectionSize, valid]
    rw [all]
    rw [← cardinality_from_listing ⟨markedTowerSiblingGraphsListing state loopless ret⟩
      (markedTowerSiblingGraphsListing state loopless ret)]
    exact marked_tower_sibling_ENTIRE_physical_graph_lift_product state loopless ret
  · simp [selectionSize, valid]


/-! Complete recursive hierarchy and original physical node return-state
preservation for simultaneous sibling choices. Derive transported ancestor
frames, vertex minimum signatures and entire histograms at arbitrary depth,
then restrict the exact lift product to the original valid s-core fiber. -/

theorem marked_tower_sibling_ENTIRE_physical_entry_recovered (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) (t : state.carrier) (different : t ≠ state.header) :
    markedLevelEntry (markedTowerSiblingState state loopless ret graph)
      (markedLevelLabel (markedTowerSiblingState state loopless ret graph) t) =
        markedLevelEntry state (markedLevelLabel state t) := by
  let assembled := markedTowerSiblingState state loopless ret graph
  have oldRegion := marked_level_child_fiber state t different
  have newRegion := marked_level_child_fiber assembled t different
  change (fun a => markedLevelLabel assembled a = markedLevelLabel assembled t) =
    DeletedSCC (graph.val.val) state.header t at newRegion
  rw [marked_tower_sibling_ENTIRE_actual_SCCs_recovered state loopless ret graph] at newRegion
  have regionEq : (fun a => markedLevelLabel assembled a = markedLevelLabel assembled t) =
      (fun a => markedLevelLabel state a = markedLevelLabel state t) := newRegion.trans oldRegion.symm
  have oldEntry := (marked_tower_sibling_ENTIRE_entry_partition state loopless ret graph).commonEntry
  have newEntry := (marked_level_entry_spec assembled (markedLevelLabel assembled t)).2.1
  have recoveredEntry : ∀ a b, ¬ (markedLevelLabel state a = markedLevelLabel state t) →
      markedLevelLabel state b = markedLevelLabel state t → assembled.relation a b →
      b = markedLevelEntry assembled (markedLevelLabel assembled t) := by
    intro a b outside inside edge
    exact newEntry a b (fun member => outside ((Iff.of_eq (congrFun regionEq a)).mp member))
      ((Iff.of_eq (congrFun regionEq b)).mpr inside) edge
  have newMember := (marked_level_entry_spec assembled (markedLevelLabel assembled t)).1
  have recoveredMember := (Iff.of_eq (congrFun regionEq
    (markedLevelEntry assembled (markedLevelLabel assembled t)))).mp newMember
  apply common_entry_unique (E := assembled.relation)
    (S := fun a : state.carrier => markedLevelLabel state a = markedLevelLabel state t) (fun member => different ((marked_level_root_fiber state t).mp member.symm))
    recoveredMember (assembled.strong _ _) recoveredEntry
  intro a b outside inside edge
  exact (oldEntry a b edge (fun same => outside (same.trans inside))).trans
    (congrArg (markedLevelEntry state) inside)

theorem marked_tower_sibling_ENTIRE_top_region (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) (t : state.carrier) :
    ChildRegion (graph.val.val) (fun _ => True) state.header t =
      ChildRegion state.relation (fun _ => True) state.header t := by
  have first := child_region_global_scc (E := graph.val.val)
    (S := fun _ => True) (root := state.header) (t := t) (fun _ _ outside _ _ => False.elim (outside trivial)) trivial
  have second := child_region_global_scc (E := state.relation) (S := fun _ => True)
    (root := state.header) (t := t) (fun _ _ outside _ _ => False.elim (outside trivial)) trivial
  exact first.trans ((marked_tower_sibling_ENTIRE_actual_SCCs_recovered state loopless ret graph t).trans second.symm)

theorem marked_tower_sibling_ENTIRE_top_descent_iff (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) (t e : state.carrier) (different : t ≠ state.header) :
    HierarchyDescent state.relation (fun _ => True) state.header (ChildRegion state.relation (fun _ => True) state.header t) e ↔
      HierarchyDescent (graph.val.val) (fun _ => True) state.header
        (ChildRegion state.relation (fun _ => True) state.header t) e := by
  let assembled := markedTowerSiblingState state loopless ret graph
  have oldHierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete (state.strong state.header)).mp state.headerValid
  have newHierarchy := (hierarchy_characterization assembled.vertices.elements assembled.vertices.complete (assembled.strong assembled.header)).mp assembled.headerValid
  have oldDifferent : markedLevelLabel state t ≠ markedLevelLabel state state.header :=
    fun same => different ((marked_level_root_fiber state t).mp same)
  have newDifferent : markedLevelLabel assembled t ≠ markedLevelLabel assembled assembled.header :=
    fun same => different ((marked_level_root_fiber assembled t).mp same)
  have oldCanonical := marked_level_child_original_descent state (markedLevelLabel state t) oldDifferent
  have newCanonical := marked_level_child_original_descent assembled (markedLevelLabel assembled t) newDifferent
  have oldRootRegion := child_region_global_scc (E := state.relation) (S := fun _ => True)
    (root := state.header) (t := t) (fun _ _ outside _ _ => False.elim (outside trivial)) trivial
  have oldRegion := (marked_level_child_fiber state t different).trans oldRootRegion.symm
  rw [oldRegion] at oldCanonical
  have newRegion := marked_level_child_fiber assembled t different
  change (fun a => markedLevelLabel assembled a = markedLevelLabel assembled t) =
    DeletedSCC (graph.val.val) state.header t at newRegion
  rw [marked_tower_sibling_ENTIRE_actual_SCCs_recovered state loopless ret graph] at newRegion
  have fullRegion := newRegion.trans oldRootRegion.symm
  have entryEq : markedLevelEntry assembled (markedLevelLabel assembled t) = markedLevelEntry state (markedLevelLabel state t) :=
    marked_tower_sibling_ENTIRE_physical_entry_recovered state loopless ret graph t different
  rw [fullRegion, entryEq] at newCanonical
  constructor
  · intro descent
    have same := hierarchy_descent_header_unique oldHierarchy
      (fun v _ => by simpa only [inside_true_eq] using state.strong state.header v) descent oldCanonical
    exact same.symm ▸ newCanonical
  · intro descent
    have same := hierarchy_descent_header_unique newHierarchy
      (fun v _ => by simpa only [inside_true_eq] using assembled.strong assembled.header v) descent newCanonical
    exact same.symm ▸ oldCanonical

theorem marked_tower_sibling_ENTIRE_top_internal_iff (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) (t a b : state.carrier) (different : t ≠ state.header)
    (first : ChildRegion state.relation (fun _ => True) state.header t a)
    (second : ChildRegion state.relation (fun _ => True) state.header t b) :
    state.relation a b ↔ graph.val.val a b := by
  have region := child_region_global_scc (E := state.relation) (S := fun _ => True)
    (root := state.header) (t := t) (fun _ _ outside _ _ => False.elim (outside trivial)) trivial
  rw [region] at first second
  have left := (deleted_class_iff_component different).mp first
  have right := (deleted_class_iff_component different).mp second
  exact (graph.property.1 a b (left.symm.trans right)).symm

/-- Every original recursive node retains its complete physical region
and header, with no depth bound or region-membership assumption. -/
theorem marked_tower_sibling_ENTIRE_hierarchy_iff (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) (S : state.carrier → Prop) (e : state.carrier) :
    HierarchyDescent state.relation (fun _ => True) state.header S e ↔
      HierarchyDescent (graph.val.val) (fun _ => True) state.header S e := by
  let assembled := markedTowerSiblingState state loopless ret graph
  have oldHierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete (state.strong state.header)).mp state.headerValid
  have newHierarchy := (hierarchy_characterization assembled.vertices.elements assembled.vertices.complete (assembled.strong assembled.header)).mp assembled.headerValid
  constructor
  · intro descent
    exact hierarchy_global_descent_transfer oldHierarchy newHierarchy
      (fun v _ => by simpa only [inside_true_eq] using state.strong state.header v)
      (fun t different e => (marked_tower_sibling_ENTIRE_top_descent_iff state loopless ret graph t e different).mp)
      (fun t different a b => marked_tower_sibling_ENTIRE_top_internal_iff state loopless ret graph t a b different) descent
  · intro descent
    apply hierarchy_global_descent_transfer (V := state.carrier)
      (E := graph.val.val) (F := state.relation) (h := state.header)
      newHierarchy oldHierarchy
      (fun v _ => by simpa only [inside_true_eq] using
        (marked_tower_sibling_ENTIRE_strong_and_quotient state loopless ret graph).1 state.header v) ?_ ?_ descent
    · intro t different e immediate
      change HierarchyDescent (graph.val.val) (fun _ => True) state.header
        (ChildRegion (graph.val.val) (fun _ => True) state.header t) e at immediate
      rw [marked_tower_sibling_ENTIRE_top_region state loopless ret graph] at immediate
      rw [marked_tower_sibling_ENTIRE_top_region state loopless ret graph]
      exact (marked_tower_sibling_ENTIRE_top_descent_iff state loopless ret graph t e different).mpr immediate
    · intro t different a b first second
      change ChildRegion (graph.val.val) (fun _ => True) state.header t a at first
      change ChildRegion (graph.val.val) (fun _ => True) state.header t b at second
      rw [marked_tower_sibling_ENTIRE_top_region state loopless ret graph] at first second
      exact (marked_tower_sibling_ENTIRE_top_internal_iff state loopless ret graph t a b different first second).symm

theorem marked_tower_sibling_ENTIRE_inflatable_position_iff (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) (a : state.carrier) :
    CanonicalInflatablePosition (markedTowerSiblingState state loopless ret graph) a ↔
      CanonicalInflatablePosition state a := by
  change (a ≠ state.header ∧ ¬ state.marks a ∧
    HierarchyDescent (graph.val.val) (fun _ => True) state.header (fun r => r = a) a) ↔ _
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (marked_tower_sibling_ENTIRE_hierarchy_iff state loopless ret graph (fun r => r = a) a).symm)

theorem marked_tower_sibling_ENTIRE_core_shape_iff (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) :
    CoreSelfcoreShape (markedTowerSiblingState state loopless ret graph) ↔ CoreSelfcoreShape state := by
  constructor
  · intro shape S e descent outside clean
    exact shape S e ((marked_tower_sibling_ENTIRE_hierarchy_iff state loopless ret graph S e).mp descent) outside clean
  · intro shape S e descent outside clean
    exact shape S e ((marked_tower_sibling_ENTIRE_hierarchy_iff state loopless ret graph S e).mpr descent) outside clean

/-- The entire original s-core acceptance predicate is independent of
which admissible current-level lift placement is chosen. -/
theorem marked_tower_sibling_ENTIRE_whole_core_predicate_iff (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) :
    (markedTowerSiblingState state loopless ret graph).AllMarksValid ∧
      CoreSelfcoreShape (markedTowerSiblingState state loopless ret graph) ↔
        state.AllMarksValid ∧ CoreSelfcoreShape state :=
  and_congr (marked_tower_sibling_ENTIRE_joint_validity_iff state loopless ret graph)
    (marked_tower_sibling_ENTIRE_core_shape_iff state loopless ret graph)


theorem marked_tower_sibling_original_frame_FIRST_cell (state : MarkedStrongState.{u})
    {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth) (positive : 0 < depth) :
    frame.region 1 = fun a => markedLevelLabel state a = markedLevelLabel state (frame.representative 0) := by
  have different : frame.representative 0 ≠ state.header := by
    simpa only [frame.initialHeader] using (frame.proper 0 positive).2
  have region := frame.nextRegion 0 positive
  rw [frame.initial, frame.initialHeader] at region
  have scc := child_region_global_scc (E := state.relation) (S := fun _ => True)
    (root := state.header) (t := frame.representative 0)
    (fun _ _ outside _ _ => False.elim (outside trivial)) trivial
  exact region.trans (scc.trans (marked_level_child_fiber state _ different).symm)

theorem marked_tower_sibling_original_frame_EACH_internal (state : MarkedStrongState.{u})
    (ret : Option (MarkedLevelVertex state)) (graph : MarkedTowerSiblingGraphs state ret)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth) (i : Nat)
    (positive : 0 < i) (bounded : i ≤ depth) :
    inside state.relation (frame.region i) = inside graph.val.val (frame.region i) := by
  have first := marked_tower_sibling_original_frame_FIRST_cell state frame (by omega)
  have cell : ∀ a, frame.region i a → markedLevelLabel state a = markedLevelLabel state (frame.representative 0) := by
    intro a member
    have old := tower_ancestor_frame_nested state frame 1 i (by omega) bounded a member
    exact (Iff.of_eq (congrFun first a)).mp old
  funext a b
  apply propext
  constructor
  · rintro ⟨ha, hb, edge⟩
    exact ⟨ha, hb, (graph.property.1 a b ((cell a ha).trans (cell b hb).symm)).mpr edge⟩
  · rintro ⟨ha, hb, edge⟩
    exact ⟨ha, hb, (graph.property.1 a b ((cell a ha).trans (cell b hb).symm)).mp edge⟩

theorem marked_tower_sibling_original_frame_EACH_child_region (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (i : Nat) (bounded : i < depth) :
    ChildRegion state.relation (frame.region i) (frame.header i) (frame.representative i) =
      ChildRegion graph.val.val (frame.region i) (frame.header i) (frame.representative i) := by
  by_cases zero : i = 0
  · subst i
    rw [frame.initial, frame.initialHeader]
    exact (marked_tower_sibling_ENTIRE_top_region state loopless ret graph _).symm
  · unfold ChildRegion
    rw [marked_tower_sibling_original_frame_EACH_internal state ret graph frame i (by omega) (by omega)]

noncomputable def markedTowerSiblingAncestorFrame (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) :
    TowerPhysicalAncestorFrame (markedTowerSiblingState state loopless ret graph) depth where
  region := frame.region
  header := frame.header
  representative := frame.representative
  initial := frame.initial
  initialHeader := frame.initialHeader
  proper := frame.proper
  nextRegion := by
    intro i bounded
    exact (frame.nextRegion i bounded).trans
      (marked_tower_sibling_original_frame_EACH_child_region state loopless ret graph frame i bounded)
  nextEntry := by
    intro i bounded
    exact (marked_tower_sibling_original_frame_EACH_child_region state loopless ret graph frame i bounded) ▸
      frame.nextEntry i bounded
  nextHierarchy := by
    intro i bounded
    let assembled := markedTowerSiblingState state loopless ret graph
    have root := (hierarchy_characterization assembled.vertices.elements assembled.vertices.complete
      (assembled.strong assembled.header)).mp assembled.headerValid
    have moved := (marked_tower_sibling_ENTIRE_hierarchy_iff state loopless ret graph
      (frame.region (i+1)) (frame.header (i+1))).mp
      (tower_ancestor_frame_node state frame (i+1) (by omega))
    have localNode := descent_hierarchy root moved
    rw [frame.nextRegion i bounded,
      marked_tower_sibling_original_frame_EACH_child_region state loopless ret graph frame i bounded] at localNode
    exact localNode

theorem marked_tower_sibling_ENTIRE_original_minimum_exit_preserved (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (a : state.carrier) (member : frame.region depth a) :
    towerPhysicalMinimumExit (markedTowerSiblingState state loopless ret graph)
      (markedTowerSiblingAncestorFrame state loopless ret graph frame) a = towerPhysicalMinimumExit state frame a := by
  unfold towerPhysicalMinimumExit
  apply congrArg (firstExitLayer depth)
  funext i
  unfold towerPhysicalLayerHit
  apply congrArg (fun P : Prop => decide P)
  apply propext
  have first := marked_tower_sibling_original_frame_FIRST_cell state frame (by have bound := i.isLt; omega)
  have source := tower_ancestor_frame_nested state frame 1 depth (by have bound := i.isLt; omega)
    (by omega) a member
  have sourceLabel := (Iff.of_eq (congrFun first a)).mp source
  by_cases zero : i.val = 0
  · have flags := graph.property.2.2 a
    have regions : TowerPhysicalAncestorLayer state frame i =
        fun b => markedLevelLabel state a ≠ markedLevelLabel state b := by
      funext b
      unfold TowerPhysicalAncestorLayer
      rw [zero, frame.initial, first]
      exact propext (by simp only [true_and]; rw [← sourceLabel]; exact ne_comm)
    change (∃ b, TowerPhysicalAncestorLayer state frame i b ∧ graph.val.val a b) ↔ _
    rw [regions]
    exact flags
  · have target : ∀ b, TowerPhysicalAncestorLayer state frame i b →
        markedLevelLabel state a = markedLevelLabel state b := by
      intro b layer
      have parent := tower_ancestor_frame_nested state frame 1 i.val (by omega) (by have bound := i.isLt; omega)
        b layer.1
      have label := (Iff.of_eq (congrFun first b)).mp parent
      exact sourceLabel.trans label.symm
    change (∃ b, TowerPhysicalAncestorLayer state frame i b ∧ graph.val.val a b) ↔ _
    constructor
    · rintro ⟨b, layer, edge⟩
      exact ⟨b, layer, (graph.property.1 a b (target b layer)).mp edge⟩
    · rintro ⟨b, layer, edge⟩
      exact ⟨b, layer, (graph.property.1 a b (target b layer)).mpr edge⟩

theorem marked_tower_sibling_ENTIRE_original_histogram_preserved (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) (d : Nat)
    (frame : TowerPhysicalAncestorFrame state (d+1)) (i : Fin (d+1)) :
    towerAncestorHistogram (markedTowerSiblingState state loopless ret graph) d
      (markedTowerSiblingAncestorFrame state loopless ret graph frame) i = towerAncestorHistogram state d frame i := by
  unfold towerAncestorHistogram
  change selectionSize (towerAncestorPhysicalChildren state d frame).elements
    (fun a => towerPhysicalMinimumExit (markedTowerSiblingState state loopless ret graph)
      (markedTowerSiblingAncestorFrame state loopless ret graph frame) a.val = some i) = _
  apply congrArg (selectionSize (towerAncestorPhysicalChildren state d frame).elements)
  funext a
  rw [marked_tower_sibling_ENTIRE_original_minimum_exit_preserved state loopless ret graph frame a.val a.property]

theorem marked_tower_sibling_ENTIRE_core_physical_graph_lift_product (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state)) :
    (finiteCardinality ⟨subtypeListing (markedTowerSiblingGraphsListing state loopless ret)
      (fun graph => (markedTowerSiblingState state loopless ret graph).AllMarksValid ∧
        CoreSelfcoreShape (markedTowerSiblingState state loopless ret graph))⟩ : Int) =
    if state.AllMarksValid ∧ CoreSelfcoreShape state then
      ((markedLevelVertices state).elements.map (fun q => standaloneSelfcoreLift
        (levelActualNonReturnDegree (markedLevelVertices state) (markedLevelRelation state) ret q)
        (subtypeListing (markedTowerExitSources state loopless q)
          (fun a => MarkedTowerAboveExit state loopless ret a.val)).elements.length
        (subtypeListing (markedTowerExitSources state loopless q)
          (fun a => ¬ MarkedTowerAboveExit state loopless ret a.val)).elements.length)).prod
    else 0 := by
  have flags : (fun graph : MarkedTowerSiblingGraphs state ret =>
      (markedTowerSiblingState state loopless ret graph).AllMarksValid ∧
      CoreSelfcoreShape (markedTowerSiblingState state loopless ret graph)) =
      fun _ => state.AllMarksValid ∧ CoreSelfcoreShape state := by
    funext graph
    exact propext (marked_tower_sibling_ENTIRE_whole_core_predicate_iff state loopless ret graph)
  rw [cardinality_from_listing _ (subtypeListing (markedTowerSiblingGraphsListing state loopless ret)
    (fun graph => (markedTowerSiblingState state loopless ret graph).AllMarksValid ∧
        CoreSelfcoreShape (markedTowerSiblingState state loopless ret graph)))]
  rw [selection_size_listing, flags]
  by_cases valid : state.AllMarksValid ∧ CoreSelfcoreShape state
  · rw [ite_eq_left valid]
    have all : selectionSize (markedTowerSiblingGraphsListing state loopless ret).elements
        (fun _ => state.AllMarksValid ∧ CoreSelfcoreShape state) = (markedTowerSiblingGraphsListing state loopless ret).elements.length := by
      simp [selectionSize, valid]
    rw [all]
    rw [← cardinality_from_listing ⟨markedTowerSiblingGraphsListing state loopless ret⟩
      (markedTowerSiblingGraphsListing state loopless ret)]
    exact marked_tower_sibling_ENTIRE_physical_graph_lift_product state loopless ret
  · simp [selectionSize, valid]



/-- Every genuine original nonroot node retains its entire returned graph;
this includes arbitrarily deep nodes, not just immediate sibling cells. -/
theorem marked_tower_sibling_ENTIRE_original_node_return_relation (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) (node : OriginalTowerReturnNode state) :
    returnRelation graph.val.val node.region node.entry = returnRelation state.relation node.region node.entry := by
  obtain ⟨depth, frame, region, header⟩ := tower_canonical_ancestor_frame_exists state node.descent
  have positive : 0 < depth := by
    by_cases positive : 0 < depth
    · exact positive
    have zero : depth = 0 := by omega
    have whole : node.region = fun _ => True := region.symm.trans
      ((congrArg (fun i => frame.region i) zero).trans frame.initial)
    exact False.elim (node.outsideHeader (by rw [whole]; trivial))
  have internal := marked_tower_sibling_original_frame_EACH_internal state ret graph frame depth positive (by omega)
  rw [region] at internal
  funext a b
  apply propext
  cases a with
  | none => cases b <;> exact Iff.rfl
  | some a =>
    cases b with
    | some b =>
      have iffInternal := Iff.of_eq (congrFun (congrFun internal a.val) b.val)
      exact ⟨fun edge => (iffInternal.mpr ⟨a.property, b.property, edge⟩).2.2,
        fun edge => (iffInternal.mp ⟨a.property, b.property, edge⟩).2.2⟩
    | none =>
      have member : frame.region depth a.val := region.symm ▸ a.property
      have moved := marked_tower_sibling_ENTIRE_original_minimum_exit_preserved state loopless ret graph frame a.val member
      have old := tower_physical_minimum_prefix state frame a.val depth (by omega)
      have fresh := tower_physical_minimum_prefix (markedTowerSiblingState state loopless ret graph)
        (markedTowerSiblingAncestorFrame state loopless ret graph frame) a.val depth (by omega)
      rw [moved] at fresh
      change (∃ b, ¬ node.region b ∧ graph.val.val a.val b) ↔ ∃ b, ¬ node.region b ∧ state.relation a.val b
      have result := fresh.symm.trans old
      change (∃ b, ¬ frame.region depth b ∧ graph.val.val a.val b) ↔
        ∃ b, ¬ frame.region depth b ∧ state.relation a.val b at result
      simpa only [region] using result

noncomputable def markedTowerSiblingOriginalNode (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) (node : OriginalTowerReturnNode state) :
    OriginalTowerReturnNode (markedTowerSiblingState state loopless ret graph) where
  region := node.region
  entry := node.entry
  descent := (marked_tower_sibling_ENTIRE_hierarchy_iff state loopless ret graph node.region node.entry.val).mp node.descent
  outsideHeader := node.outsideHeader

/-- Full rooted and marked physical node state equality. Strong/header
certificates are derived again from the assembled original graph. -/
theorem marked_tower_sibling_ENTIRE_original_node_state_preserved (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) (node : OriginalTowerReturnNode state) :
    (markedTowerSiblingOriginalNode state loopless ret graph node).returnState
      (markedTowerSiblingState state loopless ret graph) = node.returnState state := by
  have relations := marked_tower_sibling_ENTIRE_original_node_return_relation state loopless ret graph node
  unfold OriginalTowerReturnNode.returnState
  dsimp only [markedTowerSiblingOriginalNode, markedTowerSiblingState]
  congr 1
  funext v
  cases v <;> rfl



/-- Independent physical fiber specified by the entire original recursive
return tree, physical ancestor shots and physical vertex exit bits. -/
def MarkedTowerRecursiveReturnGraphs (state : MarkedStrongState.{u})
    (ret : Option (MarkedLevelVertex state)) :=
  {graph : SingleEntryInflationGraph (markedLevelRelation state) (markedLevelLabel state) (markedLevelEntry state) //
    Loopless graph.val ∧
    (∀ node : OriginalTowerReturnNode state,
      returnRelation graph.val node.region node.entry = returnRelation state.relation node.region node.entry) ∧
    (∀ a r, ret = some r → markedLevelLabel state a ≠ r →
      (graph.val a (markedLevelEntry state r) ↔ state.relation a (markedLevelEntry state r))) ∧
    ∀ a, (∃ b, markedLevelLabel state a ≠ markedLevelLabel state b ∧ graph.val a b) ↔
      ∃ b, markedLevelLabel state a ≠ markedLevelLabel state b ∧ state.relation a b}

noncomputable def markedTowerRecursiveReturnToSibling (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state)) (graph : MarkedTowerRecursiveReturnGraphs state ret) :
    MarkedTowerSiblingGraphs state ret := by
  refine ⟨graph.val, ?_, graph.property.2.2.1, graph.property.2.2.2⟩
  intro a b same
  by_cases root : markedLevelLabel state a = markedLevelLabel state state.header
  · have first := (marked_level_root_fiber state a).mp root
    have second := (marked_level_root_fiber state b).mp (same.symm.trans root)
    subst a
    subst b
    exact ⟨fun edge => False.elim (graph.property.1 _ edge),
      fun edge => False.elim (loopless _ edge)⟩
  · let node := originalTowerLevelChildNode state (markedLevelLabel state a) root
    have first : node.region a := rfl
    have second : node.region b := same.symm
    have equality := graph.property.2.1 node
    have coordinates := congrFun (congrFun equality (some ⟨a,first⟩)) (some ⟨b,second⟩)
    exact Iff.of_eq coordinates

noncomputable def markedTowerSiblingToRecursiveReturn (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) : MarkedTowerRecursiveReturnGraphs state ret := by
  refine ⟨graph.val, ?_, ?_, graph.property.2.1, graph.property.2.2⟩
  · intro a edge
    exact loopless a ((graph.property.1 a a rfl).mp edge)
  · exact marked_tower_sibling_ENTIRE_original_node_return_relation state loopless ret graph

 theorem marked_tower_recursive_return_physical_roundtrip (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerRecursiveReturnGraphs state ret) :
    markedTowerSiblingToRecursiveReturn state loopless ret
      (markedTowerRecursiveReturnToSibling state loopless ret graph) = graph := by
  apply Subtype.ext
  rfl

 theorem marked_tower_recursive_return_sibling_roundtrip (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerSiblingGraphs state ret) :
    markedTowerRecursiveReturnToSibling state loopless ret
      (markedTowerSiblingToRecursiveReturn state loopless ret graph) = graph := by
  apply Subtype.ext
  rfl


noncomputable def markedTowerRecursiveReturnToCells (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerRecursiveReturnGraphs state ret) :
    ∀ q, MarkedTowerPlacementData state loopless q ret :=
  markedTowerSiblingExtract state loopless ret (markedTowerSiblingGraphToData state loopless ret
    (markedTowerRecursiveReturnToSibling state loopless ret graph))

noncomputable def markedTowerCellsToRecursiveReturn (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (cells : ∀ q, MarkedTowerPlacementData state loopless q ret) :
    MarkedTowerRecursiveReturnGraphs state ret :=
  markedTowerSiblingToRecursiveReturn state loopless ret (markedTowerSiblingDataToGraph state loopless ret
    (markedTowerSiblingAssemble state loopless ret cells))

theorem marked_tower_recursive_return_ENTIRE_graph_cells_graph (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerRecursiveReturnGraphs state ret) :
    markedTowerCellsToRecursiveReturn state loopless ret
      (markedTowerRecursiveReturnToCells state loopless ret graph) = graph := by
  unfold markedTowerCellsToRecursiveReturn markedTowerRecursiveReturnToCells
  rw [marked_tower_sibling_ENTIRE_data_roundtrip, marked_tower_sibling_ENTIRE_physical_graph_roundtrip,
    marked_tower_recursive_return_physical_roundtrip]

theorem marked_tower_recursive_return_ENTIRE_cells_graph_cells (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (cells : ∀ q, MarkedTowerPlacementData state loopless q ret) :
    markedTowerRecursiveReturnToCells state loopless ret
      (markedTowerCellsToRecursiveReturn state loopless ret cells) = cells := by
  unfold markedTowerCellsToRecursiveReturn markedTowerRecursiveReturnToCells
  rw [marked_tower_recursive_return_sibling_roundtrip, marked_tower_sibling_ENTIRE_physical_data_roundtrip,
    marked_tower_sibling_ENTIRE_cells_roundtrip]

noncomputable def markedTowerRecursiveReturnGraphsListing (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state)) :
    FiniteListing (MarkedTowerRecursiveReturnGraphs state ret) :=
  listingFromCover ((markedTowerSiblingCellsListing state loopless ret).elements.map
    (markedTowerCellsToRecursiveReturn state loopless ret)) (fun graph => List.mem_map.mpr
      ⟨markedTowerRecursiveReturnToCells state loopless ret graph,
        (markedTowerSiblingCellsListing state loopless ret).complete _,
        marked_tower_recursive_return_ENTIRE_graph_cells_graph state loopless ret graph⟩)

noncomputable def markedTowerRecursiveReturnState (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerRecursiveReturnGraphs state ret) : MarkedStrongState.{u} :=
  markedTowerSiblingState state loopless ret (markedTowerRecursiveReturnToSibling state loopless ret graph)

theorem marked_tower_recursive_return_ENTIRE_physical_lift_product (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state)) :
    (finiteCardinality ⟨markedTowerRecursiveReturnGraphsListing state loopless ret⟩ : Int) =
    ((markedLevelVertices state).elements.map (fun q => standaloneSelfcoreLift
      (levelActualNonReturnDegree (markedLevelVertices state) (markedLevelRelation state) ret q)
      (subtypeListing (markedTowerExitSources state loopless q)
        (fun a => MarkedTowerAboveExit state loopless ret a.val)).elements.length
      (subtypeListing (markedTowerExitSources state loopless q)
        (fun a => ¬ MarkedTowerAboveExit state loopless ret a.val)).elements.length)).prod := by
  have count := cardinality_bijection ⟨markedTowerRecursiveReturnGraphsListing state loopless ret⟩
    ⟨markedTowerSiblingGraphsListing state loopless ret⟩
    (markedTowerRecursiveReturnToSibling state loopless ret)
    (markedTowerSiblingToRecursiveReturn state loopless ret)
    (marked_tower_recursive_return_physical_roundtrip state loopless ret)
    (marked_tower_recursive_return_sibling_roundtrip state loopless ret)
  rw [count]
  exact marked_tower_sibling_ENTIRE_physical_graph_lift_product state loopless ret

theorem marked_tower_recursive_return_ENTIRE_joint_core_predicate (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (graph : MarkedTowerRecursiveReturnGraphs state ret) :
    ((markedTowerRecursiveReturnState state loopless ret graph).AllMarksValid ∧
      CoreSelfcoreShape (markedTowerRecursiveReturnState state loopless ret graph)) ↔
    state.AllMarksValid ∧ CoreSelfcoreShape state :=
  marked_tower_sibling_ENTIRE_whole_core_predicate_iff state loopless ret
    (markedTowerRecursiveReturnToSibling state loopless ret graph)

theorem marked_tower_recursive_return_ENTIRE_valid_core_lift_product (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state)) :
    (finiteCardinality ⟨subtypeListing (markedTowerRecursiveReturnGraphsListing state loopless ret)
      (fun graph => (markedTowerRecursiveReturnState state loopless ret graph).AllMarksValid ∧
        CoreSelfcoreShape (markedTowerRecursiveReturnState state loopless ret graph))⟩ : Int) =
    if state.AllMarksValid ∧ CoreSelfcoreShape state then
      ((markedLevelVertices state).elements.map (fun q => standaloneSelfcoreLift
        (levelActualNonReturnDegree (markedLevelVertices state) (markedLevelRelation state) ret q)
        (subtypeListing (markedTowerExitSources state loopless q)
          (fun a => MarkedTowerAboveExit state loopless ret a.val)).elements.length
        (subtypeListing (markedTowerExitSources state loopless q)
          (fun a => ¬ MarkedTowerAboveExit state loopless ret a.val)).elements.length)).prod
    else 0 := by
  have flags : (fun graph : MarkedTowerRecursiveReturnGraphs state ret =>
      (markedTowerRecursiveReturnState state loopless ret graph).AllMarksValid ∧
      CoreSelfcoreShape (markedTowerRecursiveReturnState state loopless ret graph)) =
      fun _ => state.AllMarksValid ∧ CoreSelfcoreShape state := by
    funext graph
    exact propext (marked_tower_recursive_return_ENTIRE_joint_core_predicate state loopless ret graph)
  rw [cardinality_from_listing _ (subtypeListing (markedTowerRecursiveReturnGraphsListing state loopless ret)
    (fun graph => (markedTowerRecursiveReturnState state loopless ret graph).AllMarksValid ∧
        CoreSelfcoreShape (markedTowerRecursiveReturnState state loopless ret graph)))]
  rw [selection_size_listing, flags]
  by_cases valid : state.AllMarksValid ∧ CoreSelfcoreShape state
  · rw [ite_eq_left valid]
    have all : selectionSize (markedTowerRecursiveReturnGraphsListing state loopless ret).elements
        (fun _ => state.AllMarksValid ∧ CoreSelfcoreShape state) = (markedTowerRecursiveReturnGraphsListing state loopless ret).elements.length := by
      simp [selectionSize, valid]
    rw [all]
    rw [← cardinality_from_listing ⟨markedTowerRecursiveReturnGraphsListing state loopless ret⟩
      (markedTowerRecursiveReturnGraphsListing state loopless ret)]
    exact marked_tower_recursive_return_ENTIRE_physical_lift_product state loopless ret
  · simp [selectionSize, valid]




abbrev MarkedTowerVaryingGraph (state : MarkedStrongState.{u}) :=
  SingleEntryInflationGraph (markedLevelRelation state) (markedLevelLabel state) (markedLevelEntry state)

theorem marked_tower_varying_graph_strong (state : MarkedStrongState.{u})
    (graph : MarkedTowerVaryingGraph state) : Strong graph.val := by
  have restored := congrArg Subtype.val (single_entry_inflation_graph_roundtrip
    (fun q => (marked_level_entry_spec state q).1) (marked_level_relation_loopless state) graph)
  change singleEntryInflationRelation (singleEntryInflationGraphToData _ graph) = graph.val at restored
  rw [← restored]
  exact single_entry_inflation_strong _ (fun q => (marked_level_entry_spec state q).1)
    (marked_level_relation_loopless state) (marked_level_strong state)

theorem marked_tower_varying_graph_header_valid (state : MarkedStrongState.{u})
    (graph : MarkedTowerVaryingGraph state) : T1T2Collapse graph.val state.header := by
  have restored := congrArg Subtype.val (single_entry_inflation_graph_roundtrip
    (fun q => (marked_level_entry_spec state q).1) (marked_level_relation_loopless state) graph)
  change singleEntryInflationRelation (singleEntryInflationGraphToData _ graph) = graph.val at restored
  rw [← restored]
  exact single_entry_inflation_reducible _ state.vertices
    (fun q => (marked_level_entry_spec state q).1) (marked_level_relation_loopless state)
    (marked_level_strong state) state.header (fun w same => (marked_level_root_fiber state w).mp same)
    (marked_level_header_valid state)

noncomputable def markedTowerVaryingState (state : MarkedStrongState.{u})
    (graph : MarkedTowerVaryingGraph state) : MarkedStrongState.{u} where
  carrier := state.carrier
  vertices := state.vertices
  relation := graph.val
  header := state.header
  marks := state.marks
  strong := marked_tower_varying_graph_strong state graph
  headerValid := marked_tower_varying_graph_header_valid state graph

noncomputable def markedTowerVaryingReturnGraph (state : MarkedStrongState.{u})
    (first second : MarkedLevelVertex state) (different : first ≠ second)
    (graph : MarkedTowerVaryingGraph state) (q : MarkedLevelVertex state) :
    SelfcoreTowerReturnGraph (SelfcoreTowerCell (markedLevelLabel state) q)
      ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩ := by
  let S := fun a => markedLevelLabel state a = q
  let entry : {a // S a} := ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩
  have inner : ∀ a b, S a → S b → Reach (inside graph.val S) a b := by
    intro a b ha hb
    have path := graph.property.2.1 a b (ha.trans hb.symm)
    change markedLevelLabel state a = q at ha
    rw [ha] at path
    exact path
  have outside : ∃ a, ¬ S a := by
    by_cases same : q = first
    · refine ⟨markedLevelEntry state second, ?_⟩
      change markedLevelLabel state (markedLevelEntry state second) ≠ q
      rw [(marked_level_entry_spec state second).1,same]
      exact Ne.symm different
    · refine ⟨markedLevelEntry state first, ?_⟩
      change markedLevelLabel state (markedLevelEntry state first) ≠ q
      rw [(marked_level_entry_spec state first).1]
      exact Ne.symm same
  have strong : Strong (returnRelation graph.val S entry) := by
    intro a b
    cases a with
    | none => exact return_flow_from_return inner b
    | some a => exact return_flow (marked_tower_varying_graph_strong state graph) inner (Classical.choose_spec outside) b
  have valid : T1T2Collapse (returnRelation graph.val S entry) (some entry) :=
    (finite_collapse_iff_hu (returnVertices S state.vertices.elements)
      (return_vertices_complete S state.vertices.elements state.vertices.complete)
      (strong (some entry))).mpr (return_header_hu (graph.property.2.2.1 q))
  refine ⟨⟨returnRelation graph.val S entry,strong,?_,valid⟩,?_,?_⟩
  · intro a
    cases a with
    | none => exact id
    | some a => exact graph.property.1 a.val
  · intro a b
    exact (reach_induced_iff a b).mpr (inner a.val b.val a.property b.property)
  · intro a; exact Iff.rfl

def MarkedTowerVaryingReturnChoices (state : MarkedStrongState.{u}) :=
  {choices : SelfcoreTowerReturnChoices (markedLevelRelation state) (markedLevelLabel state)
      (markedLevelEntry state) (fun q => (marked_level_entry_spec state q).1) //
    ∀ q, ∀ a : SelfcoreTowerCell (markedLevelLabel state) q,
      (∃ r, selfcoreTowerReturnOutgoing choices a.val r) ↔ (choices.returns q).graph.val (some a) none}

noncomputable def markedTowerVaryingChoicesToGraph (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) : MarkedTowerVaryingGraph state :=
  singleEntryInflationDataToGraph (fun q => (marked_level_entry_spec state q).1)
    (marked_level_relation_loopless state)
    (selfcoreTowerReturnChoicesToInflationData state.vertices _ choices.val)

noncomputable def markedTowerVaryingGraphRawChoices (state : MarkedStrongState.{u})
    (first second : MarkedLevelVertex state) (different : first ≠ second)
    (graph : MarkedTowerVaryingGraph state) :
    SelfcoreTowerReturnChoices (markedLevelRelation state) (markedLevelLabel state)
      (markedLevelEntry state) (fun q => (marked_level_entry_spec state q).1) where
  returns := markedTowerVaryingReturnGraph state first second different graph
  sources := fun arc => ⟨(fun a => graph.val a.val (markedLevelEntry state arc.val.2)), by
    let data := singleEntryInflationGraphToData (fun q => (marked_level_entry_spec state q).1) graph
    obtain ⟨a,member,hit⟩ := data.outgoing_covered arc.val.1 arc.val.2 arc.property
    change markedLevelLabel state a ≠ arc.val.2 ∧ graph.val a (markedLevelEntry state arc.val.2) at hit
    exact ⟨⟨a,member⟩,hit.2⟩⟩

theorem marked_tower_varying_raw_choices_outgoing_exact (state : MarkedStrongState.{u})
    (first second : MarkedLevelVertex state) (different : first ≠ second)
    (graph : MarkedTowerVaryingGraph state) (a : state.carrier) (r : MarkedLevelVertex state) :
    selfcoreTowerReturnOutgoing (markedTowerVaryingGraphRawChoices state first second different graph) a r ↔
      markedLevelLabel state a ≠ r ∧ graph.val a (markedLevelEntry state r) := by
  constructor
  · rintro ⟨arc,member,target,hit⟩
    have separated : markedLevelLabel state a ≠ r := by
      intro same
      have arcLoop := arc.property
      rw [← member, target, same] at arcLoop
      exact (marked_level_relation_loopless state) r arcLoop
    exact ⟨separated,target ▸ hit⟩
  · rintro ⟨different,hit⟩
    have edge : markedLevelRelation state (markedLevelLabel state a) r := by
      rw [←graph.property.2.2.2.2]
      exact ⟨different,a,markedLevelEntry state r,rfl,(marked_level_entry_spec state r).1,hit⟩
    exact ⟨⟨(markedLevelLabel state a,r),edge⟩,rfl,rfl,hit⟩

noncomputable def markedTowerVaryingGraphToChoices (state : MarkedStrongState.{u})
    (first second : MarkedLevelVertex state) (different : first ≠ second)
    (graph : MarkedTowerVaryingGraph state) : MarkedTowerVaryingReturnChoices state := by
  refine ⟨markedTowerVaryingGraphRawChoices state first second different graph, ?_⟩
  intro q a
  change (∃ r, selfcoreTowerReturnOutgoing (markedTowerVaryingGraphRawChoices state first second different graph) a.val r) ↔ ∃ b, ¬ (markedLevelLabel state b = q) ∧ graph.val a.val b
  constructor
  · rintro ⟨r,hit⟩
    obtain ⟨different,edge⟩ := (marked_tower_varying_raw_choices_outgoing_exact state first second different graph a.val r).mp hit
    refine ⟨markedLevelEntry state r, ?_, edge⟩
    rw [(marked_level_entry_spec state r).1]
    exact fun equal => different (a.property.trans equal.symm)
  · rintro ⟨b,outside,edge⟩
    have separated : markedLevelLabel state a.val ≠ markedLevelLabel state b := fun same => outside (same.symm.trans a.property)
    have target := graph.property.2.2.2.1 a.val b edge separated
    refine ⟨markedLevelLabel state b, (marked_tower_varying_raw_choices_outgoing_exact state first second different graph _ _).mpr ?_⟩
    exact ⟨separated,target ▸ edge⟩


theorem marked_tower_varying_graph_choices_DATA_roundtrip (state : MarkedStrongState.{u})
    (first second : MarkedLevelVertex state) (different : first ≠ second)
    (graph : MarkedTowerVaryingGraph state) :
    selfcoreTowerReturnChoicesToInflationData state.vertices _
      (markedTowerVaryingGraphToChoices state first second different graph).val =
    singleEntryInflationGraphToData (fun q => (marked_level_entry_spec state q).1) graph := by
  apply single_entry_inflation_data_ext
  · funext a b
    apply propext
    constructor
    · rintro ⟨q,ha,hb,edge⟩
      exact ⟨ha.trans hb.symm,edge⟩
    · rintro ⟨same,edge⟩
      exact ⟨markedLevelLabel state a,rfl,same.symm,edge⟩
  · funext a r
    exact propext (marked_tower_varying_raw_choices_outgoing_exact state first second different graph a r)

theorem marked_tower_varying_ENTIRE_graph_choices_graph (state : MarkedStrongState.{u})
    (first second : MarkedLevelVertex state) (different : first ≠ second)
    (graph : MarkedTowerVaryingGraph state) :
    markedTowerVaryingChoicesToGraph state
      (markedTowerVaryingGraphToChoices state first second different graph) = graph := by
  unfold markedTowerVaryingChoicesToGraph
  rw [marked_tower_varying_graph_choices_DATA_roundtrip]
  exact single_entry_inflation_graph_roundtrip _ (marked_level_relation_loopless state) graph

theorem marked_tower_varying_assembled_ALL_return_graphs_exact (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) (q : MarkedLevelVertex state) :
    returnRelation (markedTowerVaryingChoicesToGraph state choices).val
      (fun a => markedLevelLabel state a = q)
      ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩ = (choices.val.returns q).graph.val :=
  selfcore_tower_independent_assembled_return_graph_exact state.vertices _
    (marked_level_relation_loopless state) choices.val choices.property q

theorem marked_tower_varying_assembled_ALL_source_subsets_exact (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state)
    (arc : SelfcoreTowerArc (markedLevelRelation state))
    (a : SelfcoreTowerCell (markedLevelLabel state) arc.val.1) :
    (markedTowerVaryingChoicesToGraph state choices).val a.val (markedLevelEntry state arc.val.2) ↔
    (choices.val.sources arc).val a := by
  have separated : markedLevelLabel state a.val ≠ arc.val.2 := by
    intro same
    have edge := arc.property
    rw [←a.property,same] at edge
    exact (marked_level_relation_loopless state) _ edge
  have physical := single_entry_inflation_outgoing_iff
    (selfcoreTowerReturnChoicesToInflationData state.vertices _ choices.val)
    (fun q => (marked_level_entry_spec state q).1) (marked_level_relation_loopless state) a.val arc.val.2
  change ((markedTowerVaryingChoicesToGraph state choices).val a.val (markedLevelEntry state arc.val.2) ∧
    markedLevelLabel state a.val ≠ arc.val.2) ↔ selfcoreTowerReturnOutgoing choices.val a.val arc.val.2 at physical
  apply (and_iff_left separated).symm.trans (physical.trans ?_)
  constructor
  · rintro ⟨other,ha,target,hit⟩
    have equal : other = arc := Subtype.ext (Prod.ext (ha.symm.trans a.property) target)
    cases equal
    exact hit
  · intro hit
    exact ⟨arc,a.property,rfl,hit⟩

theorem selfcore_tower_return_graph_ext {C : Type u} {root : C}
    (first second : SelfcoreTowerReturnGraph C root) (same : first.graph = second.graph) : first = second := by
  cases first
  cases second
  cases same
  rfl

theorem selfcore_tower_return_choices_ext {V : Type u} {Q : Type u}
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V} {entryIn : ∀ q, label (entry q) = q}
    (first second : SelfcoreTowerReturnChoices outer label entry entryIn)
    (returned : first.returns = second.returns) (sources : first.sources = second.sources) : first = second := by
  cases first
  cases second
  cases returned
  cases sources
  rfl

theorem marked_tower_varying_ENTIRE_choices_graph_choices (state : MarkedStrongState.{u})
    (first second : MarkedLevelVertex state) (different : first ≠ second)
    (choices : MarkedTowerVaryingReturnChoices state) :
    markedTowerVaryingGraphToChoices state first second different
      (markedTowerVaryingChoicesToGraph state choices) = choices := by
  apply Subtype.ext
  apply selfcore_tower_return_choices_ext
  · funext q
    apply selfcore_tower_return_graph_ext
    apply Subtype.ext
    exact marked_tower_varying_assembled_ALL_return_graphs_exact state choices q
  · funext arc
    apply Subtype.ext
    funext a
    exact propext (marked_tower_varying_assembled_ALL_source_subsets_exact state choices arc a)


theorem marked_tower_varying_ENTIRE_actual_SCCs_recovered (state : MarkedStrongState.{u})
    (graph : MarkedTowerVaryingGraph state) (t : state.carrier) :
    DeletedSCC graph.val state.header t = DeletedSCC state.relation state.header t := by
  let data := singleEntryInflationGraphToData (fun q => (marked_level_entry_spec state q).1) graph
  have restored := congrArg Subtype.val (single_entry_inflation_graph_roundtrip
    (fun q => (marked_level_entry_spec state q).1) (marked_level_relation_loopless state) graph)
  change singleEntryInflationRelation data = graph.val at restored
  have labels := single_entry_inflation_flat_level_ALL_component_labels_exact data
    (fun q => (marked_level_entry_spec state q).1) (markedLevelLabel state state.header)
    (fun a same => ((marked_level_root_fiber state a).mp same).trans (marked_level_entry_root state).symm)
    (marked_level_flat state)
  rw [restored,marked_level_entry_root] at labels
  funext a
  apply propext
  exact and_congr Iff.rfl ((component_eq_iff.symm.trans (labels t a)).trans component_eq_iff)

theorem marked_tower_varying_ENTIRE_physical_entry_recovered (state : MarkedStrongState.{u})
    (graph : MarkedTowerVaryingGraph state) (t : state.carrier) (different : t ≠ state.header) :
    markedLevelEntry (markedTowerVaryingState state graph)
      (markedLevelLabel (markedTowerVaryingState state graph) t) = markedLevelEntry state (markedLevelLabel state t) := by
  let assembled := markedTowerVaryingState state graph
  have oldRegion := marked_level_child_fiber state t different
  have newRegion := marked_level_child_fiber assembled t different
  change (fun a => markedLevelLabel assembled a = markedLevelLabel assembled t) = DeletedSCC graph.val state.header t at newRegion
  rw [marked_tower_varying_ENTIRE_actual_SCCs_recovered] at newRegion
  have regionEq := newRegion.trans oldRegion.symm
  have newEntry := (marked_level_entry_spec assembled (markedLevelLabel assembled t)).2.1
  have recoveredEntry : ∀ a b, ¬ (markedLevelLabel state a = markedLevelLabel state t) →
      markedLevelLabel state b = markedLevelLabel state t → assembled.relation a b →
      b = markedLevelEntry assembled (markedLevelLabel assembled t) := by
    intro a b outside inside edge
    exact newEntry a b (fun member => outside ((Iff.of_eq (congrFun regionEq a)).mp member))
      ((Iff.of_eq (congrFun regionEq b)).mpr inside) edge
  have recoveredMember := (Iff.of_eq (congrFun regionEq _)).mp
    (marked_level_entry_spec assembled (markedLevelLabel assembled t)).1
  apply common_entry_unique (E := assembled.relation)
    (S := fun a : state.carrier => markedLevelLabel state a = markedLevelLabel state t)
    (fun member => different ((marked_level_root_fiber state t).mp member.symm))
    recoveredMember (assembled.strong _ _) recoveredEntry
  intro a b outside inside edge
  exact (graph.property.2.2.2.1 a b edge (fun same => outside (same.trans inside))).trans
    (congrArg (markedLevelEntry state) inside)

noncomputable def markedTowerVaryingOriginalChildNode (state : MarkedStrongState.{u})
    (graph : MarkedTowerVaryingGraph state) (q : MarkedLevelVertex state)
    (different : q ≠ markedLevelLabel state state.header) :
    OriginalTowerReturnNode (markedTowerVaryingState state graph) := by
  let assembled := markedTowerVaryingState state graph
  let t := markedLevelEntry state q
  have ne : t ≠ state.header := marked_level_child_entry_different state q different
  have newDifferent : markedLevelLabel assembled t ≠ markedLevelLabel assembled assembled.header :=
    fun same => ne ((marked_level_root_fiber assembled t).mp same)
  have regionEq := (marked_level_child_fiber assembled t ne).trans
    ((marked_tower_varying_ENTIRE_actual_SCCs_recovered state graph t).trans (marked_level_child_fiber state t ne).symm)
  rw [(marked_level_entry_spec state q).1] at regionEq
  have entryEq := marked_tower_varying_ENTIRE_physical_entry_recovered state graph t ne
  rw [(marked_level_entry_spec state q).1] at entryEq
  have path := marked_level_child_original_descent assembled (markedLevelLabel assembled t) newDifferent
  rw [regionEq,entryEq] at path
  exact ⟨(fun a => markedLevelLabel state a = q),
    ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩,path,fun member => different member.symm⟩

theorem marked_tower_varying_ENTIRE_actual_child_return_graph (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) (q : MarkedLevelVertex state)
    (different : q ≠ markedLevelLabel state state.header) :
    ((markedTowerVaryingOriginalChildNode state (markedTowerVaryingChoicesToGraph state choices) q different).returnState
      (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices))).relation =
      (choices.val.returns q).graph.val := by
  exact marked_tower_varying_assembled_ALL_return_graphs_exact state choices q


theorem marked_tower_varying_ENTIRE_physical_nonroot_validity (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) (a : state.carrier) (different : a ≠ state.header) :
    T1T2Collapse (markedTowerVaryingChoicesToGraph state choices).val a ↔
      T1T2Collapse (markedLevelRelation state) (markedLevelLabel state a) ∧
      T1T2Collapse (choices.val.returns (markedLevelLabel state a)).graph.val (some ⟨a,rfl⟩) := by
  let outer : FlatStrongGraph (MarkedLevelVertex state) (markedLevelLabel state state.header) :=
    ⟨markedLevelRelation state,marked_level_strong state,marked_level_flat state,marked_level_relation_loopless state⟩
  exact selfcore_tower_independent_physical_mark_validity_iff state.vertices
    (fun q => (marked_level_entry_spec state q).1) (markedLevelLabel state state.header)
    (markedLevelVertices state) outer
    (fun a same => ((marked_level_root_fiber state a).mp same).trans (marked_level_entry_root state).symm)
    choices.val choices.property (markedLevelLabel state a)
    (fun same => different ((marked_level_root_fiber state a).mp same)) ⟨a,rfl⟩

theorem marked_tower_varying_ENTIRE_actual_mark_conjunction (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) :
    (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices)).AllMarksValid ↔
    ∀ a, state.marks a → a ≠ state.header →
      T1T2Collapse (markedLevelRelation state) (markedLevelLabel state a) ∧
      T1T2Collapse (choices.val.returns (markedLevelLabel state a)).graph.val (some ⟨a,rfl⟩) := by
  constructor
  · intro all a marked different
    exact (marked_tower_varying_ENTIRE_physical_nonroot_validity state choices a different).mp (all a marked)
  · intro valid a marked
    by_cases root : a = state.header
    · subst a
      exact marked_tower_varying_graph_header_valid state _
    · exact (marked_tower_varying_ENTIRE_physical_nonroot_validity state choices a root).mpr (valid a marked root)

noncomputable def markedTowerVaryingPhysicalReturnLabels (state : MarkedStrongState.{u})
    (first second : MarkedLevelVertex state) (different : first ≠ second) :
    LabelIso (MarkedTowerVaryingGraph state) (MarkedTowerVaryingReturnChoices state) where
  forward := markedTowerVaryingGraphToChoices state first second different
  backward := markedTowerVaryingChoicesToGraph state
  left_inverse := marked_tower_varying_ENTIRE_graph_choices_graph state first second different
  right_inverse := marked_tower_varying_ENTIRE_choices_graph_choices state first second different

/-- Nontrivial physical graphs supply the distinct level vertices; the
caller need not furnish a tower grammar or an arbitrary quotient roster. -/
noncomputable def markedTowerVaryingPhysicalVertexReturnLabels (state : MarkedStrongState.{u})
    (a : state.carrier) (different : a ≠ state.header) :
    LabelIso (MarkedTowerVaryingGraph state) (MarkedTowerVaryingReturnChoices state) :=
  markedTowerVaryingPhysicalReturnLabels state (markedLevelLabel state a) (markedLevelLabel state state.header)
    (fun same => different ((marked_level_root_fiber state a).mp same))



noncomputable def markedTowerVaryingChosenChildState (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) (q : MarkedLevelVertex state) : MarkedStrongState.{u} where
  carrier := Option (SelfcoreTowerCell (markedLevelLabel state) q)
  vertices := optionListing (subtypeListing state.vertices (fun a => markedLevelLabel state a = q))
  relation := (choices.val.returns q).graph.val
  header := some ⟨markedLevelEntry state q, (marked_level_entry_spec state q).1⟩
  marks := fun v => match v with
    | none => False
    | some a => state.marks a.val ∧ a ≠ ⟨markedLevelEntry state q, (marked_level_entry_spec state q).1⟩
  strong := (choices.val.returns q).graph.property.1
  headerValid := (choices.val.returns q).graph.property.2.2

theorem marked_tower_varying_ENTIRE_actual_child_marked_state (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) (q : MarkedLevelVertex state)
    (different : q ≠ markedLevelLabel state state.header) :
    (markedTowerVaryingOriginalChildNode state (markedTowerVaryingChoicesToGraph state choices) q different).returnState
      (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices)) =
        markedTowerVaryingChosenChildState state choices q := by
  have relation := marked_tower_varying_assembled_ALL_return_graphs_exact state choices q
  unfold OriginalTowerReturnNode.returnState markedTowerVaryingOriginalChildNode
    markedTowerVaryingChosenChildState
  dsimp only [markedTowerVaryingState]
  congr 1
  funext v
  cases v <;> rfl

theorem marked_tower_varying_chosen_child_ALL_marks_iff (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) (q : MarkedLevelVertex state) :
    (markedTowerVaryingChosenChildState state choices q).AllMarksValid ↔
      ∀ a : SelfcoreTowerCell (markedLevelLabel state) q, state.marks a.val →
        T1T2Collapse (choices.val.returns q).graph.val (some a) := by
  constructor
  · intro all a marked
    by_cases entry : a = ⟨markedLevelEntry state q, (marked_level_entry_spec state q).1⟩
    · exact entry.symm ▸ (choices.val.returns q).graph.property.2.2
    · exact all (some a) ⟨marked, entry⟩
  · intro all a marked
    cases a with
    | none => exact False.elim marked
    | some a => exact all a marked.1

theorem marked_tower_varying_ENTIRE_recursive_mark_conjunction (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) :
    (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices)).AllMarksValid ↔
      (∀ q, MarkedLevelRoots state q → T1T2Collapse (markedLevelRelation state) q) ∧
      (∀ q, q ≠ markedLevelLabel state state.header → MarkedLevelFatChild state q →
        (markedTowerVaryingChosenChildState state choices q).AllMarksValid) := by
  rw [marked_tower_varying_ENTIRE_actual_mark_conjunction]
  constructor
  · intro all
    constructor
    · intro q marked
      obtain ⟨a, mark, label⟩ := marked
      by_cases root : a = state.header
      · subst a
        exact label ▸ marked_level_header_valid state
      · exact label ▸ (all a mark root).1
    · intro q different fat
      apply (marked_tower_varying_chosen_child_ALL_marks_iff state choices q).mpr
      intro a marked
      have nonroot : a.val ≠ state.header := fun same => different (same ▸ a.property).symm
      have valid := (all a.val marked nonroot).2
      rcases a with ⟨a, ha⟩
      cases ha
      exact valid
  · rintro ⟨outer, children⟩ a marked different
    let q := markedLevelLabel state a
    have qDifferent : q ≠ markedLevelLabel state state.header :=
      fun same => different ((marked_level_root_fiber state a).mp same)
    refine ⟨outer q ⟨a, marked, rfl⟩, ?_⟩
    by_cases entry : a = markedLevelEntry state q
    · have same : (⟨a,rfl⟩ : SelfcoreTowerCell (markedLevelLabel state) q) =
          ⟨markedLevelEntry state q, (marked_level_entry_spec state q).1⟩ := Subtype.ext entry
      exact same.symm ▸ (choices.val.returns q).graph.property.2.2
    · have fat : MarkedLevelFatChild state q :=
        ⟨⟨a, markedLevelEntry state q, rfl, (marked_level_entry_spec state q).1, entry⟩,
          ⟨a, marked, rfl⟩⟩
      exact (marked_tower_varying_chosen_child_ALL_marks_iff state choices q).mp
        (children q qDifferent fat) ⟨a,rfl⟩ marked

noncomputable def markedTowerVaryingChosenChildBlock (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) (q : MarkedLevelVertex state)
    (different : q ≠ markedLevelLabel state state.header) :
    MarkedPeelBlock (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices)) := by
  let graph := markedTowerVaryingChoicesToGraph state choices
  let assembled := markedTowerVaryingState state graph
  have ne := marked_level_child_entry_different state q different
  have region := (marked_tower_varying_ENTIRE_actual_SCCs_recovered state graph (markedLevelEntry state q)).trans
    (marked_level_child_region state q different).symm
  have entry : ∀ a b, ¬ (markedLevelLabel state a = q) → markedLevelLabel state b = q →
      graph.val a b → b = markedLevelEntry state q := by
    intro a b outside inside edge
    exact (graph.property.2.2.2.1 a b edge (fun same => outside (same.trans inside))).trans
      (congrArg (markedLevelEntry state) inside)
  have sccEntry : ∀ a b, ¬ DeletedSCC graph.val state.header (markedLevelEntry state q) a →
      DeletedSCC graph.val state.header (markedLevelEntry state q) b → graph.val a b → b = markedLevelEntry state q := by
    rw [region]; exact entry
  refine ⟨(fun a => markedLevelLabel state a = q),
    ⟨markedLevelEntry state q, (marked_level_entry_spec state q).1⟩,
    (fun member => different member.symm), entry, ?_, ?_⟩
  · intro a b ha hb
    have path := graph.property.2.1 a b (ha.trans hb.symm)
    change markedLevelLabel state a = q at ha
    rw [ha] at path
    exact path
  · intro a b ha hb edge xs path
    apply (top_block_escape sccEntry ⟨ne, sameSCC_refl _ _⟩
      ((Iff.of_eq (congrFun region a)).mpr ha)
      (fun member => hb ((Iff.of_eq (congrFun region b)).mp member)) edge path).2

theorem marked_tower_varying_chosen_block_ENTIRE_state_exact (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) (q : MarkedLevelVertex state)
    (different : q ≠ markedLevelLabel state state.header) :
    (markedTowerVaryingChosenChildBlock state choices q different).returnState
      (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices)) =
        markedTowerVaryingChosenChildState state choices q := by
  have relation := marked_tower_varying_assembled_ALL_return_graphs_exact state choices q
  unfold MarkedPeelBlock.returnState markedTowerVaryingChosenChildBlock markedTowerVaryingChosenChildState
  dsimp only [markedTowerVaryingState]
  congr 1
  funext v
  cases v <;> rfl

theorem marked_tower_varying_chosen_child_native_physical_return (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) (q : MarkedLevelVertex state)
    (different : q ≠ markedLevelLabel state state.header) :
    MarkedLevelNativeReturnSpec (markedTowerVaryingChosenChildState state choices q)
      (some (markedLevelLabel (markedTowerVaryingChosenChildState state choices q) none)) := by
  have transport : ∀ (s t : MarkedStrongState.{u}), s = t →
      ∀ (a : s.carrier) (b : t.carrier), HEq a b →
      MarkedLevelNativeReturnSpec s (some (markedLevelLabel s a)) →
      MarkedLevelNativeReturnSpec t (some (markedLevelLabel t b)) := by
    intro s t same a b fresh valid
    cases same
    cases fresh
    exact valid
  exact transport _ _ (marked_tower_varying_chosen_block_ENTIRE_state_exact state choices q different)
    none none (HEq.refl _) (markedLevelPhysicalReturnSpec _ _)

def MarkedTowerVaryingNativeRecursiveChoices (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) : Prop :=
  LevelMarkedFlatSpec (markedLevelRelation state) (markedLevelLabel state state.header)
    (fun q => markedLevelSingletonMarks state q ∨ markedLevelChildSlots state q) none ∧
  ∀ q, q ≠ markedLevelLabel state state.header → MarkedLevelFatChild state q →
    MarkedLevelNativeTreeConditions (markedTowerVaryingChosenChildState state choices q)
      (some (markedLevelLabel (markedTowerVaryingChosenChildState state choices q) none))

theorem marked_tower_varying_ENTIRE_graph_native_recursive_choices (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) :
    (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices)).AllMarksValid ↔
      MarkedTowerVaryingNativeRecursiveChoices state choices := by
  rw [marked_tower_varying_ENTIRE_recursive_mark_conjunction]
  unfold MarkedTowerVaryingNativeRecursiveChoices
  apply and_congr (marked_level_native_spec_iff state (markedLevelRootReturnSpec state)).symm
  constructor
  · intro all q different fat
    exact (marked_level_tree_native_frame_iff _
      (marked_tower_varying_chosen_child_native_physical_return state choices q different)).mp
      ((marked_level_tree_conjunction_iff _).mp (all q different fat))
  · intro all q different fat
    exact (marked_level_tree_conjunction_iff _).mpr
      ((marked_level_tree_native_frame_iff _
        (marked_tower_varying_chosen_child_native_physical_return state choices q different)).mpr
        (all q different fat))

theorem marked_tower_varying_chosen_child_physical_rank_lt (state : MarkedStrongState.{u})
    (context : MarkedReturnContext state) (choices : MarkedTowerVaryingReturnChoices state)
    (q : MarkedLevelVertex state) (different : q ≠ markedLevelLabel state state.header)
    (fat : MarkedLevelFatChild state q) :
    (markedTowerVaryingChosenChildState state choices q).vertices.elements.length - 1 <
      state.vertices.elements.length - 1 := by
  exact marked_level_return_child_rank_lt state context q different fat

def markedTowerVaryingChosenChildReturnContext (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) (q : MarkedLevelVertex state) :
    MarkedReturnContext (markedTowerVaryingChosenChildState state choices q) where
  fresh := none
  different := by intro impossible; cases impossible
  unmarked := id
  deletedSink := by
    intro b edge
    cases b with
    | none => exact (choices.val.returns q).graph.property.2.1 none edge.2.2
    | some b =>
      have target := (choices.val.returns q).returnRow b |>.mp edge.2.2
      exact edge.2.1 (congrArg some target)

noncomputable def markedTowerVaryingENTIRENativeRecursiveLabels (state : MarkedStrongState.{u})
    (first second : MarkedLevelVertex state) (different : first ≠ second) :
    LabelIso
      {graph : MarkedTowerVaryingGraph state // (markedTowerVaryingState state graph).AllMarksValid}
      {choices : MarkedTowerVaryingReturnChoices state // MarkedTowerVaryingNativeRecursiveChoices state choices} where
  forward := fun graph => ⟨markedTowerVaryingGraphToChoices state first second different graph.val, by
    apply (marked_tower_varying_ENTIRE_graph_native_recursive_choices state _).mp
    rw [marked_tower_varying_ENTIRE_graph_choices_graph]
    exact graph.property⟩
  backward := fun choices => ⟨markedTowerVaryingChoicesToGraph state choices.val,
    (marked_tower_varying_ENTIRE_graph_native_recursive_choices state choices.val).mpr choices.property⟩
  left_inverse := fun graph => Subtype.ext
    (marked_tower_varying_ENTIRE_graph_choices_graph state first second different graph.val)
  right_inverse := fun choices => Subtype.ext
    (marked_tower_varying_ENTIRE_choices_graph_choices state first second different choices.val)



noncomputable def markedTowerVaryingIndependentOuter (state : MarkedStrongState.{u}) :
    StrongRootedGraph (MarkedLevelVertex state) (markedLevelLabel state state.header) :=
  ⟨markedLevelRelation state, marked_level_strong state, marked_level_relation_loopless state,
    marked_level_header_valid state⟩

noncomputable def markedTowerVaryingIndependentData (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) :
    SingleEntryInflationData (markedLevelRelation state) (markedLevelLabel state) (markedLevelEntry state) :=
  selfcoreTowerReturnChoicesToInflationData state.vertices _ choices.val

def MarkedTowerVaryingIndependentCoreCells (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) : Prop :=
  ∀ q, q ≠ markedLevelLabel state state.header → ∀ S e,
    HierarchyDescent (markedTowerVaryingIndependentData state choices).internal
      (fun a => markedLevelLabel state a = q) (markedLevelEntry state q) S e →
    (∀ a, S a → ¬ state.marks a) → ∃ a, S = fun b => b = a

theorem marked_tower_varying_independent_ENTIRE_physical_state (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) :
    selfcoreIndependentInflationState state.vertices (fun q => (marked_level_entry_spec state q).1)
      (markedLevelLabel state state.header) (markedTowerVaryingIndependentOuter state)
      (markedTowerVaryingIndependentData state choices) state.marks =
    markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices) := by
  unfold selfcoreIndependentInflationState markedTowerVaryingState markedTowerVaryingChoicesToGraph
    markedTowerVaryingIndependentData singleEntryInflationDataToGraph
  congr 1
  exact marked_level_entry_root state

theorem marked_tower_varying_ENTIRE_original_core_independent_cells (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) :
    CoreSelfcoreShape (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices)) ↔
      MarkedTowerVaryingIndependentCoreCells state choices := by
  rw [← marked_tower_varying_independent_ENTIRE_physical_state state choices]
  exact selfcore_independent_inflation_original_core_shape_local_cells_iff state.vertices
    (fun q => (marked_level_entry_spec state q).1) (markedLevelLabel state state.header)
    (markedTowerVaryingIndependentOuter state) (markedTowerVaryingIndependentData state choices) state.marks
    (fun a same => ((marked_level_root_fiber state a).mp same).trans (marked_level_entry_root state).symm)
    (marked_level_flat state)

def MarkedTowerVaryingNativeRecursiveCoreChoices (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) : Prop :=
  MarkedTowerVaryingNativeRecursiveChoices state choices ∧ MarkedTowerVaryingIndependentCoreCells state choices

theorem marked_tower_varying_ENTIRE_original_joint_core_native_choices (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) :
    ((markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices)).AllMarksValid ∧
      CoreSelfcoreShape (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices))) ↔
      MarkedTowerVaryingNativeRecursiveCoreChoices state choices :=
  and_congr (marked_tower_varying_ENTIRE_graph_native_recursive_choices state choices)
    (marked_tower_varying_ENTIRE_original_core_independent_cells state choices)

noncomputable def markedTowerVaryingENTIREOriginalCoreLabels (state : MarkedStrongState.{u})
    (first second : MarkedLevelVertex state) (different : first ≠ second) :
    LabelIso
      {graph : MarkedTowerVaryingGraph state //
        (markedTowerVaryingState state graph).AllMarksValid ∧ CoreSelfcoreShape (markedTowerVaryingState state graph)}
      {choices : MarkedTowerVaryingReturnChoices state // MarkedTowerVaryingNativeRecursiveCoreChoices state choices} where
  forward := fun graph => ⟨markedTowerVaryingGraphToChoices state first second different graph.val, by
    apply (marked_tower_varying_ENTIRE_original_joint_core_native_choices state _).mp
    rw [marked_tower_varying_ENTIRE_graph_choices_graph]
    exact graph.property⟩
  backward := fun choices => ⟨markedTowerVaryingChoicesToGraph state choices.val,
    (marked_tower_varying_ENTIRE_original_joint_core_native_choices state choices.val).mpr choices.property⟩
  left_inverse := fun graph => Subtype.ext
    (marked_tower_varying_ENTIRE_graph_choices_graph state first second different graph.val)
  right_inverse := fun choices => Subtype.ext
    (marked_tower_varying_ENTIRE_choices_graph_choices state first second different choices.val)

theorem marked_tower_varying_independent_ALL_unmarked_cells_singleton (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state)
    (core : MarkedTowerVaryingIndependentCoreCells state choices)
    (q : MarkedLevelVertex state) (different : q ≠ markedLevelLabel state state.header)
    (clean : ¬ MarkedLevelRoots state q) :
    ∀ a, markedLevelLabel state a = q → a = markedLevelEntry state q := by
  have allClean : ∀ a, markedLevelLabel state a = q → ¬ state.marks a :=
    fun a member marked => clean ⟨a, marked, member⟩
  obtain ⟨point, singleton⟩ := core q different (fun a => markedLevelLabel state a = q)
    (markedLevelEntry state q) .self allClean
  have entryEq := (Iff.of_eq (congrFun singleton (markedLevelEntry state q))).mp
    (marked_level_entry_spec state q).1
  intro a member
  exact ((Iff.of_eq (congrFun singleton a)).mp member).trans entryEq.symm

theorem marked_tower_varying_independent_ALL_fat_cells_marked (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state)
    (core : MarkedTowerVaryingIndependentCoreCells state choices)
    (q : MarkedLevelVertex state) (different : q ≠ markedLevelLabel state state.header)
    (fat : ∃ a b, markedLevelLabel state a = q ∧ markedLevelLabel state b = q ∧ a ≠ b) :
    MarkedLevelFatChild state q := by
  refine ⟨fat, ?_⟩
  by_cases marked : MarkedLevelRoots state q
  · exact marked
  · obtain ⟨a,b,ha,hb,ne⟩ := fat
    have singleton := marked_tower_varying_independent_ALL_unmarked_cells_singleton state choices core q different marked
    exact False.elim (ne ((singleton a ha).trans (singleton b hb).symm))

/-- Original physical nonheader vertices derive the distinct quotient slots;
no caller-supplied tower grammar or roster is needed for the core inverse. -/
noncomputable def markedTowerVaryingENTIREOriginalPhysicalCoreLabels (state : MarkedStrongState.{u})
    (a : state.carrier) (different : a ≠ state.header) :
    LabelIso
      {graph : MarkedTowerVaryingGraph state //
        (markedTowerVaryingState state graph).AllMarksValid ∧ CoreSelfcoreShape (markedTowerVaryingState state graph)}
      {choices : MarkedTowerVaryingReturnChoices state // MarkedTowerVaryingNativeRecursiveCoreChoices state choices} :=
  markedTowerVaryingENTIREOriginalCoreLabels state (markedLevelLabel state a) (markedLevelLabel state state.header)
    (fun same => different ((marked_level_root_fiber state a).mp same))



/-! Actual varying-child recursive core acceptance, including the fresh singleton. -/
def selfcoreReturnBodyRegion (P : C → Prop) : Option C → Prop
  | none => False
  | some a => P a

theorem selfcore_return_body_deleted_paths_exact (root : C) (returned : SelfcoreTowerReturnGraph C root) (a b : C) :
    Reach (deleteVertex returned.graph.val (some root)) (some a) (some b) ↔
      Reach (deleteVertex (fun a b => returned.graph.val (some a) (some b)) root) a b := by
  apply option_sink_reach_iff
  · intro q edge
    cases q with
    | none => exact returned.graph.property.2.1 none edge.2.2
    | some q => exact edge.2.1 (congrArg some ((returned.returnRow q).mp edge.2.2))
  · intro a b
    change (some a≠some root ∧ some b≠some root ∧ returned.graph.val (some a) (some b)) ↔
      (a≠root ∧ b≠root ∧ returned.graph.val (some a) (some b))
    simp only [ne_eq,Option.some.injEq]

theorem selfcore_return_body_first_child_exact (root : C) (returned : SelfcoreTowerReturnGraph C root) (t : C) :
    ChildRegion returned.graph.val (fun _ => True) (some root) (some t)=
      selfcoreReturnBodyRegion (ChildRegion (fun a b => returned.graph.val (some a) (some b)) (fun _ => True) root t) := by
  funext a
  cases a with
  | none =>
    apply propext
    constructor
    · intro member
      have sink : ∀ q,¬ deleteVertex returned.graph.val (some root) none q := by
        intro q edge
        cases q with
        | none => exact returned.graph.property.2.1 none edge.2.2
        | some q => exact edge.2.1 (congrArg some ((returned.returnRow q).mp edge.2.2))
      have path := member.2.2.2
      rw [inside_true_eq] at path
      have impossible : (some t : Option C)=none := deleted_sink_reach_eq (V := Option C) sink path
      cases impossible
    · exact False.elim
  | some a =>
    unfold ChildRegion DeletedSCC SameSCC selfcoreReturnBodyRegion
    simp only [inside_true_eq,ne_eq,Option.some.injEq,selfcore_return_body_deleted_paths_exact]

theorem selfcore_return_body_deep_child_exact (returned : Option C → Option C → Prop) (P : C → Prop) (p t : C) :
    ChildRegion returned (selfcoreReturnBodyRegion P) (some p) (some t)=
      selfcoreReturnBodyRegion (ChildRegion (fun a b => returned (some a) (some b)) P p t) := by
  funext a
  cases a with
  | none => exact propext ⟨fun member => member.1,False.elim⟩
  | some a =>
    have paths : ∀ x y,Reach (deleteVertex (inside returned (selfcoreReturnBodyRegion P)) (some p)) (some x) (some y) ↔
        Reach (deleteVertex (inside (fun a b => returned (some a) (some b)) P) p) x y := by
      intro x y
      apply option_sink_reach_iff
      · intro q edge; exact edge.2.2.1
      · intro x y
        change (some x≠some p ∧ some y≠some p ∧ P x ∧ P y ∧ returned (some x) (some y)) ↔ _
        simp only [ne_eq,Option.some.injEq]
        rfl
    apply propext
    change (P a ∧ some a≠some p ∧
      Reach (deleteVertex (inside returned (selfcoreReturnBodyRegion P)) (some p)) (some t) (some a) ∧
      Reach (deleteVertex (inside returned (selfcoreReturnBodyRegion P)) (some p)) (some a) (some t)) ↔ _
    simp only [paths,ne_eq,Option.some.injEq]
    rfl


theorem selfcore_return_body_fresh_child_exact (root : C)
    (returned : SelfcoreTowerReturnGraph C root) :
    ChildRegion returned.graph.val (fun _ => True) (some root) none = (fun a => a=none) := by
  have sink : ∀ q, ¬ deleteVertex returned.graph.val (some root) none q := by
    intro q edge
    cases q with
    | none => exact returned.graph.property.2.1 none edge.2.2
    | some q => exact edge.2.1 (congrArg some ((returned.returnRow q).mp edge.2.2))
  funext a
  apply propext
  constructor
  · intro member
    have path := member.2.2.1
    rw [inside_true_eq] at path
    exact deleted_sink_reach_eq sink path
  · intro same
    subst a
    exact ⟨trivial,(fun h => by cases h), sameSCC_refl _ none⟩

theorem selfcore_return_body_ENTIRE_hierarchy_projection
    (vertices : FiniteListing C) (root : C) (returned : SelfcoreTowerReturnGraph C root)
    (T : Option C → Prop) (e : Option C)
    (descent : HierarchyDescent returned.graph.val (fun _ => True) (some root) T e) :
    (T=(fun _ => True) ∧ e=some root) ∨
    (T=(fun a => a=none) ∧ e=none) ∨
    ∃ P p,T=selfcoreReturnBodyRegion P ∧ e=some p ∧
      HierarchyDescent (fun a b => returned.graph.val (some a) (some b)) (fun _ => True) root P p := by
  let body := selfcoreMarkedReturnBodyState vertices root returned (fun _ => False)
  have hierarchy := (hierarchy_characterization vertices.elements vertices.complete (body.strong root)).mp body.headerValid
  have extend : ∀ (R : Option C → Prop) (P : C → Prop) (p t d : C),
      HierarchyDescent body.relation (fun _ => True) root P p → P t → t≠p →
      ChildRegion returned.graph.val R (some p) (some t)=selfcoreReturnBodyRegion (ChildRegion body.relation P p t) →
      ChildRegion returned.graph.val R (some p) (some t) (some d) →
      EntryHierarchy returned.graph.val (ChildRegion returned.graph.val R (some p) (some t)) (some d) →
      HierarchyDescent body.relation (fun _ => True) root (ChildRegion body.relation P p t) d := by
    intro R P p t d previous member different region atEntry certificate
    have newParent := descent_hierarchy hierarchy previous
    have bodyEntry : ChildRegion body.relation P p t d := by
      rw [region] at atEntry
      exact atEntry
    have ports : ∀ a b, ¬ ChildRegion body.relation P p t a → ChildRegion body.relation P p t b → body.relation a b → b=d := by
      intro a b outside inside edge
      apply Option.some.inj
      apply (entry_from_child certificate) (some a) (some b)
      · rw [region]; exact outside
      · rw [region]; exact inside
      · exact edge
    cases newParent with
    | node rootIn ambient headers headersIn children =>
      have chosen := children t member different
      have outsideRoot : ¬ ChildRegion body.relation P p t root := by
        rcases descent_top_or_outside previous with ⟨same,header⟩ | absent
        · exact fun h => h.2.1 header.symm
        · exact fun h => absent h.1
      have same := common_entry_unique outsideRoot bodyEntry (body.strong root d) ports (entry_from_child chosen)
      rw [← same] at chosen
      exact .child previous member different bodyEntry chosen
  induction descent with
  | self => exact Or.inl ⟨rfl,rfl⟩
  | @child R r t d parent member different atEntry certificate ih =>
    rcases ih with ⟨same,header⟩ | ⟨same,header⟩ | ⟨P,p,same,header,previous⟩
    · subst R; subst r
      cases t with
      | none =>
        have region := selfcore_return_body_fresh_child_exact root returned
        have entry : d=none := by rw [region] at atEntry; exact atEntry
        exact Or.inr (Or.inl ⟨region,entry⟩)
      | some t =>
        have region := selfcore_return_body_first_child_exact root returned t
        cases d with
        | none => rw [region] at atEntry; exact False.elim atEntry
        | some d =>
          exact Or.inr (Or.inr ⟨_,d,region,rfl,extend _ _ root t d .self trivial
            (fun same => different (congrArg some same)) region atEntry certificate⟩)
    · subst R; subst r
      exact False.elim (different member)
    · subst R; subst r
      cases t with
      | none => exact False.elim member
      | some t =>
        have region := selfcore_return_body_deep_child_exact returned.graph.val P p t
        cases d with
        | none => rw [region] at atEntry; exact False.elim atEntry
        | some d =>
          exact Or.inr (Or.inr ⟨_,d,region,rfl,extend _ _ p t d previous member
            (fun same => different (congrArg some same)) region atEntry certificate⟩)

theorem selfcore_native_body_core_derives_actual_return_core_acceptance
    (vertices : FiniteListing C) (root : C) (returned : SelfcoreTowerReturnGraph C root) (marks : C → Prop)
    (core : CoreSelfcoreShape (selfcoreMarkedReturnBodyState vertices root returned marks)) :
    CoreSelfcoreShape (selfcoreMarkedReturnState vertices root returned marks) := by
  intro T e descent outside clean
  rcases selfcore_return_body_ENTIRE_hierarchy_projection vertices root returned T e descent with
    ⟨same,header⟩ | ⟨same,header⟩ | ⟨P,p,same,header,previous⟩
  · exact False.elim (outside (same.symm ▸ trivial))
  · exact ⟨none,same⟩
  · subst T; subst e
    have absent : ¬ P root := outside
    have subset : ∀ a,P a → a≠root := fun a member equal => absent (equal ▸ member)
    obtain ⟨a,single⟩ := core P p previous absent (by
      intro a member marked
      exact clean (some a) member ⟨marked,subset a member⟩)
    refine ⟨some a,?_⟩
    funext b
    cases b with
    | none => exact propext ⟨False.elim,fun h => by cases h⟩
    | some b => exact propext ⟨fun h => congrArg some ((Iff.of_eq (congrFun single b)).mp h),
        fun h => (Iff.of_eq (congrFun single b)).mpr (Option.some.inj h)⟩

theorem selfcore_actual_return_ENTIRE_core_iff_native_body_core
    (vertices : FiniteListing C) (root : C) (returned : SelfcoreTowerReturnGraph C root) (marks : C → Prop) :
    CoreSelfcoreShape (selfcoreMarkedReturnState vertices root returned marks) ↔
    CoreSelfcoreShape (selfcoreMarkedReturnBodyState vertices root returned marks) :=
  ⟨selfcore_actual_return_core_acceptance_derives_native_body_core vertices root returned marks,
    selfcore_native_body_core_derives_actual_return_core_acceptance vertices root returned marks⟩

theorem marked_tower_varying_independent_core_ALL_native_cells_iff
    (state : MarkedStrongState.{u}) (choices : MarkedTowerVaryingReturnChoices state) :
    MarkedTowerVaryingIndependentCoreCells state choices ↔
      (∀ q,q≠markedLevelLabel state state.header → CoreSelfcoreShape
        (selfcoreNativeInternalCellState state.vertices (fun q => (marked_level_entry_spec state q).1)
          (markedTowerVaryingIndependentData state choices) state.marks q)) ∧
      (∀ q,q≠markedLevelLabel state state.header → ¬ MarkedLevelRoots state q →
        ∀ a,markedLevelLabel state a=q → a=markedLevelEntry state q) := by
  let data := markedTowerVaryingIndependentData state choices
  let entryIn := fun q => (marked_level_entry_spec state q).1
  constructor
  · intro core
    refine ⟨?_,marked_tower_varying_independent_ALL_unmarked_cells_singleton state choices core⟩
    intro q different P e descent outside clean
    let S := fun a => markedLevelLabel state a=q
    let root : {a // S a} := ⟨markedLevelEntry state q,entryIn q⟩
    have hierarchy : EntryHierarchy data.internal S root.val := by
      apply hu_has_hierarchy_bounded state.vertices.elements state.vertices.complete state.vertices.elements.length
        state.vertices.elements S root.val (Nat.le_refl _) (fun a _ => state.vertices.complete a) root.property
      · intro a b absent member edge
        exact False.elim (absent ((data.internal_supported a b edge).trans member))
      · intro a member
        have path := data.internal_strong root.val a (root.property.trans member.symm)
        change Reach (inside data.internal (fun a => markedLevelLabel state a=q)) root.val a
        rw [show markedLevelLabel state root.val=q from root.property] at path
        exact path
      · exact data.internal_hu q
    have flow : FlowOn data.internal S root.val := by
      intro a member
      have path := data.internal_strong root.val a (root.property.trans member.symm)
      change Reach (inside data.internal (fun a => markedLevelLabel state a=q)) root.val a
      rw [show markedLevelLabel state root.val=q from root.property] at path
      exact path
    have lifted := original_native_subtype_hierarchy_descent_ambient_lift root hierarchy flow P e descent
    obtain ⟨a,single⟩ := core q different (nativeHierarchyRegionImage S P) e.val lifted (by
      intro b member marked
      obtain ⟨inCell,inside⟩ := member
      exact clean ⟨b,inCell⟩ inside marked)
    have entry := descent_header_in
      ((hierarchy_characterization (subtypeListing state.vertices S).elements (subtypeListing state.vertices S).complete
        ((selfcoreNativeInternalCellState state.vertices entryIn data state.marks q).strong root)).mp
        (selfcoreNativeInternalCellState state.vertices entryIn data state.marks q).headerValid) descent
    have chosenEq : e.val=a := (Iff.of_eq (congrFun single e.val)).mp ⟨e.property,entry⟩
    refine ⟨e,?_⟩
    funext b
    apply propext
    constructor
    · intro member
      apply Subtype.ext
      exact ((Iff.of_eq (congrFun single b.val)).mp ⟨b.property,member⟩).trans chosenEq.symm
    · intro same; exact same.symm ▸ entry
  · rintro ⟨native,wholeClean⟩
    apply (marked_tower_varying_ENTIRE_original_core_independent_cells state choices).mp
    rw [← marked_tower_varying_independent_ENTIRE_physical_state state choices]
    apply selfcore_native_recursive_cells_discharge_original_physical_core_shape state.vertices entryIn
      (markedLevelLabel state state.header) (markedTowerVaryingIndependentOuter state) data state.marks
      (fun a same => ((marked_level_root_fiber state a).mp same).trans (marked_level_entry_root state).symm)
      (marked_level_flat state) native
    intro q different clean
    exact wholeClean q different (fun ⟨a,marked,member⟩ => clean a member marked)

theorem marked_tower_varying_chosen_child_ENTIRE_core_iff_native_cell
    (state : MarkedStrongState.{u}) (choices : MarkedTowerVaryingReturnChoices state)
    (q : MarkedLevelVertex state) :
    CoreSelfcoreShape (markedTowerVaryingChosenChildState state choices q) ↔
      CoreSelfcoreShape (selfcoreNativeInternalCellState state.vertices
        (fun q => (marked_level_entry_spec state q).1)
        (markedTowerVaryingIndependentData state choices) state.marks q) := by
  have returned := selfcore_actual_return_ENTIRE_core_iff_native_body_core
    (subtypeListing state.vertices (fun a => markedLevelLabel state a=q))
    ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩
    (choices.val.returns q) (fun a => state.marks a.val)
  have same : selfcoreMarkedReturnState
      (subtypeListing state.vertices (fun a => markedLevelLabel state a=q))
      (⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩ : SelfcoreTowerCell (markedLevelLabel state) q)
      (choices.val.returns q) (fun a => state.marks a.val) = markedTowerVaryingChosenChildState state choices q := by
    unfold selfcoreMarkedReturnState markedTowerVaryingChosenChildState
    congr 1
    funext a
    cases a <;> rfl
  rw [same] at returned
  have relation : inducedRelation (markedTowerVaryingIndependentData state choices).internal
      (fun a => markedLevelLabel state a=q) = (fun a b => (choices.val.returns q).graph.val (some a) (some b)) := by
    funext a b
    exact propext (selfcore_tower_return_internal_physical_cell_iff choices.val q a b)
  apply returned.trans
  constructor <;> intro core P e descent outside clean
  · change HierarchyDescent (inducedRelation (markedTowerVaryingIndependentData state choices).internal
      (fun a => markedLevelLabel state a=q)) (fun _ => True)
      ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩ P e at descent
    rw [relation] at descent
    exact core P e descent outside clean
  · change HierarchyDescent (fun a b => (choices.val.returns q).graph.val (some a) (some b))
      (fun _ => True) ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩ P e at descent
    rw [← relation] at descent
    exact core P e descent outside clean

def MarkedTowerVaryingActualRecursiveCoreChoices (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) : Prop :=
  MarkedTowerVaryingNativeRecursiveChoices state choices ∧
  (∀ q,q≠markedLevelLabel state state.header → CoreSelfcoreShape (markedTowerVaryingChosenChildState state choices q)) ∧
  (∀ q,q≠markedLevelLabel state state.header → ¬ MarkedLevelRoots state q →
    ∀ a,markedLevelLabel state a=q → a=markedLevelEntry state q)

theorem marked_tower_varying_ENTIRE_original_joint_core_actual_recursive_choices
    (state : MarkedStrongState.{u}) (choices : MarkedTowerVaryingReturnChoices state) :
    ((markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices)).AllMarksValid ∧
      CoreSelfcoreShape (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices))) ↔
      MarkedTowerVaryingActualRecursiveCoreChoices state choices := by
  apply (marked_tower_varying_ENTIRE_original_joint_core_native_choices state choices).trans
  apply and_congr Iff.rfl
  apply (marked_tower_varying_independent_core_ALL_native_cells_iff state choices).trans
  apply and_congr _ Iff.rfl
  constructor <;> intro all q different
  · exact (marked_tower_varying_chosen_child_ENTIRE_core_iff_native_cell state choices q).mpr (all q different)
  · exact (marked_tower_varying_chosen_child_ENTIRE_core_iff_native_cell state choices q).mp (all q different)

noncomputable def markedTowerVaryingENTIREActualRecursiveCoreLabels (state : MarkedStrongState.{u})
    (first second : MarkedLevelVertex state) (different : first≠second) :
    LabelIso
      {graph : MarkedTowerVaryingGraph state //
        (markedTowerVaryingState state graph).AllMarksValid ∧ CoreSelfcoreShape (markedTowerVaryingState state graph)}
      {choices : MarkedTowerVaryingReturnChoices state // MarkedTowerVaryingActualRecursiveCoreChoices state choices} where
  forward := fun graph => ⟨markedTowerVaryingGraphToChoices state first second different graph.val,by
    apply (marked_tower_varying_ENTIRE_original_joint_core_actual_recursive_choices state _).mp
    rw [marked_tower_varying_ENTIRE_graph_choices_graph]
    exact graph.property⟩
  backward := fun choices => ⟨markedTowerVaryingChoicesToGraph state choices.val,
    (marked_tower_varying_ENTIRE_original_joint_core_actual_recursive_choices state choices.val).mpr choices.property⟩
  left_inverse := fun graph => Subtype.ext
    (marked_tower_varying_ENTIRE_graph_choices_graph state first second different graph.val)
  right_inverse := fun choices => Subtype.ext
    (marked_tower_varying_ENTIRE_choices_graph_choices state first second different choices.val)


/-! Whole original graphless physical tree extraction; reverse admissibility remains separate. -/
structure MarkedTowerPhysicalLevelFrame (C : Type u) where
  quotient : Type u
  vertices : FiniteListing quotient
  root : quotient
  owner : C → quotient
  entry : quotient → C
  entryIn : ∀ q,owner (entry q)=q
  outer : StrongRootedGraph quotient root
  flat : Acyclic (deleteVertex outer.val root)
  singletonRoot : ∀ a,owner a=root → a=entry root

def MarkedTowerPhysicalCellFat {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C)
    (q : frame.quotient) : Prop :=
  ∃ a b,frame.owner a=q ∧ frame.owner b=q ∧ a≠b

inductive MarkedTowerPhysicalTreeCode : Type u → Type (u+1) where
  | node {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C)
      (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
        {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
      (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
        MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q))) :
      MarkedTowerPhysicalTreeCode C

noncomputable def markedTowerPhysicalTreeRelation {C : Type u} :
    MarkedTowerPhysicalTreeCode C → C → C → Prop
  | .node frame sources children => fun a b =>
    (∃ q,∃ ha : frame.owner a=q,∃ hb : frame.owner b=q,∃ fat : MarkedTowerPhysicalCellFat frame q,
      markedTowerPhysicalTreeRelation (children q fat) (some ⟨a,ha⟩) (some ⟨b,hb⟩)) ∨
    (frame.owner a≠frame.owner b ∧ b=frame.entry (frame.owner b) ∧
      ∃ arc : SelfcoreTowerArc frame.outer.val,∃ ha : frame.owner a=arc.val.1,
        arc.val.2=frame.owner b ∧ (sources arc).val ⟨a,ha⟩)

def markedTowerPhysicalTreePins {C : Type u} :
    MarkedTowerPhysicalTreeCode C → C → (C → Prop) → Prop
  | .node frame _ children => fun header marks => frame.entry frame.root=header ∧
    ∀ q fat,markedTowerPhysicalTreePins (children q fat)
      (some ⟨frame.entry q,frame.entryIn q⟩)
      (fun v => match v with
        | none => False
        | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩)

noncomputable def markedTowerOriginalPhysicalLevelFrame (state : MarkedStrongState.{u}) :
    MarkedTowerPhysicalLevelFrame state.carrier where
  quotient := MarkedLevelVertex state
  vertices := markedLevelVertices state
  root := markedLevelLabel state state.header
  owner := markedLevelLabel state
  entry := markedLevelEntry state
  entryIn := fun q => (marked_level_entry_spec state q).1
  outer := markedTowerVaryingIndependentOuter state
  flat := marked_level_flat state
  singletonRoot := fun a same => ((marked_level_root_fiber state a).mp same).trans (marked_level_entry_root state).symm

noncomputable def markedTowerVaryingPhysicalTreeCode (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state)
    (children : ∀ q,MarkedTowerPhysicalCellFat (markedTowerOriginalPhysicalLevelFrame state) q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell (markedLevelLabel state) q))) :
    MarkedTowerPhysicalTreeCode state.carrier :=
  .node (markedTowerOriginalPhysicalLevelFrame state) choices.val.sources children

theorem marked_tower_varying_physical_tree_ENTIRE_relation
    (state : MarkedStrongState.{u}) (choices : MarkedTowerVaryingReturnChoices state)
    (children : ∀ q,MarkedTowerPhysicalCellFat (markedTowerOriginalPhysicalLevelFrame state) q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell (markedLevelLabel state) q)))
    (exactChildren : ∀ q fat,markedTowerPhysicalTreeRelation (children q fat)=(choices.val.returns q).graph.val) :
    markedTowerPhysicalTreeRelation (markedTowerVaryingPhysicalTreeCode state choices children)=
      (markedTowerVaryingChoicesToGraph state choices).val := by
  funext a b
  apply propext
  change ((∃ q,∃ ha : markedLevelLabel state a=q,∃ hb : markedLevelLabel state b=q,
      ∃ fat : MarkedTowerPhysicalCellFat (markedTowerOriginalPhysicalLevelFrame state) q,
      markedTowerPhysicalTreeRelation (children q fat) (some ⟨a,ha⟩) (some ⟨b,hb⟩)) ∨ _) ↔
    (selfcoreTowerReturnInternal choices.val a b ∨ _)
  apply or_congr _ Iff.rfl
  constructor
  · rintro ⟨q,ha,hb,fat,edge⟩
    have same := congrFun (congrFun (exactChildren q fat) (some ⟨a,ha⟩)) (some ⟨b,hb⟩)
    exact ⟨q,ha,hb,(Iff.of_eq same).mp edge⟩
  · rintro ⟨q,ha,hb,edge⟩
    have different : a≠b := by
      intro same
      subst b
      exact (choices.val.returns q).graph.property.2.1 (some ⟨a,ha⟩) edge
    have fat : MarkedTowerPhysicalCellFat (markedTowerOriginalPhysicalLevelFrame state) q := ⟨a,b,ha,hb,different⟩
    refine ⟨q,ha,hb,fat,?_⟩
    exact (Iff.of_eq (congrFun (congrFun (exactChildren q fat) (some ⟨a,ha⟩)) (some ⟨b,hb⟩))).mpr edge

noncomputable def markedTowerOriginalVaryingGraph (state : MarkedStrongState.{u}) (loopless : Loopless state.relation) :
    MarkedTowerVaryingGraph state :=
  ⟨state.relation,loopless,(marked_level_partition state).fibers,
    (fun q => (marked_level_entry_spec state q).2.2),(marked_level_partition state).commonEntry,rfl⟩

theorem marked_tower_original_varying_state_exact (state : MarkedStrongState.{u}) (loopless : Loopless state.relation) :
    markedTowerVaryingState state (markedTowerOriginalVaryingGraph state loopless)=state := by
  cases state
  rfl


noncomputable def markedTowerOriginalReturnChoices (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (a : state.carrier) (different : a≠state.header) :
    MarkedTowerVaryingReturnChoices state :=
  markedTowerVaryingGraphToChoices state (markedLevelLabel state a) (markedLevelLabel state state.header)
    (fun same => different ((marked_level_root_fiber state a).mp same)) (markedTowerOriginalVaryingGraph state loopless)

theorem marked_tower_original_return_choices_ENTIRE_state (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (a : state.carrier) (different : a≠state.header) :
    markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state
      (markedTowerOriginalReturnChoices state loopless a different))=state := by
  unfold markedTowerOriginalReturnChoices
  rw [marked_tower_varying_ENTIRE_graph_choices_graph]
  exact marked_tower_original_varying_state_exact state loopless

theorem marked_tower_physical_fat_cell_nonroot (state : MarkedStrongState.{u})
    (q : MarkedLevelVertex state)
    (fat : MarkedTowerPhysicalCellFat (markedTowerOriginalPhysicalLevelFrame state) q) :
    q≠markedLevelLabel state state.header := by
  intro same
  obtain ⟨a,b,ha,hb,ne⟩ := fat
  rw [same] at ha hb
  exact ne (((marked_level_root_fiber state a).mp ha).trans ((marked_level_root_fiber state b).mp hb).symm)

theorem marked_tower_original_core_physical_tree_node
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (a : state.carrier) (different : a≠state.header)
    (children : ∀ q,∀ fat : MarkedTowerPhysicalCellFat (markedTowerOriginalPhysicalLevelFrame state) q,
      ∃ code : MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell (markedLevelLabel state) q)),
        markedTowerPhysicalTreeRelation code=
          (markedTowerVaryingChosenChildState state (markedTowerOriginalReturnChoices state loopless a different) q).relation ∧
        markedTowerPhysicalTreePins code
          (markedTowerVaryingChosenChildState state (markedTowerOriginalReturnChoices state loopless a different) q).header
          (markedTowerVaryingChosenChildState state (markedTowerOriginalReturnChoices state loopless a different) q).marks) :
    ∃ code : MarkedTowerPhysicalTreeCode state.carrier,markedTowerPhysicalTreeRelation code=state.relation ∧ markedTowerPhysicalTreePins code state.header state.marks := by
  let choices := markedTowerOriginalReturnChoices state loopless a different
  let codes := fun q fat => Classical.choose (children q fat)
  refine ⟨markedTowerVaryingPhysicalTreeCode state choices codes,?_⟩
  have exactChildren : ∀ q fat,markedTowerPhysicalTreeRelation (codes q fat)=(choices.val.returns q).graph.val :=
    fun q fat => (Classical.choose_spec (children q fat)).1
  have same := marked_tower_varying_physical_tree_ENTIRE_relation state choices codes exactChildren
  have graph := congrArg Subtype.val (marked_tower_varying_ENTIRE_graph_choices_graph state
    (markedLevelLabel state a) (markedLevelLabel state state.header)
    (fun same => different ((marked_level_root_fiber state a).mp same)) (markedTowerOriginalVaryingGraph state loopless))
  refine ⟨same.trans graph,?_⟩
  change markedLevelEntry state (markedLevelLabel state state.header)=state.header ∧ _
  refine ⟨marked_level_entry_root state,?_⟩
  intro q fat
  have pins := (Classical.choose_spec (children q fat)).2
  have transport : ∀ (code : MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell (markedLevelLabel state) q)))
      (header : Option (SelfcoreTowerCell (markedLevelLabel state) q)) (first second : Option (SelfcoreTowerCell (markedLevelLabel state) q) → Prop),
      (∀ v,first v ↔ second v) → markedTowerPhysicalTreePins code header first → markedTowerPhysicalTreePins code header second := by
    intro code header first second equal valid
    have same : first=second := funext (fun v => propext (equal v))
    exact (Iff.of_eq (congrArg (markedTowerPhysicalTreePins code header) same)).mp valid
  apply transport (codes q fat) _ (markedTowerVaryingChosenChildState state choices q).marks _ _ pins
  intro v
  cases v <;> exact Iff.rfl

theorem marked_return_ENTIRE_original_joint_core_graphless_tree
    (state : MarkedStrongState.{u}) (context : MarkedReturnContext state)
    (loopless : Loopless state.relation) (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    ∃ code : MarkedTowerPhysicalTreeCode state.carrier,markedTowerPhysicalTreeRelation code=state.relation ∧ markedTowerPhysicalTreePins code state.header state.marks := by
  have build : ∀ n,∀ state : MarkedStrongState.{u},∀ context : MarkedReturnContext state,
      state.vertices.elements.length-1≤n → Loopless state.relation →
      state.AllMarksValid ∧ CoreSelfcoreShape state →
      ∃ code : MarkedTowerPhysicalTreeCode state.carrier,markedTowerPhysicalTreeRelation code=state.relation ∧ markedTowerPhysicalTreePins code state.header state.marks := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro state context bounded loopless accepted
      let choices := markedTowerOriginalReturnChoices state loopless context.fresh context.different
      have same := marked_tower_original_return_choices_ENTIRE_state state loopless context.fresh context.different
      have all : (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices)).AllMarksValid ∧
          CoreSelfcoreShape (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices)) := by
        rw [same]; exact accepted
      have independent := (marked_tower_varying_ENTIRE_original_core_independent_cells state choices).mp all.2
      have recursive := (marked_tower_varying_ENTIRE_original_joint_core_actual_recursive_choices state choices).mp all
      have validChildren := (marked_tower_varying_ENTIRE_recursive_mark_conjunction state choices).mp all.1
      apply marked_tower_original_core_physical_tree_node state loopless context.fresh context.different
      intro q fat
      have proper := marked_tower_physical_fat_cell_nonroot state q fat
      have marked := marked_tower_varying_independent_ALL_fat_cells_marked state choices independent q proper fat
      let child := markedTowerVaryingChosenChildState state choices q
      have strict := marked_tower_varying_chosen_child_physical_rank_lt state context choices q proper marked
      exact ih (child.vertices.elements.length-1) (Nat.lt_of_lt_of_le strict bounded) child
        (markedTowerVaryingChosenChildReturnContext state choices q) (Nat.le_refl _)
        (choices.val.returns q).graph.property.2.1
        ⟨validChildren.2 q proper marked,recursive.2.1 q proper⟩
  exact build (state.vertices.elements.length-1) state context (Nat.le_refl _) loopless accepted


theorem marked_ENTIRE_original_joint_core_graphless_tree
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    ∃ code : MarkedTowerPhysicalTreeCode state.carrier,markedTowerPhysicalTreeRelation code=state.relation ∧ markedTowerPhysicalTreePins code state.header state.marks := by
  by_cases nonheader : ∃ a,a≠state.header
  · obtain ⟨a,different⟩ := nonheader
    let choices := markedTowerOriginalReturnChoices state loopless a different
    have same := marked_tower_original_return_choices_ENTIRE_state state loopless a different
    have all : (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices)).AllMarksValid ∧
        CoreSelfcoreShape (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices)) := by
      rw [same]; exact accepted
    have independent := (marked_tower_varying_ENTIRE_original_core_independent_cells state choices).mp all.2
    have recursive := (marked_tower_varying_ENTIRE_original_joint_core_actual_recursive_choices state choices).mp all
    have validChildren := (marked_tower_varying_ENTIRE_recursive_mark_conjunction state choices).mp all.1
    apply marked_tower_original_core_physical_tree_node state loopless a different
    intro q fat
    have proper := marked_tower_physical_fat_cell_nonroot state q fat
    have marked := marked_tower_varying_independent_ALL_fat_cells_marked state choices independent q proper fat
    exact marked_return_ENTIRE_original_joint_core_graphless_tree
      (markedTowerVaryingChosenChildState state choices q) (markedTowerVaryingChosenChildReturnContext state choices q)
      (choices.val.returns q).graph.property.2.1 ⟨validChildren.2 q proper marked,recursive.2.1 q proper⟩
  · have singleton : ∀ a : state.carrier,a=state.header := by
      intro a
      by_cases same : a=state.header
      · exact same
      · exact False.elim (nonheader ⟨a,same⟩)
    let frame := markedTowerOriginalPhysicalLevelFrame state
    have noFat : ∀ q,¬ MarkedTowerPhysicalCellFat frame q := by
      intro q ⟨a,b,ha,hb,ne⟩
      exact ne ((singleton a).trans (singleton b).symm)
    have noArc : ∀ arc : SelfcoreTowerArc frame.outer.val,False := by
      intro arc
      have qroot : ∀ q : frame.quotient,q=frame.root := by
        intro q
        exact (frame.entryIn q).symm.trans (congrArg frame.owner (singleton (frame.entry q)))
      have same : arc.val.2=arc.val.1 := (qroot arc.val.2).trans (qroot arc.val.1).symm
      exact frame.outer.property.2.1 arc.val.1 ((Iff.of_eq (congrArg (frame.outer.val arc.val.1) same)).mp arc.property)
    let sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
        {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a} := fun arc => False.elim (noArc arc)
    let children : ∀ q,MarkedTowerPhysicalCellFat frame q →
        MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)) := fun q fat => False.elim (noFat q fat)
    refine ⟨.node frame sources children,?_⟩
    constructor
    · funext a b
      apply propext
      constructor
      · intro edge
        rcases edge with ⟨q,ha,hb,fat,_⟩ | ⟨different,_,_⟩
        · exact False.elim (noFat q fat)
        · exact False.elim (different (congrArg frame.owner ((singleton a).trans (singleton b).symm)))
      · intro edge
        have same := (singleton a).trans (singleton b).symm
        exact False.elim (loopless a (same.symm ▸ edge))
    · exact ⟨marked_level_entry_root state,fun q fat => False.elim (noFat q fat)⟩

noncomputable def markedTowerOriginalJointCoreToPhysicalTree
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) : MarkedTowerPhysicalTreeCode state.carrier :=
  Classical.choose (marked_ENTIRE_original_joint_core_graphless_tree state loopless accepted)

theorem marked_tower_original_joint_core_physical_tree_ENTIRE_graph_inverse
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    markedTowerPhysicalTreeRelation (markedTowerOriginalJointCoreToPhysicalTree state loopless accepted)=state.relation :=
  (Classical.choose_spec (marked_ENTIRE_original_joint_core_graphless_tree state loopless accepted)).1
theorem marked_tower_original_joint_core_physical_tree_ALL_header_mark_pins
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    markedTowerPhysicalTreePins (markedTowerOriginalJointCoreToPhysicalTree state loopless accepted) state.header state.marks :=
  (Classical.choose_spec (marked_ENTIRE_original_joint_core_graphless_tree state loopless accepted)).2

section PhysicalLevelNormalization
universe u v w
variable {V : Type u} {Q : Type v} {R : Type w}
open Classical

structure TowerPhysicalLevelData (V : Type u) where
  header : V
  owner : V → V
  internal : V → V → Prop
  shots : V → V → Prop

def towerPhysicalLevelRelation (code : TowerPhysicalLevelData V) (a b : V) : Prop :=
  code.internal a b ∨ code.shots a b

def towerIndependentPhysicalLevelData {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (root : Q) (data : SingleEntryInflationData outer label entry) : TowerPhysicalLevelData V where
  header := entry root
  owner := fun a => entry (label a)
  internal := data.internal
  shots := fun a b => ∃ q,b=entry q ∧ data.outgoing a q

theorem tower_independent_physical_owner_ALL_fibers_exact
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q) (a b : V) :
    entry (label a)=entry (label b) ↔ label a=label b :=
  ⟨fun same => (entryIn (label a)).symm.trans ((congrArg label same).trans (entryIn (label b))),congrArg entry⟩

theorem tower_independent_physical_level_ENTIRE_graph_inverse
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (root : Q) (loopless : Loopless outer)
    (data : SingleEntryInflationData outer label entry) :
    towerPhysicalLevelRelation (towerIndependentPhysicalLevelData root data)=singleEntryInflationRelation data := by
  funext a b
  apply propext
  constructor
  · rintro (internal | ⟨q,same,outgoing⟩)
    · exact Or.inl internal
    · subst b
      exact ((single_entry_inflation_outgoing_iff data entryIn loopless a q).mpr outgoing).1
  · rintro (internal | ⟨different,target,outgoing⟩)
    · exact Or.inl internal
    · exact Or.inr ⟨label b,target,outgoing⟩

theorem tower_independent_physical_ALL_source_shots_exact
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (root : Q) (loopless : Loopless outer)
    (data : SingleEntryInflationData outer label entry) (a b : V) :
    (towerIndependentPhysicalLevelData root data).shots a b ↔
      singleEntryInflationRelation data a b ∧ entry (label b)=b ∧ entry (label a)≠entry (label b) := by
  constructor
  · rintro ⟨q,same,outgoing⟩
    subst b
    have restored := (single_entry_inflation_outgoing_iff data entryIn loopless a q).mpr outgoing
    refine ⟨restored.1,congrArg entry (entryIn q),?_⟩
    intro same
    exact restored.2 (((tower_independent_physical_owner_ALL_fibers_exact entryIn a (entry q)).mp same).trans (entryIn q))
  · rintro ⟨edge,fixed,different⟩
    refine ⟨label b,fixed.symm,?_⟩
    apply (single_entry_inflation_outgoing_iff data entryIn loopless a (label b)).mp
    refine ⟨?_,fun same => different (congrArg entry same)⟩
    exact fixed.symm ▸ edge

theorem tower_independent_physical_ALL_entries_canonical_unique
    {outer : Q → Q → Prop} {other : R → R → Prop}
    {label : V → Q} {entry : Q → V} {tag : V → R} {port : R → V}
    (entryIn : ∀ q,label (entry q)=q) (portIn : ∀ r,tag (port r)=r)
    (root : Q) (focus : R) (data : SingleEntryInflationData outer label entry)
    (rest : SingleEntryInflationData other tag port)
    (outerLoopless : Loopless outer) (outerStrong : Strong outer)
    (singleton : ∀ a,label a=root → a=entry root)
    (otherSingleton : ∀ a,tag a=focus → a=port focus)
    (flat : Acyclic (deleteVertex outer root)) (otherFlat : Acyclic (deleteVertex other focus))
    (header : entry root=port focus) (same : singleEntryInflationRelation data=singleEntryInflationRelation rest) :
    ∀ a,entry (label a)=port (tag a) := by
  intro a
  by_cases atRoot : a=entry root
  · subst a
    rw [entryIn,header,portIn]
  · have first := single_entry_inflation_flat_level_deleted_scc_exact data entryIn root singleton flat a
    have second := single_entry_inflation_flat_level_deleted_scc_exact rest portIn focus otherSingleton otherFlat a
    have regions : (fun b => label b=label a)=(fun b => tag b=tag a) := by
      funext b
      apply propext
      constructor
      · intro member
        have outside : b≠entry root := by
          intro equal
          have ar : label a=root := member.symm.trans ((congrArg label equal).trans (entryIn root))
          exact atRoot (singleton a ar)
        have scc := (first b).mpr ⟨outside,member.symm⟩
        rw [same,header] at scc
        exact ((second b).mp scc).2.symm
      · intro member
        have outside : b≠port focus := by
          intro equal
          have ar : tag a=focus := member.symm.trans ((congrArg tag equal).trans (portIn focus))
          exact atRoot ((otherSingleton a ar).trans header.symm)
        have scc := (second b).mpr ⟨outside,member.symm⟩
        rw [← same,← header] at scc
        exact ((first b).mp scc).2.symm
    have secondEntry : label (port (tag a))=label a := by
      exact (Iff.of_eq (congrFun regions (port (tag a)))).mpr (portIn (tag a))
    have ports : ∀ x y,¬ (label x=label a) → label y=label a → singleEntryInflationRelation data x y → y=port (tag a) := by
      intro x y outside inside edge
      have absent : ¬ tag x=tag a := fun member => outside ((Iff.of_eq (congrFun regions x)).mpr member)
      have present := (Iff.of_eq (congrFun regions y)).mp inside
      rw [same] at edge
      exact (single_entry_inflation_common_entry rest x y (fun equal => absent (equal.trans present)) edge).trans (congrArg port present)
    apply common_entry_unique (E := singleEntryInflationRelation data) (S := fun b => label b=label a)
      (root := entry root) (d := entry (label a)) (e := port (tag a))
    · intro member
      exact atRoot (singleton a (member.symm.trans (entryIn root)))
    · exact entryIn (label a)
    · exact single_entry_inflation_strong data entryIn outerLoopless outerStrong _ _
    · intro x y outside inside edge
      exact (single_entry_inflation_common_entry data x y (fun equal => outside (equal.trans inside)) edge).trans (congrArg entry inside)
    · exact ports

theorem tower_independent_physical_ENTIRE_normalized_data_iff_graph
    {outer : Q → Q → Prop} {other : R → R → Prop}
    {label : V → Q} {entry : Q → V} {tag : V → R} {port : R → V}
    (entryIn : ∀ q,label (entry q)=q) (portIn : ∀ r,tag (port r)=r)
    (root : Q) (focus : R) (data : SingleEntryInflationData outer label entry)
    (rest : SingleEntryInflationData other tag port)
    (outerLoopless : Loopless outer) (otherLoopless : Loopless other) (outerStrong : Strong outer)
    (singleton : ∀ a,label a=root → a=entry root)
    (otherSingleton : ∀ a,tag a=focus → a=port focus)
    (flat : Acyclic (deleteVertex outer root)) (otherFlat : Acyclic (deleteVertex other focus))
    (header : entry root=port focus) :
    towerIndependentPhysicalLevelData root data=towerIndependentPhysicalLevelData focus rest ↔
      singleEntryInflationRelation data=singleEntryInflationRelation rest := by
  constructor
  · intro equal
    have graph := congrArg towerPhysicalLevelRelation equal
    rw [tower_independent_physical_level_ENTIRE_graph_inverse entryIn root outerLoopless data,
      tower_independent_physical_level_ENTIRE_graph_inverse portIn focus otherLoopless rest] at graph
    exact graph
  · intro same
    have owners := tower_independent_physical_ALL_entries_canonical_unique entryIn portIn root focus data rest
      outerLoopless outerStrong singleton otherSingleton flat otherFlat header same
    have internal : data.internal=rest.internal := by
      funext a b
      apply propext
      constructor
      · intro edge
        have first := (single_entry_inflation_internal_iff data a b).mpr edge
        have labelSame : tag a=tag b := (tower_independent_physical_owner_ALL_fibers_exact portIn a b).mp
          ((owners a).symm.trans ((congrArg entry first.2).trans (owners b)))
        rw [same] at first
        exact (single_entry_inflation_internal_iff rest a b).mp ⟨first.1,labelSame⟩
      · intro edge
        have second := (single_entry_inflation_internal_iff rest a b).mpr edge
        have labelSame : label a=label b := (tower_independent_physical_owner_ALL_fibers_exact entryIn a b).mp
          ((owners a).trans ((congrArg port second.2).trans (owners b).symm))
        rw [← same] at second
        exact (single_entry_inflation_internal_iff data a b).mp ⟨second.1,labelSame⟩
    have shots : (towerIndependentPhysicalLevelData root data).shots=(towerIndependentPhysicalLevelData focus rest).shots := by
      funext a b
      apply propext
      rw [tower_independent_physical_ALL_source_shots_exact entryIn root outerLoopless data,
        tower_independent_physical_ALL_source_shots_exact portIn focus otherLoopless rest]
      rw [same,owners a,owners b]
    unfold towerIndependentPhysicalLevelData
    congr 1
    exact funext owners

def towerPhysicalLevelOuter (code : TowerPhysicalLevelData V) (a b : V) : Prop :=
  ∃ source, code.owner source=a ∧ code.shots source b

theorem tower_independent_physical_ALL_owner_idempotent
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (root : Q)
    (data : SingleEntryInflationData outer label entry) (a : V) :
    (towerIndependentPhysicalLevelData root data).owner
      ((towerIndependentPhysicalLevelData root data).owner a)=
      (towerIndependentPhysicalLevelData root data).owner a :=
  congrArg entry (entryIn (label a))

theorem tower_independent_physical_ENTIRE_outer_recovery
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (root : Q)
    (data : SingleEntryInflationData outer label entry) (q r : Q) :
    towerPhysicalLevelOuter (towerIndependentPhysicalLevelData root data) (entry q) (entry r) ↔ outer q r := by
  constructor
  · rintro ⟨a,owner,t,target,outgoing⟩
    have aq : label a=q := (entryIn (label a)).symm.trans ((congrArg label owner).trans (entryIn q))
    have rt : r=t := (entryIn r).symm.trans ((congrArg label target).trans (entryIn t))
    exact aq ▸ rt.symm ▸ data.outgoing_supported a t outgoing
  · intro edge
    obtain ⟨a,aq,outgoing⟩ := data.outgoing_covered q r edge
    exact ⟨a,congrArg entry aq,r,rfl,outgoing⟩

end PhysicalLevelNormalization

section CanonicalPhysicalLevelRecovery
universe u v
variable (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
variable {Q : Type v} {outer : Q → Q → Prop} {label : state.carrier → Q} {entry : Q → state.carrier}
variable (entryIn : ∀ q,label (entry q)=q) (root : Q)
variable (data : SingleEntryInflationData outer label entry)
variable (outerLoopless : Loopless outer) (outerStrong : Strong outer)
variable (singleton : ∀ a,label a=root → a=entry root)
variable (flat : Acyclic (deleteVertex outer root))
variable (header : entry root=state.header) (same : singleEntryInflationRelation data=state.relation)

noncomputable def markedTowerCanonicalPhysicalLevelData : TowerPhysicalLevelData state.carrier :=
  towerIndependentPhysicalLevelData (markedLevelLabel state state.header) (markedTowerLevelData state loopless)

include loopless entryIn root data outerLoopless outerStrong singleton flat header same

theorem marked_tower_independent_ENTIRE_canonical_physical_data :
    towerIndependentPhysicalLevelData root data=markedTowerCanonicalPhysicalLevelData state loopless := by
  apply (tower_independent_physical_ENTIRE_normalized_data_iff_graph entryIn
    (fun q => (marked_level_entry_spec state q).1) root (markedLevelLabel state state.header)
    data (markedTowerLevelData state loopless) outerLoopless (marked_level_relation_loopless state)
    outerStrong singleton
    (fun a hit => ((marked_level_root_fiber state a).mp hit).trans (marked_level_entry_root state).symm)
    flat (marked_level_flat state) (header.trans (marked_level_entry_root state).symm)).mpr
  exact same.trans (marked_tower_original_relation_recovered state loopless).symm

theorem marked_tower_independent_ALL_canonical_physical_owners :
    ∀ a,entry (label a)=markedLevelEntry state (markedLevelLabel state a) := by
  have equal := marked_tower_independent_ENTIRE_canonical_physical_data state loopless entryIn root data
    outerLoopless outerStrong singleton flat header same
  exact fun a => congrFun (congrArg TowerPhysicalLevelData.owner equal) a

theorem marked_tower_independent_ALL_canonical_quotient_coordinates :
    ∀ a,markedLevelLabel state (entry (label a))=markedLevelLabel state a := by
  intro a
  rw [marked_tower_independent_ALL_canonical_physical_owners state loopless entryIn root data
    outerLoopless outerStrong singleton flat header same a]
  exact (marked_level_entry_spec state _).1

noncomputable def markedTowerIndependentCanonicalLevelIso : LabelIso Q (MarkedLevelVertex state) where
  forward := fun q => markedLevelLabel state (entry q)
  backward := fun r => label (markedLevelEntry state r)
  left_inverse := by
    intro q
    have equal := marked_tower_independent_ALL_canonical_physical_owners state loopless entryIn root data
      outerLoopless outerStrong singleton flat header same (entry q)
    rw [entryIn q] at equal
    exact (congrArg label equal).symm.trans (entryIn q)
  right_inverse := by
    intro r
    exact (marked_tower_independent_ALL_canonical_quotient_coordinates state loopless entryIn root data
      outerLoopless outerStrong singleton flat header same (markedLevelEntry state r)).trans
      (marked_level_entry_spec state r).1

theorem marked_tower_independent_ALL_canonical_entry_coordinates (q : Q) :
    markedLevelEntry state ((markedTowerIndependentCanonicalLevelIso state loopless entryIn root data
      outerLoopless outerStrong singleton flat header same).forward q)=entry q := by
  have equal := marked_tower_independent_ALL_canonical_physical_owners state loopless entryIn root data
    outerLoopless outerStrong singleton flat header same (entry q)
  rw [entryIn q] at equal
  exact equal.symm

theorem marked_tower_independent_ALL_canonical_source_columns (a : state.carrier) (q : Q) :
    data.outgoing a q ↔ (markedTowerLevelData state loopless).outgoing a
      ((markedTowerIndependentCanonicalLevelIso state loopless entryIn root data
        outerLoopless outerStrong singleton flat header same).forward q) := by
  rw [← single_entry_inflation_outgoing_iff data entryIn outerLoopless a q,
    marked_tower_outgoing_physical_edge]
  rw [same,marked_tower_independent_ALL_canonical_entry_coordinates state loopless entryIn root data
    outerLoopless outerStrong singleton flat header same q]
  have coords := marked_tower_independent_ALL_canonical_quotient_coordinates state loopless entryIn root data
    outerLoopless outerStrong singleton flat header same a
  have fibers : label a=q ↔ markedLevelLabel state a=markedLevelLabel state (entry q) := by
    constructor
    · intro equal
      exact coords.symm.trans (congrArg (fun t => markedLevelLabel state (entry t)) equal)
    · intro equal
      have owners := marked_tower_independent_ALL_canonical_physical_owners state loopless entryIn root data
        outerLoopless outerStrong singleton flat header same a
      have target := marked_tower_independent_ALL_canonical_entry_coordinates state loopless entryIn root data
        outerLoopless outerStrong singleton flat header same q
      have physical : entry (label a)=entry q := owners.trans ((congrArg (markedLevelEntry state) equal).trans target)
      exact (entryIn (label a)).symm.trans ((congrArg label physical).trans (entryIn q))
  change (state.relation a (entry q) ∧ label a≠q) ↔
    (markedLevelLabel state a≠markedLevelLabel state (entry q) ∧ state.relation a (entry q))
  exact and_comm.trans (and_congr (not_congr fibers) Iff.rfl)

theorem marked_tower_independent_ENTIRE_canonical_outer (q r : Q) :
    outer q r ↔ markedLevelRelation state
      ((markedTowerIndependentCanonicalLevelIso state loopless entryIn root data
        outerLoopless outerStrong singleton flat header same).forward q)
      ((markedTowerIndependentCanonicalLevelIso state loopless entryIn root data
        outerLoopless outerStrong singleton flat header same).forward r) := by
  rw [← tower_independent_physical_ENTIRE_outer_recovery entryIn root data q r]
  rw [marked_tower_independent_ENTIRE_canonical_physical_data state loopless entryIn root data
    outerLoopless outerStrong singleton flat header same]
  have eqQ := marked_tower_independent_ALL_canonical_entry_coordinates state loopless entryIn root data
    outerLoopless outerStrong singleton flat header same q
  have eqR := marked_tower_independent_ALL_canonical_entry_coordinates state loopless entryIn root data
    outerLoopless outerStrong singleton flat header same r
  rw [← eqQ,← eqR]
  exact tower_independent_physical_ENTIRE_outer_recovery (fun s => (marked_level_entry_spec state s).1)
    (markedLevelLabel state state.header) (markedTowerLevelData state loopless) _ _
theorem marked_tower_independent_ENTIRE_canonical_level_recovery :
    ∃ iso : LabelIso Q (MarkedLevelVertex state),
      iso.forward root=markedLevelLabel state state.header ∧
      (∀ a,iso.forward (label a)=markedLevelLabel state a) ∧
      (∀ q,markedLevelEntry state (iso.forward q)=entry q) ∧
      data.internal=(markedTowerLevelData state loopless).internal ∧
      (∀ a q,data.outgoing a q ↔ (markedTowerLevelData state loopless).outgoing a (iso.forward q)) ∧
      (∀ q r,outer q r ↔ markedLevelRelation state (iso.forward q) (iso.forward r)) ∧
      towerIndependentPhysicalLevelData root data=markedTowerCanonicalPhysicalLevelData state loopless := by
  let iso := markedTowerIndependentCanonicalLevelIso state loopless entryIn root data
    outerLoopless outerStrong singleton flat header same
  have normalized := marked_tower_independent_ENTIRE_canonical_physical_data state loopless entryIn root data
    outerLoopless outerStrong singleton flat header same
  refine ⟨iso,?_,?_,?_,?_,?_,?_,normalized⟩
  · exact congrArg (markedLevelLabel state) header
  · exact marked_tower_independent_ALL_canonical_quotient_coordinates state loopless entryIn root data
      outerLoopless outerStrong singleton flat header same
  · exact marked_tower_independent_ALL_canonical_entry_coordinates state loopless entryIn root data
      outerLoopless outerStrong singleton flat header same
  · exact congrArg TowerPhysicalLevelData.internal normalized
  · exact marked_tower_independent_ALL_canonical_source_columns state loopless entryIn root data
      outerLoopless outerStrong singleton flat header same
  · exact marked_tower_independent_ENTIRE_canonical_outer state loopless entryIn root data
      outerLoopless outerStrong singleton flat header same

end CanonicalPhysicalLevelRecovery

section CanonicalChildTransport
universe u v
variable (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
variable {Q : Type v} {outer : Q → Q → Prop} {label : state.carrier → Q} {entry : Q → state.carrier}
variable (entryIn : ∀ q,label (entry q)=q) (root : Q)
variable (data : SingleEntryInflationData outer label entry)
variable (outerLoopless : Loopless outer) (outerStrong : Strong outer)
variable (singleton : ∀ a,label a=root → a=entry root)
variable (flat : Acyclic (deleteVertex outer root))
variable (header : entry root=state.header) (same : singleEntryInflationRelation data=state.relation)


include loopless entryIn root data outerLoopless outerStrong singleton flat header same

theorem marked_tower_independent_ALL_canonical_cell_membership (a : state.carrier) (q : Q) :
    label a=q ↔ markedLevelLabel state a=
      (markedTowerIndependentCanonicalLevelIso state loopless entryIn root data
        outerLoopless outerStrong singleton flat header same).forward q := by
  let iso := markedTowerIndependentCanonicalLevelIso state loopless entryIn root data
    outerLoopless outerStrong singleton flat header same
  have coords := marked_tower_independent_ALL_canonical_quotient_coordinates state loopless entryIn root data
    outerLoopless outerStrong singleton flat header same a
  change iso.forward (label a)=markedLevelLabel state a at coords
  constructor
  · intro equal
    exact coords.symm.trans (congrArg iso.forward equal)
  · intro equal
    exact label_iso_injective iso (coords.trans equal)

noncomputable def markedTowerIndependentCanonicalCellIso (q : Q) :
    LabelIso (SelfcoreTowerCell label q)
      (SelfcoreTowerCell (markedLevelLabel state)
        ((markedTowerIndependentCanonicalLevelIso state loopless entryIn root data
          outerLoopless outerStrong singleton flat header same).forward q)) where
  forward := fun a => ⟨a.val,(marked_tower_independent_ALL_canonical_cell_membership state loopless entryIn root data
    outerLoopless outerStrong singleton flat header same a.val q).mp a.property⟩
  backward := fun a => ⟨a.val,(marked_tower_independent_ALL_canonical_cell_membership state loopless entryIn root data
    outerLoopless outerStrong singleton flat header same a.val q).mpr a.property⟩
  left_inverse := fun a => Subtype.ext rfl
  right_inverse := fun a => Subtype.ext rfl

noncomputable def markedTowerIndependentCanonicalChildReturnIso (q : Q) :
    GraphIso (returnRelation (singleEntryInflationRelation data) (fun a => label a=q) ⟨entry q,entryIn q⟩)
      (returnRelation state.relation
        (fun a => markedLevelLabel state a=
          (markedTowerIndependentCanonicalLevelIso state loopless entryIn root data
            outerLoopless outerStrong singleton flat header same).forward q)
        ⟨markedLevelEntry state _,(marked_level_entry_spec state _).1⟩) := by
  let cell := markedTowerIndependentCanonicalCellIso state loopless entryIn root data
    outerLoopless outerStrong singleton flat header same q
  let lifted := protectedOptionLabels cell
  refine ⟨lifted.forward,lifted.backward,lifted.left_inverse,lifted.right_inverse,?_⟩
  intro a b
  cases a with
  | none =>
    cases b with
    | none => exact Iff.rfl
    | some b =>
      change b=⟨entry q,entryIn q⟩ ↔ cell.forward b=⟨markedLevelEntry state _,_⟩
      have target := marked_tower_independent_ALL_canonical_entry_coordinates state loopless entryIn root data
        outerLoopless outerStrong singleton flat header same q
      constructor
      · intro equal
        apply Subtype.ext
        exact (congrArg Subtype.val equal).trans target.symm
      · intro equal
        apply Subtype.ext
        exact (congrArg Subtype.val equal).trans target
  | some a =>
    cases b with
    | some b =>
      change singleEntryInflationRelation data a.val b.val ↔ state.relation a.val b.val
      exact Iff.of_eq (congrFun (congrFun same a.val) b.val)
    | none =>
      change (∃ b,¬label b=q ∧ singleEntryInflationRelation data a.val b) ↔
        (∃ b,¬markedLevelLabel state b=_ ∧ state.relation a.val b)
      constructor
      · rintro ⟨b,outside,edge⟩
        exact ⟨b,fun member => outside ((marked_tower_independent_ALL_canonical_cell_membership state loopless entryIn root data
          outerLoopless outerStrong singleton flat header same b q).mpr member),
          (Iff.of_eq (congrFun (congrFun same a.val) b)).mp edge⟩
      · rintro ⟨b,outside,edge⟩
        exact ⟨b,fun member => outside ((marked_tower_independent_ALL_canonical_cell_membership state loopless entryIn root data
          outerLoopless outerStrong singleton flat header same b q).mp member),
          (Iff.of_eq (congrFun (congrFun same a.val) b)).mpr edge⟩

theorem marked_tower_independent_ALL_canonical_child_mark_pins (q : Q)
    (a : Option (SelfcoreTowerCell label q)) :
    (match a with | none => False | some b => state.marks b.val ∧ b≠⟨entry q,entryIn q⟩) ↔
    (match (markedTowerIndependentCanonicalChildReturnIso state loopless entryIn root data
      outerLoopless outerStrong singleton flat header same q).forward a with
     | none => False
     | some b => state.marks b.val ∧ b≠⟨markedLevelEntry state _,(marked_level_entry_spec state _).1⟩) := by
  cases a with
  | none => exact Iff.rfl
  | some a =>
    change (state.marks a.val ∧ a≠⟨entry q,entryIn q⟩) ↔
      (state.marks a.val ∧
        (markedTowerIndependentCanonicalCellIso state loopless entryIn root data
          outerLoopless outerStrong singleton flat header same q).forward a≠⟨markedLevelEntry state _,_⟩)
    apply and_congr Iff.rfl
    apply not_congr
    have target := marked_tower_independent_ALL_canonical_entry_coordinates state loopless entryIn root data
      outerLoopless outerStrong singleton flat header same q
    constructor
    · intro equal
      exact Subtype.ext ((congrArg Subtype.val equal).trans target.symm)
    · intro equal
      exact Subtype.ext ((congrArg Subtype.val equal).trans target)

end CanonicalChildTransport
section IndependentAssembledRecursiveLevel
universe u v
variable {V : Type u} {Q : Type v}

theorem marked_tower_independent_ASSEMBLED_entire_canonical_recursive_level
    (vertices : FiniteListing V) {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (root : Q) (outer : StrongRootedGraph Q root)
    (data : SingleEntryInflationData outer.val label entry) (marks : V → Prop)
    (singleton : ∀ a,label a=root → a=entry root) (flat : Acyclic (deleteVertex outer.val root)) :
    let state := selfcoreIndependentInflationState vertices entryIn root outer data marks
    ∃ iso : LabelIso Q (MarkedLevelVertex state),
      iso.forward root=markedLevelLabel state state.header ∧
      (∀ a,iso.forward (label a)=markedLevelLabel state a) ∧
      (∀ q,markedLevelEntry state (iso.forward q)=entry q) ∧
      data.internal=(markedTowerLevelData state (single_entry_inflation_loopless data)).internal ∧
      (∀ a q,data.outgoing a q ↔ (markedTowerLevelData state (single_entry_inflation_loopless data)).outgoing a (iso.forward q)) ∧
      (∀ q r,outer.val q r ↔ markedLevelRelation state (iso.forward q) (iso.forward r)) ∧
      ∀ q,∃ child : GraphIso
        (returnRelation (singleEntryInflationRelation data) (fun a => label a=q) ⟨entry q,entryIn q⟩)
        (returnRelation state.relation (fun a => markedLevelLabel state a=iso.forward q)
          ⟨markedLevelEntry state _,(marked_level_entry_spec state _).1⟩),
        child.forward none=none ∧
        child.forward (some ⟨entry q,entryIn q⟩)=some ⟨markedLevelEntry state _,(marked_level_entry_spec state _).1⟩ ∧
        ∀ a,
          (match a with | none => False | some b => marks b.val ∧ b≠⟨entry q,entryIn q⟩) ↔
          (match child.forward a with | none => False | some b => marks b.val ∧ b≠⟨markedLevelEntry state _,(marked_level_entry_spec state _).1⟩) := by
  let state := selfcoreIndependentInflationState vertices entryIn root outer data marks
  let loopless : Loopless state.relation := single_entry_inflation_loopless data
  let iso := markedTowerIndependentCanonicalLevelIso state loopless entryIn root data
    outer.property.2.1 outer.property.1 singleton flat rfl rfl
  have normalized := marked_tower_independent_ENTIRE_canonical_physical_data state loopless entryIn root data
    outer.property.2.1 outer.property.1 singleton flat rfl rfl
  refine ⟨iso,?_,?_,?_,?_,?_,?_,?_⟩
  · rfl
  · exact marked_tower_independent_ALL_canonical_quotient_coordinates state loopless entryIn root data
      outer.property.2.1 outer.property.1 singleton flat rfl rfl
  · exact marked_tower_independent_ALL_canonical_entry_coordinates state loopless entryIn root data
      outer.property.2.1 outer.property.1 singleton flat rfl rfl
  · exact congrArg TowerPhysicalLevelData.internal normalized
  · exact marked_tower_independent_ALL_canonical_source_columns state loopless entryIn root data
      outer.property.2.1 outer.property.1 singleton flat rfl rfl
  · exact marked_tower_independent_ENTIRE_canonical_outer state loopless entryIn root data
      outer.property.2.1 outer.property.1 singleton flat rfl rfl
  · intro q
    let child := markedTowerIndependentCanonicalChildReturnIso state loopless entryIn root data
      outer.property.2.1 outer.property.1 singleton flat rfl rfl q
    refine ⟨child,rfl,?_,?_⟩
    · apply congrArg some
      apply Subtype.ext
      exact (marked_tower_independent_ALL_canonical_entry_coordinates state loopless entryIn root data
        outer.property.2.1 outer.property.1 singleton flat rfl rfl q).symm
    · intro a
      cases a with
      | none => exact Iff.rfl
      | some a =>
        exact marked_tower_independent_ALL_canonical_child_mark_pins state loopless entryIn root data
          outer.property.2.1 outer.property.1 singleton flat rfl rfl q (some a)
end IndependentAssembledRecursiveLevel


section PhysicalRecursiveCoordinateTransport
universe u
variable {C D : Type u}

noncomputable def markedTowerPhysicalFrameRelabel (labels : LabelIso C D)
    (frame : MarkedTowerPhysicalLevelFrame C) : MarkedTowerPhysicalLevelFrame D where
  quotient := frame.quotient
  vertices := frame.vertices
  root := frame.root
  owner := fun a => frame.owner (labels.backward a)
  entry := fun q => labels.forward (frame.entry q)
  entryIn := by intro q; rw [labels.left_inverse]; exact frame.entryIn q
  outer := frame.outer
  flat := frame.flat
  singletonRoot := by
    intro a member
    exact (labels.right_inverse a).symm.trans (congrArg labels.forward (frame.singletonRoot _ member))

def markedTowerPhysicalCellRelabel (labels : LabelIso C D)
    (frame : MarkedTowerPhysicalLevelFrame C) (q : frame.quotient) :
    LabelIso (SelfcoreTowerCell frame.owner q)
      (SelfcoreTowerCell (markedTowerPhysicalFrameRelabel labels frame).owner q) where
  forward := fun a => ⟨labels.forward a.val,by change frame.owner (labels.backward (labels.forward a.val))=q; rw [labels.left_inverse]; exact a.property⟩
  backward := fun a => ⟨labels.backward a.val,a.property⟩
  left_inverse := fun a => Subtype.ext (labels.left_inverse a.val)
  right_inverse := fun a => Subtype.ext (labels.right_inverse a.val)

theorem marked_tower_physical_frame_relabel_fat_iff (labels : LabelIso C D)
    (frame : MarkedTowerPhysicalLevelFrame C) (q : frame.quotient) :
    MarkedTowerPhysicalCellFat frame q ↔ MarkedTowerPhysicalCellFat (markedTowerPhysicalFrameRelabel labels frame) q := by
  constructor
  · rintro ⟨a,b,ha,hb,different⟩
    refine ⟨labels.forward a,labels.forward b,?_,?_,fun same => different (label_iso_injective labels same)⟩
    · change frame.owner (labels.backward (labels.forward a))=q; rw [labels.left_inverse]; exact ha
    · change frame.owner (labels.backward (labels.forward b))=q; rw [labels.left_inverse]; exact hb
  · rintro ⟨a,b,ha,hb,different⟩
    refine ⟨labels.backward a,labels.backward b,ha,hb,?_⟩
    intro same
    exact different ((labels.right_inverse a).symm.trans ((congrArg labels.forward same).trans (labels.right_inverse b)))

noncomputable def markedTowerPhysicalTreeRelabel {C : Type u} (code : MarkedTowerPhysicalTreeCode C)
    {D : Type u} (labels : LabelIso C D) : MarkedTowerPhysicalTreeCode D :=
  match code with
  | .node frame sources children =>
    .node (markedTowerPhysicalFrameRelabel labels frame)
      (fun arc => ⟨fun a => (sources arc).val ((markedTowerPhysicalCellRelabel labels frame arc.val.1).backward a),by
        obtain ⟨a,member⟩ := (sources arc).property
        refine ⟨(markedTowerPhysicalCellRelabel labels frame arc.val.1).forward a,?_⟩
        change (sources arc).val ((markedTowerPhysicalCellRelabel labels frame arc.val.1).backward
          ((markedTowerPhysicalCellRelabel labels frame arc.val.1).forward a))
        exact ((markedTowerPhysicalCellRelabel labels frame arc.val.1).left_inverse a).symm ▸ member⟩)
      (fun q fat => markedTowerPhysicalTreeRelabel
        (children q ((marked_tower_physical_frame_relabel_fat_iff labels frame q).mpr fat))
        (protectedOptionLabels (markedTowerPhysicalCellRelabel labels frame q)))

theorem marked_tower_physical_tree_relabel_ENTIRE_relation
    {C : Type u} (code : MarkedTowerPhysicalTreeCode C) {D : Type u}
    (labels : LabelIso C D) (a b : C) :
    markedTowerPhysicalTreeRelation (markedTowerPhysicalTreeRelabel code labels)
      (labels.forward a) (labels.forward b) ↔ markedTowerPhysicalTreeRelation code a b := by
  induction code generalizing D with
  | node frame sources children ih =>
    change ((∃ q, ∃ ha : frame.owner (labels.backward (labels.forward a))=q,
      ∃ hb : frame.owner (labels.backward (labels.forward b))=q,
      ∃ fat : MarkedTowerPhysicalCellFat (markedTowerPhysicalFrameRelabel labels frame) q,
      markedTowerPhysicalTreeRelation
        (markedTowerPhysicalTreeRelabel (children q ((marked_tower_physical_frame_relabel_fat_iff labels frame q).mpr fat))
          (protectedOptionLabels (markedTowerPhysicalCellRelabel labels frame q)))
        (some ⟨labels.forward a,ha⟩) (some ⟨labels.forward b,hb⟩)) ∨ _) ↔ _
    simp only [labels.left_inverse]
    apply or_congr
    · constructor
      · rintro ⟨q,ha,hb,fat,edge⟩
        refine ⟨q,ha,hb,(marked_tower_physical_frame_relabel_fat_iff labels frame q).mpr fat,?_⟩
        exact (ih q _ (protectedOptionLabels (markedTowerPhysicalCellRelabel labels frame q))
          (some ⟨a,ha⟩) (some ⟨b,hb⟩)).mp edge
      · rintro ⟨q,ha,hb,fat,edge⟩
        refine ⟨q,ha,hb,(marked_tower_physical_frame_relabel_fat_iff labels frame q).mp fat,?_⟩
        exact (ih q _ (protectedOptionLabels (markedTowerPhysicalCellRelabel labels frame q))
          (some ⟨a,ha⟩) (some ⟨b,hb⟩)).mpr edge
    · simp only [markedTowerPhysicalFrameRelabel,markedTowerPhysicalCellRelabel,labels.left_inverse]
      constructor
      · rintro ⟨different,entry,arc,ha,target,member⟩
        exact ⟨different,label_iso_injective labels entry,arc,ha,target,member⟩
      · rintro ⟨different,entry,arc,ha,target,member⟩
        exact ⟨different,congrArg labels.forward entry,arc,ha,target,member⟩

theorem marked_tower_physical_tree_relabel_ENTIRE_pins
    {C : Type u} (code : MarkedTowerPhysicalTreeCode C) {D : Type u}
    (labels : LabelIso C D) (header : C) (marks : C → Prop) (newMarks : D → Prop)
    (sameMarks : ∀ a,newMarks (labels.forward a) ↔ marks a) :
    markedTowerPhysicalTreePins (markedTowerPhysicalTreeRelabel code labels)
      (labels.forward header) newMarks ↔ markedTowerPhysicalTreePins code header marks := by
  induction code generalizing D with
  | node frame sources children ih =>
    change (labels.forward (frame.entry frame.root)=labels.forward header ∧ _) ↔ (_ ∧ _)
    apply and_congr
    · exact ⟨label_iso_injective labels,congrArg labels.forward⟩
    · constructor
      · intro pins q fat
        let newFat := (marked_tower_physical_frame_relabel_fat_iff labels frame q).mp fat
        have law := ih q fat (protectedOptionLabels (markedTowerPhysicalCellRelabel labels frame q))
          (some ⟨frame.entry q,frame.entryIn q⟩)
          (fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩)
          (fun v => match v with | none => False | some a => newMarks a.val ∧ a≠⟨labels.forward (frame.entry q),(markedTowerPhysicalFrameRelabel labels frame).entryIn q⟩)
          (by
            intro v
            cases v with
            | none => exact Iff.rfl
            | some a =>
              change (newMarks (labels.forward a.val) ∧
                (markedTowerPhysicalCellRelabel labels frame q).forward a≠
                  (markedTowerPhysicalCellRelabel labels frame q).forward ⟨frame.entry q,frame.entryIn q⟩) ↔ _
              apply and_congr (sameMarks a.val)
              exact not_congr ⟨label_iso_injective _,congrArg _⟩)
        apply law.mp
        apply Eq.mp _ (pins q newFat)
        congr 1
        funext v
        cases v <;> rfl
      · intro pins q fat
        let oldFat := (marked_tower_physical_frame_relabel_fat_iff labels frame q).mpr fat
        have law := ih q oldFat (protectedOptionLabels (markedTowerPhysicalCellRelabel labels frame q))
          (some ⟨frame.entry q,frame.entryIn q⟩)
          (fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩)
          (fun v => match v with | none => False | some a => newMarks a.val ∧ a≠⟨labels.forward (frame.entry q),(markedTowerPhysicalFrameRelabel labels frame).entryIn q⟩)
          (by
            intro v
            cases v with
            | none => exact Iff.rfl
            | some a =>
              change (newMarks (labels.forward a.val) ∧
                (markedTowerPhysicalCellRelabel labels frame q).forward a≠
                  (markedTowerPhysicalCellRelabel labels frame q).forward ⟨frame.entry q,frame.entryIn q⟩) ↔ _
              apply and_congr (sameMarks a.val)
              exact not_congr ⟨label_iso_injective _,congrArg _⟩)
        have original := pins q oldFat
        have result := law.mpr (Eq.mp (by congr 1; funext v; cases v <;> rfl) original)
        apply Eq.mp _ result
        congr 1
        funext v
        cases v <;> rfl

noncomputable def markedTowerPhysicalTreeRelabelGraphIso
    {C : Type u} (code : MarkedTowerPhysicalTreeCode C) {D : Type u} (labels : LabelIso C D) :
    GraphIso (markedTowerPhysicalTreeRelation code)
      (markedTowerPhysicalTreeRelation (markedTowerPhysicalTreeRelabel code labels)) where
  forward := labels.forward
  backward := labels.backward
  left_inverse := labels.left_inverse
  right_inverse := labels.right_inverse
  edge_iff := fun a b => (marked_tower_physical_tree_relabel_ENTIRE_relation code labels a b).symm

theorem marked_ENTIRE_original_joint_core_physical_tree_ALL_coordinate_transport
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    {D : Type u} (labels : LabelIso state.carrier D) :
    ∃ code : MarkedTowerPhysicalTreeCode D,
      ∃ iso : GraphIso state.relation (markedTowerPhysicalTreeRelation code),
        iso.forward=labels.forward ∧ iso.backward=labels.backward ∧
        markedTowerPhysicalTreePins code (labels.forward state.header)
          (fun a => state.marks (labels.backward a)) := by
  let original := markedTowerOriginalJointCoreToPhysicalTree state loopless accepted
  have graph : markedTowerPhysicalTreeRelation original=state.relation :=
    marked_tower_original_joint_core_physical_tree_ENTIRE_graph_inverse state loopless accepted
  let code := markedTowerPhysicalTreeRelabel original labels
  let iso : GraphIso state.relation (markedTowerPhysicalTreeRelation code) := {
    forward := labels.forward
    backward := labels.backward
    left_inverse := labels.left_inverse
    right_inverse := labels.right_inverse
    edge_iff := fun a b => (Iff.of_eq (congrFun (congrFun graph a) b)).symm.trans
      (marked_tower_physical_tree_relabel_ENTIRE_relation original labels a b).symm }
  refine ⟨code,iso,rfl,rfl,?_⟩
  apply (marked_tower_physical_tree_relabel_ENTIRE_pins original labels state.header state.marks
    (fun a => state.marks (labels.backward a)) (by intro a; rw [labels.left_inverse])).mpr
  exact marked_tower_original_joint_core_physical_tree_ALL_header_mark_pins state loopless accepted

end PhysicalRecursiveCoordinateTransport

section PhysicalQuotientNormalization
universe u
variable {C R : Type u}

noncomputable def markedTowerPhysicalFrameReindex (frame : MarkedTowerPhysicalLevelFrame C)
    (labels : LabelIso frame.quotient R) : MarkedTowerPhysicalLevelFrame C where
  quotient := R
  vertices := selfcoreOrderedListingRelabel frame.vertices labels
  root := labels.forward frame.root
  owner := fun a => labels.forward (frame.owner a)
  entry := fun q => frame.entry (labels.backward q)
  entryIn := by intro q; rw [frame.entryIn,labels.right_inverse]
  outer := by
    let graph := transportedRelationIso labels frame.outer.val
    refine ⟨transportedRelation labels frame.outer.val,graph_iso_strong graph frame.outer.property.1,?_,?_⟩
    · intro a edge
      exact frame.outer.property.2.1 (labels.backward a) edge
    · exact (finite_collapse_iff_hu
        (selfcoreOrderedListingRelabel frame.vertices labels).elements
        (selfcoreOrderedListingRelabel frame.vertices labels).complete
        ((graph_iso_strong graph frame.outer.property.1) (labels.forward frame.root))).mpr
        (iso_hu graph (collapse_hu frame.outer.property.2.2))
  flat := graph_iso_acyclic ((transportedRelationIso labels frame.outer.val).deleted frame.root) frame.flat
  singletonRoot := by
    intro a same
    change a=frame.entry (labels.backward (labels.forward frame.root))
    rw [labels.left_inverse]
    exact frame.singletonRoot a (label_iso_injective labels same)

def markedTowerPhysicalReindexCellIso (frame : MarkedTowerPhysicalLevelFrame C)
    (labels : LabelIso frame.quotient R) (q : R) :
    LabelIso (SelfcoreTowerCell frame.owner (labels.backward q))
      (SelfcoreTowerCell (markedTowerPhysicalFrameReindex frame labels).owner q) where
  forward := fun a => ⟨a.val,(congrArg labels.forward a.property).trans (labels.right_inverse q)⟩
  backward := fun a => ⟨a.val,(congrArg labels.backward a.property).symm.trans (labels.left_inverse (frame.owner a.val)) |>.symm⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem marked_tower_physical_reindex_fat_iff (frame : MarkedTowerPhysicalLevelFrame C)
    (labels : LabelIso frame.quotient R) (q : R) :
    MarkedTowerPhysicalCellFat frame (labels.backward q) ↔
      MarkedTowerPhysicalCellFat (markedTowerPhysicalFrameReindex frame labels) q := by
  constructor
  · rintro ⟨a,b,ha,hb,different⟩
    exact ⟨a,b,(congrArg labels.forward ha).trans (labels.right_inverse q),
      (congrArg labels.forward hb).trans (labels.right_inverse q),different⟩
  · rintro ⟨a,b,ha,hb,different⟩
    exact ⟨a,b,(labels.left_inverse (frame.owner a)).symm.trans (congrArg labels.backward ha),
      (labels.left_inverse (frame.owner b)).symm.trans (congrArg labels.backward hb),different⟩

def MarkedTowerPhysicalEntryPoints (frame : MarkedTowerPhysicalLevelFrame C) :=
  {a : C // frame.entry (frame.owner a)=a}

def markedTowerPhysicalEntryPointLabels (frame : MarkedTowerPhysicalLevelFrame C) :
    LabelIso frame.quotient (MarkedTowerPhysicalEntryPoints frame) where
  forward := fun q => ⟨frame.entry q,by rw [frame.entryIn]⟩
  backward := fun a => frame.owner a.val
  left_inverse := frame.entryIn
  right_inverse := fun a => Subtype.ext a.property

def markedTowerPhysicalReindexArcIso (frame : MarkedTowerPhysicalLevelFrame C)
    (labels : LabelIso frame.quotient R) :
    LabelIso (SelfcoreTowerArc frame.outer.val)
      (SelfcoreTowerArc (markedTowerPhysicalFrameReindex frame labels).outer.val) where
  forward := fun arc => ⟨(labels.forward arc.val.1,labels.forward arc.val.2),by
    change frame.outer.val (labels.backward (labels.forward arc.val.1)) (labels.backward (labels.forward arc.val.2))
    rw [labels.left_inverse,labels.left_inverse]; exact arc.property⟩
  backward := fun arc => ⟨(labels.backward arc.val.1,labels.backward arc.val.2),arc.property⟩
  left_inverse := fun arc => Subtype.ext (Prod.ext (labels.left_inverse _) (labels.left_inverse _))
  right_inverse := fun arc => Subtype.ext (Prod.ext (labels.right_inverse _) (labels.right_inverse _))

noncomputable def markedTowerPhysicalNodeReindex (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (labels : LabelIso frame.quotient R) : MarkedTowerPhysicalTreeCode C :=
  .node (markedTowerPhysicalFrameReindex frame labels)
    (fun arc => ⟨fun a => (sources ((markedTowerPhysicalReindexArcIso frame labels).backward arc)).val
      ((markedTowerPhysicalReindexCellIso frame labels arc.val.1).backward a),by
      obtain ⟨a,member⟩ := (sources ((markedTowerPhysicalReindexArcIso frame labels).backward arc)).property
      exact ⟨(markedTowerPhysicalReindexCellIso frame labels arc.val.1).forward a,member⟩⟩)
    (fun q fat => markedTowerPhysicalTreeRelabel
      (children (labels.backward q) ((marked_tower_physical_reindex_fat_iff frame labels q).mpr fat))
      (protectedOptionLabels (markedTowerPhysicalReindexCellIso frame labels q)))

noncomputable def markedTowerPhysicalTreeNormalize {C : Type u}
    (code : MarkedTowerPhysicalTreeCode C) : MarkedTowerPhysicalTreeCode C :=
  match code with
  | .node frame sources children => markedTowerPhysicalNodeReindex frame sources
      (fun q fat => markedTowerPhysicalTreeNormalize (children q fat))
      (markedTowerPhysicalEntryPointLabels frame)

theorem marked_tower_physical_child_coordinate_transport
    (frame : MarkedTowerPhysicalLevelFrame C)
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (q r : frame.quotient) (same : q=r)
    (fatQ : MarkedTowerPhysicalCellFat frame q) (fatR : MarkedTowerPhysicalCellFat frame r)
    (a b : C) (ha : frame.owner a=q) (hb : frame.owner b=q)
    (ha' : frame.owner a=r) (hb' : frame.owner b=r) :
    markedTowerPhysicalTreeRelation (children q fatQ) (some ⟨a,ha⟩) (some ⟨b,hb⟩) ↔
      markedTowerPhysicalTreeRelation (children r fatR) (some ⟨a,ha'⟩) (some ⟨b,hb'⟩) := by
  cases same
  exact Iff.rfl

theorem marked_tower_physical_source_coordinate_transport
    (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (arc other : SelfcoreTowerArc frame.outer.val) (same : arc=other)
    (a : C) (ha : frame.owner a=arc.val.1) (ha' : frame.owner a=other.val.1) :
    (sources arc).val ⟨a,ha⟩ ↔ (sources other).val ⟨a,ha'⟩ := by
  cases same
  exact Iff.rfl

theorem marked_tower_physical_node_reindex_ENTIRE_relation
    (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (labels : LabelIso frame.quotient R) (a b : C) :
    markedTowerPhysicalTreeRelation (markedTowerPhysicalNodeReindex frame sources children labels) a b ↔
      markedTowerPhysicalTreeRelation (.node frame sources children) a b := by
  change ((∃ q,∃ ha : labels.forward (frame.owner a)=q,∃ hb : labels.forward (frame.owner b)=q,
    ∃ fat : MarkedTowerPhysicalCellFat (markedTowerPhysicalFrameReindex frame labels) q,
    markedTowerPhysicalTreeRelation
      (markedTowerPhysicalTreeRelabel
        (children (labels.backward q) ((marked_tower_physical_reindex_fat_iff frame labels q).mpr fat))
        (protectedOptionLabels (markedTowerPhysicalReindexCellIso frame labels q)))
      (some ⟨a,ha⟩) (some ⟨b,hb⟩)) ∨ _) ↔ _
  apply or_congr
  · constructor
    · rintro ⟨q,ha,hb,fat,edge⟩
      have oldA := (labels.left_inverse (frame.owner a)).symm.trans (congrArg labels.backward ha)
      have oldB := (labels.left_inverse (frame.owner b)).symm.trans (congrArg labels.backward hb)
      refine ⟨labels.backward q,oldA,oldB,(marked_tower_physical_reindex_fat_iff frame labels q).mpr fat,?_⟩
      exact (marked_tower_physical_tree_relabel_ENTIRE_relation _
        (protectedOptionLabels (markedTowerPhysicalReindexCellIso frame labels q))
        (some ⟨a,oldA⟩) (some ⟨b,oldB⟩)).mp edge
    · rintro ⟨q,ha,hb,fat,edge⟩
      have fat' : MarkedTowerPhysicalCellFat frame (labels.backward (labels.forward q)) := by
        rw [labels.left_inverse]; exact fat
      refine ⟨labels.forward q,congrArg labels.forward ha,congrArg labels.forward hb,
        (marked_tower_physical_reindex_fat_iff frame labels _).mp fat',?_⟩
      have oldA : frame.owner a=labels.backward (labels.forward q) := ha.trans (labels.left_inverse q).symm
      have oldB : frame.owner b=labels.backward (labels.forward q) := hb.trans (labels.left_inverse q).symm
      apply (marked_tower_physical_tree_relabel_ENTIRE_relation _
        (protectedOptionLabels (markedTowerPhysicalReindexCellIso frame labels (labels.forward q)))
        (some ⟨a,oldA⟩) (some ⟨b,oldB⟩)).mpr
      exact (marked_tower_physical_child_coordinate_transport frame children q _
        (labels.left_inverse q).symm fat fat' a b ha hb oldA oldB).mp edge
  · constructor
    · rintro ⟨different,entry,arc,ha,target,member⟩
      have oldA := (labels.left_inverse (frame.owner a)).symm.trans (congrArg labels.backward ha)
      refine ⟨fun same => different (congrArg labels.forward same),?_,
        (markedTowerPhysicalReindexArcIso frame labels).backward arc,oldA,?_,member⟩
      · change b=frame.entry (labels.backward (labels.forward (frame.owner b))) at entry
        simpa only [labels.left_inverse] using entry
      · exact (congrArg labels.backward target).trans (labels.left_inverse (frame.owner b))
    · rintro ⟨different,entry,arc,ha,target,member⟩
      refine ⟨fun same => different (label_iso_injective labels same),?_,
        (markedTowerPhysicalReindexArcIso frame labels).forward arc,congrArg labels.forward ha,
        congrArg labels.forward target,?_⟩
      · change b=frame.entry (labels.backward (labels.forward (frame.owner b)))
        rw [labels.left_inverse]; exact entry
      · exact (marked_tower_physical_source_coordinate_transport frame sources arc _
          ((markedTowerPhysicalReindexArcIso frame labels).left_inverse arc).symm a ha _).mp member

theorem marked_tower_physical_child_pin_coordinate_transport
    (frame : MarkedTowerPhysicalLevelFrame C)
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (q r : frame.quotient) (same : q=r)
    (fatQ : MarkedTowerPhysicalCellFat frame q) (fatR : MarkedTowerPhysicalCellFat frame r)
    (marks : C → Prop) :
    markedTowerPhysicalTreePins (children q fatQ) (some ⟨frame.entry q,frame.entryIn q⟩)
      (fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩) ↔
    markedTowerPhysicalTreePins (children r fatR) (some ⟨frame.entry r,frame.entryIn r⟩)
      (fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry r,frame.entryIn r⟩) := by
  cases same
  exact Iff.rfl

theorem marked_tower_physical_node_reindex_ENTIRE_pins
    (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (labels : LabelIso frame.quotient R) (header : C) (marks : C → Prop) :
    markedTowerPhysicalTreePins (markedTowerPhysicalNodeReindex frame sources children labels) header marks ↔
      markedTowerPhysicalTreePins (.node frame sources children) header marks := by
  change (frame.entry (labels.backward (labels.forward frame.root))=header ∧ _) ↔ (_ ∧ _)
  rw [labels.left_inverse]
  apply and_congr Iff.rfl
  have childLaw : ∀ q fat,
      markedTowerPhysicalTreePins
        (markedTowerPhysicalTreeRelabel
          (children (labels.backward q) ((marked_tower_physical_reindex_fat_iff frame labels q).mpr fat))
          (protectedOptionLabels (markedTowerPhysicalReindexCellIso frame labels q)))
        (some ⟨(markedTowerPhysicalFrameReindex frame labels).entry q,(markedTowerPhysicalFrameReindex frame labels).entryIn q⟩)
        (fun v => match v with | none => False | some a => marks a.val ∧
          a≠⟨(markedTowerPhysicalFrameReindex frame labels).entry q,(markedTowerPhysicalFrameReindex frame labels).entryIn q⟩) ↔
      markedTowerPhysicalTreePins
        (children (labels.backward q) ((marked_tower_physical_reindex_fat_iff frame labels q).mpr fat))
        (some ⟨frame.entry (labels.backward q),frame.entryIn (labels.backward q)⟩)
        (fun v => match v with | none => False | some a => marks a.val ∧
          a≠⟨frame.entry (labels.backward q),frame.entryIn (labels.backward q)⟩) := by
    intro q fat
    have law := marked_tower_physical_tree_relabel_ENTIRE_pins
      (children (labels.backward q) ((marked_tower_physical_reindex_fat_iff frame labels q).mpr fat))
      (protectedOptionLabels (markedTowerPhysicalReindexCellIso frame labels q))
      (some ⟨frame.entry (labels.backward q),frame.entryIn (labels.backward q)⟩)
      (fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry (labels.backward q),frame.entryIn (labels.backward q)⟩)
      (fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨(markedTowerPhysicalFrameReindex frame labels).entry q,(markedTowerPhysicalFrameReindex frame labels).entryIn q⟩)
      (by
        intro v
        cases v with
        | none => exact Iff.rfl
        | some a =>
          change (marks a.val ∧ (markedTowerPhysicalReindexCellIso frame labels q).forward a≠
            (markedTowerPhysicalReindexCellIso frame labels q).forward ⟨frame.entry (labels.backward q),frame.entryIn (labels.backward q)⟩) ↔ _
          exact and_congr Iff.rfl (not_congr ⟨label_iso_injective _,congrArg _⟩))
    apply Eq.mp _ law
    congr 1 <;> (try funext v; cases v <;> rfl)
  constructor
  · intro pins q fat
    have fat' : MarkedTowerPhysicalCellFat frame (labels.backward (labels.forward q)) := by
      rw [labels.left_inverse]; exact fat
    have inner := (childLaw (labels.forward q) ((marked_tower_physical_reindex_fat_iff frame labels _).mp fat')).mp
      (Eq.mp (by congr 1; funext v; cases v <;> rfl)
        (pins (labels.forward q) ((marked_tower_physical_reindex_fat_iff frame labels _).mp fat')))
    apply Eq.mp _ ((marked_tower_physical_child_pin_coordinate_transport frame children _ q
      (labels.left_inverse q) fat' fat marks).mp
        (Eq.mp (by congr 1; funext v; cases v <;> rfl) inner))
    congr 1 <;> (try funext v; cases v <;> rfl)
  · intro pins q fat
    have result := (childLaw q fat).mpr
      (Eq.mp (by congr 1; funext v; cases v <;> rfl)
        (pins (labels.backward q) ((marked_tower_physical_reindex_fat_iff frame labels q).mpr fat)))
    apply Eq.mp _ result
    congr 1 <;> (try funext v; cases v <;> rfl)

theorem marked_tower_physical_tree_normalize_ENTIRE_relation
    {C : Type u} (code : MarkedTowerPhysicalTreeCode C) :
    markedTowerPhysicalTreeRelation (markedTowerPhysicalTreeNormalize code)=markedTowerPhysicalTreeRelation code := by
  induction code with
  | node frame sources children ih =>
    funext a b
    apply propext
    apply (marked_tower_physical_node_reindex_ENTIRE_relation frame sources
      (fun q fat => markedTowerPhysicalTreeNormalize (children q fat))
      (markedTowerPhysicalEntryPointLabels frame) a b).trans
    change ((∃ q,∃ ha : frame.owner a=q,∃ hb : frame.owner b=q,∃ fat,
      markedTowerPhysicalTreeRelation (markedTowerPhysicalTreeNormalize (children q fat))
        (some ⟨a,ha⟩) (some ⟨b,hb⟩)) ∨ _) ↔ _
    simp only [ih]
    exact Iff.rfl

theorem marked_tower_physical_tree_normalize_ENTIRE_pins
    {C : Type u} (code : MarkedTowerPhysicalTreeCode C) (header : C) (marks : C → Prop) :
    markedTowerPhysicalTreePins (markedTowerPhysicalTreeNormalize code) header marks ↔
      markedTowerPhysicalTreePins code header marks := by
  induction code with
  | node frame sources children ih =>
    apply (marked_tower_physical_node_reindex_ENTIRE_pins frame sources
      (fun q fat => markedTowerPhysicalTreeNormalize (children q fat))
      (markedTowerPhysicalEntryPointLabels frame) header marks).trans
    change (_ ∧ ∀ q fat,markedTowerPhysicalTreePins (markedTowerPhysicalTreeNormalize (children q fat)) _ _) ↔ _
    simp only [ih]
    exact Iff.rfl

theorem marked_tower_physical_reindex_ALL_physical_owners
    (frame : MarkedTowerPhysicalLevelFrame C) (labels : LabelIso frame.quotient R) (a : C) :
    (markedTowerPhysicalFrameReindex frame labels).entry
      ((markedTowerPhysicalFrameReindex frame labels).owner a)=frame.entry (frame.owner a) := by
  change frame.entry (labels.backward (labels.forward (frame.owner a)))=frame.entry (frame.owner a)
  rw [labels.left_inverse]

theorem marked_tower_physical_entry_point_reindex_ALL_coordinates
    (frame : MarkedTowerPhysicalLevelFrame C) :
    (∀ q : MarkedTowerPhysicalEntryPoints frame,
      (markedTowerPhysicalFrameReindex frame (markedTowerPhysicalEntryPointLabels frame)).entry q=q.val) ∧
    (∀ a : C,
      ((markedTowerPhysicalFrameReindex frame (markedTowerPhysicalEntryPointLabels frame)).owner a).val=
        frame.entry (frame.owner a)) := by
  exact ⟨fun q => q.property,fun _ => rfl⟩

noncomputable def markedTowerOriginalJointCoreToNormalizedPhysicalTree
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) : MarkedTowerPhysicalTreeCode state.carrier :=
  markedTowerPhysicalTreeNormalize (markedTowerOriginalJointCoreToPhysicalTree state loopless accepted)

theorem marked_ENTIRE_original_joint_core_normalized_physical_tree_graph_and_pins
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    markedTowerPhysicalTreeRelation (markedTowerOriginalJointCoreToNormalizedPhysicalTree state loopless accepted)=state.relation ∧
    markedTowerPhysicalTreePins (markedTowerOriginalJointCoreToNormalizedPhysicalTree state loopless accepted)
      state.header state.marks := by
  constructor
  · exact (marked_tower_physical_tree_normalize_ENTIRE_relation _).trans
      (marked_tower_original_joint_core_physical_tree_ENTIRE_graph_inverse state loopless accepted)
  · exact (marked_tower_physical_tree_normalize_ENTIRE_pins _ state.header state.marks).mpr
      (marked_tower_original_joint_core_physical_tree_ALL_header_mark_pins state loopless accepted)

end PhysicalQuotientNormalization

section FaithfulRecursivePhysicalExtraction
universe u

def MarkedTowerPhysicalTreeFaithfulReturns {C : Type u} : MarkedTowerPhysicalTreeCode C → Prop
  | .node frame sources children =>
    ∀ q fat,
      markedTowerPhysicalTreeRelation (children q fat)=
        returnRelation (markedTowerPhysicalTreeRelation (.node frame sources children))
          (fun a => frame.owner a=q) ⟨frame.entry q,frame.entryIn q⟩ ∧
      MarkedTowerPhysicalTreeFaithfulReturns (children q fat)

theorem marked_tower_original_core_FAITHFUL_physical_tree_node
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (a : state.carrier) (different : a≠state.header)
    (children : ∀ q,∀ fat : MarkedTowerPhysicalCellFat (markedTowerOriginalPhysicalLevelFrame state) q,
      ∃ code : MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell (markedLevelLabel state) q)),
        markedTowerPhysicalTreeRelation code=
          (markedTowerVaryingChosenChildState state (markedTowerOriginalReturnChoices state loopless a different) q).relation ∧
        markedTowerPhysicalTreePins code
          (markedTowerVaryingChosenChildState state (markedTowerOriginalReturnChoices state loopless a different) q).header
          (markedTowerVaryingChosenChildState state (markedTowerOriginalReturnChoices state loopless a different) q).marks ∧
        MarkedTowerPhysicalTreeFaithfulReturns code) :
    ∃ code : MarkedTowerPhysicalTreeCode state.carrier,
      markedTowerPhysicalTreeRelation code=state.relation ∧
      markedTowerPhysicalTreePins code state.header state.marks ∧
      MarkedTowerPhysicalTreeFaithfulReturns code := by
  let choices := markedTowerOriginalReturnChoices state loopless a different
  let codes := fun q fat => Classical.choose (children q fat)
  let code := markedTowerVaryingPhysicalTreeCode state choices codes
  have exactChildren : ∀ q fat,markedTowerPhysicalTreeRelation (codes q fat)=(choices.val.returns q).graph.val :=
    fun q fat => (Classical.choose_spec (children q fat)).1
  have same := marked_tower_varying_physical_tree_ENTIRE_relation state choices codes exactChildren
  have graph := congrArg Subtype.val (marked_tower_varying_ENTIRE_graph_choices_graph state
    (markedLevelLabel state a) (markedLevelLabel state state.header)
    (fun same => different ((marked_level_root_fiber state a).mp same)) (markedTowerOriginalVaryingGraph state loopless))
  refine ⟨code,same.trans graph,?_,?_⟩
  · change markedLevelEntry state (markedLevelLabel state state.header)=state.header ∧ _
    refine ⟨marked_level_entry_root state,?_⟩
    intro q fat
    have pins := (Classical.choose_spec (children q fat)).2.1
    apply Eq.mp _ pins
    congr 1
    funext v
    cases v <;> rfl
  · change ∀ q fat,markedTowerPhysicalTreeRelation (codes q fat)=
      returnRelation (markedTowerPhysicalTreeRelation code)
        (fun a => markedLevelLabel state a=q) ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩ ∧ _
    intro q fat
    constructor
    · exact (exactChildren q fat).trans
        ((marked_tower_varying_assembled_ALL_return_graphs_exact state choices q).symm.trans
          (congrArg (fun E => returnRelation E (fun a => markedLevelLabel state a=q)
            ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩) same).symm)
    · exact (Classical.choose_spec (children q fat)).2.2

theorem marked_return_ENTIRE_original_joint_core_FAITHFUL_graphless_tree
    (state : MarkedStrongState.{u}) (context : MarkedReturnContext state)
    (loopless : Loopless state.relation) (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    ∃ code : MarkedTowerPhysicalTreeCode state.carrier,markedTowerPhysicalTreeRelation code=state.relation ∧ markedTowerPhysicalTreePins code state.header state.marks ∧ MarkedTowerPhysicalTreeFaithfulReturns code := by
  have build : ∀ n,∀ state : MarkedStrongState.{u},∀ context : MarkedReturnContext state,
      state.vertices.elements.length-1≤n → Loopless state.relation →
      state.AllMarksValid ∧ CoreSelfcoreShape state →
      ∃ code : MarkedTowerPhysicalTreeCode state.carrier,markedTowerPhysicalTreeRelation code=state.relation ∧ markedTowerPhysicalTreePins code state.header state.marks ∧ MarkedTowerPhysicalTreeFaithfulReturns code := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro state context bounded loopless accepted
      let choices := markedTowerOriginalReturnChoices state loopless context.fresh context.different
      have same := marked_tower_original_return_choices_ENTIRE_state state loopless context.fresh context.different
      have all : (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices)).AllMarksValid ∧
          CoreSelfcoreShape (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices)) := by
        rw [same]; exact accepted
      have independent := (marked_tower_varying_ENTIRE_original_core_independent_cells state choices).mp all.2
      have recursive := (marked_tower_varying_ENTIRE_original_joint_core_actual_recursive_choices state choices).mp all
      have validChildren := (marked_tower_varying_ENTIRE_recursive_mark_conjunction state choices).mp all.1
      apply marked_tower_original_core_FAITHFUL_physical_tree_node state loopless context.fresh context.different
      intro q fat
      have proper := marked_tower_physical_fat_cell_nonroot state q fat
      have marked := marked_tower_varying_independent_ALL_fat_cells_marked state choices independent q proper fat
      let child := markedTowerVaryingChosenChildState state choices q
      have strict := marked_tower_varying_chosen_child_physical_rank_lt state context choices q proper marked
      exact ih (child.vertices.elements.length-1) (Nat.lt_of_lt_of_le strict bounded) child
        (markedTowerVaryingChosenChildReturnContext state choices q) (Nat.le_refl _)
        (choices.val.returns q).graph.property.2.1
        ⟨validChildren.2 q proper marked,recursive.2.1 q proper⟩
  exact build (state.vertices.elements.length-1) state context (Nat.le_refl _) loopless accepted


theorem marked_ENTIRE_original_joint_core_FAITHFUL_graphless_tree
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    ∃ code : MarkedTowerPhysicalTreeCode state.carrier,markedTowerPhysicalTreeRelation code=state.relation ∧ markedTowerPhysicalTreePins code state.header state.marks ∧ MarkedTowerPhysicalTreeFaithfulReturns code := by
  by_cases nonheader : ∃ a,a≠state.header
  · obtain ⟨a,different⟩ := nonheader
    let choices := markedTowerOriginalReturnChoices state loopless a different
    have same := marked_tower_original_return_choices_ENTIRE_state state loopless a different
    have all : (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices)).AllMarksValid ∧
        CoreSelfcoreShape (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices)) := by
      rw [same]; exact accepted
    have independent := (marked_tower_varying_ENTIRE_original_core_independent_cells state choices).mp all.2
    have recursive := (marked_tower_varying_ENTIRE_original_joint_core_actual_recursive_choices state choices).mp all
    have validChildren := (marked_tower_varying_ENTIRE_recursive_mark_conjunction state choices).mp all.1
    apply marked_tower_original_core_FAITHFUL_physical_tree_node state loopless a different
    intro q fat
    have proper := marked_tower_physical_fat_cell_nonroot state q fat
    have marked := marked_tower_varying_independent_ALL_fat_cells_marked state choices independent q proper fat
    exact marked_return_ENTIRE_original_joint_core_FAITHFUL_graphless_tree
      (markedTowerVaryingChosenChildState state choices q) (markedTowerVaryingChosenChildReturnContext state choices q)
      (choices.val.returns q).graph.property.2.1 ⟨validChildren.2 q proper marked,recursive.2.1 q proper⟩
  · have singleton : ∀ a : state.carrier,a=state.header := by
      intro a
      by_cases same : a=state.header
      · exact same
      · exact False.elim (nonheader ⟨a,same⟩)
    let frame := markedTowerOriginalPhysicalLevelFrame state
    have noFat : ∀ q,¬ MarkedTowerPhysicalCellFat frame q := by
      intro q ⟨a,b,ha,hb,ne⟩
      exact ne ((singleton a).trans (singleton b).symm)
    have noArc : ∀ arc : SelfcoreTowerArc frame.outer.val,False := by
      intro arc
      have qroot : ∀ q : frame.quotient,q=frame.root := by
        intro q
        exact (frame.entryIn q).symm.trans (congrArg frame.owner (singleton (frame.entry q)))
      have same : arc.val.2=arc.val.1 := (qroot arc.val.2).trans (qroot arc.val.1).symm
      exact frame.outer.property.2.1 arc.val.1 ((Iff.of_eq (congrArg (frame.outer.val arc.val.1) same)).mp arc.property)
    let sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
        {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a} := fun arc => False.elim (noArc arc)
    let children : ∀ q,MarkedTowerPhysicalCellFat frame q →
        MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)) := fun q fat => False.elim (noFat q fat)
    refine ⟨.node frame sources children,?_⟩
    constructor
    · funext a b
      apply propext
      constructor
      · intro edge
        rcases edge with ⟨q,ha,hb,fat,_⟩ | ⟨different,_,_⟩
        · exact False.elim (noFat q fat)
        · exact False.elim (different (congrArg frame.owner ((singleton a).trans (singleton b).symm)))
      · intro edge
        have same := (singleton a).trans (singleton b).symm
        exact False.elim (loopless a (same.symm ▸ edge))
    · constructor
      · exact ⟨marked_level_entry_root state,fun q fat => False.elim (noFat q fat)⟩
      · exact fun q fat => False.elim (noFat q fat)


noncomputable def markedTowerOriginalJointCoreToFaithfulPhysicalTree
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) : MarkedTowerPhysicalTreeCode state.carrier :=
  Classical.choose (marked_ENTIRE_original_joint_core_FAITHFUL_graphless_tree state loopless accepted)

theorem marked_ENTIRE_original_joint_core_FAITHFUL_tree_graph_pins_and_returns
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    markedTowerPhysicalTreeRelation (markedTowerOriginalJointCoreToFaithfulPhysicalTree state loopless accepted)=state.relation ∧
    markedTowerPhysicalTreePins (markedTowerOriginalJointCoreToFaithfulPhysicalTree state loopless accepted) state.header state.marks ∧
    MarkedTowerPhysicalTreeFaithfulReturns (markedTowerOriginalJointCoreToFaithfulPhysicalTree state loopless accepted) :=
  Classical.choose_spec (marked_ENTIRE_original_joint_core_FAITHFUL_graphless_tree state loopless accepted)

theorem marked_tower_physical_FAITHFUL_ALL_child_fresh_edges
    {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns (.node frame sources children)) :
    ∀ q fat,
      (∀ a : SelfcoreTowerCell frame.owner q,
        markedTowerPhysicalTreeRelation (children q fat) (some a) none ↔
          ∃ w,frame.owner w≠q ∧ markedTowerPhysicalTreeRelation (.node frame sources children) a.val w) ∧
      (∀ a : SelfcoreTowerCell frame.owner q,
        markedTowerPhysicalTreeRelation (children q fat) none (some a) ↔ a=⟨frame.entry q,frame.entryIn q⟩) ∧
      ¬ markedTowerPhysicalTreeRelation (children q fat) none none := by
  intro q fat
  have same := (faithful q fat).1
  rw [same]
  exact ⟨fun _ => Iff.rfl,fun _ => Iff.rfl,fun impossible => impossible⟩

theorem marked_tower_physical_FAITHFUL_ALL_child_exit_source_columns
    {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns (.node frame sources children)) :
    ∀ q fat,∀ a : SelfcoreTowerCell frame.owner q,
      markedTowerPhysicalTreeRelation (children q fat) (some a) none ↔
        ∃ arc : SelfcoreTowerArc frame.outer.val,∃ ha : frame.owner a.val=arc.val.1,
          (sources arc).val ⟨a.val,ha⟩ := by
  intro q fat a
  rw [(faithful q fat).1]
  change (∃ w,frame.owner w≠q ∧ markedTowerPhysicalTreeRelation (.node frame sources children) a.val w) ↔ _
  constructor
  · rintro ⟨w,outside,edge⟩
    rcases edge with ⟨r,ha,hw,_,_⟩ | ⟨_,_,arc,ha,_,member⟩
    · exact False.elim (outside (hw.trans (ha.symm.trans a.property)))
    · exact ⟨arc,ha,member⟩
  · rintro ⟨arc,ha,member⟩
    have different : arc.val.2≠q := by
      intro same
      have source : arc.val.1=q := ha.symm.trans a.property
      have edge := arc.property
      rw [source,same] at edge
      exact frame.outer.property.2.1 q edge
    refine ⟨frame.entry arc.val.2,?_,Or.inr ⟨?_,?_,arc,ha,?_,member⟩⟩
    · rw [frame.entryIn]; exact different
    · rw [frame.entryIn,a.property]; exact fun same => different same.symm
    · rw [frame.entryIn]
    · exact (frame.entryIn arc.val.2).symm

end FaithfulRecursivePhysicalExtraction

section FaithfulRecursiveNormalization
universe u

noncomputable def markedTowerPhysicalRelabelParentReturnIso
    {C D : Type u} (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (labels : LabelIso C D) (q : frame.quotient) :
    GraphIso
      (returnRelation (markedTowerPhysicalTreeRelation (.node frame sources children))
        (fun a => frame.owner a=q) ⟨frame.entry q,frame.entryIn q⟩)
      (returnRelation (markedTowerPhysicalTreeRelation (markedTowerPhysicalTreeRelabel (.node frame sources children) labels))
        (fun a => (markedTowerPhysicalFrameRelabel labels frame).owner a=q)
        ⟨(markedTowerPhysicalFrameRelabel labels frame).entry q,(markedTowerPhysicalFrameRelabel labels frame).entryIn q⟩) :=
  returnGraphIsomorphismTransport (markedTowerPhysicalTreeRelabelGraphIso (.node frame sources children) labels)
    (fun a => frame.owner a=q) ⟨frame.entry q,frame.entryIn q⟩

theorem marked_tower_physical_tree_relabel_ALL_faithful_returns
    {C : Type u} (code : MarkedTowerPhysicalTreeCode C)
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns code)
    {D : Type u} (labels : LabelIso C D) :
    MarkedTowerPhysicalTreeFaithfulReturns (markedTowerPhysicalTreeRelabel code labels) := by
  induction code generalizing D with
  | node frame sources children ih =>
    intro q fat
    let oldFat := (marked_tower_physical_frame_relabel_fat_iff labels frame q).mpr fat
    let lifted := protectedOptionLabels (markedTowerPhysicalCellRelabel labels frame q)
    constructor
    · funext a b
      apply propext
      have child := marked_tower_physical_tree_relabel_ENTIRE_relation (children q oldFat)
        lifted (lifted.backward a) (lifted.backward b)
      rw [lifted.right_inverse,lifted.right_inverse] at child
      have returned := (markedTowerPhysicalRelabelParentReturnIso frame sources children labels q).edge_iff
        (lifted.backward a) (lifted.backward b)
      change _ ↔ returnRelation
        (markedTowerPhysicalTreeRelation (markedTowerPhysicalTreeRelabel (.node frame sources children) labels))
        (fun a => (markedTowerPhysicalFrameRelabel labels frame).owner a=q)
        ⟨(markedTowerPhysicalFrameRelabel labels frame).entry q,(markedTowerPhysicalFrameRelabel labels frame).entryIn q⟩
        (lifted.forward (lifted.backward a)) (lifted.forward (lifted.backward b)) at returned
      rw [lifted.right_inverse,lifted.right_inverse] at returned
      exact child.trans ((Iff.of_eq (congrFun (congrFun (faithful q oldFat).1 (lifted.backward a)) (lifted.backward b))).trans returned)
    · exact ih q oldFat (faithful q oldFat).2 lifted

noncomputable def markedTowerPhysicalReindexParentReturnIso
    {C R : Type u} (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (labels : LabelIso frame.quotient R) (q : R) :
    GraphIso
      (returnRelation (markedTowerPhysicalTreeRelation (.node frame sources children))
        (fun a => frame.owner a=labels.backward q) ⟨frame.entry (labels.backward q),frame.entryIn (labels.backward q)⟩)
      (returnRelation (markedTowerPhysicalTreeRelation (markedTowerPhysicalNodeReindex frame sources children labels))
        (fun a => (markedTowerPhysicalFrameReindex frame labels).owner a=q)
        ⟨(markedTowerPhysicalFrameReindex frame labels).entry q,(markedTowerPhysicalFrameReindex frame labels).entryIn q⟩) := by
  let lifted := protectedOptionLabels (markedTowerPhysicalReindexCellIso frame labels q)
  have regions : ∀ a,frame.owner a=labels.backward q ↔ labels.forward (frame.owner a)=q := by
    intro a
    exact ⟨fun same => (congrArg labels.forward same).trans (labels.right_inverse q),
      fun same => (labels.left_inverse (frame.owner a)).symm.trans (congrArg labels.backward same)⟩
  let base := returnRegionPredicateGraphIso (markedTowerPhysicalTreeRelation (.node frame sources children))
    (fun a => frame.owner a=labels.backward q) (fun a => (markedTowerPhysicalFrameReindex frame labels).owner a=q)
    regions ⟨frame.entry (labels.backward q),frame.entryIn (labels.backward q)⟩
    ⟨(markedTowerPhysicalFrameReindex frame labels).entry q,(markedTowerPhysicalFrameReindex frame labels).entryIn q⟩ rfl
  have parent : markedTowerPhysicalTreeRelation (markedTowerPhysicalNodeReindex frame sources children labels)=
      markedTowerPhysicalTreeRelation (.node frame sources children) :=
    funext (fun a => funext (fun b => propext (marked_tower_physical_node_reindex_ENTIRE_relation frame sources children labels a b)))
  refine ⟨lifted.forward,lifted.backward,lifted.left_inverse,lifted.right_inverse,?_⟩
  intro a b
  have same := base.edge_iff a b
  change _ ↔ returnRelation (markedTowerPhysicalTreeRelation (.node frame sources children))
    (fun a => (markedTowerPhysicalFrameReindex frame labels).owner a=q)
    ⟨(markedTowerPhysicalFrameReindex frame labels).entry q,(markedTowerPhysicalFrameReindex frame labels).entryIn q⟩
    (lifted.forward a) (lifted.forward b) at same
  exact same.trans (Iff.of_eq (congrFun (congrFun
    (congrArg (fun E => returnRelation E
      (fun a => (markedTowerPhysicalFrameReindex frame labels).owner a=q)
      ⟨(markedTowerPhysicalFrameReindex frame labels).entry q,(markedTowerPhysicalFrameReindex frame labels).entryIn q⟩) parent)
    (lifted.forward a)) (lifted.forward b))).symm

theorem marked_tower_physical_node_reindex_ALL_faithful_returns
    {C R : Type u} (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns (.node frame sources children))
    (labels : LabelIso frame.quotient R) :
    MarkedTowerPhysicalTreeFaithfulReturns (markedTowerPhysicalNodeReindex frame sources children labels) := by
  intro q fat
  let oldFat := (marked_tower_physical_reindex_fat_iff frame labels q).mpr fat
  let lifted := protectedOptionLabels (markedTowerPhysicalReindexCellIso frame labels q)
  constructor
  · funext a b
    apply propext
    have child := marked_tower_physical_tree_relabel_ENTIRE_relation (children (labels.backward q) oldFat)
      lifted (lifted.backward a) (lifted.backward b)
    rw [lifted.right_inverse,lifted.right_inverse] at child
    have returned := (markedTowerPhysicalReindexParentReturnIso frame sources children labels q).edge_iff
      (lifted.backward a) (lifted.backward b)
    change _ ↔ returnRelation
      (markedTowerPhysicalTreeRelation (markedTowerPhysicalNodeReindex frame sources children labels))
      (fun a => (markedTowerPhysicalFrameReindex frame labels).owner a=q)
      ⟨(markedTowerPhysicalFrameReindex frame labels).entry q,(markedTowerPhysicalFrameReindex frame labels).entryIn q⟩
      (lifted.forward (lifted.backward a)) (lifted.forward (lifted.backward b)) at returned
    rw [lifted.right_inverse,lifted.right_inverse] at returned
    exact child.trans ((Iff.of_eq (congrFun (congrFun (faithful (labels.backward q) oldFat).1
      (lifted.backward a)) (lifted.backward b))).trans returned)
  · exact marked_tower_physical_tree_relabel_ALL_faithful_returns _ (faithful (labels.backward q) oldFat).2 lifted

theorem marked_tower_physical_tree_normalize_ALL_faithful_returns
    {C : Type u} (code : MarkedTowerPhysicalTreeCode C)
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns code) :
    MarkedTowerPhysicalTreeFaithfulReturns (markedTowerPhysicalTreeNormalize code) := by
  induction code with
  | node frame sources children ih =>
    apply marked_tower_physical_node_reindex_ALL_faithful_returns frame sources
      (fun q fat => markedTowerPhysicalTreeNormalize (children q fat)) _ (markedTowerPhysicalEntryPointLabels frame)
    have parent : markedTowerPhysicalTreeRelation (.node frame sources (fun q fat => markedTowerPhysicalTreeNormalize (children q fat)))=
        markedTowerPhysicalTreeRelation (.node frame sources children) := by
      funext a b
      change ((∃ q,∃ ha : frame.owner a=q,∃ hb : frame.owner b=q,∃ fat,
        markedTowerPhysicalTreeRelation (markedTowerPhysicalTreeNormalize (children q fat))
          (some ⟨a,ha⟩) (some ⟨b,hb⟩)) ∨ _)=_
      simp only [marked_tower_physical_tree_normalize_ENTIRE_relation]
      rfl
    intro q fat
    constructor
    · exact (marked_tower_physical_tree_normalize_ENTIRE_relation _).trans
        ((faithful q fat).1.trans (congrArg (fun E => returnRelation E (fun a => frame.owner a=q)
          ⟨frame.entry q,frame.entryIn q⟩) parent).symm)
    · exact ih q fat (faithful q fat).2

noncomputable def markedTowerOriginalJointCoreToFaithfulNormalizedPhysicalTree
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) : MarkedTowerPhysicalTreeCode state.carrier :=
  markedTowerPhysicalTreeNormalize (markedTowerOriginalJointCoreToFaithfulPhysicalTree state loopless accepted)

theorem marked_ENTIRE_original_joint_core_FAITHFUL_normalized_tree_graph_pins_and_returns
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    markedTowerPhysicalTreeRelation (markedTowerOriginalJointCoreToFaithfulNormalizedPhysicalTree state loopless accepted)=state.relation ∧
    markedTowerPhysicalTreePins (markedTowerOriginalJointCoreToFaithfulNormalizedPhysicalTree state loopless accepted) state.header state.marks ∧
    MarkedTowerPhysicalTreeFaithfulReturns (markedTowerOriginalJointCoreToFaithfulNormalizedPhysicalTree state loopless accepted) := by
  have original := marked_ENTIRE_original_joint_core_FAITHFUL_tree_graph_pins_and_returns state loopless accepted
  exact ⟨(marked_tower_physical_tree_normalize_ENTIRE_relation _).trans original.1,
    (marked_tower_physical_tree_normalize_ENTIRE_pins _ state.header state.marks).mpr original.2.1,
    marked_tower_physical_tree_normalize_ALL_faithful_returns _ original.2.2⟩

end FaithfulRecursiveNormalization


section RecursiveBodyAdmissibility
universe u
open Classical

def MarkedTowerPhysicalTreeBodyAdmissible {C : Type u} : MarkedTowerPhysicalTreeCode C → Prop
  | .node frame sources children => ∀ q fat,
    (Strong (fun a b : SelfcoreTowerCell frame.owner q =>
      markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) ∧
    Loopless (fun a b : SelfcoreTowerCell frame.owner q =>
      markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) ∧
    T1T2Collapse (fun a b : SelfcoreTowerCell frame.owner q =>
      markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) ⟨frame.entry q,frame.entryIn q⟩) ∧
    MarkedTowerPhysicalTreeBodyAdmissible (children q fat)

noncomputable def markedTowerPhysicalTreeInternal {C : Type u}
    (frame : MarkedTowerPhysicalLevelFrame C)
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q))) (a b : C) : Prop :=
  ∃ q,∃ ha : frame.owner a=q,∃ hb : frame.owner b=q,∃ fat : MarkedTowerPhysicalCellFat frame q,
    markedTowerPhysicalTreeRelation (children q fat) (some ⟨a,ha⟩) (some ⟨b,hb⟩)

theorem marked_tower_physical_tree_internal_ALL_cell_edges {C : Type u}
    (frame : MarkedTowerPhysicalLevelFrame C)
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q)
    (a b : SelfcoreTowerCell frame.owner q) :
    markedTowerPhysicalTreeInternal frame children a.val b.val ↔
      markedTowerPhysicalTreeRelation (children q fat) (some a) (some b) := by
  constructor
  · rintro ⟨r,ha,hb,fat',edge⟩
    have same : r=q := ha.symm.trans a.property
    cases same
    exact edge
  · intro edge
    exact ⟨q,a.property,b.property,fat,edge⟩

noncomputable def markedTowerPhysicalTreeInflationData {C : Type u}
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (admissible : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children)) :
    SingleEntryInflationData frame.outer.val frame.owner frame.entry where
  internal := markedTowerPhysicalTreeInternal frame children
  internal_supported := by rintro a b ⟨q,ha,hb,_,_⟩; exact ha.trans hb.symm
  internal_loopless := by
    rintro a ⟨q,ha,hb,fat,edge⟩
    exact (admissible q fat).1.2.1 ⟨a,ha⟩ edge
  internal_strong := by
    intro a b same
    by_cases fat : MarkedTowerPhysicalCellFat frame (frame.owner a)
    · have path := (admissible (frame.owner a) fat).1.1 ⟨a,rfl⟩ ⟨b,same.symm⟩
      apply reach_map Subtype.val ?_ path
      intro x y edge
      exact ⟨x.property,y.property,(frame.owner a),x.property,y.property,fat,edge⟩
    · have equal : a=b := by
        apply Classical.byContradiction
        intro different
        exact fat ⟨a,b,rfl,same.symm,different⟩
      subst b
      exact .refl
  internal_hu := by
    intro q
    apply hu_from_induced ⟨frame.entry q,frame.entryIn q⟩
    by_cases fat : MarkedTowerPhysicalCellFat frame q
    · have same : inducedRelation (markedTowerPhysicalTreeInternal frame children) (fun a => frame.owner a=q)=
          (fun a b => markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) := by
        funext a b
        exact propext (marked_tower_physical_tree_internal_ALL_cell_edges frame children q fat a b)
      rw [same]
      exact collapse_hu (admissible q fat).1.2.2
    · apply collapse_hu
      apply singleton_collapse
      intro a
      apply Subtype.ext
      apply Classical.byContradiction
      intro different
      exact fat ⟨a.val,frame.entry q,a.property,frame.entryIn q,different⟩
  outgoing := fun a r => ∃ arc : SelfcoreTowerArc frame.outer.val,
    ∃ ha : frame.owner a=arc.val.1,arc.val.2=r ∧ (sources arc).val ⟨a,ha⟩
  outgoing_supported := by
    rintro a r ⟨arc,ha,target,_⟩
    exact ha.symm ▸ target ▸ arc.property
  outgoing_covered := by
    intro q r edge
    let arc : SelfcoreTowerArc frame.outer.val := ⟨(q,r),edge⟩
    obtain ⟨a,selected⟩ := (sources arc).property
    exact ⟨a.val,a.property,arc,a.property,rfl,selected⟩

theorem marked_tower_physical_tree_ENTIRE_independent_inflation {C : Type u}
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (admissible : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children)) :
    singleEntryInflationRelation (markedTowerPhysicalTreeInflationData vertices frame sources children admissible)=
      markedTowerPhysicalTreeRelation (.node frame sources children) := by
  funext a b
  apply propext
  change (_ ∨ (_ ∧ _ ∧ _)) ↔ (_ ∨ (_ ∧ _ ∧ _))
  apply or_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨arc,ha,target,member⟩
    exact ⟨arc,ha,target,member⟩
  · rintro ⟨arc,ha,target,member⟩
    exact ⟨arc,ha,target,member⟩

theorem marked_tower_physical_tree_ENTIRE_canonical_level_data
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (frame : MarkedTowerPhysicalLevelFrame state.carrier)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (admissible : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children))
    (pins : markedTowerPhysicalTreePins (.node frame sources children) state.header state.marks)
    (graph : markedTowerPhysicalTreeRelation (.node frame sources children)=state.relation) :
    towerIndependentPhysicalLevelData frame.root
      (markedTowerPhysicalTreeInflationData state.vertices frame sources children admissible)=
      markedTowerCanonicalPhysicalLevelData state loopless := by
  exact marked_tower_independent_ENTIRE_canonical_physical_data state loopless frame.entryIn frame.root
    (markedTowerPhysicalTreeInflationData state.vertices frame sources children admissible)
    frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat pins.1
    ((marked_tower_physical_tree_ENTIRE_independent_inflation state.vertices frame sources children admissible).trans graph)
theorem marked_tower_original_core_ADMISSIBLE_physical_tree_node
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (a : state.carrier) (different : a≠state.header)
    (children : ∀ q,∀ fat : MarkedTowerPhysicalCellFat (markedTowerOriginalPhysicalLevelFrame state) q,
      ∃ code : MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell (markedLevelLabel state) q)),
        markedTowerPhysicalTreeRelation code=
          (markedTowerVaryingChosenChildState state (markedTowerOriginalReturnChoices state loopless a different) q).relation ∧
        markedTowerPhysicalTreePins code
          (markedTowerVaryingChosenChildState state (markedTowerOriginalReturnChoices state loopless a different) q).header
          (markedTowerVaryingChosenChildState state (markedTowerOriginalReturnChoices state loopless a different) q).marks ∧
        MarkedTowerPhysicalTreeFaithfulReturns code ∧ MarkedTowerPhysicalTreeBodyAdmissible code) :
    ∃ code : MarkedTowerPhysicalTreeCode state.carrier,
      markedTowerPhysicalTreeRelation code=state.relation ∧
      markedTowerPhysicalTreePins code state.header state.marks ∧
      MarkedTowerPhysicalTreeFaithfulReturns code ∧ MarkedTowerPhysicalTreeBodyAdmissible code := by
  let choices := markedTowerOriginalReturnChoices state loopless a different
  let codes := fun q fat => Classical.choose (children q fat)
  let code := markedTowerVaryingPhysicalTreeCode state choices codes
  have exactChildren : ∀ q fat,markedTowerPhysicalTreeRelation (codes q fat)=(choices.val.returns q).graph.val :=
    fun q fat => (Classical.choose_spec (children q fat)).1
  have same := marked_tower_varying_physical_tree_ENTIRE_relation state choices codes exactChildren
  have graph := congrArg Subtype.val (marked_tower_varying_ENTIRE_graph_choices_graph state
    (markedLevelLabel state a) (markedLevelLabel state state.header)
    (fun same => different ((marked_level_root_fiber state a).mp same)) (markedTowerOriginalVaryingGraph state loopless))
  refine ⟨code,same.trans graph,?_,?_,?_⟩
  · change markedLevelEntry state (markedLevelLabel state state.header)=state.header ∧ _
    refine ⟨marked_level_entry_root state,?_⟩
    intro q fat
    have pins := (Classical.choose_spec (children q fat)).2.1
    apply Eq.mp _ pins
    congr 1
    funext v
    cases v <;> rfl
  · change ∀ q fat,markedTowerPhysicalTreeRelation (codes q fat)=
      returnRelation (markedTowerPhysicalTreeRelation code)
        (fun a => markedLevelLabel state a=q) ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩ ∧ _
    intro q fat
    constructor
    · exact (exactChildren q fat).trans
        ((marked_tower_varying_assembled_ALL_return_graphs_exact state choices q).symm.trans
          (congrArg (fun E => returnRelation E (fun a => markedLevelLabel state a=q)
            ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩) same).symm)
    · exact (Classical.choose_spec (children q fat)).2.2.1
  · change ∀ q fat, _
    intro q fat
    constructor
    · change (Strong (fun x y : SelfcoreTowerCell (markedLevelLabel state) q =>
          markedTowerPhysicalTreeRelation (codes q fat) (some x) (some y)) ∧
        Loopless (fun x y : SelfcoreTowerCell (markedLevelLabel state) q =>
          markedTowerPhysicalTreeRelation (codes q fat) (some x) (some y)) ∧
        T1T2Collapse (fun x y : SelfcoreTowerCell (markedLevelLabel state) q =>
          markedTowerPhysicalTreeRelation (codes q fat) (some x) (some y))
          ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩)
      let body := selfcoreTowerReturnBodyGraph
        (subtypeListing state.vertices (fun a => markedLevelLabel state a=q)) (choices.val.returns q)
      have sameBody : (fun x y => markedTowerPhysicalTreeRelation (codes q fat) (some x) (some y))=body.val := by
        funext x y
        dsimp only [body, selfcoreTowerReturnBodyGraph]
        exact congrFun (congrFun (exactChildren q fat) (some x)) (some y)
      rw [sameBody]
      exact body.property
    · exact (Classical.choose_spec (children q fat)).2.2.2


theorem marked_return_ENTIRE_original_joint_core_ADMISSIBLE_graphless_tree
    (state : MarkedStrongState.{u}) (context : MarkedReturnContext state)
    (loopless : Loopless state.relation) (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    ∃ code : MarkedTowerPhysicalTreeCode state.carrier,markedTowerPhysicalTreeRelation code=state.relation ∧ markedTowerPhysicalTreePins code state.header state.marks ∧ MarkedTowerPhysicalTreeFaithfulReturns code ∧ MarkedTowerPhysicalTreeBodyAdmissible code := by
  have build : ∀ n,∀ state : MarkedStrongState.{u},∀ context : MarkedReturnContext state,
      state.vertices.elements.length-1≤n → Loopless state.relation →
      state.AllMarksValid ∧ CoreSelfcoreShape state →
      ∃ code : MarkedTowerPhysicalTreeCode state.carrier,markedTowerPhysicalTreeRelation code=state.relation ∧ markedTowerPhysicalTreePins code state.header state.marks ∧ MarkedTowerPhysicalTreeFaithfulReturns code ∧ MarkedTowerPhysicalTreeBodyAdmissible code := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro state context bounded loopless accepted
      let choices := markedTowerOriginalReturnChoices state loopless context.fresh context.different
      have same := marked_tower_original_return_choices_ENTIRE_state state loopless context.fresh context.different
      have all : (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices)).AllMarksValid ∧
          CoreSelfcoreShape (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices)) := by
        rw [same]; exact accepted
      have independent := (marked_tower_varying_ENTIRE_original_core_independent_cells state choices).mp all.2
      have recursive := (marked_tower_varying_ENTIRE_original_joint_core_actual_recursive_choices state choices).mp all
      have validChildren := (marked_tower_varying_ENTIRE_recursive_mark_conjunction state choices).mp all.1
      apply marked_tower_original_core_ADMISSIBLE_physical_tree_node state loopless context.fresh context.different
      intro q fat
      have proper := marked_tower_physical_fat_cell_nonroot state q fat
      have marked := marked_tower_varying_independent_ALL_fat_cells_marked state choices independent q proper fat
      let child := markedTowerVaryingChosenChildState state choices q
      have strict := marked_tower_varying_chosen_child_physical_rank_lt state context choices q proper marked
      exact ih (child.vertices.elements.length-1) (Nat.lt_of_lt_of_le strict bounded) child
        (markedTowerVaryingChosenChildReturnContext state choices q) (Nat.le_refl _)
        (choices.val.returns q).graph.property.2.1
        ⟨validChildren.2 q proper marked,recursive.2.1 q proper⟩
  exact build (state.vertices.elements.length-1) state context (Nat.le_refl _) loopless accepted


theorem marked_ENTIRE_original_joint_core_ADMISSIBLE_graphless_tree
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    ∃ code : MarkedTowerPhysicalTreeCode state.carrier,markedTowerPhysicalTreeRelation code=state.relation ∧ markedTowerPhysicalTreePins code state.header state.marks ∧ MarkedTowerPhysicalTreeFaithfulReturns code ∧ MarkedTowerPhysicalTreeBodyAdmissible code := by
  by_cases nonheader : ∃ a,a≠state.header
  · obtain ⟨a,different⟩ := nonheader
    let choices := markedTowerOriginalReturnChoices state loopless a different
    have same := marked_tower_original_return_choices_ENTIRE_state state loopless a different
    have all : (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices)).AllMarksValid ∧
        CoreSelfcoreShape (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices)) := by
      rw [same]; exact accepted
    have independent := (marked_tower_varying_ENTIRE_original_core_independent_cells state choices).mp all.2
    have recursive := (marked_tower_varying_ENTIRE_original_joint_core_actual_recursive_choices state choices).mp all
    have validChildren := (marked_tower_varying_ENTIRE_recursive_mark_conjunction state choices).mp all.1
    apply marked_tower_original_core_ADMISSIBLE_physical_tree_node state loopless a different
    intro q fat
    have proper := marked_tower_physical_fat_cell_nonroot state q fat
    have marked := marked_tower_varying_independent_ALL_fat_cells_marked state choices independent q proper fat
    exact marked_return_ENTIRE_original_joint_core_ADMISSIBLE_graphless_tree
      (markedTowerVaryingChosenChildState state choices q) (markedTowerVaryingChosenChildReturnContext state choices q)
      (choices.val.returns q).graph.property.2.1 ⟨validChildren.2 q proper marked,recursive.2.1 q proper⟩
  · have singleton : ∀ a : state.carrier,a=state.header := by
      intro a
      by_cases same : a=state.header
      · exact same
      · exact False.elim (nonheader ⟨a,same⟩)
    let frame := markedTowerOriginalPhysicalLevelFrame state
    have noFat : ∀ q,¬ MarkedTowerPhysicalCellFat frame q := by
      intro q ⟨a,b,ha,hb,ne⟩
      exact ne ((singleton a).trans (singleton b).symm)
    have noArc : ∀ arc : SelfcoreTowerArc frame.outer.val,False := by
      intro arc
      have qroot : ∀ q : frame.quotient,q=frame.root := by
        intro q
        exact (frame.entryIn q).symm.trans (congrArg frame.owner (singleton (frame.entry q)))
      have same : arc.val.2=arc.val.1 := (qroot arc.val.2).trans (qroot arc.val.1).symm
      exact frame.outer.property.2.1 arc.val.1 ((Iff.of_eq (congrArg (frame.outer.val arc.val.1) same)).mp arc.property)
    let sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
        {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a} := fun arc => False.elim (noArc arc)
    let children : ∀ q,MarkedTowerPhysicalCellFat frame q →
        MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)) := fun q fat => False.elim (noFat q fat)
    refine ⟨.node frame sources children,?_⟩
    constructor
    · funext a b
      apply propext
      constructor
      · intro edge
        rcases edge with ⟨q,ha,hb,fat,_⟩ | ⟨different,_,_⟩
        · exact False.elim (noFat q fat)
        · exact False.elim (different (congrArg frame.owner ((singleton a).trans (singleton b).symm)))
      · intro edge
        have same := (singleton a).trans (singleton b).symm
        exact False.elim (loopless a (same.symm ▸ edge))
    · constructor
      · exact ⟨marked_level_entry_root state,fun q fat => False.elim (noFat q fat)⟩
      · exact ⟨fun q fat => False.elim (noFat q fat),fun q fat => False.elim (noFat q fat)⟩



theorem marked_ENTIRE_original_joint_core_ADMISSIBLE_independent_level_recovery
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    ∃ frame : MarkedTowerPhysicalLevelFrame state.carrier,
    ∃ sources : (∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a}),
    ∃ children : (∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q))),
    ∃ admissible : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children),
      markedTowerPhysicalTreeRelation (.node frame sources children)=state.relation ∧
      markedTowerPhysicalTreePins (.node frame sources children) state.header state.marks ∧
      MarkedTowerPhysicalTreeFaithfulReturns (.node frame sources children) ∧
      singleEntryInflationRelation
        (markedTowerPhysicalTreeInflationData state.vertices frame sources children admissible)=state.relation ∧
      towerIndependentPhysicalLevelData frame.root
        (markedTowerPhysicalTreeInflationData state.vertices frame sources children admissible)=
        markedTowerCanonicalPhysicalLevelData state loopless := by
  obtain ⟨code,graph,pins,faithful,admissible⟩ :=
    marked_ENTIRE_original_joint_core_ADMISSIBLE_graphless_tree state loopless accepted
  cases code with
  | node frame sources children =>
    exact ⟨frame,sources,children,admissible,graph,pins,faithful,
      (marked_tower_physical_tree_ENTIRE_independent_inflation state.vertices frame sources children admissible).trans graph,
      marked_tower_physical_tree_ENTIRE_canonical_level_data state loopless frame sources children admissible pins graph⟩


end RecursiveBodyAdmissibility


section RecursiveAdmissibleNormalization
universe u

noncomputable def markedTowerPhysicalRelabelBodyIso
    {C D : Type u} (code : MarkedTowerPhysicalTreeCode (Option C))
    (labels : LabelIso C D) :
    GraphIso (fun a b => markedTowerPhysicalTreeRelation code (some a) (some b))
      (fun a b => markedTowerPhysicalTreeRelation
        (markedTowerPhysicalTreeRelabel code (protectedOptionLabels labels)) (some a) (some b)) where
  forward := labels.forward
  backward := labels.backward
  left_inverse := labels.left_inverse
  right_inverse := labels.right_inverse
  edge_iff := fun a b => (marked_tower_physical_tree_relabel_ENTIRE_relation code
    (protectedOptionLabels labels) (some a) (some b)).symm

theorem marked_tower_physical_tree_relabel_ENTIRE_body_validity
    {C D : Type u} (code : MarkedTowerPhysicalTreeCode (Option C))
    (labels : LabelIso C D) (target : FiniteListing D) (root : C) (port : D)
    (roots : labels.forward root=port)
    (valid : Strong (fun a b => markedTowerPhysicalTreeRelation code (some a) (some b)) ∧
      Loopless (fun a b => markedTowerPhysicalTreeRelation code (some a) (some b)) ∧
      T1T2Collapse (fun a b => markedTowerPhysicalTreeRelation code (some a) (some b)) root) :
    Strong (fun a b => markedTowerPhysicalTreeRelation
        (markedTowerPhysicalTreeRelabel code (protectedOptionLabels labels)) (some a) (some b)) ∧
    Loopless (fun a b => markedTowerPhysicalTreeRelation
        (markedTowerPhysicalTreeRelabel code (protectedOptionLabels labels)) (some a) (some b)) ∧
    T1T2Collapse (fun a b => markedTowerPhysicalTreeRelation
        (markedTowerPhysicalTreeRelabel code (protectedOptionLabels labels)) (some a) (some b)) port := by
  let iso := markedTowerPhysicalRelabelBodyIso code labels
  have strong := graph_iso_strong iso valid.1
  refine ⟨strong,?_,?_⟩
  · intro a edge
    have old := (iso.symm.edge_iff a a).mp edge
    exact valid.2.1 (labels.backward a) old
  · apply (finite_collapse_iff_hu target.elements target.complete (strong port)).mpr
    exact roots ▸ iso_hu iso (collapse_hu valid.2.2)

theorem marked_tower_physical_tree_relabel_ALL_body_admissibility
    {C : Type u} (code : MarkedTowerPhysicalTreeCode C)
    (admissible : MarkedTowerPhysicalTreeBodyAdmissible code)
    {D : Type u} (labels : LabelIso C D) (target : FiniteListing D) :
    MarkedTowerPhysicalTreeBodyAdmissible (markedTowerPhysicalTreeRelabel code labels) := by
  induction code generalizing D with
  | node frame sources children ih =>
    intro q fat
    let oldFat := (marked_tower_physical_frame_relabel_fat_iff labels frame q).mpr fat
    let cell := markedTowerPhysicalCellRelabel labels frame q
    let vertices := subtypeListing target (fun a => (markedTowerPhysicalFrameRelabel labels frame).owner a=q)
    constructor
    · exact marked_tower_physical_tree_relabel_ENTIRE_body_validity (children q oldFat) cell vertices
        ⟨frame.entry q,frame.entryIn q⟩
        ⟨(markedTowerPhysicalFrameRelabel labels frame).entry q,(markedTowerPhysicalFrameRelabel labels frame).entryIn q⟩
        (Subtype.ext rfl) (admissible q oldFat).1
    · exact ih q oldFat (admissible q oldFat).2 (protectedOptionLabels cell) (optionListing vertices)

theorem marked_tower_physical_node_reindex_ALL_body_admissibility
    {C R : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (admissible : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children))
    (labels : LabelIso frame.quotient R) :
    MarkedTowerPhysicalTreeBodyAdmissible (markedTowerPhysicalNodeReindex frame sources children labels) := by
  intro q fat
  let oldFat := (marked_tower_physical_reindex_fat_iff frame labels q).mpr fat
  let cell := markedTowerPhysicalReindexCellIso frame labels q
  let listing := subtypeListing vertices (fun a => (markedTowerPhysicalFrameReindex frame labels).owner a=q)
  constructor
  · exact marked_tower_physical_tree_relabel_ENTIRE_body_validity (children (labels.backward q) oldFat)
      cell listing ⟨frame.entry (labels.backward q),frame.entryIn (labels.backward q)⟩
      ⟨(markedTowerPhysicalFrameReindex frame labels).entry q,(markedTowerPhysicalFrameReindex frame labels).entryIn q⟩
      (Subtype.ext rfl) (admissible (labels.backward q) oldFat).1
  · exact marked_tower_physical_tree_relabel_ALL_body_admissibility _
      (admissible (labels.backward q) oldFat).2 (protectedOptionLabels cell) (optionListing listing)

theorem marked_tower_physical_tree_normalize_ALL_body_admissibility
    {C : Type u} (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C)
    (admissible : MarkedTowerPhysicalTreeBodyAdmissible code) :
    MarkedTowerPhysicalTreeBodyAdmissible (markedTowerPhysicalTreeNormalize code) := by
  induction code with
  | node frame sources children ih =>
    apply marked_tower_physical_node_reindex_ALL_body_admissibility vertices frame sources
      (fun q fat => markedTowerPhysicalTreeNormalize (children q fat)) _ (markedTowerPhysicalEntryPointLabels frame)
    intro q fat
    constructor
    · have same := marked_tower_physical_tree_normalize_ENTIRE_relation (children q fat)
      change (Strong (fun a b : SelfcoreTowerCell frame.owner q =>
          markedTowerPhysicalTreeRelation (markedTowerPhysicalTreeNormalize (children q fat)) (some a) (some b)) ∧
        Loopless (fun a b : SelfcoreTowerCell frame.owner q =>
          markedTowerPhysicalTreeRelation (markedTowerPhysicalTreeNormalize (children q fat)) (some a) (some b)) ∧
        T1T2Collapse (fun a b : SelfcoreTowerCell frame.owner q =>
          markedTowerPhysicalTreeRelation (markedTowerPhysicalTreeNormalize (children q fat)) (some a) (some b))
          ⟨frame.entry q,frame.entryIn q⟩)
      rw [same]
      exact (admissible q fat).1
    · exact ih q fat (optionListing (subtypeListing vertices (fun a => frame.owner a=q))) (admissible q fat).2


noncomputable def markedTowerOriginalJointCoreToAdmissiblePhysicalTree
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) : MarkedTowerPhysicalTreeCode state.carrier :=
  Classical.choose (marked_ENTIRE_original_joint_core_ADMISSIBLE_graphless_tree state loopless accepted)

noncomputable def markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) : MarkedTowerPhysicalTreeCode state.carrier :=
  markedTowerPhysicalTreeNormalize (markedTowerOriginalJointCoreToAdmissiblePhysicalTree state loopless accepted)

theorem marked_ENTIRE_original_joint_core_ADMISSIBLE_normalized_tree_graph_pins_and_returns
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    markedTowerPhysicalTreeRelation (markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless accepted)=state.relation ∧
    markedTowerPhysicalTreePins (markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless accepted) state.header state.marks ∧
    MarkedTowerPhysicalTreeFaithfulReturns (markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless accepted) ∧
    MarkedTowerPhysicalTreeBodyAdmissible (markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless accepted) := by
  have original := Classical.choose_spec (marked_ENTIRE_original_joint_core_ADMISSIBLE_graphless_tree state loopless accepted)
  exact ⟨(marked_tower_physical_tree_normalize_ENTIRE_relation _).trans original.1,
    (marked_tower_physical_tree_normalize_ENTIRE_pins _ state.header state.marks).mpr original.2.1,
    marked_tower_physical_tree_normalize_ALL_faithful_returns _ original.2.2.1,
    marked_tower_physical_tree_normalize_ALL_body_admissibility state.vertices _ original.2.2.2⟩

theorem marked_ENTIRE_original_joint_core_NORMALIZED_independent_level_recovery
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    ∃ frame : MarkedTowerPhysicalLevelFrame state.carrier,
    ∃ sources : (∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a}),
    ∃ children : (∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q))),
    ∃ admissible : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children),
      markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless accepted=.node frame sources children ∧
      markedTowerPhysicalTreeRelation (.node frame sources children)=state.relation ∧
      markedTowerPhysicalTreePins (.node frame sources children) state.header state.marks ∧
      MarkedTowerPhysicalTreeFaithfulReturns (.node frame sources children) ∧
      singleEntryInflationRelation
        (markedTowerPhysicalTreeInflationData state.vertices frame sources children admissible)=state.relation ∧
      towerIndependentPhysicalLevelData frame.root
        (markedTowerPhysicalTreeInflationData state.vertices frame sources children admissible)=
        markedTowerCanonicalPhysicalLevelData state loopless := by
  have spec := marked_ENTIRE_original_joint_core_ADMISSIBLE_normalized_tree_graph_pins_and_returns state loopless accepted
  generalize eq : markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless accepted=code at spec ⊢
  cases code with
  | node frame sources children =>
    exact ⟨frame,sources,children,spec.2.2.2,rfl,spec.1,spec.2.1,spec.2.2.1,
      (marked_tower_physical_tree_ENTIRE_independent_inflation state.vertices frame sources children spec.2.2.2).trans spec.1,
      marked_tower_physical_tree_ENTIRE_canonical_level_data state loopless frame sources children spec.2.2.2 spec.2.1 spec.1⟩


end RecursiveAdmissibleNormalization


section OriginalRecursiveCoreAdmissibility
universe u
open Classical

def TowerPhysicalJointCore {C : Type u} (E : C → C → Prop) (header : C) (marks : C → Prop) : Prop :=
  (∀ a,marks a → T1T2Collapse E a) ∧
  (∀ T b,HierarchyDescent E (fun _ => True) header T b →
    ¬ T header → (∀ a,T a → ¬ marks a) → ∃ a,T=fun b => b=a)

theorem tower_physical_joint_core_transport
    (state : MarkedStrongState.{u}) (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    {C : Type u} (vertices : FiniteListing C) (E : C → C → Prop) (header : C) (marks : C → Prop)
    (iso : GraphIso state.relation E) (roots : iso.forward state.header=header)
    (marked : ∀ a,state.marks a ↔ marks (iso.forward a)) : TowerPhysicalJointCore E header marks := by
  have strong := graph_iso_strong iso state.strong
  have valid : T1T2Collapse E header := roots ▸
    (finite_graph_iso_collapse_iff state.vertices vertices iso state.header (state.strong state.header)).mp state.headerValid
  let target : MarkedStrongState.{u} := ⟨C,vertices,E,header,marks,strong,valid⟩
  exact ⟨(marked_state_joint_validity_relabel state target iso marked).mp accepted.1,
    marked_core_selfcore_shape_relabel state target iso roots marked accepted.2⟩

theorem marked_tower_physical_tree_ALL_actual_child_joint_cores
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (frame : MarkedTowerPhysicalLevelFrame state.carrier)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (admissible : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children))
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns (.node frame sources children))
    (pins : markedTowerPhysicalTreePins (.node frame sources children) state.header state.marks)
    (graph : markedTowerPhysicalTreeRelation (.node frame sources children)=state.relation) :
    ∀ q fat,TowerPhysicalJointCore (markedTowerPhysicalTreeRelation (children q fat))
      (some ⟨frame.entry q,frame.entryIn q⟩)
      (fun v => match v with | none => False | some a => state.marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩) := by
  let data := markedTowerPhysicalTreeInflationData state.vertices frame sources children admissible
  have same : singleEntryInflationRelation data=state.relation :=
    (marked_tower_physical_tree_ENTIRE_independent_inflation state.vertices frame sources children admissible).trans graph
  let level := markedTowerIndependentCanonicalLevelIso state loopless frame.entryIn frame.root data
    frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat pins.1 same
  intro q fat
  have different : q≠frame.root := by
    intro eq
    obtain ⟨a,b,ha,hb,ne⟩ := fat
    exact ne ((frame.singletonRoot a (ha.trans eq)).trans (frame.singletonRoot b (hb.trans eq)).symm)
  have rootCoord : level.forward frame.root=markedLevelLabel state state.header := congrArg (markedLevelLabel state) pins.1
  have proper : level.forward q≠markedLevelLabel state state.header :=
    fun eq => different (label_iso_injective level (eq.trans rootCoord.symm))
  have entryNe : frame.entry q≠state.header := by
    intro eq
    exact different ((frame.entryIn q).symm.trans ((congrArg frame.owner eq).trans ((congrArg frame.owner pins.1).symm.trans (frame.entryIn frame.root))))
  let choices := markedTowerOriginalReturnChoices state loopless (frame.entry q) entryNe
  have stateSame := marked_tower_original_return_choices_ENTIRE_state state loopless (frame.entry q) entryNe
  have all : (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices)).AllMarksValid ∧
      CoreSelfcoreShape (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state choices)) := by
    rw [stateSame]; exact accepted
  have independent := (marked_tower_varying_ENTIRE_original_core_independent_cells state choices).mp all.2
  have actual := (marked_tower_varying_ENTIRE_original_joint_core_actual_recursive_choices state choices).mp all
  have validChildren := (marked_tower_varying_ENTIRE_recursive_mark_conjunction state choices).mp all.1
  have canonicalFat : MarkedTowerPhysicalCellFat (markedTowerOriginalPhysicalLevelFrame state) (level.forward q) := by
    obtain ⟨a,b,ha,hb,ne⟩ := fat
    have coords := marked_tower_independent_ALL_canonical_quotient_coordinates state loopless frame.entryIn frame.root data
      frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat pins.1 same
    exact ⟨a,b,(coords a).symm.trans (congrArg level.forward ha),
      (coords b).symm.trans (congrArg level.forward hb),ne⟩
  have marked := marked_tower_varying_independent_ALL_fat_cells_marked state choices independent (level.forward q) proper canonicalFat
  let child := markedTowerVaryingChosenChildState state choices (level.forward q)
  have childAccepted : child.AllMarksValid ∧ CoreSelfcoreShape child :=
    ⟨validChildren.2 (level.forward q) proper marked,actual.2.1 (level.forward q) proper⟩
  have assembled : (markedTowerVaryingChoicesToGraph state choices).val=state.relation := by
    exact congrArg Subtype.val (marked_tower_varying_ENTIRE_graph_choices_graph state
      (markedLevelLabel state (frame.entry q)) (markedLevelLabel state state.header)
      (fun eq => entryNe ((marked_level_root_fiber state (frame.entry q)).mp eq))
      (markedTowerOriginalVaryingGraph state loopless))
  have returned : child.relation=returnRelation state.relation
      (fun a => markedLevelLabel state a=level.forward q)
      ⟨markedLevelEntry state (level.forward q),(marked_level_entry_spec state (level.forward q)).1⟩ :=
    (marked_tower_varying_assembled_ALL_return_graphs_exact state choices (level.forward q)).symm.trans
      (congrArg (fun E => returnRelation E (fun a => markedLevelLabel state a=level.forward q)
        ⟨markedLevelEntry state (level.forward q),(marked_level_entry_spec state (level.forward q)).1⟩) assembled)
  let base := markedTowerIndependentCanonicalChildReturnIso state loopless frame.entryIn frame.root data
    frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat pins.1 same q
  have childGraph : markedTowerPhysicalTreeRelation (children q fat)=
      returnRelation (singleEntryInflationRelation data) (fun a => frame.owner a=q) ⟨frame.entry q,frame.entryIn q⟩ :=
    (faithful q fat).1.trans (congrArg (fun E => returnRelation E (fun a => frame.owner a=q)
      ⟨frame.entry q,frame.entryIn q⟩)
      (marked_tower_physical_tree_ENTIRE_independent_inflation state.vertices frame sources children admissible)).symm
  let iso : GraphIso (markedTowerPhysicalTreeRelation (children q fat)) child.relation :=
    ⟨base.forward,base.backward,base.left_inverse,base.right_inverse,fun a b =>
      (Iff.of_eq (congrFun (congrFun childGraph a) b)).trans ((base.edge_iff a b).trans
        (Iff.of_eq (congrFun (congrFun returned (base.forward a)) (base.forward b))).symm)⟩
  have roots : iso.forward (some ⟨frame.entry q,frame.entryIn q⟩)=child.header := by
    apply congrArg some
    apply Subtype.ext
    exact (marked_tower_independent_ALL_canonical_entry_coordinates state loopless frame.entryIn frame.root data
      frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat pins.1 same q).symm
  have markCoords : ∀ a,
      (match a with | none => False | some b => state.marks b.val ∧ b≠⟨frame.entry q,frame.entryIn q⟩) ↔ child.marks (iso.forward a) :=
    by
      intro a
      have coords := marked_tower_independent_ALL_canonical_child_mark_pins state loopless frame.entryIn frame.root data
        frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat pins.1 same q a
      dsimp only [child,iso,markedTowerVaryingChosenChildState]
      apply Eq.mp _ coords
      congr 1
      all_goals cases a <;> rfl
  apply tower_physical_joint_core_transport child childAccepted
    (optionListing (subtypeListing state.vertices (fun a => frame.owner a=q))) _ _ _ iso.symm
    ((congrArg iso.backward roots).symm.trans (iso.left_inverse _))
  intro a
  exact ((markCoords (iso.backward a)).trans (Iff.of_eq (congrArg child.marks (iso.right_inverse a)))).symm


def MarkedTowerPhysicalTreeCoreAdmissible {C : Type u} :
    MarkedTowerPhysicalTreeCode C → C → (C → Prop) → Prop
  | .node frame sources children => fun header marks =>
    TowerPhysicalJointCore (markedTowerPhysicalTreeRelation (.node frame sources children)) header marks ∧
    ∀ q fat,MarkedTowerPhysicalTreeCoreAdmissible (children q fat)
      (some ⟨frame.entry q,frame.entryIn q⟩)
      (fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩)

theorem marked_tower_physical_tree_ENTIRE_original_recursive_core_admissibility
    {C : Type u} (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C)
    (header : C) (marks : C → Prop)
    (body : MarkedTowerPhysicalTreeBodyAdmissible code)
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns code)
    (pins : markedTowerPhysicalTreePins code header marks)
    (accepted : TowerPhysicalJointCore (markedTowerPhysicalTreeRelation code) header marks) :
    MarkedTowerPhysicalTreeCoreAdmissible code header marks := by
  induction code with
  | node frame sources children ih =>
    constructor
    · exact accepted
    · intro q fat
      apply ih q fat (optionListing (subtypeListing vertices (fun a => frame.owner a=q)))
        (some ⟨frame.entry q,frame.entryIn q⟩)
        (fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩)
        (body q fat).2 (faithful q fat).2 (pins.2 q fat)
      let data := markedTowerPhysicalTreeInflationData vertices frame sources children body
      let state := selfcoreIndependentInflationState vertices frame.entryIn frame.root frame.outer data marks
      have graph : singleEntryInflationRelation data=markedTowerPhysicalTreeRelation (.node frame sources children) :=
        marked_tower_physical_tree_ENTIRE_independent_inflation vertices frame sources children body
      have joint : state.AllMarksValid ∧ CoreSelfcoreShape state := by
        change TowerPhysicalJointCore (singleEntryInflationRelation data) (frame.entry frame.root) marks
        rw [graph,pins.1]
        exact accepted
      apply Eq.mp _ (marked_tower_physical_tree_ALL_actual_child_joint_cores state (single_entry_inflation_loopless data) joint
        frame sources children body faithful ⟨rfl,pins.2⟩ graph.symm q fat)
      congr 1
      funext v
      cases v <;> rfl

theorem marked_ENTIRE_original_joint_core_NORMALIZED_graph_pins_returns_body_and_core
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    markedTowerPhysicalTreeRelation (markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless accepted)=state.relation ∧
    markedTowerPhysicalTreePins (markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless accepted) state.header state.marks ∧
    MarkedTowerPhysicalTreeFaithfulReturns (markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless accepted) ∧
    MarkedTowerPhysicalTreeBodyAdmissible (markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless accepted) ∧
    MarkedTowerPhysicalTreeCoreAdmissible (markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless accepted) state.header state.marks := by
  have spec := marked_ENTIRE_original_joint_core_ADMISSIBLE_normalized_tree_graph_pins_and_returns state loopless accepted
  refine ⟨spec.1,spec.2.1,spec.2.2.1,spec.2.2.2,?_⟩
  apply marked_tower_physical_tree_ENTIRE_original_recursive_core_admissibility state.vertices _ state.header state.marks
    spec.2.2.2 spec.2.2.1 spec.2.1
  rw [spec.1]
  exact accepted


def MarkedTowerPhysicalTreeIndependentCoreCells {C : Type u} :
    MarkedTowerPhysicalTreeCode C → (C → Prop) → Prop
  | .node frame _ children => fun marks =>
    (∀ q,q≠frame.root → ∀ S e,
      HierarchyDescent (markedTowerPhysicalTreeInternal frame children) (fun a => frame.owner a=q) (frame.entry q) S e →
      (∀ a,S a → ¬ marks a) → ∃ a,S=fun b => b=a) ∧
    ∀ q fat,MarkedTowerPhysicalTreeIndependentCoreCells (children q fat)
      (fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩)

theorem marked_tower_physical_tree_ALL_independent_internal_core_cells
    {C : Type u} (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C)
    (header : C) (marks : C → Prop) (body : MarkedTowerPhysicalTreeBodyAdmissible code)
    (pins : markedTowerPhysicalTreePins code header marks)
    (core : MarkedTowerPhysicalTreeCoreAdmissible code header marks) :
    MarkedTowerPhysicalTreeIndependentCoreCells code marks := by
  induction code with
  | node frame sources children ih =>
    constructor
    · let data := markedTowerPhysicalTreeInflationData vertices frame sources children body
      let state := selfcoreIndependentInflationState vertices frame.entryIn frame.root frame.outer data marks
      have graph := marked_tower_physical_tree_ENTIRE_independent_inflation vertices frame sources children body
      have shape : CoreSelfcoreShape state := by
        change ∀ S e,HierarchyDescent (singleEntryInflationRelation data) (fun _ => True) (frame.entry frame.root) S e →
          ¬ S (frame.entry frame.root) → (∀ a,S a → ¬ marks a) → ∃ a,S=fun b => b=a
        rw [graph,pins.1]
        exact core.1.2
      exact (selfcore_independent_inflation_original_core_shape_local_cells_iff vertices frame.entryIn
        frame.root frame.outer data marks frame.singletonRoot frame.flat).mp shape
    · intro q fat
      exact ih q fat (optionListing (subtypeListing vertices (fun a => frame.owner a=q)))
        (some ⟨frame.entry q,frame.entryIn q⟩) _ (body q fat).2 (pins.2 q fat) (core.2 q fat)

theorem marked_ENTIRE_original_joint_core_NORMALIZED_all_independent_internal_cells
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    MarkedTowerPhysicalTreeIndependentCoreCells
      (markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless accepted) state.marks := by
  have spec := marked_ENTIRE_original_joint_core_NORMALIZED_graph_pins_returns_body_and_core state loopless accepted
  exact marked_tower_physical_tree_ALL_independent_internal_core_cells state.vertices _ state.header state.marks
    spec.2.2.2.1 spec.2.1 spec.2.2.2.2


end OriginalRecursiveCoreAdmissibility

section WholePhysicalCodeRecovery
universe u
open Classical

/-! Whole physical recursive-code recovery retains independent source subsets
and every child coordinate. Arbitrary quotient carriers are compared through
explicit coordinate bijections; this is not syntactic equality of raw codes.
The native tower alphabet, histogram lifts and counting joins remain separate. -/


noncomputable def markedTowerPhysicalTreeLevelData {C : Type u} :
    MarkedTowerPhysicalTreeCode C → TowerPhysicalLevelData C
  | .node frame sources children => {
      header := frame.entry frame.root
      owner := fun a => frame.entry (frame.owner a)
      internal := markedTowerPhysicalTreeInternal frame children
      shots := fun a b => ∃ arc : SelfcoreTowerArc frame.outer.val,
        ∃ ha : frame.owner a=arc.val.1,b=frame.entry arc.val.2 ∧ (sources arc).val ⟨a,ha⟩ }

theorem marked_tower_physical_tree_level_data_independent {C : Type u}
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (body : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children)) :
    markedTowerPhysicalTreeLevelData (.node frame sources children)=
      towerIndependentPhysicalLevelData frame.root
        (markedTowerPhysicalTreeInflationData vertices frame sources children body) := by
  dsimp only [markedTowerPhysicalTreeLevelData, towerIndependentPhysicalLevelData, markedTowerPhysicalTreeInflationData]
  congr 1
  funext a b
  apply propext
  constructor
  · rintro ⟨arc,ha,target,member⟩
    exact ⟨arc.val.2,target,arc,ha,rfl,member⟩
  · rintro ⟨q,target,arc,ha,same,member⟩
    exact ⟨arc,ha,target.trans (congrArg frame.entry same.symm),member⟩

theorem marked_tower_physical_tree_level_data_relabel_ALL_coordinates
    {C D : Type u} (code : MarkedTowerPhysicalTreeCode C) (labels : LabelIso C D) :
    let old := markedTowerPhysicalTreeLevelData code
    let new := markedTowerPhysicalTreeLevelData (markedTowerPhysicalTreeRelabel code labels)
    new.header=labels.forward old.header ∧
    (∀ a,new.owner (labels.forward a)=labels.forward (old.owner a)) ∧
    (∀ a b,new.internal (labels.forward a) (labels.forward b) ↔ old.internal a b) ∧
    (∀ a b,new.shots (labels.forward a) (labels.forward b) ↔ old.shots a b) := by
  cases code with
  | node frame sources children =>
    refine ⟨rfl,?_,?_,?_⟩
    · intro a
      change labels.forward (frame.entry (frame.owner (labels.backward (labels.forward a))))=_
      rw [labels.left_inverse]
      rfl
    · intro a b
      change (∃ q,∃ ha : (markedTowerPhysicalFrameRelabel labels frame).owner (labels.forward a)=q,
        ∃ hb : (markedTowerPhysicalFrameRelabel labels frame).owner (labels.forward b)=q,∃ fat,
        markedTowerPhysicalTreeRelation
          (markedTowerPhysicalTreeRelabel
            (children q ((marked_tower_physical_frame_relabel_fat_iff labels frame q).mpr fat))
            (protectedOptionLabels (markedTowerPhysicalCellRelabel labels frame q)))
          (some ⟨labels.forward a,ha⟩) (some ⟨labels.forward b,hb⟩)) ↔ _
      constructor
      · rintro ⟨q,ha,hb,fat,edge⟩
        have h1 : frame.owner a=q := by simpa only [markedTowerPhysicalFrameRelabel,labels.left_inverse] using ha
        have h2 : frame.owner b=q := by simpa only [markedTowerPhysicalFrameRelabel,labels.left_inverse] using hb
        refine ⟨q,h1,h2,(marked_tower_physical_frame_relabel_fat_iff labels frame q).mpr fat,?_⟩
        exact (marked_tower_physical_tree_relabel_ENTIRE_relation _
          (protectedOptionLabels (markedTowerPhysicalCellRelabel labels frame q))
          (some ⟨a,h1⟩) (some ⟨b,h2⟩)).mp edge
      · rintro ⟨q,ha,hb,fat,edge⟩
        have h1 : (markedTowerPhysicalFrameRelabel labels frame).owner (labels.forward a)=q := by
          simpa only [markedTowerPhysicalFrameRelabel,labels.left_inverse] using ha
        have h2 : (markedTowerPhysicalFrameRelabel labels frame).owner (labels.forward b)=q := by
          simpa only [markedTowerPhysicalFrameRelabel,labels.left_inverse] using hb
        refine ⟨q,h1,h2,(marked_tower_physical_frame_relabel_fat_iff labels frame q).mp fat,?_⟩
        exact (marked_tower_physical_tree_relabel_ENTIRE_relation _
          (protectedOptionLabels (markedTowerPhysicalCellRelabel labels frame q))
          (some ⟨a,ha⟩) (some ⟨b,hb⟩)).mpr edge
    · intro a b
      change (∃ arc : SelfcoreTowerArc frame.outer.val,
        ∃ ha : frame.owner (labels.backward (labels.forward a))=arc.val.1,
        labels.forward b=labels.forward (frame.entry arc.val.2) ∧
          (sources arc).val ⟨labels.backward (labels.forward a),ha⟩) ↔ _
      simp only [labels.left_inverse]
      constructor
      · rintro ⟨arc,ha,target,member⟩
        exact ⟨arc,ha,label_iso_injective labels target,member⟩
      · rintro ⟨arc,ha,target,member⟩
        exact ⟨arc,ha,congrArg labels.forward target,member⟩


structure MarkedTowerPhysicalFrameCoordinates {C D : Type u} (labels : LabelIso C D)
    (first : MarkedTowerPhysicalLevelFrame C) (second : MarkedTowerPhysicalLevelFrame D) where
  quotient : LabelIso first.quotient second.quotient
  root : quotient.forward first.root=second.root
  owner : ∀ a,quotient.forward (first.owner a)=second.owner (labels.forward a)
  entry : ∀ q,second.entry (quotient.forward q)=labels.forward (first.entry q)

noncomputable def markedTowerPhysicalFrameCoordinatesOfOwners {C D : Type u}
    (labels : LabelIso C D) (first : MarkedTowerPhysicalLevelFrame C) (second : MarkedTowerPhysicalLevelFrame D)
    (owners : ∀ a,labels.forward (first.entry (first.owner a))=second.entry (second.owner (labels.forward a)))
    (header : labels.forward (first.entry first.root)=second.entry second.root) :
    MarkedTowerPhysicalFrameCoordinates labels first second := by
  let forward := fun q => second.owner (labels.forward (first.entry q))
  let backward := fun r => first.owner (labels.backward (second.entry r))
  have entries : ∀ q,second.entry (forward q)=labels.forward (first.entry q) := by
    intro q
    have same := owners (first.entry q)
    rw [first.entryIn] at same
    exact same.symm
  have backEntries : ∀ r,labels.forward (first.entry (backward r))=second.entry r := by
    intro r
    have same := owners (labels.backward (second.entry r))
    rw [labels.right_inverse,second.entryIn] at same
    exact same
  let quotient : LabelIso first.quotient second.quotient := {
    forward := forward
    backward := backward
    left_inverse := fun q => by
      change first.owner (labels.backward (second.entry (forward q)))=q
      rw [entries,labels.left_inverse,first.entryIn]
    right_inverse := fun r => by
      change second.owner (labels.forward (first.entry (backward r)))=r
      rw [backEntries,second.entryIn] }
  refine ⟨quotient,?_,?_,entries⟩
  · change second.owner (labels.forward (first.entry first.root))=second.root
    rw [header,second.entryIn]
  · intro a
    change second.owner (labels.forward (first.entry (first.owner a)))=second.owner (labels.forward a)
    rw [owners,second.entryIn]

noncomputable def markedTowerPhysicalMatchedCellLabels {C D : Type u}
    {labels : LabelIso C D} {first : MarkedTowerPhysicalLevelFrame C} {second : MarkedTowerPhysicalLevelFrame D}
    (coords : MarkedTowerPhysicalFrameCoordinates labels first second) (q : first.quotient) :
    LabelIso (SelfcoreTowerCell first.owner q) (SelfcoreTowerCell second.owner (coords.quotient.forward q)) where
  forward := fun a => ⟨labels.forward a.val,(coords.owner a.val).symm.trans (congrArg coords.quotient.forward a.property)⟩
  backward := fun a => ⟨labels.backward a.val,by
    apply label_iso_injective coords.quotient
    exact (coords.owner (labels.backward a.val)).trans ((congrArg second.owner (labels.right_inverse a.val)).trans a.property)⟩
  left_inverse := fun a => Subtype.ext (labels.left_inverse a.val)
  right_inverse := fun a => Subtype.ext (labels.right_inverse a.val)

theorem marked_tower_physical_matched_ALL_fat_cells {C D : Type u}
    {labels : LabelIso C D} {first : MarkedTowerPhysicalLevelFrame C} {second : MarkedTowerPhysicalLevelFrame D}
    (coords : MarkedTowerPhysicalFrameCoordinates labels first second) (q : first.quotient) :
    MarkedTowerPhysicalCellFat first q ↔ MarkedTowerPhysicalCellFat second (coords.quotient.forward q) := by
  constructor
  · rintro ⟨a,b,ha,hb,ne⟩
    exact ⟨labels.forward a,labels.forward b,(coords.owner a).symm.trans (congrArg coords.quotient.forward ha),
      (coords.owner b).symm.trans (congrArg coords.quotient.forward hb),fun same => ne (label_iso_injective labels same)⟩
  · rintro ⟨a,b,ha,hb,ne⟩
    let cell := markedTowerPhysicalMatchedCellLabels coords q
    exact ⟨(cell.backward ⟨a,ha⟩).val,(cell.backward ⟨b,hb⟩).val,
      (cell.backward ⟨a,ha⟩).property,(cell.backward ⟨b,hb⟩).property,
      fun same => ne ((labels.right_inverse a).symm.trans ((congrArg labels.forward same).trans (labels.right_inverse b)))⟩

noncomputable def MarkedTowerPhysicalTreeCodeCoordinates {C : Type u} :
    (first : MarkedTowerPhysicalTreeCode C) → {D : Type u} →
      MarkedTowerPhysicalTreeCode D → LabelIso C D → Prop
  | .node frame sources children, _, .node other selected nested, labels =>
    ∃ coords : MarkedTowerPhysicalFrameCoordinates labels frame other,
      (∀ a b,(markedTowerPhysicalTreeLevelData (.node frame sources children)).internal a b ↔
        (markedTowerPhysicalTreeLevelData (.node other selected nested)).internal (labels.forward a) (labels.forward b)) ∧
      (∀ a b,(markedTowerPhysicalTreeLevelData (.node frame sources children)).shots a b ↔
        (markedTowerPhysicalTreeLevelData (.node other selected nested)).shots (labels.forward a) (labels.forward b)) ∧
      ∀ q fat,∃ otherFat : MarkedTowerPhysicalCellFat other (coords.quotient.forward q),
        MarkedTowerPhysicalTreeCodeCoordinates (children q fat) (nested (coords.quotient.forward q) otherFat)
          (protectedOptionLabels (markedTowerPhysicalMatchedCellLabels coords q))

theorem marked_tower_physical_tree_level_data_ENTIRE_unique {C D : Type u}
    (_vertices : FiniteListing C) (target : FiniteListing D)
    (first : MarkedTowerPhysicalTreeCode C) (second : MarkedTowerPhysicalTreeCode D)
    (labels : LabelIso C D) (body : MarkedTowerPhysicalTreeBodyAdmissible first)
    (otherBody : MarkedTowerPhysicalTreeBodyAdmissible second)
    (header : labels.forward (markedTowerPhysicalTreeLevelData first).header=(markedTowerPhysicalTreeLevelData second).header)
    (graph : ∀ a b,markedTowerPhysicalTreeRelation first a b ↔
      markedTowerPhysicalTreeRelation second (labels.forward a) (labels.forward b)) :
    (∀ a,labels.forward ((markedTowerPhysicalTreeLevelData first).owner a)=
      (markedTowerPhysicalTreeLevelData second).owner (labels.forward a)) ∧
    (∀ a b,(markedTowerPhysicalTreeLevelData first).internal a b ↔
      (markedTowerPhysicalTreeLevelData second).internal (labels.forward a) (labels.forward b)) ∧
    (∀ a b,(markedTowerPhysicalTreeLevelData first).shots a b ↔
      (markedTowerPhysicalTreeLevelData second).shots (labels.forward a) (labels.forward b)) := by
  have transported := marked_tower_physical_tree_relabel_ALL_body_admissibility first body labels target
  have physical := marked_tower_physical_tree_level_data_relabel_ALL_coordinates first labels
  cases first with
  | node frame sources children =>
    cases second with
    | node other selected nested =>
      -- Keep the actual transported node, including its recursive children.
      have same : markedTowerPhysicalTreeRelation
          (markedTowerPhysicalTreeRelabel (.node frame sources children) labels)=
          markedTowerPhysicalTreeRelation (.node other selected nested) := by
        funext a b
        apply propext
        have old := marked_tower_physical_tree_relabel_ENTIRE_relation (.node frame sources children) labels
          (labels.backward a) (labels.backward b)
        rw [labels.right_inverse,labels.right_inverse] at old
        have original := graph (labels.backward a) (labels.backward b)
        rw [labels.right_inverse,labels.right_inverse] at original
        exact old.trans original
      generalize shiftedCode : markedTowerPhysicalTreeRelabel (.node frame sources children) labels=code at transported physical same
      cases code with
      | node shiftedFrame shiftedSelected shiftedChildren =>
        let left := markedTowerPhysicalTreeInflationData target shiftedFrame shiftedSelected shiftedChildren transported
        let right := markedTowerPhysicalTreeInflationData target other selected nested otherBody
        have firstData := marked_tower_physical_tree_level_data_independent target shiftedFrame shiftedSelected shiftedChildren transported
        have secondData := marked_tower_physical_tree_level_data_independent target other selected nested otherBody
        have heads : shiftedFrame.entry shiftedFrame.root=other.entry other.root := physical.1.trans header
        have identical : towerIndependentPhysicalLevelData shiftedFrame.root left=towerIndependentPhysicalLevelData other.root right :=
          (tower_independent_physical_ENTIRE_normalized_data_iff_graph shiftedFrame.entryIn other.entryIn
            shiftedFrame.root other.root left right shiftedFrame.outer.property.2.1 other.outer.property.2.1
            shiftedFrame.outer.property.1 shiftedFrame.singletonRoot other.singletonRoot shiftedFrame.flat other.flat heads).mpr
            ((marked_tower_physical_tree_ENTIRE_independent_inflation target shiftedFrame shiftedSelected shiftedChildren transported).trans
              (same.trans (marked_tower_physical_tree_ENTIRE_independent_inflation target other selected nested otherBody).symm))
        have equal := firstData.trans (identical.trans secondData.symm)
        refine ⟨?_,?_,?_⟩
        · intro a
          exact (physical.2.1 a).symm.trans (congrFun (congrArg TowerPhysicalLevelData.owner equal) (labels.forward a))
        · intro a b
          exact (physical.2.2.1 a b).symm.trans (Iff.of_eq (congrFun (congrFun (congrArg TowerPhysicalLevelData.internal equal) (labels.forward a)) (labels.forward b)))
        · intro a b
          exact (physical.2.2.2 a b).symm.trans (Iff.of_eq (congrFun (congrFun (congrArg TowerPhysicalLevelData.shots equal) (labels.forward a)) (labels.forward b)))


noncomputable def markedTowerPhysicalMatchedParentReturnIso {C D : Type u}
    {labels : LabelIso C D} {first : MarkedTowerPhysicalLevelFrame C} {second : MarkedTowerPhysicalLevelFrame D}
    (coords : MarkedTowerPhysicalFrameCoordinates labels first second)
    (E : C → C → Prop) (F : D → D → Prop)
    (graph : ∀ a b,E a b ↔ F (labels.forward a) (labels.forward b)) (q : first.quotient) :
    GraphIso (returnRelation E (fun a => first.owner a=q) ⟨first.entry q,first.entryIn q⟩)
      (returnRelation F (fun a => second.owner a=coords.quotient.forward q)
        ⟨second.entry (coords.quotient.forward q),second.entryIn (coords.quotient.forward q)⟩) := by
  let cell := markedTowerPhysicalMatchedCellLabels coords q
  let lifted := protectedOptionLabels cell
  have point : cell.forward ⟨first.entry q,first.entryIn q⟩=
      ⟨second.entry (coords.quotient.forward q),second.entryIn (coords.quotient.forward q)⟩ :=
    Subtype.ext (coords.entry q).symm
  refine ⟨lifted.forward,lifted.backward,lifted.left_inverse,lifted.right_inverse,?_⟩
  intro a b
  cases a with
  | none =>
    cases b with
    | none => exact Iff.rfl
    | some b =>
      change (b=⟨first.entry q,first.entryIn q⟩) ↔
        cell.forward b=⟨second.entry (coords.quotient.forward q),second.entryIn (coords.quotient.forward q)⟩
      rw [← point]
      exact ⟨congrArg cell.forward,label_iso_injective cell⟩
  | some a =>
    cases b with
    | some b => exact graph a.val b.val
    | none =>
      change (∃ b,¬ first.owner b=q ∧ E a.val b) ↔
        (∃ b,¬ second.owner b=coords.quotient.forward q ∧ F (labels.forward a.val) b)
      constructor
      · rintro ⟨b,outside,edge⟩
        refine ⟨labels.forward b,?_,(graph a.val b).mp edge⟩
        intro member
        exact outside (label_iso_injective coords.quotient ((coords.owner b).trans member))
      · rintro ⟨b,outside,edge⟩
        refine ⟨labels.backward b,?_,(graph a.val (labels.backward b)).mpr ?_⟩
        · intro member
          exact outside ((congrArg second.owner (labels.right_inverse b)).symm.trans
            ((coords.owner (labels.backward b)).symm.trans (congrArg coords.quotient.forward member)))
        · simpa only [labels.right_inverse] using edge

theorem marked_tower_physical_ENTIRE_recursive_code_unique {C D : Type u}
    (vertices : FiniteListing C) (target : FiniteListing D)
    (first : MarkedTowerPhysicalTreeCode C) (second : MarkedTowerPhysicalTreeCode D)
    (labels : LabelIso C D) (header : C) (otherHeader : D) (marks : C → Prop) (otherMarks : D → Prop)
    (body : MarkedTowerPhysicalTreeBodyAdmissible first) (otherBody : MarkedTowerPhysicalTreeBodyAdmissible second)
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns first) (otherFaithful : MarkedTowerPhysicalTreeFaithfulReturns second)
    (pins : markedTowerPhysicalTreePins first header marks) (otherPins : markedTowerPhysicalTreePins second otherHeader otherMarks)
    (roots : labels.forward header=otherHeader)
    (graph : ∀ a b,markedTowerPhysicalTreeRelation first a b ↔
      markedTowerPhysicalTreeRelation second (labels.forward a) (labels.forward b)) :
    MarkedTowerPhysicalTreeCodeCoordinates first second labels := by
  induction first generalizing D with
  | node frame sources children ih =>
    cases second with
    | node other selected nested =>
      have heads : labels.forward (frame.entry frame.root)=other.entry other.root :=
        (congrArg labels.forward pins.1).trans (roots.trans otherPins.1.symm)
      have recovered := marked_tower_physical_tree_level_data_ENTIRE_unique vertices target
        (.node frame sources children) (.node other selected nested) labels body otherBody heads graph
      let coords := markedTowerPhysicalFrameCoordinatesOfOwners labels frame other recovered.1 heads
      refine ⟨coords,recovered.2.1,recovered.2.2,?_⟩
      intro q fat
      let otherFat := (marked_tower_physical_matched_ALL_fat_cells coords q).mp fat
      let cell := markedTowerPhysicalMatchedCellLabels coords q
      let lifted := protectedOptionLabels cell
      let returned := markedTowerPhysicalMatchedParentReturnIso coords
        (markedTowerPhysicalTreeRelation (.node frame sources children))
        (markedTowerPhysicalTreeRelation (.node other selected nested)) graph q
      have childGraph : ∀ a b,markedTowerPhysicalTreeRelation (children q fat) a b ↔
          markedTowerPhysicalTreeRelation (nested (coords.quotient.forward q) otherFat) (lifted.forward a) (lifted.forward b) := by
        intro a b
        exact (Iff.of_eq (congrFun (congrFun (faithful q fat).1 a) b)).trans
          ((returned.edge_iff a b).trans
            (Iff.of_eq (congrFun (congrFun (otherFaithful (coords.quotient.forward q) otherFat).1
              (lifted.forward a)) (lifted.forward b))).symm)
      have childRoot : lifted.forward (some ⟨frame.entry q,frame.entryIn q⟩)=
          some ⟨other.entry (coords.quotient.forward q),other.entryIn (coords.quotient.forward q)⟩ :=
        congrArg some (Subtype.ext (coords.entry q).symm)
      refine ⟨otherFat,?_⟩
      exact ih q fat (optionListing (subtypeListing vertices (fun a => frame.owner a=q)))
        (optionListing (subtypeListing target (fun a => other.owner a=coords.quotient.forward q)))
        (nested (coords.quotient.forward q) otherFat) lifted _ _ _ _
        (body q fat).2 (otherBody (coords.quotient.forward q) otherFat).2
        (faithful q fat).2 (otherFaithful (coords.quotient.forward q) otherFat).2
        (pins.2 q fat) (otherPins.2 (coords.quotient.forward q) otherFat) childRoot childGraph


theorem marked_tower_physical_tree_level_data_ENTIRE_decoding {C : Type u}
    (code : MarkedTowerPhysicalTreeCode C) :
    towerPhysicalLevelRelation (markedTowerPhysicalTreeLevelData code)=markedTowerPhysicalTreeRelation code := by
  cases code with
  | node frame sources children =>
    funext a b
    apply propext
    change (_ ∨ (∃ arc : SelfcoreTowerArc frame.outer.val,∃ ha : frame.owner a=arc.val.1,
      b=frame.entry arc.val.2 ∧ (sources arc).val ⟨a,ha⟩)) ↔
      (_ ∨ (frame.owner a≠frame.owner b ∧ b=frame.entry (frame.owner b) ∧ _))
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨arc,ha,target,member⟩
      have hb : frame.owner b=arc.val.2 := (congrArg frame.owner target).trans (frame.entryIn arc.val.2)
      refine ⟨?_,target.trans (congrArg frame.entry hb.symm),arc,ha,hb.symm,member⟩
      intro same
      have eq : arc.val.1=arc.val.2 := ha.symm.trans (same.trans hb)
      exact frame.outer.property.2.1 arc.val.1 (eq.symm ▸ arc.property)
    · rintro ⟨_,target,arc,ha,hb,member⟩
      exact ⟨arc,ha,target.trans (congrArg frame.entry hb.symm),member⟩

theorem marked_tower_physical_tree_ALL_literal_source_subsets {C : Type u}
    (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (arc : SelfcoreTowerArc frame.outer.val) (a : SelfcoreTowerCell frame.owner arc.val.1) :
    (markedTowerPhysicalTreeLevelData (.node frame sources children)).shots a.val (frame.entry arc.val.2) ↔
      (sources arc).val a := by
  constructor
  · rintro ⟨other,ha,target,member⟩
    have source : other.val.1=arc.val.1 := ha.symm.trans a.property
    have sink : other.val.2=arc.val.2 :=
      (frame.entryIn other.val.2).symm.trans ((congrArg frame.owner target.symm).trans (frame.entryIn arc.val.2))
    have same : other=arc := Subtype.ext (Prod.ext source sink)
    cases same
    exact member
  · intro member
    exact ⟨arc,a.property,rfl,member⟩

theorem marked_tower_physical_recursive_code_coordinates_ENTIRE_graph {C D : Type u}
    (first : MarkedTowerPhysicalTreeCode C) (second : MarkedTowerPhysicalTreeCode D)
    (labels : LabelIso C D) (coords : MarkedTowerPhysicalTreeCodeCoordinates first second labels) :
    ∀ a b,markedTowerPhysicalTreeRelation first a b ↔
      markedTowerPhysicalTreeRelation second (labels.forward a) (labels.forward b) := by
  cases first with
  | node frame sources children =>
    cases second with
    | node other selected nested =>
      obtain ⟨matched,internal,shots,_⟩ := coords
      intro a b
      rw [← marked_tower_physical_tree_level_data_ENTIRE_decoding (.node frame sources children),
        ← marked_tower_physical_tree_level_data_ENTIRE_decoding (.node other selected nested)]
      exact or_congr (internal a b) (shots a b)

theorem marked_tower_physical_ENTIRE_recursive_code_graph_iff_coordinates {C D : Type u}
    (vertices : FiniteListing C) (target : FiniteListing D)
    (first : MarkedTowerPhysicalTreeCode C) (second : MarkedTowerPhysicalTreeCode D)
    (labels : LabelIso C D) (header : C) (otherHeader : D) (marks : C → Prop) (otherMarks : D → Prop)
    (body : MarkedTowerPhysicalTreeBodyAdmissible first) (otherBody : MarkedTowerPhysicalTreeBodyAdmissible second)
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns first) (otherFaithful : MarkedTowerPhysicalTreeFaithfulReturns second)
    (pins : markedTowerPhysicalTreePins first header marks) (otherPins : markedTowerPhysicalTreePins second otherHeader otherMarks)
    (roots : labels.forward header=otherHeader) :
    (∀ a b,markedTowerPhysicalTreeRelation first a b ↔
      markedTowerPhysicalTreeRelation second (labels.forward a) (labels.forward b)) ↔
    MarkedTowerPhysicalTreeCodeCoordinates first second labels :=
  ⟨marked_tower_physical_ENTIRE_recursive_code_unique vertices target first second labels header otherHeader marks otherMarks
      body otherBody faithful otherFaithful pins otherPins roots,
    marked_tower_physical_recursive_code_coordinates_ENTIRE_graph first second labels⟩

theorem marked_ENTIRE_original_joint_core_NORMALIZED_whole_code_recovery
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (code : MarkedTowerPhysicalTreeCode state.carrier)
    (body : MarkedTowerPhysicalTreeBodyAdmissible code)
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns code)
    (pins : markedTowerPhysicalTreePins code state.header state.marks) :
    markedTowerPhysicalTreeRelation code=state.relation ↔
    MarkedTowerPhysicalTreeCodeCoordinates
      (markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless accepted) code
      ⟨id,id,fun _ => rfl,fun _ => rfl⟩ := by
  let original := markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless accepted
  let identity : LabelIso state.carrier state.carrier := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  have spec := marked_ENTIRE_original_joint_core_NORMALIZED_graph_pins_returns_body_and_core state loopless accepted
  have unique := marked_tower_physical_ENTIRE_recursive_code_graph_iff_coordinates state.vertices state.vertices original code identity
    state.header state.header state.marks state.marks spec.2.2.2.1 body spec.2.2.1 faithful spec.2.1 pins rfl
  constructor
  · intro graph
    apply unique.mp
    intro a b
    exact Iff.of_eq (congrFun (congrFun (spec.1.trans graph.symm) a) b)
  · intro recovered
    have graph := unique.mpr recovered
    funext a b
    exact propext ((graph a b).symm.trans (Iff.of_eq (congrFun (congrFun spec.1 a) b)))

theorem marked_tower_physical_ENTIRE_independent_code_second_inverse {C : Type u}
    (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C) (header : C) (marks : C → Prop)
    (body : MarkedTowerPhysicalTreeBodyAdmissible code)
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns code)
    (pins : markedTowerPhysicalTreePins code header marks)
    (accepted : TowerPhysicalJointCore (markedTowerPhysicalTreeRelation code) header marks) :
    ∃ state : MarkedStrongState.{u},∃ physical : LabelIso state.carrier C,
    ∃ loopless : Loopless state.relation,∃ joint : state.AllMarksValid ∧ CoreSelfcoreShape state,
      physical.forward state.header=header ∧
      (∀ a,state.marks a ↔ marks (physical.forward a)) ∧
      (∀ a b,state.relation a b ↔ markedTowerPhysicalTreeRelation code (physical.forward a) (physical.forward b)) ∧
      MarkedTowerPhysicalTreeCodeCoordinates
        (markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless joint) code physical := by
  cases code with
  | node frame sources children =>
    let data := markedTowerPhysicalTreeInflationData vertices frame sources children body
    let state := selfcoreIndependentInflationState vertices frame.entryIn frame.root frame.outer data marks
    have graph : state.relation=markedTowerPhysicalTreeRelation (.node frame sources children) :=
      marked_tower_physical_tree_ENTIRE_independent_inflation vertices frame sources children body
    change singleEntryInflationRelation data=markedTowerPhysicalTreeRelation (.node frame sources children) at graph
    have joint : state.AllMarksValid ∧ CoreSelfcoreShape state := by
      change TowerPhysicalJointCore (singleEntryInflationRelation data) (frame.entry frame.root) marks
      rw [graph,pins.1]
      exact accepted
    let physical : LabelIso state.carrier C := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
    have loopless : Loopless state.relation := single_entry_inflation_loopless data
    have statePins : markedTowerPhysicalTreePins (.node frame sources children) state.header state.marks :=
      ⟨rfl,pins.2⟩
    refine ⟨state,physical,loopless,joint,pins.1,fun _ => Iff.rfl,?_,?_⟩
    · intro a b
      exact Iff.of_eq (congrFun (congrFun graph a) b)
    · exact (marked_ENTIRE_original_joint_core_NORMALIZED_whole_code_recovery state loopless joint
        (.node frame sources children) body faithful statePins).mp graph.symm


theorem marked_tower_physical_level_ALL_outer_source_columns {C : Type u}
    (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q))) (q r : frame.quotient) :
    frame.outer.val q r ↔ ∃ a,frame.owner a=q ∧
      (markedTowerPhysicalTreeLevelData (.node frame sources children)).shots a (frame.entry r) := by
  constructor
  · intro edge
    let arc : SelfcoreTowerArc frame.outer.val := ⟨(q,r),edge⟩
    obtain ⟨a,member⟩ := (sources arc).property
    exact ⟨a.val,a.property,arc,a.property,rfl,member⟩
  · rintro ⟨a,ha,arc,hb,target,_⟩
    have first : arc.val.1=q := hb.symm.trans ha
    have second : arc.val.2=r :=
      (frame.entryIn arc.val.2).symm.trans ((congrArg frame.owner target.symm).trans (frame.entryIn r))
    exact first ▸ second ▸ arc.property

theorem marked_tower_physical_matched_ALL_outer_arcs {C D : Type u}
    {labels : LabelIso C D}
    (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (other : MarkedTowerPhysicalLevelFrame D)
    (selected : ∀ arc : SelfcoreTowerArc other.outer.val,
      {subset : SelfcoreTowerCell other.owner arc.val.1 → Prop // ∃ a,subset a})
    (nested : ∀ q,MarkedTowerPhysicalCellFat other q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell other.owner q)))
    (coords : MarkedTowerPhysicalFrameCoordinates labels frame other)
    (shots : ∀ a b,(markedTowerPhysicalTreeLevelData (.node frame sources children)).shots a b ↔
      (markedTowerPhysicalTreeLevelData (.node other selected nested)).shots (labels.forward a) (labels.forward b)) :
    ∀ q r,frame.outer.val q r ↔ other.outer.val (coords.quotient.forward q) (coords.quotient.forward r) := by
  intro q r
  rw [marked_tower_physical_level_ALL_outer_source_columns frame sources children q r,
    marked_tower_physical_level_ALL_outer_source_columns other selected nested (coords.quotient.forward q) (coords.quotient.forward r)]
  constructor
  · rintro ⟨a,ha,shot⟩
    refine ⟨labels.forward a,(coords.owner a).symm.trans (congrArg coords.quotient.forward ha),?_⟩
    rw [coords.entry]
    exact (shots a (frame.entry r)).mp shot
  · rintro ⟨b,hb,shot⟩
    refine ⟨labels.backward b,?_,?_⟩
    · apply label_iso_injective coords.quotient
      exact (coords.owner (labels.backward b)).trans ((congrArg other.owner (labels.right_inverse b)).trans hb)
    · apply (shots (labels.backward b) (frame.entry r)).mpr
      rw [labels.right_inverse,← coords.entry]
      exact shot

noncomputable def markedTowerPhysicalMatchedArc {C D : Type u}
    {labels : LabelIso C D}
    (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (other : MarkedTowerPhysicalLevelFrame D)
    (selected : ∀ arc : SelfcoreTowerArc other.outer.val,
      {subset : SelfcoreTowerCell other.owner arc.val.1 → Prop // ∃ a,subset a})
    (nested : ∀ q,MarkedTowerPhysicalCellFat other q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell other.owner q)))
    (coords : MarkedTowerPhysicalFrameCoordinates labels frame other)
    (shots : ∀ a b,(markedTowerPhysicalTreeLevelData (.node frame sources children)).shots a b ↔
      (markedTowerPhysicalTreeLevelData (.node other selected nested)).shots (labels.forward a) (labels.forward b))
    (arc : SelfcoreTowerArc frame.outer.val) : SelfcoreTowerArc other.outer.val :=
  ⟨(coords.quotient.forward arc.val.1,coords.quotient.forward arc.val.2),
    (marked_tower_physical_matched_ALL_outer_arcs frame sources children other selected nested coords shots _ _).mp arc.property⟩

theorem marked_tower_physical_matched_ALL_literal_source_subsets {C D : Type u}
    {labels : LabelIso C D}
    (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (other : MarkedTowerPhysicalLevelFrame D)
    (selected : ∀ arc : SelfcoreTowerArc other.outer.val,
      {subset : SelfcoreTowerCell other.owner arc.val.1 → Prop // ∃ a,subset a})
    (nested : ∀ q,MarkedTowerPhysicalCellFat other q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell other.owner q)))
    (coords : MarkedTowerPhysicalFrameCoordinates labels frame other)
    (shots : ∀ a b,(markedTowerPhysicalTreeLevelData (.node frame sources children)).shots a b ↔
      (markedTowerPhysicalTreeLevelData (.node other selected nested)).shots (labels.forward a) (labels.forward b))
    (arc : SelfcoreTowerArc frame.outer.val) (a : SelfcoreTowerCell frame.owner arc.val.1) :
    (sources arc).val a ↔
      (selected (markedTowerPhysicalMatchedArc frame sources children other selected nested coords shots arc)).val
        ((markedTowerPhysicalMatchedCellLabels coords arc.val.1).forward a) := by
  rw [← marked_tower_physical_tree_ALL_literal_source_subsets frame sources children arc a,
    ← marked_tower_physical_tree_ALL_literal_source_subsets other selected nested
      (markedTowerPhysicalMatchedArc frame sources children other selected nested coords shots arc)
      ((markedTowerPhysicalMatchedCellLabels coords arc.val.1).forward a)]
  change _ ↔ (markedTowerPhysicalTreeLevelData (.node other selected nested)).shots
    (labels.forward a.val) (other.entry (coords.quotient.forward arc.val.2))
  rw [coords.entry]
  exact shots a.val (frame.entry arc.val.2)


end WholePhysicalCodeRecovery

section WholePhysicalLocalGrammar
universe u v
open Classical

/-! Whole physical code acceptance follows from independent local level
validities and exact internal-cell hierarchy restrictions. Neither original
joint-core acceptance nor a desired native recurrence is assumed by the
second inverse. Return flags, histogram lifts and counting joins remain open. -/


theorem tower_independent_physical_ALL_mark_return_validity_iff
    {V : Type u} {Q : Type v} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q)
    (root : Q) (outerVertices : FiniteListing Q) (outer : FlatStrongGraph Q root)
    (singleton : ∀ a,label a=root → a=entry root)
    (data : SingleEntryInflationData outer.val label entry)
    (q : Q) (different : q≠root) (m : SelfcoreTowerCell label q) :
    T1T2Collapse (singleEntryInflationRelation data) m.val ↔
      T1T2Collapse outer.val q ∧
      T1T2Collapse (returnRelation (singleEntryInflationRelation data) (fun a => label a=q)
        ⟨entry q,entryIn q⟩) (some m) := by
  let E := singleEntryInflationRelation data
  let S := fun a => label a=q
  let b : {a // S a} := ⟨entry q,entryIn q⟩
  have strong : Strong E := single_entry_inflation_strong data entryIn outer.property.2.2 outer.property.1
  have rootValid : T1T2Collapse E (entry root) :=
    (single_entry_inflation_fat_entry_root_validity_iff data vertices entryIn outer.property.2.2 outer.property.1 root).mpr
      (flat_root_reducible outerVertices.elements outerVertices.complete (outer.property.1 root) outer.property.2.1)
  have ports : ∀ a d,¬ S a → S d → E a d → d=b.val := by
    intro a d outside inside edge
    exact (single_entry_inflation_common_entry data a d (fun same => outside (same.trans inside)) edge).trans (congrArg entry inside)
  have bodyStrong : ∀ a d,S a → S d → Reach (inside E S) a d := by
    intro a d ha hd
    apply reach_mono (h := single_entry_inflation_strong_fibers data a d (ha.trans hd.symm))
    intro x y edge
    exact ⟨edge.1.trans ha,edge.2.1.trans ha,edge.2.2⟩
  have outside : ¬ S (entry root) := by
    intro same
    exact different ((entryIn root).symm.trans same).symm
  have scc : DeletedSCC E (entry root) (entry q)=S := by
    funext a
    apply propext
    rw [single_entry_inflation_flat_level_deleted_scc_exact data entryIn root singleton outer.property.2.1]
    constructor
    · intro member
      exact (entryIn q).symm.trans member.2 |>.symm
    · intro member
      refine ⟨?_,(entryIn q).trans member.symm⟩
      intro same
      exact outside (same ▸ member)
  have escape : ∀ u v,S u → ¬ S v → E u v → ∀ xs,Path E v xs b.val → entry root∈xs++[b.val] := by
    intro u v hu hv edge xs path
    have actualPorts : ∀ a d,¬ DeletedSCC E (entry root) (entry q) a →
        DeletedSCC E (entry root) (entry q) d → E a d → d=b.val := by simpa only [scc] using ports
    have actualB : DeletedSCC E (entry root) (entry q) b.val := by rw [scc]; exact b.property
    have actualU : DeletedSCC E (entry root) (entry q) u := by rw [scc]; exact hu
    have actualV : ¬ DeletedSCC E (entry root) (entry q) v := by rw [scc]; exact hv
    exact (top_block_escape actualPorts actualB actualU actualV edge path).2
  have peeled := peel_reducible_iff (b := b) (x := m) vertices.elements vertices.complete ports strong bodyStrong outside escape
  have quotientRoot := common_entry_header_quotient_iff vertices b (entry root) ports strong bodyStrong outside rootValid
  have entryLevel := single_entry_inflation_fat_entry_root_validity_iff data vertices entryIn outer.property.2.2 outer.property.1 q
  exact peeled.trans (and_congr (quotientRoot.symm.trans entryLevel) Iff.rfl)


section PhysicalLocalGrammar
universe w

def MarkedTowerPhysicalTreeLevelValid {C : Type w} :
    MarkedTowerPhysicalTreeCode C → (C → Prop) → Prop
  | .node frame _ children => fun marks =>
    (∀ q,(∃ a,marks a ∧ frame.owner a=q) → T1T2Collapse frame.outer.val q) ∧
    ∀ q fat,MarkedTowerPhysicalTreeLevelValid (children q fat)
      (fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩)

theorem marked_tower_physical_level_ALL_marked_validity_iff
    {C : Type w} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (marks : C → Prop) (body : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children))
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns (.node frame sources children)) :
    (∀ a,marks a → T1T2Collapse (markedTowerPhysicalTreeRelation (.node frame sources children)) a) ↔
    (∀ q,(∃ a,marks a ∧ frame.owner a=q) → T1T2Collapse frame.outer.val q) ∧
    ∀ q fat,∀ a : Option (SelfcoreTowerCell frame.owner q),
      (match a with | none => False | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩) →
      T1T2Collapse (markedTowerPhysicalTreeRelation (children q fat)) a := by
  let data := markedTowerPhysicalTreeInflationData vertices frame sources children body
  let outer : FlatStrongGraph frame.quotient frame.root :=
    ⟨frame.outer.val,frame.outer.property.1,frame.flat,frame.outer.property.2.1⟩
  have graph : singleEntryInflationRelation data=markedTowerPhysicalTreeRelation (.node frame sources children) :=
    marked_tower_physical_tree_ENTIRE_independent_inflation vertices frame sources children body
  have fatProper : ∀ q,MarkedTowerPhysicalCellFat frame q → q≠frame.root := by
    intro q ⟨a,b,ha,hb,ne⟩ eq
    exact ne ((frame.singletonRoot a (ha.trans eq)).trans (frame.singletonRoot b (hb.trans eq)).symm)
  have criterion : ∀ q,q≠frame.root → ∀ a : SelfcoreTowerCell frame.owner q,
      T1T2Collapse (markedTowerPhysicalTreeRelation (.node frame sources children)) a.val ↔
        T1T2Collapse frame.outer.val q ∧
        T1T2Collapse (returnRelation (markedTowerPhysicalTreeRelation (.node frame sources children))
          (fun a => frame.owner a=q) ⟨frame.entry q,frame.entryIn q⟩) (some a) := by
    intro q proper a
    have law := tower_independent_physical_ALL_mark_return_validity_iff vertices frame.entryIn frame.root
      frame.vertices outer frame.singletonRoot data q proper a
    rw [graph] at law
    exact law
  constructor
  · intro all
    constructor
    · rintro q ⟨a,marked,owner⟩
      by_cases root : q=frame.root
      · exact root.symm ▸ frame.outer.property.2.2
      · exact ((criterion q root ⟨a,owner⟩).mp (all a marked)).1
    · intro q fat a marked
      cases a with
      | none => exact False.elim marked
      | some a =>
        have valid := ((criterion q (fatProper q fat) a).mp (all a.val marked.1)).2
        rw [← (faithful q fat).1] at valid
        exact valid
  · rintro ⟨level,nested⟩ a marked
    have levelValid := level (frame.owner a) ⟨a,marked,rfl⟩
    by_cases entry : a=frame.entry (frame.owner a)
    · have valid := (single_entry_inflation_fat_entry_root_validity_iff data vertices frame.entryIn
        frame.outer.property.2.1 frame.outer.property.1 (frame.owner a)).mpr levelValid
      rw [graph] at valid
      exact entry.symm ▸ valid
    · have fat : MarkedTowerPhysicalCellFat frame (frame.owner a) :=
        ⟨a,frame.entry (frame.owner a),rfl,frame.entryIn (frame.owner a),entry⟩
      apply (criterion (frame.owner a) (fatProper (frame.owner a) fat) ⟨a,rfl⟩).mpr
      refine ⟨levelValid,?_⟩
      have child := nested (frame.owner a) fat (some ⟨a,rfl⟩)
        ⟨marked,fun equal => entry (congrArg Subtype.val equal)⟩
      rw [(faithful (frame.owner a) fat).1] at child
      exact child

theorem marked_tower_physical_ENTIRE_all_marks_iff_local_levels
    {C : Type w} (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C) (marks : C → Prop)
    (body : MarkedTowerPhysicalTreeBodyAdmissible code)
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns code) :
    (∀ a,marks a → T1T2Collapse (markedTowerPhysicalTreeRelation code) a) ↔
      MarkedTowerPhysicalTreeLevelValid code marks := by
  induction code with
  | node frame sources children ih =>
    apply (marked_tower_physical_level_ALL_marked_validity_iff vertices frame sources children marks body faithful).trans
    apply and_congr Iff.rfl
    constructor
    · intro all q fat
      exact (ih q fat (optionListing (subtypeListing vertices (fun a => frame.owner a=q)))
        (fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩)
        (body q fat).2 (faithful q fat).2).mp (all q fat)
    · intro all q fat
      exact (ih q fat (optionListing (subtypeListing vertices (fun a => frame.owner a=q)))
        (fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩)
        (body q fat).2 (faithful q fat).2).mpr (all q fat)


theorem marked_tower_physical_ENTIRE_joint_core_iff_local_conditions
    {C : Type w} (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C)
    (header : C) (marks : C → Prop)
    (body : MarkedTowerPhysicalTreeBodyAdmissible code)
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns code)
    (pins : markedTowerPhysicalTreePins code header marks) :
    TowerPhysicalJointCore (markedTowerPhysicalTreeRelation code) header marks ↔
      MarkedTowerPhysicalTreeLevelValid code marks ∧ MarkedTowerPhysicalTreeIndependentCoreCells code marks := by
  constructor
  · intro accepted
    refine ⟨(marked_tower_physical_ENTIRE_all_marks_iff_local_levels vertices code marks body faithful).mp accepted.1,?_⟩
    exact marked_tower_physical_tree_ALL_independent_internal_core_cells vertices code header marks body pins
      (marked_tower_physical_tree_ENTIRE_original_recursive_core_admissibility vertices code header marks body faithful pins accepted)
  · rintro ⟨levels,cells⟩
    refine ⟨(marked_tower_physical_ENTIRE_all_marks_iff_local_levels vertices code marks body faithful).mpr levels,?_⟩
    cases code with
    | node frame sources children =>
      let data := markedTowerPhysicalTreeInflationData vertices frame sources children body
      have graph : singleEntryInflationRelation data=markedTowerPhysicalTreeRelation (.node frame sources children) :=
        marked_tower_physical_tree_ENTIRE_independent_inflation vertices frame sources children body
      have criterion := selfcore_independent_inflation_original_core_shape_local_cells_iff vertices
        frame.entryIn frame.root frame.outer data marks frame.singletonRoot frame.flat
      have shape := criterion.mpr cells.1
      change ∀ S e,HierarchyDescent (singleEntryInflationRelation data) (fun _ => True) (frame.entry frame.root) S e →
        ¬ S (frame.entry frame.root) → (∀ a,S a → ¬ marks a) → ∃ a,S=fun b => b=a at shape
      rw [graph,pins.1] at shape
      exact shape

theorem marked_tower_physical_ENTIRE_local_code_second_inverse
    {C : Type w} (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C) (header : C) (marks : C → Prop)
    (body : MarkedTowerPhysicalTreeBodyAdmissible code)
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns code)
    (pins : markedTowerPhysicalTreePins code header marks)
    (levels : MarkedTowerPhysicalTreeLevelValid code marks)
    (cells : MarkedTowerPhysicalTreeIndependentCoreCells code marks) :
    ∃ state : MarkedStrongState.{w},∃ physical : LabelIso state.carrier C,
    ∃ loopless : Loopless state.relation,∃ joint : state.AllMarksValid ∧ CoreSelfcoreShape state,
      physical.forward state.header=header ∧
      (∀ a,state.marks a ↔ marks (physical.forward a)) ∧
      (∀ a b,state.relation a b ↔ markedTowerPhysicalTreeRelation code (physical.forward a) (physical.forward b)) ∧
      MarkedTowerPhysicalTreeCodeCoordinates
        (markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless joint) code physical := by
  exact marked_tower_physical_ENTIRE_independent_code_second_inverse vertices code header marks body faithful pins
    ((marked_tower_physical_ENTIRE_joint_core_iff_local_conditions vertices code header marks body faithful pins).mpr ⟨levels,cells⟩)

theorem marked_ENTIRE_original_joint_core_NORMALIZED_all_local_conditions
    (state : MarkedStrongState.{w}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    MarkedTowerPhysicalTreeLevelValid
      (markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless accepted) state.marks ∧
    MarkedTowerPhysicalTreeIndependentCoreCells
      (markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless accepted) state.marks := by
  have spec := marked_ENTIRE_original_joint_core_NORMALIZED_graph_pins_returns_body_and_core state loopless accepted
  apply (marked_tower_physical_ENTIRE_joint_core_iff_local_conditions state.vertices _ state.header state.marks
    spec.2.2.2.1 spec.2.2.1 spec.2.1).mp
  rw [spec.1]
  exact accepted

theorem marked_ENTIRE_original_joint_core_iff_graphless_local_grammar
    (state : MarkedStrongState.{w}) (loopless : Loopless state.relation) :
    (state.AllMarksValid ∧ CoreSelfcoreShape state) ↔
    ∃ code : MarkedTowerPhysicalTreeCode state.carrier,
      MarkedTowerPhysicalTreeBodyAdmissible code ∧
      MarkedTowerPhysicalTreeFaithfulReturns code ∧
      markedTowerPhysicalTreePins code state.header state.marks ∧
      MarkedTowerPhysicalTreeLevelValid code state.marks ∧
      MarkedTowerPhysicalTreeIndependentCoreCells code state.marks ∧
      markedTowerPhysicalTreeRelation code=state.relation := by
  constructor
  · intro accepted
    have spec := marked_ENTIRE_original_joint_core_NORMALIZED_graph_pins_returns_body_and_core state loopless accepted
    have localConditions := marked_ENTIRE_original_joint_core_NORMALIZED_all_local_conditions state loopless accepted
    exact ⟨markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless accepted,
      spec.2.2.2.1,spec.2.2.1,spec.2.1,localConditions.1,localConditions.2,spec.1⟩
  · rintro ⟨code,body,faithful,pins,levels,cells,graph⟩
    have accepted := (marked_tower_physical_ENTIRE_joint_core_iff_local_conditions state.vertices code state.header state.marks
      body faithful pins).mpr ⟨levels,cells⟩
    rw [graph] at accepted
    exact accepted


def MarkedTowerPhysicalTreeMarkPopulations {C : Type w} :
    MarkedTowerPhysicalTreeCode C → (C → Prop) → Prop
  | .node frame _ children => fun marks =>
    (∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q) ∧
    (∀ q,q≠frame.root → ¬ (∃ a,marks a ∧ frame.owner a=q) → ∀ a,frame.owner a=q → a=frame.entry q) ∧
    ∀ q fat,MarkedTowerPhysicalTreeMarkPopulations (children q fat)
      (fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩)

theorem marked_tower_physical_ALL_native_mark_and_singleton_populations
    {C : Type w} (code : MarkedTowerPhysicalTreeCode C) (marks : C → Prop)
    (cells : MarkedTowerPhysicalTreeIndependentCoreCells code marks) :
    MarkedTowerPhysicalTreeMarkPopulations code marks := by
  induction code with
  | node frame sources children ih =>
    have singleton : ∀ q,q≠frame.root → ¬ (∃ a,marks a ∧ frame.owner a=q) → ∀ a,frame.owner a=q → a=frame.entry q := by
      intro q proper unmarked
      obtain ⟨point,same⟩ := cells.1 q proper (fun a => frame.owner a=q) (frame.entry q) .self
        (fun a member marked => unmarked ⟨a,marked,member⟩)
      have entry := (Iff.of_eq (congrFun same (frame.entry q))).mp (frame.entryIn q)
      intro a member
      exact ((Iff.of_eq (congrFun same a)).mp member).trans entry.symm
    refine ⟨?_,singleton,?_⟩
    · intro q fat
      apply Classical.byContradiction
      intro unmarked
      have proper : q≠frame.root := by
        intro eq
        obtain ⟨a,b,ha,hb,ne⟩ := fat
        exact ne ((frame.singletonRoot a (ha.trans eq)).trans (frame.singletonRoot b (hb.trans eq)).symm)
      obtain ⟨a,b,ha,hb,ne⟩ := fat
      exact ne ((singleton q proper unmarked a ha).trans (singleton q proper unmarked b hb).symm)
    · intro q fat
      exact ih q fat _ (cells.2 q fat)

theorem marked_tower_physical_level_actual_flat_mark_alphabet
    {C : Type w} (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (marks : C → Prop)
    (levels : MarkedTowerPhysicalTreeLevelValid (.node frame sources children) marks)
    (cells : MarkedTowerPhysicalTreeIndependentCoreCells (.node frame sources children) marks) :
    LevelMarkedFlatSpec frame.outer.val frame.root
      (fun q => q≠frame.root ∧ ((∃ a,marks a ∧ frame.owner a=q) ∨ MarkedTowerPhysicalCellFat frame q)) none := by
  have populations := marked_tower_physical_ALL_native_mark_and_singleton_populations (.node frame sources children) marks cells
  refine ⟨fun q member => member.1,?_,frame.outer.property.1,frame.flat,frame.outer.property.2.1,?_,?_⟩
  · intro r same
    cases same
  · intro q member
    apply levels.1 q
    exact member.2.elim id (populations.1 q)
  · intro r same
    cases same

theorem marked_ENTIRE_original_joint_core_NORMALIZED_native_mark_populations
    (state : MarkedStrongState.{w}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    MarkedTowerPhysicalTreeMarkPopulations
      (markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless accepted) state.marks :=
  marked_tower_physical_ALL_native_mark_and_singleton_populations _ state.marks
    (marked_ENTIRE_original_joint_core_NORMALIZED_all_local_conditions state loopless accepted).2

end PhysicalLocalGrammar

end WholePhysicalLocalGrammar


/-! Native physical return flags and colors on recovered independent frames. -/
section PhysicalNativeReturn
universe u v
variable (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
variable {Q : Type v} {outer : Q → Q → Prop} {label : state.carrier → Q} {entry : Q → state.carrier}
variable (entryIn : ∀ q,label (entry q)=q) (root : Q) (outerVertices : FiniteListing Q)
variable (data : SingleEntryInflationData outer label entry)
variable (outerLoopless : Loopless outer) (outerStrong : Strong outer)
variable (singleton : ∀ a,label a=root → a=entry root)
variable (flat : Acyclic (deleteVertex outer root))
variable (header : entry root=state.header) (same : singleEntryInflationRelation data=state.relation)
include loopless entryIn root outerVertices data outerLoopless outerStrong singleton flat header same

omit outerVertices in
theorem marked_tower_independent_ALL_native_mark_fibers (q : Q) :
    (∃ a,state.marks a ∧ label a=q) ↔
      MarkedLevelRoots state ((markedTowerIndependentCanonicalLevelIso state loopless entryIn root data
        outerLoopless outerStrong singleton flat header same).forward q) := by
  constructor
  · rintro ⟨a,marked,member⟩
    exact ⟨a,marked,(marked_tower_independent_ALL_canonical_cell_membership state loopless entryIn root data
      outerLoopless outerStrong singleton flat header same a q).mp member⟩
  · rintro ⟨a,marked,member⟩
    exact ⟨a,marked,(marked_tower_independent_ALL_canonical_cell_membership state loopless entryIn root data
      outerLoopless outerStrong singleton flat header same a q).mpr member⟩

theorem marked_tower_independent_ENTIRE_native_physical_return_alphabet
    (ret : Option (MarkedLevelVertex state)) (returns : MarkedLevelNativeReturnSpec state ret)
    (valid : ∀ q,MarkedLevelRoots state q → T1T2Collapse (markedLevelRelation state) q) :
    LevelMarkedFlatSpec outer root
      (fun q => q≠root ∧ ∃ a,state.marks a ∧ label a=q)
      (ret.map (markedTowerIndependentCanonicalLevelIso state loopless entryIn root data
        outerLoopless outerStrong singleton flat header same).backward) := by
  let coords := markedTowerIndependentCanonicalLevelIso state loopless entryIn root data
    outerLoopless outerStrong singleton flat header same
  let iso : GraphIso outer (markedLevelRelation state) :=
    ⟨coords.forward,coords.backward,coords.left_inverse,coords.right_inverse,
      marked_tower_independent_ENTIRE_canonical_outer state loopless entryIn root data
        outerLoopless outerStrong singleton flat header same⟩
  have rootCoord : coords.forward root=markedLevelLabel state state.header := congrArg (markedLevelLabel state) header
  have seedCoord : ∀ q,(q≠root ∧ ∃ a,state.marks a ∧ label a=q) ↔
      markedLevelSingletonMarks state (coords.forward q) ∨ markedLevelChildSlots state (coords.forward q) := by
    intro q
    rw [marked_level_native_seeds_iff]
    apply and_congr
    · apply not_congr
      exact ⟨fun equal => congrArg coords.forward equal |>.trans rootCoord,
        fun equal => label_iso_injective coords (equal.trans rootCoord.symm)⟩
    · exact marked_tower_independent_ALL_native_mark_fibers state loopless entryIn root data
        outerLoopless outerStrong singleton flat header same q
  have spec := (marked_level_native_spec_iff state returns).mpr valid
  refine ⟨fun q seed => seed.1,?_,outerStrong,flat,outerLoopless,?_,?_⟩
  · intro r returned
    have original : ret=some (coords.forward r) := by
      cases ret with
      | none => cases returned
      | some s =>
        have equal : coords.backward s=r := Option.some.inj returned
        exact congrArg some ((coords.right_inverse s).symm.trans (congrArg coords.forward equal))
    have proper := spec.properReturn (coords.forward r) original
    exact ⟨fun equal => proper.1 (rootCoord.symm.trans (congrArg coords.forward equal)),
      fun seed => proper.2 ((seedCoord r).mp seed)⟩
  · intro q seed
    have actual := spec.marked (coords.forward q) ((seedCoord q).mp seed)
    exact (finite_graph_iso_collapse_iff outerVertices (markedLevelVertices state) iso q (outerStrong q)).mpr actual
  · intro r returned
    have original : ret=some (coords.forward r) := by
      cases ret with
      | none => cases returned
      | some s =>
        have equal : coords.backward s=r := Option.some.inj returned
        exact congrArg some ((coords.right_inverse s).symm.trans (congrArg coords.forward equal))
    have physical := spec.physical (coords.forward r) original
    refine ⟨graph_iso_surviving_strong_pullback iso r physical.1,?_⟩
    intro q
    rw [iso.edge_iff,physical.2]
    exact ⟨fun equal => label_iso_injective coords (equal.trans rootCoord.symm),
      fun equal => (congrArg coords.forward equal).trans rootCoord⟩
omit outerVertices in
theorem marked_tower_independent_ALL_native_slot_colors (q : Q) :
    let iso := markedTowerIndependentCanonicalLevelIso state loopless entryIn root data
      outerLoopless outerStrong singleton flat header same
    ((q≠root ∧ (∃ a,state.marks a ∧ label a=q) ∧
      ¬ (∃ a b,label a=q ∧ label b=q ∧ a≠b)) ↔
      markedLevelSingletonMarks state (iso.forward q)) ∧
    ((q≠root ∧ (∃ a b,label a=q ∧ label b=q ∧ a≠b) ∧
      ∃ a,state.marks a ∧ label a=q) ↔ markedLevelChildSlots state (iso.forward q)) := by
  let iso := markedTowerIndependentCanonicalLevelIso state loopless entryIn root data
    outerLoopless outerStrong singleton flat header same
  have members := marked_tower_independent_ALL_canonical_cell_membership state loopless entryIn root data
    outerLoopless outerStrong singleton flat header same
  have marked := marked_tower_independent_ALL_native_mark_fibers state loopless entryIn root data
    outerLoopless outerStrong singleton flat header same q
  have fat : (∃ a b,label a=q ∧ label b=q ∧ a≠b) ↔
      (∃ a b,markedLevelLabel state a=iso.forward q ∧ markedLevelLabel state b=iso.forward q ∧ a≠b) := by
    constructor
    · rintro ⟨a,b,ha,hb,ne⟩; exact ⟨a,b,(members a q).mp ha,(members b q).mp hb,ne⟩
    · rintro ⟨a,b,ha,hb,ne⟩; exact ⟨a,b,(members a q).mpr ha,(members b q).mpr hb,ne⟩
  have proper : q≠root ↔ iso.forward q≠markedLevelLabel state state.header := by
    apply not_congr
    exact ⟨fun eq => (congrArg iso.forward eq).trans (congrArg (markedLevelLabel state) header),
      fun eq => label_iso_injective iso (eq.trans (congrArg (markedLevelLabel state) header).symm)⟩
  constructor
  · change (_ ∧ _ ∧ ¬ _) ↔ (_ ∧ _ ∧ ¬ (_ ∧ _))
    constructor
    · rintro ⟨different,mark,small⟩
      exact ⟨proper.mp different,marked.mp mark,fun big => small (fat.mpr big.1)⟩
    · rintro ⟨different,mark,small⟩
      exact ⟨proper.mpr different,marked.mpr mark,fun big => small ⟨fat.mp big,mark⟩⟩
  · change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    exact and_congr proper (and_congr fat marked)

omit outerVertices in
noncomputable def markedTowerIndependentPhysicalPeelBlock (q : Q) (different : q≠root) :
    MarkedPeelBlock state := by
  let S := fun a => label a=q
  let b : {a // S a} := ⟨entry q,entryIn q⟩
  have outside : ¬ S state.header := by
    rw [← header]
    exact fun hit => different ((entryIn root).symm.trans hit).symm
  have common : ∀ a d,¬ S a → S d → state.relation a d → d=b.val := by
    intro a d out member edge
    rw [← same] at edge
    exact (single_entry_inflation_common_entry data a d (fun eq => out (eq.trans member)) edge).trans (congrArg entry member)
  have scc : DeletedSCC state.relation state.header (entry q)=S := by
    rw [← header,← same]
    funext a
    apply propext
    rw [single_entry_inflation_flat_level_deleted_scc_exact data entryIn root singleton flat]
    constructor
    · intro member
      exact (entryIn q).symm.trans member.2 |>.symm
    · intro member
      refine ⟨?_,(entryIn q).trans member.symm⟩
      intro eq
      exact outside (header ▸ eq ▸ member)
  refine ⟨S,b,outside,?_,?_,?_⟩
  · exact common
  · intro a d ha hd
    rw [← same]
    apply reach_mono (h := single_entry_inflation_strong_fibers data a d (ha.trans hd.symm))
    intro x y edge
    exact ⟨edge.1.trans ha,edge.2.1.trans ha,edge.2.2⟩
  · intro a d ha hd edge xs path
    have entryScc : DeletedSCC state.relation state.header (entry q) b.val :=
      (Iff.of_eq (congrFun scc b.val)).mpr b.property
    have oldCommon : ∀ a d,¬ DeletedSCC state.relation state.header (entry q) a → DeletedSCC state.relation state.header (entry q) d → state.relation a d → d=b.val := by
      rw [scc]; exact common
    exact (top_block_escape oldCommon entryScc
      ((Iff.of_eq (congrFun scc a)).mpr ha)
      (fun hit => hd ((Iff.of_eq (congrFun scc d)).mp hit)) edge path).2

end PhysicalNativeReturn

section ActualPhysicalReturnedFrame
universe u v
theorem marked_tower_actual_return_ENTIRE_physical_native_frame
    (parent : MarkedStrongState.{u}) (block : MarkedPeelBlock parent)
    {Q : Type v} {outer : Q → Q → Prop}
    {label : (block.returnState parent).carrier → Q}
    {entry : Q → (block.returnState parent).carrier}
    (entryIn : ∀ q,label (entry q)=q) (root : Q) (vertices : FiniteListing Q)
    (data : SingleEntryInflationData outer label entry)
    (outerLoopless : Loopless outer) (outerStrong : Strong outer)
    (singleton : ∀ a,label a=root → a=entry root)
    (flat : Acyclic (deleteVertex outer root))
    (header : entry root=(block.returnState parent).header)
    (same : singleEntryInflationRelation data=(block.returnState parent).relation)
    (valid : parent.AllMarksValid) :
    LevelMarkedFlatSpec outer root
      (fun q => q≠root ∧ ∃ a,(block.returnState parent).marks a ∧ label a=q)
      (some (label none)) ∧
    (∀ a,label a=label none ↔ a=none) := by
  let child := block.returnState parent
  let loopless : Loopless child.relation := by
    rw [← same]; exact single_entry_inflation_loopless data
  let iso := markedTowerIndependentCanonicalLevelIso child loopless entryIn root data
    outerLoopless outerStrong singleton flat header same
  have coord := marked_tower_independent_ALL_canonical_quotient_coordinates child loopless entryIn root data
    outerLoopless outerStrong singleton flat header same
  have forward : ∀ a,iso.forward (label a)=markedLevelLabel child a := coord
  have fresh : iso.backward (markedLevelLabel child none)=label none :=
    (congrArg iso.backward (forward none)).symm.trans (iso.left_inverse (label none))
  constructor
  · have spec := marked_tower_independent_ENTIRE_native_physical_return_alphabet child loopless entryIn root vertices data
      outerLoopless outerStrong singleton flat header same
      (some (markedLevelLabel child none)) (markedLevelPhysicalReturnSpec parent block)
      ((marked_level_joint_conjunction child).mp ((marked_level_peel_states_iff parent block).mp valid).2).1
    change LevelMarkedFlatSpec outer root _ (some (iso.backward (markedLevelLabel child none))) at spec
    rw [fresh] at spec
    exact spec
  · intro a
    constructor
    · intro equal
      apply (marked_level_return_fresh_fiber parent block a).mp
      exact (forward a).symm.trans ((congrArg iso.forward equal).trans (forward none))
    · intro equal
      exact congrArg label equal
end ActualPhysicalReturnedFrame


section WholePhysicalNativeLevels
universe u

def MarkedTowerPhysicalTreeNativeLevels {C : Type u} :
    MarkedTowerPhysicalTreeCode C → (C → Prop) → Option C → Prop
  | .node frame sources children => fun marks ret =>
    LevelMarkedFlatSpec frame.outer.val frame.root
      (fun q => q≠frame.root ∧ ((∃ a,marks a ∧ frame.owner a=q) ∨ MarkedTowerPhysicalCellFat frame q))
      (ret.map frame.owner) ∧
    ∀ q fat,MarkedTowerPhysicalTreeNativeLevels (children q fat)
      (fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩)
      (some none)

theorem marked_tower_physical_ENTIRE_actual_native_return_levels
    {C : Type u} (vertices : FiniteListing C) (E : C → C → Prop) (header : C) (marks : C → Prop)
    (strong : Strong E) (headerValid : T1T2Collapse E header)
    (code : MarkedTowerPhysicalTreeCode C)
    (body : MarkedTowerPhysicalTreeBodyAdmissible code)
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns code)
    (pins : markedTowerPhysicalTreePins code header marks)
    (graph : markedTowerPhysicalTreeRelation code=E)
    (all : ∀ a,marks a → T1T2Collapse E a)
    (cells : MarkedTowerPhysicalTreeIndependentCoreCells code marks)
    (ret : Option C)
    (returns : MarkedLevelNativeReturnSpec
      (⟨C,vertices,E,header,marks,strong,headerValid⟩ : MarkedStrongState)
      (ret.map (markedLevelLabel (⟨C,vertices,E,header,marks,strong,headerValid⟩ : MarkedStrongState)))) :
    MarkedTowerPhysicalTreeNativeLevels code marks ret := by
  induction code with
  | @node C frame sources children ih =>
    let state : MarkedStrongState := ⟨C,vertices,E,header,marks,strong,headerValid⟩
    let data := markedTowerPhysicalTreeInflationData vertices frame sources children body
    have same : singleEntryInflationRelation data=state.relation :=
      (marked_tower_physical_tree_ENTIRE_independent_inflation vertices frame sources children body).trans graph
    let loopless : Loopless state.relation := by rw [← same]; exact single_entry_inflation_loopless data
    let iso := markedTowerIndependentCanonicalLevelIso state loopless frame.entryIn frame.root data
      frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat pins.1 same
    have coord : ∀ a,iso.forward (frame.owner a)=markedLevelLabel state a :=
      marked_tower_independent_ALL_canonical_quotient_coordinates state loopless frame.entryIn frame.root data
        frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat pins.1 same
    have populations := marked_tower_physical_ALL_native_mark_and_singleton_populations (.node frame sources children) marks cells
    constructor
    · have spec := marked_tower_independent_ENTIRE_native_physical_return_alphabet state loopless frame.entryIn frame.root frame.vertices data
        frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat pins.1 same
        (ret.map (markedLevelLabel state)) returns ((marked_level_joint_conjunction state).mp all).1
      have flag : (ret.map (markedLevelLabel state)).map iso.backward=ret.map frame.owner := by
        cases ret with
        | none => rfl
        | some a =>
          exact congrArg some ((congrArg iso.backward (coord a)).symm.trans (iso.left_inverse (frame.owner a)))
      change LevelMarkedFlatSpec frame.outer.val frame.root _ ((ret.map (markedLevelLabel state)).map iso.backward) at spec
      rw [flag] at spec
      refine ⟨fun q member => member.1,?_,spec.strong,spec.flat,spec.loopless,?_,spec.physical⟩
      · intro r returned
        have proper := spec.properReturn r returned
        exact ⟨proper.1,fun member => proper.2 ⟨member.1,member.2.elim id (populations.1 r)⟩⟩
      · intro q member
        exact spec.marked q ⟨member.1,member.2.elim id (populations.1 q)⟩
    · intro q fat
      have different : q≠frame.root := by
        intro eq
        obtain ⟨a,b,ha,hb,ne⟩ := fat
        exact ne ((frame.singletonRoot a (ha.trans eq)).trans (frame.singletonRoot b (hb.trans eq)).symm)
      let block := markedTowerIndependentPhysicalPeelBlock state frame.entryIn frame.root data
        frame.singletonRoot frame.flat pins.1 same q different
      let child := block.returnState state
      have childGraph : markedTowerPhysicalTreeRelation (children q fat)=child.relation := by
        change markedTowerPhysicalTreeRelation (children q fat)=returnRelation E (fun a => frame.owner a=q) ⟨frame.entry q,frame.entryIn q⟩
        exact (faithful q fat).1.trans (congrArg (fun F => returnRelation F (fun a => frame.owner a=q) ⟨frame.entry q,frame.entryIn q⟩) graph)
      have childAll := ((marked_level_peel_states_iff state block).mp all).2
      have childMarks : child.marks=(fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩) := by
        funext v
        cases v <;> rfl
      have childHeader : child.header=some ⟨frame.entry q,frame.entryIn q⟩ := rfl
      have childPins : markedTowerPhysicalTreePins (children q fat) child.header child.marks := by
        apply Eq.mp _ (pins.2 q fat)
        congr 1
        funext v
        cases v <;> rfl
      have childCells : MarkedTowerPhysicalTreeIndependentCoreCells (children q fat) child.marks := by
        apply Eq.mp _ (cells.2 q fat)
        congr 1
        funext v
        cases v <;> rfl
      have result := ih q fat child.vertices child.relation child.header child.marks child.strong child.headerValid
        (body q fat).2 (faithful q fat).2 childPins childGraph childAll childCells
        (some none) (markedLevelPhysicalReturnSpec state block)
      apply Eq.mp _ result
      congr 1
      funext v
      cases v <;> rfl

theorem marked_tower_physical_ENTIRE_native_levels_imply_local_validity
    {C : Type u} (code : MarkedTowerPhysicalTreeCode C) (marks : C → Prop) (ret : Option C)
    (native : MarkedTowerPhysicalTreeNativeLevels code marks ret) :
    MarkedTowerPhysicalTreeLevelValid code marks := by
  induction code with
  | node frame sources children ih =>
    constructor
    · intro q marked
      by_cases root : q=frame.root
      · exact root.symm ▸ frame.outer.property.2.2
      · exact native.1.marked q ⟨root,Or.inl marked⟩
    · intro q fat
      exact ih q fat _ _ (native.2 q fat)

theorem marked_tower_physical_ENTIRE_local_grammar_iff_actual_native_levels
    {C : Type u} (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C)
    (header : C) (marks : C → Prop)
    (body : MarkedTowerPhysicalTreeBodyAdmissible code)
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns code)
    (pins : markedTowerPhysicalTreePins code header marks)
    (cells : MarkedTowerPhysicalTreeIndependentCoreCells code marks) :
    MarkedTowerPhysicalTreeLevelValid code marks ↔
      MarkedTowerPhysicalTreeNativeLevels code marks none := by
  constructor
  · intro levels
    cases code with
    | node frame sources children =>
      let data := markedTowerPhysicalTreeInflationData vertices frame sources children body
      let state := selfcoreIndependentInflationState vertices frame.entryIn frame.root frame.outer data marks
      have graph : markedTowerPhysicalTreeRelation (.node frame sources children)=state.relation :=
        (marked_tower_physical_tree_ENTIRE_independent_inflation vertices frame sources children body).symm
      have all : state.AllMarksValid := by
        have valid := (marked_tower_physical_ENTIRE_all_marks_iff_local_levels vertices
          (.node frame sources children) marks body faithful).mpr levels
        intro a mark
        rw [← graph]
        exact valid a mark
      exact marked_tower_physical_ENTIRE_actual_native_return_levels vertices state.relation state.header marks
        state.strong state.headerValid (.node frame sources children) body faithful ⟨rfl,pins.2⟩ graph all cells
        none (markedLevelRootReturnSpec state)
  · intro native
    exact marked_tower_physical_ENTIRE_native_levels_imply_local_validity code marks none native

theorem marked_ENTIRE_original_joint_core_NORMALIZED_actual_native_levels
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    MarkedTowerPhysicalTreeNativeLevels
      (markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless accepted) state.marks none := by
  have spec := marked_ENTIRE_original_joint_core_NORMALIZED_graph_pins_returns_body_and_core state loopless accepted
  have conditions := marked_ENTIRE_original_joint_core_NORMALIZED_all_local_conditions state loopless accepted
  exact (marked_tower_physical_ENTIRE_local_grammar_iff_actual_native_levels state.vertices _ state.header state.marks
    spec.2.2.2.1 spec.2.2.1 spec.2.1 conditions.2).mp conditions.1

end WholePhysicalNativeLevels


section WholePhysicalNativeCoefficientPorts
universe u

def markedTowerPhysicalSingletonSlots {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (q : frame.quotient) : Prop :=
  q≠frame.root ∧ (∃ a,marks a ∧ frame.owner a=q) ∧ ¬ MarkedTowerPhysicalCellFat frame q

def markedTowerPhysicalChildSlots {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C)
    (q : frame.quotient) : Prop := q≠frame.root ∧ MarkedTowerPhysicalCellFat frame q

theorem marked_tower_physical_ALL_native_slot_union {C : Type u}
    (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (q : frame.quotient) :
    markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q ↔
      q≠frame.root ∧ ((∃ a,marks a ∧ frame.owner a=q) ∨ MarkedTowerPhysicalCellFat frame q) := by
  classical
  constructor
  · rintro (⟨proper,marked,_⟩ | ⟨proper,fat⟩)
    · exact ⟨proper,Or.inl marked⟩
    · exact ⟨proper,Or.inr fat⟩
  · rintro ⟨proper,marked | fat⟩
    · by_cases fat : MarkedTowerPhysicalCellFat frame q
      · exact Or.inr ⟨proper,fat⟩
      · exact Or.inl ⟨proper,marked,fat⟩
    · exact Or.inr ⟨proper,fat⟩

theorem marked_tower_physical_actual_native_slot_color_spec {C : Type u}
    (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option frame.quotient)
    (spec : LevelMarkedFlatSpec frame.outer.val frame.root
      (fun q => q≠frame.root ∧ ((∃ a,marks a ∧ frame.owner a=q) ∨ MarkedTowerPhysicalCellFat frame q)) ret) :
    LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks) (markedTowerPhysicalChildSlots frame) ret := by
  refine ⟨fun q member => member.1,fun q member => member.1,?_,?_⟩
  · intro q single child
    exact single.2.2 child.2
  · intro r returned
    have proper := spec.properReturn r returned
    exact ⟨Ne.symm proper.1,
      fun single => proper.2 ((marked_tower_physical_ALL_native_slot_union frame marks r).mp (Or.inl single)),
      fun child => proper.2 ((marked_tower_physical_ALL_native_slot_union frame marks r).mp (Or.inr child))⟩

theorem marked_tower_physical_ENTIRE_native_finite_key_family_count {C : Type u}
    (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option frame.quotient)
    (spec : LevelMarkedFlatSpec frame.outer.val frame.root
      (fun q => q≠frame.root ∧ ((∃ a,marks a ∧ frame.owner a=q) ∨ MarkedTowerPhysicalCellFat frame q)) ret)
    (key : LevelFiniteRefinedKey (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) :
    finiteCardinality ⟨levelMarkedFiniteKeyFiberListing frame.vertices frame.root
      (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q)
      (markedTowerPhysicalChildSlots frame) ret key⟩ =
    levelRefinedNativeCoefficient (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks))
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) ret.isSome key :=
  level_marked_finite_key_native_coefficient_count frame.vertices
    (marked_tower_physical_actual_native_slot_color_spec frame marks ret spec) key

theorem marked_tower_physical_ENTIRE_native_FULL_child_Q_family_count {C : Type u}
    (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option frame.quotient)
    (spec : LevelMarkedFlatSpec frame.outer.val frame.root
      (fun q => q≠frame.root ∧ ((∃ a,marks a ∧ frame.owner a=q) ∨ MarkedTowerPhysicalCellFat frame q)) ret)
    (wanted : LevelBoundedDegreeShot (frame.vertices.elements.length-1) → Nat) (returnIn : Nat) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing frame.vertices frame.root
      (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q) ret)
      (LevelMarkedFullChildReturnSelection frame.vertices (markedTowerPhysicalChildSlots frame) ret
        (levelLiftFiniteChildHistogram (frame.vertices.elements.length-1) wanted) returnIn)⟩ =
    levelRefinedNativeFullChildReturnMarginal (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks))
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) ret.isSome wanted returnIn :=
  level_marked_native_full_child_return_marginal_count frame.vertices
    (marked_tower_physical_actual_native_slot_color_spec frame marks ret spec) wanted returnIn

section ActualCanonicalPhysicalKeys
variable (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
variable (frame : MarkedTowerPhysicalLevelFrame state.carrier)
variable (data : SingleEntryInflationData frame.outer.val frame.owner frame.entry)
variable (header : frame.entry frame.root=state.header)
variable (same : singleEntryInflationRelation data=state.relation)
variable (fatMarked : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,state.marks a ∧ frame.owner a=q)
include loopless data header same fatMarked

theorem marked_tower_physical_ALL_canonical_native_slot_coordinates (q : frame.quotient) :
    let iso := markedTowerIndependentCanonicalLevelIso state loopless frame.entryIn frame.root data
      frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat header same
    (markedTowerPhysicalSingletonSlots frame state.marks q ↔ markedLevelSingletonMarks state (iso.forward q)) ∧
    (markedTowerPhysicalChildSlots frame q ↔ markedLevelChildSlots state (iso.forward q)) := by
  have colors := marked_tower_independent_ALL_native_slot_colors state loopless frame.entryIn frame.root data
    frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat header same q
  constructor
  · exact colors.1
  · constructor
    · intro child
      exact colors.2.mp ⟨child.1,child.2,fatMarked q child.2⟩
    · intro child
      have old := colors.2.mpr child
      exact ⟨old.1,old.2.1⟩

theorem marked_tower_physical_ENTIRE_literal_native_key_recovery (ret : Option frame.quotient) :
    let iso := markedTowerIndependentCanonicalLevelIso state loopless frame.entryIn frame.root data
      frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat header same
    let children := markedTowerPhysicalChildSlots frame
    let childCoords := fun q => (marked_tower_physical_ALL_canonical_native_slot_coordinates state loopless frame data header same fatMarked q).2.symm
    markedLevelNativeKey state (ret.map iso.forward)=
      (levelMarkedGraphRelabelKeyLabels frame.vertices (markedLevelVertices state) iso children
        (markedLevelChildSlots state) childCoords).forward
      (levelActualFiniteRefinedKey frame.vertices frame.root children ret frame.outer.val frame.outer.property.2.1) := by
  let iso := markedTowerIndependentCanonicalLevelIso state loopless frame.entryIn frame.root data
    frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat header same
  let graphIso : GraphIso frame.outer.val (markedLevelRelation state) :=
    ⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse,
      marked_tower_independent_ENTIRE_canonical_outer state loopless frame.entryIn frame.root data
        frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat header same⟩
  have rootCoord : iso.forward frame.root=markedLevelLabel state state.header := congrArg (markedLevelLabel state) header
  have childCoords : ∀ q,markedLevelChildSlots state (iso.forward q) ↔ markedTowerPhysicalChildSlots frame q :=
    fun q => (marked_tower_physical_ALL_canonical_native_slot_coordinates state loopless frame data header same fatMarked q).2.symm
  change levelActualFiniteRefinedKey (markedLevelVertices state) (markedLevelLabel state state.header)
    (markedLevelChildSlots state) (ret.map iso.forward) (markedLevelRelation state) (marked_level_relation_loopless state)=_
  apply level_finite_refined_key_lift_injective
  · rw [level_actual_finite_refined_entry,level_marked_graph_key_relabel_entry,level_actual_finite_refined_entry]
    have degree := level_actual_full_degree_iso frame.vertices (markedLevelVertices state) graphIso frame.root
    have shot := level_actual_return_shot_iso graphIso ret frame.root
    change bipartiteOutDegree (markedLevelVertices state) (markedLevelRelation state) (iso.forward frame.root)=_ at degree
    change levelActualReturnShot (markedLevelRelation state) (ret.map iso.forward) (iso.forward frame.root)=_ at shot
    rw [rootCoord] at degree shot
    exact Prod.ext degree shot
  · intro tag
    rw [level_actual_finite_refined_histogram,level_marked_graph_key_relabel_histogram,level_actual_finite_refined_histogram]
    exact level_actual_child_histogram_iso frame.vertices (markedLevelVertices state) graphIso ret
      (markedTowerPhysicalChildSlots frame) (markedLevelChildSlots state) childCoords tag
  · rw [level_actual_finite_refined_return,level_marked_graph_key_relabel_return,level_actual_finite_refined_return]
    exact level_actual_return_indegree_iso frame.vertices (markedLevelVertices state) graphIso ret

noncomputable def markedTowerPhysicalCanonicalNativeFiberIso (ret : Option frame.quotient)
    (key : LevelFiniteRefinedKey (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) :
    let iso := markedTowerIndependentCanonicalLevelIso state loopless frame.entryIn frame.root data
      frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat header same
    let children := markedTowerPhysicalChildSlots frame
    let childCoords := fun q => (marked_tower_physical_ALL_canonical_native_slot_coordinates state loopless frame data header same fatMarked q).2.symm
    LabelIso
      (LevelMarkedFiniteKeyFiber frame.vertices frame.root
        (fun q => markedTowerPhysicalSingletonSlots frame state.marks q ∨ children q) children ret key)
      (LevelMarkedFiniteKeyFiber (markedLevelVertices state) (markedLevelLabel state state.header)
        (fun q => markedLevelSingletonMarks state q ∨ markedLevelChildSlots state q)
        (markedLevelChildSlots state) (ret.map iso.forward)
        ((levelMarkedGraphRelabelKeyLabels frame.vertices (markedLevelVertices state) iso children
          (markedLevelChildSlots state) childCoords).forward key)) := by
  let iso := markedTowerIndependentCanonicalLevelIso state loopless frame.entryIn frame.root data
    frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat header same
  have colors := marked_tower_physical_ALL_canonical_native_slot_coordinates state loopless frame data header same fatMarked
  exact levelMarkedFiniteKeyRelabelFiberLabels frame.vertices (markedLevelVertices state) iso
    frame.root (markedLevelLabel state state.header)
    (fun q => markedTowerPhysicalSingletonSlots frame state.marks q ∨ markedTowerPhysicalChildSlots frame q)
    (fun q => markedLevelSingletonMarks state q ∨ markedLevelChildSlots state q)
    ret (ret.map iso.forward) (congrArg (markedLevelLabel state) header)
    (fun q => or_congr (colors q).1.symm (colors q).2.symm) rfl
    (markedTowerPhysicalChildSlots frame) (markedLevelChildSlots state) (fun q => (colors q).2.symm) key

end ActualCanonicalPhysicalKeys

theorem marked_tower_physical_tree_ENTIRE_literal_native_key_recovery
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (frame : MarkedTowerPhysicalLevelFrame state.carrier)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (body : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children))
    (pins : markedTowerPhysicalTreePins (.node frame sources children) state.header state.marks)
    (graph : markedTowerPhysicalTreeRelation (.node frame sources children)=state.relation)
    (cells : MarkedTowerPhysicalTreeIndependentCoreCells (.node frame sources children) state.marks)
    (ret : Option frame.quotient) :
    let data := markedTowerPhysicalTreeInflationData state.vertices frame sources children body
    let same := (marked_tower_physical_tree_ENTIRE_independent_inflation state.vertices frame sources children body).trans graph
    let iso := markedTowerIndependentCanonicalLevelIso state loopless frame.entryIn frame.root data
      frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat pins.1 same
    ∃ childCoords : ∀ q,markedLevelChildSlots state (iso.forward q) ↔ markedTowerPhysicalChildSlots frame q,
      markedLevelNativeKey state (ret.map iso.forward)=
        (levelMarkedGraphRelabelKeyLabels frame.vertices (markedLevelVertices state) iso
          (markedTowerPhysicalChildSlots frame) (markedLevelChildSlots state) childCoords).forward
        (levelActualFiniteRefinedKey frame.vertices frame.root (markedTowerPhysicalChildSlots frame)
          ret frame.outer.val frame.outer.property.2.1) := by
  let data := markedTowerPhysicalTreeInflationData state.vertices frame sources children body
  let same := (marked_tower_physical_tree_ENTIRE_independent_inflation state.vertices frame sources children body).trans graph
  have fatMarked := (marked_tower_physical_ALL_native_mark_and_singleton_populations (.node frame sources children) state.marks cells).1
  let childCoords := fun q => (marked_tower_physical_ALL_canonical_native_slot_coordinates state loopless frame data pins.1 same fatMarked q).2.symm
  exact ⟨childCoords,marked_tower_physical_ENTIRE_literal_native_key_recovery state loopless frame data pins.1 same fatMarked ret⟩

end WholePhysicalNativeCoefficientPorts


/-! Literal ancestor minimum-exit populations in independent source columns. -/
section PhysicalAncestorSourceColumns
universe u
variable {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C)
variable (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
  {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
variable (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
  MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))

theorem marked_tower_physical_native_return_ENTIRE_singleton
    (marks : C → Prop) (fresh : C)
    (native : LevelMarkedFlatSpec frame.outer.val frame.root
      (fun q => q≠frame.root ∧ ((∃ a,marks a ∧ frame.owner a=q) ∨ MarkedTowerPhysicalCellFat frame q))
      (some (frame.owner fresh))) :
    ∀ a,frame.owner a=frame.owner fresh → a=fresh := by
  have proper := native.properReturn (frame.owner fresh) rfl
  intro a owner
  apply Classical.byContradiction
  intro different
  exact proper.2 ⟨Ne.symm proper.1,Or.inr ⟨a,fresh,owner,rfl,different⟩⟩

theorem marked_tower_physical_ENTIRE_singleton_target_source_column
    (fresh : C) (singleton : ∀ a,frame.owner a=frame.owner fresh → a=fresh)
    (a : C) :
    markedTowerPhysicalTreeRelation (.node frame sources children) a fresh ↔
      ∃ arc : SelfcoreTowerArc frame.outer.val,∃ ha : frame.owner a=arc.val.1,
        arc.val.2=frame.owner fresh ∧ (sources arc).val ⟨a,ha⟩ := by
  constructor
  · intro edge
    rcases edge with ⟨q,ha,hb,fat,_⟩ | ⟨_,_,arc,ha,hb,hit⟩
    · obtain ⟨x,y,hx,hy,ne⟩ := fat
      exact False.elim (ne ((singleton x (hx.trans hb.symm)).trans (singleton y (hy.trans hb.symm)).symm))
    · exact ⟨arc,ha,hb,hit⟩
  · rintro ⟨arc,ha,hb,hit⟩
    have different : frame.owner a≠frame.owner fresh := by
      intro equal
      have loop := arc.property
      rw [← ha,hb,← equal] at loop
      exact frame.outer.property.2.1 _ loop
    exact Or.inr ⟨different,(singleton (frame.entry (frame.owner fresh)) (frame.entryIn _)).symm,arc,ha,hb,hit⟩

theorem marked_tower_physical_ENTIRE_exterior_source_columns
    (q : frame.quotient) (a : C) (owner : frame.owner a=q) :
    (∃ b,frame.owner b≠q ∧ markedTowerPhysicalTreeRelation (.node frame sources children) a b) ↔
      ∃ arc : SelfcoreTowerArc frame.outer.val,∃ ha : frame.owner a=arc.val.1,
        arc.val.2≠q ∧ (sources arc).val ⟨a,ha⟩ := by
  constructor
  · rintro ⟨b,outside,edge⟩
    rcases edge with ⟨r,ha,hb,_,_⟩ | ⟨_,_,arc,ha,hb,hit⟩
    · exact False.elim (outside (hb.trans (ha.symm.trans owner)))
    · exact ⟨arc,ha,fun eq => outside (hb.symm.trans eq),hit⟩
  · rintro ⟨arc,ha,outside,hit⟩
    refine ⟨frame.entry arc.val.2,?_,Or.inr ⟨?_,?_,arc,ha,?_,hit⟩⟩
    · rw [frame.entryIn]; exact outside
    · rw [frame.entryIn,owner]; exact fun eq => outside eq.symm
    · rw [frame.entryIn]
    · exact (frame.entryIn _).symm
end PhysicalAncestorSourceColumns
section ActualAncestorSourcePopulations
universe u
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (entry : {b // ancestor.region d b})
variable (frame : MarkedTowerPhysicalLevelFrame (Option {b // ancestor.region d b}))
variable (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
  {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
variable (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
  MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
variable (marks : Option {b // ancestor.region d b} → Prop)
variable (native : LevelMarkedFlatSpec frame.outer.val frame.root
  (fun q => q≠frame.root ∧ ((∃ a,marks a ∧ frame.owner a=q) ∨ MarkedTowerPhysicalCellFat frame q))
  (some (frame.owner none)))
variable (graph : markedTowerPhysicalTreeRelation (.node frame sources children)=
  returnRelation state.relation (ancestor.region d) entry)

noncomputable def markedTowerAncestorFreeSourceCount : Nat :=
  selectionSize (towerAncestorPhysicalChildren state d ancestor).elements
    (fun a => ∃ arc : SelfcoreTowerArc frame.outer.val,
      ∃ ha : frame.owner (some (towerAncestorParentSource state d ancestor a))=arc.val.1,
        arc.val.2=frame.owner none ∧ (sources arc).val ⟨some (towerAncestorParentSource state d ancestor a),ha⟩)

noncomputable def markedTowerAncestorSettledSourceCount (q : frame.quotient) : Nat :=
  selectionSize (towerAncestorPhysicalChildren state d ancestor).elements
    (fun a => (∃ arc : SelfcoreTowerArc frame.outer.val,
      ∃ ha : frame.owner (some (towerAncestorParentSource state d ancestor a))=arc.val.1,
        arc.val.2≠q ∧ (sources arc).val ⟨some (towerAncestorParentSource state d ancestor a),ha⟩) ∧
      ¬ (∃ arc : SelfcoreTowerArc frame.outer.val,
      ∃ ha : frame.owner (some (towerAncestorParentSource state d ancestor a))=arc.val.1,
        arc.val.2=frame.owner none ∧ (sources arc).val ⟨some (towerAncestorParentSource state d ancestor a),ha⟩))

include native graph
theorem marked_tower_ancestor_ENTIRE_minimum_prefix_source_population :
    ((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum =
    selectionSize (towerAncestorPhysicalChildren state d ancestor).elements
      (fun a => ∃ arc : SelfcoreTowerArc frame.outer.val,
        ∃ ha : frame.owner (some (towerAncestorParentSource state d ancestor a))=arc.val.1,
          arc.val.2=frame.owner none ∧ (sources arc).val ⟨some (towerAncestorParentSource state d ancestor a),ha⟩) := by
  rw [tower_ancestor_histogram_return_columns state d ancestor entry]
  have singleton := marked_tower_physical_native_return_ENTIRE_singleton frame marks none native
  have pred : (fun a => returnRelation state.relation (ancestor.region d) entry
      (some (towerAncestorParentSource state d ancestor a)) none) =
      (fun a => ∃ arc : SelfcoreTowerArc frame.outer.val,
        ∃ ha : frame.owner (some (towerAncestorParentSource state d ancestor a))=arc.val.1,
          arc.val.2=frame.owner none ∧ (sources arc).val ⟨some (towerAncestorParentSource state d ancestor a),ha⟩) := by
    funext a
    apply propext
    rw [← graph]
    exact marked_tower_physical_ENTIRE_singleton_target_source_column frame sources children none singleton _
  rw [pred]

theorem marked_tower_ancestor_ENTIRE_settled_source_population
    (q : frame.quotient)
    (cell : ∀ v,towerAncestorReturnChild state d ancestor v ↔ frame.owner v=q) :
    towerAncestorHistogram state d ancestor ⟨d,by omega⟩ =
    selectionSize (towerAncestorPhysicalChildren state d ancestor).elements
      (fun a => (∃ arc : SelfcoreTowerArc frame.outer.val,
        ∃ ha : frame.owner (some (towerAncestorParentSource state d ancestor a))=arc.val.1,
          arc.val.2≠q ∧ (sources arc).val ⟨some (towerAncestorParentSource state d ancestor a),ha⟩) ∧
        ¬ (∃ arc : SelfcoreTowerArc frame.outer.val,
        ∃ ha : frame.owner (some (towerAncestorParentSource state d ancestor a))=arc.val.1,
          arc.val.2=frame.owner none ∧ (sources arc).val ⟨some (towerAncestorParentSource state d ancestor a),ha⟩)) := by
  rw [tower_ancestor_histogram_settled_columns state d ancestor entry]
  have singleton := marked_tower_physical_native_return_ENTIRE_singleton frame marks none native
  have pred : (fun a => (∃ target,¬ towerAncestorReturnChild state d ancestor target ∧
      returnRelation state.relation (ancestor.region d) entry (some (towerAncestorParentSource state d ancestor a)) target) ∧
      ¬ returnRelation state.relation (ancestor.region d) entry (some (towerAncestorParentSource state d ancestor a)) none) =
      (fun a => (∃ arc : SelfcoreTowerArc frame.outer.val,
        ∃ ha : frame.owner (some (towerAncestorParentSource state d ancestor a))=arc.val.1,
          arc.val.2≠q ∧ (sources arc).val ⟨some (towerAncestorParentSource state d ancestor a),ha⟩) ∧
        ¬ (∃ arc : SelfcoreTowerArc frame.outer.val,
        ∃ ha : frame.owner (some (towerAncestorParentSource state d ancestor a))=arc.val.1,
          arc.val.2=frame.owner none ∧ (sources arc).val ⟨some (towerAncestorParentSource state d ancestor a),ha⟩)) := by
    funext a
    apply propext
    rw [← graph]
    apply and_congr
    · have outside : (∃ target,¬ towerAncestorReturnChild state d ancestor target ∧
          markedTowerPhysicalTreeRelation (.node frame sources children) (some (towerAncestorParentSource state d ancestor a)) target) ↔
          ∃ target,frame.owner target≠q ∧
          markedTowerPhysicalTreeRelation (.node frame sources children) (some (towerAncestorParentSource state d ancestor a)) target := by
        simp only [cell]
      exact outside.trans (marked_tower_physical_ENTIRE_exterior_source_columns frame sources children q _
        ((cell _).mp a.property))
    · exact not_congr (marked_tower_physical_ENTIRE_singleton_target_source_column frame sources children none singleton _)
  rw [pred]
theorem marked_tower_ancestor_ENTIRE_literal_source_histogram_lift
    (q : frame.quotient)
    (cell : ∀ v,towerAncestorReturnChild state d ancestor v ↔ frame.owner v=q)
    (degree : Nat) :
    standaloneSelfcoreLift degree
      ((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum
      (towerAncestorHistogram state d ancestor ⟨d,by omega⟩) =
    standaloneSelfcoreLift degree
      (markedTowerAncestorFreeSourceCount state d ancestor frame sources)
      (markedTowerAncestorSettledSourceCount state d ancestor frame sources q) := by
  rw [marked_tower_ancestor_ENTIRE_minimum_prefix_source_population state d ancestor entry frame sources children marks native graph,
    marked_tower_ancestor_ENTIRE_settled_source_population state d ancestor entry frame sources children marks native graph q cell]
  rfl

end ActualAncestorSourcePopulations


/-! Derived original ancestor coordinates and complete physical source lift parameters. -/
section OriginalAncestorPhysicalCoordinates
universe u
noncomputable def markedTowerOriginalAncestorNode (state : MarkedStrongState.{u})
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) : OriginalTowerReturnNode state := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have path := tower_ancestor_frame_node state ancestor d (by omega)
  refine ⟨ancestor.region d,⟨ancestor.header d,descent_header_in hierarchy path⟩,path,?_⟩
  intro member
  have first := tower_ancestor_frame_nested state ancestor 1 d (by omega) (by omega) state.header member
  rw [ancestor.nextRegion 0 (by omega)] at first
  exact first.2.1 ancestor.initialHeader.symm

theorem marked_tower_original_node_ENTIRE_physical_child_fiber
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (m : {a // node.region a}) (different : m≠(node).entry)
    (v : (node.returnState state).carrier) :
    markedLevelLabel (node.returnState state) v=markedLevelLabel (node.returnState state) (some m) ↔
      (match v with | none => False | some a => ChildRegion state.relation node.region (node).entry.val m.val a.val) := by
  let parent := node.returnState state
  have nonroot : (some m : (parent).carrier)≠(parent).header := fun same => different (Option.some.inj same)
  have fiber := marked_level_child_fiber parent (some m) nonroot
  cases v with
  | none =>
    constructor
    · intro same
      have impossible := (original_tower_return_fresh_fiber state node (some m)).mp same.symm
      cases impossible
    · intro impossible; exact False.elim impossible
  | some a =>
    have augmented := Iff.of_eq (congrFun fiber (some a))
    have physical := augmented.trans (return_deleted_header_old_scc (node).entry m (some a))
    constructor
    · intro member
      obtain ⟨b,same,notEntry,forward,backward⟩ := physical.mp member
      have ab : a=b := Option.some.inj same
      subst b
      exact ⟨a.property,fun same => notEntry (Subtype.ext same),
        (deleted_reach_induced_iff (node).entry m a).mp forward,
        (deleted_reach_induced_iff (node).entry a m).mp backward⟩
    · rintro ⟨_,notEntry,forward,backward⟩
      exact physical.mpr ⟨a,rfl,fun same => notEntry (congrArg Subtype.val same),
        (deleted_reach_induced_iff (node).entry m a).mpr forward,
        (deleted_reach_induced_iff (node).entry a m).mpr backward⟩

variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (frame : MarkedTowerPhysicalLevelFrame ((OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive))).carrier)
variable (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
  {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
variable (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
  MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
variable (body : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children))
variable (pins : markedTowerPhysicalTreePins (.node frame sources children) ((OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive))).header ((OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive))).marks)
variable (graph : markedTowerPhysicalTreeRelation (.node frame sources children)=((OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive))).relation)

include state d ancestor positive body pins graph in
theorem marked_tower_ancestor_ENTIRE_derived_physical_cell :
    ∀ v,towerAncestorReturnChild state d ancestor v ↔
      frame.owner v=frame.owner (some ⟨ancestor.representative d,(ancestor.proper d (by omega)).1⟩) := by
  let data := markedTowerPhysicalTreeInflationData ((OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive))).vertices frame sources children body
  have same := (marked_tower_physical_tree_ENTIRE_independent_inflation ((OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive))).vertices frame sources children body).trans graph
  let loopless : Loopless ((OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive))).relation := by rw [← same]; exact single_entry_inflation_loopless data
  let iso := markedTowerIndependentCanonicalLevelIso (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) loopless frame.entryIn frame.root data
    frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat pins.1 same
  let m : {a // ancestor.region d a} := ⟨ancestor.representative d,(ancestor.proper d (by omega)).1⟩
  have different : m≠((markedTowerOriginalAncestorNode state d ancestor positive)).entry := fun equal => (ancestor.proper d (by omega)).2 (congrArg Subtype.val equal)
  have coord : ∀ v,iso.forward (frame.owner v)=markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) v :=
    marked_tower_independent_ALL_canonical_quotient_coordinates (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) loopless frame.entryIn frame.root data
      frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat pins.1 same
  intro v
  have owners : frame.owner v=frame.owner (some m) ↔ markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) v=markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) (some m) := by
    constructor
    · intro equal; exact (coord v).symm.trans ((congrArg iso.forward equal).trans (coord (some m)))
    · intro equal; exact label_iso_injective iso ((coord v).trans (equal.trans (coord (some m)).symm))
  change towerAncestorReturnChild state d ancestor v ↔ frame.owner v=frame.owner (some m)
  apply Iff.trans ?_ owners.symm
  apply Iff.trans ?_ (marked_tower_original_node_ENTIRE_physical_child_fiber state (markedTowerOriginalAncestorNode state d ancestor positive) m different v).symm
  cases v with
  | none => exact Iff.rfl
  | some a =>
    change ancestor.region (d+1) a.val ↔ ChildRegion state.relation (ancestor.region d) (ancestor.header d) (ancestor.representative d) a.val
    rw [ancestor.nextRegion d (by omega)]

include state d ancestor positive body pins graph in
theorem marked_tower_ancestor_ENTIRE_derived_fresh_singleton :
    ∀ a,frame.owner a=frame.owner none → a=none := by
  let data := markedTowerPhysicalTreeInflationData ((OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive))).vertices frame sources children body
  have same := (marked_tower_physical_tree_ENTIRE_independent_inflation ((OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive))).vertices frame sources children body).trans graph
  let loopless : Loopless ((OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive))).relation := by rw [← same]; exact single_entry_inflation_loopless data
  let iso := markedTowerIndependentCanonicalLevelIso (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) loopless frame.entryIn frame.root data
    frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat pins.1 same
  have coord : ∀ v,iso.forward (frame.owner v)=markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) v :=
    marked_tower_independent_ALL_canonical_quotient_coordinates (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) loopless frame.entryIn frame.root data
      frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat pins.1 same
  intro a owner
  exact (original_tower_return_fresh_fiber state (markedTowerOriginalAncestorNode state d ancestor positive) a).mp
    ((coord a).symm.trans ((congrArg iso.forward owner).trans (coord none)))
include state d ancestor positive body pins graph in
theorem marked_tower_ancestor_ENTIRE_derived_source_populations :
    let q := frame.owner (some ⟨ancestor.representative d,(ancestor.proper d (by omega)).1⟩)
    ((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum =
      markedTowerAncestorFreeSourceCount state d ancestor frame sources ∧
    towerAncestorHistogram state d ancestor ⟨d,by omega⟩ =
      markedTowerAncestorSettledSourceCount state d ancestor frame sources q := by
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let q := frame.owner (some ⟨ancestor.representative d,(ancestor.proper d (by omega)).1⟩)
  have singleton := marked_tower_ancestor_ENTIRE_derived_fresh_singleton state d ancestor positive frame sources children body pins graph
  have cell := marked_tower_ancestor_ENTIRE_derived_physical_cell state d ancestor positive frame sources children body pins graph
  have shot : ∀ a,returnRelation state.relation (ancestor.region d) node.entry a none ↔
      ∃ arc : SelfcoreTowerArc frame.outer.val,∃ ha : frame.owner a=arc.val.1,
        arc.val.2=frame.owner none ∧ (sources arc).val ⟨a,ha⟩ := by
    intro a
    have law := marked_tower_physical_ENTIRE_singleton_target_source_column frame sources children none singleton a
    exact (Iff.of_eq (congrFun (congrFun graph a) none)).symm.trans law
  constructor
  · rw [tower_ancestor_histogram_return_columns state d ancestor node.entry]
    change selectionSize _ _=selectionSize _ _
    apply congrArg (selectionSize (towerAncestorPhysicalChildren state d ancestor).elements)
    funext a
    exact propext (shot (some (towerAncestorParentSource state d ancestor a)))
  · rw [tower_ancestor_histogram_settled_columns state d ancestor node.entry]
    change selectionSize _ _=selectionSize _ _
    apply congrArg (selectionSize (towerAncestorPhysicalChildren state d ancestor).elements)
    funext a
    apply propext
    apply and_congr
    · have outside : (∃ target,¬ towerAncestorReturnChild state d ancestor target ∧
          returnRelation state.relation (ancestor.region d) node.entry (some (towerAncestorParentSource state d ancestor a)) target) ↔
          ∃ target,frame.owner target≠q ∧ markedTowerPhysicalTreeRelation (.node frame sources children)
            (some (towerAncestorParentSource state d ancestor a)) target := by
        change (∃ target,¬ towerAncestorReturnChild state d ancestor target ∧
          (node.returnState state).relation (some (towerAncestorParentSource state d ancestor a)) target) ↔ _
        rw [← graph]
        simp only [cell]
        rfl
      exact outside.trans (marked_tower_physical_ENTIRE_exterior_source_columns frame sources children q _
        ((cell _).mp a.property))
    · exact not_congr (shot (some (towerAncestorParentSource state d ancestor a)))

include state d ancestor positive body pins graph in
theorem marked_tower_ancestor_ENTIRE_derived_source_histogram_lift (degree : Nat) :
    standaloneSelfcoreLift degree
      ((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum
      (towerAncestorHistogram state d ancestor ⟨d,by omega⟩) =
    standaloneSelfcoreLift degree (markedTowerAncestorFreeSourceCount state d ancestor frame sources)
      (markedTowerAncestorSettledSourceCount state d ancestor frame sources
        (frame.owner (some ⟨ancestor.representative d,(ancestor.proper d (by omega)).1⟩))) := by
  have populations := marked_tower_ancestor_ENTIRE_derived_source_populations state d ancestor positive frame sources children body pins graph
  rw [populations.1,populations.2]

end OriginalAncestorPhysicalCoordinates


/-! Exact physical exit listings, all original ancestor histogram lift factors and accepted simultaneous counts. -/
open Classical
section ExactExitListingPopulations
universe u
variable (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
variable (q : MarkedLevelVertex state) (P : state.carrier → Prop)

noncomputable def markedTowerExitSelectionLabels :
    LabelIso {a : MarkedTowerExitSource state loopless q // P a.val}
      {a : SelfcoreTowerCell (markedLevelLabel state) q //
        (∃ r,(markedTowerLevelData state loopless).outgoing a.val r) ∧ P a.val} where
  forward a := ⟨⟨a.val.val,a.val.property.1⟩,a.val.property.2,a.property⟩
  backward a := ⟨⟨a.val.val,a.val.property,a.property.1⟩,a.property.2⟩
  left_inverse a := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inverse a := by apply Subtype.ext; apply Subtype.ext; rfl

theorem marked_tower_ENTIRE_selected_exit_cell_count :
    (subtypeListing (markedTowerExitSources state loopless q) (fun a => P a.val)).elements.length =
    selectionSize (subtypeListing state.vertices (fun a => markedLevelLabel state a=q)).elements
      (fun a => (∃ r,(markedTowerLevelData state loopless).outgoing a.val r) ∧ P a.val) := by
  rw [← selection_size_listing]
  exact bijection_listing_length _ _ (markedTowerExitSelectionLabels state loopless q P).forward
    (markedTowerExitSelectionLabels state loopless q P).backward
    (markedTowerExitSelectionLabels state loopless q P).left_inverse
    (markedTowerExitSelectionLabels state loopless q P).right_inverse

noncomputable def markedTowerPhysicalFreeExitCount (ret : Option (MarkedLevelVertex state)) : Nat :=
  selectionSize (subtypeListing state.vertices (fun a => markedLevelLabel state a=q)).elements
    (fun a => MarkedTowerAboveExit state loopless ret a.val)
noncomputable def markedTowerPhysicalMandatoryExitCount (ret : Option (MarkedLevelVertex state)) : Nat :=
  selectionSize (subtypeListing state.vertices (fun a => markedLevelLabel state a=q)).elements
    (fun a => (∃ r,(markedTowerLevelData state loopless).outgoing a.val r) ∧
      ¬ MarkedTowerAboveExit state loopless ret a.val)

theorem marked_tower_ENTIRE_free_exit_count (ret : Option (MarkedLevelVertex state)) :
    (subtypeListing (markedTowerExitSources state loopless q)
      (fun a => MarkedTowerAboveExit state loopless ret a.val)).elements.length =
    markedTowerPhysicalFreeExitCount state loopless q ret := by
  rw [marked_tower_ENTIRE_selected_exit_cell_count]
  apply congrArg (selectionSize (subtypeListing state.vertices (fun a => markedLevelLabel state a=q)).elements)
  funext a
  apply propext
  exact ⟨And.right,fun hit => ⟨by obtain ⟨r,_,outgoing⟩ := hit; exact ⟨r,outgoing⟩,hit⟩⟩

theorem marked_tower_ENTIRE_mandatory_exit_count (ret : Option (MarkedLevelVertex state)) :
    (subtypeListing (markedTowerExitSources state loopless q)
      (fun a => ¬ MarkedTowerAboveExit state loopless ret a.val)).elements.length =
    markedTowerPhysicalMandatoryExitCount state loopless q ret :=
  marked_tower_ENTIRE_selected_exit_cell_count state loopless q (fun a => ¬ MarkedTowerAboveExit state loopless ret a)

theorem marked_tower_recursive_return_ENTIRE_physical_population_lift_product
    (ret : Option (MarkedLevelVertex state)) :
    (finiteCardinality ⟨markedTowerRecursiveReturnGraphsListing state loopless ret⟩ : Int) =
    ((markedLevelVertices state).elements.map (fun q => standaloneSelfcoreLift
      (levelActualNonReturnDegree (markedLevelVertices state) (markedLevelRelation state) ret q)
      (markedTowerPhysicalFreeExitCount state loopless q ret)
      (markedTowerPhysicalMandatoryExitCount state loopless q ret))).prod := by
  rw [marked_tower_recursive_return_ENTIRE_physical_lift_product]
  apply congrArg List.prod
  apply List.map_congr_left
  intro r _
  rw [marked_tower_ENTIRE_free_exit_count,marked_tower_ENTIRE_mandatory_exit_count]
end ExactExitListingPopulations
section AncestorExitListingPopulations
universe u
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)

noncomputable def markedTowerAncestorCanonicalChild : MarkedLevelVertex (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) :=
  markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) (some ⟨ancestor.representative d,(ancestor.proper d (by omega)).1⟩)

include positive in
theorem marked_tower_ancestor_ENTIRE_canonical_child_fiber (v : (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)).carrier) :
    towerAncestorReturnChild state d ancestor v ↔ markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) v=(markedTowerAncestorCanonicalChild state d ancestor positive) := by
  let m : {a // ancestor.region d a} := ⟨ancestor.representative d,(ancestor.proper d (by omega)).1⟩
  have different : m≠(markedTowerOriginalAncestorNode state d ancestor positive).entry := fun same => (ancestor.proper d (by omega)).2 (congrArg Subtype.val same)
  change towerAncestorReturnChild state d ancestor v ↔ markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) v=markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) (some m)
  apply Iff.trans ?_ (marked_tower_original_node_ENTIRE_physical_child_fiber state (markedTowerOriginalAncestorNode state d ancestor positive) m different v).symm
  cases v with
  | none => exact Iff.rfl
  | some a =>
    change ancestor.region (d+1) a.val ↔ ChildRegion state.relation (ancestor.region d) (ancestor.header d) (ancestor.representative d) a.val
    rw [ancestor.nextRegion d (by omega)]

noncomputable def markedTowerAncestorPhysicalChildLabels :
    LabelIso {a // ancestor.region (d+1) a} (SelfcoreTowerCell (markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive))) (markedTowerAncestorCanonicalChild state d ancestor positive)) where
  forward a := ⟨some (towerAncestorParentSource state d ancestor a),
    (marked_tower_ancestor_ENTIRE_canonical_child_fiber state d ancestor positive _).mp a.property⟩
  backward a := match value : a.val with
    | none => False.elim ((marked_tower_ancestor_ENTIRE_canonical_child_fiber state d ancestor positive none).mpr (value ▸ a.property))
    | some b => ⟨b.val,(marked_tower_ancestor_ENTIRE_canonical_child_fiber state d ancestor positive (some b)).mpr (value ▸ a.property)⟩
  left_inverse a := Subtype.ext rfl
  right_inverse a := by
    apply Subtype.ext
    cases a with
    | mk v member =>
      cases v with
      | none => exact False.elim ((marked_tower_ancestor_ENTIRE_canonical_child_fiber state d ancestor positive none).mpr member)
      | some b => rfl

 theorem marked_tower_original_node_ENTIRE_above_exit_fresh_edge
    (original : MarkedStrongState.{u}) (node : OriginalTowerReturnNode original)
    (loopless : Loopless (node.returnState original).relation) (v : (node.returnState original).carrier) :
    MarkedTowerAboveExit (node.returnState original) loopless
      (some (markedLevelLabel (node.returnState original) none)) v ↔
    (node.returnState original).relation v none := by
  let parent := node.returnState original
  have entry := selfcore_original_node_physical_return_entry_fresh original node
  constructor
  · rintro ⟨r,returned,outgoing⟩
    have same := Option.some.inj returned
    subst r
    have edge := (marked_tower_outgoing_physical_edge parent loopless v _).mp outgoing
    rw [entry] at edge
    exact edge.2
  · intro edge
    have different : markedLevelLabel parent v≠markedLevelLabel parent none := by
      intro same
      have fresh := (original_tower_return_fresh_fiber original node v).mp same
      subst v
      exact loopless none edge
    refine ⟨markedLevelLabel parent none,rfl,?_⟩
    apply (marked_tower_outgoing_physical_edge parent loopless v _).mpr
    rw [entry]
    exact ⟨different,edge⟩

variable (loopless : Loopless (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)).relation)
include positive in
theorem marked_tower_ancestor_ENTIRE_free_exit_histogram :
    markedTowerPhysicalFreeExitCount (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) loopless (markedTowerAncestorCanonicalChild state d ancestor positive)
      (some (markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) none)) =
    ((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum := by
  rw [tower_ancestor_histogram_return_columns state d ancestor (markedTowerOriginalAncestorNode state d ancestor positive).entry]
  let labels := markedTowerAncestorPhysicalChildLabels state d ancestor positive
  let target := subtypeListing (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)).vertices (fun a => markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) a=(markedTowerAncestorCanonicalChild state d ancestor positive))
  have count := retained_selection_size_relabel (towerAncestorPhysicalChildren state d ancestor) target labels
    (fun a => returnRelation state.relation (ancestor.region d) (markedTowerOriginalAncestorNode state d ancestor positive).entry (some (towerAncestorParentSource state d ancestor a)) none)
  change selectionSize target.elements _=_
  rw [count]
  apply congrArg (selectionSize target.elements)
  funext a
  apply propext
  have edge := marked_tower_original_node_ENTIRE_above_exit_fresh_edge state (markedTowerOriginalAncestorNode state d ancestor positive) loopless a.val
  apply edge.trans
  cases a with
  | mk v member =>
    cases v with
    | none => exact False.elim ((marked_tower_ancestor_ENTIRE_canonical_child_fiber state d ancestor positive none).mpr member)
    | some b => exact Iff.rfl

include positive in
theorem marked_tower_ancestor_ENTIRE_mandatory_exit_histogram :
    markedTowerPhysicalMandatoryExitCount (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) loopless (markedTowerAncestorCanonicalChild state d ancestor positive)
      (some (markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) none)) = towerAncestorHistogram state d ancestor ⟨d,by omega⟩ := by
  rw [tower_ancestor_histogram_settled_columns state d ancestor (markedTowerOriginalAncestorNode state d ancestor positive).entry]
  let labels := markedTowerAncestorPhysicalChildLabels state d ancestor positive
  let target := subtypeListing (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)).vertices (fun a => markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) a=(markedTowerAncestorCanonicalChild state d ancestor positive))
  have count := retained_selection_size_relabel (towerAncestorPhysicalChildren state d ancestor) target labels
    (fun a => (∃ v,¬ towerAncestorReturnChild state d ancestor v ∧ returnRelation state.relation (ancestor.region d) (markedTowerOriginalAncestorNode state d ancestor positive).entry
      (some (towerAncestorParentSource state d ancestor a)) v) ∧
      ¬ returnRelation state.relation (ancestor.region d) (markedTowerOriginalAncestorNode state d ancestor positive).entry (some (towerAncestorParentSource state d ancestor a)) none)
  change selectionSize target.elements _=_
  rw [count]
  apply congrArg (selectionSize target.elements)
  funext a
  apply propext
  have exterior := marked_tower_child_exit_iff (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) loopless (markedTowerAncestorCanonicalChild state d ancestor positive) a.val a.property
  have physical : (∃ b,¬ (markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) b=(markedTowerAncestorCanonicalChild state d ancestor positive)) ∧ (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)).relation a.val b) ↔
      ∃ b,¬ towerAncestorReturnChild state d ancestor b ∧ (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)).relation a.val b := by
    constructor
    · rintro ⟨b,outside,edge⟩
      exact ⟨b,fun member => outside ((marked_tower_ancestor_ENTIRE_canonical_child_fiber state d ancestor positive b).mp member),edge⟩
    · rintro ⟨b,outside,edge⟩
      exact ⟨b,fun member => outside ((marked_tower_ancestor_ENTIRE_canonical_child_fiber state d ancestor positive b).mpr member),edge⟩
  have edge := marked_tower_original_node_ENTIRE_above_exit_fresh_edge state (markedTowerOriginalAncestorNode state d ancestor positive) loopless a.val
  apply Iff.trans (and_congr (exterior.trans physical) (not_congr edge))
  cases a with
  | mk v member =>
    cases v with
    | none => exact False.elim ((marked_tower_ancestor_ENTIRE_canonical_child_fiber state d ancestor positive none).mpr member)
    | some b => exact Iff.rfl
end AncestorExitListingPopulations

section RootAncestorExitPopulations
universe u
variable (state : MarkedStrongState.{u}) (ancestor : TowerPhysicalAncestorFrame state 1)
noncomputable def markedTowerRootAncestorChildLabels :
    LabelIso {a // ancestor.region 1 a}
      (SelfcoreTowerCell (markedLevelLabel state) (markedLevelLabel state (ancestor.representative 0))) where
  forward a := ⟨a.val,(Iff.of_eq (congrFun (marked_tower_sibling_original_frame_FIRST_cell state ancestor (by omega)) a.val)).mp a.property⟩
  backward a := ⟨a.val,(Iff.of_eq (congrFun (marked_tower_sibling_original_frame_FIRST_cell state ancestor (by omega)) a.val)).mpr a.property⟩
  left_inverse a := Subtype.ext rfl
  right_inverse a := Subtype.ext rfl

 theorem marked_tower_ENTIRE_root_free_exit_zero (loopless : Loopless state.relation) (q : MarkedLevelVertex state) :
    markedTowerPhysicalFreeExitCount state loopless q none=0 := by
  simp [markedTowerPhysicalFreeExitCount,MarkedTowerAboveExit,selectionSize]

 theorem marked_tower_root_ancestor_ENTIRE_mandatory_exit_histogram (loopless : Loopless state.relation) :
    markedTowerPhysicalMandatoryExitCount state loopless (markedLevelLabel state (ancestor.representative 0)) none =
      towerAncestorHistogram state 0 ancestor ⟨0,by omega⟩ := by
  let labels := markedTowerRootAncestorChildLabels state ancestor
  let target := subtypeListing state.vertices (fun a => markedLevelLabel state a=markedLevelLabel state (ancestor.representative 0))
  have count := retained_selection_size_relabel (towerAncestorPhysicalChildren state 0 ancestor) target labels
    (fun a => towerPhysicalMinimumExit state ancestor a.val=some ⟨0,by omega⟩)
  change selectionSize target.elements _=selectionSize (towerAncestorPhysicalChildren state 0 ancestor).elements _
  rw [count]
  apply congrArg (selectionSize target.elements)
  funext a
  apply propext
  change ((∃ r,(markedTowerLevelData state loopless).outgoing a.val r) ∧ ¬ MarkedTowerAboveExit state loopless none a.val) ↔
    towerPhysicalMinimumExit state ancestor a.val=some ⟨0,by omega⟩
  rw [tower_physical_minimum_settled state 0 ancestor a.val,ancestor.initial]
  have first := marked_tower_sibling_original_frame_FIRST_cell state ancestor (by omega)
  rw [first]
  simp only [not_true_eq_false,false_and,exists_false,not_false_eq_true,and_true]
  have noAbove : ¬ MarkedTowerAboveExit state loopless none a.val := by rintro ⟨r,h,_⟩; cases h
  rw [and_iff_left noAbove]
  exact marked_tower_child_exit_iff state loopless _ a.val a.property
end RootAncestorExitPopulations

section WholeRecursivePhysicalPopulationCount
universe u
 theorem marked_tower_recursive_return_ENTIRE_valid_core_physical_population_count
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state)) :
    (finiteCardinality ⟨subtypeListing (markedTowerRecursiveReturnGraphsListing state loopless ret)
      (fun graph => (markedTowerRecursiveReturnState state loopless ret graph).AllMarksValid ∧
        CoreSelfcoreShape (markedTowerRecursiveReturnState state loopless ret graph))⟩ : Int) =
    if state.AllMarksValid ∧ CoreSelfcoreShape state then
      ((markedLevelVertices state).elements.map (fun q => standaloneSelfcoreLift
        (levelActualNonReturnDegree (markedLevelVertices state) (markedLevelRelation state) ret q)
        (markedTowerPhysicalFreeExitCount state loopless q ret)
        (markedTowerPhysicalMandatoryExitCount state loopless q ret))).prod
    else 0 := by
  rw [marked_tower_recursive_return_ENTIRE_valid_core_lift_product]
  apply congrArg (fun value : Int => if state.AllMarksValid ∧ CoreSelfcoreShape state then value else 0)
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  rw [marked_tower_ENTIRE_free_exit_count,marked_tower_ENTIRE_mandatory_exit_count]
end WholeRecursivePhysicalPopulationCount

section ExactOriginalHistogramLiftFactors
universe u
 theorem marked_tower_ancestor_ENTIRE_actual_exit_listing_histogram_lift
    (state : MarkedStrongState.{u}) (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
    (loopless : Loopless (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)).relation) (degree : Nat) :
    standaloneSelfcoreLift degree
      (subtypeListing (markedTowerExitSources (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) loopless (markedTowerAncestorCanonicalChild state d ancestor positive))
        (fun a => MarkedTowerAboveExit (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) loopless (some (markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) none)) a.val)).elements.length
      (subtypeListing (markedTowerExitSources (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) loopless (markedTowerAncestorCanonicalChild state d ancestor positive))
        (fun a => ¬ MarkedTowerAboveExit (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) loopless (some (markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) none)) a.val)).elements.length =
    standaloneSelfcoreLift degree
      ((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum
      (towerAncestorHistogram state d ancestor ⟨d,by omega⟩) := by
  rw [marked_tower_ENTIRE_free_exit_count,marked_tower_ENTIRE_mandatory_exit_count,
    marked_tower_ancestor_ENTIRE_free_exit_histogram state d ancestor positive loopless,
    marked_tower_ancestor_ENTIRE_mandatory_exit_histogram state d ancestor positive loopless]

 theorem marked_tower_root_ancestor_ENTIRE_actual_exit_listing_histogram_lift
    (state : MarkedStrongState.{u}) (ancestor : TowerPhysicalAncestorFrame state 1)
    (loopless : Loopless state.relation) (degree : Nat) :
    standaloneSelfcoreLift degree
      (subtypeListing (markedTowerExitSources state loopless (markedLevelLabel state (ancestor.representative 0)))
        (fun a => MarkedTowerAboveExit state loopless none a.val)).elements.length
      (subtypeListing (markedTowerExitSources state loopless (markedLevelLabel state (ancestor.representative 0)))
        (fun a => ¬ MarkedTowerAboveExit state loopless none a.val)).elements.length =
    standaloneSelfcoreLift degree 0 (towerAncestorHistogram state 0 ancestor ⟨0,by omega⟩) := by
  rw [marked_tower_ENTIRE_free_exit_count,marked_tower_ENTIRE_mandatory_exit_count,
    marked_tower_ENTIRE_root_free_exit_zero,
    marked_tower_root_ancestor_ENTIRE_mandatory_exit_histogram state ancestor loopless]
end ExactOriginalHistogramLiftFactors



/-! Entire fixed-header physical level label allocations, entry choices and native colors. -/
section WholePhysicalLabelAllocations
universe u
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)

noncomputable def markedTowerPhysicalLabelPool (color : Bool) :
    FiniteListing {a : C // a≠frame.entry frame.root ∧ decide (marks a)=color} :=
  subtypeListing vertices _

abbrev MarkedTowerPhysicalOwnerAssignments :=
  ∀ color : Bool, ColorPopulationAssignment (markedTowerPhysicalLabelPool vertices frame marks color)
    (fun a => frame.owner a.val)

noncomputable def markedTowerPhysicalOwnerAssignmentsListing :
    FiniteListing (MarkedTowerPhysicalOwnerAssignments vertices frame marks) :=
  generalPiListing boolListing (fun color => colorPopulationAssignmentListing
    (markedTowerPhysicalLabelPool vertices frame marks color) frame.vertices (fun a => frame.owner a.val))

noncomputable def markedTowerPhysicalAssignedOwner
    (assigned : MarkedTowerPhysicalOwnerAssignments vertices frame marks) (a : C) : frame.quotient :=
  if same : a=frame.entry frame.root then frame.root
  else (assigned (decide (marks a))).val ⟨a,same,rfl⟩

theorem marked_tower_physical_assigned_owner_ENTIRE_pool
    (assigned : MarkedTowerPhysicalOwnerAssignments vertices frame marks) (color : Bool)
    (a : {a : C // a≠frame.entry frame.root ∧ decide (marks a)=color}) :
    markedTowerPhysicalAssignedOwner vertices frame marks assigned a.val = (assigned color).val a := by
  obtain ⟨a,different,tag⟩ := a
  cases tag
  simp only [markedTowerPhysicalAssignedOwner,dif_neg different]

structure MarkedTowerPhysicalLabelAllocation where
  owner : C → frame.quotient
  entry : frame.quotient → C
  headerOwner : owner (frame.entry frame.root)=frame.root
  headerEntry : entry frame.root=frame.entry frame.root
  entryIn : ∀ q,owner (entry q)=q
  entryColor : ∀ q,q≠frame.root → decide (marks (entry q))=decide (marks (frame.entry q))
  populations : ∀ color q,
    (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color) (fun a => frame.owner a.val) q).elements.length =
    (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color) (fun a => owner a.val) q).elements.length

abbrev MarkedTowerPhysicalLabelChoices := Sigma (fun assigned : MarkedTowerPhysicalOwnerAssignments vertices frame marks =>
  ∀ q : {q : frame.quotient // q≠frame.root},
    TagFiber (assigned (decide (marks (frame.entry q.val)))).val q.val)

noncomputable def markedTowerPhysicalLabelChoicesListing :
    FiniteListing (MarkedTowerPhysicalLabelChoices vertices frame marks) :=
  sigmaListing (markedTowerPhysicalOwnerAssignmentsListing vertices frame marks) (fun assigned =>
    generalPiListing (subtypeListing frame.vertices (fun q => q≠frame.root)) (fun q =>
      tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks (decide (marks (frame.entry q.val))))
        (assigned (decide (marks (frame.entry q.val)))).val q.val))

noncomputable def markedTowerPhysicalLabelsToChoices
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) :
    MarkedTowerPhysicalLabelChoices vertices frame marks := by
  let assigned : MarkedTowerPhysicalOwnerAssignments vertices frame marks :=
    fun color => ⟨fun a => allocation.owner a.val,allocation.populations color⟩
  refine ⟨assigned,fun q => ⟨⟨allocation.entry q.val,?_,allocation.entryColor q.val q.property⟩,allocation.entryIn q.val⟩⟩
  intro same
  exact q.property ((allocation.entryIn q.val).symm.trans ((congrArg allocation.owner same).trans allocation.headerOwner))

noncomputable def markedTowerPhysicalChoicesToLabels
    (choices : MarkedTowerPhysicalLabelChoices vertices frame marks) :
    MarkedTowerPhysicalLabelAllocation vertices frame marks where
  owner := markedTowerPhysicalAssignedOwner vertices frame marks choices.fst
  entry q := if proper : q≠frame.root then (choices.snd ⟨q,proper⟩).val.val else frame.entry frame.root
  headerOwner := by simp [markedTowerPhysicalAssignedOwner]
  headerEntry := by simp
  entryIn q := by
    by_cases proper : q≠frame.root
    · simp only [dif_pos proper]
      exact (marked_tower_physical_assigned_owner_ENTIRE_pool vertices frame marks choices.fst _ (choices.snd ⟨q,proper⟩).val).trans (choices.snd ⟨q,proper⟩).property
    · have same : q=frame.root := Classical.not_not.mp proper
      subst q
      simp [markedTowerPhysicalAssignedOwner]
  entryColor q proper := by
    simp only [dif_pos proper]
    exact (choices.snd ⟨q,proper⟩).val.property.2
  populations color q := by
    have same : (fun a : {a : C // a≠frame.entry frame.root ∧ decide (marks a)=color} =>
        markedTowerPhysicalAssignedOwner vertices frame marks choices.fst a.val) = (choices.fst color).val :=
      funext (marked_tower_physical_assigned_owner_ENTIRE_pool vertices frame marks choices.fst color)
    rw [same]
    exact (choices.fst color).property q

theorem marked_tower_physical_label_allocation_ENTIRE_ext
    (first second : MarkedTowerPhysicalLabelAllocation vertices frame marks)
    (owners : first.owner=second.owner) (entries : first.entry=second.entry) : first=second := by
  cases first
  cases second
  cases owners
  cases entries
  rfl

theorem marked_tower_physical_labels_choices_ENTIRE_left_inverse
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) :
    markedTowerPhysicalChoicesToLabels vertices frame marks (markedTowerPhysicalLabelsToChoices vertices frame marks allocation)=allocation := by
  apply marked_tower_physical_label_allocation_ENTIRE_ext
  · funext a
    change (if same : a=frame.entry frame.root then frame.root else allocation.owner a)=allocation.owner a
    by_cases same : a=frame.entry frame.root
    · rw [dif_pos same,same,allocation.headerOwner]
    · rw [dif_neg same]
  · funext q
    change (if proper : q≠frame.root then allocation.entry q else frame.entry frame.root)=allocation.entry q
    by_cases proper : q≠frame.root
    · rw [dif_pos proper]
    · have same : q=frame.root := Classical.not_not.mp proper
      subst q
      simp [allocation.headerEntry]

theorem marked_tower_physical_label_choices_ENTIRE_ext
    (first second : MarkedTowerPhysicalLabelChoices vertices frame marks)
    (owners : first.fst=second.fst)
    (entries : ∀ q,(first.snd q).val.val=(second.snd q).val.val) : first=second := by
  obtain ⟨assigned,chosen⟩ := first
  obtain ⟨other,selected⟩ := second
  dsimp only at owners
  cases owners
  apply congrArg (Sigma.mk assigned)
  funext q
  exact Subtype.ext (Subtype.ext (entries q))

theorem marked_tower_physical_labels_choices_ENTIRE_right_inverse
    (choices : MarkedTowerPhysicalLabelChoices vertices frame marks) :
    markedTowerPhysicalLabelsToChoices vertices frame marks (markedTowerPhysicalChoicesToLabels vertices frame marks choices)=choices := by
  have owners : (markedTowerPhysicalLabelsToChoices vertices frame marks
      (markedTowerPhysicalChoicesToLabels vertices frame marks choices)).fst=choices.fst := by
    funext color
    apply Subtype.ext
    funext a
    exact marked_tower_physical_assigned_owner_ENTIRE_pool vertices frame marks choices.fst color a
  apply marked_tower_physical_label_choices_ENTIRE_ext vertices frame marks _ choices owners
  intro q
  simp only [markedTowerPhysicalLabelsToChoices,markedTowerPhysicalChoicesToLabels,dif_pos q.property]

noncomputable def markedTowerPhysicalLabelAllocationChoicesIso :
    LabelIso (MarkedTowerPhysicalLabelAllocation vertices frame marks) (MarkedTowerPhysicalLabelChoices vertices frame marks) where
  forward := markedTowerPhysicalLabelsToChoices vertices frame marks
  backward := markedTowerPhysicalChoicesToLabels vertices frame marks
  left_inverse := marked_tower_physical_labels_choices_ENTIRE_left_inverse vertices frame marks
  right_inverse := marked_tower_physical_labels_choices_ENTIRE_right_inverse vertices frame marks

noncomputable def markedTowerPhysicalLabelAllocationListing :
    FiniteListing (MarkedTowerPhysicalLabelAllocation vertices frame marks) :=
  listingViaLabels (markedTowerPhysicalLabelAllocationChoicesIso vertices frame marks)
    (markedTowerPhysicalLabelChoicesListing vertices frame marks)

theorem marked_tower_physical_ENTIRE_owner_assignment_multinomial
    : finiteCardinality ⟨markedTowerPhysicalOwnerAssignmentsListing vertices frame marks⟩ =
      (boolListing.elements.map (fun color =>
        Factorial (markedTowerPhysicalLabelPool vertices frame marks color).elements.length /
          (frame.vertices.elements.map (fun q => Factorial
            (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color)
              (fun a => frame.owner a.val) q).elements.length)).prod)).prod := by
  rw [cardinality_pi_general boolListing (fun color => ⟨colorPopulationAssignmentListing
    (markedTowerPhysicalLabelPool vertices frame marks color) frame.vertices (fun a => frame.owner a.val)⟩)]
  apply congrArg List.prod
  apply List.map_congr_left
  intro color _
  rw [cardinality_from_listing, color_population_assignment_multinomial]

theorem marked_tower_physical_ENTIRE_label_allocation_multinomial
    : finiteCardinality ⟨markedTowerPhysicalLabelAllocationListing vertices frame marks⟩ =
      (boolListing.elements.map (fun color =>
        Factorial (markedTowerPhysicalLabelPool vertices frame marks color).elements.length /
          (frame.vertices.elements.map (fun q => Factorial
            (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color)
              (fun a => frame.owner a.val) q).elements.length)).prod)).prod *
      ((subtypeListing frame.vertices (fun q => q≠frame.root)).elements.map (fun q =>
        (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks (decide (marks (frame.entry q.val))))
          (fun a => frame.owner a.val) q.val).elements.length)).prod := by
  let iso := markedTowerPhysicalLabelAllocationChoicesIso vertices frame marks
  rw [cardinality_bijection _ ⟨markedTowerPhysicalLabelChoicesListing vertices frame marks⟩
    iso.forward iso.backward iso.left_inverse iso.right_inverse]
  rw [cardinality_sigma (markedTowerPhysicalOwnerAssignmentsListing vertices frame marks)]
  have each (assigned : MarkedTowerPhysicalOwnerAssignments vertices frame marks) :
      finiteCardinality ⟨generalPiListing (subtypeListing frame.vertices (fun q => q≠frame.root))
        (fun q => tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks (decide (marks (frame.entry q.val))))
          (assigned (decide (marks (frame.entry q.val)))).val q.val)⟩ =
      ((subtypeListing frame.vertices (fun q => q≠frame.root)).elements.map (fun q =>
        (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks (decide (marks (frame.entry q.val))))
          (fun a => frame.owner a.val) q.val).elements.length)).prod := by
    rw [cardinality_pi_general (subtypeListing frame.vertices (fun q => q≠frame.root))
      (fun q => ⟨tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks (decide (marks (frame.entry q.val))))
        (assigned (decide (marks (frame.entry q.val)))).val q.val⟩)]
    apply congrArg List.prod
    apply List.map_congr_left
    intro q _
    rw [cardinality_from_listing]
    exact ((assigned _).property q.val).symm
  change ((markedTowerPhysicalOwnerAssignmentsListing vertices frame marks).elements.map
    (fun assigned => finiteCardinality ⟨generalPiListing (subtypeListing frame.vertices (fun q => q≠frame.root))
      (fun q => tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks (decide (marks (frame.entry q.val))))
        (assigned (decide (marks (frame.entry q.val)))).val q.val)⟩)).sum = _
  simp only [each]
  rw [sum_map_constant, ← cardinality_from_listing
    ⟨markedTowerPhysicalOwnerAssignmentsListing vertices frame marks⟩
    (markedTowerPhysicalOwnerAssignmentsListing vertices frame marks),
    marked_tower_physical_ENTIRE_owner_assignment_multinomial]

noncomputable def markedTowerPhysicalOriginalLabelAllocation :
    MarkedTowerPhysicalLabelAllocation vertices frame marks where
  owner := frame.owner
  entry := frame.entry
  headerOwner := frame.entryIn frame.root
  headerEntry := rfl
  entryIn := frame.entryIn
  entryColor := fun _ _ => rfl
  populations := fun _ _ => rfl

theorem marked_tower_physical_label_allocation_ENTIRE_singleton_root
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) (a : C)
    (root : allocation.owner a=frame.root) : a=frame.entry frame.root := by
  apply Classical.byContradiction
  intro different
  let color := decide (marks a)
  let pool := markedTowerPhysicalLabelPool vertices frame marks color
  let reference := tagFiberListing pool (fun v => frame.owner v.val) frame.root
  let target := tagFiberListing pool (fun v => allocation.owner v.val) frame.root
  have zero : reference.elements.length=0 := by
    have empty := cardinality_empty ⟨reference⟩ (fun v =>
      v.val.property.1 (frame.singletonRoot v.val.val v.property))
    exact (cardinality_from_listing ⟨reference⟩ reference).symm.trans empty
  have count : target.elements.length=0 := (allocation.populations color frame.root).symm.trans zero
  have positive := finite_listing_positive target (⟨⟨a,different,rfl⟩,root⟩)
  rw [count] at positive
  omega

noncomputable def markedTowerPhysicalAllocatedLevelFrame
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) : MarkedTowerPhysicalLevelFrame C where
  quotient := frame.quotient
  vertices := frame.vertices
  root := frame.root
  owner := allocation.owner
  entry := allocation.entry
  entryIn := allocation.entryIn
  outer := frame.outer
  flat := frame.flat
  singletonRoot a root := (marked_tower_physical_label_allocation_ENTIRE_singleton_root vertices frame marks allocation a root).trans allocation.headerEntry.symm

theorem marked_tower_physical_ENTIRE_allocated_frame_coordinates
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) :
    let actual := markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation
    actual.root=frame.root ∧ actual.entry actual.root=frame.entry frame.root ∧
      actual.owner=allocation.owner ∧ actual.entry=allocation.entry ∧ actual.outer.val=frame.outer.val ∧
      (∀ q,q≠frame.root → decide (marks (actual.entry q))=decide (marks (frame.entry q))) :=
  ⟨rfl,allocation.headerEntry,rfl,rfl,rfl,allocation.entryColor⟩

noncomputable def markedTowerPhysicalNonrootColoredCellLabels
    (q : frame.quotient) (proper : q≠frame.root) (color : Bool) :
    LabelIso (TagFiber (fun a : {a : C // a≠frame.entry frame.root ∧ decide (marks a)=color} => frame.owner a.val) q)
      {a : SelfcoreTowerCell frame.owner q // decide (marks a.val)=color} where
  forward a := ⟨⟨a.val.val,a.property⟩,a.val.property.2⟩
  backward a := ⟨⟨a.val.val,by
    intro same
    exact proper (a.val.property.symm.trans ((congrArg frame.owner same).trans (frame.entryIn frame.root))),a.property⟩,a.val.property⟩
  left_inverse a := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inverse a := by apply Subtype.ext; apply Subtype.ext; rfl

theorem marked_tower_physical_ENTIRE_nonroot_colored_cell_population
    (q : frame.quotient) (proper : q≠frame.root) (color : Bool) :
    (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color)
      (fun a => frame.owner a.val) q).elements.length =
    selectionSize (subtypeListing vertices (fun a => frame.owner a=q)).elements
      (fun a => decide (marks a.val)=color) := by
  rw [← selection_size_listing]
  let labels := markedTowerPhysicalNonrootColoredCellLabels frame marks q proper color
  exact bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem marked_tower_physical_ENTIRE_label_allocation_cell_factor_count
    : finiteCardinality ⟨markedTowerPhysicalLabelAllocationListing vertices frame marks⟩ =
      (boolListing.elements.map (fun color =>
        Factorial (markedTowerPhysicalLabelPool vertices frame marks color).elements.length /
          (frame.vertices.elements.map (fun q => Factorial
            (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color)
              (fun a => frame.owner a.val) q).elements.length)).prod)).prod *
      ((subtypeListing frame.vertices (fun q => q≠frame.root)).elements.map (fun q =>
        selectionSize (subtypeListing vertices (fun a => frame.owner a=q.val)).elements
          (fun a => decide (marks a.val)=decide (marks (frame.entry q.val))))).prod := by
  rw [marked_tower_physical_ENTIRE_label_allocation_multinomial]
  apply congrArg (fun entries =>
    (boolListing.elements.map (fun color =>
      Factorial (markedTowerPhysicalLabelPool vertices frame marks color).elements.length /
        (frame.vertices.elements.map (fun q => Factorial
          (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color)
            (fun a => frame.owner a.val) q).elements.length)).prod)).prod * entries)
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  exact marked_tower_physical_ENTIRE_nonroot_colored_cell_population vertices frame marks q.val q.property _

theorem marked_tower_physical_ENTIRE_original_allocation_recovery :
    let original := markedTowerPhysicalOriginalLabelAllocation vertices frame marks
    (markedTowerPhysicalChoicesToLabels vertices frame marks
      (markedTowerPhysicalLabelsToChoices vertices frame marks original)).owner=frame.owner ∧
    (markedTowerPhysicalChoicesToLabels vertices frame marks
      (markedTowerPhysicalLabelsToChoices vertices frame marks original)).entry=frame.entry := by
  dsimp only
  rw [marked_tower_physical_labels_choices_ENTIRE_left_inverse]
  exact ⟨rfl,rfl⟩

noncomputable def markedTowerPhysicalAllocatedColoredCellPoolLabels
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks)
    (q : frame.quotient) (proper : q≠frame.root) (color : Bool) :
    LabelIso (TagFiber (fun a : {a : C // a≠frame.entry frame.root ∧ decide (marks a)=color} => allocation.owner a.val) q)
      {a : SelfcoreTowerCell allocation.owner q // decide (marks a.val)=color} where
  forward a := ⟨⟨a.val.val,a.property⟩,a.val.property.2⟩
  backward a := ⟨⟨a.val.val,by
    intro same
    exact proper (a.val.property.symm.trans ((congrArg allocation.owner same).trans allocation.headerOwner)),a.property⟩,a.val.property⟩
  left_inverse a := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inverse a := by apply Subtype.ext; apply Subtype.ext; rfl

noncomputable def markedTowerPhysicalAllocationCellLabels
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks)
    (q : frame.quotient) (proper : q≠frame.root) :
    ColoredLabelIso (fun a : SelfcoreTowerCell frame.owner q => decide (marks a.val))
      (fun a : SelfcoreTowerCell allocation.owner q => decide (marks a.val)) := by
  let source := subtypeListing vertices (fun a => frame.owner a=q)
  let target := subtypeListing vertices (fun a => allocation.owner a=q)
  apply equalColorSizeLabels source target
  intro color
  let first := markedTowerPhysicalNonrootColoredCellLabels frame marks q proper color
  let second := markedTowerPhysicalAllocatedColoredCellPoolLabels vertices frame marks allocation q proper color
  have original := bijection_listing_length
    (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color) (fun a => frame.owner a.val) q)
    (tagFiberListing source (fun a => decide (marks a.val)) color)
    first.forward first.backward first.left_inverse first.right_inverse
  have changed := bijection_listing_length
    (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color) (fun a => allocation.owner a.val) q)
    (tagFiberListing target (fun a => decide (marks a.val)) color)
    second.forward second.backward second.left_inverse second.right_inverse
  exact original.symm.trans ((allocation.populations color q).trans changed)

theorem marked_tower_physical_ENTIRE_allocated_nonroot_fat_cells
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks)
    (q : frame.quotient) (proper : q≠frame.root) :
    MarkedTowerPhysicalCellFat frame q ↔
      MarkedTowerPhysicalCellFat (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) q := by
  let labels := (markedTowerPhysicalAllocationCellLabels vertices frame marks allocation q proper).val
  constructor
  · rintro ⟨a,b,ha,hb,different⟩
    refine ⟨(labels.forward ⟨a,ha⟩).val,(labels.forward ⟨b,hb⟩).val,
      (labels.forward ⟨a,ha⟩).property,(labels.forward ⟨b,hb⟩).property,?_⟩
    intro same
    have recovered := congrArg labels.backward (Subtype.ext same)
    rw [labels.left_inverse,labels.left_inverse] at recovered
    exact different (congrArg Subtype.val recovered)
  · rintro ⟨a,b,ha,hb,different⟩
    refine ⟨(labels.backward ⟨a,ha⟩).val,(labels.backward ⟨b,hb⟩).val,
      (labels.backward ⟨a,ha⟩).property,(labels.backward ⟨b,hb⟩).property,?_⟩
    intro same
    have recovered := congrArg labels.forward (Subtype.ext same)
    rw [labels.right_inverse,labels.right_inverse] at recovered
    exact different (congrArg Subtype.val recovered)

theorem marked_tower_physical_ENTIRE_allocated_nonroot_marked_cells
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks)
    (q : frame.quotient) (proper : q≠frame.root) :
    (∃ a,marks a ∧ frame.owner a=q) ↔ (∃ a,marks a ∧ allocation.owner a=q) := by
  let colored := markedTowerPhysicalAllocationCellLabels vertices frame marks allocation q proper
  constructor
  · rintro ⟨a,marked,owner⟩
    refine ⟨(colored.val.forward ⟨a,owner⟩).val,?_,(colored.val.forward ⟨a,owner⟩).property⟩
    have color := colored.property ⟨a,owner⟩
    simpa only [decide_eq_true marked,decide_eq_true_eq] using color
  · rintro ⟨a,marked,owner⟩
    refine ⟨(colored.val.backward ⟨a,owner⟩).val,?_,(colored.val.backward ⟨a,owner⟩).property⟩
    have color := colored_label_inverse_tag _ _ colored ⟨a,owner⟩
    simpa only [decide_eq_true marked,decide_eq_true_eq] using color

theorem marked_tower_physical_ENTIRE_allocated_native_slot_colors
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) (q : frame.quotient) :
    (markedTowerPhysicalSingletonSlots frame marks q ↔
      markedTowerPhysicalSingletonSlots (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks q) ∧
    (markedTowerPhysicalChildSlots frame q ↔
      markedTowerPhysicalChildSlots (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) q) := by
  by_cases proper : q≠frame.root
  · have fat := marked_tower_physical_ENTIRE_allocated_nonroot_fat_cells vertices frame marks allocation q proper
    have marked := marked_tower_physical_ENTIRE_allocated_nonroot_marked_cells vertices frame marks allocation q proper
    change (q≠frame.root ∧ _ ∧ _ ↔ q≠frame.root ∧ _ ∧ _) ∧ (q≠frame.root ∧ _ ↔ q≠frame.root ∧ _)
    exact ⟨and_congr Iff.rfl (and_congr marked (not_congr fat)),and_congr Iff.rfl fat⟩
  · simp only [markedTowerPhysicalSingletonSlots,markedTowerPhysicalChildSlots,
      markedTowerPhysicalAllocatedLevelFrame,proper,false_and,and_self]

theorem marked_tower_physical_ENTIRE_allocated_native_seed_predicate
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) :
    (fun q => q≠frame.root ∧ ((∃ a,marks a ∧ frame.owner a=q) ∨ MarkedTowerPhysicalCellFat frame q)) =
    (fun q => q≠frame.root ∧ ((∃ a,marks a ∧ allocation.owner a=q) ∨
      MarkedTowerPhysicalCellFat (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) q)) := by
  funext q
  apply propext
  by_cases proper : q≠frame.root
  · exact and_congr Iff.rfl (or_congr
      (marked_tower_physical_ENTIRE_allocated_nonroot_marked_cells vertices frame marks allocation q proper)
      (marked_tower_physical_ENTIRE_allocated_nonroot_fat_cells vertices frame marks allocation q proper))
  · simp only [proper,false_and]

theorem marked_tower_physical_ENTIRE_allocated_actual_native_level
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks)
    (ret : Option frame.quotient)
    (spec : LevelMarkedFlatSpec frame.outer.val frame.root
      (fun q => q≠frame.root ∧ ((∃ a,marks a ∧ frame.owner a=q) ∨ MarkedTowerPhysicalCellFat frame q)) ret) :
    let actual := markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation
    LevelMarkedFlatSpec actual.outer.val actual.root
      (fun q => q≠actual.root ∧ ((∃ a,marks a ∧ actual.owner a=q) ∨ MarkedTowerPhysicalCellFat actual q)) ret := by
  change LevelMarkedFlatSpec frame.outer.val frame.root
    (fun q => q≠frame.root ∧ ((∃ a,marks a ∧ allocation.owner a=q) ∨
      MarkedTowerPhysicalCellFat (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) q)) ret
  rw [← marked_tower_physical_ENTIRE_allocated_native_seed_predicate vertices frame marks allocation]
  exact spec

end WholePhysicalLabelAllocations

section WholePointedAllocationTransport
universe u v

theorem marked_tower_colored_swap_ENTIRE_tag {C : Type u} {I : Type v}
    (tag : C → I) (first second : C) (same : tag first=tag second) (a : C) :
    tag (swapLabels first second a)=tag a := by
  unfold swapLabels
  split
  · next atFirst => subst a; exact same.symm
  · split
    · next atSecond => subst a; exact same
    · rfl

noncomputable def markedTowerPointedColoredLabels {C D : Type u} {I : Type v}
    {source : C → I} {target : D → I} (colored : ColoredLabelIso source target)
    (entry : C) (point : D) (color : source entry=target point) : ColoredLabelIso source target :=
  ⟨colored.val.trans (swapLabelIso (colored.val.forward entry) point),fun a =>
    (marked_tower_colored_swap_ENTIRE_tag target _ _ ((colored.property entry).trans color) _).trans (colored.property a)⟩

theorem marked_tower_pointed_colored_labels_ENTIRE_entry {C D : Type u} {I : Type v}
    {source : C → I} {target : D → I} (colored : ColoredLabelIso source target)
    (entry : C) (point : D) (color : source entry=target point) :
    (markedTowerPointedColoredLabels colored entry point color).val.forward entry=point :=
  swap_labels_first _ point

variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks)

noncomputable def markedTowerPhysicalAllocationPointedCellLabels (q : frame.quotient) :
    ColoredLabelIso (fun a : SelfcoreTowerCell frame.owner q => decide (marks a.val))
      (fun a : SelfcoreTowerCell allocation.owner q => decide (marks a.val)) := by
  by_cases proper : q≠frame.root
  · exact markedTowerPointedColoredLabels
      (markedTowerPhysicalAllocationCellLabels vertices frame marks allocation q proper)
      (⟨frame.entry q,frame.entryIn q⟩ : SelfcoreTowerCell frame.owner q)
      (⟨allocation.entry q,allocation.entryIn q⟩ : SelfcoreTowerCell allocation.owner q)
      (allocation.entryColor q proper).symm
  · have same : q=frame.root := Classical.not_not.mp proper
    subst q
    refine ⟨{
      forward := fun _ => ⟨allocation.entry frame.root,allocation.entryIn frame.root⟩
      backward := fun _ => ⟨frame.entry frame.root,frame.entryIn frame.root⟩
      left_inverse := fun a => Subtype.ext (frame.singletonRoot a.val a.property).symm
      right_inverse := fun a => Subtype.ext (allocation.headerEntry.trans
        (marked_tower_physical_label_allocation_ENTIRE_singleton_root vertices frame marks allocation a.val a.property).symm)
      },?_⟩
    intro a
    change decide (marks (allocation.entry frame.root))=decide (marks a.val)
    rw [allocation.headerEntry,frame.singletonRoot a.val a.property]

theorem marked_tower_physical_ENTIRE_pointed_cell_entry (q : frame.quotient) :
    (markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation q).val.forward
      ⟨frame.entry q,frame.entryIn q⟩=⟨allocation.entry q,allocation.entryIn q⟩ := by
  unfold markedTowerPhysicalAllocationPointedCellLabels
  split
  · apply marked_tower_pointed_colored_labels_ENTIRE_entry
  · next absent =>
      have same : q=frame.root := Classical.not_not.mp absent
      subst q
      rfl

noncomputable def markedTowerPhysicalAllocationGlobalLabels : ColoredLabelIso frame.owner allocation.owner :=
  coloredLabelIsoAssemble frame.owner allocation.owner
    (fun q => (markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation q).val)

theorem marked_tower_physical_ENTIRE_allocation_global_entry (q : frame.quotient) :
    (markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val.forward (frame.entry q)=allocation.entry q := by
  change ((markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation (frame.owner (frame.entry q))).val.forward
    ⟨frame.entry q,rfl⟩).val=allocation.entry q
  have switch (r : frame.quotient) (a : C) (owner : frame.owner a=r) :
      ((markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation (frame.owner a)).val.forward ⟨a,rfl⟩).val =
      ((markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation r).val.forward ⟨a,owner⟩).val := by
    cases owner
    rfl
  exact (switch q (frame.entry q) (frame.entryIn q)).trans
    (congrArg Subtype.val (marked_tower_physical_ENTIRE_pointed_cell_entry vertices frame marks allocation q))

theorem marked_tower_physical_ENTIRE_allocation_global_marks (a : C) :
    marks ((markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val.forward a) ↔ marks a := by
  have color := (markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation (frame.owner a)).property ⟨a,rfl⟩
  change decide (marks ((markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val.forward a))=decide (marks a) at color
  have same := congrArg (fun b : Bool => b=true) color
  simpa only [decide_eq_true_eq] using Iff.of_eq same

noncomputable def markedTowerPhysicalAllocationFrameCoordinates :
    MarkedTowerPhysicalFrameCoordinates (markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val
      frame (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) where
  quotient := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  root := rfl
  owner a := ((markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).property a).symm
  entry q := (marked_tower_physical_ENTIRE_allocation_global_entry vertices frame marks allocation q).symm

noncomputable def markedTowerPhysicalAllocatedParentReturnIso
    (E F : C → C → Prop)
    (graph : ∀ a b,E a b ↔ F
      ((markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val.forward a)
      ((markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val.forward b))
    (q : frame.quotient) :
    GraphIso (returnRelation E (fun a => frame.owner a=q) ⟨frame.entry q,frame.entryIn q⟩)
      (returnRelation F (fun a => allocation.owner a=q) ⟨allocation.entry q,allocation.entryIn q⟩) :=
  markedTowerPhysicalMatchedParentReturnIso
    (markedTowerPhysicalAllocationFrameCoordinates vertices frame marks allocation) E F graph q


variable (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
  {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
variable (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
  MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))

noncomputable def markedTowerPhysicalAllocatedTree : MarkedTowerPhysicalTreeCode C :=
  markedTowerPhysicalTreeRelabel (.node frame sources children)
    (markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val

theorem marked_tower_physical_ENTIRE_allocated_tree_source_subsets
    (arc : SelfcoreTowerArc frame.outer.val) (a : SelfcoreTowerCell frame.owner arc.val.1) :
    (markedTowerPhysicalTreeLevelData (markedTowerPhysicalAllocatedTree vertices frame marks allocation sources children)).shots
      ((markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val.forward a.val)
      (allocation.entry arc.val.2) ↔ (sources arc).val a := by
  rw [← marked_tower_physical_ENTIRE_allocation_global_entry vertices frame marks allocation arc.val.2]
  exact (marked_tower_physical_tree_level_data_relabel_ALL_coordinates (.node frame sources children)
    (markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val).2.2.2 _ _ |>.trans
      (marked_tower_physical_tree_ALL_literal_source_subsets frame sources children arc a)

theorem marked_tower_physical_ENTIRE_allocated_tree_owner (a : C) :
    (markedTowerPhysicalTreeLevelData (markedTowerPhysicalAllocatedTree vertices frame marks allocation sources children)).owner
      ((markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val.forward a) =
    allocation.entry (allocation.owner ((markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val.forward a)) := by
  have owner := (markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).property a
  have law := (marked_tower_physical_tree_level_data_relabel_ALL_coordinates (.node frame sources children)
    (markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val).2.1 a
  change _ = (markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val.forward (frame.entry (frame.owner a)) at law
  rw [marked_tower_physical_ENTIRE_allocation_global_entry] at law
  exact law.trans (congrArg allocation.entry owner.symm)

noncomputable def markedTowerPhysicalAllocatedTreeReturnIso (q : frame.quotient) :
    GraphIso (returnRelation (markedTowerPhysicalTreeRelation (.node frame sources children))
      (fun a => frame.owner a=q) ⟨frame.entry q,frame.entryIn q⟩)
      (returnRelation (markedTowerPhysicalTreeRelation (markedTowerPhysicalAllocatedTree vertices frame marks allocation sources children))
        (fun a => allocation.owner a=q) ⟨allocation.entry q,allocation.entryIn q⟩) :=
  markedTowerPhysicalAllocatedParentReturnIso vertices frame marks allocation _ _
    (fun a b => (marked_tower_physical_tree_relabel_ENTIRE_relation (.node frame sources children)
      (markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val a b).symm) q

theorem marked_tower_physical_ENTIRE_allocated_tree_original_domain
    (pins : markedTowerPhysicalTreePins (.node frame sources children) (frame.entry frame.root) marks)
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns (.node frame sources children))
    (body : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children)) :
    markedTowerPhysicalTreePins (markedTowerPhysicalAllocatedTree vertices frame marks allocation sources children)
      (frame.entry frame.root) marks ∧
    MarkedTowerPhysicalTreeFaithfulReturns (markedTowerPhysicalAllocatedTree vertices frame marks allocation sources children) ∧
    MarkedTowerPhysicalTreeBodyAdmissible (markedTowerPhysicalAllocatedTree vertices frame marks allocation sources children) := by
  let labels := (markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val
  have fixed : labels.forward (frame.entry frame.root)=frame.entry frame.root :=
    (marked_tower_physical_ENTIRE_allocation_global_entry vertices frame marks allocation frame.root).trans allocation.headerEntry
  refine ⟨?_,marked_tower_physical_tree_relabel_ALL_faithful_returns _ faithful labels,
    marked_tower_physical_tree_relabel_ALL_body_admissibility _ body labels vertices⟩
  have transported := (marked_tower_physical_tree_relabel_ENTIRE_pins (.node frame sources children) labels
    (frame.entry frame.root) marks marks (marked_tower_physical_ENTIRE_allocation_global_marks vertices frame marks allocation)).mpr pins
  rw [fixed] at transported
  exact transported


theorem marked_tower_physical_ENTIRE_allocated_tree_source_backward (b : C) (q : frame.quotient) :
    (markedTowerPhysicalTreeLevelData (markedTowerPhysicalAllocatedTree vertices frame marks allocation sources children)).shots b (allocation.entry q) ↔
    (markedTowerPhysicalTreeLevelData (.node frame sources children)).shots
      ((markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val.backward b) (frame.entry q) := by
  let labels := (markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val
  have law := (marked_tower_physical_tree_level_data_relabel_ALL_coordinates (.node frame sources children) labels).2.2.2
    (labels.backward b) (frame.entry q)
  rw [labels.right_inverse] at law
  have entry := marked_tower_physical_ENTIRE_allocation_global_entry vertices frame marks allocation q
  change labels.forward (frame.entry q)=allocation.entry q at entry
  rw [entry] at law
  exact law

noncomputable def markedTowerPhysicalAllocatedTreeGraphIso :
    GraphIso (markedTowerPhysicalTreeRelation (.node frame sources children))
      (markedTowerPhysicalTreeRelation (markedTowerPhysicalAllocatedTree vertices frame marks allocation sources children)) :=
  markedTowerPhysicalTreeRelabelGraphIso (.node frame sources children)
    (markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val

end WholePointedAllocationTransport

section WholeQuotientNaming
universe u
variable {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C)

def MarkedTowerPhysicalQuotientNaming :=
  {owner : C → frame.quotient // owner (frame.entry frame.root)=frame.root ∧
    (∀ a b,owner a=owner b ↔ frame.owner a=frame.owner b) ∧ ∀ q,∃ a,owner a=q}

noncomputable def markedTowerPhysicalQuotientNamingLabels (naming : MarkedTowerPhysicalQuotientNaming frame) :
    RootFixingLabelIso frame.root := by
  let forward := fun q => naming.val (frame.entry q)
  let backward := fun q => frame.owner (Classical.choose (naming.property.2.2 q))
  have owner : ∀ a,forward (frame.owner a)=naming.val a := by
    intro a
    exact (naming.property.2.1 _ _).mpr (frame.entryIn (frame.owner a))
  have injective : ∀ q r,forward q=forward r → q=r := by
    intro q r same
    have eq := (naming.property.2.1 _ _).mp same
    simpa only [frame.entryIn] using eq
  let labels : LabelIso frame.quotient frame.quotient := {
    forward := forward
    backward := backward
    right_inverse := fun q => (owner _).trans (Classical.choose_spec (naming.property.2.2 q))
    left_inverse := fun q => injective _ _ ((owner _).trans (Classical.choose_spec (naming.property.2.2 (forward q)))) }
  exact ⟨labels,naming.property.1⟩

def markedTowerPhysicalQuotientLabelsNaming (labels : RootFixingLabelIso frame.root) :
    MarkedTowerPhysicalQuotientNaming frame :=
  ⟨fun a => labels.val.forward (frame.owner a),by
    refine ⟨?_,?_,?_⟩
    · change labels.val.forward (frame.owner (frame.entry frame.root))=frame.root
      rw [frame.entryIn,labels.property]
    · intro a b
      exact ⟨label_iso_injective labels.val,congrArg labels.val.forward⟩
    · intro q
      exact ⟨frame.entry (labels.val.backward q),by
        change labels.val.forward (frame.owner (frame.entry (labels.val.backward q)))=q
        rw [frame.entryIn,labels.val.right_inverse]⟩⟩

theorem marked_tower_physical_quotient_naming_ENTIRE_owner
    (naming : MarkedTowerPhysicalQuotientNaming frame) (a : C) :
    (markedTowerPhysicalQuotientNamingLabels frame naming).val.forward (frame.owner a)=naming.val a :=
  (naming.property.2.1 _ _).mpr (frame.entryIn (frame.owner a))

noncomputable def markedTowerPhysicalQuotientNamingIso :
    LabelIso (RootFixingLabelIso frame.root) (MarkedTowerPhysicalQuotientNaming frame) where
  forward := markedTowerPhysicalQuotientLabelsNaming frame
  backward := markedTowerPhysicalQuotientNamingLabels frame
  left_inverse := by
    intro labels
    apply Subtype.ext
    apply label_iso_ext
    intro q
    change labels.val.forward (frame.owner (frame.entry q))=labels.val.forward q
    rw [frame.entryIn]
  right_inverse := by
    intro naming
    apply Subtype.ext
    funext a
    exact marked_tower_physical_quotient_naming_ENTIRE_owner frame naming a

noncomputable def markedTowerPhysicalQuotientNamingListing : FiniteListing (MarkedTowerPhysicalQuotientNaming frame) where
  elements := (rootFixingLabelIsoListing frame.vertices frame.root).elements.map
    (markedTowerPhysicalQuotientNamingIso frame).forward
  nodup := nodup_map_on (rootFixingLabelIsoListing frame.vertices frame.root).nodup
    (fun _ _ _ _ same => label_iso_injective (markedTowerPhysicalQuotientNamingIso frame) same)
  complete := fun naming => List.mem_map.mpr
    ⟨(markedTowerPhysicalQuotientNamingIso frame).backward naming,
      (rootFixingLabelIsoListing frame.vertices frame.root).complete _,
      (markedTowerPhysicalQuotientNamingIso frame).right_inverse naming⟩

theorem marked_tower_physical_ENTIRE_quotient_naming_count :
    finiteCardinality ⟨markedTowerPhysicalQuotientNamingListing frame⟩ = Factorial (frame.vertices.elements.length-1) := by
  rw [cardinality_from_listing _ (markedTowerPhysicalQuotientNamingListing frame)]
  change ((rootFixingLabelIsoListing frame.vertices frame.root).elements.map _).length = _
  rw [List.length_map,root_fixing_label_iso_listing_factorial]

variable (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
  {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
variable (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
  MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))

noncomputable def markedTowerPhysicalQuotientNamedTree (naming : MarkedTowerPhysicalQuotientNaming frame) :=
  markedTowerPhysicalNodeReindex frame sources children (markedTowerPhysicalQuotientNamingLabels frame naming).val

theorem marked_tower_physical_ENTIRE_quotient_naming_actual_frame
    (naming : MarkedTowerPhysicalQuotientNaming frame) :
    (markedTowerPhysicalFrameReindex frame (markedTowerPhysicalQuotientNamingLabels frame naming).val).root=frame.root ∧
    (∀ a,(markedTowerPhysicalFrameReindex frame (markedTowerPhysicalQuotientNamingLabels frame naming).val).owner a=naming.val a) :=
  ⟨(markedTowerPhysicalQuotientNamingLabels frame naming).property,
    marked_tower_physical_quotient_naming_ENTIRE_owner frame naming⟩

theorem marked_tower_physical_ENTIRE_quotient_naming_graph_and_pins
    (naming : MarkedTowerPhysicalQuotientNaming frame) (header : C) (marks : C → Prop) :
    (∀ a b,markedTowerPhysicalTreeRelation (markedTowerPhysicalQuotientNamedTree frame sources children naming) a b ↔
      markedTowerPhysicalTreeRelation (.node frame sources children) a b) ∧
    (markedTowerPhysicalTreePins (markedTowerPhysicalQuotientNamedTree frame sources children naming) header marks ↔
      markedTowerPhysicalTreePins (.node frame sources children) header marks) :=
  ⟨marked_tower_physical_node_reindex_ENTIRE_relation frame sources children _,
    marked_tower_physical_node_reindex_ENTIRE_pins frame sources children _ header marks⟩

theorem marked_tower_physical_ENTIRE_quotient_naming_return_and_body
    (naming : MarkedTowerPhysicalQuotientNaming frame)
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns (.node frame sources children))
    (body : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children))
    (vertices : FiniteListing C) :
    MarkedTowerPhysicalTreeFaithfulReturns (markedTowerPhysicalQuotientNamedTree frame sources children naming) ∧
    MarkedTowerPhysicalTreeBodyAdmissible (markedTowerPhysicalQuotientNamedTree frame sources children naming) :=
  ⟨marked_tower_physical_node_reindex_ALL_faithful_returns frame sources children faithful _,
    marked_tower_physical_node_reindex_ALL_body_admissibility vertices frame sources children body _⟩

end WholeQuotientNaming

section WholeChildSlotNaming
universe u
variable {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C)

def MarkedTowerPhysicalChildSlotNaming :=
  {naming : MarkedTowerPhysicalQuotientNaming frame //
    ∀ q,¬ markedTowerPhysicalChildSlots frame q → naming.val (frame.entry q)=q}

def markedTowerPhysicalChildSlotRootLabels
    (labels : MarkedFixingLabelIso (fun q => ¬ markedTowerPhysicalChildSlots frame q)) :
    RootFixingLabelIso frame.root :=
  ⟨labels.val,labels.property frame.root (fun child => child.1 rfl)⟩

noncomputable def markedTowerPhysicalChildSlotNamingIso :
    LabelIso (MarkedFixingLabelIso (fun q => ¬ markedTowerPhysicalChildSlots frame q))
      (MarkedTowerPhysicalChildSlotNaming frame) where
  forward labels := ⟨markedTowerPhysicalQuotientLabelsNaming frame (markedTowerPhysicalChildSlotRootLabels frame labels),by
    intro q absent
    change labels.val.forward (frame.owner (frame.entry q))=q
    rw [frame.entryIn]
    exact labels.property q absent⟩
  backward naming := ⟨(markedTowerPhysicalQuotientNamingLabels frame naming.val).val,naming.property⟩
  left_inverse := by
    intro labels
    apply Subtype.ext
    apply label_iso_ext
    intro q
    change labels.val.forward (frame.owner (frame.entry q))=labels.val.forward q
    rw [frame.entryIn]
  right_inverse := by
    intro naming
    apply Subtype.ext
    apply Subtype.ext
    funext a
    exact marked_tower_physical_quotient_naming_ENTIRE_owner frame naming.val a

def markedTowerPhysicalChildDoubleNegLabels :
    LabelIso {q : frame.quotient // ¬ ¬ markedTowerPhysicalChildSlots frame q}
      {q : frame.quotient // markedTowerPhysicalChildSlots frame q} where
  forward q := ⟨q.val,Classical.not_not.mp q.property⟩
  backward q := ⟨q.val,fun absent => absent q.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

def markedTowerChildPermutationConjugation {A B : Type u} (base : LabelIso A B) :
    LabelIso (LabelIso A A) (LabelIso B B) where
  forward labels := base.symm.trans (labels.trans base)
  backward labels := base.trans (labels.trans base.symm)
  left_inverse := by
    intro labels
    apply label_iso_ext
    intro a
    simp only [LabelIso.trans,LabelIso.symm,base.left_inverse]
  right_inverse := by
    intro labels
    apply label_iso_ext
    intro b
    simp only [LabelIso.trans,LabelIso.symm,base.right_inverse]

noncomputable def markedTowerPhysicalChildPermutationNamingIso :
    LabelIso (MarkedTowerPhysicalChildSlotNaming frame)
      (LabelIso {q : frame.quotient // markedTowerPhysicalChildSlots frame q}
        {q : frame.quotient // markedTowerPhysicalChildSlots frame q}) :=
  (markedTowerPhysicalChildSlotNamingIso frame).symm.trans
    ((markedFixingRestrictionLabels (fun q => ¬ markedTowerPhysicalChildSlots frame q)).trans
      (markedTowerChildPermutationConjugation (markedTowerPhysicalChildDoubleNegLabels frame)))

noncomputable def markedTowerPhysicalChildSlotNamingListing : FiniteListing (MarkedTowerPhysicalChildSlotNaming frame) where
  elements := (labelIsoListing (subtypeListing frame.vertices (markedTowerPhysicalChildSlots frame))).elements.map
    (markedTowerPhysicalChildPermutationNamingIso frame).backward
  nodup := nodup_map_on (labelIsoListing (subtypeListing frame.vertices (markedTowerPhysicalChildSlots frame))).nodup
    (fun _ _ _ _ same => label_iso_injective (markedTowerPhysicalChildPermutationNamingIso frame).symm same)
  complete := fun naming => List.mem_map.mpr
    ⟨(markedTowerPhysicalChildPermutationNamingIso frame).forward naming,
      (labelIsoListing (subtypeListing frame.vertices (markedTowerPhysicalChildSlots frame))).complete _,
      (markedTowerPhysicalChildPermutationNamingIso frame).left_inverse naming⟩

theorem marked_tower_physical_ENTIRE_child_slot_naming_J_factorial :
    finiteCardinality ⟨markedTowerPhysicalChildSlotNamingListing frame⟩ =
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) := by
  rw [cardinality_from_listing _ (markedTowerPhysicalChildSlotNamingListing frame)]
  change ((labelIsoListing (subtypeListing frame.vertices (markedTowerPhysicalChildSlots frame))).elements.map _).length = _
  rw [List.length_map,label_iso_listing_factorial,subtypeListing_length]
  rfl


theorem marked_tower_physical_reindex_ENTIRE_native_slots (marks : C → Prop)
    {R : Type u} (labels : LabelIso frame.quotient R) (q : frame.quotient) :
    (markedTowerPhysicalSingletonSlots (markedTowerPhysicalFrameReindex frame labels) marks (labels.forward q) ↔
      markedTowerPhysicalSingletonSlots frame marks q) ∧
    (markedTowerPhysicalChildSlots (markedTowerPhysicalFrameReindex frame labels) (labels.forward q) ↔
      markedTowerPhysicalChildSlots frame q) := by
  have proper : labels.forward q≠labels.forward frame.root ↔ q≠frame.root :=
    ⟨fun different same => different (congrArg labels.forward same),
      fun different same => different (label_iso_injective labels same)⟩
  have fat := marked_tower_physical_reindex_fat_iff frame labels (labels.forward q)
  rw [labels.left_inverse] at fat
  have marked : (∃ a,marks a ∧ (markedTowerPhysicalFrameReindex frame labels).owner a=labels.forward q) ↔
      ∃ a,marks a ∧ frame.owner a=q := by
    constructor
    · rintro ⟨a,mark,owner⟩
      exact ⟨a,mark,label_iso_injective labels owner⟩
    · rintro ⟨a,mark,owner⟩
      exact ⟨a,mark,congrArg labels.forward owner⟩
  constructor
  · change (_ ∧ _ ∧ ¬ _) ↔ (_ ∧ _ ∧ ¬ _)
    exact and_congr proper (and_congr marked (not_congr fat.symm))
  · change (_ ∧ _) ↔ (_ ∧ _)
    exact and_congr proper fat.symm

variable (marks : C → Prop) (ret : Option frame.quotient)

noncomputable def markedTowerPhysicalChildNamedKeyLabels (naming : MarkedTowerPhysicalChildSlotNaming frame) :=
  let labels := (markedTowerPhysicalQuotientNamingLabels frame naming.val).val
  let next := markedTowerPhysicalFrameReindex frame labels
  levelMarkedGraphRelabelKeyLabels frame.vertices next.vertices labels
    (markedTowerPhysicalChildSlots frame) (markedTowerPhysicalChildSlots next)
    (fun q => (marked_tower_physical_reindex_ENTIRE_native_slots frame marks labels q).2)

noncomputable def markedTowerPhysicalChildNamedKeyFiberLabels (naming : MarkedTowerPhysicalChildSlotNaming frame)
    (key : LevelFiniteRefinedKey (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) :=
  let labels := (markedTowerPhysicalQuotientNamingLabels frame naming.val).val
  let next := markedTowerPhysicalFrameReindex frame labels
  levelMarkedFiniteKeyRelabelFiberLabels frame.vertices next.vertices labels frame.root next.root
    (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q)
    (fun q => markedTowerPhysicalSingletonSlots next marks q ∨ markedTowerPhysicalChildSlots next q)
    ret (ret.map labels.forward) rfl
    (fun q => or_congr (marked_tower_physical_reindex_ENTIRE_native_slots frame marks labels q).1
      (marked_tower_physical_reindex_ENTIRE_native_slots frame marks labels q).2) rfl
    (markedTowerPhysicalChildSlots frame) (markedTowerPhysicalChildSlots next)
    (fun q => (marked_tower_physical_reindex_ENTIRE_native_slots frame marks labels q).2) key

noncomputable def markedTowerPhysicalChildNamedKeyFiberListing (naming : MarkedTowerPhysicalChildSlotNaming frame)
    (key : LevelFiniteRefinedKey (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) :=
  let labels := (markedTowerPhysicalQuotientNamingLabels frame naming.val).val
  let next := markedTowerPhysicalFrameReindex frame labels
  levelMarkedFiniteKeyFiberListing next.vertices next.root
    (fun q => markedTowerPhysicalSingletonSlots next marks q ∨ markedTowerPhysicalChildSlots next q)
    (markedTowerPhysicalChildSlots next) (ret.map labels.forward)
    ((markedTowerPhysicalChildNamedKeyLabels frame marks naming).forward key)

theorem marked_tower_physical_ENTIRE_child_named_native_key_fiber_count
    (naming : MarkedTowerPhysicalChildSlotNaming frame)
    (key : LevelFiniteRefinedKey (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) :
    finiteCardinality ⟨markedTowerPhysicalChildNamedKeyFiberListing frame marks ret naming key⟩ =
    finiteCardinality ⟨levelMarkedFiniteKeyFiberListing frame.vertices frame.root
      (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q)
      (markedTowerPhysicalChildSlots frame) ret key⟩ := by
  let iso := markedTowerPhysicalChildNamedKeyFiberLabels frame marks ret naming key
  exact (cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse).symm


noncomputable def markedTowerPhysicalAllChildNamedKeyListing
    (key : LevelFiniteRefinedKey (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) :=
  sigmaListing (markedTowerPhysicalChildSlotNamingListing frame)
    (fun naming => markedTowerPhysicalChildNamedKeyFiberListing frame marks ret naming key)

theorem marked_tower_physical_ENTIRE_child_naming_native_coefficient_product
    (spec : LevelMarkedFlatSpec frame.outer.val frame.root
      (fun q => q≠frame.root ∧ ((∃ a,marks a ∧ frame.owner a=q) ∨ MarkedTowerPhysicalCellFat frame q)) ret)
    (key : LevelFiniteRefinedKey (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) :
    finiteCardinality ⟨markedTowerPhysicalAllChildNamedKeyListing frame marks ret key⟩ =
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) *
      levelRefinedNativeCoefficient (frame.vertices.elements.length-1)
        (selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks))
        (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) ret.isSome key := by
  rw [cardinality_sigma (markedTowerPhysicalChildSlotNamingListing frame)
    (fun naming => ⟨markedTowerPhysicalChildNamedKeyFiberListing frame marks ret naming key⟩)]
  have rows := List.map_congr_left (l := (markedTowerPhysicalChildSlotNamingListing frame).elements)
    (fun naming _ => (marked_tower_physical_ENTIRE_child_named_native_key_fiber_count frame marks ret naming key).trans
      (marked_tower_physical_ENTIRE_native_finite_key_family_count frame marks ret spec key))
  rw [rows,sum_map_constant]
  rw [← cardinality_from_listing ⟨markedTowerPhysicalChildSlotNamingListing frame⟩ (markedTowerPhysicalChildSlotNamingListing frame),
    marked_tower_physical_ENTIRE_child_slot_naming_J_factorial]

end WholeChildSlotNaming

section WholeChildFreshSignatures
universe u
variable (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
variable (q : MarkedLevelVertex state)

noncomputable def markedTowerCanonicalChildFreshSources :=
  {v : Option (SelfcoreTowerCell (markedLevelLabel state) q) //
    returnRelation state.relation (fun a => markedLevelLabel state a=q)
      ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩ v none}

noncomputable def markedTowerCanonicalChildFreshSourceLabels :
    LabelIso (markedTowerCanonicalChildFreshSources state q) (MarkedTowerExitSource state loopless q) where
  forward := by
    intro v
    rcases v with ⟨v,member⟩
    cases v with
    | none => exact False.elim member
    | some a => exact ⟨a.val,a.property,
        (marked_tower_child_exit_iff state loopless q a.val a.property).mpr member⟩
  backward a := ⟨some ⟨a.val,a.property.1⟩,
    (marked_tower_child_exit_iff state loopless q a.val a.property.1).mp a.property.2⟩
  left_inverse v := by
    apply Subtype.ext
    cases v with
    | mk v member =>
      cases v with
      | none => exact False.elim member
      | some a => rfl
  right_inverse _ := rfl

noncomputable def markedTowerCanonicalChildFreshSourceListing :
    FiniteListing (markedTowerCanonicalChildFreshSources state q) :=
  subtypeListing (optionListing (subtypeListing state.vertices (fun a => markedLevelLabel state a=q))) _

theorem marked_tower_ENTIRE_child_fresh_return_population_split
    (ret : Option (MarkedLevelVertex state)) :
    finiteCardinality ⟨markedTowerCanonicalChildFreshSourceListing state q⟩ =
      markedTowerPhysicalFreeExitCount state loopless q ret + markedTowerPhysicalMandatoryExitCount state loopless q ret := by
  have counted := bijection_listing_length (markedTowerCanonicalChildFreshSourceListing state q)
    (markedTowerExitSources state loopless q) (markedTowerCanonicalChildFreshSourceLabels state loopless q).forward
    (markedTowerCanonicalChildFreshSourceLabels state loopless q).backward
    (markedTowerCanonicalChildFreshSourceLabels state loopless q).left_inverse
    (markedTowerCanonicalChildFreshSourceLabels state loopless q).right_inverse
  rw [cardinality_from_listing _ (markedTowerCanonicalChildFreshSourceListing state q),counted]
  have split := selection_size_complement (markedTowerExitSources state loopless q).elements
    (fun a => MarkedTowerAboveExit state loopless ret a.val)
  have free := (selection_size_listing (markedTowerExitSources state loopless q)
    (fun a => MarkedTowerAboveExit state loopless ret a.val)).symm.trans
    (marked_tower_ENTIRE_free_exit_count state loopless q ret)
  have mandatory := (selection_size_listing (markedTowerExitSources state loopless q)
    (fun a => ¬ MarkedTowerAboveExit state loopless ret a.val)).symm.trans
    (marked_tower_ENTIRE_mandatory_exit_count state loopless q ret)
  rw [free,mandatory] at split
  omega


theorem marked_tower_ENTIRE_physical_free_population_native_shot
    (ret : Option (MarkedLevelVertex state)) :
    levelActualReturnShot (markedLevelRelation state) ret q=true ↔
      0<markedTowerPhysicalFreeExitCount state loopless q ret := by
  have count := (selection_size_listing (markedTowerExitSources state loopless q)
    (fun a => MarkedTowerAboveExit state loopless ret a.val)).symm.trans
      (marked_tower_ENTIRE_free_exit_count state loopless q ret)
  rw [← count]
  exact (marked_tower_above_population_shot state loopless q ret).symm

end WholeChildFreshSignatures

section WholeAncestorNativeChildSignatures
universe u
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (loopless : Loopless (OriginalTowerReturnNode.returnState state
  (markedTowerOriginalAncestorNode state d ancestor positive)).relation)

include loopless in
theorem marked_tower_ancestor_ENTIRE_native_child_signature_compatibility :
    let parent := OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)
    let child := markedTowerAncestorCanonicalChild state d ancestor positive
    let ret := some (markedLevelLabel parent none)
    let free := ((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum
    let mandatory := towerAncestorHistogram state d ancestor ⟨d,by omega⟩
    finiteCardinality ⟨markedTowerCanonicalChildFreshSourceListing parent child⟩ = free+mandatory ∧
    (levelActualReturnShot (markedLevelRelation parent) ret child=true ↔ 0<free) ∧
    (markedTowerTargetSlots parent child ret).elements.length =
      levelActualNonReturnDegree (markedLevelVertices parent) (markedLevelRelation parent) ret child := by
  dsimp only
  refine ⟨?_,?_,marked_tower_target_slot_count _ _ _⟩
  · rw [marked_tower_ENTIRE_child_fresh_return_population_split _ loopless _
      (some (markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) none)),
      marked_tower_ancestor_ENTIRE_free_exit_histogram state d ancestor positive loopless,
      marked_tower_ancestor_ENTIRE_mandatory_exit_histogram state d ancestor positive loopless]
  · rw [marked_tower_ENTIRE_physical_free_population_native_shot _ loopless,
      marked_tower_ancestor_ENTIRE_free_exit_histogram state d ancestor positive loopless]

end WholeAncestorNativeChildSignatures

section WholeRootNativeChildSignatures
universe u
variable (state : MarkedStrongState.{u}) (ancestor : TowerPhysicalAncestorFrame state 1)
variable (loopless : Loopless state.relation)

include loopless in
theorem marked_tower_root_ancestor_ENTIRE_native_child_signature_compatibility :
    let child := markedLevelLabel state (ancestor.representative 0)
    finiteCardinality ⟨markedTowerCanonicalChildFreshSourceListing state child⟩ =
      towerAncestorHistogram state 0 ancestor ⟨0,by omega⟩ ∧
    levelActualReturnShot (markedLevelRelation state) none child=false ∧
    (markedTowerTargetSlots state child none).elements.length =
      levelActualNonReturnDegree (markedLevelVertices state) (markedLevelRelation state) none child := by
  dsimp only
  refine ⟨?_,?_,marked_tower_target_slot_count _ _ _⟩
  · rw [marked_tower_ENTIRE_child_fresh_return_population_split _ loopless _ none,
      marked_tower_ENTIRE_root_free_exit_zero,
      marked_tower_root_ancestor_ENTIRE_mandatory_exit_histogram state ancestor loopless,Nat.zero_add]
  · simp [levelActualReturnShot]

end WholeRootNativeChildSignatures



section IndependentWholeVaryingChildCoverage
universe u v
open Classical

/-- Literal independent source columns, with the ancestor return column fixed
by `above` and their complete union fixed by the child's actual return graph. -/
def markedTowerIndependentChildSources {C : Type u} {R : Type v} {root : C}
    (child : SelfcoreTowerReturnGraph C root) (above : C → Prop) :=
  {sources : C → R → Prop // (∀ r, ∃ a, sources a r) ∧
    ∀ a, (above a ∨ ∃ r, sources a r) ↔ child.graph.val (some a) none}

noncomputable def markedTowerIndependentChildCoverageLabels {C : Type u} {R : Type v} {root : C}
    (child : SelfcoreTowerReturnGraph C root) (above : C → Prop)
    (supported : ∀ a, above a → child.graph.val (some a) none) :
    LabelIso (markedTowerIndependentChildSources (R := R) child above)
      (ExitLiftEdges R {a : C // child.graph.val (some a) none} (fun a => ¬ above a.val)) where
  forward sources := ⟨fun a r => sources.val a.val r,
    (by
      intro r
      obtain ⟨a,edge⟩ := sources.property.1 r
      exact ⟨⟨a,(sources.property.2 a).mp (Or.inr ⟨r,edge⟩)⟩,edge⟩),
    (by
      intro a settled
      rcases (sources.property.2 a.val).mpr a.property with free | outgoing
      · exact False.elim (settled free)
      · exact outgoing)⟩
  backward edges := ⟨fun a r => ∃ shot : child.graph.val (some a) none, edges.val ⟨a,shot⟩ r,
    (by
      intro r
      obtain ⟨a,edge⟩ := edges.property.1 r
      exact ⟨a.val,a.property,edge⟩),
    (by
      intro a
      constructor
      · rintro (free | ⟨r,shot,edge⟩)
        · exact supported a free
        · exact shot
      · intro shot
        by_cases free : above a
        · exact Or.inl free
        · obtain ⟨r,edge⟩ := edges.property.2 ⟨a,shot⟩ free
          exact Or.inr ⟨r,shot,edge⟩)⟩
  left_inverse sources := by
    apply Subtype.ext
    funext a r
    apply propext
    constructor
    · rintro ⟨shot,edge⟩; exact edge
    · intro edge
      exact ⟨(sources.property.2 a).mp (Or.inr ⟨r,edge⟩),edge⟩
  right_inverse edges := by
    apply Subtype.ext
    funext a r
    apply propext
    constructor
    · rintro ⟨shot,edge⟩; exact edge
    · intro edge; exact ⟨a.property,edge⟩

noncomputable def markedTowerIndependentChildSourcesListing {C : Type u} {R : Type v} {root : C}
    (vertices : FiniteListing C) (rows : FiniteListing R)
    (child : SelfcoreTowerReturnGraph C root) (above : C → Prop)
    (supported : ∀ a, above a → child.graph.val (some a) none) :
    FiniteListing (markedTowerIndependentChildSources (R := R) child above) := by
  let labels := markedTowerIndependentChildCoverageLabels (R := R) child above supported
  let edges := exitLiftEdgesListing rows (subtypeListing vertices (fun a => child.graph.val (some a) none))
    (fun a => ¬ above a.val)
  exact listingFromCover (edges.elements.map labels.backward) (fun sources =>
    List.mem_map.mpr ⟨labels.forward sources,edges.complete _,labels.left_inverse sources⟩)

theorem marked_tower_independent_ENTIRE_child_source_scalar_count {C : Type u} {R : Type v} {root : C}
    (vertices : FiniteListing C) (rows : FiniteListing R)
    (child : SelfcoreTowerReturnGraph C root) (above : C → Prop)
    (supported : ∀ a, above a → child.graph.val (some a) none) :
    (finiteCardinality ⟨markedTowerIndependentChildSourcesListing vertices rows child above supported⟩ : Int) =
      standaloneSelfcoreLift rows.elements.length
        (subtypeListing (subtypeListing vertices (fun a => child.graph.val (some a) none)) (fun a => above a.val)).elements.length
        (subtypeListing (subtypeListing vertices (fun a => child.graph.val (some a) none)) (fun a => ¬ above a.val)).elements.length := by
  let labels := markedTowerIndependentChildCoverageLabels (R := R) child above supported
  have count := cardinality_bijection ⟨markedTowerIndependentChildSourcesListing vertices rows child above supported⟩
    ⟨exitLiftEdgesListing rows (subtypeListing vertices (fun a => child.graph.val (some a) none)) (fun a => ¬ above a.val)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [count]
  exact tower_exit_placement_scalar_formula rows (subtypeListing vertices (fun a => child.graph.val (some a) none)) (fun a => above a.val)

noncomputable def markedTowerIndependentVaryingChildSourceListing {C : Type u} {R : Type v} {root : C}
    (vertices : FiniteListing C) (rows : FiniteListing R)
    (children : FiniteListing (SelfcoreTowerReturnGraph C root))
    (above : SelfcoreTowerReturnGraph C root → C → Prop)
    (supported : ∀ child a, above child a → child.graph.val (some a) none) :
    FiniteListing (Σ child, markedTowerIndependentChildSources (R := R) child (above child)) :=
  sigmaListing children (fun child => markedTowerIndependentChildSourcesListing vertices rows child (above child) (supported child))

theorem marked_tower_independent_ENTIRE_varying_child_source_sum {C : Type u} {R : Type v} {root : C}
    (vertices : FiniteListing C) (rows : FiniteListing R)
    (children : FiniteListing (SelfcoreTowerReturnGraph C root))
    (above : SelfcoreTowerReturnGraph C root → C → Prop)
    (supported : ∀ child a, above child a → child.graph.val (some a) none) :
    (finiteCardinality ⟨markedTowerIndependentVaryingChildSourceListing vertices rows children above supported⟩ : Int) =
      (children.elements.map (fun child => standaloneSelfcoreLift rows.elements.length
        (subtypeListing (subtypeListing vertices (fun a => child.graph.val (some a) none)) (fun a => above child a.val)).elements.length
        (subtypeListing (subtypeListing vertices (fun a => child.graph.val (some a) none)) (fun a => ¬ above child a.val)).elements.length)).sum := by
  have count := cardinality_sigma children
    (fun child => ⟨markedTowerIndependentChildSourcesListing vertices rows child (above child) (supported child)⟩)
    ⟨markedTowerIndependentVaryingChildSourceListing vertices rows children above supported⟩
  rw [count, ← sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro child _
  exact marked_tower_independent_ENTIRE_child_source_scalar_count vertices rows child (above child) (supported child)

noncomputable def markedTowerIndependentOrderedChildSourceListing {K : Type u}
    (slots : FiniteListing K) (C : K → Type u) (R : K → Type v)
    (root : ∀ k, C k) (vertices : ∀ k, FiniteListing (C k)) (rows : ∀ k, FiniteListing (R k))
    (children : ∀ k, FiniteListing (SelfcoreTowerReturnGraph (C k) (root k)))
    (above : ∀ k, SelfcoreTowerReturnGraph (C k) (root k) → C k → Prop)
    (supported : ∀ k child a, above k child a → child.graph.val (some a) none) :
    FiniteListing (∀ k, Σ child, markedTowerIndependentChildSources (R := R k) child (above k child)) :=
  generalPiListing slots (fun k => markedTowerIndependentVaryingChildSourceListing
    (vertices k) (rows k) (children k) (above k) (supported k))

/-- ALL independent ordered siblings, including empty incidence fibers, count
by the product of the genuine varying-child sums, with no fixed child graph. -/
theorem marked_tower_independent_ENTIRE_ordered_varying_children_count {K : Type u}
    (slots : FiniteListing K) (C : K → Type u) (R : K → Type v)
    (root : ∀ k, C k) (vertices : ∀ k, FiniteListing (C k)) (rows : ∀ k, FiniteListing (R k))
    (children : ∀ k, FiniteListing (SelfcoreTowerReturnGraph (C k) (root k)))
    (above : ∀ k, SelfcoreTowerReturnGraph (C k) (root k) → C k → Prop)
    (supported : ∀ k child a, above k child a → child.graph.val (some a) none) :
    (finiteCardinality ⟨markedTowerIndependentOrderedChildSourceListing slots C R root vertices rows children above supported⟩ : Int) =
    (slots.elements.map (fun k => ( (children k).elements.map (fun child =>
      standaloneSelfcoreLift (rows k).elements.length
        (subtypeListing (subtypeListing (vertices k) (fun a => child.graph.val (some a) none)) (fun a => above k child a.val)).elements.length
        (subtypeListing (subtypeListing (vertices k) (fun a => child.graph.val (some a) none)) (fun a => ¬ above k child a.val)).elements.length)).sum)).prod := by
  have count := cardinality_pi_general slots
    (fun k => ⟨markedTowerIndependentVaryingChildSourceListing (vertices k) (rows k) (children k) (above k) (supported k)⟩)
    ⟨markedTowerIndependentOrderedChildSourceListing slots C R root vertices rows children above supported⟩
  rw [count, ← product_map_nat_cast]
  apply congrArg List.prod
  apply List.map_congr_left
  intro k _
  exact marked_tower_independent_ENTIRE_varying_child_source_sum
    (vertices k) (rows k) (children k) (above k) (supported k)


noncomputable def markedTowerIndependentPhysicalNonReturnTargets {C : Type u}
    (frame : MarkedTowerPhysicalLevelFrame C) (ret : Option frame.quotient) (q : frame.quotient) :=
  subtypeListing frame.vertices (fun r => frame.outer.val q r ∧ ret ≠ some r)

theorem marked_tower_independent_ENTIRE_physical_child_native_lift {C : Type u}
    (frame : MarkedTowerPhysicalLevelFrame C) (ret : Option frame.quotient) (q : frame.quotient)
    (vertices : FiniteListing C)
    (child : SelfcoreTowerReturnGraph (SelfcoreTowerCell frame.owner q) ⟨frame.entry q,frame.entryIn q⟩)
    (above : SelfcoreTowerCell frame.owner q → Prop)
    (supported : ∀ a, above a → child.graph.val (some a) none) :
    let cells := subtypeListing vertices (fun a => frame.owner a=q)
    let rows := markedTowerIndependentPhysicalNonReturnTargets frame ret q
    (finiteCardinality ⟨markedTowerIndependentChildSourcesListing cells rows child above supported⟩ : Int) =
      standaloneSelfcoreLift (levelActualNonReturnDegree frame.vertices frame.outer.val ret q)
        (subtypeListing (subtypeListing cells (fun a => child.graph.val (some a) none)) (fun a => above a.val)).elements.length
        (subtypeListing (subtypeListing cells (fun a => child.graph.val (some a) none)) (fun a => ¬ above a.val)).elements.length := by
  have counted := marked_tower_independent_ENTIRE_child_source_scalar_count
    (subtypeListing vertices (fun a => frame.owner a=q))
    (markedTowerIndependentPhysicalNonReturnTargets frame ret q) child above supported
  have degree : (markedTowerIndependentPhysicalNonReturnTargets frame ret q).elements.length =
      levelActualNonReturnDegree frame.vertices frame.outer.val ret q := by
    rw [markedTowerIndependentPhysicalNonReturnTargets,selection_size_listing]
    unfold levelActualNonReturnDegree
    apply congrArg (selectionSize frame.vertices.elements)
    funext r
    exact propext and_comm
  rw [degree] at counted
  exact counted


end IndependentWholeVaryingChildCoverage


section OriginalWholeIndependentVaryingChildJoin
universe u
open Classical

noncomputable def markedTowerVaryingChildTargetListing (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) :=
  subtypeListing (markedLevelVertices state) (fun r => markedLevelRelation state q r)

abbrev MarkedTowerIndependentVaryingCellChoices (state : MarkedStrongState.{u}) :=
  ∀ q : MarkedLevelVertex state, Σ child : SelfcoreTowerReturnGraph
    (SelfcoreTowerCell (markedLevelLabel state) q) ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩,
    markedTowerIndependentChildSources (R := {r // markedLevelRelation state q r}) child (fun _ => False)

noncomputable def markedTowerVaryingChoicesToIndependentCells (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) : MarkedTowerIndependentVaryingCellChoices state := by
  intro q
  refine ⟨choices.val.returns q,⟨fun a r => selfcoreTowerReturnOutgoing choices.val a.val r.val,?_,?_⟩⟩
  · intro r
    let arc : SelfcoreTowerArc (markedLevelRelation state) := ⟨(q,r.val),r.property⟩
    obtain ⟨a,hit⟩ := (choices.val.sources arc).property
    exact ⟨a,arc,a.property,rfl,hit⟩
  · intro a
    simp only [false_or]
    constructor
    · rintro ⟨r,hit⟩
      exact (choices.property q a).mp ⟨r.val,hit⟩
    · intro shot
      obtain ⟨r,arc,member,target,hit⟩ := (choices.property q a).mpr shot
      have source : arc.val.1=q := member.symm.trans a.property
      have edge : markedLevelRelation state q r := by
        rw [← source,← target]
        exact arc.property
      exact ⟨⟨r,edge⟩,arc,member,target,hit⟩

noncomputable def markedTowerIndependentCellsRawChoices (state : MarkedStrongState.{u})
    (cells : MarkedTowerIndependentVaryingCellChoices state) :
    SelfcoreTowerReturnChoices (markedLevelRelation state) (markedLevelLabel state) (markedLevelEntry state)
      (fun q => (marked_level_entry_spec state q).1) where
  returns q := (cells q).fst
  sources arc := ⟨fun a => (cells arc.val.1).snd.val a ⟨arc.val.2,arc.property⟩,
    (cells arc.val.1).snd.property.1 ⟨arc.val.2,arc.property⟩⟩

end OriginalWholeIndependentVaryingChildJoin
end ReducibleFlow.Formal
