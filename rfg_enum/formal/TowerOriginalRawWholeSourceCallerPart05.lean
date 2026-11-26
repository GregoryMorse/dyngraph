module
public import TowerOriginalIndependentPhysicalGraft
import all Init.Data.Int.Bitwise.Basic
import all Init.Data.Repr
public import DoubledTrees
public import TowerOriginalRawWholeSourceCallerPart04
import all TowerOriginalRawWholeSourceCallerPart04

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

-- FR654: original complete-future conservation and full fixed-focus graph/escape census.

set_option autoImplicit false

-- FR655: actual warm-source graph census and separate tree/zero-cone LRUs with exact native provenance.

set_option autoImplicit false

-- FR656: original full-profile statistical compression and actual complete labeled shape-group source census.

set_option autoImplicit false

-- FR657: complete original statistical solve compute/zero/error paths and genuine dictionary getter cardinalities.

set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u

/-- Every fixed-child table is consumed in source order, with all zero
rows and actual current-context updates retained. -/
theorem marked_tower_stat_upper_level_loop_ENTIRE_census
    {K V : Type} (query : MarkedTowerStatUpperLayerQuery K V) (size mu chi : Nat) (present : Bool)
    (models : MarkedTowerStatUpperMemo → Prop) (cs : List (Fin (size+1)))
    (correct : ∀ c∈cs,∀ cache,models cache.memo → ∃ run,
      query size mu chi present c.val cache=.ok run ∧
        (∀ component observe,markedTowerStatTableObservation component run.1 observe=
          weightedTableObservation (markedTowerStatUpperReferenceLayer size mu chi present c.val) (markedTowerStatLevelObserve component observe)) ∧
        models run.2.memo)
    (prior : MarkedTowerStatTable MarkedTowerStatLevelKey) (cache : MarkedTowerStatUpperContext K V)
    (unique : (prior.map Prod.fst).Nodup) (valid : models cache.memo)
    (component : MarkedTowerStatResultSlot) (observe : MarkedTowerStatLevelKey → Int) :
    ∃ run,markedTowerStatUpperLevelLoop query size mu chi present cs prior cache=.ok run ∧
      (run.1.map Prod.fst).Nodup ∧ models run.2.memo ∧
      markedTowerStatTableObservation component run.1 observe=markedTowerStatTableObservation component prior observe+
        (cs.map (fun c => weightedTableObservation (markedTowerStatUpperReferenceLayer size mu chi present c.val)
          (markedTowerStatLevelObserve component observe))).sum := by
  induction cs generalizing prior cache with
  | nil => exact ⟨(prior,cache),rfl,unique,valid,by simp⟩
  | cons c rest ih =>
    obtain ⟨first,source,census,firstModels⟩ := correct c List.mem_cons_self cache valid
    obtain ⟨later,execution,distinct,laterModels,observations⟩ := ih (fun d member => correct d (List.mem_cons_of_mem c member))
      (markedTowerStatTableAccumulate 1 first.1 prior) first.2
      (marked_tower_stat_upper_accumulate_ENTIRE_unique _ _ prior unique) firstModels
    refine ⟨later,?_,distinct,laterModels,?_⟩
    · rw [markedTowerStatUpperLevelLoop,source]
      exact execution
    · rw [observations,marked_tower_stat_upper_accumulate_ENTIRE_observation,Int.one_mul,census]
      simp only [List.map_cons,List.sum_cons,Int.add_assoc]

theorem marked_tower_stat_upper_reference_ENTIRE_all_layer_sum
    (size mu chi : Nat) (present : Bool) (legal : mu+chi+bitValue present≤size)
    (observe : MarkedTowerRefinedLevelRawKey → Int) :
    ((finListing (size+1)).elements.map (fun c =>
      weightedTableObservation (markedTowerStatUpperReferenceLayer size mu chi present c.val) observe)).sum=
      weightedTableObservation (markedTowerRefinedPrunedColdValue size mu chi present) observe := by
  have recursive : ∀ bound,bound<size → ∀ m x returned,m+x+bitValue returned≤bound → ∀ key,
      weightedTableLookup (markedTowerRefinedPrunedColdValue bound m x returned) key=
        weightedTableLookup (markedTowerRefinedNumericOriginalStock bound m x returned) key := by
    intro bound smaller m x returned guard key
    exact marked_tower_refined_pruned_cold_recursive_ENTIRE_original_coefficient (bound+1) bound m x returned (Nat.lt_succ_self _) guard key
  have whole : weightedTableObservation (markedTowerRefinedPrunedColdMiss markedTowerRefinedPrunedColdValue size mu chi present) observe=
      weightedTableObservation (markedTowerRefinedPrunedColdValue size mu chi present) observe := by
    apply weighted_table_lookup_observation_ext
    intro key
    rw [marked_tower_refined_pruned_cold_miss_ENTIRE_literal]
    exact (marked_tower_refined_literal_cold_miss_ENTIRE_numeric_coefficient markedTowerRefinedPrunedColdValue size mu chi present legal recursive key).trans
      ((marked_tower_refined_pruned_cold_value_ENTIRE_dictionary size mu chi present legal).2.2 key).symm
  rw [←whole,markedTowerRefinedPrunedColdMiss,ite_eq_left legal,weighted_table_compact_observation,
    marked_tower_source_table_ENTIRE_flatMap_observation]
  rfl

inductive MarkedTowerStatNativeRequest where
  | level (key : MarkedTowerLevelRawCacheKey)
  | layer (key : MarkedTowerLevelRawCacheKey) (c : Nat)
  | mapped (signature : LevelSlotSignature)

def MarkedTowerStatNativeTable : MarkedTowerStatNativeRequest → Type
  | .level _ => MarkedTowerStatTable MarkedTowerStatLevelKey
  | .layer _ _ => MarkedTowerStatTable MarkedTowerStatLevelKey
  | .mapped _ => MarkedTowerStatTable MarkedTowerStatMappedKey

/-- A finite positive native call certificate. Every returned table is
an actual code result with recursively certified child calls; there is
NO original-graph count or grammar field in this datatype. -/
inductive MarkedTowerStatNativeCertificate (K V : Type) :
    (request : MarkedTowerStatNativeRequest) → MarkedTowerStatNativeTable request → Prop where
  | mapped (query : MarkedTowerStatUpperLevelQuery K V) (signature : LevelSlotSignature)
      (eligible : MarkedTowerStatSlotEligible signature)
      (before : MarkedTowerStatUpperContext K V)
      (run : MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V)
      (execution : query (signature.size-1) (levelSlotRecursiveMarkBudget signature)
        (levelSlotRecursiveChildBudget signature) signature.absorbed before=.ok run)
      (child : MarkedTowerStatNativeCertificate K V (.level (signature.size-1,levelSlotRecursiveMarkBudget signature,
        levelSlotRecursiveChildBudget signature,signature.absorbed)) run.1) :
      MarkedTowerStatNativeCertificate K V (.mapped signature) (markedTowerStatMappedRun signature.rootColor run.1)
  | layer (key : MarkedTowerLevelRawCacheKey) (c : Nat)
      (legal : key.2.1+key.2.2.1+bitValue key.2.2.2≤key.1 ∧ c≤key.1)
      (query : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
        (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
      (models : MarkedTowerStatUpperMemo → Prop)
      (runs : ∀ signature,0<signature.size → signature.size-1<key.1 → MarkedTowerStatSlotEligible signature →
        ∀ cache,models cache.memo → MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V)
      (calls : ∀ signature pos smaller eligible cache good,
        query signature cache=.ok (runs signature pos smaller eligible cache good))
      (children : ∀ signature pos smaller eligible cache good,
        MarkedTowerStatNativeCertificate K V (.mapped signature) (runs signature pos smaller eligible cache good).1)
      (stable : ∀ signature pos smaller eligible cache good,models (runs signature pos smaller eligible cache good).2.memo)
      (before after : MarkedTowerStatUpperContext K V) (valid : models before.memo)
      (table : MarkedTowerStatTable MarkedTowerStatLevelKey)
      (execution : markedTowerStatUpperNativeLayer query key.1 key.2.1 key.2.2.1 key.2.2.2 c before=.ok (table,after)) :
      MarkedTowerStatNativeCertificate K V (.layer key c) table
  | level (key : MarkedTowerLevelRawCacheKey)
      (legal : key.2.1+key.2.2.1+bitValue key.2.2.2≤key.1)
      (query : MarkedTowerStatUpperLayerQuery K V) (models : MarkedTowerStatUpperMemo → Prop)
      (runs : ∀ _c : Fin (key.1+1),∀ cache,models cache.memo → MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V)
      (calls : ∀ c cache good,query key.1 key.2.1 key.2.2.1 key.2.2.2 c.val cache=.ok (runs c cache good))
      (children : ∀ c cache good,MarkedTowerStatNativeCertificate K V (.layer key c.val) (runs c cache good).1)
      (stable : ∀ c cache good,models (runs c cache good).2.memo)
      (before after : MarkedTowerStatUpperContext K V) (valid : models before.memo)
      (table : MarkedTowerStatTable MarkedTowerStatLevelKey)
      (execution : markedTowerStatUpperLevelBody query key.1 key.2.1 key.2.2.1 key.2.2.2 before=.ok (table,after)) :
      MarkedTowerStatNativeCertificate K V (.level key) table
  | invalidLayer (key : MarkedTowerLevelRawCacheKey) (c : Nat)
      (invalid : ¬(key.2.1+key.2.2.1+bitValue key.2.2.2≤key.1 ∧ c≤key.1)) :
      MarkedTowerStatNativeCertificate K V (.layer key c) []
  | invalidLevel (key : MarkedTowerLevelRawCacheKey)
      (invalid : ¬key.2.1+key.2.2.1+bitValue key.2.2.2≤key.1) :
      MarkedTowerStatNativeCertificate K V (.level key) []

def MarkedTowerStatNativeCensus : (request : MarkedTowerStatNativeRequest) → MarkedTowerStatNativeTable request → Prop
  | .level key,table => (table.map Prod.fst).Nodup ∧ ∀ component observe,markedTowerStatTableObservation component table observe=
      weightedTableObservation (markedTowerRefinedPrunedColdValue key.1 key.2.1 key.2.2.1 key.2.2.2)
        (markedTowerStatLevelObserve component observe)
  | .layer key c,table => (table.map Prod.fst).Nodup ∧
      (key.2.1+key.2.2.1+bitValue key.2.2.2≤key.1 ∧ c≤key.1 → ∀ component observe,
        markedTowerStatTableObservation component table observe=
          weightedTableObservation (markedTowerStatUpperReferenceLayer key.1 key.2.1 key.2.2.1 key.2.2.2 c)
            (markedTowerStatLevelObserve component observe))
  | .mapped signature,table => (table.map Prod.fst).Nodup ∧
      (MarkedTowerStatSlotEligible signature → ∀ component observe,markedTowerStatTableObservation component table observe=
        weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature)
          (markedTowerStatMappedObserve component observe))

/-- Native execution/call evidence implies the ENTIRE census. No
count assumption is stored in any certificate or its child fields. -/
theorem marked_tower_stat_native_ENTIRE_certificate_sound
    {K V : Type} {request : MarkedTowerStatNativeRequest} {table : MarkedTowerStatNativeTable request}
    (native : MarkedTowerStatNativeCertificate K V request table) : MarkedTowerStatNativeCensus request table := by
  induction native with
  | mapped query signature eligible before run execution child ih =>
    change ((markedTowerStatMappedRun signature.rootColor run.1).map Prod.fst).Nodup ∧ _
    refine ⟨marked_tower_stat_mapped_ENTIRE_rows_unique signature.rootColor run.1 [] List.nodup_nil,?_⟩
    intro actual component observe
    exact marked_tower_stat_mapped_ENTIRE_full_profile_transport signature.rootColor run.1 _ ih.2 component observe
  | layer key c legal query models runs calls children stable before after valid table execution ih =>
    rcases key with ⟨size,mu,chi,present⟩
    let vertices := levelNumericInputListing size mu chi present
    let colors := levelNumericInputColorSpec size mu chi present
    have n := level_numeric_input_parent_size size mu chi present legal.1
    have m := level_numeric_input_mark_count size mu chi present
    have x := level_numeric_input_child_count size mu chi present
    have r := level_numeric_input_return_flag size mu chi present
    have slots : ∀ signature,0<signature.size → signature.size-1<size → MarkedTowerStatSlotEligible signature → ∀ cache,
        models cache.memo → ∃ run,query signature cache=.ok run ∧
          (∀ component observe,markedTowerStatTableObservation component run.1 observe=
            weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature)
              (markedTowerStatMappedObserve component observe)) ∧
          (run.1=[] ↔ markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature=[]) ∧ models run.2.memo := by
      intro signature positive smaller eligible cache good
      have census := (ih signature positive smaller eligible cache good).2 eligible
      have nonempty := marked_tower_stat_mapped_ENTIRE_eligible_nonempty signature eligible _ census
      exact ⟨runs signature positive smaller eligible cache good,calls signature positive smaller eligible cache good,census,
        ⟨fun empty => False.elim (nonempty.1 empty),fun empty => False.elim (nonempty.2 empty)⟩,
        stable signature positive smaller eligible cache good⟩
    have arity : c≤vertices.elements.length-1 := by rw [n];exact legal.2
    have physicalSlots : ∀ signature,0<signature.size → signature.size-1<vertices.elements.length-1 → MarkedTowerStatSlotEligible signature → ∀ cache,
        models cache.memo → ∃ run,query signature cache=.ok run ∧
          (∀ component observe,markedTowerStatTableObservation component run.1 observe=
            weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature)
              (markedTowerStatMappedObserve component observe)) ∧
          (run.1=[] ↔ markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature=[]) ∧ models run.2.memo := by
      simpa only [vertices,n] using slots
    have result := marked_tower_stat_upper_layer_ENTIRE_eligible_original_stratum_dictionary vertices colors c arity models query physicalSlots before valid
    dsimp only [vertices] at result
    rw [n,m,x,r] at result
    obtain ⟨tmp,run,numerator,remainders,source,state,unique,good,census⟩ := result
    have literal : markedTowerStatUpperLayer query size mu chi present c before=.ok (table,after) := by
      rw [←marked_tower_stat_upper_native_layer_ENTIRE_literal_execution]
      exact execution
    have same := Except.ok.inj (source.symm.trans literal)
    rw [same] at unique census
    exact ⟨unique,fun _ => census⟩
  | level key legal query models runs calls children stable before after valid table execution ih =>
    rcases key with ⟨size,mu,chi,present⟩
    have layers : ∀ c∈(finListing (size+1)).elements,∀ cache,models cache.memo → ∃ run,
        query size mu chi present c.val cache=.ok run ∧
          (∀ component observe,markedTowerStatTableObservation component run.1 observe=
            weightedTableObservation (markedTowerStatUpperReferenceLayer size mu chi present c.val) (markedTowerStatLevelObserve component observe)) ∧ models run.2.memo := by
      intro c member cache good
      have arity : c.val≤size := by have := c.isLt;omega
      exact ⟨runs c cache good,calls c cache good,(ih c cache good).2 ⟨legal,arity⟩,stable c cache good⟩
    have literal : markedTowerStatUpperLevelLoop query size mu chi present (finListing (size+1)).elements [] before=.ok (table,after) := by
      simpa only [markedTowerStatUpperLevelBody,ite_eq_left legal] using execution
    obtain ⟨run,source,unique,good,census⟩ := marked_tower_stat_upper_level_loop_ENTIRE_census query size mu chi present models
      (finListing (size+1)).elements layers [] before List.nodup_nil valid none (fun _ => 0)
    have same := Except.ok.inj (source.symm.trans literal)
    rw [same] at unique
    refine ⟨unique,?_⟩
    intro component observe
    obtain ⟨run,source,unique,good,census⟩ := marked_tower_stat_upper_level_loop_ENTIRE_census query size mu chi present models
      (finListing (size+1)).elements layers [] before List.nodup_nil valid component observe
    have same := Except.ok.inj (source.symm.trans literal)
    rw [same] at census
    change markedTowerStatTableObservation component table observe=0+_ at census
    rw [Int.zero_add] at census
    exact census.trans (marked_tower_stat_upper_reference_ENTIRE_all_layer_sum size mu chi present legal _)
  | invalidLayer key c invalid =>
    exact ⟨List.nodup_nil,fun legal => False.elim (invalid legal)⟩
  | invalidLevel key invalid =>
    refine ⟨List.nodup_nil,?_⟩
    intro component observe
    rw [marked_tower_refined_pruned_cold_value_ENTIRE_invalid _ _ _ _ invalid]
    rfl

def MarkedTowerStatNativeMemo (K V : Type) (memo : MarkedTowerStatUpperMemo) : Prop :=
  MarkedTowerSourceMemoModels (fun key table => MarkedTowerStatNativeCertificate K V (.mapped key) table) memo.mapped ∧
    MarkedTowerSourceMemoModels (fun key table => MarkedTowerStatNativeCertificate K V (.level key) table) memo.levels ∧
    MarkedTowerSourceMemoModels (fun key table => MarkedTowerStatNativeCertificate K V (.layer key.1 key.2) table) memo.layers

noncomputable def markedTowerStatNativeCold (K V : Type) : MarkedTowerStatUpperContext K V :=
  ⟨markedTowerModesAllCold K V,⟨[],[],[]⟩⟩

theorem marked_tower_stat_native_ENTIRE_cold_model (K V : Type) :
    MarkedTowerStatNativeMemo K V (markedTowerStatNativeCold K V).memo :=
  ⟨marked_tower_source_memo_ENTIRE_empty _,marked_tower_source_memo_ENTIRE_empty _,marked_tower_source_memo_ENTIRE_empty _⟩

theorem marked_tower_stat_native_ENTIRE_store_mapped
    {K V : Type} (signature : LevelSlotSignature) (table : MarkedTowerStatTable MarkedTowerStatMappedKey)
    (cache : MarkedTowerStatUpperContext K V) (models : MarkedTowerStatNativeMemo K V cache.memo)
    (native : MarkedTowerStatNativeCertificate K V (.mapped signature) table) :
    MarkedTowerStatNativeMemo K V (markedTowerStatUpperStoreMapped signature table cache).memo :=
  ⟨marked_tower_source_memo_ENTIRE_store _ _ _ _ models.1 native,models.2⟩

theorem marked_tower_stat_native_ENTIRE_store_layer
    {K V : Type} (key : MarkedTowerLevelRawCacheKey) (c : Nat) (table : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (cache : MarkedTowerStatUpperContext K V) (models : MarkedTowerStatNativeMemo K V cache.memo)
    (native : MarkedTowerStatNativeCertificate K V (.layer key c) table) :
    MarkedTowerStatNativeMemo K V (markedTowerStatUpperStoreLayer (key,c) table cache).memo :=
  ⟨models.1,models.2.1,marked_tower_source_memo_ENTIRE_store _ _ _ _ models.2.2 native⟩

theorem marked_tower_stat_native_ENTIRE_store_level
    {K V : Type} (key : MarkedTowerLevelRawCacheKey) (table : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (cache : MarkedTowerStatUpperContext K V) (models : MarkedTowerStatNativeMemo K V cache.memo)
    (native : MarkedTowerStatNativeCertificate K V (.level key) table) :
    MarkedTowerStatNativeMemo K V (markedTowerStatUpperStoreLevel key table cache).memo :=
  ⟨models.1,marked_tower_source_memo_ENTIRE_store _ _ _ _ models.2.1 native,models.2.2⟩

theorem marked_tower_stat_native_ENTIRE_mapped_call
    {K V : Type} (query : MarkedTowerStatUpperLevelQuery K V) (bound : Nat)
    (lowerCall : ∀ size,size<bound → ∀ mu chi present,mu+chi+bitValue present≤size → ∀ cache,
      MarkedTowerStatNativeMemo K V cache.memo → ∃ run,query size mu chi present cache=.ok run ∧
        MarkedTowerStatNativeCertificate K V (.level (size,mu,chi,present)) run.1 ∧ MarkedTowerStatNativeMemo K V run.2.memo)
    (signature : LevelSlotSignature) (smaller : signature.size-1<bound) (eligible : MarkedTowerStatSlotEligible signature)
    (cache : MarkedTowerStatUpperContext K V) (models : MarkedTowerStatNativeMemo K V cache.memo) :
    ∃ run,markedTowerStatUpperMappedNatCached query signature cache=.ok run ∧
      MarkedTowerStatNativeCertificate K V (.mapped signature) run.1 ∧ MarkedTowerStatNativeMemo K V run.2.memo := by
  cases found : markedTowerSourceMemoFind signature cache.memo.mapped with
  | some table =>
    have native := marked_tower_source_memo_ENTIRE_find _ _ _ models.1 table found
    exact ⟨(table,cache),marked_tower_stat_upper_mapped_ENTIRE_hit_full_state query signature cache table found,native,models⟩
  | none =>
    obtain ⟨child,execution,native,childModels⟩ := lowerCall _ smaller _ _ _
      (marked_tower_stat_slot_ENTIRE_child_physical_budget signature eligible).1 cache models
    let table := markedTowerStatMappedRun signature.rootColor child.1
    have value : MarkedTowerStatNativeCertificate K V (.mapped signature) table :=
      .mapped query signature eligible cache child execution native
    refine ⟨(table,markedTowerStatUpperStoreMapped signature table child.2),?_,value,
      marked_tower_stat_native_ENTIRE_store_mapped signature table child.2 childModels value⟩
    rw [marked_tower_stat_upper_mapped_ENTIRE_miss_schedule query signature cache found,execution]

/-- A genuine native layer body constructs its finite certificate from
actual mapped-call evidence. Successful execution and all assertions are
derived from the original graph theorem, rather than assumed. -/
theorem marked_tower_stat_native_ENTIRE_layer_body
    {K V : Type} (size mu chi : Nat) (present : Bool) (c : Nat)
    (legal : mu+chi+bitValue present≤size ∧ c≤size)
    (query : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (models : MarkedTowerStatUpperMemo → Prop)
    (calls : ∀ signature,0<signature.size → signature.size-1<size → MarkedTowerStatSlotEligible signature →
      ∀ cache,models cache.memo → ∃ run,query signature cache=.ok run ∧
        MarkedTowerStatNativeCertificate K V (.mapped signature) run.1 ∧ models run.2.memo)
    (cache : MarkedTowerStatUpperContext K V) (valid : models cache.memo) :
    ∃ run,markedTowerStatUpperNativeLayer query size mu chi present c cache=.ok run ∧
      MarkedTowerStatNativeCertificate K V (.layer (size,mu,chi,present) c) run.1 ∧ models run.2.memo := by
  let runs : ∀ signature,0<signature.size → signature.size-1<size → MarkedTowerStatSlotEligible signature →
      ∀ current : MarkedTowerStatUpperContext K V,models current.memo → MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V :=
    fun signature positive smaller eligible current good => Classical.choose (calls signature positive smaller eligible current good)
  have evidence := fun signature positive smaller eligible current good => Classical.choose_spec (calls signature positive smaller eligible current good)
  let vertices := levelNumericInputListing size mu chi present
  let colors := levelNumericInputColorSpec size mu chi present
  have n := level_numeric_input_parent_size size mu chi present legal.1
  have m := level_numeric_input_mark_count size mu chi present
  have x := level_numeric_input_child_count size mu chi present
  have r := level_numeric_input_return_flag size mu chi present
  have slots : ∀ signature,0<signature.size → signature.size-1<vertices.elements.length-1 → MarkedTowerStatSlotEligible signature → ∀ current,
      models current.memo → ∃ run,query signature current=.ok run ∧
        (∀ component observe,markedTowerStatTableObservation component run.1 observe=
          weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature)
            (markedTowerStatMappedObserve component observe)) ∧
        (run.1=[] ↔ markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature=[]) ∧ models run.2.memo := by
    intro signature positive smaller eligible current good
    have small : signature.size-1<size := by simpa only [vertices,n] using smaller
    have data := evidence signature positive small eligible current good
    have census := (marked_tower_stat_native_ENTIRE_certificate_sound data.2.1).2 eligible
    have nonempty := marked_tower_stat_mapped_ENTIRE_eligible_nonempty signature eligible _ census
    exact ⟨runs signature positive small eligible current good,data.1,census,
      ⟨fun empty => False.elim (nonempty.1 empty),fun empty => False.elim (nonempty.2 empty)⟩,data.2.2⟩
  have arity : c≤vertices.elements.length-1 := by rw [n];exact legal.2
  have result := marked_tower_stat_upper_layer_ENTIRE_eligible_original_stratum_dictionary vertices colors c arity models query slots cache valid
  dsimp only [vertices] at result
  rw [n,m,x,r] at result
  obtain ⟨tmp,run,numerator,remainders,source,state,unique,good,census⟩ := result
  have executed : markedTowerStatUpperNativeLayer query size mu chi present c cache=.ok run := by
    rw [marked_tower_stat_upper_native_layer_ENTIRE_literal_execution]
    exact source
  have native : MarkedTowerStatNativeCertificate K V (.layer (size,mu,chi,present) c) run.1 :=
    .layer (size,mu,chi,present) c legal query models runs
      (fun signature positive smaller eligible current good => (evidence signature positive smaller eligible current good).1)
      (fun signature positive smaller eligible current good => (evidence signature positive smaller eligible current good).2.1)
      (fun signature positive smaller eligible current good => (evidence signature positive smaller eligible current good).2.2)
      cache run.2 valid run.1 executed
  exact ⟨run,executed,native,good⟩

theorem marked_tower_stat_native_ENTIRE_layer_cached_call
    {K V : Type} (query : MarkedTowerStatUpperLevelQuery K V) (size mu chi : Nat) (present : Bool) (c : Nat)
    (lowerCall : ∀ bound,bound<size → ∀ m x returned,m+x+bitValue returned≤bound → ∀ cache,
      MarkedTowerStatNativeMemo K V cache.memo → ∃ run,query bound m x returned cache=.ok run ∧
        MarkedTowerStatNativeCertificate K V (.level (bound,m,x,returned)) run.1 ∧ MarkedTowerStatNativeMemo K V run.2.memo)
    (cache : MarkedTowerStatUpperContext K V) (models : MarkedTowerStatNativeMemo K V cache.memo) :
    ∃ run,markedTowerStatUpperLayerNatCached query size mu chi present c cache=.ok run ∧
      MarkedTowerStatNativeCertificate K V (.layer (size,mu,chi,present) c) run.1 ∧ MarkedTowerStatNativeMemo K V run.2.memo := by
  cases found : markedTowerSourceMemoFind ((size,mu,chi,present),c) cache.memo.layers with
  | some table =>
    have native := marked_tower_source_memo_ENTIRE_find _ _ _ models.2.2 table found
    exact ⟨(table,cache),by simp only [markedTowerStatUpperLayerNatCached,found],native,models⟩
  | none =>
    have body : ∃ run,markedTowerStatUpperNativeLayer (markedTowerStatUpperMappedNatCached query) size mu chi present c cache=.ok run ∧
        MarkedTowerStatNativeCertificate K V (.layer (size,mu,chi,present) c) run.1 ∧ MarkedTowerStatNativeMemo K V run.2.memo := by
      by_cases legal : mu+chi+bitValue present≤size ∧ c≤size
      · apply marked_tower_stat_native_ENTIRE_layer_body size mu chi present c legal (markedTowerStatUpperMappedNatCached query)
          (MarkedTowerStatNativeMemo K V) _ cache models
        intro signature positive smaller eligible current good
        exact marked_tower_stat_native_ENTIRE_mapped_call query size lowerCall signature smaller eligible current good
      · exact ⟨([],cache),marked_tower_stat_upper_native_layer_ENTIRE_invalid_empty _ _ _ _ _ _ _ legal,
          .invalidLayer (size,mu,chi,present) c legal,models⟩
    obtain ⟨run,source,native,good⟩ := body
    refine ⟨(run.1,markedTowerStatUpperStoreLayer ((size,mu,chi,present),c) run.1 run.2),?_,native,
      marked_tower_stat_native_ENTIRE_store_layer _ _ _ run.2 good native⟩
    simp only [markedTowerStatUpperLayerNatCached,found,source]

theorem marked_tower_stat_native_ENTIRE_level_body
    {K V : Type} (query : MarkedTowerStatUpperLayerQuery K V) (size mu chi : Nat) (present : Bool)
    (legal : mu+chi+bitValue present≤size) (models : MarkedTowerStatUpperMemo → Prop)
    (calls : ∀ c : Fin (size+1),∀ cache,models cache.memo → ∃ run,query size mu chi present c.val cache=.ok run ∧
      MarkedTowerStatNativeCertificate K V (.layer (size,mu,chi,present) c.val) run.1 ∧ models run.2.memo)
    (cache : MarkedTowerStatUpperContext K V) (valid : models cache.memo) :
    ∃ run,markedTowerStatUpperLevelBody query size mu chi present cache=.ok run ∧
      MarkedTowerStatNativeCertificate K V (.level (size,mu,chi,present)) run.1 ∧ models run.2.memo := by
  let runs : ∀ _c : Fin (size+1),∀ current : MarkedTowerStatUpperContext K V,models current.memo →
      MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V :=
    fun c current good => Classical.choose (calls c current good)
  have evidence := fun c current good => Classical.choose_spec (calls c current good)
  have layers : ∀ c∈(finListing (size+1)).elements,∀ current,models current.memo → ∃ run,
      query size mu chi present c.val current=.ok run ∧
        (∀ component observe,markedTowerStatTableObservation component run.1 observe=
          weightedTableObservation (markedTowerStatUpperReferenceLayer size mu chi present c.val) (markedTowerStatLevelObserve component observe)) ∧ models run.2.memo := by
    intro c member current good
    have data := evidence c current good
    have arity : c.val≤size := by have := c.isLt;omega
    have census := (marked_tower_stat_native_ENTIRE_certificate_sound data.2.1).2 ⟨legal,arity⟩
    exact ⟨runs c current good,data.1,census,data.2.2⟩
  obtain ⟨run,source,unique,good,census⟩ := marked_tower_stat_upper_level_loop_ENTIRE_census query size mu chi present models
    (finListing (size+1)).elements layers [] cache List.nodup_nil valid none (fun _ => 0)
  have executed : markedTowerStatUpperLevelBody query size mu chi present cache=.ok run := by
    simpa only [markedTowerStatUpperLevelBody,ite_eq_left legal] using source
  have native : MarkedTowerStatNativeCertificate K V (.level (size,mu,chi,present)) run.1 :=
    .level (size,mu,chi,present) legal query models runs
      (fun c current good => (evidence c current good).1)
      (fun c current good => (evidence c current good).2.1)
      (fun c current good => (evidence c current good).2.2)
      cache run.2 valid run.1 executed
  exact ⟨run,executed,native,good⟩

theorem marked_tower_stat_native_ENTIRE_level_cached_call
    {K V : Type} (query : MarkedTowerStatUpperLevelQuery K V) (size mu chi : Nat) (present : Bool)
    (lowerCall : ∀ bound,bound<size → ∀ m x returned,m+x+bitValue returned≤bound → ∀ cache,
      MarkedTowerStatNativeMemo K V cache.memo → ∃ run,query bound m x returned cache=.ok run ∧
        MarkedTowerStatNativeCertificate K V (.level (bound,m,x,returned)) run.1 ∧ MarkedTowerStatNativeMemo K V run.2.memo)
    (cache : MarkedTowerStatUpperContext K V) (models : MarkedTowerStatNativeMemo K V cache.memo) :
    ∃ run,markedTowerStatUpperLevelNatCached query size mu chi present cache=.ok run ∧
      MarkedTowerStatNativeCertificate K V (.level (size,mu,chi,present)) run.1 ∧ MarkedTowerStatNativeMemo K V run.2.memo := by
  cases found : markedTowerSourceMemoFind (size,mu,chi,present) cache.memo.levels with
  | some table =>
    have native := marked_tower_source_memo_ENTIRE_find _ _ _ models.2.1 table found
    exact ⟨(table,cache),by simp only [markedTowerStatUpperLevelNatCached,found],native,models⟩
  | none =>
    have body : ∃ run,markedTowerStatUpperLevelBody (markedTowerStatUpperLayerNatCached query) size mu chi present cache=.ok run ∧
        MarkedTowerStatNativeCertificate K V (.level (size,mu,chi,present)) run.1 ∧ MarkedTowerStatNativeMemo K V run.2.memo := by
      by_cases legal : mu+chi+bitValue present≤size
      · apply marked_tower_stat_native_ENTIRE_level_body (markedTowerStatUpperLayerNatCached query) size mu chi present legal
          (MarkedTowerStatNativeMemo K V) _ cache models
        intro c current good
        exact marked_tower_stat_native_ENTIRE_layer_cached_call query size mu chi present c.val lowerCall current good
      · exact ⟨([],cache),by simp only [markedTowerStatUpperLevelBody,ite_eq_right legal],.invalidLevel (size,mu,chi,present) legal,models⟩
    obtain ⟨run,source,native,good⟩ := body
    refine ⟨(run.1,markedTowerStatUpperStoreLevel (size,mu,chi,present) run.1 run.2),?_,native,
      marked_tower_stat_native_ENTIRE_store_level _ _ run.2 good native⟩
    simp only [markedTowerStatUpperLevelNatCached,found,source]

/-- Internal interface adaptation only. The recursive certification theorem
below proves this adapter is applied to successful results at every reached
child call. Assertion errors are retained by the public natural caller. -/
def markedTowerStatUpperChildReturn {A : Type} :
    Except MarkedTowerStatUpperError A → Except MarkedTowerStatRawFFError A
  | .ok run => .ok run
  | .error (.inl payload) => .error payload
  | .error (.inr _) => .error (.refinement "unreachable certified statistical child assertion")

/-- The zero-depth error is unreachable under the physical-size bound.
Each positive step executes the actual level, layer and mapped decorators. -/
noncomputable def markedTowerStatNativeLevelFuel {K V : Type} : Nat → MarkedTowerStatUpperLevelQuery K V
  | 0,_,_,_,_,_ => .error (.refinement "statistical recursive LEVEL depth exhausted")
  | fuel+1,size,mu,chi,present,cache =>
    markedTowerStatUpperChildReturn (markedTowerStatUpperLevelNatCached
      (markedTowerStatNativeLevelFuel fuel) size mu chi present cache)

/-- Both the unadapted caller and its raw child interface succeed. Thus
no internal assertion/error adaptation is reached, without a lower-level
count oracle or a native-certificate assumption on new computations. -/
theorem marked_tower_stat_native_ENTIRE_fuel_source
    {K V : Type} (fuel size mu chi : Nat) (present : Bool) (enough : size≤fuel)
    (cache : MarkedTowerStatUpperContext K V) (models : MarkedTowerStatNativeMemo K V cache.memo) :
    ∃ run,markedTowerStatUpperLevelNatCached (markedTowerStatNativeLevelFuel fuel) size mu chi present cache=.ok run ∧
      markedTowerStatNativeLevelFuel (fuel+1) size mu chi present cache=.ok run ∧
      MarkedTowerStatNativeCertificate K V (.level (size,mu,chi,present)) run.1 ∧
      MarkedTowerStatNativeMemo K V run.2.memo := by
  induction fuel generalizing size mu chi present cache with
  | zero =>
    obtain ⟨run,source,native,good⟩ := marked_tower_stat_native_ENTIRE_level_cached_call
      (markedTowerStatNativeLevelFuel 0) size mu chi present
      (by intro bound smaller;omega) cache models
    refine ⟨run,source,?_,native,good⟩
    change markedTowerStatUpperChildReturn (markedTowerStatUpperLevelNatCached
      (markedTowerStatNativeLevelFuel 0) size mu chi present cache)=.ok run
    rw [source]
    rfl
  | succ fuel ih =>
    have lower : ∀ bound,bound<size → ∀ m x returned,m+x+bitValue returned≤bound → ∀ current : MarkedTowerStatUpperContext K V,
        MarkedTowerStatNativeMemo K V current.memo → ∃ run,
          markedTowerStatNativeLevelFuel (fuel+1) bound m x returned current=.ok run ∧
            MarkedTowerStatNativeCertificate K V (.level (bound,m,x,returned)) run.1 ∧
            MarkedTowerStatNativeMemo K V run.2.memo := by
      intro bound smaller m x returned _legal current good
      obtain ⟨run,unadapted,source,native,stable⟩ := ih bound m x returned (by omega) current good
      exact ⟨run,source,native,stable⟩
    obtain ⟨run,source,native,good⟩ := marked_tower_stat_native_ENTIRE_level_cached_call
      (markedTowerStatNativeLevelFuel (fuel+1)) size mu chi present lower cache models
    refine ⟨run,source,?_,native,good⟩
    change markedTowerStatUpperChildReturn (markedTowerStatUpperLevelNatCached
      (markedTowerStatNativeLevelFuel (fuel+1)) size mu chi present cache)=.ok run
    rw [source]
    rfl

/-- The natural recursive source retains the literal upper error type.
Its structural child depth is sufficient at every original physical size. -/
noncomputable def markedTowerStatNativeLevelSource {K V : Type} (size mu chi : Nat) (present : Bool)
    (cache : MarkedTowerStatUpperContext K V) :
    Except MarkedTowerStatUpperError (MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V) :=
  markedTowerStatUpperLevelNatCached (markedTowerStatNativeLevelFuel size) size mu chi present cache

theorem marked_tower_stat_native_ENTIRE_source_certificate
    {K V : Type} (size mu chi : Nat) (present : Bool)
    (cache : MarkedTowerStatUpperContext K V) (models : MarkedTowerStatNativeMemo K V cache.memo) :
    ∃ run,markedTowerStatNativeLevelSource size mu chi present cache=.ok run ∧
      MarkedTowerStatNativeCertificate K V (.level (size,mu,chi,present)) run.1 ∧
      MarkedTowerStatNativeMemo K V run.2.memo := by
  obtain ⟨run,source,raw,native,good⟩ := marked_tower_stat_native_ENTIRE_fuel_source size size mu chi present (Nat.le_refl _) cache models
  exact ⟨run,source,native,good⟩

/-- ENTIRE original physical graph census for the actual recursive
statistical dictionary, including all three moments and all natural sizes. -/
theorem marked_tower_stat_native_ENTIRE_source_original_physical_census
    {K V : Type} {W : Type u} {h : W} (vertices : FiniteListing W)
    {marks children : W → Prop} {ret : Option W} (colors : LevelSlotColorSpec h marks children ret)
    (cache : MarkedTowerStatUpperContext K V) (models : MarkedTowerStatNativeMemo K V cache.memo) :
    ∃ run,markedTowerStatNativeLevelSource (vertices.elements.length-1) (selectionSize vertices.elements marks)
        (selectionSize vertices.elements children) ret.isSome cache=.ok run ∧
      (run.1.map Prod.fst).Nodup ∧ MarkedTowerStatNativeMemo K V run.2.memo ∧
      ∀ component observe,markedTowerStatTableObservation component run.1 observe=
        ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
          (fun graph => markedTowerStatLevelObserve component observe
            (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph))).sum := by
  obtain ⟨run,source,native,good⟩ := marked_tower_stat_native_ENTIRE_source_certificate
    (vertices.elements.length-1) (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome cache models
  have census := marked_tower_stat_native_ENTIRE_certificate_sound native
  refine ⟨run,source,census.1,good,?_⟩
  intro component observe
  refine (census.2 component observe).trans ?_
  have coefficients : ∀ key,weightedTableLookup (markedTowerRefinedPrunedColdValue (vertices.elements.length-1)
      (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome) key=
      weightedTableLookup (markedTowerRefinedOriginalKeyStock (h:=h) vertices marks children ret) key := by
    intro key
    exact (marked_tower_refined_pruned_cold_value_ENTIRE_physical_graph_count vertices colors key).trans
      (marked_tower_refined_original_stock_ENTIRE_full_fiber vertices marks children ret key).symm
  rw [weighted_table_lookup_observation_ext _ _ coefficients]
  exact marked_tower_refined_original_stock_ENTIRE_observation vertices marks children ret _

theorem marked_tower_stat_native_ENTIRE_source_original_getters
    {K V : Type} {W : Type u} {h : W} (vertices : FiniteListing W)
    {marks children : W → Prop} {ret : Option W} (colors : LevelSlotColorSpec h marks children ret)
    (cache : MarkedTowerStatUpperContext K V) (models : MarkedTowerStatNativeMemo K V cache.memo) :
    ∃ run,markedTowerStatNativeLevelSource (vertices.elements.length-1) (selectionSize vertices.elements marks)
        (selectionSize vertices.elements children) ret.isSome cache=.ok run ∧
      (run.1.map Prod.fst).Nodup ∧ MarkedTowerStatNativeMemo K V run.2.memo ∧
      (∀ wanted component,markedTowerStatResultComponent component (markedTowerStatTableGet wanted run.1)=
        ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
          (fun graph => markedTowerStatLevelObserve component
            (fun key => @ite Int (key=wanted) (Classical.propDecidable _) 1 0)
            (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph))).sum) ∧
      ∀ wanted,(markedTowerStatTableGet wanted run.1).1=
        (finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret)
          (fun graph => markedTowerStatLevelCompress (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph)=wanted)⟩ : Int) := by
  obtain ⟨run,source,unique,good,census⟩ := marked_tower_stat_native_ENTIRE_source_original_physical_census vertices colors cache models
  have getters : ∀ wanted component,markedTowerStatResultComponent component (markedTowerStatTableGet wanted run.1)=
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
        (fun graph => markedTowerStatLevelObserve component (fun key => @ite Int (key=wanted) (Classical.propDecidable _) 1 0)
          (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph))).sum := by
    intro wanted component
    rw [marked_tower_stat_upper_ENTIRE_get_observation run.1 unique]
    exact census component _
  refine ⟨run,source,unique,good,getters,?_⟩
  intro wanted
  have scalar := getters wanted none
  simp only [markedTowerStatResultComponent,markedTowerStatLevelObserve,markedTowerStatProfileComponent,Int.one_mul] at scalar
  refine scalar.trans ?_
  have filtered := weighted_subtype_sum_integer (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret)
    (fun graph => markedTowerStatLevelCompress (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph)=wanted)
    (fun _ => (1 : Int))
  refine Eq.trans ?_ (filtered.symm.trans (finite_listing_ones_integer _))
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  by_cases same : markedTowerStatLevelCompress (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph)=wanted <;>
    simp only [same,ite_true,ite_false]

/-- Cold and arbitrarily mixed certified warm natural calls share the
same original graph census. Every new cache entry carries actual finite
execution provenance, rather than a desired count stored as an invariant. -/
theorem marked_tower_stat_native_ENTIRE_cold_original_getters
    (K V : Type) {W : Type u} {h : W} (vertices : FiniteListing W)
    {marks children : W → Prop} {ret : Option W} (colors : LevelSlotColorSpec h marks children ret) :
    ∃ run,markedTowerStatNativeLevelSource (vertices.elements.length-1) (selectionSize vertices.elements marks)
        (selectionSize vertices.elements children) ret.isSome (markedTowerStatNativeCold K V)=.ok run ∧
      MarkedTowerStatNativeMemo K V run.2.memo ∧
      ∀ wanted component,markedTowerStatResultComponent component (markedTowerStatTableGet wanted run.1)=
        ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
          (fun graph => markedTowerStatLevelObserve component
            (fun key => @ite Int (key=wanted) (Classical.propDecidable _) 1 0)
            (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph))).sum := by
  obtain ⟨run,source,unique,good,getters,counts⟩ := marked_tower_stat_native_ENTIRE_source_original_getters
    vertices colors (markedTowerStatNativeCold K V) (marked_tower_stat_native_ENTIRE_cold_model K V)
  exact ⟨run,source,good,getters⟩

theorem marked_tower_stat_native_ENTIRE_fuel_query
    {K V : Type} (fuel size mu chi : Nat) (present : Bool) (enough : size<fuel)
    (cache : MarkedTowerStatUpperContext K V) (models : MarkedTowerStatNativeMemo K V cache.memo) :
    ∃ run,markedTowerStatNativeLevelFuel fuel size mu chi present cache=.ok run ∧
      MarkedTowerStatNativeCertificate K V (.level (size,mu,chi,present)) run.1 ∧
      MarkedTowerStatNativeMemo K V run.2.memo := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    obtain ⟨run,unadapted,source,native,good⟩ := marked_tower_stat_native_ENTIRE_fuel_source fuel size mu chi present (by omega) cache models
    exact ⟨run,source,native,good⟩

/-- The concrete size-founded child query discharges EVERY earlier
parent soundness/call hypothesis. Numerators, current caches, original
cone strata, ALL3 getters and actual Euclidean assertions are joined. -/
theorem marked_tower_stat_native_ENTIRE_actual_parent_original_assertions
    {K V : Type} {W : Type u} {h : W} (vertices : FiniteListing W)
    {marks children : W → Prop} {ret : Option W} (colors : LevelSlotColorSpec h marks children ret)
    (c : Nat) (arity : c≤vertices.elements.length-1)
    (cache : MarkedTowerStatUpperContext K V) (models : MarkedTowerStatNativeMemo K V cache.memo) :
    ∃ tmp run,markedTowerStatUpperNativeTmp
        (markedTowerStatUpperMappedNatCached (markedTowerStatNativeLevelFuel (vertices.elements.length-1)))
        (vertices.elements.length-1) (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome c cache=.ok tmp ∧
      (∀ entry∈tmp.1,∀ component,markedTowerStatResultComponent component entry.2%(Factorial c : Int)=0) ∧
      markedTowerStatUpperNativeLayer
        (markedTowerStatUpperMappedNatCached (markedTowerStatNativeLevelFuel (vertices.elements.length-1)))
        (vertices.elements.length-1) (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome c cache=.ok run ∧
      run.2=tmp.2 ∧ (run.1.map Prod.fst).Nodup ∧ MarkedTowerStatNativeMemo K V run.2.memo ∧
      (∀ wanted component,markedTowerStatResultComponent component (markedTowerStatTableGet wanted run.1)=
        ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
          (fun graph => if levelMarkedGraphConeCount vertices graph=c then markedTowerStatLevelObserve component
            (fun key => @ite Int (key=wanted) (Classical.propDecidable _) 1 0)
              (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph) else 0)).sum) ∧
      ∀ wanted,(markedTowerStatTableGet wanted run.1).1=
        (finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret)
          (fun graph => levelMarkedGraphConeCount vertices graph=c ∧
            markedTowerStatLevelCompress (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph)=wanted)⟩ : Int) := by
  let query : MarkedTowerStatUpperLevelQuery K V := markedTowerStatNativeLevelFuel (vertices.elements.length-1)
  have lower : ∀ size,size<vertices.elements.length-1 → ∀ mu chi present,mu+chi+bitValue present≤size →
      ∀ current : MarkedTowerStatUpperContext K V,MarkedTowerStatNativeMemo K V current.memo → ∃ run,
        query size mu chi present current=.ok run ∧
          MarkedTowerStatNativeCertificate K V (.level (size,mu,chi,present)) run.1 ∧ MarkedTowerStatNativeMemo K V run.2.memo := by
    intro size smaller mu chi present _legal current good
    exact marked_tower_stat_native_ENTIRE_fuel_query _ size mu chi present smaller current good
  have slots : ∀ signature,0<signature.size → signature.size-1<vertices.elements.length-1 → MarkedTowerStatSlotEligible signature →
      ∀ current : MarkedTowerStatUpperContext K V,MarkedTowerStatNativeMemo K V current.memo → ∃ run,
        markedTowerStatUpperMappedNatCached query signature current=.ok run ∧
          (∀ component observe,markedTowerStatTableObservation component run.1 observe=
            weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature)
              (markedTowerStatMappedObserve component observe)) ∧
          (run.1=[] ↔ markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature=[]) ∧
          MarkedTowerStatNativeMemo K V run.2.memo := by
    intro signature _positive smaller eligible current good
    obtain ⟨run,source,native,stable⟩ := marked_tower_stat_native_ENTIRE_mapped_call query _ lower signature smaller eligible current good
    have census := (marked_tower_stat_native_ENTIRE_certificate_sound native).2 eligible
    have nonempty := marked_tower_stat_mapped_ENTIRE_eligible_nonempty signature eligible run.1 census
    exact ⟨run,source,census,⟨fun empty => False.elim (nonempty.1 empty),fun empty => False.elim (nonempty.2 empty)⟩,stable⟩
  obtain ⟨run,source,unique,good,getters,mass⟩ := marked_tower_stat_upper_layer_ENTIRE_eligible_original_graph_getters
    vertices colors c arity (MarkedTowerStatNativeMemo K V) (markedTowerStatUpperMappedNatCached query) slots cache models
  have actual : markedTowerStatUpperNativeLayer (markedTowerStatUpperMappedNatCached query)
      (vertices.elements.length-1) (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome c cache=.ok run := by
    rw [marked_tower_stat_upper_native_layer_ENTIRE_literal_execution]
    exact source
  obtain ⟨tmp,numerator,state,remainders⟩ := marked_tower_stat_upper_native_layer_ENTIRE_success_actual_assertions
    (markedTowerStatUpperMappedNatCached query) _ _ _ _ c cache run actual
  exact ⟨tmp,run,numerator,remainders,actual,state,unique,good,getters,mass⟩

theorem marked_tower_stat_native_ENTIRE_source_hit_full_state
    {K V : Type} (size mu chi : Nat) (present : Bool) (cache : MarkedTowerStatUpperContext K V)
    (table : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (found : markedTowerSourceMemoFind (size,mu,chi,present) cache.memo.levels=some table) :
    markedTowerStatNativeLevelSource size mu chi present cache=.ok (table,cache) := by
  simp only [markedTowerStatNativeLevelSource,markedTowerStatUpperLevelNatCached,found]

theorem marked_tower_stat_native_ENTIRE_source_stored
    {K V : Type} (size mu chi : Nat) (present : Bool) (cache : MarkedTowerStatUpperContext K V)
    (run : MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V)
    (execution : markedTowerStatNativeLevelSource size mu chi present cache=.ok run) :
    markedTowerSourceMemoFind (size,mu,chi,present) run.2.memo.levels=some run.1 := by
  dsimp only [markedTowerStatNativeLevelSource,markedTowerStatUpperLevelNatCached] at execution
  split at execution
  next table found =>
    have same := Except.ok.inj execution
    rw [←same]
    exact found
  next missing =>
    split at execution
    next payload failed => cases execution
    next body successful =>
      have same := Except.ok.inj execution
      rw [←same]
      exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_stat_native_ENTIRE_source_repeat_full_state
    {K V : Type} (size mu chi : Nat) (present : Bool) (cache : MarkedTowerStatUpperContext K V)
    (run : MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V)
    (execution : markedTowerStatNativeLevelSource size mu chi present cache=.ok run) :
    markedTowerStatNativeLevelSource size mu chi present run.2=.ok run :=
  marked_tower_stat_native_ENTIRE_source_hit_full_state size mu chi present run.2 run.1
    (marked_tower_stat_native_ENTIRE_source_stored size mu chi present cache run execution)

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u

def markedTowerStatSignedLevelNat (key : MarkedTowerRefinedSourceRawSignedLevelKey) : MarkedTowerLevelRawCacheKey :=
  (key.1.toNat,key.2.1.toNat,key.2.2.1.toNat,key.2.2.2)

def markedTowerStatSignedLevelEmbed (key : MarkedTowerLevelRawCacheKey) : MarkedTowerRefinedSourceRawSignedLevelKey :=
  (key.1,key.2.1,key.2.2.1,key.2.2.2)

def MarkedTowerStatSignedLevelLegal (key : MarkedTowerRefinedSourceRawSignedLevelKey) : Prop :=
  0≤key.1 ∧ 0≤key.2.1 ∧ 0≤key.2.2.1 ∧ key.2.1+key.2.2.1+(bitValue key.2.2.2 : Int)≤key.1

structure MarkedTowerStatSignedSlot where
  size : Int
  markCount : Int
  childCount : Int
  rootColor : LevelSlotRootColor
  absorbed : Bool

def markedTowerStatSignedSlotNat (slot : MarkedTowerStatSignedSlot) : LevelSlotSignature :=
  {size:=slot.size.toNat,markCount:=slot.markCount.toNat,childCount:=slot.childCount.toNat,rootColor:=slot.rootColor,absorbed:=slot.absorbed}

def markedTowerStatSignedSlotEmbed (slot : LevelSlotSignature) : MarkedTowerStatSignedSlot :=
  ⟨slot.size,slot.markCount,slot.childCount,slot.rootColor,slot.absorbed⟩

def MarkedTowerStatSignedSlotEligible (slot : MarkedTowerStatSignedSlot) : Prop :=
  (0≤slot.size ∧ 0≤slot.markCount ∧ 0≤slot.childCount) ∧
    MarkedTowerStatSlotEligible (markedTowerStatSignedSlotNat slot)

def markedTowerStatSignedSlotChild (slot : MarkedTowerStatSignedSlot) : MarkedTowerRefinedSourceRawSignedLevelKey :=
  (slot.size-1,slot.markCount-(bitValue (levelSlotRootMarkFlag slot.rootColor) : Int),
    slot.childCount-(bitValue (levelSlotRootChildFlag slot.rootColor) : Int),slot.absorbed)

theorem marked_tower_stat_signed_ENTIRE_level_key_inverses
    (key : MarkedTowerRefinedSourceRawSignedLevelKey) (nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative key) :
    markedTowerStatSignedLevelEmbed (markedTowerStatSignedLevelNat key)=key := by
  rcases key with ⟨size,mu,chi,present⟩
  simp only [MarkedTowerRefinedSourceRawSignedNonnegative] at nonnegative
  simp only [markedTowerStatSignedLevelEmbed,markedTowerStatSignedLevelNat,Int.toNat_of_nonneg nonnegative.1,
    Int.toNat_of_nonneg nonnegative.2.1,Int.toNat_of_nonneg nonnegative.2.2]

theorem marked_tower_stat_signed_ENTIRE_native_level_key_inverse (key : MarkedTowerLevelRawCacheKey) :
    markedTowerStatSignedLevelNat (markedTowerStatSignedLevelEmbed key)=key := by
  rcases key with ⟨size,mu,chi,present⟩
  rfl

theorem marked_tower_stat_signed_ENTIRE_child_native_coordinates (slot : MarkedTowerStatSignedSlot) :
    markedTowerStatSignedLevelNat (markedTowerStatSignedSlotChild slot)=
      ((markedTowerStatSignedSlotNat slot).size-1,levelSlotRecursiveMarkBudget (markedTowerStatSignedSlotNat slot),
        levelSlotRecursiveChildBudget (markedTowerStatSignedSlotNat slot),slot.absorbed) := by
  rcases slot with ⟨size,mu,chi,color,present⟩
  cases color <;> simp only [markedTowerStatSignedLevelNat,markedTowerStatSignedSlotChild,markedTowerStatSignedSlotNat,
    levelSlotRecursiveMarkBudget,levelSlotRecursiveChildBudget,levelSlotRootMarkFlag,levelSlotRootChildFlag,
    bitValue,Prod.mk.injEq,and_true] <;> omega

/-- Eligibility is derived from the actual signed child guard, including
zero-sized slots and missing root colors; no Nat subtraction is substituted
for a rejected signed call. -/
theorem marked_tower_stat_signed_ENTIRE_eligible_iff_actual_child_legal (slot : MarkedTowerStatSignedSlot) :
    MarkedTowerStatSignedSlotEligible slot ↔ MarkedTowerStatSignedLevelLegal (markedTowerStatSignedSlotChild slot) := by
  rcases slot with ⟨size,mu,chi,color,present⟩
  cases color <;> simp only [MarkedTowerStatSignedSlotEligible,markedTowerStatSignedSlotNat,MarkedTowerStatSlotEligible,
    levelSlotRootChoiceCount,levelSlotSignatureFiller,MarkedTowerStatSignedLevelLegal,markedTowerStatSignedSlotChild,
    levelSlotRootMarkFlag,levelSlotRootChildFlag,bitValue] <;> omega

abbrev MarkedTowerStatSignedNegativeLayerKey :=
  {key : MarkedTowerRefinedSourceRawSignedLevelKey×Int // ¬(MarkedTowerRefinedSourceRawSignedNonnegative key.1 ∧ 0≤key.2)}

abbrev MarkedTowerStatSignedRejectedMappedKey :=
  {slot : MarkedTowerStatSignedSlot // ¬MarkedTowerStatSignedSlotEligible slot}

/-- Disjoint key partitions of the same three unbounded decorators.
Natural keys share the existing native memos; negative level/layer and
ineligible mapped keys retain their complete signed coordinates. -/
structure MarkedTowerStatSignedContext (K V : Type) where
  core : MarkedTowerStatUpperContext K V
  negativeLevels : List (MarkedTowerRefinedSourceRawSignedInvalidKey×MarkedTowerStatTable MarkedTowerStatLevelKey)
  negativeLayers : List (MarkedTowerStatSignedNegativeLayerKey×MarkedTowerStatTable MarkedTowerStatLevelKey)
  rejectedMapped : List (MarkedTowerStatSignedRejectedMappedKey×MarkedTowerStatTable MarkedTowerStatMappedKey)

def MarkedTowerStatSignedModels {K V : Type} (cache : MarkedTowerStatSignedContext K V) : Prop :=
  MarkedTowerStatNativeMemo K V cache.core.memo ∧
    MarkedTowerSourceMemoModels (fun _ table => table=[]) cache.negativeLevels ∧
    MarkedTowerSourceMemoModels (fun _ table => table=[]) cache.negativeLayers ∧
    MarkedTowerSourceMemoModels (fun _ table => table=[]) cache.rejectedMapped

noncomputable def markedTowerStatSignedCold (K V : Type) : MarkedTowerStatSignedContext K V :=
  ⟨markedTowerStatNativeCold K V,[],[],[]⟩

theorem marked_tower_stat_signed_ENTIRE_cold_models (K V : Type) : MarkedTowerStatSignedModels (markedTowerStatSignedCold K V) :=
  ⟨marked_tower_stat_native_ENTIRE_cold_model K V,marked_tower_source_memo_ENTIRE_empty _,
    marked_tower_source_memo_ENTIRE_empty _,marked_tower_source_memo_ENTIRE_empty _⟩

noncomputable def markedTowerStatSignedLevelSource {K V : Type} (key : MarkedTowerRefinedSourceRawSignedLevelKey)
    (cache : MarkedTowerStatSignedContext K V) :
    Except MarkedTowerStatUpperError (MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatSignedContext K V) :=
  if nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative key then
    match markedTowerStatNativeLevelSource key.1.toNat key.2.1.toNat key.2.2.1.toNat key.2.2.2 cache.core with
    | .error payload => .error payload
    | .ok run => .ok (run.1,{cache with core:=run.2})
  else match markedTowerSourceMemoFind ⟨key,nonnegative⟩ cache.negativeLevels with
    | some table => .ok (table,cache)
    | none => .ok ([],{cache with negativeLevels:=markedTowerSourceMemoStore ⟨key,nonnegative⟩ [] cache.negativeLevels})

def MarkedTowerStatSignedLevelNative (K V : Type) (key : MarkedTowerRefinedSourceRawSignedLevelKey)
    (table : MarkedTowerStatTable MarkedTowerStatLevelKey) : Prop :=
  if MarkedTowerRefinedSourceRawSignedNonnegative key then
    MarkedTowerStatNativeCertificate K V (.level (markedTowerStatSignedLevelNat key)) table
  else table=[]

theorem marked_tower_stat_signed_ENTIRE_level_source
    {K V : Type} (key : MarkedTowerRefinedSourceRawSignedLevelKey) (cache : MarkedTowerStatSignedContext K V)
    (models : MarkedTowerStatSignedModels cache) :
    ∃ run,markedTowerStatSignedLevelSource key cache=.ok run ∧
      MarkedTowerStatSignedLevelNative K V key run.1 ∧ MarkedTowerStatSignedModels run.2 := by
  by_cases nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative key
  · obtain ⟨run,source,native,good⟩ := marked_tower_stat_native_ENTIRE_source_certificate
      key.1.toNat key.2.1.toNat key.2.2.1.toNat key.2.2.2 cache.core models.1
    refine ⟨(run.1,{cache with core:=run.2}),?_,?_,good,models.2⟩
    · simp only [markedTowerStatSignedLevelSource,dite_eq_left nonnegative,source]
    · simpa only [MarkedTowerStatSignedLevelNative,ite_eq_left nonnegative,markedTowerStatSignedLevelNat] using native
  · cases found : markedTowerSourceMemoFind ⟨key,nonnegative⟩ cache.negativeLevels with
    | some table =>
      have empty := marked_tower_source_memo_ENTIRE_find _ _ _ models.2.1 table found
      exact ⟨(table,cache),by simp only [markedTowerStatSignedLevelSource,dite_eq_right nonnegative,found],
        by simpa only [MarkedTowerStatSignedLevelNative,ite_eq_right nonnegative] using empty,models⟩
    | none =>
      refine ⟨([],{cache with negativeLevels:=markedTowerSourceMemoStore ⟨key,nonnegative⟩ [] cache.negativeLevels}),?_,?_,models.1,?_,models.2.2⟩
      · simp only [markedTowerStatSignedLevelSource,dite_eq_right nonnegative,found]
      · simp only [MarkedTowerStatSignedLevelNative,ite_eq_right nonnegative]
      · exact marked_tower_source_memo_ENTIRE_store _ _ _ _ models.2.1 rfl

theorem marked_tower_stat_native_ENTIRE_invalid_level_table
    {K V : Type} (key : MarkedTowerLevelRawCacheKey) (table : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (invalid : ¬key.2.1+key.2.2.1+bitValue key.2.2.2≤key.1)
    (native : MarkedTowerStatNativeCertificate K V (.level key) table) : table=[] := by
  cases native with
  | level key legal query models runs calls children stable before after valid table execution => exact False.elim (invalid legal)
  | invalidLevel key rejected => rfl

theorem marked_tower_stat_signed_ENTIRE_invalid_level_native_empty
    {K V : Type} (key : MarkedTowerRefinedSourceRawSignedLevelKey) (table : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (invalid : ¬MarkedTowerStatSignedLevelLegal key) (native : MarkedTowerStatSignedLevelNative K V key table) : table=[] := by
  by_cases nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative key
  · have illegal : ¬key.2.1.toNat+key.2.2.1.toNat+bitValue key.2.2.2≤key.1.toNat := by
      unfold MarkedTowerRefinedSourceRawSignedNonnegative at nonnegative
      unfold MarkedTowerStatSignedLevelLegal at invalid
      omega
    exact marked_tower_stat_native_ENTIRE_invalid_level_table _ table illegal
      (by simpa only [MarkedTowerStatSignedLevelNative,ite_eq_left nonnegative] using native)
  · simpa only [MarkedTowerStatSignedLevelNative,ite_eq_right nonnegative] using native

noncomputable def markedTowerStatSignedLayerSource {K V : Type} (key : MarkedTowerRefinedSourceRawSignedLevelKey) (c : Int)
    (cache : MarkedTowerStatSignedContext K V) :
    Except MarkedTowerStatUpperError (MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatSignedContext K V) :=
  if nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative key ∧ 0≤c then
    match markedTowerStatUpperLayerNatCached (markedTowerStatNativeLevelFuel key.1.toNat)
        key.1.toNat key.2.1.toNat key.2.2.1.toNat key.2.2.2 c.toNat cache.core with
    | .error payload => .error payload
    | .ok run => .ok (run.1,{cache with core:=run.2})
  else match markedTowerSourceMemoFind ⟨(key,c),nonnegative⟩ cache.negativeLayers with
    | some table => .ok (table,cache)
    | none => .ok ([],{cache with negativeLayers:=markedTowerSourceMemoStore ⟨(key,c),nonnegative⟩ [] cache.negativeLayers})

def MarkedTowerStatSignedLayerNative (K V : Type) (key : MarkedTowerRefinedSourceRawSignedLevelKey) (c : Int)
    (table : MarkedTowerStatTable MarkedTowerStatLevelKey) : Prop :=
  if MarkedTowerRefinedSourceRawSignedNonnegative key ∧ 0≤c then
    MarkedTowerStatNativeCertificate K V (.layer (markedTowerStatSignedLevelNat key) c.toNat) table
  else table=[]

theorem marked_tower_stat_signed_ENTIRE_layer_source
    {K V : Type} (key : MarkedTowerRefinedSourceRawSignedLevelKey) (c : Int) (cache : MarkedTowerStatSignedContext K V)
    (models : MarkedTowerStatSignedModels cache) :
    ∃ run,markedTowerStatSignedLayerSource key c cache=.ok run ∧
      MarkedTowerStatSignedLayerNative K V key c run.1 ∧ MarkedTowerStatSignedModels run.2 := by
  by_cases nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative key ∧ 0≤c
  · have lower : ∀ bound,bound<key.1.toNat → ∀ m x returned,m+x+bitValue returned≤bound →
        ∀ current : MarkedTowerStatUpperContext K V,MarkedTowerStatNativeMemo K V current.memo → ∃ run,
          markedTowerStatNativeLevelFuel key.1.toNat bound m x returned current=.ok run ∧
            MarkedTowerStatNativeCertificate K V (.level (bound,m,x,returned)) run.1 ∧ MarkedTowerStatNativeMemo K V run.2.memo := by
      intro bound smaller m x returned _legal current good
      exact marked_tower_stat_native_ENTIRE_fuel_query _ bound m x returned smaller current good
    obtain ⟨run,source,native,good⟩ := marked_tower_stat_native_ENTIRE_layer_cached_call
      (markedTowerStatNativeLevelFuel key.1.toNat) key.1.toNat key.2.1.toNat key.2.2.1.toNat key.2.2.2 c.toNat lower cache.core models.1
    refine ⟨(run.1,{cache with core:=run.2}),?_,?_,good,models.2⟩
    · simp only [markedTowerStatSignedLayerSource,dite_eq_left nonnegative,source]
    · simpa only [MarkedTowerStatSignedLayerNative,ite_eq_left nonnegative,markedTowerStatSignedLevelNat] using native
  · cases found : markedTowerSourceMemoFind ⟨(key,c),nonnegative⟩ cache.negativeLayers with
    | some table =>
      have empty := marked_tower_source_memo_ENTIRE_find _ _ _ models.2.2.1 table found
      exact ⟨(table,cache),by simp only [markedTowerStatSignedLayerSource,dite_eq_right nonnegative,found],
        by simpa only [MarkedTowerStatSignedLayerNative,ite_eq_right nonnegative] using empty,models⟩
    | none =>
      refine ⟨([],{cache with negativeLayers:=markedTowerSourceMemoStore ⟨(key,c),nonnegative⟩ [] cache.negativeLayers}),?_,?_,models.1,models.2.1,?_,models.2.2.2⟩
      · simp only [markedTowerStatSignedLayerSource,dite_eq_right nonnegative,found]
      · simp only [MarkedTowerStatSignedLayerNative,ite_eq_right nonnegative]
      · exact marked_tower_source_memo_ENTIRE_store _ _ _ _ models.2.2.1 rfl

theorem marked_tower_stat_signed_ENTIRE_nonnegative_level_execution_core
    {K V : Type} (key : MarkedTowerRefinedSourceRawSignedLevelKey)
    (nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative key) (cache : MarkedTowerStatSignedContext K V)
    (run : MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatSignedContext K V)
    (source : markedTowerStatSignedLevelSource key cache=.ok run) :
    markedTowerStatNativeLevelSource key.1.toNat key.2.1.toNat key.2.2.1.toNat key.2.2.2 cache.core=.ok (run.1,run.2.core) := by
  dsimp only [markedTowerStatSignedLevelSource] at source
  rw [dite_eq_left nonnegative] at source
  split at source
  next payload failed => cases source
  next child successful =>
    have same := Except.ok.inj source
    rw [←same]
    exact successful

theorem marked_tower_stat_native_ENTIRE_source_raw_call
    {K V : Type} (size mu chi : Nat) (present : Bool) (cache : MarkedTowerStatUpperContext K V)
    (run : MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V)
    (source : markedTowerStatNativeLevelSource size mu chi present cache=.ok run) :
    markedTowerStatNativeLevelFuel (size+1) size mu chi present cache=.ok run := by
  change markedTowerStatUpperChildReturn (markedTowerStatNativeLevelSource size mu chi present cache)=.ok run
  rw [source]
  rfl

noncomputable def markedTowerStatSignedMappedFind {K V : Type} (slot : MarkedTowerStatSignedSlot)
    (cache : MarkedTowerStatSignedContext K V) : Option (MarkedTowerStatTable MarkedTowerStatMappedKey) :=
  if eligible : MarkedTowerStatSignedSlotEligible slot then
    markedTowerSourceMemoFind (markedTowerStatSignedSlotNat slot) cache.core.memo.mapped
  else markedTowerSourceMemoFind ⟨slot,eligible⟩ cache.rejectedMapped

noncomputable def markedTowerStatSignedMappedStore {K V : Type} (slot : MarkedTowerStatSignedSlot)
    (table : MarkedTowerStatTable MarkedTowerStatMappedKey) (cache : MarkedTowerStatSignedContext K V) : MarkedTowerStatSignedContext K V :=
  if eligible : MarkedTowerStatSignedSlotEligible slot then
    {cache with core:=markedTowerStatUpperStoreMapped (markedTowerStatSignedSlotNat slot) table cache.core}
  else {cache with rejectedMapped:=markedTowerSourceMemoStore ⟨slot,eligible⟩ table cache.rejectedMapped}

def MarkedTowerStatSignedMappedNative (K V : Type) (slot : MarkedTowerStatSignedSlot)
    (table : MarkedTowerStatTable MarkedTowerStatMappedKey) : Prop :=
  if MarkedTowerStatSignedSlotEligible slot then
    MarkedTowerStatNativeCertificate K V (.mapped (markedTowerStatSignedSlotNat slot)) table
  else table=[]

theorem marked_tower_stat_signed_ENTIRE_mapped_find_native
    {K V : Type} (slot : MarkedTowerStatSignedSlot) (cache : MarkedTowerStatSignedContext K V)
    (models : MarkedTowerStatSignedModels cache) (table : MarkedTowerStatTable MarkedTowerStatMappedKey)
    (found : markedTowerStatSignedMappedFind slot cache=some table) : MarkedTowerStatSignedMappedNative K V slot table := by
  by_cases eligible : MarkedTowerStatSignedSlotEligible slot
  · simp only [markedTowerStatSignedMappedFind,dite_eq_left eligible] at found
    simpa only [MarkedTowerStatSignedMappedNative,ite_eq_left eligible] using
      marked_tower_source_memo_ENTIRE_find _ _ _ models.1.1 table found
  · simp only [markedTowerStatSignedMappedFind,dite_eq_right eligible] at found
    simpa only [MarkedTowerStatSignedMappedNative,ite_eq_right eligible] using
      marked_tower_source_memo_ENTIRE_find _ _ _ models.2.2.2 table found

theorem marked_tower_stat_signed_ENTIRE_mapped_store_models
    {K V : Type} (slot : MarkedTowerStatSignedSlot) (table : MarkedTowerStatTable MarkedTowerStatMappedKey)
    (cache : MarkedTowerStatSignedContext K V) (models : MarkedTowerStatSignedModels cache)
    (native : MarkedTowerStatSignedMappedNative K V slot table) : MarkedTowerStatSignedModels (markedTowerStatSignedMappedStore slot table cache) := by
  by_cases eligible : MarkedTowerStatSignedSlotEligible slot
  · rw [markedTowerStatSignedMappedStore,dite_eq_left eligible]
    refine ⟨marked_tower_stat_native_ENTIRE_store_mapped _ table cache.core models.1 ?_,models.2⟩
    simpa only [MarkedTowerStatSignedMappedNative,ite_eq_left eligible] using native
  · rw [markedTowerStatSignedMappedStore,dite_eq_right eligible]
    refine ⟨models.1,models.2.1,models.2.2.1,marked_tower_source_memo_ENTIRE_store _ _ _ _ models.2.2.2 ?_⟩
    simpa only [MarkedTowerStatSignedMappedNative,ite_eq_right eligible] using native

/-- Literal mapped miss schedule: ALWAYS execute the signed child level,
then its mapped transform and store into that child's returned context. -/
noncomputable def markedTowerStatSignedMappedSource {K V : Type} (slot : MarkedTowerStatSignedSlot)
    (cache : MarkedTowerStatSignedContext K V) :
    Except MarkedTowerStatUpperError (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatSignedContext K V) :=
  match markedTowerStatSignedMappedFind slot cache with
  | some table => .ok (table,cache)
  | none => match markedTowerStatSignedLevelSource (markedTowerStatSignedSlotChild slot) cache with
    | .error payload => .error payload
    | .ok run =>
      let table := markedTowerStatMappedRun slot.rootColor run.1
      .ok (table,markedTowerStatSignedMappedStore slot table run.2)

/-- Actual child execution, not a count field, constructs native mapped
provenance. Ineligible inputs still execute the rejected signed child. -/
theorem marked_tower_stat_signed_ENTIRE_actual_child_mapped_native
    {K V : Type} (slot : MarkedTowerStatSignedSlot) (cache : MarkedTowerStatSignedContext K V)
    (child : MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatSignedContext K V)
    (source : markedTowerStatSignedLevelSource (markedTowerStatSignedSlotChild slot) cache=.ok child)
    (native : MarkedTowerStatSignedLevelNative K V (markedTowerStatSignedSlotChild slot) child.1) :
    MarkedTowerStatSignedMappedNative K V slot (markedTowerStatMappedRun slot.rootColor child.1) := by
  by_cases eligible : MarkedTowerStatSignedSlotEligible slot
  · have legal := (marked_tower_stat_signed_ENTIRE_eligible_iff_actual_child_legal slot).mp eligible
    have nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative (markedTowerStatSignedSlotChild slot) :=
      ⟨legal.1,legal.2.1,legal.2.2.1⟩
    have inner := marked_tower_stat_signed_ENTIRE_nonnegative_level_execution_core _ nonnegative cache child source
    change markedTowerStatNativeLevelSource (markedTowerStatSignedLevelNat (markedTowerStatSignedSlotChild slot)).1
      (markedTowerStatSignedLevelNat (markedTowerStatSignedSlotChild slot)).2.1
      (markedTowerStatSignedLevelNat (markedTowerStatSignedSlotChild slot)).2.2.1 slot.absorbed cache.core=.ok (child.1,child.2.core) at inner
    rw [marked_tower_stat_signed_ENTIRE_child_native_coordinates] at inner
    have raw := marked_tower_stat_native_ENTIRE_source_raw_call _ _ _ _ cache.core (child.1,child.2.core) inner
    have size : (markedTowerStatSignedSlotNat slot).size-1+1=(markedTowerStatSignedSlotNat slot).size :=
      Nat.sub_add_cancel eligible.2.1
    rw [size] at raw
    have childNative : MarkedTowerStatNativeCertificate K V
        (.level ((markedTowerStatSignedSlotNat slot).size-1,levelSlotRecursiveMarkBudget (markedTowerStatSignedSlotNat slot),
          levelSlotRecursiveChildBudget (markedTowerStatSignedSlotNat slot),slot.absorbed)) child.1 := by
      have decoded : MarkedTowerStatNativeCertificate K V (.level (markedTowerStatSignedLevelNat (markedTowerStatSignedSlotChild slot))) child.1 := by
        simpa only [MarkedTowerStatSignedLevelNative,ite_eq_left nonnegative] using native
      rw [marked_tower_stat_signed_ENTIRE_child_native_coordinates slot] at decoded
      exact decoded
    have value := MarkedTowerStatNativeCertificate.mapped (markedTowerStatNativeLevelFuel (markedTowerStatSignedSlotNat slot).size)
      (markedTowerStatSignedSlotNat slot) eligible.2 cache.core (child.1,child.2.core) raw childNative
    simpa only [MarkedTowerStatSignedMappedNative,ite_eq_left eligible,markedTowerStatSignedSlotNat] using value
  · have illegal : ¬MarkedTowerStatSignedLevelLegal (markedTowerStatSignedSlotChild slot) :=
      fun legal => eligible ((marked_tower_stat_signed_ENTIRE_eligible_iff_actual_child_legal slot).mpr legal)
    have empty := marked_tower_stat_signed_ENTIRE_invalid_level_native_empty _ child.1 illegal native
    rw [MarkedTowerStatSignedMappedNative,ite_eq_right eligible,empty]
    rfl

theorem marked_tower_stat_signed_ENTIRE_mapped_source
    {K V : Type} (slot : MarkedTowerStatSignedSlot) (cache : MarkedTowerStatSignedContext K V)
    (models : MarkedTowerStatSignedModels cache) :
    ∃ run,markedTowerStatSignedMappedSource slot cache=.ok run ∧
      MarkedTowerStatSignedMappedNative K V slot run.1 ∧ MarkedTowerStatSignedModels run.2 := by
  cases found : markedTowerStatSignedMappedFind slot cache with
  | some table =>
    exact ⟨(table,cache),by simp only [markedTowerStatSignedMappedSource,found],
      marked_tower_stat_signed_ENTIRE_mapped_find_native slot cache models table found,models⟩
  | none =>
    obtain ⟨child,source,native,good⟩ := marked_tower_stat_signed_ENTIRE_level_source (markedTowerStatSignedSlotChild slot) cache models
    let table := markedTowerStatMappedRun slot.rootColor child.1
    have value := marked_tower_stat_signed_ENTIRE_actual_child_mapped_native slot cache child source native
    exact ⟨(table,markedTowerStatSignedMappedStore slot table child.2),by simp only [markedTowerStatSignedMappedSource,found,source,table],
      value,marked_tower_stat_signed_ENTIRE_mapped_store_models slot table child.2 good value⟩

theorem marked_tower_stat_signed_ENTIRE_literal_level_guard (key : MarkedTowerRefinedSourceRawSignedLevelKey) :
    MarkedTowerStatSignedLevelLegal key ↔
      0≤key.2.1+key.2.2.1+(bitValue key.2.2.2 : Int) ∧
      key.2.1+key.2.2.1+(bitValue key.2.2.2 : Int)≤key.1 ∧ 0≤key.2.1 ∧ 0≤key.2.2.1 := by
  unfold MarkedTowerStatSignedLevelLegal
  omega

noncomputable def markedTowerStatSignedLevelFind {K V : Type} (key : MarkedTowerRefinedSourceRawSignedLevelKey)
    (cache : MarkedTowerStatSignedContext K V) : Option (MarkedTowerStatTable MarkedTowerStatLevelKey) :=
  if nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative key then
    markedTowerSourceMemoFind (markedTowerStatSignedLevelNat key) cache.core.memo.levels
  else markedTowerSourceMemoFind ⟨key,nonnegative⟩ cache.negativeLevels

noncomputable def markedTowerStatSignedLayerFind {K V : Type} (key : MarkedTowerRefinedSourceRawSignedLevelKey) (c : Int)
    (cache : MarkedTowerStatSignedContext K V) : Option (MarkedTowerStatTable MarkedTowerStatLevelKey) :=
  if nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative key ∧ 0≤c then
    markedTowerSourceMemoFind (markedTowerStatSignedLevelNat key,c.toNat) cache.core.memo.layers
  else markedTowerSourceMemoFind ⟨(key,c),nonnegative⟩ cache.negativeLayers

theorem marked_tower_stat_signed_ENTIRE_level_hit_full_state
    {K V : Type} (key : MarkedTowerRefinedSourceRawSignedLevelKey) (cache : MarkedTowerStatSignedContext K V)
    (table : MarkedTowerStatTable MarkedTowerStatLevelKey) (found : markedTowerStatSignedLevelFind key cache=some table) :
    markedTowerStatSignedLevelSource key cache=.ok (table,cache) := by
  by_cases nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative key
  · rw [markedTowerStatSignedLevelFind,dite_eq_left nonnegative] at found
    have hit := marked_tower_stat_native_ENTIRE_source_hit_full_state key.1.toNat key.2.1.toNat key.2.2.1.toNat key.2.2.2 cache.core table found
    simp only [markedTowerStatSignedLevelSource,dite_eq_left nonnegative,hit]
  · simp only [markedTowerStatSignedLevelFind,dite_eq_right nonnegative] at found
    simp only [markedTowerStatSignedLevelSource,dite_eq_right nonnegative,found]

theorem marked_tower_stat_signed_ENTIRE_level_stored
    {K V : Type} (key : MarkedTowerRefinedSourceRawSignedLevelKey) (cache : MarkedTowerStatSignedContext K V)
    (run : MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatSignedContext K V)
    (source : markedTowerStatSignedLevelSource key cache=.ok run) : markedTowerStatSignedLevelFind key run.2=some run.1 := by
  by_cases nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative key
  · have inner := marked_tower_stat_signed_ENTIRE_nonnegative_level_execution_core key nonnegative cache run source
    rw [markedTowerStatSignedLevelFind,dite_eq_left nonnegative]
    exact marked_tower_stat_native_ENTIRE_source_stored key.1.toNat key.2.1.toNat key.2.2.1.toNat key.2.2.2 cache.core (run.1,run.2.core) inner
  · dsimp only [markedTowerStatSignedLevelSource] at source
    rw [dite_eq_right nonnegative] at source
    split at source
    next table found =>
      have same := Except.ok.inj source
      rw [←same,markedTowerStatSignedLevelFind,dite_eq_right nonnegative]
      exact found
    next missing =>
      have same := Except.ok.inj source
      rw [←same,markedTowerStatSignedLevelFind,dite_eq_right nonnegative]
      exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_stat_signed_ENTIRE_level_repeat_full_state
    {K V : Type} (key : MarkedTowerRefinedSourceRawSignedLevelKey) (cache : MarkedTowerStatSignedContext K V)
    (run : MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatSignedContext K V)
    (source : markedTowerStatSignedLevelSource key cache=.ok run) : markedTowerStatSignedLevelSource key run.2=.ok run :=
  marked_tower_stat_signed_ENTIRE_level_hit_full_state key run.2 run.1 (marked_tower_stat_signed_ENTIRE_level_stored key cache run source)

theorem marked_tower_stat_signed_ENTIRE_mapped_stored
    {K V : Type} (slot : MarkedTowerStatSignedSlot) (table : MarkedTowerStatTable MarkedTowerStatMappedKey)
    (cache : MarkedTowerStatSignedContext K V) :
    markedTowerStatSignedMappedFind slot (markedTowerStatSignedMappedStore slot table cache)=some table := by
  by_cases eligible : MarkedTowerStatSignedSlotEligible slot
  · rw [markedTowerStatSignedMappedStore,dite_eq_left eligible,markedTowerStatSignedMappedFind,dite_eq_left eligible]
    exact marked_tower_source_memo_ENTIRE_stored_find _ _ _
  · rw [markedTowerStatSignedMappedStore,dite_eq_right eligible,markedTowerStatSignedMappedFind,dite_eq_right eligible]
    exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_stat_signed_ENTIRE_mapped_hit_full_state
    {K V : Type} (slot : MarkedTowerStatSignedSlot) (cache : MarkedTowerStatSignedContext K V)
    (table : MarkedTowerStatTable MarkedTowerStatMappedKey) (found : markedTowerStatSignedMappedFind slot cache=some table) :
    markedTowerStatSignedMappedSource slot cache=.ok (table,cache) := by
  simp only [markedTowerStatSignedMappedSource,found]

theorem marked_tower_stat_signed_ENTIRE_mapped_source_stored
    {K V : Type} (slot : MarkedTowerStatSignedSlot) (cache : MarkedTowerStatSignedContext K V)
    (run : MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatSignedContext K V)
    (source : markedTowerStatSignedMappedSource slot cache=.ok run) : markedTowerStatSignedMappedFind slot run.2=some run.1 := by
  dsimp only [markedTowerStatSignedMappedSource] at source
  split at source
  next table found =>
    have same := Except.ok.inj source
    rw [←same]
    exact found
  next missing =>
    split at source
    next payload failed => cases source
    next child successful =>
      have same := Except.ok.inj source
      rw [←same]
      exact marked_tower_stat_signed_ENTIRE_mapped_stored _ _ _

theorem marked_tower_stat_signed_ENTIRE_mapped_repeat_full_state
    {K V : Type} (slot : MarkedTowerStatSignedSlot) (cache : MarkedTowerStatSignedContext K V)
    (run : MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatSignedContext K V)
    (source : markedTowerStatSignedMappedSource slot cache=.ok run) : markedTowerStatSignedMappedSource slot run.2=.ok run :=
  marked_tower_stat_signed_ENTIRE_mapped_hit_full_state slot run.2 run.1 (marked_tower_stat_signed_ENTIRE_mapped_source_stored slot cache run source)

/-- A rejected mapped miss still performs and caches its actual signed
child query. The final store retains the child's complete returned state. -/
theorem marked_tower_stat_signed_ENTIRE_rejected_mapped_actual_child_and_cache
    {K V : Type} (slot : MarkedTowerStatSignedSlot) (rejected : ¬MarkedTowerStatSignedSlotEligible slot)
    (cache : MarkedTowerStatSignedContext K V) (models : MarkedTowerStatSignedModels cache)
    (missing : markedTowerStatSignedMappedFind slot cache=none) :
    ∃ child,markedTowerStatSignedLevelSource (markedTowerStatSignedSlotChild slot) cache=.ok child ∧ child.1=[] ∧
      markedTowerStatSignedLevelFind (markedTowerStatSignedSlotChild slot) child.2=some [] ∧
      markedTowerStatSignedMappedSource slot cache=.ok ([],markedTowerStatSignedMappedStore slot [] child.2) ∧
      markedTowerStatSignedMappedFind slot (markedTowerStatSignedMappedStore slot [] child.2)=some [] ∧
      MarkedTowerStatSignedModels (markedTowerStatSignedMappedStore slot [] child.2) := by
  obtain ⟨child,source,native,good⟩ := marked_tower_stat_signed_ENTIRE_level_source (markedTowerStatSignedSlotChild slot) cache models
  have illegal : ¬MarkedTowerStatSignedLevelLegal (markedTowerStatSignedSlotChild slot) :=
    fun legal => rejected ((marked_tower_stat_signed_ENTIRE_eligible_iff_actual_child_legal slot).mpr legal)
  have empty := marked_tower_stat_signed_ENTIRE_invalid_level_native_empty _ child.1 illegal native
  have stored := marked_tower_stat_signed_ENTIRE_level_stored _ cache child source
  rw [empty] at stored
  have mapped : markedTowerStatSignedMappedSource slot cache=.ok ([],markedTowerStatSignedMappedStore slot [] child.2) := by
    rw [markedTowerStatSignedMappedSource,missing,source]
    simp only [empty,markedTowerStatMappedRun,markedTowerStatMappedRows]
  have value : MarkedTowerStatSignedMappedNative K V slot [] := by
    simp only [MarkedTowerStatSignedMappedNative,ite_eq_right rejected]
  exact ⟨child,source,empty,stored,mapped,marked_tower_stat_signed_ENTIRE_mapped_stored _ _ _,
    marked_tower_stat_signed_ENTIRE_mapped_store_models slot [] child.2 good value⟩

/-- The actual signed entry point has the entire original physical
ALL3 getter and scalar graph-fiber census after ANY certified warm history. -/
theorem marked_tower_stat_signed_ENTIRE_original_physical_getters
    {K V : Type} {W : Type u} {h : W} (vertices : FiniteListing W)
    {marks children : W → Prop} {ret : Option W} (colors : LevelSlotColorSpec h marks children ret)
    (cache : MarkedTowerStatSignedContext K V) (models : MarkedTowerStatSignedModels cache) :
    ∃ run,markedTowerStatSignedLevelSource (markedTowerStatSignedLevelEmbed
        (vertices.elements.length-1,selectionSize vertices.elements marks,selectionSize vertices.elements children,ret.isSome)) cache=.ok run ∧
      MarkedTowerStatSignedModels run.2 ∧
      (∀ wanted component,markedTowerStatResultComponent component (markedTowerStatTableGet wanted run.1)=
        ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
          (fun graph => markedTowerStatLevelObserve component
            (fun key => @ite Int (key=wanted) (Classical.propDecidable _) 1 0)
            (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph))).sum) ∧
      ∀ wanted,(markedTowerStatTableGet wanted run.1).1=
        (finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret)
          (fun graph => markedTowerStatLevelCompress (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph)=wanted)⟩ : Int) := by
  obtain ⟨run,source,unique,good,getters,mass⟩ := marked_tower_stat_native_ENTIRE_source_original_getters vertices colors cache.core models.1
  have nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative (markedTowerStatSignedLevelEmbed
      (vertices.elements.length-1,selectionSize vertices.elements marks,selectionSize vertices.elements children,ret.isSome)) := by
    simp [MarkedTowerRefinedSourceRawSignedNonnegative,markedTowerStatSignedLevelEmbed]
  refine ⟨(run.1,{cache with core:=run.2}),?_,⟨good,models.2⟩,getters,mass⟩
  rw [markedTowerStatSignedLevelSource,dite_eq_left nonnegative]
  simp only [markedTowerStatSignedLevelEmbed,Int.toNat_natCast,source]

inductive MarkedTowerStatSignedRequest where
  | level (key : MarkedTowerRefinedSourceRawSignedLevelKey)
  | layer (key : MarkedTowerRefinedSourceRawSignedLevelKey) (c : Int)
  | mapped (slot : MarkedTowerStatSignedSlot)

def MarkedTowerStatSignedRequestTable : MarkedTowerStatSignedRequest → Type
  | .level _ => MarkedTowerStatTable MarkedTowerStatLevelKey
  | .layer _ _ => MarkedTowerStatTable MarkedTowerStatLevelKey
  | .mapped _ => MarkedTowerStatTable MarkedTowerStatMappedKey

noncomputable def markedTowerStatSignedRequestSource {K V : Type} (request : MarkedTowerStatSignedRequest)
    (cache : MarkedTowerStatSignedContext K V) :
    Except MarkedTowerStatUpperError (MarkedTowerStatSignedRequestTable request×MarkedTowerStatSignedContext K V) :=
  match request with
  | .level key => markedTowerStatSignedLevelSource key cache
  | .layer key c => markedTowerStatSignedLayerSource key c cache
  | .mapped slot => markedTowerStatSignedMappedSource slot cache

def MarkedTowerStatSignedRequestNative (K V : Type) : (request : MarkedTowerStatSignedRequest) → MarkedTowerStatSignedRequestTable request → Prop
  | .level key,table => MarkedTowerStatSignedLevelNative K V key table
  | .layer key c,table => MarkedTowerStatSignedLayerNative K V key c table
  | .mapped slot,table => MarkedTowerStatSignedMappedNative K V slot table

theorem marked_tower_stat_signed_ENTIRE_request_source
    {K V : Type} (request : MarkedTowerStatSignedRequest) (cache : MarkedTowerStatSignedContext K V)
    (models : MarkedTowerStatSignedModels cache) :
    ∃ run,markedTowerStatSignedRequestSource request cache=.ok run ∧
      MarkedTowerStatSignedRequestNative K V request run.1 ∧ MarkedTowerStatSignedModels run.2 := by
  cases request with
  | level key => exact marked_tower_stat_signed_ENTIRE_level_source key cache models
  | layer key c => exact marked_tower_stat_signed_ENTIRE_layer_source key c cache models
  | mapped slot => exact marked_tower_stat_signed_ENTIRE_mapped_source slot cache models

noncomputable def markedTowerStatSignedHistorySource {K V : Type} : List MarkedTowerStatSignedRequest →
    MarkedTowerStatSignedContext K V → Except MarkedTowerStatUpperError
      (List (Sigma MarkedTowerStatSignedRequestTable)×MarkedTowerStatSignedContext K V)
  | [],cache => .ok ([],cache)
  | request::requests,cache => match markedTowerStatSignedRequestSource request cache with
    | .error payload => .error payload
    | .ok first => match markedTowerStatSignedHistorySource requests first.2 with
      | .error payload => .error payload
      | .ok later => .ok (⟨request,first.1⟩::later.1,later.2)

/-- Arbitrary mixed signed/natural request histories preserve actual native
provenance and all negative-key guards, starting from cold or warm caches. -/
theorem marked_tower_stat_signed_ENTIRE_mixed_history
    {K V : Type} (requests : List MarkedTowerStatSignedRequest) (cache : MarkedTowerStatSignedContext K V)
    (models : MarkedTowerStatSignedModels cache) :
    ∃ run,markedTowerStatSignedHistorySource requests cache=.ok run ∧ MarkedTowerStatSignedModels run.2 ∧
      run.1.map Sigma.fst=requests ∧ ∀ row∈run.1,MarkedTowerStatSignedRequestNative K V row.1 row.2 := by
  induction requests generalizing cache with
  | nil => exact ⟨([],cache),rfl,models,rfl,by intro row member;cases member⟩
  | cons request requests ih =>
    obtain ⟨first,source,native,good⟩ := marked_tower_stat_signed_ENTIRE_request_source request cache models
    obtain ⟨later,laterSource,stable,keys,natives⟩ := ih first.2 good
    refine ⟨(⟨request,first.1⟩::later.1,later.2),?_,stable,?_,?_⟩
    · simp only [markedTowerStatSignedHistorySource,source,laterSource]
    · simp only [List.map_cons,keys]
    · intro row member
      rcases List.mem_cons.mp member with same | member
      · cases same
        exact native
      · exact natives row member

theorem marked_tower_stat_native_ENTIRE_invalid_layer_table
    {K V : Type} (key : MarkedTowerLevelRawCacheKey) (c : Nat) (table : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (invalid : ¬(key.2.1+key.2.2.1+bitValue key.2.2.2≤key.1 ∧ c≤key.1))
    (native : MarkedTowerStatNativeCertificate K V (.layer key c) table) : table=[] := by
  cases native with
  | layer key c legal query models runs calls children stable before after valid table execution => exact False.elim (invalid legal)
  | invalidLayer key c rejected => rfl

theorem marked_tower_stat_signed_ENTIRE_invalid_layer_native_empty
    {K V : Type} (key : MarkedTowerRefinedSourceRawSignedLevelKey) (c : Int) (table : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (invalid : ¬(MarkedTowerStatSignedLevelLegal key ∧ 0≤c ∧ c≤key.1))
    (native : MarkedTowerStatSignedLayerNative K V key c table) : table=[] := by
  by_cases nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative key ∧ 0≤c
  · have illegal : ¬(key.2.1.toNat+key.2.2.1.toNat+bitValue key.2.2.2≤key.1.toNat ∧ c.toNat≤key.1.toNat) := by
      unfold MarkedTowerRefinedSourceRawSignedNonnegative at nonnegative
      unfold MarkedTowerStatSignedLevelLegal at invalid
      omega
    exact marked_tower_stat_native_ENTIRE_invalid_layer_table _ c.toNat table illegal
      (by simpa only [MarkedTowerStatSignedLayerNative,ite_eq_left nonnegative] using native)
  · simpa only [MarkedTowerStatSignedLayerNative,ite_eq_right nonnegative] using native

theorem marked_tower_stat_signed_ENTIRE_invalid_level_source
    {K V : Type} (key : MarkedTowerRefinedSourceRawSignedLevelKey) (invalid : ¬MarkedTowerStatSignedLevelLegal key)
    (cache : MarkedTowerStatSignedContext K V) (models : MarkedTowerStatSignedModels cache) :
    ∃ run,markedTowerStatSignedLevelSource key cache=.ok run ∧ run.1=[] ∧ MarkedTowerStatSignedModels run.2 := by
  obtain ⟨run,source,native,good⟩ := marked_tower_stat_signed_ENTIRE_level_source key cache models
  exact ⟨run,source,marked_tower_stat_signed_ENTIRE_invalid_level_native_empty key run.1 invalid native,good⟩

theorem marked_tower_stat_signed_ENTIRE_invalid_layer_source
    {K V : Type} (key : MarkedTowerRefinedSourceRawSignedLevelKey) (c : Int)
    (invalid : ¬(MarkedTowerStatSignedLevelLegal key ∧ 0≤c ∧ c≤key.1))
    (cache : MarkedTowerStatSignedContext K V) (models : MarkedTowerStatSignedModels cache) :
    ∃ run,markedTowerStatSignedLayerSource key c cache=.ok run ∧ run.1=[] ∧ MarkedTowerStatSignedModels run.2 := by
  obtain ⟨run,source,native,good⟩ := marked_tower_stat_signed_ENTIRE_layer_source key c cache models
  exact ⟨run,source,marked_tower_stat_signed_ENTIRE_invalid_layer_native_empty key c run.1 invalid native,good⟩

theorem marked_tower_stat_native_ENTIRE_layer_cached_stored
    {K V : Type} (query : MarkedTowerStatUpperLevelQuery K V) (size mu chi : Nat) (present : Bool) (c : Nat)
    (cache : MarkedTowerStatUpperContext K V) (run : MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V)
    (source : markedTowerStatUpperLayerNatCached query size mu chi present c cache=.ok run) :
    markedTowerSourceMemoFind ((size,mu,chi,present),c) run.2.memo.layers=some run.1 := by
  dsimp only [markedTowerStatUpperLayerNatCached] at source
  split at source
  next table found =>
    have same := Except.ok.inj source
    rw [←same]
    exact found
  next missing =>
    split at source
    next payload failed => cases source
    next child successful =>
      have same := Except.ok.inj source
      rw [←same]
      exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_stat_signed_ENTIRE_layer_hit_full_state
    {K V : Type} (key : MarkedTowerRefinedSourceRawSignedLevelKey) (c : Int) (cache : MarkedTowerStatSignedContext K V)
    (table : MarkedTowerStatTable MarkedTowerStatLevelKey) (found : markedTowerStatSignedLayerFind key c cache=some table) :
    markedTowerStatSignedLayerSource key c cache=.ok (table,cache) := by
  by_cases nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative key ∧ 0≤c
  · rw [markedTowerStatSignedLayerFind,dite_eq_left nonnegative] at found
    change markedTowerSourceMemoFind ((key.1.toNat,key.2.1.toNat,key.2.2.1.toNat,key.2.2.2),c.toNat) cache.core.memo.layers=some table at found
    simp only [markedTowerStatSignedLayerSource,dite_eq_left nonnegative,markedTowerStatUpperLayerNatCached,found]
  · simp only [markedTowerStatSignedLayerFind,dite_eq_right nonnegative] at found
    simp only [markedTowerStatSignedLayerSource,dite_eq_right nonnegative,found]

theorem marked_tower_stat_signed_ENTIRE_layer_stored
    {K V : Type} (key : MarkedTowerRefinedSourceRawSignedLevelKey) (c : Int) (cache : MarkedTowerStatSignedContext K V)
    (run : MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatSignedContext K V)
    (source : markedTowerStatSignedLayerSource key c cache=.ok run) : markedTowerStatSignedLayerFind key c run.2=some run.1 := by
  by_cases nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative key ∧ 0≤c
  · dsimp only [markedTowerStatSignedLayerSource] at source
    rw [dite_eq_left nonnegative] at source
    split at source
    next payload failed => cases source
    next child successful =>
      have same := Except.ok.inj source
      rw [←same,markedTowerStatSignedLayerFind,dite_eq_left nonnegative]
      exact marked_tower_stat_native_ENTIRE_layer_cached_stored _ _ _ _ _ _ cache.core child successful
  · dsimp only [markedTowerStatSignedLayerSource] at source
    rw [dite_eq_right nonnegative] at source
    split at source
    next table found =>
      have same := Except.ok.inj source
      rw [←same,markedTowerStatSignedLayerFind,dite_eq_right nonnegative]
      exact found
    next missing =>
      have same := Except.ok.inj source
      rw [←same,markedTowerStatSignedLayerFind,dite_eq_right nonnegative]
      exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_stat_signed_ENTIRE_layer_repeat_full_state
    {K V : Type} (key : MarkedTowerRefinedSourceRawSignedLevelKey) (c : Int) (cache : MarkedTowerStatSignedContext K V)
    (run : MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatSignedContext K V)
    (source : markedTowerStatSignedLayerSource key c cache=.ok run) : markedTowerStatSignedLayerSource key c run.2=.ok run :=
  marked_tower_stat_signed_ENTIRE_layer_hit_full_state key c run.2 run.1 (marked_tower_stat_signed_ENTIRE_layer_stored key c cache run source)

theorem marked_tower_stat_signed_ENTIRE_slot_key_inverses
    (slot : MarkedTowerStatSignedSlot) (nonnegative : 0≤slot.size ∧ 0≤slot.markCount ∧ 0≤slot.childCount) :
    markedTowerStatSignedSlotEmbed (markedTowerStatSignedSlotNat slot)=slot := by
  rcases slot with ⟨size,mu,chi,color,present⟩
  simp only [markedTowerStatSignedSlotEmbed,markedTowerStatSignedSlotNat,Int.toNat_of_nonneg nonnegative.1,
    Int.toNat_of_nonneg nonnegative.2.1,Int.toNat_of_nonneg nonnegative.2.2]

theorem marked_tower_stat_signed_ENTIRE_native_slot_key_inverse (slot : LevelSlotSignature) :
    markedTowerStatSignedSlotNat (markedTowerStatSignedSlotEmbed slot)=slot := by
  cases slot
  rfl

theorem marked_tower_stat_signed_ENTIRE_level_key_no_aliases
    (first second : MarkedTowerRefinedSourceRawSignedLevelKey)
    (firstNonnegative : MarkedTowerRefinedSourceRawSignedNonnegative first)
    (secondNonnegative : MarkedTowerRefinedSourceRawSignedNonnegative second) :
    markedTowerStatSignedLevelNat first=markedTowerStatSignedLevelNat second ↔ first=second := by
  constructor
  · intro same
    exact (marked_tower_stat_signed_ENTIRE_level_key_inverses first firstNonnegative).symm.trans
      ((congrArg markedTowerStatSignedLevelEmbed same).trans (marked_tower_stat_signed_ENTIRE_level_key_inverses second secondNonnegative))
  · intro same
    exact congrArg markedTowerStatSignedLevelNat same

theorem marked_tower_stat_signed_ENTIRE_mapped_key_no_aliases
    (first second : MarkedTowerStatSignedSlot) (firstEligible : MarkedTowerStatSignedSlotEligible first)
    (secondEligible : MarkedTowerStatSignedSlotEligible second) :
    markedTowerStatSignedSlotNat first=markedTowerStatSignedSlotNat second ↔ first=second := by
  constructor
  · intro same
    exact (marked_tower_stat_signed_ENTIRE_slot_key_inverses first firstEligible.1).symm.trans
      ((congrArg markedTowerStatSignedSlotEmbed same).trans (marked_tower_stat_signed_ENTIRE_slot_key_inverses second secondEligible.1))
  · intro same
    exact congrArg markedTowerStatSignedSlotNat same

theorem marked_tower_stat_signed_ENTIRE_cold_mixed_history
    (K V : Type) (requests : List MarkedTowerStatSignedRequest) :
    ∃ run,markedTowerStatSignedHistorySource requests (markedTowerStatSignedCold K V)=.ok run ∧ MarkedTowerStatSignedModels run.2 ∧
      run.1.map Sigma.fst=requests ∧ ∀ row∈run.1,MarkedTowerStatSignedRequestNative K V row.1 row.2 :=
  marked_tower_stat_signed_ENTIRE_mixed_history requests (markedTowerStatSignedCold K V) (marked_tower_stat_signed_ENTIRE_cold_models K V)

/-- All three actual helper results, with their literal signed guards.
The full-profile stocks on the right already have the protected original
physical graph census; these are observations, never execution oracles. -/
def MarkedTowerStatSignedRequestCensus : (request : MarkedTowerStatSignedRequest) → MarkedTowerStatSignedRequestTable request → Prop
  | .level key,table => if MarkedTowerStatSignedLevelLegal key then
      (table.map Prod.fst).Nodup ∧ ∀ component observe,markedTowerStatTableObservation component table observe=
        weightedTableObservation (markedTowerRefinedPrunedColdValue key.1.toNat key.2.1.toNat key.2.2.1.toNat key.2.2.2)
          (markedTowerStatLevelObserve component observe)
    else table=[]
  | .layer key c,table => if MarkedTowerStatSignedLevelLegal key ∧ 0≤c ∧ c≤key.1 then
      (table.map Prod.fst).Nodup ∧ ∀ component observe,markedTowerStatTableObservation component table observe=
        weightedTableObservation (markedTowerStatUpperReferenceLayer key.1.toNat key.2.1.toNat key.2.2.1.toNat key.2.2.2 c.toNat)
          (markedTowerStatLevelObserve component observe)
    else table=[]
  | .mapped slot,table => if MarkedTowerStatSignedSlotEligible slot then
      (table.map Prod.fst).Nodup ∧ ∀ component observe,markedTowerStatTableObservation component table observe=
        weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue (markedTowerStatSignedSlotNat slot))
          (markedTowerStatMappedObserve component observe)
    else table=[]

theorem marked_tower_stat_signed_ENTIRE_request_original_census
    {K V : Type} (request : MarkedTowerStatSignedRequest) (table : MarkedTowerStatSignedRequestTable request)
    (native : MarkedTowerStatSignedRequestNative K V request table) : MarkedTowerStatSignedRequestCensus request table := by
  cases request with
  | level key =>
    by_cases legal : MarkedTowerStatSignedLevelLegal key
    · have nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative key := ⟨legal.1,legal.2.1,legal.2.2.1⟩
      have certificate : MarkedTowerStatNativeCertificate K V (.level (markedTowerStatSignedLevelNat key)) table := by
        simpa only [MarkedTowerStatSignedRequestNative,MarkedTowerStatSignedLevelNative,ite_eq_left nonnegative] using native
      have census := marked_tower_stat_native_ENTIRE_certificate_sound certificate
      simpa only [MarkedTowerStatSignedRequestCensus,ite_eq_left legal,MarkedTowerStatNativeCensus,markedTowerStatSignedLevelNat] using census
    · rw [MarkedTowerStatSignedRequestCensus,ite_eq_right legal]
      exact marked_tower_stat_signed_ENTIRE_invalid_level_native_empty key table legal native
  | layer key c =>
    by_cases legal : MarkedTowerStatSignedLevelLegal key ∧ 0≤c ∧ c≤key.1
    · have nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative key ∧ 0≤c :=
        ⟨⟨legal.1.1,legal.1.2.1,legal.1.2.2.1⟩,legal.2.1⟩
      have certificate : MarkedTowerStatNativeCertificate K V (.layer (markedTowerStatSignedLevelNat key) c.toNat) table := by
        simpa only [MarkedTowerStatSignedRequestNative,MarkedTowerStatSignedLayerNative,ite_eq_left nonnegative] using native
      have census := marked_tower_stat_native_ENTIRE_certificate_sound certificate
      have guard : key.2.1.toNat+key.2.2.1.toNat+bitValue key.2.2.2≤key.1.toNat ∧ c.toNat≤key.1.toNat := by
        unfold MarkedTowerStatSignedLevelLegal at legal
        omega
      rw [MarkedTowerStatSignedRequestCensus,ite_eq_left legal]
      exact ⟨census.1,census.2 guard⟩
    · rw [MarkedTowerStatSignedRequestCensus,ite_eq_right legal]
      exact marked_tower_stat_signed_ENTIRE_invalid_layer_native_empty key c table legal native
  | mapped slot =>
    by_cases eligible : MarkedTowerStatSignedSlotEligible slot
    · have certificate : MarkedTowerStatNativeCertificate K V (.mapped (markedTowerStatSignedSlotNat slot)) table := by
        simpa only [MarkedTowerStatSignedRequestNative,MarkedTowerStatSignedMappedNative,ite_eq_left eligible] using native
      have census := marked_tower_stat_native_ENTIRE_certificate_sound certificate
      rw [MarkedTowerStatSignedRequestCensus,ite_eq_left eligible]
      exact ⟨census.1,census.2 eligible.2⟩
    · rw [MarkedTowerStatSignedRequestCensus,ite_eq_right eligible]
      change @Eq (MarkedTowerStatTable MarkedTowerStatMappedKey) table []
      change MarkedTowerStatSignedMappedNative K V slot table at native
      simpa only [MarkedTowerStatSignedMappedNative,ite_eq_right eligible] using native

/-- ENTIRE mixed signed helper PROGRAM histories from cold, retaining
every requested key in order, actual threaded caches, original-domain
ALL3 observations and exact emptiness at every invalid signed guard. -/
theorem marked_tower_stat_signed_ENTIRE_cold_mixed_original_census
    (K V : Type) (requests : List MarkedTowerStatSignedRequest) :
    ∃ run,markedTowerStatSignedHistorySource requests (markedTowerStatSignedCold K V)=.ok run ∧ MarkedTowerStatSignedModels run.2 ∧
      run.1.map Sigma.fst=requests ∧ ∀ row∈run.1,MarkedTowerStatSignedRequestCensus row.1 row.2 := by
  obtain ⟨run,source,good,keys,natives⟩ := marked_tower_stat_signed_ENTIRE_cold_mixed_history K V requests
  exact ⟨run,source,good,keys,fun row member => marked_tower_stat_signed_ENTIRE_request_original_census row.1 row.2 (natives row member)⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The actual DP live-payload invariant forces an ORIGINAL physical
history at every stored key. No positivity of result triples is used. -/
theorem marked_tower_stat_history_ENTIRE_every_stored_key_original_witness
    {C F : Type} {cones : FiniteListing C} {frees : FiniteListing F} {focus : C → Option C} {ret : Option F}
    (state : MarkedTowerStatHistoryForwardState cones frees focus ret)
    (index : Fin (cones.elements.length+frees.elements.length+1))
    (entry : MarkedTowerStatStateKey×MarkedTowerStatStateValue) (member : entry∈state.layers index) :
    ∃ h : (state.stocks index).Index,(state.stocks index).keys h=entry.1 := by
  by_cases existsHistory : ∃ h : (state.stocks index).Index,(state.stocks index).keys h=entry.1
  · exact existsHistory
  · have empty : (markedTowerStatPhysicalKeyFiber (state.stocks index).listing (state.stocks index).keys entry.1).elements=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro h _
      exact existsHistory ⟨h.val,h.property⟩
    have payload := marked_tower_stat_moments_ENTIRE_stored_fiber_payload (state.stocks index).listing
      (state.stocks index).keys (state.stocks index).inputs (state.layers index)
      (state.valid index).1 (state.moments index) entry member
    have live := (state.valid index).2 entry member
    rw [payload,markedTowerStatPhysicalKeyFiberInput,empty] at live
    simp only [List.map_nil,markedTowerStatAggregateInputSum,markedTowerStatStateZero,markedTowerStatStateLive,
      ne_eq,not_true_eq_false,decide_false,Bool.false_or,Bool.false_eq_true] at live

theorem marked_tower_stat_original_graph_ENTIRE_no_return_free_support
    {F : Type} (frees : FiniteListing F) (value : LayerTrackedValues F)
    (shots : ∀ source,value.returnShots source=0) :
    (markedTowerStatOriginalGraphResultKey frees none value).2.2=0 := by
  let sources := layerRefinedProductionPhysicalSourceListing frees (none : Option F)
  let tag := layerRefinedProductionTrackedSourceTag (layerRefinedProductionPhysicalValues (none : Option F) value)
  have below : ∀ source,(markedTowerStatInputCategory (tag source)).val<2 := by
    intro source
    cases zero : decide (value.degree source.val=0) <;>
      simp only [tag,layerRefinedProductionTrackedSourceTag,layerRefinedProductionPhysicalValues,shots,
        ne_eq,not_true_eq_false,decide_false,markedTowerStatInputCategory,markedTowerStatCategoryIndex,zero,
        bitValue,Bool.not_false,Bool.not_true] <;> decide
  have absent : ∀ category : Fin 4,2≤category.val → markedTowerStatPhysicalInputCounts sources tag category=0 := by
    intro category high
    have empty : (tagFiberListing sources (fun source => markedTowerStatInputCategory (tag source)) category).elements=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro source _
      have low := below source.val
      have same : markedTowerStatInputCategory (tag source.val)=category := source.property
      have coordinate := congrArg Fin.val same
      omega
    exact congrArg List.length empty
  exact Nat.add_eq_zero_iff.mpr ⟨absent 2 (by decide),absent 3 (by decide)⟩

theorem marked_tower_stat_history_ENTIRE_no_return_terminal_key
    {C F : Type} (cones : FiniteListing C) (frees : FiniteListing F) {focus : C → Option C}
    (physical : MarkedTowerStatOriginalPhysicalHistory cones frees focus none)
    (terminal : markedTowerStatKeyTerminal cones (markedTowerStatPhysicalStateKey cones frees physical.plan physical.value)=true) :
    (markedTowerStatTerminalResultKey (markedTowerStatPhysicalStateKey cones frees physical.plan physical.value)).2.2=0 := by
  have shots : ∀ source,physical.value.returnShots source=0 := by
    intro source
    rw [physical.actual]
    change (match physical.plan.ret with | none => 0 | some r => layerPrefixReturnShotCount cones frees physical.plan physical.history source r)=0
    rw [physical.return_pin]
  rw [marked_tower_stat_future_ENTIRE_original_terminal_key cones frees physical.plan physical.value terminal,physical.return_pin]
  exact marked_tower_stat_original_graph_ENTIRE_no_return_free_support frees physical.value shots

theorem marked_tower_stat_result_ENTIRE_add_key_origin
    (key : MarkedTowerStatResultKey) (value : MarkedTowerStatResultValue) (scale : Int) (table : MarkedTowerStatResultTable) :
    ∀ found∈(markedTowerStatResultAdd key value scale table).map Prod.fst,found=key ∨ found∈table.map Prod.fst := by
  induction table with
  | nil => intro found member;simpa [markedTowerStatResultAdd] using member
  | cons head tail ih =>
    intro found member
    simp only [markedTowerStatResultAdd] at member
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

theorem marked_tower_stat_terminal_ENTIRE_actual_emission_key_origin
    {C : Type} (cones : FiniteListing C) (entries : MarkedTowerStatStateTable) (prior : MarkedTowerStatResultTable) :
    ∀ found∈(markedTowerStatTerminalResultEntryLoop cones entries prior).map Prod.fst,
      (∃ entry∈entries,markedTowerStatKeyTerminal cones entry.1=true ∧ markedTowerStatTerminalResultKey entry.1=found) ∨
        found∈prior.map Prod.fst := by
  induction entries generalizing prior with
  | nil => intro found member;exact Or.inr member
  | cons entry entries ih =>
    intro found member
    rw [markedTowerStatTerminalResultEntryLoop] at member
    by_cases terminal : markedTowerStatKeyTerminal cones entry.1=true
    · rw [ite_eq_left terminal] at member
      rcases ih _ found member with emitted | previous
      · obtain ⟨row,member,done,same⟩ := emitted
        exact Or.inl ⟨row,List.mem_cons_of_mem _ member,done,same⟩
      · rcases marked_tower_stat_result_ENTIRE_add_key_origin _ _ _ _ found previous with same | old
        · exact Or.inl ⟨entry,List.mem_cons_self,terminal,same.symm⟩
        · exact Or.inr old
    · rw [ite_eq_right terminal] at member
      rcases ih _ found member with emitted | old
      · obtain ⟨row,member,done,same⟩ := emitted
        exact Or.inl ⟨row,List.mem_cons_of_mem _ member,done,same⟩
      · exact Or.inr old

/-- EVERY actual native tree output key has no return-shooting free
coordinate when the physical return is absent. Zero triples are included. -/
theorem marked_tower_stat_tree_ENTIRE_native_no_return_key_support
    (input : MarkedTowerStatTreeInput) (absent : input.present=false) (helpers : MarkedTowerStatHelperContext) :
    ∀ key∈((input.nativeBody helpers).1.map Prod.fst),key.2.2=0 := by
  rcases input with ⟨c,physical,present,focus⟩
  change present=false at absent
  subst present
  let cones := finListing c
  let frees := finListing (physical+bitValue false)
  let plan := layerEmptyPrefixPlan focus (markedTowerStatTreeReturn physical false)
  let root := markedTowerStatWarmHistoryRoot cones frees plan rfl helpers
  let state := markedTowerStatHistoryForwardFold (finListing (cones.elements.length+frees.elements.length+1)).elements root
  let last := Fin.last (cones.elements.length+frees.elements.length)
  have whole := (marked_tower_stat_tree_ENTIRE_whole_result_dictionary root).2
  intro key member
  change key∈(markedTowerStatHistoryResultFold (finListing (cones.elements.length+frees.elements.length+1)).elements root []).2.map Prod.fst at member
  rw [whole] at member
  rcases marked_tower_stat_terminal_ENTIRE_actual_emission_key_origin cones (state.layers last) [] key member with emitted | old
  · obtain ⟨entry,member,terminal,same⟩ := emitted
    obtain ⟨h,coordinates⟩ := marked_tower_stat_history_ENTIRE_every_stored_key_original_witness state last entry member
    rw [←same,←coordinates]
    exact marked_tower_stat_history_ENTIRE_no_return_terminal_key cones frees ((state.stocks last).data h)
      (by change markedTowerStatKeyTerminal cones ((state.stocks last).keys h)=true;rw [coordinates];exact terminal)
  · cases old

theorem marked_tower_stat_tree_ENTIRE_cached_no_return_key_support
    (input : MarkedTowerStatTreeInput) (absent : input.present=false) (cache : MarkedTowerStatTreeContext) :
    ∀ key∈(markedTowerStatTreeCached input cache).1.map Prod.fst,key.2.2=0 := by
  obtain ⟨helpers,same⟩ := marked_tower_stat_tree_ENTIRE_cached_native_provenance input cache
  rw [same]
  exact marked_tower_stat_tree_ENTIRE_native_no_return_key_support input absent helpers

def MarkedTowerStatResultNoReturn (table : MarkedTowerStatResultTable) : Prop :=
  ∀ key∈table.map Prod.fst,key.2.2=0

def MarkedTowerStatGroupsNoReturn (groups : MarkedTowerStatShapeGroups) : Prop :=
  ∀ group∈groups,MarkedTowerStatResultNoReturn group.2

def MarkedTowerStatSolveNoReturn (table : MarkedTowerStatSolveTable) : Prop :=
  ∀ key∈table.map Prod.fst,key.2.2.2.2.2=0

theorem marked_tower_stat_shape_ENTIRE_rows_no_return
    (scale : Int) (table prior : MarkedTowerStatResultTable)
    (rows : MarkedTowerStatResultNoReturn table) (old : MarkedTowerStatResultNoReturn prior) :
    MarkedTowerStatResultNoReturn (markedTowerStatShapeRows scale table prior) := by
  induction table generalizing prior with
  | nil => exact old
  | cons entry entries ih =>
    apply ih _ (fun key member => rows key (List.mem_cons_of_mem _ member))
    intro key member
    rcases marked_tower_stat_result_ENTIRE_add_key_origin _ _ _ _ key member with equal | previous
    · rw [equal]
      exact rows entry.1 List.mem_cons_self
    · exact old key previous

theorem marked_tower_stat_shape_ENTIRE_group_add_no_return
    (counts : MarkedTowerRefinedSourceFourCounts) (scale : Int) (table : MarkedTowerStatResultTable)
    (rows : MarkedTowerStatResultNoReturn table) (groups : MarkedTowerStatShapeGroups) (old : MarkedTowerStatGroupsNoReturn groups) :
    MarkedTowerStatGroupsNoReturn (markedTowerStatShapeGroupAdd counts scale table groups) := by
  induction groups with
  | nil =>
    intro group member
    have same : group=(counts,markedTowerStatShapeRows scale table []) := by simpa only [markedTowerStatShapeGroupAdd,List.mem_singleton] using member
    rw [same]
    exact marked_tower_stat_shape_ENTIRE_rows_no_return scale table [] rows (by intro key member;cases member)
  | cons group groups ih =>
    intro found member
    rw [markedTowerStatShapeGroupAdd] at member
    by_cases same : group.1=counts
    · rw [ite_eq_left same] at member
      rcases List.mem_cons.mp member with equal | previous
      · rw [equal]
        exact marked_tower_stat_shape_ENTIRE_rows_no_return scale table group.2 rows (old group List.mem_cons_self)
      · exact old found (List.mem_cons_of_mem _ previous)
    · rw [ite_eq_right same] at member
      rcases List.mem_cons.mp member with equal | later
      · rw [equal]
        exact old group List.mem_cons_self
      · exact ih (fun g member => old g (List.mem_cons_of_mem _ member)) found later

theorem marked_tower_stat_shape_ENTIRE_cell_no_return
    {c : Nat} (code : MarkedTowerRefinedSourceLiteralShapeCode (c+1)) (physical : Nat) (cache : MarkedTowerStatTreeContext) :
    MarkedTowerStatResultNoReturn (markedTowerStatShapeCell code physical false cache).1.2.2.1 := by
  dsimp only [markedTowerStatShapeCell]
  exact marked_tower_stat_tree_ENTIRE_cached_no_return_key_support _ rfl _

theorem marked_tower_stat_shape_ENTIRE_loop_no_return
    (c physical : Nat) (codes : List (MarkedTowerRefinedSourceLiteralShapeCode (c+1)))
    (prior : MarkedTowerStatShapeGroups) (nlabel : Nat) (cache : MarkedTowerStatTreeContext)
    (old : MarkedTowerStatGroupsNoReturn prior) :
    MarkedTowerStatGroupsNoReturn (markedTowerStatShapeLoop c physical false codes prior nlabel cache).1.1 := by
  induction codes generalizing prior nlabel cache with
  | nil => exact old
  | cons code codes ih =>
    apply ih
    exact marked_tower_stat_shape_ENTIRE_group_add_no_return _ _ _
      (marked_tower_stat_shape_ENTIRE_cell_no_return code physical cache) prior old

theorem marked_tower_stat_shape_ENTIRE_engine_no_return
    (c physical : Nat) (cache : MarkedTowerStatTreeContext) :
    MarkedTowerStatGroupsNoReturn (markedTowerStatShapeGroupsEngine c physical false cache).1 := by
  by_cases zero : c=0
  · subst c
    intro group member
    simp only [markedTowerStatShapeGroupsEngine,ite_true,List.mem_singleton] at member
    rw [member]
    exact marked_tower_stat_tree_ENTIRE_cached_no_return_key_support _ rfl _
  · rw [markedTowerStatShapeGroupsEngine,ite_eq_right zero]
    dsimp only [markedTowerStatPositiveShapeGroups]
    exact marked_tower_stat_shape_ENTIRE_loop_no_return _ _ _ [] _ _ (by intro group member;cases member)

theorem marked_tower_stat_solve_ENTIRE_add_as_generic
    (key : MarkedTowerStatSolveKey) (value : MarkedTowerStatResultValue) (scale : Int) (table : MarkedTowerStatSolveTable) :
    markedTowerStatSolveAdd key value scale table=markedTowerStatTableAdd key value scale table := by
  induction table with
  | nil => rfl
  | cons entry entries ih =>
    by_cases same : entry.1=key <;> simp only [markedTowerStatSolveAdd,markedTowerStatTableAdd,same,ite_true,ite_false,ih]

theorem marked_tower_stat_solve_ENTIRE_rows_no_return
    (mask : Nat) (scale : Int) (table : MarkedTowerStatResultTable) (prior : MarkedTowerStatSolveTable)
    (rows : MarkedTowerStatResultNoReturn table) (old : MarkedTowerStatSolveNoReturn prior) :
    MarkedTowerStatSolveNoReturn (markedTowerStatSolveRows mask scale table prior) := by
  induction table generalizing prior with
  | nil => exact old
  | cons entry entries ih =>
    apply ih _ (fun key member => rows key (List.mem_cons_of_mem _ member))
    intro key member
    rw [marked_tower_stat_solve_ENTIRE_add_as_generic] at member
    rcases marked_tower_stat_upper_ENTIRE_add_support _ _ _ _ key member with equal | previous
    · rw [equal]
      exact rows entry.1 List.mem_cons_self
    · exact old key previous

theorem marked_tower_stat_solve_ENTIRE_masks_no_return
    (c allowed : Nat) (counts : MarkedTowerRefinedSourceFourCounts) (table : MarkedTowerStatResultTable)
    (masks : List Nat) (prior : MarkedTowerStatSolveTable)
    (rows : MarkedTowerStatResultNoReturn table) (old : MarkedTowerStatSolveNoReturn prior) :
    MarkedTowerStatSolveNoReturn (markedTowerStatSolveMasks c allowed counts table masks prior) := by
  induction masks generalizing prior with
  | nil => exact old
  | cons mask masks ih =>
    apply ih
    by_cases zero : markedTowerStatSolveMaskFactor c allowed counts mask=0
    · simpa only [ite_eq_left zero] using old
    · rw [ite_eq_right zero]
      exact marked_tower_stat_solve_ENTIRE_rows_no_return mask _ table prior rows old

theorem marked_tower_stat_solve_ENTIRE_groups_no_return
    (c allowed : Nat) (groups : MarkedTowerStatShapeGroups) (prior : MarkedTowerStatSolveTable) (cache : MarkedTowerStatTreeContext)
    (rows : MarkedTowerStatGroupsNoReturn groups) (old : MarkedTowerStatSolveNoReturn prior) :
    MarkedTowerStatSolveNoReturn (markedTowerStatSolveGroups c allowed groups prior cache).1 := by
  induction groups generalizing prior cache with
  | nil => exact old
  | cons group groups ih =>
    apply ih _ _ (fun g member => rows g (List.mem_cons_of_mem _ member))
    exact marked_tower_stat_solve_ENTIRE_masks_no_return c allowed group.1 group.2 _ prior (rows group List.mem_cons_self) old

theorem marked_tower_stat_solve_ENTIRE_native_DP_no_return
    (c ff allowed : Nat) (table : MarkedTowerStatSolveTable) (native : MarkedTowerStatFFDPNative (c,ff,allowed,false) table) :
    MarkedTowerStatSolveNoReturn table := by
  obtain ⟨physical,count,groups,groupNative,stock,same⟩ := native
  obtain ⟨other,count,groupStock,exactGroups⟩ := groupNative
  rw [same]
  apply marked_tower_stat_solve_ENTIRE_groups_no_return c allowed groups [] stock _ (by intro key member;cases member)
  rw [exactGroups]
  exact marked_tower_stat_shape_ENTIRE_engine_no_return c other groupStock

theorem marked_tower_stat_C0_ENTIRE_add_as_generic
    (key : MarkedTowerStatC0Key) (value : MarkedTowerStatResultValue) (table : MarkedTowerStatC0Table) :
    markedTowerStatC0Add key value table=markedTowerStatTableAdd key value 1 table := by
  induction table with
  | nil => rfl
  | cons entry entries ih =>
    by_cases same : entry.1=key <;> simp only [markedTowerStatC0Add,markedTowerStatTableAdd,same,ite_true,ite_false,ih]

theorem marked_tower_stat_C0_ENTIRE_entries_no_return
    (table : MarkedTowerStatResultTable) (prior : MarkedTowerStatC0Table)
    (rows : MarkedTowerStatResultNoReturn table) (old : MarkedTowerStatSolveNoReturn prior) :
    MarkedTowerStatSolveNoReturn (markedTowerStatC0Entries table prior) := by
  induction table generalizing prior with
  | nil => exact old
  | cons entry entries ih =>
    apply ih _ (fun key member => rows key (List.mem_cons_of_mem _ member))
    intro key member
    rw [marked_tower_stat_C0_ENTIRE_add_as_generic] at member
    rcases marked_tower_stat_upper_ENTIRE_add_support _ _ _ _ key member with equal | previous
    · rw [equal]
      exact rows entry.1 List.mem_cons_self
    · exact old key previous

theorem marked_tower_stat_C0_ENTIRE_cached_no_return
    (physical : Nat) (cache : MarkedTowerStatTreeContext) : MarkedTowerStatSolveNoReturn (markedTowerStatC0Cached physical false cache).1 := by
  cases found : markedTowerSourceMemoFind (physical+bitValue false,false) cache.zeroCones with
  | some table =>
    obtain ⟨other,present,same,helpers,exactTable⟩ := marked_tower_source_memo_ENTIRE_find _ _ _ cache.zeroModels table found
    have absent : present=false := congrArg Prod.snd same
    subst present
    simp only [markedTowerStatC0Cached,found]
    rw [exactTable]
    exact marked_tower_stat_C0_ENTIRE_entries_no_return _ []
      (marked_tower_stat_tree_ENTIRE_native_no_return_key_support _ rfl helpers) (by intro key member;cases member)
  | none =>
    simp only [markedTowerStatC0Cached,found]
    exact marked_tower_stat_C0_ENTIRE_entries_no_return _ []
      (marked_tower_stat_tree_ENTIRE_cached_no_return_key_support _ rfl cache) (by intro key member;cases member)

/-- The actual unified statistical solve, INCLUDING cached historical
DP/groups and the separate zero LRU, retains every no-return key law. -/
theorem marked_tower_modes_ENTIRE_stat_source_no_return_key_support
    {K V : Type} (c ff allowed : Nat) (cache : MarkedTowerModesContext K V)
    (run : MarkedTowerModesDPValue V×MarkedTowerModesContext K V)
    (execution : markedTowerModesSource false true c ff allowed false cache=.ok run) :
    ∃ table,run.1=.inr (.dp table) ∧ MarkedTowerStatSolveNoReturn table := by
  by_cases zero : c=0
  · subst c
    by_cases mask : allowed=0
    · subst allowed
      have normalized := marked_tower_stat_raw_FF_ENTIRE_c0_cached_normalized ff false cache.stock
      simp only [bitValue,Nat.add_zero] at normalized
      simp only [markedTowerModesSource,ite_true,normalized] at execution
      have same := Except.ok.inj execution
      rw [←same]
      exact ⟨_,rfl,marked_tower_stat_C0_ENTIRE_cached_no_return ff cache.stock⟩
    · simp only [markedTowerModesSource,ite_true,ite_eq_right mask] at execution
      cases execution
  · have actual : markedTowerModesDPCached .stat c ff allowed false cache=.ok run := by
      simpa only [markedTowerModesSource,ite_eq_right zero] using execution
    have native := marked_tower_modes_ENTIRE_DP_native .stat c ff allowed false cache run actual
    obtain ⟨table,same,proof⟩ := native.2
    exact ⟨table,same,marked_tower_stat_solve_ENTIRE_native_DP_no_return c ff allowed table proof⟩

def MarkedTowerStatLevelKeyNoReturn (key : MarkedTowerStatLevelKey) : Prop :=
  key.2.1=0 ∧ key.2.2.2.1=0 ∧ key.2.2.2.2.2=0

def MarkedTowerStatMappedKeyNoReturn (key : MarkedTowerStatMappedKey) : Prop := key.2.1=0 ∧ key.2.2.2=0

def MarkedTowerStatLevelNoReturn (table : MarkedTowerStatTable MarkedTowerStatLevelKey) : Prop :=
  ∀ key∈table.map Prod.fst,MarkedTowerStatLevelKeyNoReturn key

def MarkedTowerStatMappedNoReturn (table : MarkedTowerStatTable MarkedTowerStatMappedKey) : Prop :=
  ∀ key∈table.map Prod.fst,MarkedTowerStatMappedKeyNoReturn key

theorem marked_tower_stat_table_ENTIRE_add_preserves_support
    {A : Type} (test : A → Prop) (key : A) (value : MarkedTowerStatResultValue) (scale : Int) (prior : MarkedTowerStatTable A)
    (new : test key) (old : ∀ k∈prior.map Prod.fst,test k) :
    ∀ k∈(markedTowerStatTableAdd key value scale prior).map Prod.fst,test k := by
  intro k member
  rcases marked_tower_stat_upper_ENTIRE_add_support key value scale prior k member with same | previous
  · exact same ▸ new
  · exact old k previous

theorem marked_tower_stat_mapped_ENTIRE_output_no_return
    (color : LevelSlotRootColor) (key : MarkedTowerStatLevelKey) (bit : Nat) (valid : MarkedTowerStatLevelKeyNoReturn key) :
    MarkedTowerStatMappedKeyNoReturn (markedTowerStatMappedOutputKey color key bit) := by
  cases color <;> simp only [MarkedTowerStatMappedKeyNoReturn,markedTowerStatMappedOutputKey,valid.1,valid.2.1,valid.2.2,
    ite_true,Nat.add_zero,and_true]

theorem marked_tower_stat_mapped_ENTIRE_bits_no_return
    (color : LevelSlotRootColor) (key : MarkedTowerStatLevelKey) (value : MarkedTowerStatResultValue) (bits : List Nat)
    (prior : MarkedTowerStatTable MarkedTowerStatMappedKey) (valid : MarkedTowerStatLevelKeyNoReturn key)
    (old : MarkedTowerStatMappedNoReturn prior) : MarkedTowerStatMappedNoReturn (markedTowerStatMappedBits color key value bits prior) := by
  induction bits generalizing prior with
  | nil => exact old
  | cons bit bits ih =>
    apply ih
    exact marked_tower_stat_table_ENTIRE_add_preserves_support _ _ _ _ prior
      (marked_tower_stat_mapped_ENTIRE_output_no_return color key bit valid) old

theorem marked_tower_stat_mapped_ENTIRE_rows_no_return
    (color : LevelSlotRootColor) (table : MarkedTowerStatTable MarkedTowerStatLevelKey) (prior : MarkedTowerStatTable MarkedTowerStatMappedKey)
    (valid : MarkedTowerStatLevelNoReturn table) (old : MarkedTowerStatMappedNoReturn prior) :
    MarkedTowerStatMappedNoReturn (markedTowerStatMappedRows color table prior) := by
  induction table generalizing prior with
  | nil => exact old
  | cons entry entries ih =>
    apply ih _ (fun key member => valid key (List.mem_cons_of_mem _ member))
    exact marked_tower_stat_mapped_ENTIRE_bits_no_return color entry.1 entry.2 _ prior (valid _ List.mem_cons_self) old

theorem marked_tower_stat_product_ENTIRE_right_no_return
    (left : MarkedTowerStatMappedKey×MarkedTowerStatResultValue) (right prior : MarkedTowerStatTable MarkedTowerStatMappedKey)
    (leftValid : MarkedTowerStatMappedKeyNoReturn left.1) (rightValid : MarkedTowerStatMappedNoReturn right)
    (old : MarkedTowerStatMappedNoReturn prior) : MarkedTowerStatMappedNoReturn (markedTowerStatMappedProductRight left right prior) := by
  induction right generalizing prior with
  | nil => exact old
  | cons entry entries ih =>
    apply ih _ (fun key member => rightValid key (List.mem_cons_of_mem _ member))
    apply marked_tower_stat_table_ENTIRE_add_preserves_support _ _ _ _ prior _ old
    have valid := rightValid entry.1 List.mem_cons_self
    exact ⟨by simp only [markedTowerStatMappedProductKey,leftValid.1,valid.1,Nat.add_zero],
      by simp only [markedTowerStatMappedProductKey,leftValid.2,valid.2,Nat.add_zero]⟩

theorem marked_tower_stat_product_ENTIRE_left_no_return
    (right left prior : MarkedTowerStatTable MarkedTowerStatMappedKey)
    (rightValid : MarkedTowerStatMappedNoReturn right) (leftValid : MarkedTowerStatMappedNoReturn left)
    (old : MarkedTowerStatMappedNoReturn prior) : MarkedTowerStatMappedNoReturn (markedTowerStatMappedProductLeft right left prior) := by
  induction left generalizing prior with
  | nil => exact old
  | cons entry entries ih =>
    apply ih _ (fun key member => leftValid key (List.mem_cons_of_mem _ member))
    exact marked_tower_stat_product_ENTIRE_right_no_return entry right prior (leftValid _ List.mem_cons_self) rightValid old

theorem marked_tower_stat_product_ENTIRE_run_no_return
    (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey))
    (valid : ∀ table∈slots,MarkedTowerStatMappedNoReturn table) : MarkedTowerStatMappedNoReturn (markedTowerStatMappedProductRun slots) := by
  have fold : ∀ prior,MarkedTowerStatMappedNoReturn prior → MarkedTowerStatMappedNoReturn (slots.foldl markedTowerStatMappedProductStep prior) := by
    induction slots with
    | nil => intro prior good;exact good
    | cons table tables ih =>
      intro prior good
      apply ih (fun table member => valid table (List.mem_cons_of_mem _ member))
      exact marked_tower_stat_product_ENTIRE_left_no_return table prior [] (valid table List.mem_cons_self) good (by intro key member;cases member)
  apply fold
  intro key member
  have same : key=([],0,0,0) := by simpa only [List.map_cons,List.map_nil,List.mem_singleton] using member
  rw [same]
  exact ⟨rfl,rfl⟩

theorem marked_tower_stat_leaf_ENTIRE_slots_no_return
    (assembly : MarkedTowerStatSolveKey×MarkedTowerStatResultValue) (scale : Int)
    (slots : MarkedTowerStatTable MarkedTowerStatMappedKey) (prior : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (assemblyValid : assembly.1.2.2.2.2.2=0) (slotsValid : MarkedTowerStatMappedNoReturn slots) (old : MarkedTowerStatLevelNoReturn prior) :
    MarkedTowerStatLevelNoReturn (markedTowerStatLeafSlots false assembly scale slots prior) := by
  induction slots generalizing prior with
  | nil => exact old
  | cons entry entries ih =>
    apply ih _ (fun key member => slotsValid key (List.mem_cons_of_mem _ member))
    apply marked_tower_stat_table_ENTIRE_add_preserves_support _ _ _ _ prior _ old
    have valid := slotsValid entry.1 List.mem_cons_self
    exact ⟨rfl,valid.1,by simp only [markedTowerStatLeafKey,valid.2,assemblyValid,Nat.add_zero]⟩

theorem marked_tower_stat_leaf_ENTIRE_rows_no_return
    (required : Nat) (slots : MarkedTowerStatTable MarkedTowerStatMappedKey) (scale : Int)
    (assembly : MarkedTowerStatSolveTable) (prior : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (slotsValid : MarkedTowerStatMappedNoReturn slots) (assemblyValid : MarkedTowerStatSolveNoReturn assembly) (old : MarkedTowerStatLevelNoReturn prior) :
    MarkedTowerStatLevelNoReturn (markedTowerStatLeafRows required false slots scale assembly prior) := by
  induction assembly generalizing prior with
  | nil => exact old
  | cons entry entries ih =>
    apply ih _ (fun key member => assemblyValid key (List.mem_cons_of_mem _ member))
    by_cases accepted : MarkedTowerStatLeafAccepted required false entry.1
    · rw [ite_eq_left accepted]
      exact marked_tower_stat_leaf_ENTIRE_slots_no_return entry scale slots prior (assemblyValid _ List.mem_cons_self) slotsValid old
    · rw [ite_eq_right accepted]
      exact old

theorem marked_tower_stat_leaf_ENTIRE_source_no_return
    {K V : Type} (c ff allowed required : Nat) (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey))
    (valid : ∀ table∈slots,MarkedTowerStatMappedNoReturn table) (scale : Int) (prior : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (old : MarkedTowerStatLevelNoReturn prior) (cache : MarkedTowerModesContext K V)
    (run : MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerModesContext K V)
    (source : markedTowerStatLeafSource c ff allowed required false slots scale prior cache=.ok run) : MarkedTowerStatLevelNoReturn run.1 := by
  obtain ⟨assembly,execution,table,census⟩ := marked_tower_stat_leaf_ENTIRE_source_schedule c ff allowed required false slots scale prior cache run source
  obtain ⟨actual,same,good⟩ := marked_tower_modes_ENTIRE_stat_source_no_return_key_support c ff allowed cache (.inr (.dp assembly),run.2) execution
  have equal : assembly=actual := by cases same;rfl
  rw [←equal] at good
  rw [table]
  exact marked_tower_stat_leaf_ENTIRE_rows_no_return required _ scale assembly prior (marked_tower_stat_product_ENTIRE_run_no_return slots valid) good old

theorem marked_tower_stat_state_flatMap_ENTIRE_support
    {A B Cache : Type} (models : Cache → Prop) (test : B → Prop)
    (visit : A → Cache → Except MarkedTowerStatRawFFError (List B×Cache)) (xs : List A)
    (correct : ∀ a∈xs,∀ cache,models cache → ∃ run,visit a cache=.ok run ∧
      (∀ b∈run.1,test b) ∧ models run.2) (cache : Cache) (valid : models cache) :
    ∃ run,markedTowerStatStateFlatMap visit xs cache=.ok run ∧ (∀ b∈run.1,test b) ∧ models run.2 := by
  induction xs generalizing cache with
  | nil => exact ⟨([],cache),rfl,(by intro b member;cases member),valid⟩
  | cons a xs ih =>
    obtain ⟨first,source,firstGood,firstModels⟩ := correct a List.mem_cons_self cache valid
    obtain ⟨later,rest,laterGood,laterModels⟩ := ih (fun b member => correct b (List.mem_cons_of_mem _ member)) first.2 firstModels
    refine ⟨(first.1++later.1,later.2),?_,?_,laterModels⟩
    · simp only [markedTowerStatStateFlatMap,source,rest]
    · intro b member
      exact (List.mem_append.mp member).elim (firstGood b) (laterGood b)

theorem marked_tower_stat_upper_DFS_ENTIRE_no_return_support
    {K V : Type} (bound : Nat) (models : MarkedTowerStatUpperMemo → Prop)
    (query : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (calls : ∀ signature,0<signature.size → signature.size-1<bound → MarkedTowerStatSlotEligible signature → signature.absorbed=false →
      ∀ current,models current.memo → ∃ run,query signature current=.ok run ∧ MarkedTowerStatMappedNoReturn run.1 ∧ models run.2.memo)
    (left size mu chi phi : Nat) (previous : Option LevelSlotSignature) (chosen : List LevelSlotSignature)
    (slots : List (MarkedTowerStatTable MarkedTowerStatMappedKey)) (sizeBound : size≤bound)
    (slotsValid : ∀ table∈slots,MarkedTowerStatMappedNoReturn table)
    (cache : MarkedTowerStatUpperContext K V) (valid : models cache.memo) :
    ∃ run,markedTowerStatUpperDFS query left size mu chi phi false previous chosen slots cache=.ok run ∧
      (∀ leaf∈run.1,MarkedTowerStatLevelNoReturn leaf.2) ∧ models run.2.memo := by
  induction left generalizing size mu chi phi previous chosen slots cache with
  | zero =>
    by_cases terminal : mu=0 ∧ chi=0 ∧ size-bitValue false=phi
    · obtain ⟨run,source⟩ := marked_tower_stat_upper_leaf_ENTIRE_success chosen size false (Nat.zero_le _) slots cache
      have schedule := marked_tower_stat_upper_leaf_ENTIRE_native_schedule chosen size false slots cache run source
      have good := marked_tower_stat_leaf_ENTIRE_source_no_return _ _ _ _ slots slotsValid 1 []
        (by intro key member;cases member) cache.source (run.1,run.2.source) schedule.2
      refine ⟨([(chosen,run.1)],run.2),?_,?_,?_⟩
      · rw [markedTowerStatUpperDFS,ite_eq_left terminal,source]
      · intro leaf member
        have same : leaf=(chosen,run.1) := by simpa only [List.mem_singleton] using member
        rw [same]
        exact good
      · rw [schedule.1]
        exact valid
    · exact ⟨([],cache),(by rw [markedTowerStatUpperDFS,ite_eq_right terminal]),(by intro leaf member;cases member),valid⟩
  | succ left ih =>
    let steps := markedTowerLevelLiteralSourceSteps size mu chi phi false previous
    let visit : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
        (List MarkedTowerStatExecutedLeaf×MarkedTowerStatUpperContext K V) := fun signature current =>
      match query signature current with
      | .error payload => .error payload
      | .ok queried => if queried.1=[] then .ok ([],queried.2) else
          markedTowerStatUpperDFS query left (size-signature.size) (mu-signature.markCount) (chi-signature.childCount)
            (phi-levelSlotSignatureFiller signature) (markedTowerLevelRemainingReturn false signature.absorbed)
            (some signature) (chosen++[signature]) (slots++[queried.1]) queried.2
    have visits : ∀ signature∈steps,∀ current : MarkedTowerStatUpperContext K V,models current.memo → ∃ run,
        visit signature current=.ok run ∧ (∀ leaf∈run.1,MarkedTowerStatLevelNoReturn leaf.2) ∧ models run.2.memo := by
      intro signature member current good
      have step := (marked_tower_level_literal_slot_types_ENTIRE_membership size mu chi false signature).mp (List.mem_filter.mp member).1
      have smaller : signature.size-1<bound := by omega
      have absent : signature.absorbed=false := by
        have flag := step.2.2.2.2.2.1
        cases equality : signature.absorbed <;> simp only [equality,bitValue] at * <;> omega
      obtain ⟨queried,source,support,nextModels⟩ := calls signature step.1 smaller
        (marked_tower_stat_slot_ENTIRE_source_eligible size mu chi phi false previous signature member) absent current good
      dsimp only [visit]
      rw [source]
      dsimp only
      by_cases empty : queried.1=[]
      · rw [ite_eq_left empty]
        exact ⟨([],queried.2),rfl,(by intro leaf member;cases member),nextModels⟩
      · rw [ite_eq_right empty]
        have nextSlots : ∀ table∈slots++[queried.1],MarkedTowerStatMappedNoReturn table := by
          intro table member
          rcases List.mem_append.mp member with old | new
          · exact slotsValid table old
          · have same : table=queried.1 := by simpa only [List.mem_singleton] using new
            rw [same]
            exact support
        have remaining : markedTowerLevelRemainingReturn false signature.absorbed=false := rfl
        rw [remaining]
        exact ih (size-signature.size) (mu-signature.markCount) (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
          (some signature) (chosen++[signature]) (slots++[queried.1]) (by omega) nextSlots queried.2 nextModels
    exact marked_tower_stat_state_flatMap_ENTIRE_support (fun current : MarkedTowerStatUpperContext K V => models current.memo)
      (fun leaf : MarkedTowerStatExecutedLeaf => MarkedTowerStatLevelNoReturn leaf.2) visit steps visits cache valid

theorem marked_tower_stat_table_ENTIRE_accumulate_preserves_support
    {A : Type} (test : A → Prop) (scale : Int) (rows prior : MarkedTowerStatTable A)
    (rowsValid : ∀ key∈rows.map Prod.fst,test key) (old : ∀ key∈prior.map Prod.fst,test key) :
    ∀ key∈(markedTowerStatTableAccumulate scale rows prior).map Prod.fst,test key := by
  induction rows generalizing prior with
  | nil => exact old
  | cons entry entries ih =>
    apply ih _ (fun key member => rowsValid key (List.mem_cons_of_mem _ member))
    exact marked_tower_stat_table_ENTIRE_add_preserves_support test entry.1 entry.2 scale prior (rowsValid _ List.mem_cons_self) old

theorem marked_tower_stat_upper_leaves_ENTIRE_no_return
    (coefficient : List LevelSlotSignature → Int) (leaves : List MarkedTowerStatExecutedLeaf) (prior : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (leavesValid : ∀ leaf∈leaves,MarkedTowerStatLevelNoReturn leaf.2) (old : MarkedTowerStatLevelNoReturn prior) :
    MarkedTowerStatLevelNoReturn (markedTowerStatLeafAccumulate coefficient leaves prior) := by
  induction leaves generalizing prior with
  | nil => exact old
  | cons leaf leaves ih =>
    apply ih _ (fun other member => leavesValid other (List.mem_cons_of_mem _ member))
    exact marked_tower_stat_table_ENTIRE_accumulate_preserves_support _ _ leaf.2 prior (leavesValid _ List.mem_cons_self) old

theorem marked_tower_stat_upper_divide_ENTIRE_no_return
    (d : Int) (rows prior result : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (rowsValid : MarkedTowerStatLevelNoReturn rows) (old : MarkedTowerStatLevelNoReturn prior)
    (source : markedTowerStatUpperDivideRows d rows prior=.ok result) : MarkedTowerStatLevelNoReturn result := by
  induction rows generalizing prior with
  | nil => have same := Except.ok.inj source;rw [←same];exact old
  | cons entry entries ih =>
    dsimp only [markedTowerStatUpperDivideRows] at source
    split at source
    next divisible =>
      apply ih _ (fun key member => rowsValid key (List.mem_cons_of_mem _ member)) _ source
      exact marked_tower_stat_table_ENTIRE_add_preserves_support _ _ _ _ prior (rowsValid _ List.mem_cons_self) old
    next rejected => cases source

theorem marked_tower_stat_upper_native_layer_ENTIRE_no_return
    {K V : Type} (size mu chi c : Nat) (models : MarkedTowerStatUpperMemo → Prop)
    (query : LevelSlotSignature → MarkedTowerStatUpperContext K V → Except MarkedTowerStatRawFFError
      (MarkedTowerStatTable MarkedTowerStatMappedKey×MarkedTowerStatUpperContext K V))
    (calls : ∀ signature,0<signature.size → signature.size-1<size → MarkedTowerStatSlotEligible signature → signature.absorbed=false →
      ∀ current,models current.memo → ∃ run,query signature current=.ok run ∧ MarkedTowerStatMappedNoReturn run.1 ∧ models run.2.memo)
    (cache : MarkedTowerStatUpperContext K V) (valid : models cache.memo)
    (run : MarkedTowerStatTable MarkedTowerStatLevelKey×MarkedTowerStatUpperContext K V)
    (source : markedTowerStatUpperNativeLayer query size mu chi false c cache=.ok run) : MarkedTowerStatLevelNoReturn run.1 := by
  by_cases legal : mu+chi+bitValue false≤size ∧ c≤size
  · obtain ⟨dfs,execution,support,good⟩ := marked_tower_stat_upper_DFS_ENTIRE_no_return_support size models query calls
      c size mu chi (size-mu-chi-bitValue false) none [] [] (Nat.le_refl _) (by intro table member;cases member) cache valid
    have numerator : markedTowerStatUpperTmp query size mu chi false c cache=
        .ok (markedTowerStatLeafAccumulate (markedTowerStatUpperLeafCoefficient size mu chi false c) dfs.1 [],dfs.2) := by
      rw [markedTowerStatUpperTmp,ite_eq_left legal,execution]
    rw [marked_tower_stat_upper_native_layer_ENTIRE_literal_execution,markedTowerStatUpperLayer,numerator] at source
    dsimp only at source
    split at source
    next rejected failed => cases source
    next table divided =>
      have same := Except.ok.inj source
      rw [←same]
      exact marked_tower_stat_upper_divide_ENTIRE_no_return _ _ [] table
        (marked_tower_stat_upper_leaves_ENTIRE_no_return _ dfs.1 [] support (by intro key member;cases member))
        (by intro key member;cases member) divided
  · have empty := marked_tower_stat_upper_native_layer_ENTIRE_invalid_empty query size mu chi false c cache legal
    have same := Except.ok.inj (empty.symm.trans source)
    rw [←same]
    intro key member
    cases member

theorem marked_tower_stat_upper_level_loop_ENTIRE_no_return
    {K V : Type} (query : MarkedTowerStatUpperLayerQuery K V) (size mu chi : Nat)
    (models : MarkedTowerStatUpperMemo → Prop) (cs : List (Fin (size+1)))
    (calls : ∀ c∈cs,∀ current,models current.memo → ∃ run,query size mu chi false c.val current=.ok run ∧
      MarkedTowerStatLevelNoReturn run.1 ∧ models run.2.memo)
    (prior : MarkedTowerStatTable MarkedTowerStatLevelKey) (old : MarkedTowerStatLevelNoReturn prior)
    (cache : MarkedTowerStatUpperContext K V) (valid : models cache.memo) :
    ∃ run,markedTowerStatUpperLevelLoop query size mu chi false cs prior cache=.ok run ∧ MarkedTowerStatLevelNoReturn run.1 ∧ models run.2.memo := by
  induction cs generalizing prior cache with
  | nil => exact ⟨(prior,cache),rfl,old,valid⟩
  | cons c cs ih =>
    obtain ⟨first,source,firstSupport,firstModels⟩ := calls c List.mem_cons_self cache valid
    obtain ⟨later,rest,laterSupport,laterModels⟩ := ih (fun d member => calls d (List.mem_cons_of_mem _ member))
      (markedTowerStatTableAccumulate 1 first.1 prior)
      (marked_tower_stat_table_ENTIRE_accumulate_preserves_support _ 1 first.1 prior firstSupport old) first.2 firstModels
    exact ⟨later,by rw [markedTowerStatUpperLevelLoop,source];exact rest,laterSupport,laterModels⟩

def MarkedTowerStatNativeNoReturn : (request : MarkedTowerStatNativeRequest) → MarkedTowerStatNativeTable request → Prop
  | .level key,table => key.2.2.2=false → MarkedTowerStatLevelNoReturn table
  | .layer key _,table => key.2.2.2=false → MarkedTowerStatLevelNoReturn table
  | .mapped signature,table => signature.absorbed=false → MarkedTowerStatMappedNoReturn table

/-- Native historical execution certificates imply support of EVERY
actual stored key, independently of its mass/moment payload. -/
theorem marked_tower_stat_native_ENTIRE_certificate_no_return_support
    {K V : Type} {request : MarkedTowerStatNativeRequest} {table : MarkedTowerStatNativeTable request}
    (native : MarkedTowerStatNativeCertificate K V request table) : MarkedTowerStatNativeNoReturn request table := by
  induction native with
  | mapped query signature eligible before run execution child ih =>
    intro absent
    exact marked_tower_stat_mapped_ENTIRE_rows_no_return signature.rootColor run.1 [] (ih absent) (by intro key member;cases member)
  | layer key c legal query models runs calls children stable before after valid table execution ih =>
    rcases key with ⟨size,mu,chi,present⟩
    intro absent
    change present=false at absent
    subst present
    apply marked_tower_stat_upper_native_layer_ENTIRE_no_return size mu chi c models query _ before valid (table,after) execution
    intro signature positive smaller eligible absent current good
    exact ⟨runs signature positive smaller eligible current good,calls signature positive smaller eligible current good,
      ih signature positive smaller eligible current good absent,stable signature positive smaller eligible current good⟩
  | level key legal query models runs calls children stable before after valid table execution ih =>
    rcases key with ⟨size,mu,chi,present⟩
    intro absent
    change present=false at absent
    subst present
    have layerCalls : ∀ c∈(finListing (size+1)).elements,∀ current,models current.memo → ∃ run,
        query size mu chi false c.val current=.ok run ∧ MarkedTowerStatLevelNoReturn run.1 ∧ models run.2.memo := by
      intro c member current good
      exact ⟨runs c current good,calls c current good,ih c current good rfl,stable c current good⟩
    obtain ⟨run,source,support,good⟩ := marked_tower_stat_upper_level_loop_ENTIRE_no_return query size mu chi models
      (finListing (size+1)).elements layerCalls [] (by intro key member;cases member) before valid
    have literal : markedTowerStatUpperLevelLoop query size mu chi false (finListing (size+1)).elements [] before=.ok (table,after) := by
      simpa only [markedTowerStatUpperLevelBody,ite_eq_left legal] using execution
    have same := Except.ok.inj (source.symm.trans literal)
    rw [same] at support
    exact support
  | invalidLayer key c invalid => intro absent key member;cases member
  | invalidLevel key invalid => intro absent key member;cases member

theorem marked_tower_stat_signed_ENTIRE_layer_native_no_return
    {K V : Type} (key : MarkedTowerRefinedSourceRawSignedLevelKey) (c : Int) (absent : key.2.2.2=false)
    (table : MarkedTowerStatTable MarkedTowerStatLevelKey) (native : MarkedTowerStatSignedLayerNative K V key c table) :
    MarkedTowerStatLevelNoReturn table := by
  by_cases nonnegative : MarkedTowerRefinedSourceRawSignedNonnegative key ∧ 0≤c
  · have certificate : MarkedTowerStatNativeCertificate K V (.layer (markedTowerStatSignedLevelNat key) c.toNat) table := by
      simpa only [MarkedTowerStatSignedLayerNative,ite_eq_left nonnegative] using native
    exact marked_tower_stat_native_ENTIRE_certificate_no_return_support certificate absent
  · have empty : table=[] := by simpa only [MarkedTowerStatSignedLayerNative,ite_eq_right nonnegative] using native
    rw [empty]
    intro key member
    cases member

/-- ALL signed child-count layers, including invalid/negative keys and
arbitrary certified warm histories, satisfy the actual R-row assertions. -/
theorem marked_tower_stat_signed_ENTIRE_actual_no_return_layer_assertions
    {K V : Type} (key : MarkedTowerRefinedSourceRawSignedLevelKey) (c : Int) (absent : key.2.2.2=false)
    (cache : MarkedTowerStatSignedContext K V) (models : MarkedTowerStatSignedModels cache) :
    ∃ run,markedTowerStatSignedLayerSource key c cache=.ok run ∧ MarkedTowerStatSignedLayerNative K V key c run.1 ∧
      MarkedTowerStatSignedModels run.2 ∧ ∀ row∈run.1,row.1.2.1=0 ∧ row.1.2.2.2.1=0 ∧ row.1.2.2.2.2.2=0 := by
  obtain ⟨run,source,native,good⟩ := marked_tower_stat_signed_ENTIRE_layer_source key c cache models
  have support := marked_tower_stat_signed_ENTIRE_layer_native_no_return key c absent run.1 native
  exact ⟨run,source,native,good,fun row member => support row.1 (List.mem_map.mpr ⟨row,member,rfl⟩)⟩

abbrev MarkedTowerStatOrbitRawKey := Int×Int×Int×Int
abbrev MarkedTowerStatMOrbitKey := Nat×List (Nat×Nat)×Nat×Nat
abbrev MarkedTowerStatROrbitKey := List Nat
abbrev MarkedTowerStatOrbitError := MarkedTowerStatUpperError ⊕ Unit

def markedTowerStatOrbitMInput (key : MarkedTowerStatOrbitRawKey) : MarkedTowerRefinedSourceRawSignedLevelKey :=
  (key.1,key.2.2.1,key.2.1,true)

def markedTowerStatOrbitRInput (key : MarkedTowerStatOrbitRawKey) : MarkedTowerRefinedSourceRawSignedLevelKey :=
  (key.1-1,key.2.2.1,key.2.1,false)

def markedTowerStatOrbitMProject (key : MarkedTowerStatLevelKey) : MarkedTowerStatMOrbitKey :=
  (key.2.2.2.1+key.2.1,key.2.2.1.mergeSort markedTowerStatChildLE,key.2.2.2.2.1,key.2.2.2.2.2)

def markedTowerStatOrbitRProject (key : MarkedTowerStatLevelKey) : MarkedTowerStatROrbitKey :=
  (key.2.2.1.map Prod.fst).mergeSort (fun a b => decide (a≤b))

/-- Literal ordered .items traversal and triple dictionary addition. -/
noncomputable def markedTowerStatOrbitRows {A B : Type} (project : A → B) :
    MarkedTowerStatTable A → MarkedTowerStatTable B → MarkedTowerStatTable B
  | [],prior => prior
  | entry::entries,prior => markedTowerStatOrbitRows project entries (markedTowerStatTableAdd (project entry.1) entry.2 1 prior)

noncomputable def markedTowerStatOrbitRRows : MarkedTowerStatTable MarkedTowerStatLevelKey →
    MarkedTowerStatTable MarkedTowerStatROrbitKey → Except MarkedTowerStatLevelKey (MarkedTowerStatTable MarkedTowerStatROrbitKey)
  | [],prior => .ok prior
  | entry::entries,prior => if MarkedTowerStatLevelKeyNoReturn entry.1 then
      markedTowerStatOrbitRRows entries (markedTowerStatTableAdd (markedTowerStatOrbitRProject entry.1) entry.2 1 prior)
    else .error entry.1

theorem marked_tower_stat_orbit_ENTIRE_rows_observation
    {A B : Type} (project : A → B) (rows : MarkedTowerStatTable A) (prior : MarkedTowerStatTable B)
    (component : MarkedTowerStatResultSlot) (observe : B → Int) :
    markedTowerStatTableObservation component (markedTowerStatOrbitRows project rows prior) observe=
      markedTowerStatTableObservation component prior observe+markedTowerStatTableObservation component rows (fun key => observe (project key)) := by
  induction rows generalizing prior with
  | nil => simp [markedTowerStatOrbitRows,markedTowerStatTableObservation]
  | cons entry entries ih =>
    rw [markedTowerStatOrbitRows,ih,marked_tower_stat_upper_ENTIRE_add_observation,Int.one_mul]
    exact Int.add_assoc _ _ _

theorem marked_tower_stat_orbit_ENTIRE_rows_unique
    {A B : Type} (project : A → B) (rows : MarkedTowerStatTable A) (prior : MarkedTowerStatTable B)
    (old : (prior.map Prod.fst).Nodup) : ((markedTowerStatOrbitRows project rows prior).map Prod.fst).Nodup := by
  induction rows generalizing prior with
  | nil => exact old
  | cons entry entries ih => exact ih _ (marked_tower_stat_upper_ENTIRE_add_unique _ _ _ prior old)

/-- Every actual row is checked, including an explicitly stored zero
triple. Successful execution is the literal projected addition loop. -/
theorem marked_tower_stat_orbit_R_ENTIRE_actual_assertions
    (rows : MarkedTowerStatTable MarkedTowerStatLevelKey) (support : MarkedTowerStatLevelNoReturn rows)
    (prior : MarkedTowerStatTable MarkedTowerStatROrbitKey) :
    markedTowerStatOrbitRRows rows prior=.ok (markedTowerStatOrbitRows markedTowerStatOrbitRProject rows prior) := by
  induction rows generalizing prior with
  | nil => rfl
  | cons entry entries ih =>
    rw [markedTowerStatOrbitRRows,ite_eq_left (support _ List.mem_cons_self)]
    exact ih (fun key member => support key (List.mem_cons_of_mem _ member)) _

def MarkedTowerStatOrbitMNative (K V : Type) (key : MarkedTowerStatOrbitRawKey) (table : MarkedTowerStatTable MarkedTowerStatMOrbitKey) : Prop :=
  ∃ before : MarkedTowerStatSignedContext K V,MarkedTowerStatSignedModels before ∧
    ∃ child,markedTowerStatSignedLayerSource (markedTowerStatOrbitMInput key) key.2.2.2 before=.ok child ∧
      MarkedTowerStatSignedLayerNative K V (markedTowerStatOrbitMInput key) key.2.2.2 child.1 ∧
      table=markedTowerStatOrbitRows markedTowerStatOrbitMProject child.1 []

def MarkedTowerStatOrbitRNative (K V : Type) (key : MarkedTowerStatOrbitRawKey) (table : MarkedTowerStatTable MarkedTowerStatROrbitKey) : Prop :=
  ∃ before : MarkedTowerStatSignedContext K V,MarkedTowerStatSignedModels before ∧
    ∃ child,markedTowerStatSignedLayerSource (markedTowerStatOrbitRInput key) key.2.2.2 before=.ok child ∧
      MarkedTowerStatSignedLayerNative K V (markedTowerStatOrbitRInput key) key.2.2.2 child.1 ∧
      markedTowerStatOrbitRRows child.1 []=.ok table

structure MarkedTowerStatOrbitContext (K V : Type) where
  lower : MarkedTowerStatSignedContext K V
  mTables : List (MarkedTowerStatOrbitRawKey×MarkedTowerStatTable MarkedTowerStatMOrbitKey)
  rTables : List (MarkedTowerStatOrbitRawKey×MarkedTowerStatTable MarkedTowerStatROrbitKey)

def MarkedTowerStatOrbitModels {K V : Type} (cache : MarkedTowerStatOrbitContext K V) : Prop :=
  MarkedTowerStatSignedModels cache.lower ∧ MarkedTowerSourceMemoModels (MarkedTowerStatOrbitMNative K V) cache.mTables ∧
    MarkedTowerSourceMemoModels (MarkedTowerStatOrbitRNative K V) cache.rTables

noncomputable def markedTowerStatOrbitCold (K V : Type) : MarkedTowerStatOrbitContext K V :=
  ⟨markedTowerStatSignedCold K V,[],[]⟩

theorem marked_tower_stat_orbit_ENTIRE_cold_models (K V : Type) : MarkedTowerStatOrbitModels (markedTowerStatOrbitCold K V) :=
  ⟨marked_tower_stat_signed_ENTIRE_cold_models K V,marked_tower_source_memo_ENTIRE_empty _,marked_tower_source_memo_ENTIRE_empty _⟩

noncomputable def markedTowerStatOrbitMSource {K V : Type} (key : MarkedTowerStatOrbitRawKey) (cache : MarkedTowerStatOrbitContext K V) :
    Except MarkedTowerStatOrbitError (MarkedTowerStatTable MarkedTowerStatMOrbitKey×MarkedTowerStatOrbitContext K V) :=
  match markedTowerSourceMemoFind key cache.mTables with
  | some table => .ok (table,cache)
  | none => match markedTowerStatSignedLayerSource (markedTowerStatOrbitMInput key) key.2.2.2 cache.lower with
    | .error payload => .error (.inl payload)
    | .ok child =>
      let table := markedTowerStatOrbitRows markedTowerStatOrbitMProject child.1 []
      .ok (table,{cache with lower:=child.2,mTables:=markedTowerSourceMemoStore key table cache.mTables})

noncomputable def markedTowerStatOrbitRSource {K V : Type} (key : MarkedTowerStatOrbitRawKey) (cache : MarkedTowerStatOrbitContext K V) :
    Except MarkedTowerStatOrbitError (MarkedTowerStatTable MarkedTowerStatROrbitKey×MarkedTowerStatOrbitContext K V) :=
  match markedTowerSourceMemoFind key cache.rTables with
  | some table => .ok (table,cache)
  | none => match markedTowerStatSignedLayerSource (markedTowerStatOrbitRInput key) key.2.2.2 cache.lower with
    | .error payload => .error (.inl payload)
    | .ok child => match markedTowerStatOrbitRRows child.1 [] with
      | .error _ => .error (.inr ())
      | .ok table => .ok (table,{cache with lower:=child.2,rTables:=markedTowerSourceMemoStore key table cache.rTables})

theorem marked_tower_stat_orbit_M_ENTIRE_native_source
    {K V : Type} (key : MarkedTowerStatOrbitRawKey) (cache : MarkedTowerStatOrbitContext K V) (models : MarkedTowerStatOrbitModels cache) :
    ∃ run,markedTowerStatOrbitMSource key cache=.ok run ∧ MarkedTowerStatOrbitMNative K V key run.1 ∧ MarkedTowerStatOrbitModels run.2 := by
  cases found : markedTowerSourceMemoFind key cache.mTables with
  | some table =>
    exact ⟨(table,cache),by simp only [markedTowerStatOrbitMSource,found],marked_tower_source_memo_ENTIRE_find _ _ _ models.2.1 table found,models⟩
  | none =>
    obtain ⟨child,source,native,good⟩ := marked_tower_stat_signed_ENTIRE_layer_source (markedTowerStatOrbitMInput key) key.2.2.2 cache.lower models.1
    let table := markedTowerStatOrbitRows markedTowerStatOrbitMProject child.1 []
    have value : MarkedTowerStatOrbitMNative K V key table := ⟨cache.lower,models.1,child,source,native,rfl⟩
    refine ⟨(table,{cache with lower:=child.2,mTables:=markedTowerSourceMemoStore key table cache.mTables}),?_,value,good,?_,models.2.2⟩
    · simp only [markedTowerStatOrbitMSource,found,source,table]
    · exact marked_tower_source_memo_ENTIRE_store _ _ _ _ models.2.1 value

theorem marked_tower_stat_orbit_R_ENTIRE_native_source
    {K V : Type} (key : MarkedTowerStatOrbitRawKey) (cache : MarkedTowerStatOrbitContext K V) (models : MarkedTowerStatOrbitModels cache) :
    ∃ run,markedTowerStatOrbitRSource key cache=.ok run ∧ MarkedTowerStatOrbitRNative K V key run.1 ∧ MarkedTowerStatOrbitModels run.2 := by
  cases found : markedTowerSourceMemoFind key cache.rTables with
  | some table =>
    exact ⟨(table,cache),by simp only [markedTowerStatOrbitRSource,found],marked_tower_source_memo_ENTIRE_find _ _ _ models.2.2 table found,models⟩
  | none =>
    obtain ⟨child,source,native,good,assertions⟩ := marked_tower_stat_signed_ENTIRE_actual_no_return_layer_assertions
      (markedTowerStatOrbitRInput key) key.2.2.2 rfl cache.lower models.1
    have support : MarkedTowerStatLevelNoReturn child.1 := by
      intro k member
      obtain ⟨row,member,same⟩ := List.mem_map.mp member
      rw [←same]
      exact assertions row member
    let table := markedTowerStatOrbitRows markedTowerStatOrbitRProject child.1 []
    have checked := marked_tower_stat_orbit_R_ENTIRE_actual_assertions child.1 support []
    have value : MarkedTowerStatOrbitRNative K V key table := ⟨cache.lower,models.1,child,source,native,checked⟩
    refine ⟨(table,{cache with lower:=child.2,rTables:=markedTowerSourceMemoStore key table cache.rTables}),?_,value,good,models.2.1,?_⟩
    · simp only [markedTowerStatOrbitRSource,found,source,checked,table]
    · exact marked_tower_source_memo_ENTIRE_store _ _ _ _ models.2.2 value

def MarkedTowerStatOrbitReferenceCensus {A : Type} (input : MarkedTowerRefinedSourceRawSignedLevelKey) (c : Int)
    (project : MarkedTowerStatLevelKey → A) (table : MarkedTowerStatTable A) : Prop :=
  if MarkedTowerStatSignedLevelLegal input ∧ 0≤c ∧ c≤input.1 then
    (table.map Prod.fst).Nodup ∧ ∀ component observe,markedTowerStatTableObservation component table observe=
      weightedTableObservation (markedTowerStatUpperReferenceLayer input.1.toNat input.2.1.toNat input.2.2.1.toNat input.2.2.2 c.toNat)
        (markedTowerStatLevelObserve component (fun key => observe (project key)))
  else table=[]

theorem marked_tower_stat_orbit_ENTIRE_actual_layer_projection_census
    {K V A : Type} (input : MarkedTowerRefinedSourceRawSignedLevelKey) (c : Int)
    (project : MarkedTowerStatLevelKey → A) (child : MarkedTowerStatTable MarkedTowerStatLevelKey)
    (native : MarkedTowerStatSignedLayerNative K V input c child) :
    MarkedTowerStatOrbitReferenceCensus input c project (markedTowerStatOrbitRows project child []) := by
  by_cases legal : MarkedTowerStatSignedLevelLegal input ∧ 0≤c ∧ c≤input.1
  · have census := marked_tower_stat_signed_ENTIRE_request_original_census (.layer input c) child native
    dsimp only [MarkedTowerStatSignedRequestCensus] at census
    rw [ite_eq_left legal] at census
    rw [MarkedTowerStatOrbitReferenceCensus,ite_eq_left legal]
    refine ⟨marked_tower_stat_orbit_ENTIRE_rows_unique project child [] List.nodup_nil,?_⟩
    intro component observe
    rw [marked_tower_stat_orbit_ENTIRE_rows_observation]
    exact (Int.zero_add _).trans (census.2 component _)
  · have empty := marked_tower_stat_signed_ENTIRE_invalid_layer_native_empty input c child legal native
    rw [MarkedTowerStatOrbitReferenceCensus,ite_eq_right legal,empty]
    rfl

theorem marked_tower_stat_orbit_M_ENTIRE_native_original_census
    {K V : Type} (key : MarkedTowerStatOrbitRawKey) (table : MarkedTowerStatTable MarkedTowerStatMOrbitKey)
    (native : MarkedTowerStatOrbitMNative K V key table) :
    MarkedTowerStatOrbitReferenceCensus (markedTowerStatOrbitMInput key) key.2.2.2 markedTowerStatOrbitMProject table := by
  obtain ⟨before,models,child,source,lower,same⟩ := native
  rw [same]
  exact marked_tower_stat_orbit_ENTIRE_actual_layer_projection_census _ _ _ child.1 lower

theorem marked_tower_stat_orbit_R_ENTIRE_native_original_census
    {K V : Type} (key : MarkedTowerStatOrbitRawKey) (table : MarkedTowerStatTable MarkedTowerStatROrbitKey)
    (native : MarkedTowerStatOrbitRNative K V key table) :
    MarkedTowerStatOrbitReferenceCensus (markedTowerStatOrbitRInput key) key.2.2.2 markedTowerStatOrbitRProject table := by
  obtain ⟨before,models,child,source,lower,checked⟩ := native
  have support := marked_tower_stat_signed_ENTIRE_layer_native_no_return (markedTowerStatOrbitRInput key) key.2.2.2 rfl child.1 lower
  have same := Except.ok.inj (checked.symm.trans (marked_tower_stat_orbit_R_ENTIRE_actual_assertions child.1 support []))
  rw [same]
  exact marked_tower_stat_orbit_ENTIRE_actual_layer_projection_census _ _ _ child.1 lower

theorem marked_tower_stat_orbit_M_ENTIRE_source_original_census
    {K V : Type} (key : MarkedTowerStatOrbitRawKey) (cache : MarkedTowerStatOrbitContext K V) (models : MarkedTowerStatOrbitModels cache) :
    ∃ run,markedTowerStatOrbitMSource key cache=.ok run ∧ MarkedTowerStatOrbitModels run.2 ∧
      MarkedTowerStatOrbitReferenceCensus (markedTowerStatOrbitMInput key) key.2.2.2 markedTowerStatOrbitMProject run.1 := by
  obtain ⟨run,source,native,good⟩ := marked_tower_stat_orbit_M_ENTIRE_native_source key cache models
  exact ⟨run,source,good,marked_tower_stat_orbit_M_ENTIRE_native_original_census key run.1 native⟩

theorem marked_tower_stat_orbit_R_ENTIRE_source_original_census
    {K V : Type} (key : MarkedTowerStatOrbitRawKey) (cache : MarkedTowerStatOrbitContext K V) (models : MarkedTowerStatOrbitModels cache) :
    ∃ run,markedTowerStatOrbitRSource key cache=.ok run ∧ MarkedTowerStatOrbitModels run.2 ∧
      MarkedTowerStatOrbitReferenceCensus (markedTowerStatOrbitRInput key) key.2.2.2 markedTowerStatOrbitRProject run.1 := by
  obtain ⟨run,source,native,good⟩ := marked_tower_stat_orbit_R_ENTIRE_native_source key cache models
  exact ⟨run,source,good,marked_tower_stat_orbit_R_ENTIRE_native_original_census key run.1 native⟩

universe orbitU

/-- ALL original physical graph cone strata, including out-of-range
child counts, under ANY signed downstream orbit observation. -/
theorem marked_tower_stat_orbit_ENTIRE_original_physical_observation
    {A : Type} {W : Type orbitU} {h : W} (vertices : FiniteListing W)
    {marks children : W → Prop} {ret : Option W} (colors : LevelSlotColorSpec h marks children ret)
    (c : Nat) (project : MarkedTowerStatLevelKey → A) (table : MarkedTowerStatTable A)
    (census : MarkedTowerStatOrbitReferenceCensus (markedTowerStatSignedLevelEmbed
      (vertices.elements.length-1,selectionSize vertices.elements marks,selectionSize vertices.elements children,ret.isSome)) c project table) :
    (table.map Prod.fst).Nodup ∧ ∀ component observe,markedTowerStatTableObservation component table observe=
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
        (fun graph => if levelMarkedGraphConeCount vertices graph=c then markedTowerStatLevelObserve component
          (fun key => observe (project key)) (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph) else 0)).sum := by
  have guard := level_marked_input_numeric_guard vertices colors
  by_cases arity : c≤vertices.elements.length-1
  · have legal : MarkedTowerStatSignedLevelLegal (markedTowerStatSignedLevelEmbed
        (vertices.elements.length-1,selectionSize vertices.elements marks,selectionSize vertices.elements children,ret.isSome)) ∧
        0≤(c : Int) ∧ (c : Int)≤(markedTowerStatSignedLevelEmbed
          (vertices.elements.length-1,selectionSize vertices.elements marks,selectionSize vertices.elements children,ret.isSome)).1 := by
      dsimp only [MarkedTowerStatSignedLevelLegal,markedTowerStatSignedLevelEmbed]
      omega
    rw [MarkedTowerStatOrbitReferenceCensus,ite_eq_left legal] at census
    refine ⟨census.1,?_⟩
    intro component observe
    have actual := census.2 component observe
    simp only [markedTowerStatSignedLevelEmbed,Int.toNat_natCast] at actual
    exact actual.trans ((marked_tower_stat_upper_reference_layer_ENTIRE_original_cone_stock vertices colors c _).trans
      (marked_tower_stat_upper_original_cone_stock_ENTIRE_observation vertices marks children ret c _))
  · have illegal : ¬(MarkedTowerStatSignedLevelLegal (markedTowerStatSignedLevelEmbed
        (vertices.elements.length-1,selectionSize vertices.elements marks,selectionSize vertices.elements children,ret.isSome)) ∧
        0≤(c : Int) ∧ (c : Int)≤(markedTowerStatSignedLevelEmbed
          (vertices.elements.length-1,selectionSize vertices.elements marks,selectionSize vertices.elements children,ret.isSome)).1) := by
      dsimp only [markedTowerStatSignedLevelEmbed]
      omega
    rw [MarkedTowerStatOrbitReferenceCensus,ite_eq_right illegal] at census
    rw [census]
    refine ⟨List.nodup_nil,?_⟩
    intro component observe
    have zero : ∀ graph∈(levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements,
        (if levelMarkedGraphConeCount vertices graph=c then markedTowerStatLevelObserve component
          (fun key => observe (project key)) (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph) else 0)=0 := by
      intro graph member
      have different : levelMarkedGraphConeCount vertices graph≠c := by
        have bound := level_marked_graph_cone_count_bound vertices graph
        omega
      rw [ite_eq_right different]
    exact ((congrArg List.sum (List.map_congr_left zero)).trans (sum_map_zero_integer _)).symm

theorem marked_tower_stat_orbit_ENTIRE_original_physical_getters
    {A : Type} {W : Type orbitU} {h : W} (vertices : FiniteListing W)
    {marks children : W → Prop} {ret : Option W} (colors : LevelSlotColorSpec h marks children ret)
    (c : Nat) (project : MarkedTowerStatLevelKey → A) (table : MarkedTowerStatTable A)
    (census : MarkedTowerStatOrbitReferenceCensus (markedTowerStatSignedLevelEmbed
      (vertices.elements.length-1,selectionSize vertices.elements marks,selectionSize vertices.elements children,ret.isSome)) c project table) :
    (∀ wanted component,markedTowerStatResultComponent component (markedTowerStatTableGet wanted table)=
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
        (fun graph => if levelMarkedGraphConeCount vertices graph=c then markedTowerStatLevelObserve component
          (fun key => @ite Int (project key=wanted) (Classical.propDecidable _) 1 0)
          (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph) else 0)).sum) ∧
    ∀ wanted,(markedTowerStatTableGet wanted table).1=
      (finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret)
        (fun graph => levelMarkedGraphConeCount vertices graph=c ∧
          project (markedTowerStatLevelCompress (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph))=wanted)⟩ : Int) := by
  have physical := marked_tower_stat_orbit_ENTIRE_original_physical_observation vertices colors c project table census
  have getters : ∀ wanted component,markedTowerStatResultComponent component (markedTowerStatTableGet wanted table)=
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
        (fun graph => if levelMarkedGraphConeCount vertices graph=c then markedTowerStatLevelObserve component
          (fun key => @ite Int (project key=wanted) (Classical.propDecidable _) 1 0)
          (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph) else 0)).sum := by
    intro wanted component
    rw [marked_tower_stat_upper_ENTIRE_get_observation table physical.1]
    exact physical.2 component _
  refine ⟨getters,?_⟩
  intro wanted
  have scalar := getters wanted none
  simp only [markedTowerStatResultComponent,markedTowerStatLevelObserve,markedTowerStatProfileComponent,Int.one_mul] at scalar
  refine scalar.trans ?_
  have filtered := weighted_subtype_sum_integer (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret)
    (fun graph => levelMarkedGraphConeCount vertices graph=c ∧
      project (markedTowerStatLevelCompress (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph))=wanted) (fun _ => (1 : Int))
  refine Eq.trans ?_ (filtered.symm.trans (finite_listing_ones_integer _))
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  by_cases cone : levelMarkedGraphConeCount vertices graph=c <;>
    by_cases key : project (markedTowerStatLevelCompress (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph))=wanted <;>
      simp only [cone,key,true_and,false_and,ite_true,ite_false]

def MarkedTowerStatOrbitPhysicalGetters
    {A : Type} {W : Type orbitU} (vertices : FiniteListing W) (h : W) (marks children : W → Prop) (ret : Option W)
    (c : Nat) (project : MarkedTowerStatLevelKey → A) (table : MarkedTowerStatTable A) : Prop :=
  (∀ wanted component,markedTowerStatResultComponent component (markedTowerStatTableGet wanted table)=
    ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
      (fun graph => if levelMarkedGraphConeCount vertices graph=c then markedTowerStatLevelObserve component
        (fun key => @ite Int (project key=wanted) (Classical.propDecidable _) 1 0)
        (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph) else 0)).sum) ∧
  ∀ wanted,(markedTowerStatTableGet wanted table).1=
    (finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret)
      (fun graph => levelMarkedGraphConeCount vertices graph=c ∧
        project (markedTowerStatLevelCompress (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph))=wanted)⟩ : Int)

/-- Actual M orbit source/LRU on independent original physical labels,
with ALL three GET values and exact graph-fiber cardinalities at EVERY c. -/
theorem marked_tower_stat_orbit_M_ENTIRE_source_original_physical_getters
    {K V : Type} {W : Type orbitU} {h returned : W} (vertices : FiniteListing W)
    {marks children : W → Prop} (colors : LevelSlotColorSpec h marks children (some returned)) (c : Nat)
    (cache : MarkedTowerStatOrbitContext K V) (models : MarkedTowerStatOrbitModels cache) :
    ∃ run,markedTowerStatOrbitMSource ((vertices.elements.length-1 : Nat),selectionSize vertices.elements children,
        selectionSize vertices.elements marks,c) cache=.ok run ∧ MarkedTowerStatOrbitModels run.2 ∧
      MarkedTowerStatOrbitPhysicalGetters vertices h marks children (some returned) c markedTowerStatOrbitMProject run.1 := by
  obtain ⟨run,source,good,census⟩ := marked_tower_stat_orbit_M_ENTIRE_source_original_census
    ((vertices.elements.length-1 : Nat),selectionSize vertices.elements children,selectionSize vertices.elements marks,c) cache models
  exact ⟨run,source,good,marked_tower_stat_orbit_ENTIRE_original_physical_getters vertices colors c markedTowerStatOrbitMProject run.1 census⟩

/-- Actual R orbit source/LRU on the original root domain. Its m-1
child call is integer subtraction and is derived from the physical header.
Every actual row assertion and all original graph fibers are retained. -/
theorem marked_tower_stat_orbit_R_ENTIRE_source_original_physical_getters
    {K V : Type} {W : Type orbitU} {h : W} (vertices : FiniteListing W)
    {marks children : W → Prop} (colors : LevelSlotColorSpec h marks children none) (c : Nat)
    (cache : MarkedTowerStatOrbitContext K V) (models : MarkedTowerStatOrbitModels cache) :
    ∃ run,markedTowerStatOrbitRSource ((vertices.elements.length : Nat),selectionSize vertices.elements children,
        selectionSize vertices.elements marks,c) cache=.ok run ∧ MarkedTowerStatOrbitModels run.2 ∧
      MarkedTowerStatOrbitPhysicalGetters vertices h marks children none c markedTowerStatOrbitRProject run.1 := by
  obtain ⟨run,source,good,census⟩ := marked_tower_stat_orbit_R_ENTIRE_source_original_census
    ((vertices.elements.length : Nat),selectionSize vertices.elements children,selectionSize vertices.elements marks,c) cache models
  have positive : 0<vertices.elements.length := List.length_pos_of_mem (vertices.complete h)
  have coordinates : markedTowerStatOrbitRInput ((vertices.elements.length : Nat),selectionSize vertices.elements children,
      selectionSize vertices.elements marks,c)=markedTowerStatSignedLevelEmbed
        (vertices.elements.length-1,selectionSize vertices.elements marks,selectionSize vertices.elements children,false) := by
    apply Prod.ext
    · dsimp only [markedTowerStatOrbitRInput,markedTowerStatSignedLevelEmbed]
      omega
    · rfl
  rw [coordinates] at census
  exact ⟨run,source,good,marked_tower_stat_orbit_ENTIRE_original_physical_getters vertices colors c markedTowerStatOrbitRProject run.1 census⟩

theorem marked_tower_stat_orbit_M_ENTIRE_hit_full_state
    {K V : Type} (key : MarkedTowerStatOrbitRawKey) (cache : MarkedTowerStatOrbitContext K V)
    (table : MarkedTowerStatTable MarkedTowerStatMOrbitKey) (found : markedTowerSourceMemoFind key cache.mTables=some table) :
    markedTowerStatOrbitMSource key cache=.ok (table,cache) := by simp only [markedTowerStatOrbitMSource,found]

theorem marked_tower_stat_orbit_R_ENTIRE_hit_full_state
    {K V : Type} (key : MarkedTowerStatOrbitRawKey) (cache : MarkedTowerStatOrbitContext K V)
    (table : MarkedTowerStatTable MarkedTowerStatROrbitKey) (found : markedTowerSourceMemoFind key cache.rTables=some table) :
    markedTowerStatOrbitRSource key cache=.ok (table,cache) := by simp only [markedTowerStatOrbitRSource,found]

theorem marked_tower_stat_orbit_M_ENTIRE_source_stored
    {K V : Type} (key : MarkedTowerStatOrbitRawKey) (cache : MarkedTowerStatOrbitContext K V)
    (run : MarkedTowerStatTable MarkedTowerStatMOrbitKey×MarkedTowerStatOrbitContext K V)
    (source : markedTowerStatOrbitMSource key cache=.ok run) : markedTowerSourceMemoFind key run.2.mTables=some run.1 := by
  dsimp only [markedTowerStatOrbitMSource] at source
  split at source
  next table found =>
    have same := Except.ok.inj source
    rw [←same]
    exact found
  next missing =>
    split at source
    next payload failed => cases source
    next child successful =>
      have same := Except.ok.inj source
      rw [←same]
      exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_stat_orbit_R_ENTIRE_source_stored
    {K V : Type} (key : MarkedTowerStatOrbitRawKey) (cache : MarkedTowerStatOrbitContext K V)
    (run : MarkedTowerStatTable MarkedTowerStatROrbitKey×MarkedTowerStatOrbitContext K V)
    (source : markedTowerStatOrbitRSource key cache=.ok run) : markedTowerSourceMemoFind key run.2.rTables=some run.1 := by
  dsimp only [markedTowerStatOrbitRSource] at source
  split at source
  next table found =>
    have same := Except.ok.inj source
    rw [←same]
    exact found
  next missing =>
    split at source
    next payload failed => cases source
    next child successful =>
      split at source
      next row failed => cases source
      next table checked =>
        have same := Except.ok.inj source
        rw [←same]
        exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_stat_orbit_M_ENTIRE_repeat_full_state
    {K V : Type} (key : MarkedTowerStatOrbitRawKey) (cache : MarkedTowerStatOrbitContext K V)
    (run : MarkedTowerStatTable MarkedTowerStatMOrbitKey×MarkedTowerStatOrbitContext K V)
    (source : markedTowerStatOrbitMSource key cache=.ok run) : markedTowerStatOrbitMSource key run.2=.ok run :=
  marked_tower_stat_orbit_M_ENTIRE_hit_full_state key run.2 run.1 (marked_tower_stat_orbit_M_ENTIRE_source_stored key cache run source)

theorem marked_tower_stat_orbit_R_ENTIRE_repeat_full_state
    {K V : Type} (key : MarkedTowerStatOrbitRawKey) (cache : MarkedTowerStatOrbitContext K V)
    (run : MarkedTowerStatTable MarkedTowerStatROrbitKey×MarkedTowerStatOrbitContext K V)
    (source : markedTowerStatOrbitRSource key cache=.ok run) : markedTowerStatOrbitRSource key run.2=.ok run :=
  marked_tower_stat_orbit_R_ENTIRE_hit_full_state key run.2 run.1 (marked_tower_stat_orbit_R_ENTIRE_source_stored key cache run source)

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u

/-- An independent physical tree is assembled before any original-core
acceptance is known. Native per-level validity DERIVES that acceptance. -/
noncomputable def markedTowerManuscriptIndependentTreeToCore
    {C : Type u} (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C)
    (header : C) (marks : C → Prop) (body : MarkedTowerPhysicalTreeBodyAdmissible code)
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns code) (pins : markedTowerPhysicalTreePins code header marks)
    (levels : MarkedTowerPhysicalTreeNativeLevels code marks none)
    (cells : MarkedTowerPhysicalTreeIndependentCoreCells code marks) : MarkedTowerFiniteOriginalJointCoreGraphs C header marks := by
  have accepted : TowerPhysicalJointCore (markedTowerPhysicalTreeRelation code) header marks :=
    (marked_tower_physical_ENTIRE_joint_core_iff_local_conditions vertices code header marks body faithful pins).mpr
      ⟨marked_tower_physical_ENTIRE_native_levels_imply_local_validity code marks none levels,cells⟩
  refine ⟨⟨markedTowerPhysicalTreeRelation code,?_⟩,accepted⟩
  cases code with
  | node frame sources children =>
    let data := markedTowerPhysicalTreeInflationData vertices frame sources children body
    let state := selfcoreIndependentInflationState vertices frame.entryIn frame.root frame.outer data marks
    have graph : state.relation=markedTowerPhysicalTreeRelation (.node frame sources children) :=
      marked_tower_physical_tree_ENTIRE_independent_inflation vertices frame sources children body
    rw [←graph]
    exact ⟨state.strong,single_entry_inflation_loopless data,pins.1 ▸ state.headerValid⟩

theorem marked_tower_manuscript_ENTIRE_independent_tree_core_graph
    {C : Type u} (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C)
    (header : C) (marks : C → Prop) (body : MarkedTowerPhysicalTreeBodyAdmissible code)
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns code) (pins : markedTowerPhysicalTreePins code header marks)
    (levels : MarkedTowerPhysicalTreeNativeLevels code marks none) (cells : MarkedTowerPhysicalTreeIndependentCoreCells code marks) :
    (markedTowerManuscriptIndependentTreeToCore vertices code header marks body faithful pins levels cells).val.val=
      markedTowerPhysicalTreeRelation code := rfl

/-- Every independent valid tree has derived physical depth and belongs
to the complete canonical finite chart. There is NO input fuel/depth or
original-graph acceptance premise. -/
theorem marked_tower_manuscript_ENTIRE_arbitrary_tree_canonical_chart
    {C : Type u} (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C)
    (header : C) (marks : C → Prop) (body : MarkedTowerPhysicalTreeBodyAdmissible code)
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns code) (pins : markedTowerPhysicalTreePins code header marks)
    (levels : MarkedTowerPhysicalTreeNativeLevels code marks none) (cells : MarkedTowerPhysicalTreeIndependentCoreCells code marks) :
    MarkedTowerPhysicalTreeDepthAtMost code (2*vertices.elements.length+1) ∧
    ∃ finite : MarkedTowerFiniteIndependentNativePopulation (2*vertices.elements.length+1) vertices header marks none,
      markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode _ vertices finite.val)=markedTowerPhysicalTreeRelation code ∧
      markedTowerFiniteOriginalToIndependentNative vertices header marks
        (markedTowerManuscriptIndependentTreeToCore vertices code header marks body faithful pins levels cells)=finite := by
  have depth := marked_tower_physical_native_ENTIRE_depth_actual_size_bound code vertices marks none levels
  refine ⟨depth,markedTowerFiniteOriginalToIndependentNative vertices header marks
    (markedTowerManuscriptIndependentTreeToCore vertices code header marks body faithful pins levels cells),?_,rfl⟩
  have inverse := marked_tower_finite_original_ENTIRE_independent_native_graph_inverse vertices header marks
    (markedTowerManuscriptIndependentTreeToCore vertices code header marks body faithful pins levels cells)
  exact congrArg (fun graph : MarkedTowerFiniteOriginalJointCoreGraphs C header marks => graph.val.val) inverse

/-- Complete quotient/cell coordinates of the second inverse: physical
owners/entries, every internal arc, every literal source subset and all
returned children. This is stronger than equality of decoded counts. -/
theorem marked_tower_manuscript_ENTIRE_arbitrary_tree_original_coordinate_inverse
    {C : Type u} (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C)
    (header : C) (marks : C → Prop) (body : MarkedTowerPhysicalTreeBodyAdmissible code)
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns code) (pins : markedTowerPhysicalTreePins code header marks)
    (levels : MarkedTowerPhysicalTreeNativeLevels code marks none) (cells : MarkedTowerPhysicalTreeIndependentCoreCells code marks) :
    ∃ state : MarkedStrongState.{u},∃ physical : LabelIso state.carrier C,
      ∃ loopless : Loopless state.relation,∃ joint : state.AllMarksValid ∧ CoreSelfcoreShape state,
        physical.forward state.header=header ∧ (∀ a,state.marks a ↔ marks (physical.forward a)) ∧
        (∀ a b,state.relation a b ↔ markedTowerPhysicalTreeRelation code (physical.forward a) (physical.forward b)) ∧
        MarkedTowerPhysicalTreeCodeCoordinates
          (markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless joint) code physical :=
  marked_tower_physical_ENTIRE_local_code_second_inverse vertices code header marks body faithful pins
    (marked_tower_physical_ENTIRE_native_levels_imply_local_validity code marks none levels) cells

noncomputable def markedTowerManuscriptCanonicalTreeDegreeWord
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (tree : MarkedTowerFiniteIndependentNativePopulation (2*vertices.elements.length+1) vertices header marks none) : List Nat :=
  markedTowerOriginalRootInflatableDegreeWord vertices header marks
    (markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode _ vertices tree.val))

/-- The ACTUAL whole source return dictionary counts the independent
canonical tree population through BOTH original graph/tree inverse maps,
retaining the complete original hierarchy-inflatable degree statistic. -/
theorem marked_tower_manuscript_ENTIRE_actual_source_tree_census
    {C F G K V : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache)
    (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRootSourceLiteralProgramRowsMiss plain proper cache
    weightedTableObservation run.1 consume=
      ((markedTowerFiniteIndependentNativePopulationListing (2*vertices.elements.length+1) vertices header marks none).elements.map
        (fun tree => consume (markedTowerManuscriptCanonicalTreeDegreeWord vertices header marks tree))).sum ∧
      MarkedTowerRefinedSourceLiteralCallerModels run.2 := by
  have source := marked_tower_refined_source_literal_program_root_ENTIRE_original_graph_census vertices header marks cache valid consume
  refine ⟨source.1.trans ?_,source.2⟩
  let labels := markedTowerFiniteIndependentNativeOriginalLabels vertices header marks
  exact (weighted_sum_relabel_integer
    (markedTowerFiniteIndependentNativePopulationListing (2*vertices.elements.length+1) vertices header marks none)
    (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks) labels
    (fun tree => consume (markedTowerManuscriptCanonicalTreeDegreeWord vertices header marks tree))
    (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val)) (fun _ => rfl)).symm

theorem marked_tower_manuscript_ENTIRE_actual_source_tree_output_fiber
    {C F G K V : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerRefinedSourceLiteralCallerContext F G K V) (valid : MarkedTowerRefinedSourceLiteralCallerModels cache)
    (wanted : List Nat) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    weightedTableLookup (markedTowerRootSourceLiteralProgramRowsMiss plain proper cache).1 wanted=
      (finiteCardinality ⟨subtypeListing
        (markedTowerFiniteIndependentNativePopulationListing (2*vertices.elements.length+1) vertices header marks none)
        (fun tree => markedTowerManuscriptCanonicalTreeDegreeWord vertices header marks tree=wanted)⟩ : Int) :=
  (marked_tower_manuscript_ENTIRE_actual_source_tree_census vertices header marks cache valid _).1.trans
    (finite_listing_indicator_count_integer _ _)

/-- All physical orders, fixed mark sets, empty-mark and one-header
boundaries. Actual cold execution counts the ENTIRE independent tree
population, not a finite-prefix control or a supplied grammar. -/
theorem marked_tower_manuscript_ENTIRE_cold_source_whole_tree_count
    {C : Type} (F G K V : Type) (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    weightedTableObservation (markedTowerRootSourceLiteralProgramRowsMiss plain proper
      (markedTowerRefinedSourceLiteralCallerCold F G K V)).1 (fun _ => 1)=
      (finiteCardinality ⟨markedTowerFiniteIndependentNativePopulationListing (2*vertices.elements.length+1) vertices header marks none⟩ : Int) :=
  (marked_tower_manuscript_ENTIRE_actual_source_tree_census vertices header marks
    (markedTowerRefinedSourceLiteralCallerCold F G K V) (marked_tower_refined_source_literal_caller_ENTIRE_cold_models F G K V) _).1.trans
      (finite_listing_ones_integer _)

/-- Original tree-of-towers bijection on fixed physical labels/marks.
The canonical quotient coordinates have BOTH graph and full code inverses. -/
theorem marked_tower_original_tree_of_towers_ENTIRE_bijection
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    (∀ graph : MarkedTowerFiniteOriginalJointCoreGraphs C header marks,
      markedTowerFiniteIndependentNativeToOriginal _ vertices header marks
        (markedTowerFiniteOriginalToIndependentNative vertices header marks graph)=graph) ∧
    (∀ tree : MarkedTowerFiniteIndependentNativePopulation (2*vertices.elements.length+1) vertices header marks none,
      markedTowerFiniteOriginalToIndependentNative vertices header marks
        (markedTowerFiniteIndependentNativeToOriginal _ vertices header marks tree)=tree) ∧
    finiteCardinality ⟨markedTowerFiniteOriginalJointCoreGraphListing vertices header marks⟩=
      finiteCardinality ⟨markedTowerFiniteIndependentNativePopulationListing (2*vertices.elements.length+1) vertices header marks none⟩ :=
  ⟨marked_tower_finite_original_ENTIRE_independent_native_graph_inverse vertices header marks,
    marked_tower_finite_independent_native_ENTIRE_original_code_inverse vertices header marks,
    by
      rw [cardinality_from_listing _ (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks),
        cardinality_from_listing _ (markedTowerFiniteIndependentNativePopulationListing (2*vertices.elements.length+1) vertices header marks none)]
      exact marked_tower_ENTIRE_original_joint_core_independent_finite_native_population_count vertices header marks⟩

/-- The original all-label graph count has the explicit numeric own-level
and sequential child-label factors, the histogram/lift product and whole
ordered-before-J! division, with ACTUAL cold recursive W queries. -/
theorem marked_tower_original_tree_of_towers_ENTIRE_cold_numeric_multinomial_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    finiteCardinality ⟨markedTowerFiniteOriginalJointCoreGraphListing vertices header marks⟩=
      markedTowerOrderedNumericRootWCensus
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length
        (fun size proper em d h => standaloneCfgDictionaryRead (markedTowerWCachedSource size proper em d []).1 h) := by
  rw [cardinality_from_listing _ (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)]
  exact marked_tower_original_root_ENTIRE_ordered_numeric_shared_W_R_census vertices header marks []
    ⟨List.nodup_nil,fun entry member => by cases member⟩

/-- Join the actual complete literal source loops to the displayed
all-order numeric multinomial/histogram/lift evaluator. Both sides are
proved from the ORIGINAL graph population; neither is a callback premise. -/
theorem marked_tower_original_tree_of_towers_ENTIRE_actual_source_numeric_identity
    {C : Type} (F G K V : Type) (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    weightedTableObservation (markedTowerRootSourceLiteralProgramRowsMiss plain proper
      (markedTowerRefinedSourceLiteralCallerCold F G K V)).1 (fun _ => 1)=
      (markedTowerOrderedNumericRootWCensus plain proper
        (fun size count em d h => standaloneCfgDictionaryRead (markedTowerWCachedSource size count em d []).1 h) : Int) := by
  have source := (marked_tower_refined_source_literal_program_root_ENTIRE_cold_original_graph_census (F:=F) (G:=G) (K:=K) (V:=V) vertices header marks (fun _ => 1)).1
  exact source.trans ((finite_listing_ones_integer _).trans
    (congrArg Int.ofNat (marked_tower_original_tree_of_towers_ENTIRE_cold_numeric_multinomial_census vertices header marks)))

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u

abbrev FlatMarkedManuscriptWholeShellCodes {V : Type u} (vertices : FiniteListing V) (h x : V) :=
  (shape : FlatMarkedLiteralShapeKey vertices.elements.length) ×
    FlatMarkedWholeMarkedCode vertices h x shape.val.1 shape.val.2

noncomputable def flatMarkedManuscriptProfileShellCodeListing {V : Type u}
    (vertices : FiniteListing V) {h x : V} (different : x ≠ h)
    (shape : FlatMarkedLiteralShapeKey vertices.elements.length) :
    FiniteListing (FlatMarkedWholeMarkedCode vertices h x shape.val.1 shape.val.2) := by
  rcases shape with ⟨⟨kg,c⟩,legal⟩
  cases kg with
  | nil => exact False.elim (legal.1 rfl)
  | cons pair rest =>
    rcases pair with ⟨k,g⟩
    exact listingViaLabels (flatMarkedWholeMarkedPortalCodeLabels vertices h x k g c rest)
      (sigmaListing (flatMarkedPortalAllocationListing vertices different
        (flatMarkedLabelGroups ((k,g)::rest) c))
        (fun allocation => flatMarkedRecursiveCodeListing ((k,g)::rest) c vertices h allocation.val))

noncomputable def flatMarkedManuscriptWholeShellCodeListing {V : Type u}
    (vertices : FiniteListing V) {h x : V} (different : x ≠ h) :
    FiniteListing (FlatMarkedManuscriptWholeShellCodes vertices h x) :=
  sigmaListing (flatMarkedLiteralShapeListing vertices.elements.length)
    (flatMarkedManuscriptProfileShellCodeListing vertices different)

noncomputable def flatMarkedManuscriptWholeShellLabels {V : Type u}
    (vertices : FiniteListing V) {h x : V} (different : x ≠ h) :
    LabelIso (FlatMarkedWholeValidGraph V h x) (FlatMarkedManuscriptWholeShellCodes vertices h x) :=
  (flatMarkedWholeShapeGraphLabels vertices different).trans
    (sigmaFiberwiseLabels _ _ (fun shape => flatMarkedWholeProfileCodeLabels vertices h x
      shape.val.1 shape.val.2 shape.property.2.1))

theorem flat_marked_manuscript_ENTIRE_shell_graph_both_inverses {V : Type u}
    (vertices : FiniteListing V) {h x : V} (different : x ≠ h) :
    (∀ graph : FlatMarkedWholeValidGraph V h x,
      (flatMarkedManuscriptWholeShellLabels vertices different).backward
        ((flatMarkedManuscriptWholeShellLabels vertices different).forward graph) = graph) ∧
    (∀ code : FlatMarkedManuscriptWholeShellCodes vertices h x,
      (flatMarkedManuscriptWholeShellLabels vertices different).forward
        ((flatMarkedManuscriptWholeShellLabels vertices different).backward code) = code) ∧
    (∀ code : FlatMarkedManuscriptWholeShellCodes vertices h x,
      ((flatMarkedManuscriptWholeShellLabels vertices different).backward code).val =
        flatMarkedWholeFrameGraph code.2.val) := by
  exact ⟨(flatMarkedManuscriptWholeShellLabels vertices different).left_inverse,
    (flatMarkedManuscriptWholeShellLabels vertices different).right_inverse, fun _ => rfl⟩

theorem flat_marked_manuscript_ENTIRE_independent_shell_code_native_sum {V : Type u}
    (vertices : FiniteListing V) {h x : V} (different : x ≠ h) :
    finiteCardinality ⟨flatMarkedManuscriptWholeShellCodeListing vertices different⟩ =
      flatMarkedWholeShapeNative vertices.elements.length := by
  have counted := cardinality_bijection ⟨flatMarkedWholeValidGraphListing vertices h x⟩
    ⟨flatMarkedManuscriptWholeShellCodeListing vertices different⟩
    (flatMarkedManuscriptWholeShellLabels vertices different).forward
    (flatMarkedManuscriptWholeShellLabels vertices different).backward
    (flatMarkedManuscriptWholeShellLabels vertices different).left_inverse
    (flatMarkedManuscriptWholeShellLabels vertices different).right_inverse
  exact counted.symm.trans (flat_marked_WHOLE_original_native_shape_sum vertices different)

theorem standalone_valid_header_fmm_ENTIRE_actual_FL_independent_shell_census {Other V : Type}
    (vertices : FiniteListing V) {h x : V} (different : x ≠ h)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    (standaloneValidHeaderFMMSharedMarkedQuery vertices.elements.length cache).1 =
      finiteCardinality ⟨flatMarkedManuscriptWholeShellCodeListing vertices different⟩ ∧
    StandaloneValidHeaderFMMSMCacheModels
      (standaloneValidHeaderFMMSharedMarkedQuery vertices.elements.length cache).2 := by
  have actual := standalone_valid_header_fmm_shared_marked_models vertices.elements.length cache valid.1.1
  constructor
  · exact actual.1.trans (flat_marked_manuscript_ENTIRE_independent_shell_code_native_sum vertices different).symm
  · constructor
    · exact standalone_valid_header_fmm_SSD_assemble_joint_models
        (standaloneValidHeaderFMMMarkedQuery vertices.elements.length
          (standaloneValidHeaderFMMSharedProject cache)).2
        (standalone_valid_header_fmm_marked_query_models vertices.elements.length _ valid.1.1.1).2
        cache valid.1
    · intro n payload hit
      have old := standalone_valid_header_fmm_shared_marked_preserves_foreign
        vertices.elements.length cache ("sm3",n) (by change "sm3" ≠ "d"; decide) (by change "sm3" ≠ "s"; decide)
      rw [old] at hit
      exact valid.2 n payload hit

theorem standalone_valid_header_fmm_ENTIRE_actual_A_independent_shell_observation {Other V : Type}
    (vertices : FiniteListing V) {h x : V} (different : x ≠ h) (s : Nat)
    (size : vertices.elements.length = s+2) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMASharedQuery s cache).1 observe =
      ((flatMarkedManuscriptWholeShellCodeListing vertices different).elements.map
        (fun code => observe (selectionSize vertices.elements
          (fun v => (flatMarkedWholeFrameGraph code.2.val).val x v)))).sum ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMASharedQuery s cache).2 := by
  have actual := standalone_valid_header_fmm_A_shared_WHOLE_original_items
    vertices different s size cache valid.1.1 observe
  have moved := weighted_sum_relabel_integer (flatMarkedWholeValidGraphListing vertices h x)
    (flatMarkedManuscriptWholeShellCodeListing vertices different)
    (flatMarkedManuscriptWholeShellLabels vertices different)
    (fun graph => observe (selectionSize vertices.elements (fun v => graph.val.val x v)))
    (fun code => observe (selectionSize vertices.elements
      (fun v => (flatMarkedWholeFrameGraph code.2.val).val x v))) (fun graph => by
        have same := congrArg Subtype.val
          ((flatMarkedManuscriptWholeShellLabels vertices different).left_inverse graph)
        exact congrArg (fun physical : FlatStrongGraph V h =>
          observe (selectionSize vertices.elements (fun v => physical.val x v))) same.symm)
  constructor
  · have counted : weightedTableObservation (standaloneValidHeaderFMMASharedQuery s cache).1 observe =
        ((flatMarkedWholeValidGraphListing vertices h x).elements.map
          (fun graph => observe (selectionSize vertices.elements (fun v => graph.val.val x v)))).sum := by
      simpa only [flatMarkedWholeOriginalDegreeHistogram,weightedTableObservation,List.map_map,
        Function.comp_def,Int.one_mul] using actual
    exact counted.trans moved
  · constructor
    · exact standalone_valid_header_fmm_SSD_assemble_joint_models
        (standaloneValidHeaderFMMAQuery s (standaloneValidHeaderFMMSharedProject cache)).2
        (standalone_valid_header_fmm_A_query_native s 0 _ valid.1.1.1).2 cache valid.1
    · intro n payload hit
      have old := standalone_valid_header_fmm_A_shared_preserves_foreign s cache ("sm3",n) (by change "sm3" ≠ "d"; decide) (by change "sm3" ≠ "s"; decide)
      rw [old] at hit
      exact valid.2 n payload hit


theorem flat_marked_manuscript_ENTIRE_original_class_iff_unique_shell_code {V : Type u}
    (vertices : FiniteListing V) {h x : V} (different : x ≠ h)
    (graph : FlatStrongGraph V h) :
    T1T2Collapse graph.val x ↔
      ∃ code : FlatMarkedManuscriptWholeShellCodes vertices h x,
        flatMarkedWholeFrameGraph code.2.val = graph ∧
        ∀ other : FlatMarkedManuscriptWholeShellCodes vertices h x,
          flatMarkedWholeFrameGraph other.2.val = graph → other = code := by
  let labels := flatMarkedManuscriptWholeShellLabels vertices different
  have physical : ∀ code, (labels.backward code).val = flatMarkedWholeFrameGraph code.2.val :=
    (flat_marked_manuscript_ENTIRE_shell_graph_both_inverses vertices different).2.2
  constructor
  · intro valid
    refine ⟨labels.forward ⟨graph,valid⟩, ?_, ?_⟩
    · exact (physical _).symm.trans (congrArg Subtype.val (labels.left_inverse ⟨graph,valid⟩))
    · intro other same
      have graphs : labels.backward other = (⟨graph,valid⟩ : FlatMarkedWholeValidGraph V h x) :=
        Subtype.ext ((physical other).trans same)
      exact (labels.right_inverse other).symm.trans (congrArg labels.forward graphs)
  · rintro ⟨code,same,_⟩
    have valid := (labels.backward code).property
    rw [physical code,same] at valid
    exact valid

/-- The actual FL, A, Is and M calls share ONE heterogeneous dictionary.
Every table is tied to the full original physical graph population, and
all native cache invariants survive the whole call sequence. -/
theorem standalone_valid_header_fmm_ENTIRE_shared_alphabet_original_census {Other V : Type}
    (s : Nat) (vertices : FiniteListing V) (size : vertices.elements.length = s+3)
    (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) (observe : Nat → Int) :
    let fl := standaloneValidHeaderFMMSharedMarkedQuery vertices.elements.length cache
    let aa := standaloneValidHeaderFMMASharedQuery (s+1) fl.2
    let ii := standaloneValidHeaderFMMIsBranchesQuery (s+1) [] aa.2
    let mm := standaloneValidHeaderFMMMQuery s ii.2
    fl.1 = finiteCardinality ⟨flatMarkedManuscriptWholeShellCodeListing vertices hx⟩ ∧
    weightedTableObservation aa.1 observe =
      ((flatMarkedManuscriptWholeShellCodeListing vertices hx).elements.map
        (fun code => observe (selectionSize vertices.elements
          (fun v => (flatMarkedWholeFrameGraph code.2.val).val x v)))).sum ∧
    (∀ q, (ii.1.lookup q).getD 0 =
      (selectionSize (flatMarkedWholeIsGraphListing vertices h x r).elements
        (fun graph => graphInDegree vertices graph.val.val.val r = q) : Int)) ∧
    (∀ key, standaloneValidHeaderFMMMFullRead mm.1 key =
      ((flatMarkedWholeIsGraphListing vertices h x r).elements.map
        (fun graph => if flatMarkedSingleMGraphFullKey vertices graph.val.val.val x r = key
          then (1 : Int) else 0)).sum) ∧
    StandaloneValidHeaderFMMSMCacheModels mm.2 := by
  let fl := standaloneValidHeaderFMMSharedMarkedQuery vertices.elements.length cache
  let aa := standaloneValidHeaderFMMASharedQuery (s+1) fl.2
  let ii := standaloneValidHeaderFMMIsBranchesQuery (s+1) [] aa.2
  have first := standalone_valid_header_fmm_ENTIRE_actual_FL_independent_shell_census vertices hx cache valid
  have degree := standalone_valid_header_fmm_ENTIRE_actual_A_independent_shell_observation
    vertices hx (s+1) (by omega) fl.2 first.2 observe
  have returns := standalone_valid_header_fmm_Is_WHOLE_original_graph_native_models
    (s+1) vertices (by omega) h x r hx hr xr [] aa.2 degree.2 (fun _ => 0)
  refine ⟨first.1,degree.1,?_,?_,?_⟩
  · intro q
    exact standalone_valid_header_fmm_Is_empty_table_WHOLE_literal_graph_count
      (s+1) vertices (by omega) h x r hx hr xr aa.2 degree.2 q
  · intro key
    exact (standalone_valid_header_fmm_M_WHOLE_original_ALL_FULL_key_getters
      s vertices size h x r hx hr xr ii.2 returns.2 key).1
  · exact (standalone_valid_header_fmm_M_WHOLE_original_ALL_FULL_key_getters
      s vertices size h x r hx hr xr ii.2 returns.2 (0,0,0)).2

theorem standalone_valid_header_fmm_ENTIRE_cold_alphabet_original_census {Other V : Type}
    (s : Nat) (vertices : FiniteListing V) (size : vertices.elements.length = s+3)
    (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r) (observe : Nat → Int) :
    let fl := standaloneValidHeaderFMMSharedMarkedQuery vertices.elements.length
      ([] : StandaloneValidHeaderFMMSMSharedCache Other)
    let aa := standaloneValidHeaderFMMASharedQuery (s+1) fl.2
    let ii := standaloneValidHeaderFMMIsBranchesQuery (s+1) [] aa.2
    let mm := standaloneValidHeaderFMMMQuery s ii.2
    fl.1 = finiteCardinality ⟨flatMarkedManuscriptWholeShellCodeListing vertices hx⟩ ∧
    weightedTableObservation aa.1 observe =
      ((flatMarkedManuscriptWholeShellCodeListing vertices hx).elements.map
        (fun code => observe (selectionSize vertices.elements
          (fun v => (flatMarkedWholeFrameGraph code.2.val).val x v)))).sum ∧
    (∀ q, (ii.1.lookup q).getD 0 =
      (selectionSize (flatMarkedWholeIsGraphListing vertices h x r).elements
        (fun graph => graphInDegree vertices graph.val.val.val r = q) : Int)) ∧
    (∀ key, standaloneValidHeaderFMMMFullRead mm.1 key =
      ((flatMarkedWholeIsGraphListing vertices h x r).elements.map
        (fun graph => if flatMarkedSingleMGraphFullKey vertices graph.val.val.val x r = key
          then (1 : Int) else 0)).sum) ∧
    StandaloneValidHeaderFMMSMCacheModels mm.2 :=
  standalone_valid_header_fmm_ENTIRE_shared_alphabet_original_census s vertices size h x r hx hr xr []
    standalone_valid_header_fmm_sm3_memo_cold_models observe


/-- One factor for every ORIGINAL shell; each pool is the terminal core
plus exactly the deeper limbo sizes. The whole shape roster is unbounded. -/
noncomputable def flatMarkedManuscriptShellFactorWord (c : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (k,g)::rest =>
      let pool := c + (rest.map Prod.snd).sum
      ((flatMarkedConeNative (1+k)).toNat * flatMarkedLimboNative g pool *
        (2^pool - (if g=0 then 1 else 0))) :: flatMarkedManuscriptShellFactorWord c rest

theorem flat_marked_manuscript_ENTIRE_shell_pool_factor_product (c : Nat) (kg : List (Nat × Nat)) :
    flatMarkedRecursiveNativeProduct kg c =
      FlatStrongNumber c * (flatMarkedManuscriptShellFactorWord c kg).prod := by
  induction kg with
  | nil => simp [flatMarkedRecursiveNativeProduct,flatMarkedManuscriptShellFactorWord]
  | cons pair rest ih =>
    rcases pair with ⟨k,g⟩
    simp only [flatMarkedRecursiveNativeProduct,flatMarkedManuscriptShellFactorWord,
      flatMarkedFixedCoreShellNative,List.prod_cons,ih]
    ac_rfl

theorem flat_marked_manuscript_ENTIRE_FL1_master_formula_and_actual_cold_source {Other V : Type}
    (vertices : FiniteListing V) {h x : V} (different : x ≠ h) :
    let master := ((flatMarkedShapes vertices.elements.length).map (fun shape =>
      numericSequentialMultinomial (vertices.elements.length-2)
        (flatMarkedLabelGroups shape.1 shape.2) * FlatStrongNumber shape.2 *
          (flatMarkedManuscriptShellFactorWord shape.2 shape.1).prod)).sum
    finiteCardinality ⟨flatMarkedWholeValidGraphListing vertices h x⟩ = master ∧
    finiteCardinality ⟨flatMarkedManuscriptWholeShellCodeListing vertices different⟩ = master ∧
    (standaloneValidHeaderFMMSharedMarkedQuery vertices.elements.length
      ([] : StandaloneValidHeaderFMMSMSharedCache Other)).1 = master := by
  have numeric : flatMarkedWholeShapeNative vertices.elements.length =
      ((flatMarkedShapes vertices.elements.length).map (fun shape =>
        numericSequentialMultinomial (vertices.elements.length-2)
          (flatMarkedLabelGroups shape.1 shape.2) * FlatStrongNumber shape.2 *
            (flatMarkedManuscriptShellFactorWord shape.2 shape.1).prod)).sum := by
    unfold flatMarkedWholeShapeNative
    apply congrArg List.sum
    apply List.map_congr_left
    intro shape _
    rw [flat_marked_manuscript_ENTIRE_shell_pool_factor_product]
    exact (Nat.mul_assoc _ _ _).symm
  exact ⟨(flat_marked_WHOLE_original_native_shape_sum vertices different).trans numeric,
    (flat_marked_manuscript_ENTIRE_independent_shell_code_native_sum vertices different).trans numeric,
    (standalone_valid_header_fmm_shared_marked_models vertices.elements.length
      ([] : StandaloneValidHeaderFMMSMSharedCache Other)
      standalone_valid_header_fmm_shared_cold_cache_models).1.trans numeric⟩

theorem standalone_valid_header_fmm_ENTIRE_actual_FS_original_core_census {V : Type u}
    (cores : FiniteListing V) (entry : V) (state : StandaloneEverywhereDAGState)
    (valid : StandaloneEverywhereDAGCacheModels state) :
    (standaloneEverywhereFlatStrongQuery cores.elements.length state).1 =
      (finiteCardinality ⟨flatStrongGraphListing cores entry⟩ : Int) ∧
    StandaloneEverywhereDAGCacheModels
      (standaloneEverywhereFlatStrongQuery cores.elements.length state).2 := by
  have actual := standalone_everywhere_flat_strong_query_models cores.elements.length
    (finite_listing_positive cores entry) state valid
  exact ⟨actual.1.trans (congrArg (fun value : Nat => (value : Int))
    (flat_marked_physical_flat_strong_native_count cores entry).symm),actual.2⟩

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u

theorem flat_marked_manuscript_shell_ENTIRE_descendant_cone_coordinates
    {C L P : Type u} (cones : FiniteListing C) (limbos : FiniteListing L)
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus)
    (y : P) (different : y ≠ entry)
    (descendant : Reach (deleteVertex data.core.val entry) focus y) (v : Sum C (Sum L P)) :
    DominatorCone (flatMarkedShellRelation data) (.inr (.inr entry)) (.inr (.inr y)) v ↔
      ∃ q, v = .inr (.inr q) ∧ DominatorCone data.core.val entry y q := by
  have reset : focus ≠ y → Reach (deleteVertex data.core.val y) entry focus := by
    intro notSelf
    apply outside_cone_reachable
    intro member
    have back := cone_reachable_avoiding_root different (data.core.property.1 entry focus) member
    exact notSelf (acyclic_same_scc_eq data.core.property.2.1 ⟨descendant,back⟩)
  have project : ∀ w, Reach (deleteVertex (flatMarkedShellRelation data) (.inr (.inr y)))
      (.inr (.inr entry)) w →
      ∀ q, w = .inr (.inr q) → Reach (deleteVertex data.core.val y) entry q := by
    intro w path
    induction path with
    | refl =>
      intro q same
      have equal : entry = q := Sum.inr.inj (Sum.inr.inj same)
      exact equal ▸ Reach.refl
    | @tail a b before edge ih =>
      intro q same
      subst b
      rcases a with c | (l | p)
      · have target : q = focus := edge.2.2.1
        have notSelf : focus ≠ y := by
          intro equal
          exact edge.2.1 (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P)))
            (target.trans equal))
        exact target.symm ▸ reset notSelf
      · exact False.elim edge.2.2
      · exact .tail (ih p rfl)
          ⟨fun same => edge.1 (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same),
           fun same => edge.2.1 (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same),
           edge.2.2⟩
  have deleted : ∀ q, Reach (deleteVertex (flatMarkedShellRelation data) (.inr (.inr y)))
      (.inr (.inr entry)) (.inr (.inr q)) ↔ Reach (deleteVertex data.core.val y) entry q := by
    intro q
    refine ⟨fun path => project _ path q rfl, ?_⟩
    intro path
    exact reach_map (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P)))
      (fun a b edge => ⟨fun same => edge.1 (Sum.inr.inj (Sum.inr.inj same)),
        fun same => edge.2.1 (Sum.inr.inj (Sum.inr.inj same)),edge.2.2⟩) path
  have core : ∀ q, DominatorCone (flatMarkedShellRelation data) (.inr (.inr entry))
      (.inr (.inr y)) (.inr (.inr q)) ↔ DominatorCone data.core.val entry y q := by
    intro q
    simp only [DominatorCone,Dominates,Sum.inr.injEq,deleted q]
  constructor
  · intro member
    have reached := cone_reachable_avoiding_root
      (show (Sum.inr (Sum.inr y) : Sum C (Sum L P)) ≠ .inr (.inr entry) from
        fun same => different (Sum.inr.inj (Sum.inr.inj same)))
      (flat_marked_shell_assembly_strong cones limbos data (.inr (.inr entry)) v) member
    have ancestry : Reach (deleteVertex (flatMarkedShellRelation data) (.inr (.inr entry)))
        (.inr (.inr focus)) (.inr (.inr y)) :=
      (flat_marked_shell_focus_core_reach_iff data y).mpr descendant
    obtain ⟨q,rfl,_⟩ := flat_marked_shell_focus_reach_confined data v (reach_trans ancestry reached)
    exact ⟨q,rfl,(core q).mp member⟩
  · rintro ⟨q,rfl,member⟩
    exact (core q).mpr member

theorem flat_marked_manuscript_shell_ENTIRE_descendant_original_focus_iff
    {C L P : Type u} (cones : FiniteListing C) (limbos : FiniteListing L)
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus)
    (y next : P) (different : y ≠ entry)
    (descendant : Reach (deleteVertex data.core.val entry) focus y) :
    ConeFocus (flatMarkedShellRelation data) (.inr (.inr entry))
      (.inr (.inr y)) (.inr (.inr next)) ↔ ConeFocus data.core.val entry y next := by
  have coordinates := flat_marked_manuscript_shell_ENTIRE_descendant_cone_coordinates
    cones limbos data y different descendant
  have core : ∀ q, DominatorCone (flatMarkedShellRelation data) (.inr (.inr entry))
      (.inr (.inr y)) (.inr (.inr q)) ↔ DominatorCone data.core.val entry y q := by
    intro q
    rw [coordinates]
    constructor
    · rintro ⟨p,same,member⟩
      have equal : q = p := Sum.inr.inj (Sum.inr.inj same)
      exact equal.symm ▸ member
    · intro member; exact ⟨q,rfl,member⟩
  constructor
  · intro original
    refine ⟨different,fun member => original.2.1 ((core next).mpr member),?_,?_⟩
    · obtain ⟨v,member,edge⟩ := original.2.2.1
      obtain ⟨q,rfl,actual⟩ := (coordinates v).mp member
      exact ⟨q,actual,edge⟩
    · intro a b member outside edge
      have equal := original.2.2.2 (.inr (.inr a)) (.inr (.inr b)) ((core a).mpr member)
        (fun present => outside ((core b).mp present)) edge
      exact Sum.inr.inj (Sum.inr.inj equal)
  · intro inner
    refine ⟨(fun same => different (Sum.inr.inj (Sum.inr.inj same))),
      (fun member => inner.2.1 ((core next).mp member)),?_,?_⟩
    · obtain ⟨q,member,edge⟩ := inner.2.2.1
      exact ⟨.inr (.inr q),(core q).mpr member,edge⟩
    · intro a b member outside edge
      obtain ⟨p,rfl,actual⟩ := (coordinates a).mp member
      have reached : Reach (deleteVertex data.core.val entry) focus p :=
        reach_trans descendant (cone_reachable_avoiding_root different (data.core.property.1 entry p) actual)
      have notEntry : p ≠ entry := fun same => dominator_cone_excludes_root different (same ▸ actual)
      rcases b with c | (l | q)
      · have support := data.portalSupported p edge.2
        exact False.elim (support.elim notEntry (fun absent => absent reached))
      · have support := data.limboSupported p l edge
        exact False.elim (support.elim notEntry (fun absent => absent reached))
      · exact congrArg (fun q : P => (Sum.inr (Sum.inr q) : Sum C (Sum L P)))
          (inner.2.2.2 p q actual (fun present => outside ((core q).mpr present)) edge)


theorem flat_marked_manuscript_shell_ENTIRE_ALL_original_focus_targets
    {C L P : Type u} (cones : FiniteListing C) (limbos : FiniteListing L)
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus)
    (y : P) (different : y ≠ entry)
    (descendant : Reach (deleteVertex data.core.val entry) focus y) (v : Sum C (Sum L P)) :
    ConeFocus (flatMarkedShellRelation data) (.inr (.inr entry)) (.inr (.inr y)) v ↔
      ∃ q, v = .inr (.inr q) ∧ ConeFocus data.core.val entry y q := by
  constructor
  · intro original
    obtain ⟨a,member,edge⟩ := original.2.2.1
    obtain ⟨p,rfl,actual⟩ := (flat_marked_manuscript_shell_ENTIRE_descendant_cone_coordinates
      cones limbos data y different descendant a).mp member
    have reached : Reach (deleteVertex data.core.val entry) focus p :=
      reach_trans descendant (cone_reachable_avoiding_root different (data.core.property.1 entry p) actual)
    have notEntry : p ≠ entry := fun same => dominator_cone_excludes_root different (same ▸ actual)
    rcases v with c | (l | q)
    · exact False.elim ((data.portalSupported p edge.2).elim notEntry (fun absent => absent reached))
    · exact False.elim ((data.limboSupported p l edge).elim notEntry (fun absent => absent reached))
    · exact ⟨q,rfl,(flat_marked_manuscript_shell_ENTIRE_descendant_original_focus_iff
        cones limbos data y q different descendant).mp original⟩
  · rintro ⟨q,rfl,inner⟩
    exact (flat_marked_manuscript_shell_ENTIRE_descendant_original_focus_iff
      cones limbos data y q different descendant).mpr inner

theorem flat_marked_manuscript_shell_ENTIRE_core_focus_path_forward
    {C L P : Type u} {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) (y : P)
    (path : Reach (ConeFocus data.core.val entry) focus y) (different : y ≠ entry) :
    Reach (deleteVertex data.core.val entry) focus y := by
  induction path with
  | refl => exact .refl
  | @tail a b before step ih =>
    exact reach_trans (ih step.1)
      (flat_focus_strict_forward data.core.property.1 data.core.property.2.1 step different).1

theorem flat_marked_manuscript_shell_ENTIRE_original_next_focus
    {C L P : Type u} (cones : FiniteListing C) (limbos : FiniteListing L)
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus)
    (y : P) (path : Reach (ConeFocus data.core.val entry) focus y) :
    FocusNext (flatMarkedShellRelation data) (.inr (.inr entry)) (.inr (.inr y)) =
      Option.map (fun q : P => (Sum.inr (Sum.inr q) : Sum C (Sum L P)))
        (FocusNext data.core.val entry y) := by
  by_cases atRoot : y = entry
  · subst y
    rw [focus_next_root_none,focus_next_root_none]
    rfl
  · have descendant := flat_marked_manuscript_shell_ENTIRE_core_focus_path_forward data y path atRoot
    cases child : FocusNext data.core.val entry y with
    | none =>
      cases original : FocusNext (flatMarkedShellRelation data) (.inr (.inr entry)) (.inr (.inr y)) with
      | none => rfl
      | some v =>
        have actual := (focus_next_eq_some_iff _ _ _ _).mp original
        obtain ⟨q,rfl,inner⟩ := (flat_marked_manuscript_shell_ENTIRE_ALL_original_focus_targets
          cones limbos data y atRoot descendant v).mp actual
        have impossible := (focus_next_eq_some_iff _ _ _ _).mpr inner
        rw [child] at impossible
        cases impossible
    | some q =>
      have inner := (focus_next_eq_some_iff _ _ _ _).mp child
      have actual := (flat_marked_manuscript_shell_ENTIRE_descendant_original_focus_iff
        cones limbos data y q atRoot descendant).mpr inner
      exact (focus_next_eq_some_iff _ _ _ _).mpr actual

theorem flat_marked_manuscript_shell_ENTIRE_original_core_focus_iterates
    {C L P : Type u} (cones : FiniteListing C) (limbos : FiniteListing L)
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus) (n : Nat) :
    FocusIterate (flatMarkedShellRelation data) (.inr (.inr entry)) n (.inr (.inr focus)) =
      Option.map (fun q : P => (Sum.inr (Sum.inr q) : Sum C (Sum L P)))
        (FocusIterate data.core.val entry n focus) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (FocusIterate (flatMarkedShellRelation data) (.inr (.inr entry)) n
      (.inr (.inr focus))).bind _ = Option.map
        (fun q : P => (Sum.inr (Sum.inr q) : Sum C (Sum L P)))
        ((FocusIterate data.core.val entry n focus).bind (FocusNext data.core.val entry))
    rw [ih]
    cases child : FocusIterate data.core.val entry n focus with
    | none => rfl
    | some y =>
      exact flat_marked_manuscript_shell_ENTIRE_original_next_focus cones limbos data y
        (focus_reach_iterate_iff.mpr ⟨n,child⟩)

theorem flat_marked_manuscript_focus_iteration_first_step {V : Type u}
    (E : V → V → Prop) (h : V) (n : Nat) (x : V) :
    FocusIterate E h (n+1) x = (FocusNext E h x).bind (FocusIterate E h n) := by
  induction n with
  | zero =>
    change FocusNext E h x = (FocusNext E h x).bind (fun a => some a)
    cases FocusNext E h x <;> rfl
  | succ n ih =>
    change (FocusIterate E h (n+1) x).bind (FocusNext E h) = _
    rw [ih,Option.bind_assoc]
    rfl

theorem flat_marked_manuscript_shell_ENTIRE_original_focus_schedule
    {C L P : Type u} (cones : FiniteListing C) (limbos : FiniteListing L)
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus) (n : Nat) :
    FocusIterate (flatMarkedShellRelation data) (.inr (.inr entry)) (n+1) (.inl portal) =
      Option.map (fun q : P => (Sum.inr (Sum.inr q) : Sum C (Sum L P)))
        (FocusIterate data.core.val entry n focus) := by
  rw [flat_marked_manuscript_focus_iteration_first_step,
    (focus_next_eq_some_iff _ _ _ _).mpr (flat_marked_shell_actual_focus cones limbos data)]
  exact flat_marked_manuscript_shell_ENTIRE_original_core_focus_iterates cones limbos data n


theorem flat_marked_manuscript_graph_iso_ENTIRE_focus_iterates {V W : Type u}
    {E : V → V → Prop} {F : W → W → Prop} (iso : GraphIso E F) (h x : V) (n : Nat) :
    Option.map iso.forward (FocusIterate E h n x) =
      FocusIterate F (iso.forward h) n (iso.forward x) := by
  have next : ∀ a, Option.map iso.forward (FocusNext E h a) =
      FocusNext F (iso.forward h) (iso.forward a) := by
    intro a
    cases original : FocusNext E h a with
    | none =>
      cases mapped : FocusNext F (iso.forward h) (iso.forward a) with
      | none => rfl
      | some b =>
        have focus := (focus_next_eq_some_iff _ _ _ _).mp mapped
        have backward := iso_cone_focus_forward iso.symm focus
        have actual : ConeFocus E h a (iso.backward b) := by
          simpa only [GraphIso.symm,iso.left_inverse] using backward
        have impossible := (focus_next_eq_some_iff _ _ _ _).mpr actual
        rw [original] at impossible
        cases impossible
    | some b =>
      exact ((focus_next_eq_some_iff _ _ _ _).mpr
        (iso_cone_focus_forward iso ((focus_next_eq_some_iff _ _ _ _).mp original))).symm
  induction n with
  | zero => rfl
  | succ n ih =>
    change Option.map iso.forward ((FocusIterate E h n x).bind (FocusNext E h)) =
      (FocusIterate F (iso.forward h) n (iso.forward x)).bind (FocusNext F (iso.forward h))
    rw [← ih]
    cases FocusIterate E h n x with
    | none => rfl
    | some a => exact next a

theorem flat_marked_manuscript_ENTIRE_actual_core_original_focus_schedule {V : Type u}
    (vertices : FiniteListing V) {h x e : V} (graph : FlatStrongGraph V h)
    (focus : ConeFocus graph.val h x e) (valid : T1T2Collapse graph.val e) (n : Nat) :
    FocusIterate graph.val h (n+1) x =
      Option.map Subtype.val (FocusIterate
        (flatMarkedFocusCore graph.property.2.1 graph.property.2.2 focus.1).val
        ⟨h,Ne.symm focus.1,sameSCC_refl _ h⟩
        n ⟨e,cone_focus_root_scc graph.property.1 graph.property.2.1 focus⟩) := by
  let data := flatMarkedActualShellData vertices graph.property.1 graph.property.2.1
    graph.property.2.2 focus valid
  let cones := subtypeListing vertices (DominatorCone graph.val h x)
  let limbos := subtypeListing vertices (FlatMarkedLimboRegion graph.val h x)
  let iso := flatMarkedActualShellGraphIso vertices graph.property.1 graph.property.2.1
    graph.property.2.2 focus valid
  have mapped := flat_marked_manuscript_graph_iso_ENTIRE_focus_iterates iso
    (.inr (.inr ⟨h,Ne.symm focus.1,sameSCC_refl _ h⟩))
    (.inl ⟨x,dominator_cone_self graph.val h x⟩) (n+1)
  have schedule := flat_marked_manuscript_shell_ENTIRE_original_focus_schedule cones limbos data n
  rw [schedule] at mapped
  exact mapped.symm.trans (by rw [Option.map_map]; rfl)

theorem flat_marked_manuscript_ENTIRE_actual_profile_original_focus_word {V : Type u}
    {vertices : FiniteListing V} {h x : V} {graph : FlatStrongGraph V h}
    {c : Nat} {kg : List (Nat × Nat)}
    (profile : FlatMarkedActualShellProfile V vertices h graph x c kg) :
    ∃ portals : List V, portals.length = kg.length+1 ∧
      (∀ n, portals[n]? = FocusIterate graph.val h n x) ∧ portals[kg.length]? = some h := by
  induction profile with
  | terminal vertices h graph =>
    refine ⟨[h],rfl,?_,rfl⟩
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      rw [flat_marked_manuscript_focus_iteration_first_step,focus_next_root_none]
      rfl
  | @step U vertices h x e graph focus valid c kg child ih =>
    obtain ⟨portals,length,exactWord,last⟩ := ih
    refine ⟨x::portals.map Subtype.val,?_,?_,?_⟩
    · simp only [List.length_cons,List.length_map,length]
    · intro n
      cases n with
      | zero => rfl
      | succ n =>
        rw [List.getElem?_cons_succ,List.getElem?_map,exactWord n]
        exact (flat_marked_manuscript_ENTIRE_actual_core_original_focus_schedule vertices graph focus valid n).symm
    · simp only [List.length_cons,List.getElem?_cons_succ,List.getElem?_map,last,Option.map_some]

theorem flat_marked_manuscript_ENTIRE_independent_code_original_focus_word {V : Type u}
    (vertices : FiniteListing V) (h x : V)
    (code : FlatMarkedManuscriptWholeShellCodes vertices h x) :
    ∃ portals : List V, portals.length = code.1.val.1.length+1 ∧
      (∀ n, portals[n]? = FocusIterate (flatMarkedWholeFrameGraph code.2.val).val h n x) ∧
      portals[code.1.val.1.length]? = some h := by
  have profile := flat_marked_recursive_code_actual_profile code.1.val.1 code.1.val.2
    code.1.property.2.1 vertices h code.2.val.1 code.2.val.2
  change FlatMarkedActualShellProfile V vertices h (flatMarkedWholeFrameGraph code.2.val)
    (flatMarkedWholeFrameMark code.2.val) code.1.val.2 code.1.val.1 at profile
  rw [code.2.property] at profile
  exact flat_marked_manuscript_ENTIRE_actual_profile_original_focus_word profile


/-- Deleting the next portal from the ORIGINAL assembled graph leaves
exactly the next deleted SCC of its actual core. No outer shell vertex
can acquire membership in that SCC. -/
theorem flat_marked_manuscript_shell_ENTIRE_next_original_SCC_coordinates
    {C L P : Type u} {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) (v : Sum C (Sum L P)) :
    DeletedSCC (flatMarkedShellRelation data) (.inr (.inr focus)) (.inr (.inr entry)) v ↔
      ∃ q, v = .inr (.inr q) ∧ DeletedSCC data.core.val focus entry q := by
  have entryWall : ∀ a b : Sum C (Sum L P),
      ¬ (∃ p, a = .inr (.inr p)) → (∃ q, b = .inr (.inr q)) →
      flatMarkedShellRelation data a b → b = .inr (.inr focus) := by
    intro a b outside member edge
    obtain ⟨q,rfl⟩ := member
    rcases a with c | (l | p)
    · exact congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) edge.1
    · exact False.elim edge
    · exact False.elim (outside ⟨p,rfl⟩)
  have project : ∀ p w, Reach (deleteVertex (flatMarkedShellRelation data) (.inr (.inr focus)))
      (.inr (.inr p)) w → ∀ q, w = .inr (.inr q) → Reach (deleteVertex data.core.val focus) p q := by
    intro p w path
    induction path with
    | refl =>
      intro q same
      have equal : p = q := Sum.inr.inj (Sum.inr.inj same)
      exact equal ▸ Reach.refl
    | @tail a b before edge ih =>
      intro q same
      subst b
      rcases a with c | (l | r)
      · exact False.elim (edge.2.1 (entryWall _ _ (by rintro ⟨p,equal⟩; cases equal) ⟨q,rfl⟩ edge.2.2))
      · exact False.elim edge.2.2
      · exact .tail (ih r rfl)
          ⟨fun same => edge.1 (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same),
           fun same => edge.2.1 (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same),edge.2.2⟩
  have embed : ∀ p q, Reach (deleteVertex data.core.val focus) p q →
      Reach (deleteVertex (flatMarkedShellRelation data) (.inr (.inr focus)))
        (.inr (.inr p)) (.inr (.inr q)) := by
    intro p q path
    exact reach_map (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P)))
      (fun a b edge => ⟨fun same => edge.1 (Sum.inr.inj (Sum.inr.inj same)),
        fun same => edge.2.1 (Sum.inr.inj (Sum.inr.inj same)),edge.2.2⟩) path
  constructor
  · intro member
    have core : ∃ q, v = .inr (.inr q) := by
      apply Classical.byContradiction
      intro outside
      obtain ⟨a,b,atA,atB,edge,_⟩ := first_entry (S := fun w : Sum C (Sum L P) => ∃ q, w = .inr (.inr q)) member.2.2 outside ⟨entry,rfl⟩
      exact edge.2.1 (entryWall a b atA atB edge.2.2)
    obtain ⟨q,rfl⟩ := core
    exact ⟨q,rfl,fun same => member.1
      (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same),
      project entry _ member.2.1 q rfl,project q _ member.2.2 entry rfl⟩
  · rintro ⟨q,rfl,member⟩
    exact ⟨(fun same => member.1 (Sum.inr.inj (Sum.inr.inj same))),
      embed entry q member.2.1,embed q entry member.2.2⟩

theorem flat_marked_manuscript_ENTIRE_actual_next_original_SCC_coordinates {V : Type u}
    (vertices : FiniteListing V) {h x e : V} (graph : FlatStrongGraph V h)
    (focus : ConeFocus graph.val h x e) (valid : T1T2Collapse graph.val e) (v : V) :
    DeletedSCC graph.val e h v ↔
      ∃ q : {q // DeletedSCC graph.val x h q}, q.val = v ∧
        DeletedSCC (flatMarkedFocusCore graph.property.2.1 graph.property.2.2 focus.1).val
          ⟨e,cone_focus_root_scc graph.property.1 graph.property.2.1 focus⟩
          ⟨h,Ne.symm focus.1,sameSCC_refl _ h⟩ q := by
  let data := flatMarkedActualShellData vertices graph.property.1 graph.property.2.1
    graph.property.2.2 focus valid
  let iso := flatMarkedActualShellGraphIso vertices graph.property.1 graph.property.2.1
    graph.property.2.2 focus valid
  have transport : ∀ w, DeletedSCC graph.val e h (iso.forward w) ↔
      DeletedSCC (flatMarkedShellRelation data)
        (.inr (.inr ⟨e,cone_focus_root_scc graph.property.1 graph.property.2.1 focus⟩))
        (.inr (.inr ⟨h,Ne.symm focus.1,sameSCC_refl _ h⟩)) w :=
    flat_marked_graph_iso_deleted_core iso rfl rfl
  constructor
  · intro member
    have moved := (transport (iso.backward v)).mp (by rw [iso.right_inverse]; exact member)
    obtain ⟨q,same,inside⟩ := (flat_marked_manuscript_shell_ENTIRE_next_original_SCC_coordinates data _).mp moved
    refine ⟨q,?_,inside⟩
    have mapped := congrArg iso.forward same
    exact (iso.right_inverse v).symm.trans mapped |>.symm
  · rintro ⟨q,same,inside⟩
    have moved := (flat_marked_manuscript_shell_ENTIRE_next_original_SCC_coordinates data _).mpr ⟨q,rfl,inside⟩
    have original := (transport (.inr (.inr q))).mpr moved
    change DeletedSCC graph.val e h q.val at original
    exact same ▸ original


theorem flat_marked_manuscript_ENTIRE_actual_next_original_cone_coordinates {V : Type u}
    (vertices : FiniteListing V) {h x e : V} (graph : FlatStrongGraph V h)
    (focus : ConeFocus graph.val h x e) (valid : T1T2Collapse graph.val e)
    (proper : e ≠ h) (v : V) :
    DominatorCone graph.val h e v ↔
      ∃ q : {q // DeletedSCC graph.val x h q}, q.val = v ∧
        DominatorCone (flatMarkedFocusCore graph.property.2.1 graph.property.2.2 focus.1).val
          ⟨h,Ne.symm focus.1,sameSCC_refl _ h⟩
          ⟨e,cone_focus_root_scc graph.property.1 graph.property.2.1 focus⟩ q := by
  let data := flatMarkedActualShellData vertices graph.property.1 graph.property.2.1
    graph.property.2.2 focus valid
  let iso := flatMarkedActualShellGraphIso vertices graph.property.1 graph.property.2.1
    graph.property.2.2 focus valid
  let cones := subtypeListing vertices (DominatorCone graph.val h x)
  let limbos := subtypeListing vertices (FlatMarkedLimboRegion graph.val h x)
  have properCore : (⟨e,cone_focus_root_scc graph.property.1 graph.property.2.1 focus⟩ :
      {q // DeletedSCC graph.val x h q}) ≠ ⟨h,Ne.symm focus.1,sameSCC_refl _ h⟩ :=
    fun same => proper (congrArg Subtype.val same)
  have coordinates := flat_marked_manuscript_shell_ENTIRE_descendant_cone_coordinates
    cones limbos data _ properCore Reach.refl
  have transport : ∀ w, DominatorCone (flatMarkedShellRelation data)
      (.inr (.inr ⟨h,Ne.symm focus.1,sameSCC_refl _ h⟩))
      (.inr (.inr ⟨e,cone_focus_root_scc graph.property.1 graph.property.2.1 focus⟩)) w ↔
      DominatorCone graph.val h e (iso.forward w) := fun _ => iso_dominates_iff iso
  constructor
  · intro member
    have moved := (transport (iso.backward v)).mpr (by rw [iso.right_inverse]; exact member)
    obtain ⟨q,same,inside⟩ := (coordinates _).mp moved
    refine ⟨q,?_,inside⟩
    have mapped := congrArg iso.forward same
    exact ((iso.right_inverse v).symm.trans mapped).symm
  · rintro ⟨q,same,inside⟩
    have original := (transport (.inr (.inr q))).mp ((coordinates _).mpr ⟨q,rfl,inside⟩)
    change DominatorCone graph.val h e q.val at original
    exact same ▸ original

/-- The next shell's literal cone and first-cut limbo, restricted to the
remaining physical stock, are its ORIGINAL whole-graph regions. -/
theorem flat_marked_manuscript_ENTIRE_actual_next_original_regions {V : Type u}
    (vertices : FiniteListing V) {h x e : V} (graph : FlatStrongGraph V h)
    (focus : ConeFocus graph.val h x e) (valid : T1T2Collapse graph.val e) (proper : e ≠ h)
    (q : {q // DeletedSCC graph.val x h q}) :
    let child := flatMarkedFocusCore graph.property.2.1 graph.property.2.2 focus.1
    let root : {q // DeletedSCC graph.val x h q} := ⟨h,Ne.symm focus.1,sameSCC_refl _ h⟩
    let mark : {q // DeletedSCC graph.val x h q} :=
      ⟨e,cone_focus_root_scc graph.property.1 graph.property.2.1 focus⟩
    (DominatorCone graph.val h e q.val ↔ DominatorCone child.val root mark q) ∧
    (DeletedSCC graph.val e h q.val ↔ DeletedSCC child.val mark root q) ∧
    (FlatMarkedLimboRegion graph.val h e q.val ↔ FlatMarkedLimboRegion child.val root mark q) := by
  have cone := flat_marked_manuscript_ENTIRE_actual_next_original_cone_coordinates
    vertices graph focus valid proper q.val
  have scc := flat_marked_manuscript_ENTIRE_actual_next_original_SCC_coordinates
    vertices graph focus valid q.val
  have coneIff : DominatorCone graph.val h e q.val ↔
      DominatorCone (flatMarkedFocusCore graph.property.2.1 graph.property.2.2 focus.1).val
        ⟨h,Ne.symm focus.1,sameSCC_refl _ h⟩
        ⟨e,cone_focus_root_scc graph.property.1 graph.property.2.1 focus⟩ q := by
    rw [cone]
    constructor
    · rintro ⟨p,same,member⟩
      have equal : p = q := Subtype.ext same
      exact equal ▸ member
    · intro member; exact ⟨q,rfl,member⟩
  have sccIff : DeletedSCC graph.val e h q.val ↔
      DeletedSCC (flatMarkedFocusCore graph.property.2.1 graph.property.2.2 focus.1).val
        ⟨e,cone_focus_root_scc graph.property.1 graph.property.2.1 focus⟩
        ⟨h,Ne.symm focus.1,sameSCC_refl _ h⟩ q := by
    rw [scc]
    constructor
    · rintro ⟨p,same,member⟩
      have equal : p = q := Subtype.ext same
      exact equal ▸ member
    · intro member; exact ⟨q,rfl,member⟩
  exact ⟨coneIff,sccIff,and_congr (not_congr coneIff) (not_congr sccIff)⟩

theorem flat_marked_manuscript_ENTIRE_original_graph_canonical_shell_focus_word {V : Type u}
    (vertices : FiniteListing V) {h x : V} (different : x ≠ h)
    (graph : FlatMarkedWholeValidGraph V h x) :
    let code := (flatMarkedManuscriptWholeShellLabels vertices different).forward graph
    ∃ portals : List V, portals.length = code.1.val.1.length+1 ∧
      (∀ n, portals[n]? = FocusIterate graph.val.val h n x) ∧
      portals[code.1.val.1.length]? = some h ∧
      ∀ n a b, portals[n]? = some a → portals[n+1]? = some b →
        ConeFocus graph.val.val h a b ∧
          (b = h ∨ StrictReach (deleteVertex graph.val.val h) a b) := by
  let labels := flatMarkedManuscriptWholeShellLabels vertices different
  let code := labels.forward graph
  obtain ⟨portals,length,exactWord,last⟩ :=
    flat_marked_manuscript_ENTIRE_independent_code_original_focus_word vertices h x code
  have same : flatMarkedWholeFrameGraph code.2.val = graph.val :=
    ((flat_marked_manuscript_ENTIRE_shell_graph_both_inverses vertices different).2.2 code).symm.trans
      (congrArg Subtype.val (labels.left_inverse graph))
  rw [same] at exactWord
  refine ⟨portals,length,exactWord,last,?_⟩
  intro n a b first second
  have atA : FocusIterate graph.val.val h n x = some a := (exactWord n).symm.trans first
  have atB : FocusIterate graph.val.val h (n+1) x = some b := (exactWord (n+1)).symm.trans second
  have step : FocusNext graph.val.val h a = some b := by
    simpa only [FocusIterate,atA,Option.bind_some] using atB
  have actual := (focus_next_eq_some_iff _ _ _ _).mp step
  refine ⟨actual,?_⟩
  by_cases root : b = h
  · exact Or.inl root
  · exact Or.inr (flat_focus_strict_forward graph.val.property.1 graph.val.property.2.1 actual root)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Literal _rows, including the source's row mask. -/
def validHeaderSourceRows (mask n : Nat) : List Nat :=
  (List.range n).map (fun x => (mask >>> (x*n)) &&& (2^n-1))

theorem valid_header_source_rows_ENTIRE_literal_bit (mask n x y : Nat) (hx : x<n) (hy : y<n) :
    ((validHeaderSourceRows mask n).getD x 0).testBit y = mask.testBit (x*n+y) := by
  rw [validHeaderSourceRows,←List.getElem_eq_getD (h := by simp only [List.length_map,List.length_range]; exact hx)]
  simp only [List.getElem_map,List.getElem_range,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one,decide_eq_true hy,Bool.and_true]

/-- The exact source OR/scatter suffix after the current dense digit. -/
def validHeaderSourceScatter : List Nat → Nat → Nat
  | [],_ => 0
  | p::rest,j => (if j.testBit 0 then 2^p else 0) ||| validHeaderSourceScatter rest (j >>> 1)

theorem valid_header_source_scatter_zero (bits : List Nat) : validHeaderSourceScatter bits 0=0 := by
  induction bits with
  | nil => rfl
  | cons p rest ih => simp [validHeaderSourceScatter,ih]

/-- This is the original while j loop. The remaining-list view is bits[k:].
Failure means the original indexed read would be outside bits. -/
def validHeaderSourceScatterLoop (bits : List Nat) (j acc : Nat) : Option Nat :=
  if j=0 then some acc else
    match bits with
    | [] => none
    | p::rest => validHeaderSourceScatterLoop rest (j >>> 1)
        (acc ||| (if j.testBit 0 then 2^p else 0))
termination_by bits.length

theorem valid_header_source_scatter_ENTIRE_actual_loop (bits : List Nat) (j acc : Nat)
    (legal : j<2^bits.length) :
    validHeaderSourceScatterLoop bits j acc = some (acc ||| validHeaderSourceScatter bits j) := by
  induction bits generalizing j acc with
  | nil =>
    have zero : j=0 := by simpa using legal
    subst j
    simp [validHeaderSourceScatterLoop,validHeaderSourceScatter]
  | cons p rest ih =>
    by_cases zero : j=0
    · subst j
      simp [validHeaderSourceScatterLoop,valid_header_source_scatter_zero]
    · have bound : j >>> 1<2^rest.length := by
        rw [Nat.shiftRight_eq_div_pow]
        have positive : 0<2 := by decide
        apply (Nat.div_lt_iff_lt_mul positive).mpr
        simpa only [List.length_cons,Nat.pow_succ] using legal
      rw [validHeaderSourceScatterLoop,ite_eq_right zero,ih _ _ bound]
      simp only [validHeaderSourceScatter,Nat.or_assoc]

/-- ALL packed source masks, in the actual range(1 << len(bits)) order. -/
def validHeaderSourceIterMaskList (bits : List Nat) : List Nat :=
  (List.range (2^bits.length)).map (validHeaderSourceScatter bits)

theorem valid_header_source_scatter_ENTIRE_bits (bits : List Nat) (unique : bits.Nodup)
    (j p : Nat) :
    (validHeaderSourceScatter bits j).testBit p =
      (if p∈bits then j.testBit (bits.idxOf p) else false) := by
  induction bits generalizing j with
  | nil => simp [validHeaderSourceScatter]
  | cons q rest ih =>
    have distinct := List.nodup_cons.mp unique
    rw [validHeaderSourceScatter,Nat.testBit_or,ih distinct.2]
    have digit : (if j.testBit 0 then 2^q else 0).testBit p =
        (decide (q=p) && j.testBit 0) := by
      cases j.testBit 0 <;> simp [Nat.testBit_two_pow]
    rw [digit]
    by_cases same : p=q
    · subst p
      simp [distinct.1]
    · simp [same,Ne.symm same,List.idxOf_cons,Nat.testBit_shiftRight,Nat.add_comm]

/-- The actual sparse mask is exactly the independently chosen arc word,
not a dense integer mistaken for a sparse physical mask. -/
theorem valid_header_source_scatter_ENTIRE_actual_word (bits : List Nat) (unique : bits.Nodup)
    (code : Fin (2^bits.length)) (p : Nat) :
    (validHeaderSourceScatter bits code.val).testBit p = markedTowerRefinedSourceDPMask bits code p := by
  exact valid_header_source_scatter_ENTIRE_bits bits unique code.val p

theorem valid_header_source_iter_masks_ENTIRE_unique (bits : List Nat) (unique : bits.Nodup) :
    (validHeaderSourceIterMaskList bits).Nodup := by
  unfold validHeaderSourceIterMaskList
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem (p := List.nodup_range)
  intro a b aMember bMember different same
  have equal : a=b := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases inside : k<bits.length
    · let p := bits[k]
      have observed := congrArg (fun mask : Nat => mask.testBit p) same
      have member : p∈bits := List.getElem_mem inside
      rw [valid_header_source_scatter_ENTIRE_bits bits unique a p,
        valid_header_source_scatter_ENTIRE_bits bits unique b p,
        ite_eq_left member,ite_eq_left member,unique.idxOf_getElem k inside] at observed
      exact observed
    · have aBound : a<2^bits.length := List.mem_range.mp aMember
      have bBound : b<2^bits.length := List.mem_range.mp bMember
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le aBound
        (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bBound
        (Nat.pow_le_pow_right (by decide) (by omega)))]
  exact different equal


/-- Literal ordered off-diagonal list comprehension in _iter_masks. -/
def validHeaderSourceArcPositions (n : Nat) : List Nat :=
  (List.range n).flatMap (fun x =>
    ((List.range n).filter (fun y => decide (x ≠ y))).map (fun y => x*n+y))

theorem valid_header_source_arc_address_injective {n : Nat} (a b c d : Fin n)
    (same : a.val*n+b.val = c.val*n+d.val) : a=c ∧ b=d := by
  have positive : 0<n := Nat.zero_lt_of_lt b.isLt
  have row := congrArg (fun value : Nat => value/n) same
  have col := congrArg (fun value : Nat => value%n) same
  have first : (a.val*n+b.val)/n=a.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ positive,Nat.div_eq_of_lt b.isLt,Nat.zero_add]
  have second : (c.val*n+d.val)/n=c.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ positive,Nat.div_eq_of_lt d.isLt,Nat.zero_add]
  rw [first,second] at row
  simp only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt b.isLt,Nat.mod_eq_of_lt d.isLt] at col
  exact ⟨Fin.ext row,Fin.ext col⟩

theorem valid_header_source_arc_positions_ENTIRE_membership (n p : Nat) :
    p∈validHeaderSourceArcPositions n ↔
      ∃ a b : Fin n, a≠b ∧ p=a.val*n+b.val := by
  unfold validHeaderSourceArcPositions
  constructor
  · intro member
    obtain ⟨x,hx,member⟩ := List.mem_flatMap.mp member
    obtain ⟨y,hy,same⟩ := List.mem_map.mp member
    have bounds := List.mem_filter.mp hy
    refine ⟨⟨x,List.mem_range.mp hx⟩,⟨y,List.mem_range.mp bounds.1⟩,?_,same.symm⟩
    intro equal
    exact (of_decide_eq_true bounds.2) (congrArg Fin.val equal)
  · rintro ⟨a,b,different,same⟩
    exact List.mem_flatMap.mpr ⟨a.val,List.mem_range.mpr a.isLt,List.mem_map.mpr
      ⟨b.val,List.mem_filter.mpr ⟨List.mem_range.mpr b.isLt,
        decide_eq_true (fun equal => different (Fin.ext equal))⟩,same.symm⟩⟩

theorem valid_header_source_arc_positions_ENTIRE_unique (n : Nat) :
    (validHeaderSourceArcPositions n).Nodup := by
  unfold validHeaderSourceArcPositions
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    exact List.Pairwise.map (fun y => x*n+y)
      (fun a b different same => different (Nat.add_left_cancel same))
      (List.Pairwise.filter _ List.nodup_range)
  · apply List.Pairwise.imp_of_mem (p := List.nodup_range)
    intro x z hx hz different p hp q hq same
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hq
    have equal := valid_header_source_arc_address_injective
      (⟨x,List.mem_range.mp hx⟩ : Fin n)
      ⟨y,List.mem_range.mp (List.mem_filter.mp hy).1⟩
      ⟨z,List.mem_range.mp hz⟩
      ⟨w,List.mem_range.mp (List.mem_filter.mp hw).1⟩ same
    exact different (congrArg Fin.val equal.1)

abbrev ValidHeaderSourceLooplessGraphs (n : Nat) :=
  {E : Fin n → Fin n → Prop // Loopless E}

noncomputable def validHeaderSourceArcWordToGraph (n : Nat)
    (word : MarkedTowerRefinedSourceDPCandidateWord (validHeaderSourceArcPositions n)) :
    ValidHeaderSourceLooplessGraphs n := by
  refine ⟨fun a b => word.val (a.val*n+b.val)=true,?_⟩
  intro a edge
  obtain ⟨c,d,different,same⟩ :=
    (valid_header_source_arc_positions_ENTIRE_membership n _).mp (word.property _ edge)
  have equal := valid_header_source_arc_address_injective a a c d same
  exact different (equal.1.symm.trans equal.2)

noncomputable def validHeaderSourceGraphToArcWord (n : Nat) (graph : ValidHeaderSourceLooplessGraphs n) :
    MarkedTowerRefinedSourceDPCandidateWord (validHeaderSourceArcPositions n) := by
  refine ⟨fun p => decide (∃ a b : Fin n,a.val*n+b.val=p ∧ graph.val a b),?_⟩
  intro p chosen
  obtain ⟨a,b,same,edge⟩ := of_decide_eq_true chosen
  exact (valid_header_source_arc_positions_ENTIRE_membership n p).mpr
    ⟨a,b,(fun equal => graph.property a (equal ▸ edge)),same.symm⟩

noncomputable def validHeaderSourceOriginalGraphWordLabels (n : Nat) :
    LabelIso (ValidHeaderSourceLooplessGraphs n)
      (MarkedTowerRefinedSourceDPCandidateWord (validHeaderSourceArcPositions n)) where
  forward := validHeaderSourceGraphToArcWord n
  backward := validHeaderSourceArcWordToGraph n
  left_inverse := by
    intro graph
    apply Subtype.ext
    funext a b
    apply propext
    change decide (∃ c d : Fin n,c.val*n+d.val=a.val*n+b.val ∧ graph.val c d)=true ↔ graph.val a b
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨c,d,same,edge⟩
      obtain ⟨rfl,rfl⟩ := valid_header_source_arc_address_injective c d a b same
      exact edge
    · intro edge; exact ⟨a,b,rfl,edge⟩
  right_inverse := by
    intro word
    apply Subtype.ext
    funext p
    apply Bool.eq_iff_iff.mpr
    change decide (∃ a b : Fin n,a.val*n+b.val=p ∧
      (validHeaderSourceArcWordToGraph n word).val a b)=true ↔ word.val p=true
    rw [decide_eq_true_eq]
    change (∃ a b : Fin n,a.val*n+b.val=p ∧ word.val (a.val*n+b.val)=true) ↔ word.val p=true
    constructor
    · rintro ⟨a,b,same,chosen⟩; exact same ▸ chosen
    · intro chosen
      obtain ⟨a,b,_,same⟩ := (valid_header_source_arc_positions_ENTIRE_membership n p).mp (word.property p chosen)
      exact ⟨a,b,same.symm,same ▸ chosen⟩

noncomputable def validHeaderSourceOriginalGraphIndexLabels (n : Nat) :
    LabelIso (Fin (2^(validHeaderSourceArcPositions n).length)) (ValidHeaderSourceLooplessGraphs n) :=
  (markedTowerRefinedSourceDPMaskLabels (validHeaderSourceArcPositions n)
    (valid_header_source_arc_positions_ENTIRE_unique n)).trans
    (validHeaderSourceOriginalGraphWordLabels n).symm

theorem valid_header_source_iter_masks_ENTIRE_original_graph_rows (n : Nat)
    (code : Fin (2^(validHeaderSourceArcPositions n).length)) (a b : Fin n) :
    ((validHeaderSourceOriginalGraphIndexLabels n).forward code).val a b ↔
      ((validHeaderSourceRows
        (validHeaderSourceScatter (validHeaderSourceArcPositions n) code.val) n).getD a.val 0).testBit b.val=true := by
  rw [valid_header_source_rows_ENTIRE_literal_bit _ n _ _ a.isLt b.isLt]
  rw [valid_header_source_scatter_ENTIRE_actual_word _ (valid_header_source_arc_positions_ENTIRE_unique n)]
  rfl

theorem valid_header_source_iter_masks_ENTIRE_original_graph_both_inverses (n : Nat) :
    (∀ code, (validHeaderSourceOriginalGraphIndexLabels n).backward
      ((validHeaderSourceOriginalGraphIndexLabels n).forward code)=code) ∧
    (∀ graph, (validHeaderSourceOriginalGraphIndexLabels n).forward
      ((validHeaderSourceOriginalGraphIndexLabels n).backward graph)=graph) ∧
    (validHeaderSourceIterMaskList (validHeaderSourceArcPositions n)).Nodup :=
  ⟨(validHeaderSourceOriginalGraphIndexLabels n).left_inverse,
    (validHeaderSourceOriginalGraphIndexLabels n).right_inverse,
    valid_header_source_iter_masks_ENTIRE_unique _ (valid_header_source_arc_positions_ENTIRE_unique n)⟩


theorem valid_header_source_scatter_ENTIRE_low_bit_guard (j : Nat) :
    j &&& 1 ≠ 0 ↔ j.testBit 0=true := by
  simp only [Nat.and_one_is_mod,Nat.testBit_zero,decide_eq_true_eq]
  omega

/-- Source index k and the remaining-list loop view have the SAME next
read, shifted j, OR update and stop. No fuel cutoff is introduced. -/
theorem valid_header_source_scatter_ENTIRE_indexed_step (bits : List Nat) (k j acc : Nat) :
    validHeaderSourceScatterLoop (bits.drop k) j acc =
      if j=0 then some acc else match bits[k]? with
        | none => none
        | some p => validHeaderSourceScatterLoop (bits.drop (k+1)) (j >>> 1)
          (acc ||| (if j &&& 1 ≠ 0 then 1 <<< p else 0)) := by
  by_cases zero : j=0
  · subst j
    rw [validHeaderSourceScatterLoop.eq_def]
    rfl
  · rw [ite_eq_right zero]
    by_cases inside : k<bits.length
    · rw [List.drop_eq_getElem_cons inside,List.getElem?_eq_getElem inside,
        validHeaderSourceScatterLoop,ite_eq_right zero]
      simp only [Nat.one_shiftLeft,valid_header_source_scatter_ENTIRE_low_bit_guard]
    · have last : bits.length≤k := by omega
      rw [List.drop_eq_nil_iff.mpr last,List.getElem?_eq_none last,
        validHeaderSourceScatterLoop,ite_eq_right zero]

/-- Actual default loopless generator: every inner while succeeds on
its DERIVED full source-width domain. -/
def validHeaderSourceActualIterMasks (n : Nat) : Option (List Nat) :=
  (List.range (2^(validHeaderSourceArcPositions n).length)).mapM
    (fun j => validHeaderSourceScatterLoop (validHeaderSourceArcPositions n) j 0)

theorem valid_header_source_iter_masks_ENTIRE_actual_execution (n : Nat) :
    validHeaderSourceActualIterMasks n =
      some (validHeaderSourceIterMaskList (validHeaderSourceArcPositions n)) := by
  have run : ∀ entries : List Nat,
      (∀ j∈entries,j<2^(validHeaderSourceArcPositions n).length) →
      entries.mapM (fun j => validHeaderSourceScatterLoop (validHeaderSourceArcPositions n) j 0) =
        some (entries.map (validHeaderSourceScatter (validHeaderSourceArcPositions n))) := by
    intro entries bounds
    induction entries with
    | nil => rfl
    | cons j rest ih =>
      have first := valid_header_source_scatter_ENTIRE_actual_loop
        (validHeaderSourceArcPositions n) j 0 (bounds j List.mem_cons_self)
      have later := ih (fun value member => bounds value (List.mem_cons_of_mem _ member))
      simp only [List.mapM_cons,first,Nat.zero_or,later,List.map_cons]
      rfl
  exact run _ (fun j member => List.mem_range.mp member)

noncomputable def validHeaderSourceLooplessGraphListing (n : Nat) :
    FiniteListing (ValidHeaderSourceLooplessGraphs n) :=
  subtypeListing (relationListing (finListing n).elements (finListing n).complete) Loopless

def validHeaderSourceMaskMatrix (n mask : Nat) (a b : Fin n) : Bool :=
  ((validHeaderSourceRows mask n).getD a.val 0).testBit b.val

theorem valid_header_source_mask_ENTIRE_fin_range_order (n : Nat) :
    (finListing n).elements.map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp [finListing]
  · intro i first second
    simp only [finListing,List.getElem_map,List.getElem_finRange,List.getElem_range]
    rfl

theorem valid_header_source_iter_masks_ENTIRE_original_graph_observation (n : Nat)
    (observe : (Fin n → Fin n → Bool) → Int) :
    ((validHeaderSourceIterMaskList (validHeaderSourceArcPositions n)).map
      (fun mask => observe (validHeaderSourceMaskMatrix n mask))).sum =
      ((validHeaderSourceLooplessGraphListing n).elements.map
        (fun graph => observe (fun a b => decide (graph.val a b)))).sum := by
  let labels := validHeaderSourceOriginalGraphIndexLabels n
  let weight := fun j : Nat => observe
    (validHeaderSourceMaskMatrix n (validHeaderSourceScatter (validHeaderSourceArcPositions n) j))
  have moved := weighted_sum_relabel_integer (finListing (2^(validHeaderSourceArcPositions n).length))
    (validHeaderSourceLooplessGraphListing n) labels (fun code => weight code.val)
    (fun graph => observe (fun a b => decide (graph.val a b))) (fun code => by
      apply congrArg observe
      funext a b
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      exact (valid_header_source_iter_masks_ENTIRE_original_graph_rows n code a b).symm)
  have order := congrArg (fun entries : List Nat => (entries.map weight).sum)
    (valid_header_source_mask_ENTIRE_fin_range_order (2^(validHeaderSourceArcPositions n).length))
  rw [List.map_map] at order
  simpa only [validHeaderSourceIterMaskList,List.map_map,Function.comp_def,weight] using order.symm.trans moved

/-- Whole all-order source iterator + native row decoding + original
loopless graph population, with no repeats and every graph observation. -/
theorem valid_header_source_iter_masks_ENTIRE_original_stock_census (n : Nat) :
    ∃ masks, validHeaderSourceActualIterMasks n=some masks ∧ masks.Nodup ∧
      ∀ observe : (Fin n → Fin n → Bool) → Int,
        (masks.map (fun mask => observe (validHeaderSourceMaskMatrix n mask))).sum =
          ((validHeaderSourceLooplessGraphListing n).elements.map
            (fun graph => observe (fun a b => decide (graph.val a b)))).sum :=
  ⟨_,valid_header_source_iter_masks_ENTIRE_actual_execution n,
    valid_header_source_iter_masks_ENTIRE_unique _ (valid_header_source_arc_positions_ENTIRE_unique n),
    valid_header_source_iter_masks_ENTIRE_original_graph_observation n⟩

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- ONE source T2M/strong-SOME context. Election and direct public calls
are views of this field, never separately stored copies. Other global
namespace aliases are reviewed separately; this closes the T2M join. -/
structure ValidHeaderSourceSharedT2MState (Other : Type) where
  electionMemo : StandaloneValidHeaderElectionCountMemo
  everywhere : StandaloneEverywhereFlatState
  robinson : StandaloneValidHeaderStrongRobinsonCaches
  t2m : StandaloneValidHeaderStrongSomeCaches
  selfcore : StandaloneValidHeaderSelfcoreMidQueryState Other

def validHeaderSourceSharedT2MView {Other : Type} (state : ValidHeaderSourceSharedT2MState Other) :
    ValidHeaderCompleteSelectorState Other :=
  ⟨(state.electionMemo,(state.everywhere,state.t2m)),(state.robinson,state.t2m),state.selfcore⟩

def ValidHeaderSourceSharedT2MModels {Other : Type} (state : ValidHeaderSourceSharedT2MState Other) : Prop :=
  StandaloneValidHeaderElectionCountMemoModels state.electionMemo ∧
  StandaloneEverywhereFlatModels state.everywhere ∧
  StandaloneValidHeaderStrongRobinsonModels state.robinson ∧
  StandaloneValidHeaderStrongSomeCachesModels state.t2m ∧
  StandaloneValidHeaderSelfcoreMidQueryModels state.selfcore ∧
  StandaloneValidHeaderSelfcoreIsZeroCacheModels state.selfcore.alphabet

theorem valid_header_source_shared_T2M_ENTIRE_both_input_views {Other : Type}
    (state : ValidHeaderSourceSharedT2MState Other) :
    (validHeaderSourceSharedT2MView state).elections.2.2 = state.t2m ∧
    (validHeaderSourceSharedT2MView state).strong.2 = state.t2m := ⟨rfl,rfl⟩

theorem valid_header_source_shared_T2M_ENTIRE_view_models {Other : Type}
    (state : ValidHeaderSourceSharedT2MState Other) (valid : ValidHeaderSourceSharedT2MModels state) :
    ValidHeaderCompleteSelectorModels (validHeaderSourceSharedT2MView state) :=
  ⟨⟨valid.1,valid.2.1,valid.2.2.2.1⟩,⟨valid.2.2.1,valid.2.2.2.1⟩,
    valid.2.2.2.2.1,valid.2.2.2.2.2⟩

/-- Extract the ACTUAL active helper's emitted context. Synchronizing the
other adapter view is representation, not an extra source cache write. -/
def validHeaderSourceSharedT2MFromResult {Other : Type} (key : ValidHeaderCompleteSelectorKey)
    (result : ValidHeaderCompleteSelectorState Other) : ValidHeaderSourceSharedT2MState Other where
  electionMemo := result.elections.1
  everywhere := result.elections.2.1
  robinson := result.strong.1
  t2m := match key with
    | .electionSome | .electionEvery => result.elections.2.2
    | _ => result.strong.2
  selfcore := result.selfcore

theorem valid_header_source_shared_T2M_ENTIRE_emitted_models {Other : Type}
    (key : ValidHeaderCompleteSelectorKey) (result : ValidHeaderCompleteSelectorState Other)
    (valid : ValidHeaderCompleteSelectorModels result) :
    ValidHeaderSourceSharedT2MModels (validHeaderSourceSharedT2MFromResult key result) := by
  cases key <;>
    exact ⟨valid.1.1,valid.1.2.1,valid.2.1.1,by first | exact valid.1.2.2 | exact valid.2.1.2,
      valid.2.2.1,valid.2.2.2⟩

/-- Literal six helper calls, each receiving the SAME live T2M context.
There is no independent election/strong cache choice in this state. -/
def validHeaderSourceSharedT2MQuery {Other : Type} (key : ValidHeaderCompleteSelectorKey) (nmax : Int)
    (state : ValidHeaderSourceSharedT2MState Other) : Option (List Int × ValidHeaderSourceSharedT2MState Other) :=
  match key with
  | .electionSome =>
      let result := oeisLabeledElectionIntegerSequence .some nmax (state.electionMemo,(state.everywhere,state.t2m))
      some (result.1,{state with electionMemo := result.2.1, everywhere := result.2.2.1,t2m := result.2.2.2})
  | .electionEvery =>
      let result := oeisLabeledElectionIntegerSequence .every nmax (state.electionMemo,(state.everywhere,state.t2m))
      some (result.1,{state with electionMemo := result.2.1, everywhere := result.2.2.1,t2m := result.2.2.2})
  | .strongSome =>
      let result := oeisStrongSomeHeaderIntegerSequence nmax state.t2m
      some (result.1,{state with t2m := result.2})
  | .strongNo =>
      let result := oeisStrongNoHeaderIntegerSequence nmax (state.robinson,state.t2m)
      some (result.1,{state with robinson := result.2.1,t2m := result.2.2})
  | .strongTwo =>
      let result := oeisStrongTwoHeadersIntegerSequence nmax state.t2m
      some (result.1,{state with t2m := result.2})
  | .selfcore =>
      (selfcoreSourceActualIntegerSequence nmax state.selfcore).map
        (fun result => (result.1,{state with selfcore := result.2}))

theorem valid_header_source_shared_T2M_ENTIRE_actual_call_adapter {Other : Type}
    (key : ValidHeaderCompleteSelectorKey) (nmax : Int) (state : ValidHeaderSourceSharedT2MState Other) :
    validHeaderSourceSharedT2MQuery key nmax state =
      (validHeaderCompleteSelectorQuery key nmax (validHeaderSourceSharedT2MView state)).map
        (fun result => (result.1,validHeaderSourceSharedT2MFromResult key result.2)) := by
  cases key <;> try rfl
  simp only [validHeaderSourceSharedT2MQuery,validHeaderCompleteSelectorQuery,
    validHeaderSourceSharedT2MView,validHeaderSourceSharedT2MFromResult,Option.map_map]
  rfl

theorem valid_header_source_shared_T2M_ENTIRE_ALL_six_original_counts {Other : Type}
    (key : ValidHeaderCompleteSelectorKey) (nmax : Int) (state : ValidHeaderSourceSharedT2MState Other)
    (valid : ValidHeaderSourceSharedT2MModels state) :
    ∃ values updated, validHeaderSourceSharedT2MQuery key nmax state=some (values,updated) ∧
      values=(List.range' (validHeaderCompleteSelectorOffset key)
        (nmax.toNat+1-validHeaderCompleteSelectorOffset key)).map
          (fun n => (validHeaderCompleteSelectorNumber key n : Int)) ∧
      ValidHeaderSourceSharedT2MModels updated := by
  obtain ⟨values,updated,run,counted,models⟩ := valid_header_complete_selector_ALL_six_execution_models
    key nmax (validHeaderSourceSharedT2MView state) (valid_header_source_shared_T2M_ENTIRE_view_models state valid)
  refine ⟨values,validHeaderSourceSharedT2MFromResult key updated,?_,counted,
    valid_header_source_shared_T2M_ENTIRE_emitted_models key updated models⟩
  rw [valid_header_source_shared_T2M_ENTIRE_actual_call_adapter,run]
  rfl

theorem valid_header_source_shared_T2M_ENTIRE_from_input_view {Other : Type}
    (key : ValidHeaderCompleteSelectorKey) (state : ValidHeaderSourceSharedT2MState Other) :
    validHeaderSourceSharedT2MFromResult key (validHeaderSourceSharedT2MView state)=state := by
  cases key <;> rfl

theorem valid_header_source_shared_T2M_ENTIRE_below_offset_no_changes {Other : Type}
    (key : ValidHeaderCompleteSelectorKey) (nmax : Int)
    (below : nmax<(validHeaderCompleteSelectorOffset key : Int)) (state : ValidHeaderSourceSharedT2MState Other) :
    validHeaderSourceSharedT2MQuery key nmax state=some ([],state) := by
  rw [valid_header_source_shared_T2M_ENTIRE_actual_call_adapter,
    valid_header_complete_selector_BELOW_offset_unchanged key nmax below,
    Option.map_some,valid_header_source_shared_T2M_ENTIRE_from_input_view]

/-- Literal string dispatch and ValueError payload from the pinned source. -/
def validHeaderSourceSharedT2MSelector {Other : Type} (name : String) (nmax : Int)
    (state : ValidHeaderSourceSharedT2MState Other) :
    Option (Except String (List Int × ValidHeaderSourceSharedT2MState Other)) :=
  match validHeaderCompleteSelectorDictionary.lookup name with
  | none => some (.error ("unknown valid-header sequence: "++name))
  | some key => (validHeaderSourceSharedT2MQuery key nmax state).map Except.ok

theorem valid_header_source_shared_T2M_ENTIRE_literal_known_selector {Other : Type}
    (name : String) (offset : Nat) (known : standaloneValidHeaderSourceOffsets.lookup name=some offset)
    (nmax : Int) (state : ValidHeaderSourceSharedT2MState Other) (valid : ValidHeaderSourceSharedT2MModels state) :
    ∃ key values updated, validHeaderCompleteSelectorDictionary.lookup name=some key ∧
      validHeaderCompleteSelectorOffset key=offset ∧
      validHeaderSourceSharedT2MSelector name nmax state=some (.ok (values,updated)) ∧
      values=(List.range' offset (nmax.toNat+1-offset)).map
        (fun n => (validHeaderCompleteSelectorNumber key n : Int)) ∧
      ValidHeaderSourceSharedT2MModels updated := by
  rw [valid_header_complete_selector_dictionary_lookup] at known
  cases found : validHeaderCompleteSelectorDictionary.lookup name with
  | none => simp only [found,Option.map_none] at known; cases known
  | some key =>
      have same : validHeaderCompleteSelectorOffset key=offset := by
        simpa only [found,Option.map_some,Option.some.injEq] using known
      obtain ⟨values,updated,run,counted,models⟩ :=
        valid_header_source_shared_T2M_ENTIRE_ALL_six_original_counts key nmax state valid
      refine ⟨key,values,updated,rfl,same,?_,same ▸ counted,models⟩
      simp only [validHeaderSourceSharedT2MSelector,found,run,Option.map_some]

theorem valid_header_source_shared_T2M_ENTIRE_unknown_selector {Other : Type}
    (name : String) (unknown : standaloneValidHeaderSourceOffsets.lookup name=none)
    (nmax : Int) (state : ValidHeaderSourceSharedT2MState Other) :
    validHeaderSourceSharedT2MSelector name nmax state=some (.error ("unknown valid-header sequence: "++name)) := by
  rw [valid_header_complete_selector_dictionary_lookup] at unknown
  cases found : validHeaderCompleteSelectorDictionary.lookup name with
  | none => rw [validHeaderSourceSharedT2MSelector,found]
  | some key => simp only [found,Option.map_some] at unknown; cases unknown

def validHeaderSourceSharedT2MRequests {Other : Type} :
    List (ValidHeaderCompleteSelectorKey × Int) → ValidHeaderSourceSharedT2MState Other →
    Option (List (List Int) × ValidHeaderSourceSharedT2MState Other)
  | [],state => some ([],state)
  | request::rest,state => (validHeaderSourceSharedT2MQuery request.1 request.2 state).bind
      (fun first => (validHeaderSourceSharedT2MRequests rest first.2).map
        (fun later => (first.1::later.1,later.2)))

theorem valid_header_source_shared_T2M_ENTIRE_mixed_history_original_counts {Other : Type}
    (requests : List (ValidHeaderCompleteSelectorKey × Int))
    (state : ValidHeaderSourceSharedT2MState Other) (valid : ValidHeaderSourceSharedT2MModels state) :
    ∃ values updated, validHeaderSourceSharedT2MRequests requests state=some (values,updated) ∧
      values=requests.map (fun request =>
        (List.range' (validHeaderCompleteSelectorOffset request.1)
          (request.2.toNat+1-validHeaderCompleteSelectorOffset request.1)).map
            (fun n => (validHeaderCompleteSelectorNumber request.1 n : Int))) ∧
      ValidHeaderSourceSharedT2MModels updated ∧
      (validHeaderSourceSharedT2MView updated).elections.2.2 = (validHeaderSourceSharedT2MView updated).strong.2 := by
  induction requests generalizing state with
  | nil => exact ⟨[],state,rfl,rfl,valid,rfl⟩
  | cons request rest ih =>
      obtain ⟨first,next,run,counted,models⟩ :=
        valid_header_source_shared_T2M_ENTIRE_ALL_six_original_counts request.1 request.2 state valid
      obtain ⟨later,updated,executed,total,lastModels,aliases⟩ := ih next models
      refine ⟨first::later,updated,?_,?_,lastModels,aliases⟩
      · simp only [validHeaderSourceSharedT2MRequests,run,Option.bind_some,executed,Option.map_some]
      · rw [List.map_cons,counted,total]

def validHeaderSourceSharedT2MInitial {Other : Type} : ValidHeaderSourceSharedT2MState Other :=
  validHeaderSourceSharedT2MFromResult .electionSome validHeaderCompleteSelectorInitial

theorem valid_header_source_shared_T2M_ENTIRE_cold_models {Other : Type} :
    ValidHeaderSourceSharedT2MModels (validHeaderSourceSharedT2MInitial (Other:=Other)) :=
  valid_header_source_shared_T2M_ENTIRE_emitted_models .electionSome _ valid_header_complete_selector_initial_models

theorem valid_header_source_shared_T2M_ENTIRE_cold_mixed_history {Other : Type}
    (requests : List (ValidHeaderCompleteSelectorKey × Int)) :
    ∃ values updated, validHeaderSourceSharedT2MRequests requests
      (validHeaderSourceSharedT2MInitial (Other:=Other))=some (values,updated) ∧
      values=requests.map (fun request =>
        (List.range' (validHeaderCompleteSelectorOffset request.1)
          (request.2.toNat+1-validHeaderCompleteSelectorOffset request.1)).map
            (fun n => (validHeaderCompleteSelectorNumber request.1 n : Int))) ∧
      ValidHeaderSourceSharedT2MModels updated ∧
      (validHeaderSourceSharedT2MView updated).elections.2.2 = (validHeaderSourceSharedT2MView updated).strong.2 :=
  valid_header_source_shared_T2M_ENTIRE_mixed_history_original_counts requests _
    valid_header_source_shared_T2M_ENTIRE_cold_models


/-- The second public selector receives the EXACT context emitted by the
first election callback, across arbitrary signed inclusive bounds. -/
theorem valid_header_source_shared_T2M_ENTIRE_election_then_strong_trace {Other : Type}
    (electionBound strongBound : Int) (state : ValidHeaderSourceSharedT2MState Other) :
    let election := oeisLabeledElectionIntegerSequence .some electionBound
      (state.electionMemo,(state.everywhere,state.t2m))
    let strong := oeisStrongSomeHeaderIntegerSequence strongBound election.2.2.2
    validHeaderSourceSharedT2MRequests [(.electionSome,electionBound),(.strongSome,strongBound)] state =
      some ([election.1,strong.1],{state with electionMemo := election.2.1,everywhere := election.2.2.1,t2m := strong.2}) := by
  rfl

/-- The reverse public-call order uses that SAME global context as well. -/
theorem valid_header_source_shared_T2M_ENTIRE_strong_then_election_trace {Other : Type}
    (strongBound electionBound : Int) (state : ValidHeaderSourceSharedT2MState Other) :
    let strong := oeisStrongSomeHeaderIntegerSequence strongBound state.t2m
    let election := oeisLabeledElectionIntegerSequence .some electionBound
      (state.electionMemo,(state.everywhere,strong.2))
    validHeaderSourceSharedT2MRequests [(.strongSome,strongBound),(.electionSome,electionBound)] state =
      some ([strong.1,election.1],{state with electionMemo := election.2.1,everywhere := election.2.2.1,t2m := election.2.2.2}) := by
  rfl

/-- A key observed in the actual election-emitted global context is an
immediate DIRECT strong hit, with the exact same global cache retained. -/
theorem valid_header_source_shared_T2M_ENTIRE_election_emitted_direct_hit {Other : Type}
    (bound : Int) (state : ValidHeaderSourceSharedT2MState Other)
    (values : List Int) (updated : ValidHeaderSourceSharedT2MState Other)
    (run : validHeaderSourceSharedT2MQuery .electionSome bound state=some (values,updated))
    (n : Nat) (value : Int)
    (hit : ((oeisLabeledElectionIntegerSequence .some bound
      (state.electionMemo,(state.everywhere,state.t2m))).2.2.2).1.lookup (n,"some")=some value) :
    standaloneValidHeaderStrongSomeCachedQuery n (validHeaderSourceSharedT2MView updated).strong.2 =
      (some value,updated.t2m) := by
  have physical : (oeisLabeledElectionIntegerSequence .some bound
      (state.electionMemo,(state.everywhere,state.t2m))).2.2.2 = updated.t2m :=
    congrArg (fun result : List Int × ValidHeaderSourceSharedT2MState Other => result.2.t2m)
      (Option.some.inj run)
  have actual : updated.t2m.1.lookup (n,"some")=some value := by rw [←physical];exact hit
  exact standalone_valid_header_strong_some_cached_query_hit n updated.t2m value actual

/-- A stored direct strong key is the very key read by an election-SOME
callback. This is lookup/return/cache correspondence, not only equal counts. -/
theorem valid_header_source_shared_T2M_ENTIRE_direct_key_election_callback_hit {Other : Type}
    (state : ValidHeaderSourceSharedT2MState Other) (n : Nat) (value : Int)
    (hit : state.t2m.1.lookup (n,"some")=some value) :
    standaloneValidHeaderElectionCallback .some n
      ((validHeaderSourceSharedT2MView state).elections.2) = (value,(state.everywhere,state.t2m)) := by
  change ((standaloneValidHeaderStrongSomeCachedQuery n state.t2m).1.getD 0,
    (state.everywhere,(standaloneValidHeaderStrongSomeCachedQuery n state.t2m).2)) = _
  rw [standalone_valid_header_strong_some_cached_query_hit n state.t2m value hit]
  rfl

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem valid_header_source_dense_arc_ENTIRE_address_bound {n : Nat} (a b : Fin n) :
    a.val*n+b.val<n*n := by
  calc
    a.val*n+b.val<a.val*n+n := Nat.add_lt_add_left b.isLt _
    _=(a.val+1)*n := by rw [Nat.add_mul,Nat.one_mul]
    _≤n*n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt a.isLt)

theorem valid_header_source_dense_arc_ENTIRE_address_coverage (n p : Nat) (inside : p<n*n) :
    ∃ a b : Fin n, a.val*n+b.val=p := by
  have positive : 0<n := by
    by_cases zero : n=0
    · simp only [zero,Nat.zero_mul,Nat.not_lt_zero] at inside
    · omega
  refine ⟨⟨p/n,(Nat.div_lt_iff_lt_mul positive).mpr inside⟩,⟨p%n,Nat.mod_lt _ positive⟩,?_⟩
  simpa only [Nat.mul_comm] using Nat.div_add_mod p n

def validHeaderSourceDenseWordRelation (n : Nat)
    (word : MarkedTowerRefinedSourceDPCandidateWord (List.range (n*n))) : Fin n → Fin n → Prop :=
  fun a b => word.val (a.val*n+b.val)=true

noncomputable def validHeaderSourceRelationToDenseWord (n : Nat) (E : Fin n → Fin n → Prop) :
    MarkedTowerRefinedSourceDPCandidateWord (List.range (n*n)) := by
  refine ⟨fun p => decide (∃ a b : Fin n,a.val*n+b.val=p ∧ E a b),?_⟩
  intro p chosen
  obtain ⟨a,b,same,_⟩ := of_decide_eq_true chosen
  exact List.mem_range.mpr (same ▸ valid_header_source_dense_arc_ENTIRE_address_bound a b)

/-- Unrestricted physical relations, INCLUDING all diagonal choices. -/
noncomputable def validHeaderSourceDenseGraphWordLabels (n : Nat) :
    LabelIso (Fin n → Fin n → Prop)
      (MarkedTowerRefinedSourceDPCandidateWord (List.range (n*n))) where
  forward := validHeaderSourceRelationToDenseWord n
  backward := validHeaderSourceDenseWordRelation n
  left_inverse := by
    intro E
    funext a b
    apply propext
    change decide (∃ c d : Fin n,c.val*n+d.val=a.val*n+b.val ∧ E c d)=true ↔ E a b
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨c,d,same,edge⟩
      obtain ⟨rfl,rfl⟩ := valid_header_source_arc_address_injective c d a b same
      exact edge
    · intro edge; exact ⟨a,b,rfl,edge⟩
  right_inverse := by
    intro word
    apply Subtype.ext
    funext p
    apply Bool.eq_iff_iff.mpr
    change decide (∃ a b : Fin n,a.val*n+b.val=p ∧
      validHeaderSourceDenseWordRelation n word a b)=true ↔ word.val p=true
    rw [decide_eq_true_eq]
    change (∃ a b : Fin n,a.val*n+b.val=p ∧ word.val (a.val*n+b.val)=true) ↔ word.val p=true
    constructor
    · rintro ⟨a,b,same,chosen⟩; exact same ▸ chosen
    · intro chosen
      obtain ⟨a,b,same⟩ := valid_header_source_dense_arc_ENTIRE_address_coverage n p
        (List.mem_range.mp (word.property p chosen))
      exact ⟨a,b,same,same ▸ chosen⟩

noncomputable def validHeaderSourceDenseMaskGraphLabels (n : Nat) :
    LabelIso (Fin (2^(n*n))) (Fin n → Fin n → Prop) :=
  let widths : LabelIso (Fin (2^(n*n))) (Fin (2^(List.range (n*n)).length)) := {
    forward := fun code => ⟨code.val,by simpa only [List.length_range] using code.isLt⟩
    backward := fun code => ⟨code.val,by simpa only [List.length_range] using code.isLt⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  widths.trans ((markedTowerRefinedSourceDPMaskLabels (List.range (n*n)) List.nodup_range).trans
    (validHeaderSourceDenseGraphWordLabels n).symm)

theorem valid_header_source_dense_masks_ENTIRE_original_relation_rows (n : Nat)
    (code : Fin (2^(n*n))) (a b : Fin n) :
    (validHeaderSourceDenseMaskGraphLabels n).forward code a b ↔
      validHeaderSourceMaskMatrix n code.val a b=true := by
  rw [validHeaderSourceMaskMatrix,valid_header_source_rows_ENTIRE_literal_bit _ n _ _ a.isLt b.isLt]
  have inside := valid_header_source_dense_arc_ENTIRE_address_bound a b
  have index : (List.range (n*n)).idxOf (a.val*n+b.val)=a.val*n+b.val := by
    have old := (List.nodup_range : (List.range (n*n)).Nodup).idxOf_getElem (a.val*n+b.val)
      (by simpa only [List.length_range] using inside)
    simpa only [List.getElem_range] using old
  change (if a.val*n+b.val∈List.range (n*n)
    then code.val.testBit ((List.range (n*n)).idxOf (a.val*n+b.val)) else false)=true ↔ _
  rw [ite_eq_left (List.mem_range.mpr inside),index]

theorem valid_header_source_dense_masks_ENTIRE_original_relation_both_inverses (n : Nat) :
    (∀ code, (validHeaderSourceDenseMaskGraphLabels n).backward
      ((validHeaderSourceDenseMaskGraphLabels n).forward code)=code) ∧
    (∀ E, (validHeaderSourceDenseMaskGraphLabels n).forward
      ((validHeaderSourceDenseMaskGraphLabels n).backward E)=E) :=
  ⟨(validHeaderSourceDenseMaskGraphLabels n).left_inverse,
    (validHeaderSourceDenseMaskGraphLabels n).right_inverse⟩

noncomputable def validHeaderSourceDenseGraphListing (n : Nat) :
    FiniteListing (Fin n → Fin n → Prop) :=
  relationListing (finListing n).elements (finListing n).complete

theorem valid_header_source_dense_masks_ENTIRE_original_relation_observation (n : Nat)
    (observe : (Fin n → Fin n → Bool) → Int) :
    ((List.range (2^(n*n))).map (fun mask => observe (validHeaderSourceMaskMatrix n mask))).sum =
      ((validHeaderSourceDenseGraphListing n).elements.map
        (fun E => observe (fun a b => decide (E a b)))).sum := by
  let weight := fun j : Nat => observe (validHeaderSourceMaskMatrix n j)
  have moved := weighted_sum_relabel_integer (finListing (2^(n*n)))
    (validHeaderSourceDenseGraphListing n) (validHeaderSourceDenseMaskGraphLabels n)
    (fun code => weight code.val) (fun E => observe (fun a b => decide (E a b))) (fun code => by
      apply congrArg observe
      funext a b
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      exact (valid_header_source_dense_masks_ENTIRE_original_relation_rows n code a b).symm)
  have order := congrArg (fun entries : List Nat => (entries.map weight).sum)
    (valid_header_source_mask_ENTIRE_fin_range_order (2^(n*n)))
  rw [List.map_map] at order
  exact order.symm.trans moved

/-- The two actual _iter_masks branches, retaining loops=True's literal
range and loops=False's original scatter loop. -/
def validHeaderSourceIterMasksQuery (n : Nat) (loops : Bool) : Option (List Nat) :=
  if loops then some (List.range (2^(n*n))) else validHeaderSourceActualIterMasks n

def ValidHeaderSourceModeGraphs (n : Nat) : Bool → Type
  | false => ValidHeaderSourceLooplessGraphs n
  | true => Fin n → Fin n → Prop

noncomputable def validHeaderSourceModeGraphListing (n : Nat) :
    (loops : Bool) → FiniteListing (ValidHeaderSourceModeGraphs n loops)
  | false => validHeaderSourceLooplessGraphListing n
  | true => validHeaderSourceDenseGraphListing n

noncomputable def validHeaderSourceModeGraphMatrix (n : Nat) :
    (loops : Bool) → ValidHeaderSourceModeGraphs n loops → Fin n → Fin n → Bool
  | false,graph => fun a b => decide (graph.val a b)
  | true,E => fun a b => decide (E a b)

/-- BOTH whole original graph stocks, not a loopless proxy for the dense
branch. Actual source execution, no repeats and ALL graph observations. -/
theorem valid_header_source_iter_masks_ENTIRE_BOTH_modes_original_stock_census (n : Nat) (loops : Bool) :
    ∃ masks, validHeaderSourceIterMasksQuery n loops=some masks ∧ masks.Nodup ∧
      ∀ observe : (Fin n → Fin n → Bool) → Int,
        (masks.map (fun mask => observe (validHeaderSourceMaskMatrix n mask))).sum =
          ((validHeaderSourceModeGraphListing n loops).elements.map
            (fun graph => observe (validHeaderSourceModeGraphMatrix n loops graph))).sum := by
  cases loops with
  | false => exact valid_header_source_iter_masks_ENTIRE_original_stock_census n
  | true =>
      exact ⟨List.range (2^(n*n)),rfl,List.nodup_range,
        valid_header_source_dense_masks_ENTIRE_original_relation_observation n⟩

/-- The EXACT source row width: even a dense mask cannot yield an out-of-
range vertex to the later SCC bit scanner. -/
theorem valid_header_source_rows_ENTIRE_native_length (mask n : Nat) :
    (validHeaderSourceRows mask n).length=n := by simp only [validHeaderSourceRows,List.length_map,List.length_range]

theorem valid_header_source_rows_ENTIRE_native_row_width (mask n x : Nat) :
    (validHeaderSourceRows mask n).getD x 0<2^n := by
  apply Nat.lt_pow_two_of_testBit
  intro p outside
  by_cases inside : x<n
  · rw [validHeaderSourceRows,←List.getElem_eq_getD
      (h := by simp only [List.length_map,List.length_range];exact inside)]
    simp only [List.getElem_map,List.getElem_range,Nat.testBit_and,
      Nat.testBit_two_pow_sub_one,decide_eq_false (Nat.not_lt.mpr outside),Bool.and_false]
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none
      (by rw [valid_header_source_rows_ENTIRE_native_length];omega)]
    simp

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal

/-- Nonnegative operand AND the two's-complement complement of another
nonnegative operand. Its pointwise semantics fixes the actual Python operation. -/
def validHeaderSourceAndComplement (a b : Nat) : Nat :=
  Nat.bitwise (fun x y => x && !y) a b

theorem valid_header_source_and_complement_ENTIRE_bits (a b i : Nat) :
    (validHeaderSourceAndComplement a b).testBit i = (a.testBit i && !b.testBit i) :=
  Nat.testBit_bitwise (by rfl) a b i

theorem valid_header_source_neighbor_ENTIRE_low_bit_exists (r : Nat) (positive : r≠0) :
    ∃ k, validHeaderSourceAndComplement r (r-1)=2^k ∧ r.testBit k=true ∧
      (∀ i, i<k → r.testBit i=false) ∧
      ∀ i, (r &&& (r-1)).testBit i = (r.testBit i && decide (i≠k)) := by
  induction r using Nat.div2Induction with
  | ind r ih =>
    rcases Nat.mod_two_eq_zero_or_one r with even | odd
    · have pos : 0<r := Nat.pos_of_ne_zero positive
      have half : r/2≠0 := by omega
      have previous : (r-1)/2=r/2-1 := by omega
      have previousOdd : (r-1)%2=1 := by omega
      obtain ⟨k,low,chosen,earlier,clear⟩ := ih pos half
      refine ⟨k+1,?_,?_,?_,?_⟩
      · apply Nat.eq_of_testBit_eq
        intro i
        rw [valid_header_source_and_complement_ENTIRE_bits,Nat.testBit_two_pow]
        cases i with
        | zero => simp [Nat.testBit_zero,even]
        | succ i =>
            have bits := congrArg (fun a : Nat => a.testBit i) low
            rw [valid_header_source_and_complement_ENTIRE_bits,Nat.testBit_two_pow] at bits
            simpa only [Nat.testBit_succ,previous,Nat.add_right_cancel_iff] using bits
      · simpa only [Nat.testBit_add_one] using chosen
      · intro i before
        cases i with
        | zero => simp [Nat.testBit_zero,even]
        | succ i =>
            rw [Nat.testBit_succ]
            exact earlier i (by omega)
      · intro i
        cases i with
        | zero => simp [Nat.testBit_zero,even]
        | succ i =>
            simpa only [Nat.testBit_and,Nat.testBit_succ,Nat.and_div_two,previous,Nat.add_right_cancel_iff,
              ne_eq] using clear i
    · have previousEven : (r-1)%2=0 := by omega
      have previous : (r-1)/2=r/2 := by omega
      refine ⟨0,?_,?_,?_,?_⟩
      · apply Nat.eq_of_testBit_eq
        intro i
        rw [valid_header_source_and_complement_ENTIRE_bits,Nat.testBit_two_pow]
        cases i with
        | zero => simp [Nat.testBit_zero,odd,previousEven]
        | succ i => simp [Nat.testBit_succ,previous]
      · simp [Nat.testBit_zero,odd]
      · intro i impossible; omega
      · intro i
        cases i with
        | zero => simp [Nat.testBit_zero,previousEven]
        | succ i => simp [Nat.testBit_succ,Nat.and_div_two,previous]

/-- Infinite two's-complement bits of a signed Python integer. -/
def validHeaderSourceSignedBit : Int → Nat → Bool
  | .ofNat a,i => a.testBit i
  | .negSucc a,i => !a.testBit i

/-- The actual source only ANDs a nonnegative row with a signed operand.
This executable operation retains the signed complement/negation cases. -/
def validHeaderSourceNonnegativeAndInt (a : Nat) : Int → Nat
  | .ofNat b => a &&& b
  | .negSucc b => validHeaderSourceAndComplement a b

theorem valid_header_source_signed_and_ENTIRE_bits (a : Nat) (b : Int) (i : Nat) :
    (validHeaderSourceNonnegativeAndInt a b).testBit i =
      (a.testBit i && validHeaderSourceSignedBit b i) := by
  cases b with
  | ofNat b => exact Nat.testBit_and a b i
  | negSucc b => exact valid_header_source_and_complement_ENTIRE_bits a b i

theorem valid_header_source_negation_ENTIRE_encoding (r : Nat) (positive : r≠0) :
    -(r:Int)=Int.negSucc (r-1) := by
  rw [Int.negSucc_eq]
  omega

def validHeaderSourceLowBit (r : Nat) : Nat :=
  validHeaderSourceNonnegativeAndInt r (-(r:Int))

def validHeaderSourceBitLength (r : Nat) : Nat :=
  if r=0 then 0 else r.log2+1

def validHeaderSourceNeighborIndex (r : Nat) : Nat :=
  validHeaderSourceBitLength (validHeaderSourceLowBit r)-1

theorem valid_header_source_neighbor_ENTIRE_actual_pop (r : Nat) (positive : r≠0) :
    let k := validHeaderSourceNeighborIndex r
    validHeaderSourceLowBit r=2^k ∧ r.testBit k=true ∧
      (∀ i, i<k → r.testBit i=false) ∧
      (∀ i, (r &&& (r-1)).testBit i = (r.testBit i && decide (i≠k))) ∧
      r &&& (r-1)<r := by
  obtain ⟨k,low,chosen,earlier,clear⟩ := valid_header_source_neighbor_ENTIRE_low_bit_exists r positive
  have actual : validHeaderSourceLowBit r=2^k := by
    rw [validHeaderSourceLowBit,valid_header_source_negation_ENTIRE_encoding r positive]
    exact low
  have index : validHeaderSourceNeighborIndex r=k := by
    simp only [validHeaderSourceNeighborIndex,actual,validHeaderSourceBitLength,
      Nat.ne_of_gt (Nat.two_pow_pos k),ite_false,Nat.log2_two_pow,Nat.add_sub_cancel]
  rw [index]
  refine ⟨actual,chosen,earlier,clear,?_⟩
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

/-- The literal bit_length guard, including its zero boundary. -/
theorem valid_header_source_bit_length_ENTIRE_bounds (r : Nat) :
    (r=0 ∧ validHeaderSourceBitLength r=0) ∨
    (r≠0 ∧ 2^(validHeaderSourceBitLength r-1)≤r ∧ r<2^(validHeaderSourceBitLength r)) := by
  by_cases zero : r=0
  · exact Or.inl ⟨zero,by simp [validHeaderSourceBitLength,zero]⟩
  · right
    have bounds := (Nat.log2_eq_iff (n:=r) (k:=r.log2) zero).mp rfl
    refine ⟨zero,?_⟩
    simpa only [validHeaderSourceBitLength,ite_eq_right zero,Nat.add_sub_cancel] using bounds

def validHeaderSourceNeighborNext (r : Nat) : Nat :=
  validHeaderSourceNonnegativeAndInt r ((r:Int)-1)

theorem valid_header_source_neighbor_ENTIRE_actual_subtraction (r : Nat) (positive : r≠0) :
    validHeaderSourceNeighborNext r=r &&& (r-1) := by
  have subtract : (r:Int)-1=((r-1:Nat):Int) := by omega
  rw [validHeaderSourceNeighborNext,subtract]
  rfl

theorem valid_header_source_neighbor_ENTIRE_next_decreases (r : Nat) (positive : r≠0) :
    validHeaderSourceNeighborNext r<r := by
  rw [valid_header_source_neighbor_ENTIRE_actual_subtraction r positive]
  exact (valid_header_source_neighbor_ENTIRE_actual_pop r positive).2.2.2.2

def validHeaderSourceNeighborScan (r : Nat) : List Nat :=
  if _zero : r=0 then [] else
    validHeaderSourceNeighborIndex r :: validHeaderSourceNeighborScan (validHeaderSourceNeighborNext r)
termination_by r
decreasing_by exact valid_header_source_neighbor_ENTIRE_next_decreases r _zero

inductive ValidHeaderSourceNeighborTrace : Nat → List Nat → Prop
  | done : ValidHeaderSourceNeighborTrace 0 []
  | pop (r : Nat) (positive : r≠0) (rest : List Nat)
      (tail : ValidHeaderSourceNeighborTrace (validHeaderSourceNeighborNext r) rest) :
      ValidHeaderSourceNeighborTrace r (validHeaderSourceNeighborIndex r :: rest)

theorem valid_header_source_neighbor_scan_ENTIRE_actual_trace (r : Nat) :
    ValidHeaderSourceNeighborTrace r (validHeaderSourceNeighborScan r) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    rw [validHeaderSourceNeighborScan]
    split
    · rename_i zero; subst r; exact .done
    · rename_i positive
      exact .pop r positive _ (ih _ (valid_header_source_neighbor_ENTIRE_next_decreases r positive))

theorem valid_header_source_neighbor_scan_ENTIRE_original_bits (r : Nat) :
    (∀ i, i∈validHeaderSourceNeighborScan r ↔ r.testBit i=true) ∧
      (validHeaderSourceNeighborScan r).Pairwise (fun a b => a<b) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    rw [validHeaderSourceNeighborScan]
    split
    · rename_i zero; subst r; simp
    · rename_i positive
      obtain ⟨low,chosen,earlier,clear,decrease⟩ := valid_header_source_neighbor_ENTIRE_actual_pop r positive
      rw [←valid_header_source_neighbor_ENTIRE_actual_subtraction r positive] at clear decrease
      obtain ⟨members,ordered⟩ := ih _ decrease
      constructor
      · intro i
        rw [List.mem_cons,members,clear,Bool.and_eq_true,decide_eq_true_eq]
        constructor
        · rintro (same | ⟨bit,_⟩)
          · exact same ▸ chosen
          · exact bit
        · intro bit
          by_cases same : i=validHeaderSourceNeighborIndex r
          · exact Or.inl same
          · exact Or.inr ⟨bit,same⟩
      · rw [List.pairwise_cons]
        refine ⟨?_,ordered⟩
        intro i member
        have bit := (members i).mp member
        rw [clear,Bool.and_eq_true,decide_eq_true_eq] at bit
        have lower : ¬i<validHeaderSourceNeighborIndex r := by
          intro below
          have absent := earlier i below
          rw [absent] at bit
          exact Bool.false_ne_true bit.1
        omega

theorem valid_header_source_neighbor_trace_ENTIRE_deterministic {r : Nat} {visits : List Nat}
    (trace : ValidHeaderSourceNeighborTrace r visits) :
    visits=validHeaderSourceNeighborScan r := by
  induction trace with
  | done => simp [validHeaderSourceNeighborScan]
  | pop r positive rest tail ih =>
      rw [validHeaderSourceNeighborScan]
      split
      · contradiction
      · exact congrArg (List.cons _) ih

theorem valid_header_source_neighbor_scan_ENTIRE_no_repeats (r : Nat) :
    (validHeaderSourceNeighborScan r).Nodup :=
  (valid_header_source_neighbor_scan_ENTIRE_original_bits r).2.imp
    (fun h => Nat.ne_of_lt h)

/-- Literal rows[v] & ~(1 << v), including the signed complement. -/
def validHeaderSourceSCCRemRow (mask n v : Nat) : Nat :=
  validHeaderSourceNonnegativeAndInt ((validHeaderSourceRows mask n).getD v 0)
    (~~~((1:Int) <<< v))

theorem valid_header_source_scc_rem_ENTIRE_literal_bits (mask n v i : Nat) :
    (validHeaderSourceSCCRemRow mask n v).testBit i =
      (((validHeaderSourceRows mask n).getD v 0).testBit i && decide (i≠v)) := by
  have actual : (~~~((1:Int) <<< v))=Int.negSucc (2^v) := by
    simp only [Complement.complement,HShiftLeft.hShiftLeft,ShiftLeft.shiftLeft,Int.not,Int.shiftLeft]
    apply congrArg Int.negSucc
    exact (Nat.shiftLeft_eq 1 v).trans (Nat.one_mul (2^v))
  rw [validHeaderSourceSCCRemRow,actual,validHeaderSourceNonnegativeAndInt,
    valid_header_source_and_complement_ENTIRE_bits,Nat.testBit_two_pow]
  congr 1
  simp only [decide_not,ne_eq,eq_comm]

theorem valid_header_source_scc_rem_ENTIRE_original_row_width (mask n v : Nat) :
    validHeaderSourceSCCRemRow mask n v<2^n := by
  have smaller : validHeaderSourceSCCRemRow mask n v≤(validHeaderSourceRows mask n).getD v 0 := by
    apply Nat.le_of_testBit
    intro i bit
    rw [valid_header_source_scc_rem_ENTIRE_literal_bits,Bool.and_eq_true] at bit
    exact bit.1
  exact Nat.lt_of_le_of_lt smaller (valid_header_source_rows_ENTIRE_native_row_width mask n v)

/-- Complete ACTUAL inner neighbor-loop execution, on the original physical
row and every mask/size, with exact membership, order, and index safety. -/
theorem valid_header_source_scc_neighbors_ENTIRE_original_physical_execution (mask n v : Nat) (inside : v<n) :
    let visits := validHeaderSourceNeighborScan (validHeaderSourceSCCRemRow mask n v)
    ValidHeaderSourceNeighborTrace (validHeaderSourceSCCRemRow mask n v) visits ∧
      visits.Nodup ∧ visits.Pairwise (fun a b => a<b) ∧
      (∀ w, w∈visits ↔ w<n ∧ w≠v ∧ mask.testBit (v*n+w)=true) ∧
      (∀ other, ValidHeaderSourceNeighborTrace (validHeaderSourceSCCRemRow mask n v) other → other=visits) := by
  dsimp only
  obtain ⟨members,ordered⟩ := valid_header_source_neighbor_scan_ENTIRE_original_bits
    (validHeaderSourceSCCRemRow mask n v)
  refine ⟨valid_header_source_neighbor_scan_ENTIRE_actual_trace _,
    valid_header_source_neighbor_scan_ENTIRE_no_repeats _,ordered,?_,?_⟩
  · intro w
    rw [members,valid_header_source_scc_rem_ENTIRE_literal_bits,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨bit,other⟩
      have width := valid_header_source_rows_ENTIRE_native_row_width mask n v
      have bound : w<n := by
        by_cases bound : w<n
        · exact bound
        · have powers := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_gt bound)
          have chosen := Nat.ge_two_pow_of_testBit bit
          omega
      exact ⟨bound,other,(valid_header_source_rows_ENTIRE_literal_bit mask n v w inside bound) ▸ bit⟩
    · rintro ⟨bound,other,bit⟩
      exact ⟨(valid_header_source_rows_ENTIRE_literal_bit mask n v w inside bound).symm ▸ bit,other⟩
  · intro other trace
    exact valid_header_source_neighbor_trace_ENTIRE_deterministic trace

def validHeaderSourcePhysicalNeighbors (mask n v : Nat) : List Nat :=
  (List.range n).filter (fun w => decide (w≠v) && mask.testBit (v*n+w))

/-- Equality of the ENTIRE generated word, in its actual least-bit order,
to the original physical graph's ordered neighbor stock. -/
theorem valid_header_source_scc_neighbors_ENTIRE_original_word (mask n v : Nat) (inside : v<n) :
    validHeaderSourceNeighborScan (validHeaderSourceSCCRemRow mask n v)=
      validHeaderSourcePhysicalNeighbors mask n v := by
  obtain ⟨_,unique,ordered,members,_⟩ :=
    valid_header_source_scc_neighbors_ENTIRE_original_physical_execution mask n v inside
  have referenceMembers : ∀ w, w∈validHeaderSourcePhysicalNeighbors mask n v ↔
      w<n ∧ w≠v ∧ mask.testBit (v*n+w)=true := by
    intro w
    simp only [validHeaderSourcePhysicalNeighbors,List.mem_filter,List.mem_range,
      Bool.and_eq_true,decide_eq_true_eq]
  have referenceUnique : (validHeaderSourcePhysicalNeighbors mask n v).Nodup :=
    List.nodup_range.filter _
  have referenceOrdered : (validHeaderSourcePhysicalNeighbors mask n v).Pairwise (fun a b => a<b) :=
    List.pairwise_lt_range.filter _
  have permutation := (List.perm_ext_iff_of_nodup unique referenceUnique).mpr
    (fun w => (members w).trans (referenceMembers w).symm)
  exact List.Perm.eq_of_pairwise (le:=fun a b : Nat => a≤b)
    (fun _ _ _ _ ab ba => Nat.le_antisymm ab ba)
    (ordered.imp Nat.le_of_lt) (referenceOrdered.imp Nat.le_of_lt) permutation

/-- Original graph input represented by the genuine inverse for its mode.
The source algorithm itself still consumes its literal packed mask. -/
noncomputable def validHeaderSourceModeGraphMask (n : Nat) :
    (loops : Bool) → ValidHeaderSourceModeGraphs n loops → Nat
  | false,graph => validHeaderSourceScatter (validHeaderSourceArcPositions n)
      ((validHeaderSourceOriginalGraphIndexLabels n).backward graph).val
  | true,graph => ((validHeaderSourceDenseMaskGraphLabels n).backward graph).val

theorem valid_header_source_mode_graph_mask_ENTIRE_original_rows (n : Nat) (loops : Bool)
    (graph : ValidHeaderSourceModeGraphs n loops) (a b : Fin n) :
    ((validHeaderSourceRows (validHeaderSourceModeGraphMask n loops graph) n).getD a.val 0).testBit b.val=
      validHeaderSourceModeGraphMatrix n loops graph a b := by
  classical
  apply Bool.eq_iff_iff.mpr
  cases loops with
  | false =>
      change _=true ↔ decide (graph.val a b)=true
      rw [decide_eq_true_eq]
      have original := valid_header_source_iter_masks_ENTIRE_original_graph_rows n
        ((validHeaderSourceOriginalGraphIndexLabels n).backward graph) a b
      rw [(validHeaderSourceOriginalGraphIndexLabels n).right_inverse graph] at original
      exact original.symm
  | true =>
      change _=true ↔ decide (graph a b)=true
      rw [decide_eq_true_eq]
      have original := valid_header_source_dense_masks_ENTIRE_original_relation_rows n
        ((validHeaderSourceDenseMaskGraphLabels n).backward graph) a b
      rw [(validHeaderSourceDenseMaskGraphLabels n).right_inverse graph] at original
      exact original.symm

/-- BOTH complete original input populations feed the ACTUAL signed-mask,
least-bit/subtraction/while trace. The trace is unique, ordered, index safe,
and visits exactly every original nonself outgoing neighbor once. -/
theorem valid_header_source_scc_neighbors_ENTIRE_BOTH_original_stocks (n : Nat) (loops : Bool)
    (graph : ValidHeaderSourceModeGraphs n loops) (v : Fin n) :
    let mask := validHeaderSourceModeGraphMask n loops graph
    let visits := validHeaderSourceNeighborScan (validHeaderSourceSCCRemRow mask n v.val)
    ValidHeaderSourceNeighborTrace (validHeaderSourceSCCRemRow mask n v.val) visits ∧
      visits.Nodup ∧ visits.Pairwise (fun a b => a<b) ∧
      (∀ w, w∈visits → w<n) ∧
      (∀ w : Fin n, w.val∈visits ↔ w≠v ∧ validHeaderSourceModeGraphMatrix n loops graph v w=true) ∧
      visits=validHeaderSourcePhysicalNeighbors mask n v.val ∧
      (∀ other, ValidHeaderSourceNeighborTrace (validHeaderSourceSCCRemRow mask n v.val) other → other=visits) := by
  dsimp only
  let mask := validHeaderSourceModeGraphMask n loops graph
  obtain ⟨trace,unique,ordered,members,deterministic⟩ :=
    valid_header_source_scc_neighbors_ENTIRE_original_physical_execution mask n v.val v.isLt
  refine ⟨trace,unique,ordered,?_,?_,
    valid_header_source_scc_neighbors_ENTIRE_original_word mask n v.val v.isLt,deterministic⟩
  · intro w member
    exact ((members w).mp member).1
  · intro w
    rw [members]
    have rows := valid_header_source_mode_graph_mask_ENTIRE_original_rows n loops graph v w
    rw [valid_header_source_rows_ENTIRE_literal_bit mask n v.val w.val v.isLt w.isLt] at rows
    rw [rows]
    constructor
    · rintro ⟨_,different,edge⟩
      exact ⟨(fun same => different (congrArg Fin.val same)),edge⟩
    · rintro ⟨different,edge⟩
      exact ⟨w.isLt,(fun same => different (Fin.ext same)),edge⟩

/-- A row can be suspended while a child DFS runs. This records exactly
the residual after any number of this row's own source pop operations. -/
def validHeaderSourceNeighborResidual : Nat → Nat → Nat
  | 0,r => r
  | k+1,r => if r=0 then 0 else validHeaderSourceNeighborResidual k (validHeaderSourceNeighborNext r)

theorem valid_header_source_neighbor_scan_ENTIRE_pause_resume (k r : Nat) :
    validHeaderSourceNeighborScan (validHeaderSourceNeighborResidual k r)=
      (validHeaderSourceNeighborScan r).drop k := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
      by_cases zero : r=0
      · subst r
        change validHeaderSourceNeighborScan 0=(validHeaderSourceNeighborScan 0).drop (k+1)
        have stopped : validHeaderSourceNeighborScan 0=[] := by
          rw [validHeaderSourceNeighborScan]
          rfl
        rw [stopped]
        rfl
      · rw [validHeaderSourceNeighborResidual,ite_eq_right zero,ih]
        have step : validHeaderSourceNeighborScan r=validHeaderSourceNeighborIndex r ::
            validHeaderSourceNeighborScan (validHeaderSourceNeighborNext r) := by
          rw [validHeaderSourceNeighborScan]
          split
          · contradiction
          · rfl
        rw [step]
        rfl

theorem valid_header_source_scc_neighbors_ENTIRE_original_resume (mask n v k : Nat) (inside : v<n) :
    let remaining := validHeaderSourceNeighborResidual k (validHeaderSourceSCCRemRow mask n v)
    ValidHeaderSourceNeighborTrace remaining ((validHeaderSourcePhysicalNeighbors mask n v).drop k) ∧
      ∀ other, ValidHeaderSourceNeighborTrace remaining other →
        other=(validHeaderSourcePhysicalNeighbors mask n v).drop k := by
  dsimp only
  have word := (valid_header_source_neighbor_scan_ENTIRE_pause_resume k
    (validHeaderSourceSCCRemRow mask n v)).trans
    (congrArg (fun visits : List Nat => visits.drop k)
      (valid_header_source_scc_neighbors_ENTIRE_original_word mask n v inside))
  constructor
  · rw [←word]
    exact valid_header_source_neighbor_scan_ENTIRE_actual_trace _
  · intro other trace
    exact (valid_header_source_neighbor_trace_ENTIRE_deterministic trace).trans word

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal

def validHeaderSourceTarjanSet {n : Nat} {A : Type} (values : Fin n → A) (v : Fin n) (value : A) : Fin n → A :=
  fun w => if w=v then value else values w

/-- n physical array slots; work/stk are the reverses of the source's
bottom-first Python lists. Output retains the source's literal append order. -/
structure ValidHeaderSourceTarjanState (n : Nat) where
  index : Fin n → Nat
  low : Fin n → Nat
  onstk : Fin n → Bool
  rem : Fin n → Nat
  counter : Nat
  stk : List (Fin n)
  work : List (Fin n)
  out : List Nat

def validHeaderSourceTarjanInitial (n : Nat) : ValidHeaderSourceTarjanState n :=
  ⟨fun _ => 0,fun _ => 0,fun _ => false,fun _ => 0,1,[],[],[]⟩

/-- Literal SCC while True: pop, clear onstk, OR the bit, and stop only
after popping v. None records the source's empty-stack error. -/
def validHeaderSourceTarjanPopLoop {n : Nat} (v : Fin n) :
    List (Fin n) → (Fin n → Bool) → Nat → Option (List (Fin n) × (Fin n → Bool) × Nat)
  | [],_,_ => none
  | w::rest,active,comp =>
      let active' := validHeaderSourceTarjanSet active w false
      let comp' := comp ||| (1 <<< w.val)
      if w=v then some (rest,active',comp')
      else validHeaderSourceTarjanPopLoop v rest active' comp'

theorem valid_header_source_tarjan_pop_ENTIRE_literal_split {n : Nat}
    (v : Fin n) (stack : List (Fin n)) (active : Fin n → Bool) (comp : Nat)
    (present : v∈stack) :
    ∃ before rest active' comp', stack=before++v::rest ∧
      validHeaderSourceTarjanPopLoop v stack active comp=some (rest,active',comp') ∧
      (∀ w, active' w=if w∈before++[v] then false else active w) ∧
      (∀ i, comp'.testBit i=(comp.testBit i || decide (∃ w∈before++[v],w.val=i))) := by
  induction stack generalizing active comp with
  | nil => simp only [List.not_mem_nil] at present
  | cons w tail ih =>
      by_cases same : w=v
      · subst w
        refine ⟨[],tail,validHeaderSourceTarjanSet active v false,comp ||| (1 <<< v.val),rfl,?_,?_,?_⟩
        · simp [validHeaderSourceTarjanPopLoop]
        · intro w
          simp only [List.nil_append,List.mem_singleton,validHeaderSourceTarjanSet]
        · intro i
          simp [Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow]
      · have later : v∈tail := by
          rcases List.mem_cons.mp present with first | later
          · exact False.elim (same first.symm)
          · exact later
        obtain ⟨before,rest,active',comp',split,run,flags,bits⟩ :=
          ih (validHeaderSourceTarjanSet active w false) (comp ||| (1 <<< w.val)) later
        refine ⟨w::before,rest,active',comp',?_,?_,?_,?_⟩
        · rw [split]; rfl
        · rw [validHeaderSourceTarjanPopLoop,ite_eq_right same]
          exact run
        · intro x
          rw [flags]
          by_cases current : x=w
          · subst x
            simp [validHeaderSourceTarjanSet]
          · simp [validHeaderSourceTarjanSet,current]
        · intro i
          simpa [Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow,Bool.or_assoc] using bits i

theorem valid_header_source_tarjan_pop_ENTIRE_original_physical_mask {n : Nat}
    (v : Fin n) (stack : List (Fin n)) (active : Fin n → Bool) (present : v∈stack) :
    ∃ before rest active' comp, stack=before++v::rest ∧
      validHeaderSourceTarjanPopLoop v stack active 0=some (rest,active',comp) ∧
      (∀ w, active' w=if w∈before++[v] then false else active w) ∧
      (∀ i, comp.testBit i=true ↔ ∃ w∈before++[v],w.val=i) ∧ comp<2^n := by
  obtain ⟨before,rest,active',comp,split,run,flags,bits⟩ :=
    valid_header_source_tarjan_pop_ENTIRE_literal_split v stack active 0 present
  have members : ∀ i, comp.testBit i=true ↔ ∃ w∈before++[v],w.val=i := by
    intro i
    rw [bits]
    simp only [Nat.zero_testBit,Bool.false_or,decide_eq_true_eq]
  refine ⟨before,rest,active',comp,split,run,flags,members,?_⟩
  apply Nat.lt_pow_two_of_testBit
  intro i outside
  apply Bool.eq_false_iff.mpr
  intro bit
  obtain ⟨w,_,same⟩ := (members i).mp bit
  have bound := w.isLt
  omega

/-- The source has strictly later discovery indices at the tops of BOTH
stacks. Work vertices are still active. These are control invariants, with
no SCC partition or desired graph grammar as a premise. -/
structure ValidHeaderSourceTarjanStackInvariant {n : Nat} (state : ValidHeaderSourceTarjanState n) : Prop where
  stack_order : state.stk.Pairwise (fun a b => state.index b<state.index a)
  work_order : state.work.Pairwise (fun a b => state.index b<state.index a)
  work_mem : ∀ w, w∈state.work → w∈state.stk
  active_exact : ∀ w, state.onstk w=true ↔ w∈state.stk
  counter_positive : 0<state.counter
  index_bound : ∀ w, state.index w<state.counter
  stack_discovered : ∀ w, w∈state.stk → state.index w≠0
  index_injective : ∀ a b, state.index a≠0 → state.index a=state.index b → a=b
  rem_bound : ∀ w, state.rem w<2^n

theorem valid_header_source_tarjan_initial_ENTIRE_stack_invariant (n : Nat) :
    ValidHeaderSourceTarjanStackInvariant (validHeaderSourceTarjanInitial n) := by
  constructor <;> simp [validHeaderSourceTarjanInitial,Nat.two_pow_pos]

theorem valid_header_source_tarjan_ordered_pop_ENTIRE_surviving_ancestors {n : Nat}
    (index : Fin n → Nat) (stack before : List (Fin n)) (v : Fin n) (rest : List (Fin n))
    (ordered : stack.Pairwise (fun a b => index b<index a)) (split : stack=before++v::rest) :
    rest.Pairwise (fun a b => index b<index a) ∧
      (∀ w, w∈before++[v] → index v≤index w) ∧
      (∀ w, w∈rest → w∉before++[v]) ∧
      (∀ w, w∈stack → index w<index v → w∈rest) := by
  rw [split] at ordered
  obtain ⟨earlier,later,cross⟩ := List.pairwise_append.mp ordered
  have bounds : ∀ w, w∈before++[v] → index v≤index w := by
    intro w member
    rcases List.mem_append.mp member with first | root
    · exact Nat.le_of_lt (cross w first v (List.mem_cons_self ..))
    · have same := List.mem_singleton.mp root
      subst w
      exact Nat.le_refl _
  have restLow : ∀ w, w∈rest → index w<index v :=
    (List.pairwise_cons.mp later).1
  refine ⟨(List.pairwise_cons.mp later).2,bounds,?_,?_⟩
  · intro w member popped
    have low := restLow w member
    have high := bounds w popped
    omega
  · intro w member older
    rw [split,List.mem_append,List.mem_cons] at member
    rcases member with before | root | rest
    · have high := bounds w (List.mem_append_left _ before)
      omega
    · subst w; omega
    · exact rest

/-- Literal work.pop followed by the guarded parent low assignment. -/
def validHeaderSourceTarjanAfterWorkPop {n : Nat} (state : ValidHeaderSourceTarjanState n)
    (v : Fin n) (parents : List (Fin n)) : ValidHeaderSourceTarjanState n :=
  {state with
    work := parents
    low := match parents with
      | [] => state.low
      | parent::_ => if state.low v<state.low parent
          then validHeaderSourceTarjanSet state.low parent (state.low v) else state.low}

def validHeaderSourceTarjanFinishFrom {n : Nat} (state : ValidHeaderSourceTarjanState n)
    (v : Fin n) (parents : List (Fin n)) : Option (ValidHeaderSourceTarjanState n) :=
  let next := validHeaderSourceTarjanAfterWorkPop state v parents
  if next.low v=next.index v then
    match validHeaderSourceTarjanPopLoop v next.stk next.onstk 0 with
    | none => none
    | some (rest,active,comp) => some {next with stk:=rest,onstk:=active,out:=next.out++[comp]}
  else some next

/-- Selected source exhausted-row branch, including its real rem=0 guard. -/
def validHeaderSourceTarjanFinishStep {n : Nat} (state : ValidHeaderSourceTarjanState n) :
    Option (ValidHeaderSourceTarjanState n) :=
  match state.work with
  | [] => none
  | v::parents => if state.rem v=0 then validHeaderSourceTarjanFinishFrom state v parents else none

theorem valid_header_source_tarjan_after_work_pop_ENTIRE_invariant {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (v : Fin n) (parents : List (Fin n))
    (valid : ValidHeaderSourceTarjanStackInvariant state) (work : state.work=v::parents) :
    ValidHeaderSourceTarjanStackInvariant (validHeaderSourceTarjanAfterWorkPop state v parents) ∧
      (validHeaderSourceTarjanAfterWorkPop state v parents).low v=state.low v := by
  have order := valid.work_order
  rw [work] at order
  constructor
  · refine ⟨valid.stack_order,(List.pairwise_cons.mp order).2,?_,valid.active_exact,
      valid.counter_positive,valid.index_bound,valid.stack_discovered,valid.index_injective,valid.rem_bound⟩
    intro w member
    exact valid.work_mem w (work ▸ List.mem_cons_of_mem v member)
  · change (match parents with
      | [] => state.low
      | parent::_ => if state.low v<state.low parent
          then validHeaderSourceTarjanSet state.low parent (state.low v) else state.low) v=state.low v
    cases parents with
    | nil => rfl
    | cons parent rest =>
        have older := (List.pairwise_cons.mp order).1 parent (List.mem_cons_self ..)
        have different : v≠parent := by intro same; subst parent; omega
        simp only
        split
        · simp only [validHeaderSourceTarjanSet,ite_eq_right different]
        · rfl

theorem valid_header_source_tarjan_emit_ENTIRE_control_and_physical_mask {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (v : Fin n) (parents : List (Fin n))
    (valid : ValidHeaderSourceTarjanStackInvariant state) (work : state.work=v::parents) :
    ∃ before rest active comp, state.stk=before++v::rest ∧
      validHeaderSourceTarjanPopLoop v state.stk state.onstk 0=some (rest,active,comp) ∧
      ValidHeaderSourceTarjanStackInvariant
        {validHeaderSourceTarjanAfterWorkPop state v parents with stk:=rest,onstk:=active,out:=state.out++[comp]} ∧
      (∀ w, active w=if w∈before++[v] then false else state.onstk w) ∧
      (∀ i, comp.testBit i=true ↔ ∃ w∈before++[v],w.val=i) ∧
      comp<2^n ∧ comp≠0 ∧ (before++[v]).Nodup := by
  have present : v∈state.stk := valid.work_mem v (work ▸ List.mem_cons_self ..)
  obtain ⟨before,rest,active,comp,split,run,flags,bits,width⟩ :=
    valid_header_source_tarjan_pop_ENTIRE_original_physical_mask v state.stk state.onstk present
  obtain ⟨restOrder,bounds,disjoint,olderRemain⟩ :=
    valid_header_source_tarjan_ordered_pop_ENTIRE_surviving_ancestors state.index state.stk before v rest
      valid.stack_order split
  have workOrder := valid.work_order
  rw [work] at workOrder
  have activeLaw : ∀ w, active w=true ↔ w∈rest := by
    intro w
    rw [flags]
    by_cases popped : w∈before++[v]
    · rw [ite_eq_left popped]
      exact ⟨fun impossible => False.elim (Bool.false_ne_true impossible),
        fun member => False.elim (disjoint w member popped)⟩
    · rw [ite_eq_right popped,valid.active_exact,split,List.mem_append,List.mem_cons]
      constructor
      · rintro (first | same | remaining)
        · exact False.elim (popped (List.mem_append_left _ first))
        · subst w
          exact False.elim (popped (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
        · exact remaining
      · intro remaining; exact Or.inr (Or.inr remaining)
  have prefixOrder : (before++[v]).Pairwise (fun a b => state.index b<state.index a) := by
    have allOrder : ((before++[v])++rest).Pairwise (fun a b => state.index b<state.index a) := by
      simpa only [List.append_assoc,List.singleton_append] using split ▸ valid.stack_order
    exact (List.pairwise_append.mp allOrder).1
  refine ⟨before,rest,active,comp,split,run,?_,flags,bits,width,?_,?_⟩
  · refine ⟨restOrder,(List.pairwise_cons.mp workOrder).2,?_,activeLaw,
      valid.counter_positive,valid.index_bound,?_,valid.index_injective,valid.rem_bound⟩
    · intro w member
      exact olderRemain w (valid.work_mem w (work ▸ List.mem_cons_of_mem v member))
        ((List.pairwise_cons.mp workOrder).1 w member)
    · intro w member
      exact valid.stack_discovered w (split ▸ List.mem_append_right _ (List.mem_cons_of_mem v member))
  · intro zero
    have chosen := (bits v.val).mpr ⟨v,List.mem_append_right _ (List.mem_singleton.mpr rfl),rfl⟩
    simp only [zero,Nat.zero_testBit,Bool.false_eq_true] at chosen
  · exact prefixOrder.imp (fun {a b} lower same => by subst b; omega)

/-- Complete exhausted-row branch on the actual discovery-index/active-stack
invariants. No supplied SCC oracle occurs: the emitted physical population
is the literal stack prefix THROUGH v, and all older work ancestors survive. -/
theorem valid_header_source_tarjan_finish_ENTIRE_native_state_and_physical_output {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (v : Fin n) (parents : List (Fin n))
    (valid : ValidHeaderSourceTarjanStackInvariant state) (work : state.work=v::parents)
    (exhausted : state.rem v=0) :
    ∃ next, validHeaderSourceTarjanFinishStep state=some next ∧
      ValidHeaderSourceTarjanStackInvariant next ∧
      next.index=state.index ∧ next.counter=state.counter ∧ next.rem=state.rem ∧ next.work=parents ∧
      next.low=(validHeaderSourceTarjanAfterWorkPop state v parents).low ∧
      ((state.low v≠state.index v ∧ next.stk=state.stk ∧ next.onstk=state.onstk ∧ next.out=state.out) ∨
       (state.low v=state.index v ∧ ∃ before comp, state.stk=before++v::next.stk ∧
         next.out=state.out++[comp] ∧
         (∀ w, next.onstk w=if w∈before++[v] then false else state.onstk w) ∧
         (∀ i, comp.testBit i=true ↔ ∃ w∈before++[v],w.val=i) ∧
         comp<2^n ∧ comp≠0 ∧ (before++[v]).Nodup)) := by
  obtain ⟨validAfter,unchanged⟩ := valid_header_source_tarjan_after_work_pop_ENTIRE_invariant state v parents valid work
  have selected : validHeaderSourceTarjanFinishStep state=validHeaderSourceTarjanFinishFrom state v parents := by
    simp only [validHeaderSourceTarjanFinishStep,work,exhausted,ite_true]
  by_cases closes : state.low v=state.index v
  · obtain ⟨before,rest,active,comp,split,run,invariant,flags,bits,width,nonzero,unique⟩ :=
      valid_header_source_tarjan_emit_ENTIRE_control_and_physical_mask state v parents valid work
    refine ⟨{validHeaderSourceTarjanAfterWorkPop state v parents with
      stk:=rest,onstk:=active,out:=state.out++[comp]},?_,invariant,rfl,rfl,rfl,rfl,rfl,?_⟩
    · rw [selected,validHeaderSourceTarjanFinishFrom]
      change (if (validHeaderSourceTarjanAfterWorkPop state v parents).low v=state.index v then
        match validHeaderSourceTarjanPopLoop v state.stk state.onstk 0 with
        | none => none
        | some (rest,active,comp) => some {validHeaderSourceTarjanAfterWorkPop state v parents with
            stk:=rest,onstk:=active,out:=state.out++[comp]}
        else some (validHeaderSourceTarjanAfterWorkPop state v parents))=some _
      rw [unchanged,ite_eq_left closes,run]
    · exact Or.inr ⟨closes,before,comp,split,rfl,flags,bits,width,nonzero,unique⟩
  · refine ⟨validHeaderSourceTarjanAfterWorkPop state v parents,?_,validAfter,rfl,rfl,rfl,rfl,rfl,?_⟩
    · rw [selected,validHeaderSourceTarjanFinishFrom]
      change (if (validHeaderSourceTarjanAfterWorkPop state v parents).low v=state.index v then _
        else some (validHeaderSourceTarjanAfterWorkPop state v parents))=some _
      rw [unchanged,ite_eq_right closes]
    · exact Or.inl ⟨closes,rfl,rfl,rfl⟩

theorem valid_header_source_tarjan_stacks_ENTIRE_literal_bottom_first {n : Nat}
    (v : Fin n) (parents before rest : List (Fin n)) :
    (v::parents).reverse=parents.reverse++[v] ∧
      (before++v::rest).reverse=(rest.reverse++[v])++before.reverse := by
  simp [List.reverse_cons,List.reverse_append]

/-- The SAME discovery assignments are used for a new outer root and an
unseen neighbor. At an outer root the old work list is empty. -/
def validHeaderSourceTarjanDiscover {n : Nat} (mask : Nat) (state : ValidHeaderSourceTarjanState n)
    (v : Fin n) : ValidHeaderSourceTarjanState n :=
  {state with
    index:=validHeaderSourceTarjanSet state.index v state.counter
    low:=validHeaderSourceTarjanSet state.low v state.counter
    onstk:=validHeaderSourceTarjanSet state.onstk v true
    rem:=validHeaderSourceTarjanSet state.rem v (validHeaderSourceSCCRemRow mask n v.val)
    counter:=state.counter+1,stk:=v::state.stk,work:=v::state.work}

theorem valid_header_source_tarjan_discover_ENTIRE_native_invariants {n : Nat}
    (mask : Nat) (state : ValidHeaderSourceTarjanState n) (v : Fin n)
    (valid : ValidHeaderSourceTarjanStackInvariant state) (unseen : state.index v=0) :
    ValidHeaderSourceTarjanStackInvariant (validHeaderSourceTarjanDiscover mask state v) := by
  let next := validHeaderSourceTarjanDiscover mask state v
  have absent : ∀ w, w∈state.stk → w≠v := by
    intro w member same
    subst w
    exact valid.stack_discovered v member unseen
  have atNew : next.index v=state.counter := by simp [next,validHeaderSourceTarjanDiscover,validHeaderSourceTarjanSet]
  have atOld : ∀ w, w≠v → next.index w=state.index w := by
    intro w different
    simp only [next,validHeaderSourceTarjanDiscover,validHeaderSourceTarjanSet,ite_eq_right different]
  change ValidHeaderSourceTarjanStackInvariant next
  constructor
  · change (v::state.stk).Pairwise (fun a b => next.index b<next.index a)
    rw [List.pairwise_cons]
    constructor
    · intro w member
      rw [atNew,atOld w (absent w member)]
      exact valid.index_bound w
    · exact valid.stack_order.imp_of_mem (fun {a b} ha hb lower => by
        rw [atOld a (absent a ha),atOld b (absent b hb)]
        exact lower)
  · change (v::state.work).Pairwise (fun a b => next.index b<next.index a)
    rw [List.pairwise_cons]
    constructor
    · intro w member
      rw [atNew,atOld w (absent w (valid.work_mem w member))]
      exact valid.index_bound w
    · exact valid.work_order.imp_of_mem (fun {a b} ha hb lower => by
        rw [atOld a (absent a (valid.work_mem a ha)),atOld b (absent b (valid.work_mem b hb))]
        exact lower)
  · intro w member
    change w∈v::state.work at member
    change w∈v::state.stk
    rcases List.mem_cons.mp member with same | old
    · exact List.mem_cons.mpr (Or.inl same)
    · exact List.mem_cons.mpr (Or.inr (valid.work_mem w old))
  · intro w
    change (if w=v then true else state.onstk w)=true ↔ w∈v::state.stk
    by_cases same : w=v
    · simp only [same,ite_true,List.mem_cons_self]
    · simp [same,valid.active_exact]
  · change 0<state.counter+1; omega
  · intro w
    change next.index w<state.counter+1
    by_cases same : w=v
    · subst w; rw [atNew]; omega
    · rw [atOld w same]; have bound := valid.index_bound w; omega
  · intro w member
    change w∈v::state.stk at member
    rcases List.mem_cons.mp member with same | old
    · subst w; rw [atNew]; exact Nat.ne_of_gt valid.counter_positive
    · rw [atOld w (absent w old)]; exact valid.stack_discovered w old
  · intro a b positive equal
    change next.index a≠0 at positive
    change next.index a=next.index b at equal
    by_cases first : a=v
    · subst a
      rw [atNew] at equal
      by_cases second : b=v
      · exact second.symm
      · rw [atOld b second] at equal
        have bound := valid.index_bound b
        omega
    · rw [atOld a first] at equal positive
      by_cases second : b=v
      · subst b
        rw [atNew] at equal
        have bound := valid.index_bound a
        omega
      · rw [atOld b second] at equal
        exact valid.index_injective a b positive equal
  · intro w
    change (if w=v then validHeaderSourceSCCRemRow mask n v.val else state.rem w)<2^n
    by_cases same : w=v
    · rw [ite_eq_left same]
      exact valid_header_source_scc_rem_ENTIRE_original_row_width mask n v.val
    · rw [ite_eq_right same]
      exact valid.rem_bound w

def validHeaderSourceTarjanConsume {n : Nat} (state : ValidHeaderSourceTarjanState n) (v : Fin n) :
    ValidHeaderSourceTarjanState n :=
  {state with rem:=validHeaderSourceTarjanSet state.rem v (validHeaderSourceNeighborNext (state.rem v))}

theorem valid_header_source_tarjan_consume_ENTIRE_native_invariants {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (v : Fin n)
    (valid : ValidHeaderSourceTarjanStackInvariant state) (positive : state.rem v≠0) :
    ValidHeaderSourceTarjanStackInvariant (validHeaderSourceTarjanConsume state v) := by
  refine ⟨valid.stack_order,valid.work_order,valid.work_mem,valid.active_exact,
    valid.counter_positive,valid.index_bound,valid.stack_discovered,valid.index_injective,?_⟩
  intro w
  change (if w=v then validHeaderSourceNeighborNext (state.rem v) else state.rem w)<2^n
  by_cases same : w=v
  · rw [ite_eq_left same]
    exact Nat.lt_trans (valid_header_source_neighbor_ENTIRE_next_decreases _ positive) (valid.rem_bound v)
  · rw [ite_eq_right same]
    exact valid.rem_bound w

def validHeaderSourceTarjanBackEdge {n : Nat} (state : ValidHeaderSourceTarjanState n) (v w : Fin n) :
    ValidHeaderSourceTarjanState n :=
  if state.onstk w && decide (state.index w<state.low v) then
    {state with low:=validHeaderSourceTarjanSet state.low v (state.index w)}
  else state

theorem valid_header_source_tarjan_back_edge_ENTIRE_native_invariants {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (v w : Fin n)
    (valid : ValidHeaderSourceTarjanStackInvariant state) :
    ValidHeaderSourceTarjanStackInvariant (validHeaderSourceTarjanBackEdge state v w) := by
  rw [validHeaderSourceTarjanBackEdge]
  split
  · exact ⟨valid.stack_order,valid.work_order,valid.work_mem,valid.active_exact,
      valid.counter_positive,valid.index_bound,valid.stack_discovered,valid.index_injective,valid.rem_bound⟩
  · exact valid

/-- One literal while-work test and body. The false flag is source exit.
None is an out-of-range/empty-pop error; the theorem below rules both out. -/
def validHeaderSourceTarjanWhileStep {n : Nat} (mask : Nat) (state : ValidHeaderSourceTarjanState n) :
    Option (Bool × ValidHeaderSourceTarjanState n) :=
  match state.work with
  | [] => some (false,state)
  | v::parents =>
      if state.rem v=0 then
        (validHeaderSourceTarjanFinishFrom state v parents).map (fun next => (true,next))
      else
        let w := validHeaderSourceNeighborIndex (state.rem v)
        if inside : w<n then
          let vertex : Fin n := ⟨w,inside⟩
          let consumed := validHeaderSourceTarjanConsume state v
          if consumed.index vertex=0 then some (true,validHeaderSourceTarjanDiscover mask consumed vertex)
          else some (true,validHeaderSourceTarjanBackEdge consumed v vertex)
        else none

/-- All real while branches succeed and retain native control invariants.
The neighbor bound is DERIVED, not assumed or supplied by a graph oracle. -/
theorem valid_header_source_tarjan_while_ENTIRE_safe_native_state {n : Nat}
    (mask : Nat) (state : ValidHeaderSourceTarjanState n) (valid : ValidHeaderSourceTarjanStackInvariant state) :
    ∃ running next, validHeaderSourceTarjanWhileStep mask state=some (running,next) ∧
      ValidHeaderSourceTarjanStackInvariant next ∧ (running=false ↔ state.work=[]) := by
  cases work : state.work with
  | nil =>
      refine ⟨false,state,?_,valid,?_⟩
      · simp only [validHeaderSourceTarjanWhileStep,work]
      · simp only
  | cons v parents =>
      by_cases exhausted : state.rem v=0
      · obtain ⟨next,run,invariant,_⟩ :=
          valid_header_source_tarjan_finish_ENTIRE_native_state_and_physical_output state v parents valid work exhausted
        have actual : validHeaderSourceTarjanFinishFrom state v parents=some next := by
          simpa only [validHeaderSourceTarjanFinishStep,work,ite_eq_left exhausted] using run
        refine ⟨true,next,?_,invariant,?_⟩
        · simp only [validHeaderSourceTarjanWhileStep,work]
          rw [ite_eq_left exhausted,actual]
          rfl
        · simp only [Bool.true_eq_false,List.cons_ne_nil]
      · have chosen := (valid_header_source_neighbor_ENTIRE_actual_pop (state.rem v) exhausted).2.1
        have inside : validHeaderSourceNeighborIndex (state.rem v)<n := by
          by_cases bound : validHeaderSourceNeighborIndex (state.rem v)<n
          · exact bound
          · have powers := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_gt bound)
            have present := Nat.ge_two_pow_of_testBit chosen
            have width := valid.rem_bound v
            omega
        let w : Fin n := ⟨validHeaderSourceNeighborIndex (state.rem v),inside⟩
        let consumed := validHeaderSourceTarjanConsume state v
        have invariant := valid_header_source_tarjan_consume_ENTIRE_native_invariants state v valid exhausted
        by_cases unseen : consumed.index w=0
        · refine ⟨true,validHeaderSourceTarjanDiscover mask consumed w,?_,
            valid_header_source_tarjan_discover_ENTIRE_native_invariants mask consumed w invariant unseen,?_⟩
          · simp only [validHeaderSourceTarjanWhileStep,work,ite_eq_right exhausted,dite_eq_left inside]
            change (if consumed.index w=0 then _ else _)=_
            rw [ite_eq_left unseen]
          · simp only [Bool.true_eq_false,List.cons_ne_nil]
        · refine ⟨true,validHeaderSourceTarjanBackEdge consumed v w,?_,
            valid_header_source_tarjan_back_edge_ENTIRE_native_invariants consumed v w invariant,?_⟩
          · simp only [validHeaderSourceTarjanWhileStep,work,ite_eq_right exhausted,dite_eq_left inside]
            change (if consumed.index w=0 then _ else _)=_
            rw [ite_eq_right unseen]
          · simp only [Bool.true_eq_false,List.cons_ne_nil]

def validHeaderSourceTarjanRootStep {n : Nat} (mask : Nat) (state : ValidHeaderSourceTarjanState n) (v : Fin n) :
    ValidHeaderSourceTarjanState n :=
  if state.index v=0 then validHeaderSourceTarjanDiscover mask state v else state

/-- Actual roots in physical range order, interleaved with the real while
body. This unbounded transition relation contains no supplied SCC result. -/
inductive ValidHeaderSourceTarjanReachable (mask n : Nat) :
    List (Fin n) → ValidHeaderSourceTarjanState n → Prop
  | initial : ValidHeaderSourceTarjanReachable mask n (finListing n).elements (validHeaderSourceTarjanInitial n)
  | root (v : Fin n) (roots : List (Fin n)) (state : ValidHeaderSourceTarjanState n)
      (prior : ValidHeaderSourceTarjanReachable mask n (v::roots) state) (idle : state.work=[]) :
      ValidHeaderSourceTarjanReachable mask n roots (validHeaderSourceTarjanRootStep mask state v)
  | body (roots : List (Fin n)) (state next : ValidHeaderSourceTarjanState n)
      (prior : ValidHeaderSourceTarjanReachable mask n roots state)
      (step : validHeaderSourceTarjanWhileStep mask state=some (true,next)) :
      ValidHeaderSourceTarjanReachable mask n roots next

theorem valid_header_source_tarjan_reachable_ENTIRE_native_invariants {mask n : Nat}
    {roots : List (Fin n)} {state : ValidHeaderSourceTarjanState n}
    (trace : ValidHeaderSourceTarjanReachable mask n roots state) :
    ValidHeaderSourceTarjanStackInvariant state := by
  induction trace with
  | initial => exact valid_header_source_tarjan_initial_ENTIRE_stack_invariant n
  | root v roots state prior idle ih =>
      rw [validHeaderSourceTarjanRootStep]
      split
      · rename_i unseen
        exact valid_header_source_tarjan_discover_ENTIRE_native_invariants mask state v ih unseen
      · exact ih
  | body roots state next prior step ih =>
      obtain ⟨running,result,run,valid,_⟩ := valid_header_source_tarjan_while_ENTIRE_safe_native_state mask state ih
      have same : (running,result)=(true,next) := Option.some.inj (run.symm.trans step)
      cases same
      exact valid

/-- From actual initialization and original rows, EVERY reached source
configuration has a safe next while step, ordered active stacks, unique
nonzero discovery numbers and bounded native remainders at every n. -/
theorem valid_header_source_tarjan_reachable_ENTIRE_safe_execution {mask n : Nat}
    {roots : List (Fin n)} {state : ValidHeaderSourceTarjanState n}
    (trace : ValidHeaderSourceTarjanReachable mask n roots state) :
    ∃ running next, validHeaderSourceTarjanWhileStep mask state=some (running,next) ∧
      ValidHeaderSourceTarjanStackInvariant next ∧ (running=false ↔ state.work=[]) :=
  valid_header_source_tarjan_while_ENTIRE_safe_native_state mask state
    (valid_header_source_tarjan_reachable_ENTIRE_native_invariants trace)

theorem valid_header_source_tarjan_roots_ENTIRE_original_range (mask n : Nat) :
    ((finListing n).elements.map Fin.val)=List.range n ∧
      ValidHeaderSourceTarjanReachable mask n (finListing n).elements (validHeaderSourceTarjanInitial n) :=
  ⟨valid_header_source_mask_ENTIRE_fin_range_order n,.initial⟩

theorem valid_header_source_tarjan_array_ENTIRE_literal_read {n : Nat} {A : Type}
    (values : Fin n → A) (v : Fin n) (fallback : A) :
    (List.ofFn values).length=n ∧ (List.ofFn values).getD v.val fallback=values v := by
  refine ⟨List.length_ofFn,?_⟩
  rw [←List.getElem_eq_getD (h:=by simpa only [List.length_ofFn] using v.isLt),List.getElem_ofFn]

theorem valid_header_source_tarjan_array_ENTIRE_literal_write {n : Nat} {A : Type}
    (values : Fin n → A) (v : Fin n) (value : A) :
    List.ofFn (validHeaderSourceTarjanSet values v value)=(List.ofFn values).set v.val value := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_set]
  · intro i hi hj
    simp only [List.getElem_ofFn,List.getElem_set,validHeaderSourceTarjanSet,Fin.ext_iff]
    simp only [eq_comm]

theorem valid_header_source_tarjan_array_ENTIRE_literal_zero_initialization (n : Nat) {A : Type} (value : A) :
    List.ofFn (fun _ : Fin n => value)=List.replicate n value := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_replicate]
  · intro i hi hj
    simp only [List.getElem_ofFn,List.getElem_replicate]

theorem valid_header_source_tarjan_root_ENTIRE_literal_work_assignment {n : Nat}
    (mask : Nat) (state : ValidHeaderSourceTarjanState n) (v : Fin n) (idle : state.work=[]) :
    (validHeaderSourceTarjanRootStep mask state v).work=
      if state.index v=0 then [v] else [] := by
  rw [validHeaderSourceTarjanRootStep]
  split
  · simp only [validHeaderSourceTarjanDiscover,idle]
  · exact idle

/-- The literal range-for driver interleaves a complete while-work body
with the next outer root only after work is empty. False is final return. -/
def validHeaderSourceTarjanMachineStep {n : Nat} (mask : Nat) (roots : List (Fin n))
    (state : ValidHeaderSourceTarjanState n) : Option (Bool × List (Fin n) × ValidHeaderSourceTarjanState n) :=
  if state.work=[] then
    match roots with
    | [] => some (false,[],state)
    | v::remaining => some (true,remaining,validHeaderSourceTarjanRootStep mask state v)
  else
    (validHeaderSourceTarjanWhileStep mask state).map (fun result => (true,roots,result.2))

theorem valid_header_source_tarjan_machine_ENTIRE_reached_next_step {mask n : Nat}
    {roots : List (Fin n)} {state : ValidHeaderSourceTarjanState n}
    (trace : ValidHeaderSourceTarjanReachable mask n roots state) :
    ∃ running remaining next, validHeaderSourceTarjanMachineStep mask roots state=some (running,remaining,next) ∧
      ValidHeaderSourceTarjanStackInvariant next ∧
      (running=false ↔ roots=[] ∧ state.work=[]) := by
  have valid := valid_header_source_tarjan_reachable_ENTIRE_native_invariants trace
  by_cases idle : state.work=[]
  · cases roots with
    | nil =>
        refine ⟨false,[],state,?_,valid,?_⟩
        · simp only [validHeaderSourceTarjanMachineStep,ite_eq_left idle]
        · simp only [idle,and_self]
    | cons v roots =>
        refine ⟨true,roots,validHeaderSourceTarjanRootStep mask state v,?_,?_,?_⟩
        · simp only [validHeaderSourceTarjanMachineStep,ite_eq_left idle]
        · rw [validHeaderSourceTarjanRootStep]
          split
          · rename_i unseen
            exact valid_header_source_tarjan_discover_ENTIRE_native_invariants mask state v valid unseen
          · exact valid
        · simp only [Bool.true_eq_false,List.cons_ne_nil,false_and]
  · obtain ⟨running,next,run,invariant,exit⟩ := valid_header_source_tarjan_reachable_ENTIRE_safe_execution trace
    refine ⟨true,roots,next,?_,invariant,?_⟩
    · simp only [validHeaderSourceTarjanMachineStep,ite_eq_right idle,run,Option.map_some]
    · simp only [Bool.true_eq_false,idle,and_false]

theorem valid_header_source_tarjan_machine_ENTIRE_original_empty_graph (mask : Nat) :
    (finListing 0).elements=[] ∧
      validHeaderSourceTarjanMachineStep mask (finListing 0).elements (validHeaderSourceTarjanInitial 0)=
        some (false,[],validHeaderSourceTarjanInitial 0) ∧ (validHeaderSourceTarjanInitial 0).out=[] := by
  have roots : (finListing 0).elements=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v member
    exact Fin.elim0 v
  rw [roots]
  simp [validHeaderSourceTarjanMachineStep,validHeaderSourceTarjanInitial]

theorem valid_header_source_tarjan_machine_ENTIRE_actual_transition_reachable {mask n : Nat}
    {roots remaining : List (Fin n)} {state next : ValidHeaderSourceTarjanState n}
    (trace : ValidHeaderSourceTarjanReachable mask n roots state)
    (step : validHeaderSourceTarjanMachineStep mask roots state=some (true,remaining,next)) :
    ValidHeaderSourceTarjanReachable mask n remaining next := by
  by_cases idle : state.work=[]
  · cases roots with
    | nil =>
        simp only [validHeaderSourceTarjanMachineStep,ite_eq_left idle] at step
        cases step
    | cons v roots =>
        have actual : validHeaderSourceTarjanMachineStep mask (v::roots) state=
            some (true,roots,validHeaderSourceTarjanRootStep mask state v) := by
          simp only [validHeaderSourceTarjanMachineStep,ite_eq_left idle]
        have coordinates : roots=remaining ∧ validHeaderSourceTarjanRootStep mask state v=next := by
          simpa only [Prod.mk.injEq,true_and] using Option.some.inj (actual.symm.trans step)
        rcases coordinates with ⟨rfl,rfl⟩
        exact .root v _ state trace idle
  · obtain ⟨running,result,run,valid,exit⟩ := valid_header_source_tarjan_reachable_ENTIRE_safe_execution trace
    have runningTrue : running=true := by
      cases running with
      | false => exact False.elim (idle (exit.mp rfl))
      | true => rfl
    subst running
    have actual : validHeaderSourceTarjanMachineStep mask roots state=some (true,roots,result) := by
      simp only [validHeaderSourceTarjanMachineStep,ite_eq_right idle,run,Option.map_some]
    have coordinates : roots=remaining ∧ result=next := by
      simpa only [Prod.mk.injEq,true_and] using Option.some.inj (actual.symm.trans step)
    rcases coordinates with ⟨rfl,rfl⟩
    exact .body _ _ _ trace run

/-- At every actual machine edge, starting from the literal initialization,
the representation retains all control/index/row bounds. This is an
unbounded invariant theorem, not a fixed-prefix execution certificate. -/
theorem valid_header_source_tarjan_machine_ENTIRE_actual_transition_invariants {mask n : Nat}
    {roots remaining : List (Fin n)} {state next : ValidHeaderSourceTarjanState n}
    (trace : ValidHeaderSourceTarjanReachable mask n roots state)
    (step : validHeaderSourceTarjanMachineStep mask roots state=some (true,remaining,next)) :
    ValidHeaderSourceTarjanStackInvariant next :=
  valid_header_source_tarjan_reachable_ENTIRE_native_invariants
    (valid_header_source_tarjan_machine_ENTIRE_actual_transition_reachable trace step)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal

theorem valid_header_source_tarjan_measure_ENTIRE_sum_update {n : Nat}
    (values : Fin n → Nat) (v : Fin n) (value : Nat) :
    (((finListing n).elements.map (validHeaderSourceTarjanSet values v value)).sum)+values v=
      ((finListing n).elements.map values).sum+value := by
  have pointwise : ∀ w, validHeaderSourceTarjanSet values v value w+(if w=v then values v else 0)=
      values w+(if w=v then value else 0) := by
    intro w
    by_cases same : w=v
    · subst w; simp [validHeaderSourceTarjanSet,Nat.add_comm]
    · simp [validHeaderSourceTarjanSet,same]
  have sums := congrArg List.sum (List.map_congr_left (l:=(finListing n).elements)
    (fun w _ => pointwise w))
  rw [sum_map_add_weights,sum_map_add_weights,
    sum_map_single_weight (finListing n).nodup v ((finListing n).complete v),
    sum_map_single_weight (finListing n).nodup v ((finListing n).complete v)] at sums
  exact sums

def validHeaderSourceTarjanUnseen {n : Nat} (state : ValidHeaderSourceTarjanState n) : Nat :=
  ((finListing n).elements.map (fun v => if state.index v=0 then 1 else 0)).sum

def validHeaderSourceTarjanRemainingBits {n : Nat} (state : ValidHeaderSourceTarjanState n) : Nat :=
  ((finListing n).elements.map state.rem).sum

def validHeaderSourceTarjanMeasure {n : Nat} (roots : List (Fin n)) (state : ValidHeaderSourceTarjanState n) :
    Nat × Nat × Nat :=
  (validHeaderSourceTarjanUnseen state,validHeaderSourceTarjanRemainingBits state,state.work.length+roots.length)

def ValidHeaderSourceTarjanMeasureLess : (Nat × Nat × Nat) → (Nat × Nat × Nat) → Prop :=
  Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt)

theorem valid_header_source_tarjan_discover_ENTIRE_unseen_drop {n : Nat}
    (mask : Nat) (state : ValidHeaderSourceTarjanState n) (v : Fin n)
    (valid : ValidHeaderSourceTarjanStackInvariant state) (unseen : state.index v=0) :
    validHeaderSourceTarjanUnseen (validHeaderSourceTarjanDiscover mask state v)+1=
      validHeaderSourceTarjanUnseen state := by
  let old := fun w : Fin n => if state.index w=0 then 1 else 0
  have changed : (fun w : Fin n => if (validHeaderSourceTarjanDiscover mask state v).index w=0 then 1 else 0)=
      validHeaderSourceTarjanSet old v 0 := by
    funext w
    by_cases same : w=v
    · subst w
      simp [validHeaderSourceTarjanDiscover,validHeaderSourceTarjanSet,
        Nat.ne_of_gt valid.counter_positive]
    · simp [validHeaderSourceTarjanDiscover,validHeaderSourceTarjanSet,old,same]
  have update := valid_header_source_tarjan_measure_ENTIRE_sum_update old v 0
  change _+1=_
  rw [validHeaderSourceTarjanUnseen,changed]
  have atRoot : old v=1 := by simp only [old,unseen,ite_true]
  rw [atRoot,Nat.add_zero] at update
  exact update

theorem valid_header_source_tarjan_consume_ENTIRE_remaining_drop {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (v : Fin n) (positive : state.rem v≠0) :
    validHeaderSourceTarjanUnseen (validHeaderSourceTarjanConsume state v)=validHeaderSourceTarjanUnseen state ∧
      validHeaderSourceTarjanRemainingBits (validHeaderSourceTarjanConsume state v)<validHeaderSourceTarjanRemainingBits state := by
  refine ⟨rfl,?_⟩
  have update := valid_header_source_tarjan_measure_ENTIRE_sum_update state.rem v
    (validHeaderSourceNeighborNext (state.rem v))
  have decrease := valid_header_source_neighbor_ENTIRE_next_decreases (state.rem v) positive
  change ((finListing n).elements.map (validHeaderSourceTarjanSet state.rem v _)).sum < _
  change _+state.rem v=validHeaderSourceTarjanRemainingBits state+_ at update
  omega

theorem valid_header_source_tarjan_back_edge_ENTIRE_measure_unchanged {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (v w : Fin n) (roots : List (Fin n)) :
    validHeaderSourceTarjanMeasure roots (validHeaderSourceTarjanBackEdge state v w)=
      validHeaderSourceTarjanMeasure roots state := by
  rw [validHeaderSourceTarjanBackEdge]
  split <;> rfl

theorem valid_header_source_tarjan_while_ENTIRE_measure_descent {n : Nat}
    (mask : Nat) (roots : List (Fin n)) (state next : ValidHeaderSourceTarjanState n)
    (valid : ValidHeaderSourceTarjanStackInvariant state)
    (step : validHeaderSourceTarjanWhileStep mask state=some (true,next)) :
    ValidHeaderSourceTarjanMeasureLess (validHeaderSourceTarjanMeasure roots next)
      (validHeaderSourceTarjanMeasure roots state) := by
  cases work : state.work with
  | nil =>
      simp only [validHeaderSourceTarjanWhileStep,work] at step
      cases step
  | cons v parents =>
      by_cases exhausted : state.rem v=0
      · obtain ⟨result,finish,_,indexSame,_,remSame,workSame,_⟩ :=
          valid_header_source_tarjan_finish_ENTIRE_native_state_and_physical_output state v parents valid work exhausted
        have actualFinish : validHeaderSourceTarjanFinishFrom state v parents=some result := by
          simpa only [validHeaderSourceTarjanFinishStep,work,ite_eq_left exhausted] using finish
        have actual : validHeaderSourceTarjanWhileStep mask state=some (true,result) := by
          simp only [validHeaderSourceTarjanWhileStep,work,ite_eq_left exhausted,actualFinish,Option.map_some]
        have same : result=next := congrArg Prod.snd (Option.some.inj (actual.symm.trans step))
        rw [←same]
        apply Prod.lex_def.mpr
        right
        refine ⟨?_,?_⟩
        · change validHeaderSourceTarjanUnseen result=validHeaderSourceTarjanUnseen state
          simp only [validHeaderSourceTarjanUnseen,indexSame]
        · apply Prod.lex_def.mpr
          right
          refine ⟨?_,?_⟩
          · change validHeaderSourceTarjanRemainingBits result=validHeaderSourceTarjanRemainingBits state
            simp only [validHeaderSourceTarjanRemainingBits,remSame]
          · change result.work.length+roots.length<state.work.length+roots.length
            rw [workSame,work]
            simp only [List.length_cons]
            omega
      · simp only [validHeaderSourceTarjanWhileStep,work,ite_eq_right exhausted] at step
        split at step
        · rename_i inside
          let w : Fin n := ⟨validHeaderSourceNeighborIndex (state.rem v),inside⟩
          let consumed := validHeaderSourceTarjanConsume state v
          have consumedValid := valid_header_source_tarjan_consume_ENTIRE_native_invariants state v valid exhausted
          change (if consumed.index w=0 then some (true,validHeaderSourceTarjanDiscover mask consumed w)
            else some (true,validHeaderSourceTarjanBackEdge consumed v w))=some (true,next) at step
          by_cases unseen : consumed.index w=0
          · rw [ite_eq_left unseen] at step
            have same : validHeaderSourceTarjanDiscover mask consumed w=next := congrArg Prod.snd (Option.some.inj step)
            rw [←same]
            apply Prod.Lex.left
            have drop := valid_header_source_tarjan_discover_ENTIRE_unseen_drop mask consumed w consumedValid unseen
            change validHeaderSourceTarjanUnseen (validHeaderSourceTarjanDiscover mask consumed w)<validHeaderSourceTarjanUnseen state
            have unchanged : validHeaderSourceTarjanUnseen consumed=validHeaderSourceTarjanUnseen state := rfl
            omega
          · rw [ite_eq_right unseen] at step
            have same : validHeaderSourceTarjanBackEdge consumed v w=next := congrArg Prod.snd (Option.some.inj step)
            rw [←same,valid_header_source_tarjan_back_edge_ENTIRE_measure_unchanged]
            obtain ⟨unseenSame,remainingLess⟩ := valid_header_source_tarjan_consume_ENTIRE_remaining_drop state v exhausted
            apply Prod.lex_def.mpr
            exact Or.inr ⟨unseenSame,Prod.Lex.left _ _ remainingLess⟩
        · cases step

theorem valid_header_source_tarjan_machine_ENTIRE_measure_descent {mask n : Nat}
    {roots remaining : List (Fin n)} {state next : ValidHeaderSourceTarjanState n}
    (trace : ValidHeaderSourceTarjanReachable mask n roots state)
    (step : validHeaderSourceTarjanMachineStep mask roots state=some (true,remaining,next)) :
    ValidHeaderSourceTarjanMeasureLess (validHeaderSourceTarjanMeasure remaining next)
      (validHeaderSourceTarjanMeasure roots state) := by
  have valid := valid_header_source_tarjan_reachable_ENTIRE_native_invariants trace
  by_cases idle : state.work=[]
  · cases roots with
    | nil =>
        simp only [validHeaderSourceTarjanMachineStep,ite_eq_left idle] at step
        cases step
    | cons v roots =>
        have actual : validHeaderSourceTarjanMachineStep mask (v::roots) state=
            some (true,roots,validHeaderSourceTarjanRootStep mask state v) := by
          simp only [validHeaderSourceTarjanMachineStep,ite_eq_left idle]
        have coordinates : roots=remaining ∧ validHeaderSourceTarjanRootStep mask state v=next := by
          simpa only [Prod.mk.injEq,true_and] using Option.some.inj (actual.symm.trans step)
        rcases coordinates with ⟨rfl,rfl⟩
        rw [validHeaderSourceTarjanRootStep]
        split
        · rename_i unseen
          apply Prod.Lex.left
          have decrease := valid_header_source_tarjan_discover_ENTIRE_unseen_drop mask state v valid unseen
          change validHeaderSourceTarjanUnseen (validHeaderSourceTarjanDiscover mask state v)<validHeaderSourceTarjanUnseen state
          omega
        · apply Prod.Lex.right
          apply Prod.Lex.right
          change state.work.length+roots.length<state.work.length+(v::roots).length
          simp only [List.length_cons]
          omega
  · obtain ⟨running,result,run,_,exit⟩ := valid_header_source_tarjan_reachable_ENTIRE_safe_execution trace
    have runningTrue : running=true := by
      cases running with
      | false => exact False.elim (idle (exit.mp rfl))
      | true => rfl
    subst running
    have actual : validHeaderSourceTarjanMachineStep mask roots state=some (true,roots,result) := by
      simp only [validHeaderSourceTarjanMachineStep,ite_eq_right idle,run,Option.map_some]
    have coordinates : roots=remaining ∧ result=next := by
      simpa only [Prod.mk.injEq,true_and] using Option.some.inj (actual.symm.trans step)
    rcases coordinates with ⟨rfl,rfl⟩
    exact valid_header_source_tarjan_while_ENTIRE_measure_descent mask _ state _ valid run

/-- The actual driver, recursively following its OWN next machine state.
No cutoff, SCC oracle, or precomputed output supplies its result. -/
def validHeaderSourceTarjanRun {mask n : Nat} (roots : List (Fin n)) (state : ValidHeaderSourceTarjanState n)
    (trace : ValidHeaderSourceTarjanReachable mask n roots state) : Option (ValidHeaderSourceTarjanState n) :=
  match step : validHeaderSourceTarjanMachineStep mask roots state with
  | none => none
  | some (false,_,next) => some next
  | some (true,remaining,next) => validHeaderSourceTarjanRun remaining next
      (valid_header_source_tarjan_machine_ENTIRE_actual_transition_reachable trace step)
termination_by validHeaderSourceTarjanMeasure roots state
decreasing_by exact valid_header_source_tarjan_machine_ENTIRE_measure_descent trace step

theorem valid_header_source_tarjan_machine_ENTIRE_halt_coordinates {mask n : Nat}
    {roots remaining : List (Fin n)} {state next : ValidHeaderSourceTarjanState n}
    (step : validHeaderSourceTarjanMachineStep mask roots state=some (false,remaining,next)) :
    roots=[] ∧ state.work=[] ∧ remaining=[] ∧ next=state := by
  by_cases idle : state.work=[]
  · cases roots with
    | nil =>
        have actual : validHeaderSourceTarjanMachineStep mask [] state=some (false,[],state) := by
          simp only [validHeaderSourceTarjanMachineStep,ite_eq_left idle]
        have coordinates : []=remaining ∧ state=next := by
          simpa only [Prod.mk.injEq,true_and] using Option.some.inj (actual.symm.trans step)
        exact ⟨rfl,idle,coordinates.1.symm,coordinates.2.symm⟩
    | cons v roots =>
        simp only [validHeaderSourceTarjanMachineStep,ite_eq_left idle] at step
        cases step
  · simp only [validHeaderSourceTarjanMachineStep,ite_eq_right idle] at step
    cases run : validHeaderSourceTarjanWhileStep mask state with
    | none =>
        simp only [run,Option.map_none] at step
        cases step
    | some result =>
        simp only [run,Option.map_some,Option.some.injEq,Prod.mk.injEq,Bool.true_eq_false,false_and] at step

/-- A COMPLETE finite source trace ending at the actual outer-for/while
return, rather than a prescribed number of steps. -/
inductive ValidHeaderSourceTarjanTerminatingTrace (mask n : Nat) :
    List (Fin n) → ValidHeaderSourceTarjanState n → ValidHeaderSourceTarjanState n → Prop
  | halt (state : ValidHeaderSourceTarjanState n) (idle : state.work=[]) :
      ValidHeaderSourceTarjanTerminatingTrace mask n [] state state
  | step (roots remaining : List (Fin n)) (state next final : ValidHeaderSourceTarjanState n)
      (call : validHeaderSourceTarjanMachineStep mask roots state=some (true,remaining,next))
      (tail : ValidHeaderSourceTarjanTerminatingTrace mask n remaining next final) :
      ValidHeaderSourceTarjanTerminatingTrace mask n roots state final

theorem valid_header_source_tarjan_run_ENTIRE_halt_equation {mask n : Nat}
    (roots : List (Fin n)) (state : ValidHeaderSourceTarjanState n)
    (trace : ValidHeaderSourceTarjanReachable mask n roots state) (remaining : List (Fin n))
    (next : ValidHeaderSourceTarjanState n)
    (call : validHeaderSourceTarjanMachineStep mask roots state=some (false,remaining,next)) :
    validHeaderSourceTarjanRun roots state trace=some next := by
  rw [validHeaderSourceTarjanRun]
  split
  · rename_i error
    have bad := error.symm.trans call
    cases bad
  · rename_i remaining' next' actual
    have coordinates := Option.some.inj (actual.symm.trans call)
    have same : next'=next := congrArg (fun result : Bool × List (Fin n) × ValidHeaderSourceTarjanState n => result.2.2) coordinates
    exact congrArg some same
  · rename_i remaining' next' actual
    have bad : true=false := congrArg Prod.fst (Option.some.inj (actual.symm.trans call))
    cases bad

theorem valid_header_source_tarjan_run_ENTIRE_step_equation {mask n : Nat}
    (roots : List (Fin n)) (state : ValidHeaderSourceTarjanState n)
    (trace : ValidHeaderSourceTarjanReachable mask n roots state) (remaining : List (Fin n))
    (next : ValidHeaderSourceTarjanState n)
    (call : validHeaderSourceTarjanMachineStep mask roots state=some (true,remaining,next)) :
    validHeaderSourceTarjanRun roots state trace=validHeaderSourceTarjanRun remaining next
      (valid_header_source_tarjan_machine_ENTIRE_actual_transition_reachable trace call) := by
  rw [validHeaderSourceTarjanRun]
  split
  · rename_i error
    have bad := error.symm.trans call
    cases bad
  · rename_i remaining' next' actual
    have bad : false=true := congrArg Prod.fst (Option.some.inj (actual.symm.trans call))
    cases bad
  · rename_i remaining' next' actual
    have coordinates : remaining'=remaining ∧ next'=next := by
      simpa only [Prod.mk.injEq,true_and] using Option.some.inj (actual.symm.trans call)
    rcases coordinates with ⟨rfl,rfl⟩
    rfl

theorem valid_header_source_tarjan_run_ENTIRE_terminating_actual_execution {mask n : Nat}
    (roots : List (Fin n)) (state : ValidHeaderSourceTarjanState n)
    (trace : ValidHeaderSourceTarjanReachable mask n roots state) :
    ∃ final, validHeaderSourceTarjanRun roots state trace=some final ∧
      ValidHeaderSourceTarjanTerminatingTrace mask n roots state final ∧
      ValidHeaderSourceTarjanReachable mask n [] final ∧ final.work=[] ∧
      validHeaderSourceTarjanMachineStep mask [] final=some (false,[],final) := by
  obtain ⟨running,remaining,next,step,_,exit⟩ := valid_header_source_tarjan_machine_ENTIRE_reached_next_step trace
  cases running with
  | false =>
      obtain ⟨rootsEmpty,idle,remainingEmpty,nextSame⟩ := valid_header_source_tarjan_machine_ENTIRE_halt_coordinates step
      subst roots
      subst remaining
      subst next
      refine ⟨state,?_,.halt state idle,trace,idle,step⟩
      exact valid_header_source_tarjan_run_ENTIRE_halt_equation [] state trace [] state step
  | true =>
      let reached := valid_header_source_tarjan_machine_ENTIRE_actual_transition_reachable trace step
      obtain ⟨final,run,execution,finalReachable,idle,halt⟩ :=
        valid_header_source_tarjan_run_ENTIRE_terminating_actual_execution remaining next reached
      refine ⟨final,?_,.step roots remaining state next final step execution,finalReachable,idle,halt⟩
      exact (valid_header_source_tarjan_run_ENTIRE_step_equation roots state trace remaining next step).trans run
termination_by validHeaderSourceTarjanMeasure roots state
decreasing_by exact valid_header_source_tarjan_machine_ENTIRE_measure_descent trace step

def validHeaderSourceTarjanMaskQuery (mask n : Nat) : Option (List Nat) :=
  (validHeaderSourceTarjanRun (mask:=mask) (finListing n).elements (validHeaderSourceTarjanInitial n) .initial).map
    (fun state => state.out)

/-- Actual all-size mask/rows source query ALWAYS terminates, follows the
whole native trace, and returns its literal emitted list. SCC graph
semantics remain a separate theorem, not a premise of this port. -/
theorem valid_header_source_tarjan_query_ENTIRE_native_terminating_trace (mask n : Nat) :
    ∃ final, validHeaderSourceTarjanMaskQuery mask n=some final.out ∧
      ValidHeaderSourceTarjanTerminatingTrace mask n (finListing n).elements (validHeaderSourceTarjanInitial n) final ∧
      ValidHeaderSourceTarjanReachable mask n [] final ∧ final.work=[] ∧
      validHeaderSourceTarjanMachineStep mask [] final=some (false,[],final) := by
  obtain ⟨final,run,execution,reached,idle,halt⟩ :=
    valid_header_source_tarjan_run_ENTIRE_terminating_actual_execution (finListing n).elements
      (validHeaderSourceTarjanInitial n) (.initial (mask:=mask))
  refine ⟨final,?_,execution,reached,idle,halt⟩
  simp only [validHeaderSourceTarjanMaskQuery,run,Option.map_some]

theorem valid_header_source_tarjan_query_ENTIRE_BOTH_original_graph_inputs (n : Nat) (loops : Bool)
    (graph : ValidHeaderSourceModeGraphs n loops) :
    let mask := validHeaderSourceModeGraphMask n loops graph
    ∃ final, validHeaderSourceTarjanMaskQuery mask n=some final.out ∧
      ValidHeaderSourceTarjanTerminatingTrace mask n (finListing n).elements (validHeaderSourceTarjanInitial n) final ∧
      ValidHeaderSourceTarjanReachable mask n [] final ∧ final.work=[] ∧
      (∀ a b : Fin n, ((validHeaderSourceRows mask n).getD a.val 0).testBit b.val=
        validHeaderSourceModeGraphMatrix n loops graph a b) := by
  dsimp only
  obtain ⟨final,run,execution,reached,idle,_⟩ :=
    valid_header_source_tarjan_query_ENTIRE_native_terminating_trace (validHeaderSourceModeGraphMask n loops graph) n
  exact ⟨final,run,execution,reached,idle,valid_header_source_mode_graph_mask_ENTIRE_original_rows n loops graph⟩

theorem valid_header_source_tarjan_complete_trace_ENTIRE_native_evaluator {mask n : Nat}
    {roots : List (Fin n)} {state final : ValidHeaderSourceTarjanState n}
    (execution : ValidHeaderSourceTarjanTerminatingTrace mask n roots state final)
    (reached : ValidHeaderSourceTarjanReachable mask n roots state) :
    validHeaderSourceTarjanRun roots state reached=some final := by
  revert reached
  induction execution with
  | halt state idle =>
      intro reached
      apply valid_header_source_tarjan_run_ENTIRE_halt_equation [] state reached [] state
      simp only [validHeaderSourceTarjanMachineStep,ite_eq_left idle]
  | step roots remaining state next final call tail ih =>
      intro reached
      exact (valid_header_source_tarjan_run_ENTIRE_step_equation roots state reached remaining next call).trans
        (ih (valid_header_source_tarjan_machine_ENTIRE_actual_transition_reachable reached call))

theorem valid_header_source_tarjan_run_ENTIRE_complete_trace_iff {mask n : Nat}
    (roots : List (Fin n)) (state final : ValidHeaderSourceTarjanState n)
    (reached : ValidHeaderSourceTarjanReachable mask n roots state) :
    validHeaderSourceTarjanRun roots state reached=some final ↔
      ValidHeaderSourceTarjanTerminatingTrace mask n roots state final := by
  constructor
  · intro run
    obtain ⟨actual,actualRun,execution,_,_,_⟩ :=
      valid_header_source_tarjan_run_ENTIRE_terminating_actual_execution roots state reached
    have same : actual=final := Option.some.inj (actualRun.symm.trans run)
    exact same ▸ execution
  · intro execution
    exact valid_header_source_tarjan_complete_trace_ENTIRE_native_evaluator execution reached

/-- BOTH directions of the native evaluator / genuine complete source
trace correspondence, with no SCC partition supplying either output. -/
theorem valid_header_source_tarjan_query_ENTIRE_source_evaluator_iff (mask n : Nat) (output : List Nat) :
    validHeaderSourceTarjanMaskQuery mask n=some output ↔
      ∃ final, ValidHeaderSourceTarjanTerminatingTrace mask n (finListing n).elements
        (validHeaderSourceTarjanInitial n) final ∧ output=final.out := by
  constructor
  · intro query
    obtain ⟨final,actual,execution,_,_,_⟩ := valid_header_source_tarjan_query_ENTIRE_native_terminating_trace mask n
    have same : final.out=output := Option.some.inj (actual.symm.trans query)
    exact ⟨final,execution,same.symm⟩
  · rintro ⟨final,execution,rfl⟩
    have run := valid_header_source_tarjan_complete_trace_ENTIRE_native_evaluator execution (.initial (mask:=mask))
    simp only [validHeaderSourceTarjanMaskQuery,run,Option.map_some]

theorem valid_header_source_tarjan_query_ENTIRE_literal_empty_return (mask : Nat) :
    validHeaderSourceTarjanMaskQuery mask 0=some [] := by
  obtain ⟨_,step,_⟩ := valid_header_source_tarjan_machine_ENTIRE_original_empty_graph mask
  have run := valid_header_source_tarjan_run_ENTIRE_halt_equation (finListing 0).elements
    (validHeaderSourceTarjanInitial 0) (.initial (mask:=mask)) [] (validHeaderSourceTarjanInitial 0) step
  simp only [validHeaderSourceTarjanMaskQuery,run,Option.map_some]
  rfl

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal

/-- Native low values of live work vertices name an actual active slot;
every active slot still has an older-or-equal work ancestor. -/
structure ValidHeaderSourceTarjanLowInvariant {n : Nat} (state : ValidHeaderSourceTarjanState n) : Prop where
  witness : ∀ v, v∈state.work → ∃ w, w∈state.stk ∧ state.low v=state.index w ∧ state.index w≤state.index v
  ancestor : ∀ w, w∈state.stk → ∃ v, v∈state.work ∧ state.index v≤state.index w

theorem valid_header_source_tarjan_low_ENTIRE_initial (n : Nat) :
    ValidHeaderSourceTarjanLowInvariant (validHeaderSourceTarjanInitial n) := by
  constructor <;> simp [validHeaderSourceTarjanInitial]

theorem valid_header_source_tarjan_low_ENTIRE_discovery {n : Nat}
    (mask : Nat) (state : ValidHeaderSourceTarjanState n) (v : Fin n)
    (valid : ValidHeaderSourceTarjanStackInvariant state) (low : ValidHeaderSourceTarjanLowInvariant state)
    (unseen : state.index v=0) :
    ValidHeaderSourceTarjanLowInvariant (validHeaderSourceTarjanDiscover mask state v) := by
  let next := validHeaderSourceTarjanDiscover mask state v
  have absent : ∀ w, w∈state.stk → w≠v := by
    intro w member same; subst w
    exact valid.stack_discovered v member unseen
  have indexOld : ∀ w, w≠v → next.index w=state.index w := by
    intro w different
    simp only [next,validHeaderSourceTarjanDiscover,validHeaderSourceTarjanSet,ite_eq_right different]
  have lowOld : ∀ w, w≠v → next.low w=state.low w := by
    intro w different
    simp only [next,validHeaderSourceTarjanDiscover,validHeaderSourceTarjanSet,ite_eq_right different]
  change ValidHeaderSourceTarjanLowInvariant next
  constructor
  · intro x member
    change x∈v::state.work at member
    rcases List.mem_cons.mp member with same | old
    · subst x
      refine ⟨v,List.mem_cons_self ..,?_,Nat.le_refl _⟩
      simp [next,validHeaderSourceTarjanDiscover,validHeaderSourceTarjanSet]
    · obtain ⟨w,active,eq,bound⟩ := low.witness x old
      have xOld := absent x (valid.work_mem x old)
      refine ⟨w,List.mem_cons_of_mem v active,?_,?_⟩
      · rw [lowOld x xOld,indexOld w (absent w active)]
        exact eq
      · rw [indexOld x xOld,indexOld w (absent w active)]
        exact bound
  · intro w member
    change w∈v::state.stk at member
    rcases List.mem_cons.mp member with same | old
    · subst w; exact ⟨v,List.mem_cons_self ..,Nat.le_refl _⟩
    · obtain ⟨x,work,bound⟩ := low.ancestor w old
      refine ⟨x,List.mem_cons_of_mem v work,?_⟩
      rw [indexOld x (absent x (valid.work_mem x work)),indexOld w (absent w old)]
      exact bound

theorem valid_header_source_tarjan_low_ENTIRE_consume {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (v : Fin n) (low : ValidHeaderSourceTarjanLowInvariant state) :
    ValidHeaderSourceTarjanLowInvariant (validHeaderSourceTarjanConsume state v) :=
  ⟨low.witness,low.ancestor⟩

theorem valid_header_source_tarjan_low_ENTIRE_back_edge {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (v w : Fin n) (parents : List (Fin n))
    (valid : ValidHeaderSourceTarjanStackInvariant state) (low : ValidHeaderSourceTarjanLowInvariant state)
    (work : state.work=v::parents) :
    ValidHeaderSourceTarjanLowInvariant (validHeaderSourceTarjanBackEdge state v w) := by
  rw [validHeaderSourceTarjanBackEdge]
  split
  · rename_i update
    have conjunction : state.onstk w=true ∧ decide (state.index w<state.low v)=true := by
      simpa only [Bool.and_eq_true] using update
    obtain ⟨active,less⟩ := conjunction
    have smaller := of_decide_eq_true less
    obtain ⟨old,oldMember,oldLow,oldBound⟩ := low.witness v (work ▸ List.mem_cons_self ..)
    refine ⟨?_,low.ancestor⟩
    intro x member
    by_cases same : x=v
    · subst x
      refine ⟨w,(valid.active_exact w).mp active,?_,?_⟩
      · simp [validHeaderSourceTarjanSet]
      · change state.index w≤state.index v
        omega
    · obtain ⟨y,member,eq,bound⟩ := low.witness x member
      refine ⟨y,member,?_,bound⟩
      simp only [validHeaderSourceTarjanSet,ite_eq_right same]
      exact eq
  · exact low

theorem valid_header_source_tarjan_last_work_ENTIRE_native_closes {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (v : Fin n)
    (low : ValidHeaderSourceTarjanLowInvariant state) (work : state.work=[v]) :
    state.low v=state.index v := by
  obtain ⟨w,active,eq,bound⟩ := low.witness v (work ▸ List.mem_cons_self ..)
  obtain ⟨a,member,older⟩ := low.ancestor w active
  rw [work,List.mem_singleton] at member
  subst a
  omega

theorem valid_header_source_tarjan_after_work_pop_ENTIRE_low_witness {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (v : Fin n) (parents : List (Fin n))
    (low : ValidHeaderSourceTarjanLowInvariant state) (work : state.work=v::parents) :
    ∀ x, x∈parents → ∃ w, w∈state.stk ∧
      (validHeaderSourceTarjanAfterWorkPop state v parents).low x=state.index w ∧ state.index w≤state.index x := by
  intro x member
  obtain ⟨old,oldMember,oldEq,oldBound⟩ := low.witness x (work ▸ List.mem_cons_of_mem v member)
  cases parents with
  | nil => cases member
  | cons parent rest =>
      have parentMember : parent∈state.work := work ▸ List.mem_cons_of_mem v (List.mem_cons_self ..)
      obtain ⟨p,pActive,parentEq,parentBound⟩ := low.witness parent parentMember
      obtain ⟨child,childActive,childEq,childBound⟩ := low.witness v (work ▸ List.mem_cons_self ..)
      by_cases update : state.low v<state.low parent
      · by_cases same : x=parent
        · subst x
          refine ⟨child,childActive,?_,?_⟩
          · simp only [validHeaderSourceTarjanAfterWorkPop,ite_eq_left update,validHeaderSourceTarjanSet,ite_true]
            exact childEq
          · omega
        · refine ⟨old,oldMember,?_,oldBound⟩
          simp only [validHeaderSourceTarjanAfterWorkPop,ite_eq_left update,validHeaderSourceTarjanSet,ite_eq_right same]
          exact oldEq
      · refine ⟨old,oldMember,?_,oldBound⟩
        simp only [validHeaderSourceTarjanAfterWorkPop,ite_eq_right update]
        exact oldEq

theorem valid_header_source_tarjan_finish_ENTIRE_low_invariant {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (v : Fin n) (parents : List (Fin n))
    (valid : ValidHeaderSourceTarjanStackInvariant state) (low : ValidHeaderSourceTarjanLowInvariant state)
    (work : state.work=v::parents) (exhausted : state.rem v=0) :
    ∃ next, validHeaderSourceTarjanFinishStep state=some next ∧ ValidHeaderSourceTarjanLowInvariant next := by
  obtain ⟨next,run,_,indexSame,_,_,workSame,lowSame,effect⟩ :=
    valid_header_source_tarjan_finish_ENTIRE_native_state_and_physical_output state v parents valid work exhausted
  have witnesses := valid_header_source_tarjan_after_work_pop_ENTIRE_low_witness state v parents low work
  have ordered := valid.work_order
  rw [work] at ordered
  refine ⟨next,run,?_⟩
  rcases effect with ⟨notCloses,stackSame,_,_⟩ | ⟨closes,before,comp,split,_⟩
  · constructor
    · intro x member
      rw [workSame] at member
      obtain ⟨w,active,eq,bound⟩ := witnesses x member
      refine ⟨w,stackSame ▸ active,?_,?_⟩
      · rw [lowSame,indexSame]; exact eq
      · rw [indexSame]; exact bound
    · intro w active
      rw [stackSame] at active
      obtain ⟨a,member,bound⟩ := low.ancestor w active
      rw [work,List.mem_cons] at member
      rcases member with same | parent
      · subst a
        cases parents with
        | nil => exact False.elim (notCloses (valid_header_source_tarjan_last_work_ENTIRE_native_closes state v low work))
        | cons parent rest =>
            refine ⟨parent,workSame ▸ List.mem_cons_self ..,?_⟩
            rw [indexSame]
            have older := (List.pairwise_cons.mp ordered).1 parent (List.mem_cons_self ..)
            omega
      · exact ⟨a,workSame ▸ parent,indexSame ▸ bound⟩
  · obtain ⟨restOrder,bounds,disjoint,olderRemain⟩ :=
      valid_header_source_tarjan_ordered_pop_ENTIRE_surviving_ancestors state.index state.stk before v next.stk
        valid.stack_order split
    have restOlder : ∀ w, w∈next.stk → state.index w<state.index v := by
      have framed := valid.stack_order
      rw [split] at framed
      exact (List.pairwise_cons.mp (List.pairwise_append.mp framed).2.1).1
    constructor
    · intro x member
      rw [workSame] at member
      obtain ⟨w,active,eq,bound⟩ := witnesses x member
      have parentOlder := (List.pairwise_cons.mp ordered).1 x member
      refine ⟨w,olderRemain w active (by omega),?_,?_⟩
      · rw [lowSame,indexSame]; exact eq
      · rw [indexSame]; exact bound
    · intro w active
      have original : w∈state.stk := split ▸ List.mem_append_right _ (List.mem_cons_of_mem v active)
      obtain ⟨a,member,bound⟩ := low.ancestor w original
      rw [work,List.mem_cons] at member
      have older := restOlder w active
      rcases member with same | parent
      · subst a; omega
      · exact ⟨a,workSame ▸ parent,indexSame ▸ bound⟩

theorem valid_header_source_tarjan_while_ENTIRE_low_invariant {n : Nat}
    (mask : Nat) (state next : ValidHeaderSourceTarjanState n) (running : Bool)
    (valid : ValidHeaderSourceTarjanStackInvariant state) (low : ValidHeaderSourceTarjanLowInvariant state)
    (step : validHeaderSourceTarjanWhileStep mask state=some (running,next)) :
    ValidHeaderSourceTarjanLowInvariant next := by
  cases work : state.work with
  | nil =>
      have actual : validHeaderSourceTarjanWhileStep mask state=some (false,state) := by
        simp only [validHeaderSourceTarjanWhileStep,work]
      have same : state=next := congrArg Prod.snd (Option.some.inj (actual.symm.trans step))
      exact same ▸ low
  | cons v parents =>
      by_cases exhausted : state.rem v=0
      · obtain ⟨result,finish,invariant⟩ := valid_header_source_tarjan_finish_ENTIRE_low_invariant state v parents valid low work exhausted
        have actualFinish : validHeaderSourceTarjanFinishFrom state v parents=some result := by
          simpa only [validHeaderSourceTarjanFinishStep,work,ite_eq_left exhausted] using finish
        have actual : validHeaderSourceTarjanWhileStep mask state=some (true,result) := by
          simp only [validHeaderSourceTarjanWhileStep,work,ite_eq_left exhausted,actualFinish,Option.map_some]
        have same : result=next := congrArg Prod.snd (Option.some.inj (actual.symm.trans step))
        exact same ▸ invariant
      · simp only [validHeaderSourceTarjanWhileStep,work,ite_eq_right exhausted] at step
        split at step
        · rename_i inside
          let w : Fin n := ⟨validHeaderSourceNeighborIndex (state.rem v),inside⟩
          let consumed := validHeaderSourceTarjanConsume state v
          have control := valid_header_source_tarjan_consume_ENTIRE_native_invariants state v valid exhausted
          have invariant := valid_header_source_tarjan_low_ENTIRE_consume state v low
          change (if consumed.index w=0 then some (true,validHeaderSourceTarjanDiscover mask consumed w)
            else some (true,validHeaderSourceTarjanBackEdge consumed v w))=some (running,next) at step
          by_cases unseen : consumed.index w=0
          · rw [ite_eq_left unseen] at step
            have same : validHeaderSourceTarjanDiscover mask consumed w=next := congrArg Prod.snd (Option.some.inj step)
            exact same ▸ valid_header_source_tarjan_low_ENTIRE_discovery mask consumed w control invariant unseen
          · rw [ite_eq_right unseen] at step
            have same : validHeaderSourceTarjanBackEdge consumed v w=next := congrArg Prod.snd (Option.some.inj step)
            exact same ▸ valid_header_source_tarjan_low_ENTIRE_back_edge consumed v w parents control invariant work
        · cases step

theorem valid_header_source_tarjan_reachable_ENTIRE_low_invariant {mask n : Nat}
    {roots : List (Fin n)} {state : ValidHeaderSourceTarjanState n}
    (trace : ValidHeaderSourceTarjanReachable mask n roots state) : ValidHeaderSourceTarjanLowInvariant state := by
  induction trace with
  | initial => exact valid_header_source_tarjan_low_ENTIRE_initial n
  | root v roots state prior idle ih =>
      rw [validHeaderSourceTarjanRootStep]
      split
      · rename_i unseen
        exact valid_header_source_tarjan_low_ENTIRE_discovery mask state v
          (valid_header_source_tarjan_reachable_ENTIRE_native_invariants prior) ih unseen
      · exact ih
  | body roots state next prior step ih =>
      exact valid_header_source_tarjan_while_ENTIRE_low_invariant mask state next true
        (valid_header_source_tarjan_reachable_ENTIRE_native_invariants prior) ih step

theorem valid_header_source_tarjan_reachable_ENTIRE_idle_active_empty {mask n : Nat}
    {roots : List (Fin n)} {state : ValidHeaderSourceTarjanState n}
    (trace : ValidHeaderSourceTarjanReachable mask n roots state) (idle : state.work=[]) :
    state.stk=[] ∧ ∀ w, state.onstk w=false := by
  have low := valid_header_source_tarjan_reachable_ENTIRE_low_invariant trace
  have control := valid_header_source_tarjan_reachable_ENTIRE_native_invariants trace
  have empty : state.stk=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w active
    obtain ⟨a,member,_⟩ := low.ancestor w active
    rw [idle] at member
    cases member
  refine ⟨empty,?_⟩
  intro w
  apply Bool.eq_false_iff.mpr
  intro bit
  have active := (control.active_exact w).mp bit
  rw [empty] at active
  cases active

theorem valid_header_source_tarjan_query_ENTIRE_native_active_exhaustion (mask n : Nat) :
    ∃ final, validHeaderSourceTarjanMaskQuery mask n=some final.out ∧
      ValidHeaderSourceTarjanTerminatingTrace mask n (finListing n).elements (validHeaderSourceTarjanInitial n) final ∧
      final.work=[] ∧ final.stk=[] ∧ ∀ w, final.onstk w=false := by
  obtain ⟨final,run,execution,reached,idle,_⟩ := valid_header_source_tarjan_query_ENTIRE_native_terminating_trace mask n
  obtain ⟨empty,flags⟩ := valid_header_source_tarjan_reachable_ENTIRE_idle_active_empty reached idle
  exact ⟨final,run,execution,idle,empty,flags⟩

structure ValidHeaderSourceTarjanPopulationInvariant {n : Nat} (state : ValidHeaderSourceTarjanState n) : Prop where
  coverage : ∀ v, state.index v≠0 ↔ v∈state.stk ∨ ∃ comp∈state.out, comp.testBit v.val=true
  active_separate : ∀ v, v∈state.stk → ∀ comp, comp∈state.out → comp.testBit v.val=false
  outputs_disjoint : state.out.Pairwise (fun a b => ∀ v : Fin n, a.testBit v.val=true → b.testBit v.val=false)
  output_bounds : ∀ comp, comp∈state.out → comp≠0 ∧ comp<2^n

theorem valid_header_source_tarjan_population_ENTIRE_initial (n : Nat) :
    ValidHeaderSourceTarjanPopulationInvariant (validHeaderSourceTarjanInitial n) := by
  constructor <;> simp [validHeaderSourceTarjanInitial]

theorem valid_header_source_tarjan_population_ENTIRE_discovery {n : Nat}
    (mask : Nat) (state : ValidHeaderSourceTarjanState n) (v : Fin n)
    (valid : ValidHeaderSourceTarjanStackInvariant state) (pop : ValidHeaderSourceTarjanPopulationInvariant state)
    (unseen : state.index v=0) :
    ValidHeaderSourceTarjanPopulationInvariant (validHeaderSourceTarjanDiscover mask state v) := by
  constructor
  · intro w
    by_cases same : w=v
    · subst w
      simp [validHeaderSourceTarjanDiscover,validHeaderSourceTarjanSet,Nat.ne_of_gt valid.counter_positive]
    · simpa only [validHeaderSourceTarjanDiscover,validHeaderSourceTarjanSet,ite_eq_right same,
        List.mem_cons,same,ite_false,false_or] using pop.coverage w
  · intro w member comp old
    change w∈v::state.stk at member
    rcases List.mem_cons.mp member with same | member
    · subst w
      apply Bool.eq_false_iff.mpr
      intro bit
      exact ((pop.coverage v).mpr (Or.inr ⟨comp,old,bit⟩)) unseen
    · exact pop.active_separate w member comp old
  · exact pop.outputs_disjoint
  · exact pop.output_bounds

theorem valid_header_source_tarjan_population_ENTIRE_consume {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (v : Fin n) (pop : ValidHeaderSourceTarjanPopulationInvariant state) :
    ValidHeaderSourceTarjanPopulationInvariant (validHeaderSourceTarjanConsume state v) :=
  ⟨pop.coverage,pop.active_separate,pop.outputs_disjoint,pop.output_bounds⟩

theorem valid_header_source_tarjan_population_ENTIRE_back_edge {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (v w : Fin n) (pop : ValidHeaderSourceTarjanPopulationInvariant state) :
    ValidHeaderSourceTarjanPopulationInvariant (validHeaderSourceTarjanBackEdge state v w) := by
  rw [validHeaderSourceTarjanBackEdge]
  split
  · exact ⟨pop.coverage,pop.active_separate,pop.outputs_disjoint,pop.output_bounds⟩
  · exact pop

theorem valid_header_source_tarjan_finish_ENTIRE_population_invariant {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (v : Fin n) (parents : List (Fin n))
    (valid : ValidHeaderSourceTarjanStackInvariant state) (pop : ValidHeaderSourceTarjanPopulationInvariant state)
    (work : state.work=v::parents) (exhausted : state.rem v=0) :
    ∃ next, validHeaderSourceTarjanFinishStep state=some next ∧ ValidHeaderSourceTarjanPopulationInvariant next := by
  obtain ⟨next,run,_,indexSame,_,_,_,_,effect⟩ :=
    valid_header_source_tarjan_finish_ENTIRE_native_state_and_physical_output state v parents valid work exhausted
  refine ⟨next,run,?_⟩
  rcases effect with ⟨_,stackSame,_,outSame⟩ | ⟨_,before,comp,split,outAppend,flags,bits,width,nonzero,unique⟩
  · constructor
    · intro w; simpa only [indexSame,stackSame,outSame] using pop.coverage w
    · intro w member c output
      rw [stackSame] at member
      rw [outSame] at output
      exact pop.active_separate w member c output
    · rw [outSame]; exact pop.outputs_disjoint
    · rw [outSame]; exact pop.output_bounds
  · have split' : state.stk=(before++[v])++next.stk := by
      simpa only [List.append_assoc,List.singleton_append] using split
    obtain ⟨_,_,disjoint,_⟩ := valid_header_source_tarjan_ordered_pop_ENTIRE_surviving_ancestors
      state.index state.stk before v next.stk valid.stack_order split
    have mask : ∀ w : Fin n, comp.testBit w.val=true ↔ w∈before++[v] := by
      intro w
      rw [bits]
      constructor
      · rintro ⟨x,member,same⟩
        have equal : x=w := Fin.ext same
        exact equal ▸ member
      · intro member; exact ⟨w,member,rfl⟩
    have oldMember : ∀ w, w∈before++[v] → w∈state.stk :=
      fun w member => split' ▸ List.mem_append_left _ member
    have restMember : ∀ w, w∈next.stk → w∈state.stk :=
      fun w member => split' ▸ List.mem_append_right _ member
    constructor
    · intro w
      rw [indexSame,pop.coverage]
      constructor
      · rintro (active | ⟨c,output,bit⟩)
        · rw [split',List.mem_append] at active
          rcases active with popped | remaining
          · right
            exact ⟨comp,outAppend ▸ List.mem_append_right _ (List.mem_singleton.mpr rfl),(mask w).mpr popped⟩
          · exact Or.inl remaining
        · right
          exact ⟨c,outAppend ▸ List.mem_append_left _ output,bit⟩
      · rintro (remaining | ⟨c,output,bit⟩)
        · exact Or.inl (restMember w remaining)
        · rw [outAppend,List.mem_append] at output
          rcases output with old | last
          · exact Or.inr ⟨c,old,bit⟩
          · have same := List.mem_singleton.mp last
            subst c
            exact Or.inl (oldMember w ((mask w).mp bit))
    · intro w remaining c output
      rw [outAppend,List.mem_append] at output
      rcases output with old | last
      · exact pop.active_separate w (restMember w remaining) c old
      · have same := List.mem_singleton.mp last
        subst c
        apply Bool.eq_false_iff.mpr
        intro chosen
        exact disjoint w remaining ((mask w).mp chosen)
    · rw [outAppend,List.pairwise_append]
      refine ⟨pop.outputs_disjoint,by simp,?_⟩
      intro c old d last w chosen
      have same := List.mem_singleton.mp last
      subst d
      apply Bool.eq_false_iff.mpr
      intro bit
      have absent := pop.active_separate w (oldMember w ((mask w).mp bit)) c old
      rw [absent] at chosen
      exact Bool.false_ne_true chosen
    · intro c output
      rw [outAppend,List.mem_append] at output
      rcases output with old | last
      · exact pop.output_bounds c old
      · have same := List.mem_singleton.mp last
        subst c
        exact ⟨nonzero,width⟩

theorem valid_header_source_tarjan_while_ENTIRE_population_invariant {n : Nat}
    (mask : Nat) (state next : ValidHeaderSourceTarjanState n) (running : Bool)
    (valid : ValidHeaderSourceTarjanStackInvariant state) (pop : ValidHeaderSourceTarjanPopulationInvariant state)
    (step : validHeaderSourceTarjanWhileStep mask state=some (running,next)) :
    ValidHeaderSourceTarjanPopulationInvariant next := by
  cases work : state.work with
  | nil =>
      have actual : validHeaderSourceTarjanWhileStep mask state=some (false,state) := by
        simp only [validHeaderSourceTarjanWhileStep,work]
      have same : state=next := congrArg Prod.snd (Option.some.inj (actual.symm.trans step))
      exact same ▸ pop
  | cons v parents =>
      by_cases exhausted : state.rem v=0
      · obtain ⟨result,finish,invariant⟩ := valid_header_source_tarjan_finish_ENTIRE_population_invariant state v parents valid pop work exhausted
        have actualFinish : validHeaderSourceTarjanFinishFrom state v parents=some result := by
          simpa only [validHeaderSourceTarjanFinishStep,work,ite_eq_left exhausted] using finish
        have actual : validHeaderSourceTarjanWhileStep mask state=some (true,result) := by
          simp only [validHeaderSourceTarjanWhileStep,work,ite_eq_left exhausted,actualFinish,Option.map_some]
        have same : result=next := congrArg Prod.snd (Option.some.inj (actual.symm.trans step))
        exact same ▸ invariant
      · simp only [validHeaderSourceTarjanWhileStep,work,ite_eq_right exhausted] at step
        split at step
        · rename_i inside
          let w : Fin n := ⟨validHeaderSourceNeighborIndex (state.rem v),inside⟩
          let consumed := validHeaderSourceTarjanConsume state v
          have control := valid_header_source_tarjan_consume_ENTIRE_native_invariants state v valid exhausted
          have invariant := valid_header_source_tarjan_population_ENTIRE_consume state v pop
          change (if consumed.index w=0 then some (true,validHeaderSourceTarjanDiscover mask consumed w)
            else some (true,validHeaderSourceTarjanBackEdge consumed v w))=some (running,next) at step
          by_cases unseen : consumed.index w=0
          · rw [ite_eq_left unseen] at step
            have same : validHeaderSourceTarjanDiscover mask consumed w=next := congrArg Prod.snd (Option.some.inj step)
            exact same ▸ valid_header_source_tarjan_population_ENTIRE_discovery mask consumed w control invariant unseen
          · rw [ite_eq_right unseen] at step
            have same : validHeaderSourceTarjanBackEdge consumed v w=next := congrArg Prod.snd (Option.some.inj step)
            exact same ▸ valid_header_source_tarjan_population_ENTIRE_back_edge consumed v w invariant
        · cases step

theorem valid_header_source_tarjan_reachable_ENTIRE_population_invariant {mask n : Nat}
    {roots : List (Fin n)} {state : ValidHeaderSourceTarjanState n}
    (trace : ValidHeaderSourceTarjanReachable mask n roots state) : ValidHeaderSourceTarjanPopulationInvariant state := by
  induction trace with
  | initial => exact valid_header_source_tarjan_population_ENTIRE_initial n
  | root v roots state prior idle ih =>
      rw [validHeaderSourceTarjanRootStep]
      split
      · rename_i unseen
        exact valid_header_source_tarjan_population_ENTIRE_discovery mask state v
          (valid_header_source_tarjan_reachable_ENTIRE_native_invariants prior) ih unseen
      · exact ih
  | body roots state next prior step ih =>
      exact valid_header_source_tarjan_while_ENTIRE_population_invariant mask state next true
        (valid_header_source_tarjan_reachable_ENTIRE_native_invariants prior) ih step


theorem valid_header_source_tarjan_discovery_ENTIRE_existing_indices {n : Nat}
    (mask : Nat) (state : ValidHeaderSourceTarjanState n) (v : Fin n) (unseen : state.index v=0) :
    ∀ w, state.index w≠0 → (validHeaderSourceTarjanDiscover mask state v).index w=state.index w := by
  intro w positive
  have different : w≠v := by intro same; subst w; exact positive unseen
  simp only [validHeaderSourceTarjanDiscover,validHeaderSourceTarjanSet,ite_eq_right different]

theorem valid_header_source_tarjan_back_edge_ENTIRE_existing_indices {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (v w : Fin n) :
    (validHeaderSourceTarjanBackEdge state v w).index=state.index := by
  rw [validHeaderSourceTarjanBackEdge]
  split <;> rfl

theorem valid_header_source_tarjan_while_ENTIRE_existing_indices {n : Nat}
    (mask : Nat) (state next : ValidHeaderSourceTarjanState n) (running : Bool)
    (valid : ValidHeaderSourceTarjanStackInvariant state)
    (step : validHeaderSourceTarjanWhileStep mask state=some (running,next)) :
    ∀ w, state.index w≠0 → next.index w=state.index w := by
  cases work : state.work with
  | nil =>
      have actual : validHeaderSourceTarjanWhileStep mask state=some (false,state) := by
        simp only [validHeaderSourceTarjanWhileStep,work]
      have same : state=next := congrArg Prod.snd (Option.some.inj (actual.symm.trans step))
      rw [←same]
      intro w positive; rfl
  | cons v parents =>
      by_cases exhausted : state.rem v=0
      · obtain ⟨result,finish,_,indexSame,_⟩ :=
          valid_header_source_tarjan_finish_ENTIRE_native_state_and_physical_output state v parents valid work exhausted
        have actualFinish : validHeaderSourceTarjanFinishFrom state v parents=some result := by
          simpa only [validHeaderSourceTarjanFinishStep,work,ite_eq_left exhausted] using finish
        have actual : validHeaderSourceTarjanWhileStep mask state=some (true,result) := by
          simp only [validHeaderSourceTarjanWhileStep,work,ite_eq_left exhausted,actualFinish,Option.map_some]
        have same : result=next := congrArg Prod.snd (Option.some.inj (actual.symm.trans step))
        rw [←same,indexSame]
        intro w positive; rfl
      · simp only [validHeaderSourceTarjanWhileStep,work,ite_eq_right exhausted] at step
        split at step
        · rename_i inside
          let v' : Fin n := ⟨validHeaderSourceNeighborIndex (state.rem v),inside⟩
          let consumed := validHeaderSourceTarjanConsume state v
          change (if consumed.index v'=0 then some (true,validHeaderSourceTarjanDiscover mask consumed v')
            else some (true,validHeaderSourceTarjanBackEdge consumed v v'))=some (running,next) at step
          by_cases unseen : consumed.index v'=0
          · rw [ite_eq_left unseen] at step
            have same : validHeaderSourceTarjanDiscover mask consumed v'=next := congrArg Prod.snd (Option.some.inj step)
            rw [←same]
            exact valid_header_source_tarjan_discovery_ENTIRE_existing_indices mask consumed v' unseen
          · rw [ite_eq_right unseen] at step
            have same : validHeaderSourceTarjanBackEdge consumed v v'=next := congrArg Prod.snd (Option.some.inj step)
            rw [←same,valid_header_source_tarjan_back_edge_ENTIRE_existing_indices]
            intro w positive; rfl
        · cases step

theorem valid_header_source_tarjan_reachable_ENTIRE_processed_roots_discovered {mask n : Nat}
    {roots : List (Fin n)} {state : ValidHeaderSourceTarjanState n}
    (trace : ValidHeaderSourceTarjanReachable mask n roots state) :
    ∀ w, w∉roots → state.index w≠0 := by
  induction trace with
  | initial =>
      intro w outside
      exact False.elim (outside ((finListing n).complete w))
  | root v roots state prior idle ih =>
      intro w outside
      have valid := valid_header_source_tarjan_reachable_ENTIRE_native_invariants prior
      rw [validHeaderSourceTarjanRootStep]
      split
      · rename_i unseen
        by_cases same : w=v
        · subst w
          simpa only [validHeaderSourceTarjanDiscover,validHeaderSourceTarjanSet,ite_true] using
            Nat.ne_of_gt valid.counter_positive
        · have positive := ih w (by simp only [List.mem_cons,not_or];exact ⟨same,outside⟩)
          rw [valid_header_source_tarjan_discovery_ENTIRE_existing_indices mask state v unseen w positive]
          exact positive
      · rename_i seen
        by_cases same : w=v
        · subst w; exact seen
        · exact ih w (by simp only [List.mem_cons,not_or];exact ⟨same,outside⟩)
  | body roots state next prior step ih =>
      intro w outside
      have positive := ih w outside
      rw [valid_header_source_tarjan_while_ENTIRE_existing_indices mask state next true
        (valid_header_source_tarjan_reachable_ENTIRE_native_invariants prior) step w positive]
      exact positive

theorem valid_header_source_tarjan_mask_ENTIRE_nonempty_physical_support {n comp : Nat}
    (nonzero : comp≠0) (width : comp<2^n) : ∃ v : Fin n, comp.testBit v.val=true := by
  obtain ⟨i,chosen⟩ := Nat.exists_testBit_of_ne_zero nonzero
  have bound : i<n := by
    by_cases inside : i<n
    · exact inside
    · have powers := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_gt inside)
      have present := Nat.ge_two_pow_of_testBit chosen
      omega
  exact ⟨⟨i,bound⟩,chosen⟩

theorem valid_header_source_tarjan_population_ENTIRE_no_repeated_output {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (pop : ValidHeaderSourceTarjanPopulationInvariant state) : state.out.Nodup := by
  have complete : ∀ output : List Nat,
      output.Pairwise (fun a b => ∀ v : Fin n, a.testBit v.val=true → b.testBit v.val=false) →
      (∀ c, c∈output → c≠0 ∧ c<2^n) → output.Nodup := by
    intro output
    induction output with
    | nil => intro disjoint bounds; exact List.nodup_nil
    | cons c rest ih =>
        intro disjoint bounds
        rw [List.nodup_cons]
        constructor
        · intro repeated
          obtain ⟨nonzero,width⟩ := bounds c (List.mem_cons_self ..)
          obtain ⟨v,chosen⟩ := valid_header_source_tarjan_mask_ENTIRE_nonempty_physical_support nonzero width
          have absent := (List.pairwise_cons.mp disjoint).1 c repeated v chosen
          rw [absent] at chosen
          exact Bool.false_ne_true chosen
        · exact ih (List.pairwise_cons.mp disjoint).2 (fun d member => bounds d (List.mem_cons_of_mem c member))
  exact complete state.out pop.outputs_disjoint pop.output_bounds

/-- The ACTUAL complete query emits a disjoint nonempty bounded physical
partition of EVERY original vertex, with no hidden active remainder or
unvisited root. True SCC equivalence is a separate graph theorem. -/
theorem valid_header_source_tarjan_query_ENTIRE_original_vertex_partition (mask n : Nat) :
    ∃ output, validHeaderSourceTarjanMaskQuery mask n=some output ∧ output.Nodup ∧
      (∀ comp, comp∈output → comp≠0 ∧ comp<2^n) ∧
      output.Pairwise (fun a b => ∀ v : Fin n, a.testBit v.val=true → b.testBit v.val=false) ∧
      (∀ v : Fin n, ∃ comp∈output,comp.testBit v.val=true) ∧
      ∃ final, output=final.out ∧
        ValidHeaderSourceTarjanTerminatingTrace mask n (finListing n).elements (validHeaderSourceTarjanInitial n) final ∧
        final.work=[] ∧ final.stk=[] ∧ (∀ v, final.index v≠0) ∧ (∀ v, final.onstk v=false) := by
  obtain ⟨final,run,execution,reached,idle,_⟩ := valid_header_source_tarjan_query_ENTIRE_native_terminating_trace mask n
  obtain ⟨empty,flags⟩ := valid_header_source_tarjan_reachable_ENTIRE_idle_active_empty reached idle
  have pop := valid_header_source_tarjan_reachable_ENTIRE_population_invariant reached
  have visited : ∀ v, final.index v≠0 := by
    intro v
    exact valid_header_source_tarjan_reachable_ENTIRE_processed_roots_discovered reached v (by simp)
  refine ⟨final.out,run,valid_header_source_tarjan_population_ENTIRE_no_repeated_output final pop,
    pop.output_bounds,pop.outputs_disjoint,?_,final,rfl,execution,idle,empty,visited,flags⟩
  intro v
  have covered := (pop.coverage v).mp (visited v)
  simpa [empty] using covered

theorem valid_header_source_tarjan_query_ENTIRE_BOTH_original_graph_vertex_partition (n : Nat) (loops : Bool)
    (graph : ValidHeaderSourceModeGraphs n loops) :
    let mask := validHeaderSourceModeGraphMask n loops graph
    ∃ output, validHeaderSourceTarjanMaskQuery mask n=some output ∧ output.Nodup ∧
      (∀ comp, comp∈output → comp≠0 ∧ comp<2^n) ∧
      output.Pairwise (fun a b => ∀ v : Fin n, a.testBit v.val=true → b.testBit v.val=false) ∧
      (∀ v : Fin n, ∃ comp∈output,comp.testBit v.val=true) ∧
      (∀ a b : Fin n, ((validHeaderSourceRows mask n).getD a.val 0).testBit b.val=
        validHeaderSourceModeGraphMatrix n loops graph a b) ∧
      ∃ final, output=final.out ∧
        ValidHeaderSourceTarjanTerminatingTrace mask n (finListing n).elements (validHeaderSourceTarjanInitial n) final ∧
        final.work=[] ∧ final.stk=[] ∧ (∀ v, final.index v≠0) ∧ (∀ v, final.onstk v=false) := by
  dsimp only
  obtain ⟨output,run,unique,bounds,disjoint,cover,final⟩ :=
    valid_header_source_tarjan_query_ENTIRE_original_vertex_partition (validHeaderSourceModeGraphMask n loops graph) n
  exact ⟨output,run,unique,bounds,disjoint,cover,
    valid_header_source_mode_graph_mask_ENTIRE_original_rows n loops graph,final⟩

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal

def validHeaderSourceTarjanEdges (mask n : Nat) (a b : Fin n) : Prop :=
  validHeaderSourceMaskMatrix n mask a b=true

structure ValidHeaderSourceTarjanGraphInvariant (mask : Nat) {n : Nat} (state : ValidHeaderSourceTarjanState n) : Prop where
  work_reach : ∀ a, a∈state.work → ∀ b, b∈state.stk → state.index a≤state.index b →
    Reach (validHeaderSourceTarjanEdges mask n) a b
  low_path : ∀ a, a∈state.work → ∃ w, w∈state.stk ∧ state.low a=state.index w ∧ state.index w≤state.index a ∧
    Reach (validHeaderSourceTarjanEdges mask n) a w
  settled_path : ∀ b, b∈state.stk → b∉state.work → ∃ a, a∈state.work ∧ state.index a<state.index b ∧
    Reach (validHeaderSourceTarjanEdges mask n) b a
  output_paths : ∀ comp, comp∈state.out → ∀ a b : Fin n, comp.testBit a.val=true → comp.testBit b.val=true →
    Reach (validHeaderSourceTarjanEdges mask n) a b
  rem_edges : ∀ a b : Fin n, (state.rem a).testBit b.val=true → a≠b ∧ validHeaderSourceTarjanEdges mask n a b

theorem valid_header_source_tarjan_graph_ENTIRE_initial (mask n : Nat) :
    ValidHeaderSourceTarjanGraphInvariant mask (validHeaderSourceTarjanInitial n) := by
  constructor <;> simp [validHeaderSourceTarjanInitial]

theorem valid_header_source_tarjan_graph_ENTIRE_reset_row (mask n : Nat) (a b : Fin n)
    (chosen : (validHeaderSourceSCCRemRow mask n a.val).testBit b.val=true) :
    a≠b ∧ validHeaderSourceTarjanEdges mask n a b := by
  rw [valid_header_source_scc_rem_ENTIRE_literal_bits,Bool.and_eq_true,decide_eq_true_eq] at chosen
  refine ⟨?_,chosen.1⟩
  intro same
  exact chosen.2 (congrArg Fin.val same.symm)

theorem valid_header_source_tarjan_graph_ENTIRE_discovery {n : Nat}
    (mask : Nat) (state : ValidHeaderSourceTarjanState n) (v : Fin n)
    (valid : ValidHeaderSourceTarjanStackInvariant state) (graph : ValidHeaderSourceTarjanGraphInvariant mask state)
    (unseen : state.index v=0)
    (link : ∀ a, a∈state.work → Reach (validHeaderSourceTarjanEdges mask n) a v) :
    ValidHeaderSourceTarjanGraphInvariant mask (validHeaderSourceTarjanDiscover mask state v) := by
  let next := validHeaderSourceTarjanDiscover mask state v
  have absent : ∀ w, w∈state.stk → w≠v := by
    intro w member same; subst w
    exact valid.stack_discovered v member unseen
  have indexOld : ∀ w, w≠v → next.index w=state.index w := by
    intro w different
    simp only [next,validHeaderSourceTarjanDiscover,validHeaderSourceTarjanSet,ite_eq_right different]
  have lowOld : ∀ w, w≠v → next.low w=state.low w := by
    intro w different
    simp only [next,validHeaderSourceTarjanDiscover,validHeaderSourceTarjanSet,ite_eq_right different]
  have indexNew : next.index v=state.counter := by simp [next,validHeaderSourceTarjanDiscover,validHeaderSourceTarjanSet]
  change ValidHeaderSourceTarjanGraphInvariant mask next
  constructor
  · intro a member b active bound
    change a∈v::state.work at member
    change b∈v::state.stk at active
    rcases List.mem_cons.mp member with same | old
    · subst a
      rcases List.mem_cons.mp active with same | active
      · subst b; exact .refl
      · rw [indexNew,indexOld b (absent b active)] at bound
        have lower := valid.index_bound b
        omega
    · rcases List.mem_cons.mp active with same | active
      · subst b; exact link a old
      · rw [indexOld a (absent a (valid.work_mem a old)),indexOld b (absent b active)] at bound
        exact graph.work_reach a old b active bound
  · intro a member
    change a∈v::state.work at member
    rcases List.mem_cons.mp member with same | old
    · subst a
      refine ⟨v,List.mem_cons_self ..,?_,Nat.le_refl _,.refl⟩
      simp [next,validHeaderSourceTarjanDiscover,validHeaderSourceTarjanSet]
    · obtain ⟨w,active,eq,bound,path⟩ := graph.low_path a old
      have different := absent a (valid.work_mem a old)
      refine ⟨w,List.mem_cons_of_mem v active,?_,?_,path⟩
      · rw [lowOld a different,indexOld w (absent w active)]; exact eq
      · rw [indexOld a different,indexOld w (absent w active)]; exact bound
  · intro b active notWork
    change b∈v::state.stk at active
    change b∉v::state.work at notWork
    have different : b≠v := fun same => notWork (List.mem_cons.mpr (Or.inl same))
    have oldActive := (List.mem_cons.mp active).resolve_left different
    have oldNotWork : b∉state.work := fun member => notWork (List.mem_cons_of_mem v member)
    obtain ⟨a,work,bound,path⟩ := graph.settled_path b oldActive oldNotWork
    refine ⟨a,List.mem_cons_of_mem v work,?_,path⟩
    rw [indexOld a (absent a (valid.work_mem a work)),indexOld b different]
    exact bound
  · exact graph.output_paths
  · intro a b bit
    change (if a=v then validHeaderSourceSCCRemRow mask n v.val else state.rem a).testBit b.val=true at bit
    by_cases same : a=v
    · subst a
      rw [ite_eq_left rfl] at bit
      exact valid_header_source_tarjan_graph_ENTIRE_reset_row mask n v b bit
    · rw [ite_eq_right same] at bit
      exact graph.rem_edges a b bit

theorem valid_header_source_tarjan_graph_ENTIRE_consume {n : Nat}
    (mask : Nat) (state : ValidHeaderSourceTarjanState n) (v : Fin n)
    (graph : ValidHeaderSourceTarjanGraphInvariant mask state) (positive : state.rem v≠0) :
    ValidHeaderSourceTarjanGraphInvariant mask (validHeaderSourceTarjanConsume state v) := by
  refine ⟨graph.work_reach,graph.low_path,graph.settled_path,graph.output_paths,?_⟩
  intro a b bit
  change (if a=v then validHeaderSourceNeighborNext (state.rem v) else state.rem a).testBit b.val=true at bit
  by_cases same : a=v
  · subst a
    rw [ite_eq_left rfl] at bit
    have clear := (valid_header_source_neighbor_ENTIRE_actual_pop (state.rem v) positive).2.2.2.1
    rw [←valid_header_source_neighbor_ENTIRE_actual_subtraction _ positive] at clear
    have conjunction : (state.rem v).testBit b.val=true ∧ decide (b.val≠validHeaderSourceNeighborIndex (state.rem v))=true := by
      simpa only [clear,Bool.and_eq_true] using bit
    exact graph.rem_edges v b conjunction.1
  · rw [ite_eq_right same] at bit
    exact graph.rem_edges a b bit

theorem valid_header_source_tarjan_graph_ENTIRE_back_edge {n : Nat}
    (mask : Nat) (state : ValidHeaderSourceTarjanState n) (v w : Fin n) (parents : List (Fin n))
    (valid : ValidHeaderSourceTarjanStackInvariant state) (graph : ValidHeaderSourceTarjanGraphInvariant mask state)
    (work : state.work=v::parents) (edge : validHeaderSourceTarjanEdges mask n v w) :
    ValidHeaderSourceTarjanGraphInvariant mask (validHeaderSourceTarjanBackEdge state v w) := by
  rw [validHeaderSourceTarjanBackEdge]
  split
  · rename_i update
    have conjunction : state.onstk w=true ∧ decide (state.index w<state.low v)=true := by
      simpa only [Bool.and_eq_true] using update
    obtain ⟨active,less⟩ := conjunction
    have smaller := of_decide_eq_true less
    obtain ⟨old,oldMember,oldLow,oldBound,_⟩ := graph.low_path v (work ▸ List.mem_cons_self ..)
    refine ⟨graph.work_reach,?_,graph.settled_path,graph.output_paths,graph.rem_edges⟩
    intro a member
    by_cases same : a=v
    · subst a
      refine ⟨w,(valid.active_exact w).mp active,?_,?_,reach_edge edge⟩
      · simp [validHeaderSourceTarjanSet]
      · change state.index w≤state.index v; omega
    · obtain ⟨b,member,eq,bound,path⟩ := graph.low_path a member
      refine ⟨b,member,?_,bound,path⟩
      simp only [validHeaderSourceTarjanSet,ite_eq_right same]
      exact eq
  · exact graph

theorem valid_header_source_tarjan_after_work_pop_ENTIRE_original_low_paths {n : Nat}
    (mask : Nat) (state : ValidHeaderSourceTarjanState n) (v : Fin n) (parents : List (Fin n))
    (valid : ValidHeaderSourceTarjanStackInvariant state) (graph : ValidHeaderSourceTarjanGraphInvariant mask state)
    (work : state.work=v::parents) :
    ∀ a, a∈parents → ∃ w, w∈state.stk ∧
      (validHeaderSourceTarjanAfterWorkPop state v parents).low a=state.index w ∧ state.index w≤state.index a ∧
      Reach (validHeaderSourceTarjanEdges mask n) a w := by
  intro a member
  obtain ⟨old,oldMember,oldEq,oldBound,oldPath⟩ := graph.low_path a (work ▸ List.mem_cons_of_mem v member)
  cases parents with
  | nil => cases member
  | cons parent rest =>
      have parentMember : parent∈state.work := work ▸ List.mem_cons_of_mem v (List.mem_cons_self ..)
      have vMember : v∈state.work := work ▸ List.mem_cons_self ..
      obtain ⟨p,pActive,parentEq,parentBound,_⟩ := graph.low_path parent parentMember
      obtain ⟨child,childActive,childEq,childBound,childPath⟩ := graph.low_path v vMember
      have order := valid.work_order
      rw [work] at order
      have older := (List.pairwise_cons.mp order).1 parent (List.mem_cons_self ..)
      have parentChild := graph.work_reach parent parentMember v (valid.work_mem v vMember) (Nat.le_of_lt older)
      by_cases update : state.low v<state.low parent
      · by_cases same : a=parent
        · subst a
          refine ⟨child,childActive,?_,?_,reach_trans parentChild childPath⟩
          · simp only [validHeaderSourceTarjanAfterWorkPop,ite_eq_left update,validHeaderSourceTarjanSet,ite_true]
            exact childEq
          · omega
        · refine ⟨old,oldMember,?_,oldBound,oldPath⟩
          simp only [validHeaderSourceTarjanAfterWorkPop,ite_eq_left update,validHeaderSourceTarjanSet,ite_eq_right same]
          exact oldEq
      · refine ⟨old,oldMember,?_,oldBound,oldPath⟩
        simp only [validHeaderSourceTarjanAfterWorkPop,ite_eq_right update]
        exact oldEq

theorem valid_header_source_tarjan_pop_prefix_ENTIRE_original_graph_paths {n : Nat}
    (mask : Nat) (state : ValidHeaderSourceTarjanState n) (v : Fin n) (parents before rest : List (Fin n))
    (valid : ValidHeaderSourceTarjanStackInvariant state) (graph : ValidHeaderSourceTarjanGraphInvariant mask state)
    (work : state.work=v::parents) (split : state.stk=before++v::rest) :
    ∀ a, a∈before++[v] → ∀ b, b∈before++[v] → Reach (validHeaderSourceTarjanEdges mask n) a b := by
  obtain ⟨_,bounds,_,_⟩ := valid_header_source_tarjan_ordered_pop_ENTIRE_surviving_ancestors
    state.index state.stk before v rest valid.stack_order split
  have split' : state.stk=(before++[v])++rest := by
    simpa only [List.append_assoc,List.singleton_append] using split
  have original : ∀ b, b∈before++[v] → b∈state.stk := fun b member => split' ▸ List.mem_append_left _ member
  have top : v∈state.work := work ▸ List.mem_cons_self ..
  have order := valid.work_order
  rw [work] at order
  have toRoot : ∀ b, b∈before++[v] → Reach (validHeaderSourceTarjanEdges mask n) b v := by
    intro b member
    by_cases same : b=v
    · subst b; exact .refl
    · have notWork : b∉state.work := by
        intro active
        rw [work,List.mem_cons] at active
        rcases active with equal | parent
        · exact same equal
        · have older := (List.pairwise_cons.mp order).1 b parent
          have later := bounds b member
          omega
      obtain ⟨a,ancestor,earlier,path⟩ := graph.settled_path b (original b member) notWork
      have ancestorBound : state.index a≤state.index v := by
        rw [work,List.mem_cons] at ancestor
        rcases ancestor with equal | parent
        · subst a; exact Nat.le_refl _
        · exact Nat.le_of_lt ((List.pairwise_cons.mp order).1 a parent)
      exact reach_trans path (graph.work_reach a ancestor v (valid.work_mem v top) ancestorBound)
  intro a aMember b bMember
  exact reach_trans (toRoot a aMember) (graph.work_reach v top b (original b bMember) (bounds b bMember))

theorem valid_header_source_tarjan_finish_ENTIRE_original_graph_invariant {n : Nat}
    (mask : Nat) (state : ValidHeaderSourceTarjanState n) (v : Fin n) (parents : List (Fin n))
    (valid : ValidHeaderSourceTarjanStackInvariant state) (graph : ValidHeaderSourceTarjanGraphInvariant mask state)
    (work : state.work=v::parents) (exhausted : state.rem v=0) :
    ∃ next, validHeaderSourceTarjanFinishStep state=some next ∧ ValidHeaderSourceTarjanGraphInvariant mask next := by
  obtain ⟨next,run,_,indexSame,_,remSame,workSame,lowSame,effect⟩ :=
    valid_header_source_tarjan_finish_ENTIRE_native_state_and_physical_output state v parents valid work exhausted
  have witnesses := valid_header_source_tarjan_after_work_pop_ENTIRE_original_low_paths mask state v parents valid graph work
  have top : v∈state.work := work ▸ List.mem_cons_self ..
  have order := valid.work_order
  rw [work] at order
  refine ⟨next,run,?_⟩
  rcases effect with ⟨notCloses,stackSame,_,outSame⟩ | ⟨closes,before,comp,split,outAppend,flags,bits,_⟩
  · have exit : ∃ a, a∈parents ∧ state.index a<state.index v ∧ Reach (validHeaderSourceTarjanEdges mask n) v a := by
      obtain ⟨w,active,lowEq,bound,path⟩ := graph.low_path v top
      have strict : state.index w<state.index v := by omega
      by_cases live : w∈state.work
      · have parent : w∈parents := by
          rw [work,List.mem_cons] at live
          rcases live with same | member
          · subst w; omega
          · exact member
        exact ⟨w,parent,strict,path⟩
      · obtain ⟨a,member,older,back⟩ := graph.settled_path w active live
        have parent : a∈parents := by
          rw [work,List.mem_cons] at member
          rcases member with same | member
          · subst a; omega
          · exact member
        exact ⟨a,parent,by omega,reach_trans path back⟩
    constructor
    · intro a member b active bound
      rw [workSame] at member
      rw [stackSame] at active
      rw [indexSame] at bound
      exact graph.work_reach a (work ▸ List.mem_cons_of_mem v member) b active bound
    · intro a member
      rw [workSame] at member
      obtain ⟨w,active,eq,bound,path⟩ := witnesses a member
      refine ⟨w,stackSame ▸ active,?_,?_,path⟩
      · rw [lowSame,indexSame]; exact eq
      · rw [indexSame]; exact bound
    · intro b active notWork
      rw [stackSame] at active
      rw [workSame] at notWork
      obtain ⟨a,parent,older,back⟩ := exit
      by_cases same : b=v
      · subst b
        exact ⟨a,workSame ▸ parent,indexSame ▸ older,back⟩
      · have oldNotWork : b∉state.work := by
          rw [work,List.mem_cons,not_or]
          exact ⟨same,notWork⟩
        obtain ⟨c,member,bound,path⟩ := graph.settled_path b active oldNotWork
        rw [work,List.mem_cons] at member
        rcases member with equal | member
        · subst c
          refine ⟨a,workSame ▸ parent,?_,reach_trans path back⟩
          rw [indexSame]; omega
        · exact ⟨c,workSame ▸ member,indexSame ▸ bound,path⟩
    · rw [outSame]; exact graph.output_paths
    · rw [remSame]; exact graph.rem_edges
  · obtain ⟨_,_,_,olderRemain⟩ := valid_header_source_tarjan_ordered_pop_ENTIRE_surviving_ancestors
      state.index state.stk before v next.stk valid.stack_order split
    have restOlder : ∀ b, b∈next.stk → state.index b<state.index v := by
      have framed := valid.stack_order
      rw [split] at framed
      exact (List.pairwise_cons.mp (List.pairwise_append.mp framed).2.1).1
    have oldActive : ∀ b, b∈next.stk → b∈state.stk :=
      fun b member => split ▸ List.mem_append_right _ (List.mem_cons_of_mem v member)
    constructor
    · intro a member b active bound
      rw [workSame] at member
      rw [indexSame] at bound
      exact graph.work_reach a (work ▸ List.mem_cons_of_mem v member) b (oldActive b active) bound
    · intro a member
      rw [workSame] at member
      obtain ⟨w,active,eq,bound,path⟩ := witnesses a member
      have parentOlder := (List.pairwise_cons.mp order).1 a member
      refine ⟨w,olderRemain w active (by omega),?_,?_,path⟩
      · rw [lowSame,indexSame]; exact eq
      · rw [indexSame]; exact bound
    · intro b active notWork
      rw [workSame] at notWork
      have before : state.index b<state.index v := restOlder b active
      have different : b≠v := by intro same; subst b; omega
      have oldNotWork : b∉state.work := by
        rw [work,List.mem_cons,not_or]
        exact ⟨different,notWork⟩
      obtain ⟨a,member,bound,path⟩ := graph.settled_path b (oldActive b active) oldNotWork
      have parent : a∈parents := by
        rw [work,List.mem_cons] at member
        rcases member with same | member
        · subst a; omega
        · exact member
      exact ⟨a,workSame ▸ parent,indexSame ▸ bound,path⟩
    · intro c output a b aBit bBit
      rw [outAppend,List.mem_append] at output
      rcases output with old | last
      · exact graph.output_paths c old a b aBit bBit
      · have same := List.mem_singleton.mp last
        subst c
        have members : ∀ w : Fin n, comp.testBit w.val=true → w∈before++[v] := by
          intro w bit
          obtain ⟨x,member,same⟩ := (bits w.val).mp bit
          exact (Fin.ext same : x=w) ▸ member
        exact valid_header_source_tarjan_pop_prefix_ENTIRE_original_graph_paths mask state v parents before next.stk
          valid graph work split a (members a aBit) b (members b bBit)
    · rw [remSame]; exact graph.rem_edges

theorem valid_header_source_tarjan_while_ENTIRE_original_graph_invariant {n : Nat}
    (mask : Nat) (state next : ValidHeaderSourceTarjanState n) (running : Bool)
    (valid : ValidHeaderSourceTarjanStackInvariant state) (graph : ValidHeaderSourceTarjanGraphInvariant mask state)
    (step : validHeaderSourceTarjanWhileStep mask state=some (running,next)) :
    ValidHeaderSourceTarjanGraphInvariant mask next := by
  cases work : state.work with
  | nil =>
      have actual : validHeaderSourceTarjanWhileStep mask state=some (false,state) := by
        simp only [validHeaderSourceTarjanWhileStep,work]
      have same : state=next := congrArg Prod.snd (Option.some.inj (actual.symm.trans step))
      exact same ▸ graph
  | cons v parents =>
      by_cases exhausted : state.rem v=0
      · obtain ⟨result,finish,invariant⟩ := valid_header_source_tarjan_finish_ENTIRE_original_graph_invariant mask state v parents valid graph work exhausted
        have actualFinish : validHeaderSourceTarjanFinishFrom state v parents=some result := by
          simpa only [validHeaderSourceTarjanFinishStep,work,ite_eq_left exhausted] using finish
        have actual : validHeaderSourceTarjanWhileStep mask state=some (true,result) := by
          simp only [validHeaderSourceTarjanWhileStep,work,ite_eq_left exhausted,actualFinish,Option.map_some]
        have same : result=next := congrArg Prod.snd (Option.some.inj (actual.symm.trans step))
        exact same ▸ invariant
      · simp only [validHeaderSourceTarjanWhileStep,work,ite_eq_right exhausted] at step
        split at step
        · rename_i inside
          let w : Fin n := ⟨validHeaderSourceNeighborIndex (state.rem v),inside⟩
          let consumed := validHeaderSourceTarjanConsume state v
          have selected := (valid_header_source_neighbor_ENTIRE_actual_pop (state.rem v) exhausted).2.1
          have edge : validHeaderSourceTarjanEdges mask n v w := (graph.rem_edges v w selected).2
          have link : ∀ a, a∈consumed.work → Reach (validHeaderSourceTarjanEdges mask n) a w := by
            intro a member
            change a∈state.work at member
            have bound : state.index a≤state.index v := by
              have order := valid.work_order
              rw [work] at order
              have location := member
              rw [work,List.mem_cons] at location
              rcases location with same | parent
              · subst a; exact Nat.le_refl _
              · exact Nat.le_of_lt ((List.pairwise_cons.mp order).1 a parent)
            have top : v∈state.work := work ▸ List.mem_cons_self ..
            exact reach_trans (graph.work_reach a member v (valid.work_mem v top) bound) (reach_edge edge)
          have control := valid_header_source_tarjan_consume_ENTIRE_native_invariants state v valid exhausted
          have invariant := valid_header_source_tarjan_graph_ENTIRE_consume mask state v graph exhausted
          change (if consumed.index w=0 then some (true,validHeaderSourceTarjanDiscover mask consumed w)
            else some (true,validHeaderSourceTarjanBackEdge consumed v w))=some (running,next) at step
          by_cases unseen : consumed.index w=0
          · rw [ite_eq_left unseen] at step
            have same : validHeaderSourceTarjanDiscover mask consumed w=next := congrArg Prod.snd (Option.some.inj step)
            exact same ▸ valid_header_source_tarjan_graph_ENTIRE_discovery mask consumed w control invariant unseen link
          · rw [ite_eq_right unseen] at step
            have same : validHeaderSourceTarjanBackEdge consumed v w=next := congrArg Prod.snd (Option.some.inj step)
            exact same ▸ valid_header_source_tarjan_graph_ENTIRE_back_edge mask consumed v w parents control invariant work edge
        · cases step


theorem valid_header_source_tarjan_reachable_ENTIRE_original_graph_invariant {mask n : Nat}
    {roots : List (Fin n)} {state : ValidHeaderSourceTarjanState n}
    (trace : ValidHeaderSourceTarjanReachable mask n roots state) :
    ValidHeaderSourceTarjanGraphInvariant mask state := by
  induction trace with
  | initial => exact valid_header_source_tarjan_graph_ENTIRE_initial mask n
  | root v roots state prior idle ih =>
      rw [validHeaderSourceTarjanRootStep]
      split
      · rename_i unseen
        apply valid_header_source_tarjan_graph_ENTIRE_discovery mask state v
          (valid_header_source_tarjan_reachable_ENTIRE_native_invariants prior) ih unseen
        intro a member
        rw [idle] at member
        cases member
      · exact ih
  | body roots state next prior step ih =>
      exact valid_header_source_tarjan_while_ENTIRE_original_graph_invariant mask state next true
        (valid_header_source_tarjan_reachable_ENTIRE_native_invariants prior) ih step

/-- Every part ACTUALLY returned by the terminating query contains only
mutually reachable vertices of the ORIGINAL physical graph. Maximality
and the source's condensation order are separate remaining clauses. -/
theorem valid_header_source_tarjan_query_ENTIRE_original_SCC_soundness (mask n : Nat) :
    ∃ output, validHeaderSourceTarjanMaskQuery mask n=some output ∧ output.Nodup ∧
      (∀ comp, comp∈output → comp≠0 ∧ comp<2^n) ∧
      output.Pairwise (fun a b => ∀ v : Fin n, a.testBit v.val=true → b.testBit v.val=false) ∧
      (∀ v : Fin n, ∃ comp∈output,comp.testBit v.val=true) ∧
      (∀ comp, comp∈output → ∀ a b : Fin n, comp.testBit a.val=true → comp.testBit b.val=true →
        SameSCC (validHeaderSourceTarjanEdges mask n) a b) := by
  obtain ⟨final,run,_,reached,_,_⟩ := valid_header_source_tarjan_query_ENTIRE_native_terminating_trace mask n
  obtain ⟨output,query,unique,bounds,disjoint,cover,_⟩ := valid_header_source_tarjan_query_ENTIRE_original_vertex_partition mask n
  have same : output=final.out := Option.some.inj (query.symm.trans run)
  have graph := valid_header_source_tarjan_reachable_ENTIRE_original_graph_invariant reached
  refine ⟨output,query,unique,bounds,disjoint,cover,?_⟩
  intro comp member a b aBit bBit
  rw [same] at member
  exact ⟨graph.output_paths comp member a b aBit bBit,graph.output_paths comp member b a bBit aBit⟩

def validHeaderSourceModeGraphRelation (n : Nat) :
    (loops : Bool) → ValidHeaderSourceModeGraphs n loops → Fin n → Fin n → Prop
  | false,graph => graph.val
  | true,graph => graph

theorem valid_header_source_tarjan_edges_ENTIRE_BOTH_original_relations (n : Nat) (loops : Bool)
    (graph : ValidHeaderSourceModeGraphs n loops) (a b : Fin n) :
    validHeaderSourceTarjanEdges (validHeaderSourceModeGraphMask n loops graph) n a b ↔
      validHeaderSourceModeGraphRelation n loops graph a b := by
  rw [validHeaderSourceTarjanEdges,validHeaderSourceMaskMatrix,
    valid_header_source_mode_graph_mask_ENTIRE_original_rows]
  cases loops <;> simp only [validHeaderSourceModeGraphRelation,validHeaderSourceModeGraphMatrix,decide_eq_true_eq]

theorem valid_header_source_tarjan_query_ENTIRE_BOTH_original_graph_SCC_soundness (n : Nat) (loops : Bool)
    (graph : ValidHeaderSourceModeGraphs n loops) :
    let mask := validHeaderSourceModeGraphMask n loops graph
    ∃ output, validHeaderSourceTarjanMaskQuery mask n=some output ∧ output.Nodup ∧
      (∀ comp, comp∈output → comp≠0 ∧ comp<2^n) ∧
      output.Pairwise (fun a b => ∀ v : Fin n, a.testBit v.val=true → b.testBit v.val=false) ∧
      (∀ v : Fin n, ∃ comp∈output,comp.testBit v.val=true) ∧
      (∀ comp, comp∈output → ∀ a b : Fin n, comp.testBit a.val=true → comp.testBit b.val=true →
        SameSCC (validHeaderSourceModeGraphRelation n loops graph) a b) := by
  dsimp only
  obtain ⟨output,query,unique,bounds,disjoint,cover,sound⟩ :=
    valid_header_source_tarjan_query_ENTIRE_original_SCC_soundness (validHeaderSourceModeGraphMask n loops graph) n
  refine ⟨output,query,unique,bounds,disjoint,cover,?_⟩
  intro comp member a b aBit bBit
  have original := sound comp member a b aBit bBit
  have edgeTransport : ∀ a b, validHeaderSourceTarjanEdges (validHeaderSourceModeGraphMask n loops graph) n a b →
      validHeaderSourceModeGraphRelation n loops graph a b :=
    fun a b edge => (valid_header_source_tarjan_edges_ENTIRE_BOTH_original_relations n loops graph a b).mp edge
  exact ⟨reach_mono edgeTransport original.1,reach_mono edgeTransport original.2⟩

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal

/-- The actual index interval owned by a current DFS work vertex. -/
def ValidHeaderSourceTarjanFrameOwns {n : Nat} (state : ValidHeaderSourceTarjanState n) (a b : Fin n) : Prop :=
  a∈state.work ∧ state.index a≤state.index b ∧
    ∀ c, c∈state.work → state.index a<state.index c → state.index b<state.index c

def ValidHeaderSourceTarjanFrameMinimum {n : Nat} (state : ValidHeaderSourceTarjanState n) : Prop :=
  ∀ a b, ValidHeaderSourceTarjanFrameOwns state a b → b∈state.stk → state.low a≤state.low b

def ValidHeaderSourceTarjanProcessedEdge (mask : Nat) {n : Nat} (state : ValidHeaderSourceTarjanState n) (a b : Fin n) : Prop :=
  state.index a≠0 ∧ a≠b ∧ validHeaderSourceTarjanEdges mask n a b ∧ (state.rem a).testBit b.val=false

theorem valid_header_source_tarjan_frame_ENTIRE_work_vertex_self {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (valid : ValidHeaderSourceTarjanStackInvariant state)
    (a b : Fin n) (own : ValidHeaderSourceTarjanFrameOwns state a b) (work : b∈state.work) : a=b := by
  have bounded : state.index a≤state.index b := own.2.1
  have equal : state.index a=state.index b := by
    by_cases before : state.index a<state.index b
    · have impossible := own.2.2 b work before
      omega
    · omega
  exact valid.index_injective a b (valid.stack_discovered a (valid.work_mem a own.1)) equal

theorem valid_header_source_tarjan_frame_ENTIRE_top_interval {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (valid : ValidHeaderSourceTarjanStackInvariant state)
    (v : Fin n) (parents : List (Fin n)) (work : state.work=v::parents) (b : Fin n)
    (bound : state.index v≤state.index b) : ValidHeaderSourceTarjanFrameOwns state v b := by
  refine ⟨work ▸ List.mem_cons_self ..,bound,?_⟩
  intro c member newer
  have order := valid.work_order
  rw [work] at order
  rw [work,List.mem_cons] at member
  rcases member with same | parent
  · subst c; omega
  · have older := (List.pairwise_cons.mp order).1 c parent
    omega

theorem valid_header_source_tarjan_frame_ENTIRE_pop_intervals {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (valid : ValidHeaderSourceTarjanStackInvariant state)
    (v : Fin n) (parents : List (Fin n)) (work : state.work=v::parents) (a b : Fin n)
    (own : ValidHeaderSourceTarjanFrameOwns (validHeaderSourceTarjanAfterWorkPop state v parents) a b) :
    (ValidHeaderSourceTarjanFrameOwns state a b ∧ state.index b<state.index v) ∨
    (∃ parent rest, parents=parent::rest ∧ a=parent ∧ ValidHeaderSourceTarjanFrameOwns state v b) := by
  have parentMember : a∈parents := own.1
  by_cases before : state.index b<state.index v
  · left
    refine ⟨⟨work ▸ List.mem_cons_of_mem v parentMember,own.2.1,?_⟩,before⟩
    intro c member newer
    rw [work,List.mem_cons] at member
    rcases member with same | member
    · subst c; exact before
    · exact own.2.2 c member newer
  · right
    cases parents with
    | nil => cases parentMember
    | cons parent rest =>
        have order := valid.work_order
        rw [work] at order
        have same : a=parent := by
          rcases List.mem_cons.mp parentMember with same | later
          · exact same
          · have older := (List.pairwise_cons.mp (List.pairwise_cons.mp order).2).1 a later
            have cap := own.2.2 parent (List.mem_cons_self ..) older
            change state.index b<state.index parent at cap
            have parentBefore := (List.pairwise_cons.mp order).1 parent (List.mem_cons_self ..)
            omega
        exact ⟨parent,rest,rfl,same,
          valid_header_source_tarjan_frame_ENTIRE_top_interval state valid v _ work b (by omega)⟩

theorem valid_header_source_tarjan_parent_low_ENTIRE_decreases {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (v : Fin n) (parents : List (Fin n)) :
    ∀ a, (validHeaderSourceTarjanAfterWorkPop state v parents).low a≤state.low a := by
  intro a
  cases parents with
  | nil => exact Nat.le_refl _
  | cons parent rest =>
      change (if state.low v<state.low parent then validHeaderSourceTarjanSet state.low parent (state.low v) else state.low) a≤state.low a
      split
      · rename_i lower
        by_cases same : a=parent
        · subst a; simpa only [validHeaderSourceTarjanSet,ite_true] using Nat.le_of_lt lower
        · simp only [validHeaderSourceTarjanSet,ite_eq_right same,Nat.le_refl]
      · exact Nat.le_refl _

theorem valid_header_source_tarjan_parent_low_ENTIRE_child_bound {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (v parent : Fin n) (rest : List (Fin n)) :
    (validHeaderSourceTarjanAfterWorkPop state v (parent::rest)).low parent≤state.low v := by
  change (if state.low v<state.low parent then validHeaderSourceTarjanSet state.low parent (state.low v) else state.low) parent≤state.low v
  split
  · simp only [validHeaderSourceTarjanSet,ite_true,Nat.le_refl]
  · rename_i lower; omega

theorem valid_header_source_tarjan_parent_low_ENTIRE_nonwork_unchanged {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (v : Fin n) (parents : List (Fin n)) (b : Fin n) (outside : b∉parents) :
    (validHeaderSourceTarjanAfterWorkPop state v parents).low b=state.low b := by
  cases parents with
  | nil => rfl
  | cons parent rest =>
      have different : b≠parent := fun same => outside (List.mem_cons.mpr (Or.inl same))
      change (if state.low v<state.low parent then validHeaderSourceTarjanSet state.low parent (state.low v) else state.low) b=state.low b
      split
      · simp only [validHeaderSourceTarjanSet,ite_eq_right different]
      · rfl

theorem valid_header_source_tarjan_frame_ENTIRE_finish {n : Nat}
    (state next : ValidHeaderSourceTarjanState n) (valid : ValidHeaderSourceTarjanStackInvariant state)
    (nextValid : ValidHeaderSourceTarjanStackInvariant next) (minimum : ValidHeaderSourceTarjanFrameMinimum state)
    (v : Fin n) (parents : List (Fin n)) (work : state.work=v::parents)
    (indexSame : next.index=state.index) (workSame : next.work=parents)
    (lowSame : next.low=(validHeaderSourceTarjanAfterWorkPop state v parents).low)
    (active : ∀ b, b∈next.stk → b∈state.stk) : ValidHeaderSourceTarjanFrameMinimum next := by
  intro a b own member
  by_cases live : b∈next.work
  · have same := valid_header_source_tarjan_frame_ENTIRE_work_vertex_self next nextValid a b own live
    subst a; exact Nat.le_refl _
  · have oldOwn : ValidHeaderSourceTarjanFrameOwns (validHeaderSourceTarjanAfterWorkPop state v parents) a b := by
      simpa only [ValidHeaderSourceTarjanFrameOwns,validHeaderSourceTarjanAfterWorkPop,indexSame,workSame] using own
    have bLow : next.low b=state.low b := by
      rw [lowSame]
      exact valid_header_source_tarjan_parent_low_ENTIRE_nonwork_unchanged state v parents b (workSame ▸ live)
    rw [bLow,lowSame]
    rcases valid_header_source_tarjan_frame_ENTIRE_pop_intervals state valid v parents work a b oldOwn with
      ⟨old,_⟩ | ⟨parent,rest,shape,same,child⟩
    · exact Nat.le_trans (valid_header_source_tarjan_parent_low_ENTIRE_decreases state v parents a) (minimum a b old (active b member))
    · rw [shape,same]
      exact Nat.le_trans (valid_header_source_tarjan_parent_low_ENTIRE_child_bound state v parent rest)
        (minimum v b child (active b member))

theorem valid_header_source_tarjan_frame_ENTIRE_discovery {n : Nat}
    (mask : Nat) (state : ValidHeaderSourceTarjanState n) (v : Fin n)
    (valid : ValidHeaderSourceTarjanStackInvariant state) (minimum : ValidHeaderSourceTarjanFrameMinimum state)
    (unseen : state.index v=0) : ValidHeaderSourceTarjanFrameMinimum (validHeaderSourceTarjanDiscover mask state v) := by
  let next := validHeaderSourceTarjanDiscover mask state v
  have nextValid := valid_header_source_tarjan_discover_ENTIRE_native_invariants mask state v valid unseen
  have absent : ∀ w, w∈state.stk → w≠v := by
    intro w member same; subst w
    exact valid.stack_discovered v member unseen
  have indexOld : ∀ w, w≠v → next.index w=state.index w := by
    intro w different
    simp only [next,validHeaderSourceTarjanDiscover,validHeaderSourceTarjanSet,ite_eq_right different]
  have lowOld : ∀ w, w≠v → next.low w=state.low w := by
    intro w different
    simp only [next,validHeaderSourceTarjanDiscover,validHeaderSourceTarjanSet,ite_eq_right different]
  have indexNew : next.index v=state.counter := by simp [next,validHeaderSourceTarjanDiscover,validHeaderSourceTarjanSet]
  change ValidHeaderSourceTarjanFrameMinimum next
  intro a b own member
  by_cases live : b∈next.work
  · have same := valid_header_source_tarjan_frame_ENTIRE_work_vertex_self next nextValid a b own live
    subst a; exact Nat.le_refl _
  · have different : b≠v := fun same => live (same ▸ (List.mem_cons_self ..))
    have original : b∈state.stk := (List.mem_cons.mp member).resolve_left different
    have parent : a∈state.work := by
      rcases List.mem_cons.mp own.1 with same | member
      · subst a
        have bound := own.2.1
        rw [indexNew,indexOld b different] at bound
        have old := valid.index_bound b
        omega
      · exact member
    have aOld := absent a (valid.work_mem a parent)
    have originalOwn : ValidHeaderSourceTarjanFrameOwns state a b := by
      refine ⟨parent,?_,?_⟩
      · have bound := own.2.1
        rw [indexOld a aOld,indexOld b different] at bound
        exact bound
      · intro c work newer
        have cOld := absent c (valid.work_mem c work)
        have nextNewer : next.index a<next.index c := by rw [indexOld a aOld,indexOld c cOld];exact newer
        have bound := own.2.2 c (List.mem_cons_of_mem v work) nextNewer
        rwa [indexOld b different,indexOld c cOld] at bound
    rw [lowOld a aOld,lowOld b different]
    exact minimum a b originalOwn original

theorem valid_header_source_tarjan_frame_ENTIRE_back_edge {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (v w : Fin n) (parents : List (Fin n))
    (valid : ValidHeaderSourceTarjanStackInvariant state) (minimum : ValidHeaderSourceTarjanFrameMinimum state)
    (work : state.work=v::parents) : ValidHeaderSourceTarjanFrameMinimum (validHeaderSourceTarjanBackEdge state v w) := by
  rw [validHeaderSourceTarjanBackEdge]
  split
  · rename_i update
    have conjunction : state.onstk w=true ∧ decide (state.index w<state.low v)=true := by
      simpa only [Bool.and_eq_true] using update
    have lower := of_decide_eq_true conjunction.2
    intro a b own member
    by_cases live : b∈state.work
    · have same := valid_header_source_tarjan_frame_ENTIRE_work_vertex_self state valid a b own live
      subst a; exact Nat.le_refl _
    · have bOld : b≠v := fun same => live (same ▸ (work ▸ List.mem_cons_self ..))
      change validHeaderSourceTarjanSet state.low v (state.index w) a≤validHeaderSourceTarjanSet state.low v (state.index w) b
      simp only [validHeaderSourceTarjanSet]
      rw [ite_eq_right bOld]
      by_cases same : a=v
      · subst a
        rw [ite_eq_left rfl]
        exact Nat.le_trans (Nat.le_of_lt lower) (minimum v b own member)
      · rw [ite_eq_right same]
        exact minimum a b own member
  · exact minimum

theorem valid_header_source_tarjan_reset_ENTIRE_no_processed_edge {n : Nat}
    (mask : Nat) (state : ValidHeaderSourceTarjanState n) (v a b : Fin n)
    (processed : ValidHeaderSourceTarjanProcessedEdge mask (validHeaderSourceTarjanDiscover mask state v) a b) :
    a≠v ∧ ValidHeaderSourceTarjanProcessedEdge mask state a b := by
  have different : a≠v := by
    intro same
    subst a
    have full : (validHeaderSourceSCCRemRow mask n v.val).testBit b.val=true := by
      rw [valid_header_source_scc_rem_ENTIRE_literal_bits,Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨processed.2.2.1,?_⟩
      intro equal
      exact processed.2.1 (Fin.ext equal.symm)
    have absent := processed.2.2.2
    change (if v=v then validHeaderSourceSCCRemRow mask n v.val else state.rem v).testBit b.val=false at absent
    simp only [ite_true,full,Bool.true_eq_false] at absent
  refine ⟨different,?_,processed.2.1,processed.2.2.1,?_⟩
  · simpa only [validHeaderSourceTarjanDiscover,validHeaderSourceTarjanSet,ite_eq_right different] using processed.1
  · simpa only [validHeaderSourceTarjanDiscover,validHeaderSourceTarjanSet,ite_eq_right different] using processed.2.2.2

theorem valid_header_source_tarjan_consume_ENTIRE_processed_edge_split {n : Nat}
    (mask : Nat) (state : ValidHeaderSourceTarjanState n) (v w a b : Fin n)
    (positive : state.rem v≠0) (chosen : w.val=validHeaderSourceNeighborIndex (state.rem v))
    (processed : ValidHeaderSourceTarjanProcessedEdge mask (validHeaderSourceTarjanConsume state v) a b) :
    ValidHeaderSourceTarjanProcessedEdge mask state a b ∨ (a=v ∧ b=w) := by
  by_cases same : a=v
  · subst a
    by_cases old : (state.rem v).testBit b.val=false
    · exact Or.inl ⟨processed.1,processed.2.1,processed.2.2.1,old⟩
    · have oldTrue : (state.rem v).testBit b.val=true := by
        cases value : (state.rem v).testBit b.val with
        | false => exact False.elim (old value)
        | true => rfl
      have bit := processed.2.2.2
      change (if v=v then validHeaderSourceNeighborNext (state.rem v) else state.rem v).testBit b.val=false at bit
      rw [ite_eq_left rfl] at bit
      have clear := (valid_header_source_neighbor_ENTIRE_actual_pop (state.rem v) positive).2.2.2.1
      rw [←valid_header_source_neighbor_ENTIRE_actual_subtraction _ positive] at clear
      rw [clear,oldTrue,Bool.true_and] at bit
      have equal : b.val=validHeaderSourceNeighborIndex (state.rem v) := by
        have notDifferent := of_decide_eq_false bit
        omega
      exact Or.inr ⟨rfl,Fin.ext (equal.trans chosen.symm)⟩
  · left
    refine ⟨processed.1,processed.2.1,processed.2.2.1,?_⟩
    simpa only [validHeaderSourceTarjanConsume,validHeaderSourceTarjanSet,ite_eq_right same] using processed.2.2.2

def ValidHeaderSourceTarjanEmitted {n : Nat} (state : ValidHeaderSourceTarjanState n) (a : Fin n) : Prop :=
  ∃ comp∈state.out, comp.testBit a.val=true

structure ValidHeaderSourceTarjanOrderInvariant (mask : Nat) {n : Nat} (state : ValidHeaderSourceTarjanState n) : Prop where
  targets_seen : ∀ a b, ValidHeaderSourceTarjanProcessedEdge mask state a b → state.index b≠0
  edge_minimum : ∀ a, a∈state.stk → ∀ b, b∈state.stk →
    ValidHeaderSourceTarjanProcessedEdge mask state a b → state.low a≤state.index b
  frame_minimum : ValidHeaderSourceTarjanFrameMinimum state
  settled_zero : ∀ b, b∈state.stk → b∉state.work → state.rem b=0
  completed_closed : ∀ a b, ValidHeaderSourceTarjanEmitted state a → validHeaderSourceTarjanEdges mask n a b →
    ValidHeaderSourceTarjanEmitted state b
  output_order : state.out.Pairwise (fun c d => ∀ a b : Fin n,
    c.testBit a.val=true → d.testBit b.val=true → ¬validHeaderSourceTarjanEdges mask n a b)

theorem valid_header_source_tarjan_order_ENTIRE_initial (mask n : Nat) :
    ValidHeaderSourceTarjanOrderInvariant mask (validHeaderSourceTarjanInitial n) := by
  constructor <;> simp [validHeaderSourceTarjanInitial,ValidHeaderSourceTarjanProcessedEdge,
    ValidHeaderSourceTarjanFrameMinimum,ValidHeaderSourceTarjanFrameOwns,ValidHeaderSourceTarjanEmitted]

theorem valid_header_source_tarjan_closing_prefix_ENTIRE_edge_target {n : Nat}
    (mask : Nat) (state : ValidHeaderSourceTarjanState n) (v : Fin n) (parents before rest : List (Fin n))
    (valid : ValidHeaderSourceTarjanStackInvariant state) (pop : ValidHeaderSourceTarjanPopulationInvariant state)
    (order : ValidHeaderSourceTarjanOrderInvariant mask state) (work : state.work=v::parents)
    (split : state.stk=before++v::rest) (exhausted : state.rem v=0) (closes : state.low v=state.index v) :
    ∀ a, a∈before++[v] → ∀ b, validHeaderSourceTarjanEdges mask n a b →
      b∈before++[v] ∨ ValidHeaderSourceTarjanEmitted state b := by
  have split' : state.stk=(before++[v])++rest := by simpa only [List.append_assoc,List.singleton_append] using split
  obtain ⟨_,bounds,_,_⟩ := valid_header_source_tarjan_ordered_pop_ENTIRE_surviving_ancestors
    state.index state.stk before v rest valid.stack_order split
  have workOrder := valid.work_order
  rw [work] at workOrder
  have restOlder : ∀ b, b∈rest → state.index b<state.index v := by
    have framed := valid.stack_order
    rw [split] at framed
    exact (List.pairwise_cons.mp (List.pairwise_append.mp framed).2.1).1
  intro a member b edge
  by_cases same : a=b
  · subst b; exact Or.inl member
  · have active : a∈state.stk := split' ▸ List.mem_append_left _ member
    have zero : state.rem a=0 := by
      by_cases root : a=v
      · subst a; exact exhausted
      · apply order.settled_zero a active
        intro live
        rw [work,List.mem_cons] at live
        rcases live with equal | parent
        · exact root equal
        · have older := (List.pairwise_cons.mp workOrder).1 a parent
          have newer := bounds a member
          omega
    have processed : ValidHeaderSourceTarjanProcessedEdge mask state a b :=
      ⟨valid.stack_discovered a active,same,edge,by simp only [zero,Nat.zero_testBit]⟩
    have discovered := order.targets_seen a b processed
    rcases (pop.coverage b).mp discovered with targetActive | emitted
    · by_cases selected : b∈before++[v]
      · exact Or.inl selected
      · have remaining : b∈rest := by
          rw [split',List.mem_append] at targetActive
          exact targetActive.resolve_left selected
        have frame := valid_header_source_tarjan_frame_ENTIRE_top_interval state valid v parents work a (bounds a member)
        have first := order.frame_minimum v a frame active
        have second := order.edge_minimum a active b targetActive processed
        have older := restOlder b remaining
        omega
    · exact Or.inr emitted

theorem valid_header_source_tarjan_order_ENTIRE_finish {n : Nat}
    (mask : Nat) (state : ValidHeaderSourceTarjanState n) (v : Fin n) (parents : List (Fin n))
    (valid : ValidHeaderSourceTarjanStackInvariant state) (pop : ValidHeaderSourceTarjanPopulationInvariant state)
    (order : ValidHeaderSourceTarjanOrderInvariant mask state) (work : state.work=v::parents) (exhausted : state.rem v=0) :
    ∃ next, validHeaderSourceTarjanFinishStep state=some next ∧ ValidHeaderSourceTarjanOrderInvariant mask next := by
  obtain ⟨next,run,nextValid,indexSame,_,remSame,workSame,lowSame,effect⟩ :=
    valid_header_source_tarjan_finish_ENTIRE_native_state_and_physical_output state v parents valid work exhausted
  have active : ∀ b, b∈next.stk → b∈state.stk := by
    rcases effect with ⟨_,same,_,_⟩ | ⟨_,before,comp,split,_⟩
    · intro b member; exact same ▸ member
    · intro b member; exact split ▸ List.mem_append_right _ (List.mem_cons_of_mem v member)
  have frame := valid_header_source_tarjan_frame_ENTIRE_finish state next valid nextValid order.frame_minimum
    v parents work indexSame workSame lowSame active
  have decreases : ∀ b, next.low b≤state.low b := by
    intro b; rw [lowSame]
    exact valid_header_source_tarjan_parent_low_ENTIRE_decreases state v parents b
  have targets : ∀ a b, ValidHeaderSourceTarjanProcessedEdge mask next a b → state.index b≠0 := by
    intro a b processed
    apply order.targets_seen a b
    simpa only [ValidHeaderSourceTarjanProcessedEdge,indexSame,remSame] using processed
  refine ⟨next,run,?_,?_,frame,?_,?_,?_⟩
  · intro a b processed
    rw [indexSame]
    exact targets a b processed
  · intro a aActive b bActive processed
    have previous : ValidHeaderSourceTarjanProcessedEdge mask state a b := by
      simpa only [ValidHeaderSourceTarjanProcessedEdge,indexSame,remSame] using processed
    rw [indexSame]
    exact Nat.le_trans (decreases a) (order.edge_minimum a (active a aActive) b (active b bActive) previous)
  · intro b member outside
    rw [remSame]
    by_cases same : b=v
    · subst b; exact exhausted
    · apply order.settled_zero b (active b member)
      rw [work,List.mem_cons,not_or]
      exact ⟨same,workSame ▸ outside⟩
  · rcases effect with ⟨_,_,_,outSame⟩ | ⟨closes,before,comp,split,outAppend,_,bits,_⟩
    · simpa only [ValidHeaderSourceTarjanEmitted,outSame] using order.completed_closed
    · have maskBits : ∀ b : Fin n, comp.testBit b.val=true ↔ b∈before++[v] := by
        intro b; rw [bits]
        constructor
        · rintro ⟨x,member,same⟩; exact (Fin.ext same : x=b) ▸ member
        · intro member; exact ⟨b,member,rfl⟩
      have includes : ∀ b, ValidHeaderSourceTarjanEmitted state b → ValidHeaderSourceTarjanEmitted next b := by
        rintro b ⟨c,member,bit⟩
        exact ⟨c,outAppend ▸ List.mem_append_left _ member,bit⟩
      intro a b emitted edge
      obtain ⟨c,member,bit⟩ := emitted
      rw [outAppend,List.mem_append] at member
      rcases member with old | new
      · exact includes b (order.completed_closed a b ⟨c,old,bit⟩ edge)
      · have same := List.mem_singleton.mp new
        subst c
        rcases valid_header_source_tarjan_closing_prefix_ENTIRE_edge_target mask state v parents before next.stk
          valid pop order work split exhausted closes a ((maskBits a).mp bit) b edge with selected | old
        · exact ⟨comp,outAppend ▸ List.mem_append_right _ (List.mem_singleton.mpr rfl),(maskBits b).mpr selected⟩
        · exact includes b old
  · rcases effect with ⟨_,_,_,outSame⟩ | ⟨closes,before,comp,split,outAppend,_,bits,_⟩
    · rw [outSame]; exact order.output_order
    · have split' : state.stk=(before++[v])++next.stk := by simpa only [List.append_assoc,List.singleton_append] using split
      rw [outAppend,List.pairwise_append]
      refine ⟨order.output_order,by simp,?_⟩
      intro c old d new a b aBit bBit edge
      have same := List.mem_singleton.mp new
      subst d
      obtain ⟨w,member,equal⟩ := (bits b.val).mp bBit
      have selected : b∈before++[v] := (Fin.ext equal : w=b) ▸ member
      have bActive : b∈state.stk := split' ▸ List.mem_append_left _ selected
      obtain ⟨target,previous,chosen⟩ := order.completed_closed a b ⟨c,old,aBit⟩ edge
      have absent := pop.active_separate b bActive target previous
      rw [absent] at chosen
      exact Bool.false_ne_true chosen

theorem valid_header_source_tarjan_order_ENTIRE_root_discovery {n : Nat}
    (mask : Nat) (state : ValidHeaderSourceTarjanState n) (v : Fin n)
    (valid : ValidHeaderSourceTarjanStackInvariant state) (order : ValidHeaderSourceTarjanOrderInvariant mask state)
    (unseen : state.index v=0) : ValidHeaderSourceTarjanOrderInvariant mask (validHeaderSourceTarjanDiscover mask state v) := by
  let next := validHeaderSourceTarjanDiscover mask state v
  have indexOld : ∀ b, b≠v → next.index b=state.index b := by
    intro b different; simp only [next,validHeaderSourceTarjanDiscover,validHeaderSourceTarjanSet,ite_eq_right different]
  have lowOld : ∀ b, b≠v → next.low b=state.low b := by
    intro b different; simp only [next,validHeaderSourceTarjanDiscover,validHeaderSourceTarjanSet,ite_eq_right different]
  change ValidHeaderSourceTarjanOrderInvariant mask next
  refine ⟨?_,?_,valid_header_source_tarjan_frame_ENTIRE_discovery mask state v valid order.frame_minimum unseen,?_,
    order.completed_closed,order.output_order⟩
  · intro a b processed
    obtain ⟨different,previous⟩ := valid_header_source_tarjan_reset_ENTIRE_no_processed_edge mask state v a b processed
    have seen := order.targets_seen a b previous
    rw [valid_header_source_tarjan_discovery_ENTIRE_existing_indices mask state v unseen b seen]
    exact seen
  · intro a aActive b bActive processed
    obtain ⟨different,previous⟩ := valid_header_source_tarjan_reset_ENTIRE_no_processed_edge mask state v a b processed
    have aOld : a∈state.stk := (List.mem_cons.mp aActive).resolve_left different
    have bOld : b≠v := by
      intro same; subst b
      exact (order.targets_seen a v previous) unseen
    have bOriginal : b∈state.stk := (List.mem_cons.mp bActive).resolve_left bOld
    rw [lowOld a different,indexOld b bOld]
    exact order.edge_minimum a aOld b bOriginal previous
  · intro b active notWork
    have different : b≠v := fun same => notWork (same ▸ (List.mem_cons_self ..))
    have original : b∈state.stk := (List.mem_cons.mp active).resolve_left different
    have outside : b∉state.work := fun member => notWork (List.mem_cons_of_mem v member)
    change (if b=v then validHeaderSourceSCCRemRow mask n v.val else state.rem b)=0
    rw [ite_eq_right different]
    exact order.settled_zero b original outside

theorem valid_header_source_tarjan_back_edge_low_ENTIRE_decreases {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (v w : Fin n) :
    ∀ a, (validHeaderSourceTarjanBackEdge state v w).low a≤state.low a := by
  rw [validHeaderSourceTarjanBackEdge]
  split
  · rename_i update
    have conjunction : state.onstk w=true ∧ decide (state.index w<state.low v)=true := by
      simpa only [Bool.and_eq_true] using update
    have lower := of_decide_eq_true conjunction.2
    intro a
    by_cases same : a=v
    · subst a
      simpa only [validHeaderSourceTarjanSet,ite_true] using Nat.le_of_lt lower
    · simp only [validHeaderSourceTarjanSet,ite_eq_right same,Nat.le_refl]
  · intro a; exact Nat.le_refl _

theorem valid_header_source_tarjan_back_edge_low_ENTIRE_active_target_bound {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (v w : Fin n) (active : state.onstk w=true) :
    (validHeaderSourceTarjanBackEdge state v w).low v≤state.index w := by
  by_cases lower : state.index w<state.low v
  · simp only [validHeaderSourceTarjanBackEdge,active,decide_eq_true lower,Bool.and_self,ite_true,
      validHeaderSourceTarjanSet,Nat.le_refl]
  · have bound : state.low v≤state.index w := by omega
    simpa only [validHeaderSourceTarjanBackEdge,active,decide_eq_false lower,Bool.and_false,Bool.false_eq_true,ite_false] using bound

theorem valid_header_source_tarjan_back_edge_ENTIRE_stored_fields {n : Nat}
    (state : ValidHeaderSourceTarjanState n) (v w : Fin n) :
    (validHeaderSourceTarjanBackEdge state v w).index=state.index ∧
      (validHeaderSourceTarjanBackEdge state v w).rem=state.rem ∧
      (validHeaderSourceTarjanBackEdge state v w).stk=state.stk ∧
      (validHeaderSourceTarjanBackEdge state v w).work=state.work ∧
      (validHeaderSourceTarjanBackEdge state v w).out=state.out := by
  rw [validHeaderSourceTarjanBackEdge]
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem valid_header_source_tarjan_order_ENTIRE_consume_discover {n : Nat}
    (mask : Nat) (state : ValidHeaderSourceTarjanState n) (v w : Fin n) (parents : List (Fin n))
    (valid : ValidHeaderSourceTarjanStackInvariant state) (low : ValidHeaderSourceTarjanLowInvariant state)
    (order : ValidHeaderSourceTarjanOrderInvariant mask state) (work : state.work=v::parents)
    (positive : state.rem v≠0) (chosen : w.val=validHeaderSourceNeighborIndex (state.rem v)) (unseen : state.index w=0) :
    ValidHeaderSourceTarjanOrderInvariant mask (validHeaderSourceTarjanDiscover mask (validHeaderSourceTarjanConsume state v) w) := by
  let consumed := validHeaderSourceTarjanConsume state v
  let next := validHeaderSourceTarjanDiscover mask consumed w
  have consumeValid := valid_header_source_tarjan_consume_ENTIRE_native_invariants state v valid positive
  have different : v≠w := by
    intro same; subst w
    exact valid.stack_discovered v (valid.work_mem v (work ▸ List.mem_cons_self ..)) unseen
  have indexNew : next.index w=state.counter := by simp [next,consumed,validHeaderSourceTarjanDiscover,validHeaderSourceTarjanConsume,validHeaderSourceTarjanSet]
  have indexOld : ∀ b, b≠w → next.index b=state.index b := by
    intro b different
    simp only [next,consumed,validHeaderSourceTarjanDiscover,validHeaderSourceTarjanConsume,validHeaderSourceTarjanSet,ite_eq_right different]
  have lowOld : ∀ b, b≠w → next.low b=state.low b := by
    intro b different
    simp only [next,consumed,validHeaderSourceTarjanDiscover,validHeaderSourceTarjanConsume,validHeaderSourceTarjanSet,ite_eq_right different]
  have pullback : ∀ a b, ValidHeaderSourceTarjanProcessedEdge mask next a b →
      a≠w ∧ (ValidHeaderSourceTarjanProcessedEdge mask state a b ∨ (a=v ∧ b=w)) := by
    intro a b processed
    obtain ⟨outside,previous⟩ := valid_header_source_tarjan_reset_ENTIRE_no_processed_edge mask consumed w a b processed
    exact ⟨outside,valid_header_source_tarjan_consume_ENTIRE_processed_edge_split mask state v w a b positive chosen previous⟩
  change ValidHeaderSourceTarjanOrderInvariant mask next
  refine ⟨?_,?_,valid_header_source_tarjan_frame_ENTIRE_discovery mask consumed w consumeValid order.frame_minimum unseen,
    ?_,order.completed_closed,order.output_order⟩
  · intro a b processed
    obtain ⟨outside,previous⟩ := pullback a b processed
    rcases previous with old | ⟨aSame,bSame⟩
    · have seen := order.targets_seen a b old
      have notFresh : b≠w := by intro same; subst b; exact seen unseen
      rw [indexOld b notFresh]; exact seen
    · rw [bSame,indexNew]; exact Nat.ne_of_gt valid.counter_positive
  · intro a aActive b bActive processed
    obtain ⟨outside,previous⟩ := pullback a b processed
    rcases previous with old | ⟨aSame,bSame⟩
    · have notFresh : b≠w := by intro same; subst b; exact (order.targets_seen a w old) unseen
      have aOriginal : a∈state.stk := (List.mem_cons.mp aActive).resolve_left outside
      have bOriginal : b∈state.stk := (List.mem_cons.mp bActive).resolve_left notFresh
      rw [lowOld a outside,indexOld b notFresh]
      exact order.edge_minimum a aOriginal b bOriginal old
    · rw [aSame,bSame,lowOld v different,indexNew]
      obtain ⟨a,active,same,bound⟩ := low.witness v (work ▸ List.mem_cons_self ..)
      have lower : state.low v≤state.index v := by rw [same];exact bound
      exact Nat.le_trans lower (Nat.le_of_lt (valid.index_bound v))
  · intro b member notWork
    have outside : b≠w := fun same => notWork (same ▸ (List.mem_cons_self ..))
    have oldNotWork : b∉state.work := fun live => notWork (List.mem_cons_of_mem w live)
    have notTop : b≠v := fun same => oldNotWork (same ▸ (work ▸ List.mem_cons_self ..))
    have oldActive : b∈state.stk := (List.mem_cons.mp member).resolve_left outside
    change validHeaderSourceTarjanSet consumed.rem w (validHeaderSourceSCCRemRow mask n w.val) b=0
    simp only [validHeaderSourceTarjanSet,ite_eq_right outside,consumed,validHeaderSourceTarjanConsume,ite_eq_right notTop]
    exact order.settled_zero b oldActive oldNotWork

theorem valid_header_source_tarjan_order_ENTIRE_consume_back_edge {n : Nat}
    (mask : Nat) (state : ValidHeaderSourceTarjanState n) (v w : Fin n) (parents : List (Fin n))
    (valid : ValidHeaderSourceTarjanStackInvariant state) (order : ValidHeaderSourceTarjanOrderInvariant mask state)
    (work : state.work=v::parents) (positive : state.rem v≠0)
    (chosen : w.val=validHeaderSourceNeighborIndex (state.rem v)) (seen : state.index w≠0) :
    ValidHeaderSourceTarjanOrderInvariant mask (validHeaderSourceTarjanBackEdge (validHeaderSourceTarjanConsume state v) v w) := by
  let consumed := validHeaderSourceTarjanConsume state v
  let next := validHeaderSourceTarjanBackEdge consumed v w
  have consumeValid := valid_header_source_tarjan_consume_ENTIRE_native_invariants state v valid positive
  obtain ⟨indexSame,remSame,stackSame,workSame,outSame⟩ := valid_header_source_tarjan_back_edge_ENTIRE_stored_fields consumed v w
  have outOld : next.out=state.out := outSame
  have pullback : ∀ a b, ValidHeaderSourceTarjanProcessedEdge mask next a b →
      ValidHeaderSourceTarjanProcessedEdge mask state a b ∨ (a=v ∧ b=w) := by
    intro a b processed
    apply valid_header_source_tarjan_consume_ENTIRE_processed_edge_split mask state v w a b positive chosen
    simpa only [next,ValidHeaderSourceTarjanProcessedEdge,indexSame,remSame] using processed
  change ValidHeaderSourceTarjanOrderInvariant mask next
  refine ⟨?_,?_,valid_header_source_tarjan_frame_ENTIRE_back_edge consumed v w parents consumeValid order.frame_minimum work,?_,?_,?_⟩
  · intro a b processed
    rw [indexSame]
    rcases pullback a b processed with old | ⟨aSame,bSame⟩
    · exact order.targets_seen a b old
    · rw [bSame]; exact seen
  · intro a aActive b bActive processed
    rw [stackSame] at aActive bActive
    rw [indexSame]
    rcases pullback a b processed with old | ⟨aSame,bSame⟩
    · exact Nat.le_trans (valid_header_source_tarjan_back_edge_low_ENTIRE_decreases consumed v w a)
        (order.edge_minimum a aActive b bActive old)
    · rw [aSame,bSame]
      have active : consumed.onstk w=true := (valid.active_exact w).mpr (bSame ▸ bActive)
      exact valid_header_source_tarjan_back_edge_low_ENTIRE_active_target_bound consumed v w active
  · intro b active notWork
    rw [stackSame] at active
    rw [workSame] at notWork
    have notTop : b≠v := fun same => notWork (same ▸ (work ▸ List.mem_cons_self ..))
    rw [remSame]
    change (if b=v then validHeaderSourceNeighborNext (state.rem v) else state.rem b)=0
    rw [ite_eq_right notTop]
    exact order.settled_zero b active notWork
  · simpa only [ValidHeaderSourceTarjanEmitted,outOld] using order.completed_closed
  · rw [outSame]; exact order.output_order

theorem valid_header_source_tarjan_while_ENTIRE_order_invariant {n : Nat}
    (mask : Nat) (state next : ValidHeaderSourceTarjanState n) (running : Bool)
    (valid : ValidHeaderSourceTarjanStackInvariant state) (pop : ValidHeaderSourceTarjanPopulationInvariant state)
    (low : ValidHeaderSourceTarjanLowInvariant state) (order : ValidHeaderSourceTarjanOrderInvariant mask state)
    (step : validHeaderSourceTarjanWhileStep mask state=some (running,next)) :
    ValidHeaderSourceTarjanOrderInvariant mask next := by
  cases work : state.work with
  | nil =>
      have actual : validHeaderSourceTarjanWhileStep mask state=some (false,state) := by
        simp only [validHeaderSourceTarjanWhileStep,work]
      have same : state=next := congrArg Prod.snd (Option.some.inj (actual.symm.trans step))
      exact same ▸ order
  | cons v parents =>
      by_cases exhausted : state.rem v=0
      · obtain ⟨result,finish,invariant⟩ := valid_header_source_tarjan_order_ENTIRE_finish mask state v parents valid pop order work exhausted
        have actualFinish : validHeaderSourceTarjanFinishFrom state v parents=some result := by
          simpa only [validHeaderSourceTarjanFinishStep,work,ite_eq_left exhausted] using finish
        have actual : validHeaderSourceTarjanWhileStep mask state=some (true,result) := by
          simp only [validHeaderSourceTarjanWhileStep,work,ite_eq_left exhausted,actualFinish,Option.map_some]
        have same : result=next := congrArg Prod.snd (Option.some.inj (actual.symm.trans step))
        exact same ▸ invariant
      · simp only [validHeaderSourceTarjanWhileStep,work,ite_eq_right exhausted] at step
        split at step
        · rename_i inside
          let w : Fin n := ⟨validHeaderSourceNeighborIndex (state.rem v),inside⟩
          let consumed := validHeaderSourceTarjanConsume state v
          change (if consumed.index w=0 then some (true,validHeaderSourceTarjanDiscover mask consumed w)
            else some (true,validHeaderSourceTarjanBackEdge consumed v w))=some (running,next) at step
          by_cases unseen : consumed.index w=0
          · rw [ite_eq_left unseen] at step
            have same : validHeaderSourceTarjanDiscover mask consumed w=next := congrArg Prod.snd (Option.some.inj step)
            exact same ▸ valid_header_source_tarjan_order_ENTIRE_consume_discover mask state v w parents valid low order work exhausted rfl unseen
          · rw [ite_eq_right unseen] at step
            have same : validHeaderSourceTarjanBackEdge consumed v w=next := congrArg Prod.snd (Option.some.inj step)
            exact same ▸ valid_header_source_tarjan_order_ENTIRE_consume_back_edge mask state v w parents valid order work exhausted rfl unseen
        · cases step

theorem valid_header_source_tarjan_reachable_ENTIRE_order_invariant {mask n : Nat}
    {roots : List (Fin n)} {state : ValidHeaderSourceTarjanState n}
    (trace : ValidHeaderSourceTarjanReachable mask n roots state) : ValidHeaderSourceTarjanOrderInvariant mask state := by
  induction trace with
  | initial => exact valid_header_source_tarjan_order_ENTIRE_initial mask n
  | root v roots state prior idle ih =>
      rw [validHeaderSourceTarjanRootStep]
      split
      · rename_i unseen
        exact valid_header_source_tarjan_order_ENTIRE_root_discovery mask state v
          (valid_header_source_tarjan_reachable_ENTIRE_native_invariants prior) ih unseen
      · exact ih
  | body roots state next prior step ih =>
      exact valid_header_source_tarjan_while_ENTIRE_order_invariant mask state next true
        (valid_header_source_tarjan_reachable_ENTIRE_native_invariants prior)
        (valid_header_source_tarjan_reachable_ENTIRE_population_invariant prior)
        (valid_header_source_tarjan_reachable_ENTIRE_low_invariant prior) ih step

def validHeaderSourceTarjanOutputOwner {n : Nat} (output : List Nat) (v : Fin n) : Nat :=
  output.findIdx (fun c => c.testBit v.val)

theorem valid_header_source_tarjan_output_owner_ENTIRE_inside {n : Nat} (output : List Nat)
    (cover : ∀ v : Fin n, ∃ c∈output,c.testBit v.val=true) (v : Fin n) :
    validHeaderSourceTarjanOutputOwner output v<output.length :=
  List.findIdx_lt_length_of_exists (cover v)

theorem valid_header_source_tarjan_output_owner_ENTIRE_selected {n : Nat} (output : List Nat) (v : Fin n)
    (inside : validHeaderSourceTarjanOutputOwner output v<output.length) :
    (output[validHeaderSourceTarjanOutputOwner output v]'inside).testBit v.val=true :=
  List.findIdx_getElem (p:=fun c : Nat => c.testBit v.val) (xs:=output) (w:=inside)

theorem valid_header_source_tarjan_output_owner_ENTIRE_edge_order {n : Nat}
    (output : List Nat) (E : Fin n → Fin n → Prop)
    (cover : ∀ v : Fin n, ∃ c∈output,c.testBit v.val=true)
    (order : output.Pairwise (fun c d => ∀ a b : Fin n, c.testBit a.val=true → d.testBit b.val=true → ¬E a b))
    (a b : Fin n) (edge : E a b) :
    validHeaderSourceTarjanOutputOwner output b≤validHeaderSourceTarjanOutputOwner output a := by
  have aInside := valid_header_source_tarjan_output_owner_ENTIRE_inside output cover a
  have bInside := valid_header_source_tarjan_output_owner_ENTIRE_inside output cover b
  have aSelected := valid_header_source_tarjan_output_owner_ENTIRE_selected output a aInside
  have bSelected := valid_header_source_tarjan_output_owner_ENTIRE_selected output b bInside
  by_cases increasing : validHeaderSourceTarjanOutputOwner output a<validHeaderSourceTarjanOutputOwner output b
  · have forbidden := (List.pairwise_iff_getElem.mp order) _ _ aInside bInside increasing a b aSelected bSelected
    exact False.elim (forbidden edge)
  · omega

theorem valid_header_source_tarjan_output_owner_ENTIRE_reach_order {n : Nat}
    (output : List Nat) (E : Fin n → Fin n → Prop)
    (cover : ∀ v : Fin n, ∃ c∈output,c.testBit v.val=true)
    (order : output.Pairwise (fun c d => ∀ a b : Fin n, c.testBit a.val=true → d.testBit b.val=true → ¬E a b))
    {a b : Fin n} (path : Reach E a b) :
    validHeaderSourceTarjanOutputOwner output b≤validHeaderSourceTarjanOutputOwner output a := by
  induction path with
  | refl => exact Nat.le_refl _
  | @tail x y previous edge ih =>
      exact Nat.le_trans (valid_header_source_tarjan_output_owner_ENTIRE_edge_order output E cover order x y edge) ih

theorem valid_header_source_tarjan_query_ENTIRE_original_SCC_iff_and_reverse_topological_order (mask n : Nat) :
    ∃ output, validHeaderSourceTarjanMaskQuery mask n=some output ∧ output.Nodup ∧
      (∀ comp, comp∈output → comp≠0 ∧ comp<2^n) ∧
      output.Pairwise (fun c d => ∀ v : Fin n, c.testBit v.val=true → d.testBit v.val=false) ∧
      (∀ v : Fin n, ∃ comp∈output,comp.testBit v.val=true) ∧
      output.Pairwise (fun c d => ∀ a b : Fin n, c.testBit a.val=true → d.testBit b.val=true →
        ¬validHeaderSourceTarjanEdges mask n a b) ∧
      (∀ a b : Fin n, SameSCC (validHeaderSourceTarjanEdges mask n) a b ↔
        ∃ comp∈output,comp.testBit a.val=true ∧ comp.testBit b.val=true) := by
  obtain ⟨final,run,_,reached,_,_⟩ := valid_header_source_tarjan_query_ENTIRE_native_terminating_trace mask n
  obtain ⟨output,query,unique,bounds,disjoint,cover,sound⟩ := valid_header_source_tarjan_query_ENTIRE_original_SCC_soundness mask n
  have same : output=final.out := Option.some.inj (query.symm.trans run)
  have nativeOrder := (valid_header_source_tarjan_reachable_ENTIRE_order_invariant reached).output_order
  rw [←same] at nativeOrder
  refine ⟨output,query,unique,bounds,disjoint,cover,nativeOrder,?_⟩
  intro a b
  constructor
  · intro connected
    have forward := valid_header_source_tarjan_output_owner_ENTIRE_reach_order output _ cover nativeOrder connected.1
    have backward := valid_header_source_tarjan_output_owner_ENTIRE_reach_order output _ cover nativeOrder connected.2
    have equal : validHeaderSourceTarjanOutputOwner output a=validHeaderSourceTarjanOutputOwner output b := by omega
    have aInside := valid_header_source_tarjan_output_owner_ENTIRE_inside output cover a
    have bInside := valid_header_source_tarjan_output_owner_ENTIRE_inside output cover b
    refine ⟨output[validHeaderSourceTarjanOutputOwner output a]'aInside,List.getElem_mem aInside,
      valid_header_source_tarjan_output_owner_ENTIRE_selected output a aInside,?_⟩
    simpa only [equal] using valid_header_source_tarjan_output_owner_ENTIRE_selected output b bInside
  · rintro ⟨comp,member,aBit,bBit⟩
    exact sound comp member a b aBit bBit

theorem valid_header_source_tarjan_query_ENTIRE_BOTH_original_SCC_program_port (n : Nat) (loops : Bool)
    (graph : ValidHeaderSourceModeGraphs n loops) :
    let mask := validHeaderSourceModeGraphMask n loops graph
    ∃ output, validHeaderSourceTarjanMaskQuery mask n=some output ∧ output.Nodup ∧
      (∀ comp, comp∈output → comp≠0 ∧ comp<2^n) ∧
      output.Pairwise (fun c d => ∀ v : Fin n, c.testBit v.val=true → d.testBit v.val=false) ∧
      (∀ v : Fin n, ∃ comp∈output,comp.testBit v.val=true) ∧
      output.Pairwise (fun c d => ∀ a b : Fin n, c.testBit a.val=true → d.testBit b.val=true →
        ¬validHeaderSourceModeGraphRelation n loops graph a b) ∧
      (∀ a b : Fin n, SameSCC (validHeaderSourceModeGraphRelation n loops graph) a b ↔
        ∃ comp∈output,comp.testBit a.val=true ∧ comp.testBit b.val=true) ∧
      (∀ a b : Fin n, ((validHeaderSourceRows mask n).getD a.val 0).testBit b.val=
        validHeaderSourceModeGraphMatrix n loops graph a b) ∧
      ∃ final, output=final.out ∧
        ValidHeaderSourceTarjanTerminatingTrace mask n (finListing n).elements (validHeaderSourceTarjanInitial n) final ∧
        final.work=[] ∧ final.stk=[] ∧ (∀ v, final.index v≠0) ∧ (∀ v, final.onstk v=false) := by
  dsimp only
  obtain ⟨output,query,unique,bounds,disjoint,cover,order,scc⟩ :=
    valid_header_source_tarjan_query_ENTIRE_original_SCC_iff_and_reverse_topological_order
      (validHeaderSourceModeGraphMask n loops graph) n
  obtain ⟨old,oldQuery,_,_,_,_,rows,execution⟩ :=
    valid_header_source_tarjan_query_ENTIRE_BOTH_original_graph_vertex_partition n loops graph
  have aligned : old=output := Option.some.inj (oldQuery.symm.trans query)
  rw [aligned] at execution
  refine ⟨output,query,unique,bounds,disjoint,cover,?_,?_,rows,execution⟩
  · apply order.imp
    intro c d noForward a b aBit bBit edge
    exact noForward a b aBit bBit
      ((valid_header_source_tarjan_edges_ENTIRE_BOTH_original_relations n loops graph a b).mpr edge)
  · intro a b
    have forward : ∀ a b, validHeaderSourceTarjanEdges (validHeaderSourceModeGraphMask n loops graph) n a b →
        validHeaderSourceModeGraphRelation n loops graph a b :=
      fun a b edge => (valid_header_source_tarjan_edges_ENTIRE_BOTH_original_relations n loops graph a b).mp edge
    have backward : ∀ a b, validHeaderSourceModeGraphRelation n loops graph a b →
        validHeaderSourceTarjanEdges (validHeaderSourceModeGraphMask n loops graph) n a b :=
      fun a b edge => (valid_header_source_tarjan_edges_ENTIRE_BOTH_original_relations n loops graph a b).mpr edge
    constructor
    · intro connected
      exact (scc a b).mp ⟨reach_mono backward connected.1,reach_mono backward connected.2⟩
    · intro member
      have connected := (scc a b).mpr member
      exact ⟨reach_mono forward connected.1,reach_mono forward connected.2⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal

/-- Dictionary key order and exact extensional Python sets. pred y x is
membership of x in the actual pred[y] set. Inactive rows encode deletion. -/
structure ValidHeaderSourceReductionState (n : Nat) where
  alive : List (Fin n)
  g : Fin n → Fin n → Bool
  pred : Fin n → Fin n → Bool

def validHeaderSourceReductionWriteG {n : Nat} (state : ValidHeaderSourceReductionState n)
    (x y : Fin n) (value : Bool) : ValidHeaderSourceReductionState n :=
  {state with g:=validHeaderSourceTarjanSet state.g x (validHeaderSourceTarjanSet (state.g x) y value)}

def validHeaderSourceReductionWritePred {n : Nat} (state : ValidHeaderSourceReductionState n)
    (y x : Fin n) (value : Bool) : ValidHeaderSourceReductionState n :=
  {state with pred:=validHeaderSourceTarjanSet state.pred y (validHeaderSourceTarjanSet (state.pred y) x value)}

/-- Literal body of for w in g[v]: discard v from pred[w], then, if w!=p,
insert w into g[p] and p into pred[w]. -/
def validHeaderSourceReductionTargetStep {n : Nat} (state : ValidHeaderSourceReductionState n)
    (p v w : Fin n) : ValidHeaderSourceReductionState n :=
  let cleared := validHeaderSourceReductionWritePred state w v false
  if w=p then cleared else
    validHeaderSourceReductionWritePred (validHeaderSourceReductionWriteG cleared p w true) w p true

def validHeaderSourceReductionTargets {n : Nat} (state : ValidHeaderSourceReductionState n)
    (p v : Fin n) (targets : List (Fin n)) : ValidHeaderSourceReductionState n :=
  targets.foldl (fun current w => validHeaderSourceReductionTargetStep current p v w) state

/-- Literal complete contraction, including source discard before the
target loop and the two dictionary-key deletions after it. -/
def validHeaderSourceReductionContract {n : Nat} (state : ValidHeaderSourceReductionState n)
    (p v : Fin n) (targets : List (Fin n)) : ValidHeaderSourceReductionState n :=
  let cleared := validHeaderSourceReductionWriteG state p v false
  let moved := validHeaderSourceReductionTargets cleared p v targets
  {moved with
    alive:=state.alive.filter (fun x => decide (x≠v))
    g:=validHeaderSourceTarjanSet moved.g v (fun _ => false)
    pred:=validHeaderSourceTarjanSet moved.pred v (fun _ => false)}

theorem valid_header_source_reduction_target_ENTIRE_g_cell {n : Nat}
    (state : ValidHeaderSourceReductionState n) (p v w x y : Fin n) :
    (validHeaderSourceReductionTargetStep state p v w).g x y=
      if x=p ∧ y=w ∧ y≠p then true else state.g x y := by
  by_cases same : w=p <;> by_cases row : x=p <;> by_cases column : y=w <;>
    simp_all [validHeaderSourceReductionTargetStep,validHeaderSourceReductionWriteG,
      validHeaderSourceReductionWritePred,validHeaderSourceTarjanSet]

theorem valid_header_source_reduction_target_ENTIRE_pred_cell {n : Nat}
    (state : ValidHeaderSourceReductionState n) (p v w x y : Fin n) :
    (validHeaderSourceReductionTargetStep state p v w).pred y x=
      if y=w then (if x=p ∧ y≠p then true else if x=v then false else state.pred y x) else state.pred y x := by
  by_cases same : w=p <;> by_cases row : y=w <;> by_cases column : x=p <;> by_cases removed : x=v <;>
    simp_all [validHeaderSourceReductionTargetStep,validHeaderSourceReductionWriteG,
      validHeaderSourceReductionWritePred,validHeaderSourceTarjanSet]

theorem valid_header_source_reduction_targets_ENTIRE_g_cells {n : Nat}
    (state : ValidHeaderSourceReductionState n) (p v : Fin n) (targets : List (Fin n)) (x y : Fin n) :
    (validHeaderSourceReductionTargets state p v targets).g x y=
      if x=p ∧ y∈targets ∧ y≠p then true else state.g x y := by
  induction targets generalizing state with
  | nil => simp [validHeaderSourceReductionTargets]
  | cons w rest ih =>
      change (validHeaderSourceReductionTargets (validHeaderSourceReductionTargetStep state p v w) p v rest).g x y=_
      rw [ih,valid_header_source_reduction_target_ENTIRE_g_cell]
      by_cases row : x=p <;> by_cases member : y∈rest <;> by_cases column : y=w <;> by_cases self : y=p <;>
        simp_all

theorem valid_header_source_reduction_targets_ENTIRE_pred_cells {n : Nat}
    (state : ValidHeaderSourceReductionState n) (p v : Fin n) (targets : List (Fin n)) (x y : Fin n) :
    (validHeaderSourceReductionTargets state p v targets).pred y x=
      if y∈targets then (if x=p ∧ y≠p then true else if x=v then false else state.pred y x) else state.pred y x := by
  induction targets generalizing state with
  | nil => simp [validHeaderSourceReductionTargets]
  | cons w rest ih =>
      change (validHeaderSourceReductionTargets (validHeaderSourceReductionTargetStep state p v w) p v rest).pred y x=_
      rw [ih,valid_header_source_reduction_target_ENTIRE_pred_cell]
      by_cases row : x=p <;> by_cases member : y∈rest <;> by_cases column : y=w <;>
        by_cases self : y=p <;> by_cases removed : x=v <;> simp_all

theorem valid_header_source_reduction_targets_ENTIRE_dictionary_keys {n : Nat}
    (state : ValidHeaderSourceReductionState n) (p v : Fin n) (targets : List (Fin n)) :
    (validHeaderSourceReductionTargets state p v targets).alive=state.alive := by
  induction targets generalizing state with
  | nil => rfl
  | cons w rest ih =>
      change (validHeaderSourceReductionTargets (validHeaderSourceReductionTargetStep state p v w) p v rest).alive=_
      rw [ih,validHeaderSourceReductionTargetStep]
      split <;> rfl

theorem valid_header_source_reduction_contract_ENTIRE_raw_g_cells {n : Nat}
    (state : ValidHeaderSourceReductionState n) (p v : Fin n) (targets : List (Fin n)) (x y : Fin n) :
    (validHeaderSourceReductionContract state p v targets).g x y=
      if x=v then false else if x=p ∧ y∈targets ∧ y≠p then true
      else if x=p ∧ y=v then false else state.g x y := by
  by_cases removed : x=v
  · simp [validHeaderSourceReductionContract,validHeaderSourceTarjanSet,removed]
  · simp only [validHeaderSourceReductionContract,validHeaderSourceTarjanSet,ite_eq_right removed]
    rw [valid_header_source_reduction_targets_ENTIRE_g_cells]
    by_cases row : x=p <;> by_cases column : y=v <;>
      simp_all [validHeaderSourceReductionWriteG,validHeaderSourceTarjanSet]

theorem valid_header_source_reduction_contract_ENTIRE_raw_pred_cells {n : Nat}
    (state : ValidHeaderSourceReductionState n) (p v : Fin n) (targets : List (Fin n)) (x y : Fin n) :
    (validHeaderSourceReductionContract state p v targets).pred y x=
      if y=v then false else
      if y∈targets then (if x=p ∧ y≠p then true else if x=v then false else state.pred y x) else state.pred y x := by
  by_cases removed : y=v
  · simp [validHeaderSourceReductionContract,validHeaderSourceTarjanSet,removed]
  · simp only [validHeaderSourceReductionContract,validHeaderSourceTarjanSet,ite_eq_right removed]
    rw [valid_header_source_reduction_targets_ENTIRE_pred_cells]
    rfl

structure ValidHeaderSourceReductionInvariant {n : Nat} (state : ValidHeaderSourceReductionState n) (root : Fin n) : Prop where
  keys_unique : state.alive.Nodup
  entry_alive : root∈state.alive
  edge_keys : ∀ x y, state.g x y=true → x∈state.alive ∧ y∈state.alive
  inverse : ∀ x y, state.pred y x=state.g x y
  loopless : ∀ x, state.g x x=false

def ValidHeaderSourceReductionPredecessor {n : Nat} (state : ValidHeaderSourceReductionState n) (p v : Fin n) : Prop :=
  state.g p v=true ∧ ∀ x, state.g x v=true → x=p

def validHeaderSourceReductionPredecessors {n : Nat} (state : ValidHeaderSourceReductionState n) (v : Fin n) : List (Fin n) :=
  state.alive.filter (fun x => state.pred v x)

def ValidHeaderSourceReductionEligible {n : Nat} (state : ValidHeaderSourceReductionState n) (root v : Fin n) : Prop :=
  v∈state.alive ∧ v≠root ∧ (validHeaderSourceReductionPredecessors state v).length=1

theorem valid_header_source_reduction_eligible_ENTIRE_actual_singleton {n : Nat}
    (state : ValidHeaderSourceReductionState n) (root v : Fin n)
    (valid : ValidHeaderSourceReductionInvariant state root) (eligible : ValidHeaderSourceReductionEligible state root v) :
    ∃ p, validHeaderSourceReductionPredecessors state v=[p] ∧ p∈state.alive ∧ p≠v ∧
      ValidHeaderSourceReductionPredecessor state p v := by
  obtain ⟨p,single⟩ := List.length_eq_one_iff.mp eligible.2.2
  have member : p∈validHeaderSourceReductionPredecessors state v := single ▸ List.mem_singleton.mpr rfl
  have selected := List.mem_filter.mp member
  have edge : state.g p v=true := (valid.inverse p v) ▸ selected.2
  have different : p≠v := by
    intro same; subst p
    rw [valid.loopless] at edge
    exact Bool.false_ne_true edge
  refine ⟨p,single,selected.1,different,edge,?_⟩
  intro x incoming
  have alive := (valid.edge_keys x v incoming).1
  have present : x∈validHeaderSourceReductionPredecessors state v :=
    List.mem_filter.mpr ⟨alive,(valid.inverse x v).symm ▸ incoming⟩
  rw [single,List.mem_singleton] at present
  exact present

theorem valid_header_source_reduction_contract_ENTIRE_canonical_g_cells {n : Nat}
    (state : ValidHeaderSourceReductionState n) (root p v : Fin n) (targets : List (Fin n))
    (valid : ValidHeaderSourceReductionInvariant state root) (pred : ValidHeaderSourceReductionPredecessor state p v)
    (complete : ∀ y, y∈targets ↔ state.g v y=true) (x y : Fin n) :
    (validHeaderSourceReductionContract state p v targets).g x y=
      if x=v ∨ y=v then false else
        state.g x y || (decide (x=p) && decide (y≠p) && state.g v y) := by
  have noLoop : v∉targets := by
    intro member
    have bit := (complete v).mp member
    rw [valid.loopless] at bit
    exact Bool.false_ne_true bit
  have absent : ∀ a, a≠p → state.g a v=false := by
    intro a different
    apply Bool.eq_false_iff.mpr
    intro incoming
    exact different (pred.2 a incoming)
  rw [valid_header_source_reduction_contract_ENTIRE_raw_g_cells]
  by_cases removed : x=v <;> by_cases column : y=v <;> by_cases row : x=p <;>
    by_cases self : y=p <;> by_cases chosen : y∈targets <;>
    have memiff := complete y <;> simp_all

theorem valid_header_source_reduction_contract_ENTIRE_dual_adjacency {n : Nat}
    (state : ValidHeaderSourceReductionState n) (root p v : Fin n) (targets : List (Fin n))
    (valid : ValidHeaderSourceReductionInvariant state root) (pred : ValidHeaderSourceReductionPredecessor state p v)
    (complete : ∀ y, y∈targets ↔ state.g v y=true) :
    ∀ x y, (validHeaderSourceReductionContract state p v targets).pred y x=
      (validHeaderSourceReductionContract state p v targets).g x y := by
  intro x y
  have different : p≠v := by
    intro same; subst p
    have bit := pred.1
    rw [valid.loopless] at bit
    exact Bool.false_ne_true bit
  rw [valid_header_source_reduction_contract_ENTIRE_raw_pred_cells,
    valid_header_source_reduction_contract_ENTIRE_canonical_g_cells state root p v targets valid pred complete,valid.inverse]
  by_cases removed : x=v <;> by_cases column : y=v <;> by_cases row : x=p <;>
    by_cases self : y=p <;> by_cases chosen : y∈targets <;>
    have memiff := complete y <;> simp_all

theorem valid_header_source_reduction_state_ENTIRE_ext {n : Nat}
    (first second : ValidHeaderSourceReductionState n) (keys : first.alive=second.alive)
    (g : ∀ x y, first.g x y=second.g x y) (pred : ∀ y x, first.pred y x=second.pred y x) : first=second := by
  have gEqual : first.g=second.g := funext (fun x => funext (g x))
  have predEqual : first.pred=second.pred := funext (fun y => funext (pred y))
  cases first
  cases second
  cases keys
  cases gEqual
  cases predEqual
  rfl

theorem valid_header_source_reduction_contract_ENTIRE_any_set_iteration_order {n : Nat}
    (state : ValidHeaderSourceReductionState n) (p v : Fin n) (first second : List (Fin n))
    (same : ∀ y, y∈first ↔ y∈second) :
    validHeaderSourceReductionContract state p v first=validHeaderSourceReductionContract state p v second := by
  apply valid_header_source_reduction_state_ENTIRE_ext
  · rfl
  · intro x y
    simp only [valid_header_source_reduction_contract_ENTIRE_raw_g_cells,same]
  · intro y x
    simp only [valid_header_source_reduction_contract_ENTIRE_raw_pred_cells,same]

theorem valid_header_source_reduction_targets_ENTIRE_iterated_row_frozen {n : Nat}
    (state : ValidHeaderSourceReductionState n) (p v : Fin n) (targets : List (Fin n)) (different : p≠v) :
    (validHeaderSourceReductionTargets (validHeaderSourceReductionWriteG state p v false) p v targets).g v=state.g v := by
  funext y
  rw [valid_header_source_reduction_targets_ENTIRE_g_cells]
  simp only [Ne.symm different,false_and,ite_false,validHeaderSourceReductionWriteG,validHeaderSourceTarjanSet]

theorem valid_header_source_reduction_contract_ENTIRE_g_arc {n : Nat}
    (state : ValidHeaderSourceReductionState n) (root p v : Fin n) (targets : List (Fin n))
    (valid : ValidHeaderSourceReductionInvariant state root) (pred : ValidHeaderSourceReductionPredecessor state p v)
    (complete : ∀ y, y∈targets ↔ state.g v y=true) (x y : Fin n) :
    (validHeaderSourceReductionContract state p v targets).g x y=true ↔
      x≠v ∧ y≠v ∧ (state.g x y=true ∨ (x=p ∧ y≠p ∧ state.g v y=true)) := by
  rw [valid_header_source_reduction_contract_ENTIRE_canonical_g_cells state root p v targets valid pred complete]
  by_cases row : x=v <;> by_cases column : y=v <;> simp_all [and_assoc]

theorem valid_header_source_reduction_contract_ENTIRE_invariant {n : Nat}
    (state : ValidHeaderSourceReductionState n) (root p v : Fin n) (targets : List (Fin n))
    (valid : ValidHeaderSourceReductionInvariant state root) (pred : ValidHeaderSourceReductionPredecessor state p v)
    (notEntry : v≠root) (complete : ∀ y, y∈targets ↔ state.g v y=true) :
    ValidHeaderSourceReductionInvariant (validHeaderSourceReductionContract state p v targets) root := by
  constructor
  · exact valid.keys_unique.filter _
  · exact List.mem_filter.mpr ⟨valid.entry_alive,decide_eq_true (Ne.symm notEntry)⟩
  · intro x y edge
    obtain ⟨xSafe,ySafe,original⟩ := (valid_header_source_reduction_contract_ENTIRE_g_arc state root p v targets valid pred complete x y).mp edge
    have keys : x∈state.alive ∧ y∈state.alive := by
      rcases original with old | ⟨same,_,moved⟩
      · exact valid.edge_keys x y old
      · subst x
        exact ⟨(valid.edge_keys p v pred.1).1,(valid.edge_keys v y moved).2⟩
    exact ⟨List.mem_filter.mpr ⟨keys.1,decide_eq_true xSafe⟩,List.mem_filter.mpr ⟨keys.2,decide_eq_true ySafe⟩⟩
  · exact valid_header_source_reduction_contract_ENTIRE_dual_adjacency state root p v targets valid pred complete
  · intro x
    apply Bool.eq_false_iff.mpr
    intro bit
    obtain ⟨_,_,original⟩ := (valid_header_source_reduction_contract_ENTIRE_g_arc state root p v targets valid pred complete x x).mp bit
    rcases original with old | ⟨same,different,_⟩
    · rw [valid.loopless] at old
      exact Bool.false_ne_true old
    · exact different same

theorem valid_header_source_reduction_contract_ENTIRE_literal_key_delete {n : Nat}
    (state : ValidHeaderSourceReductionState n) (root p v : Fin n) (targets : List (Fin n))
    (valid : ValidHeaderSourceReductionInvariant state root) :
    (validHeaderSourceReductionContract state p v targets).alive=state.alive.erase v := by
  have predicate : (fun x : Fin n => decide (x≠v))=(fun x : Fin n => x != v) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,bne_iff_ne]
  change state.alive.filter (fun x => decide (x≠v))=state.alive.erase v
  rw [valid.keys_unique.erase_eq_filter,predicate]

abbrev ValidHeaderSourceReductionVertex {n : Nat} (state : ValidHeaderSourceReductionState n) :=
  {x : Fin n // x∈state.alive}

def validHeaderSourceReductionEdges {n : Nat} (state : ValidHeaderSourceReductionState n)
    (a b : ValidHeaderSourceReductionVertex state) : Prop := state.g a.val b.val=true

theorem valid_header_source_reduction_contract_ENTIRE_original_T2_relation
    {V : Type} (E : V → V → Prop) (p v : V) (different : p≠v) (unique : ∀ x, E x v → x=p)
    (a b : Survivors v) :
    withoutLoops (contractRelation E p v different) a b ↔
      a.val≠b.val ∧ (E a.val b.val ∨ (a.val=p ∧ E v b.val)) := by
  classical
  constructor
  · rintro ⟨nonself,x,y,edge,xMap,yMap⟩
    have notSame : a.val≠b.val := fun same => nonself (Subtype.ext same)
    refine ⟨notSame,?_⟩
    by_cases removedTarget : y=v
    · subst y
      have parent : x=p := unique x edge
      subst x
      have aParent : a.val=p := by simpa [mergeMap,different] using (congrArg Subtype.val xMap).symm
      have bParent : b.val=p := by simpa [mergeMap] using (congrArg Subtype.val yMap).symm
      exact False.elim (notSame (aParent.trans bParent.symm))
    · have yValue : y=b.val := by simpa [mergeMap,removedTarget] using congrArg Subtype.val yMap
      by_cases removedSource : x=v
      · subst x
        have aParent : a.val=p := by simpa [mergeMap] using (congrArg Subtype.val xMap).symm
        exact Or.inr ⟨aParent,yValue ▸ edge⟩
      · have xValue : x=a.val := by simpa [mergeMap,removedSource] using congrArg Subtype.val xMap
        exact Or.inl (xValue ▸ yValue ▸ edge)
  · rintro ⟨nonself,original | ⟨parent,original⟩⟩
    · refine ⟨(fun same => nonself (congrArg Subtype.val same)),a.val,b.val,original,?_,?_⟩
      · exact mergeMap_survivor p v different a
      · exact mergeMap_survivor p v different b
    · refine ⟨(fun same => nonself (congrArg Subtype.val same)),v,b.val,original,?_,?_⟩
      · rw [mergeMap_removed]
        exact Subtype.ext parent.symm
      · exact mergeMap_survivor p v different b

def validHeaderSourceReductionSurvivorLabels {n : Nat} (state : ValidHeaderSourceReductionState n)
    (p v : Fin n) (targets : List (Fin n)) (member : v∈state.alive) :
    LabelIso (ValidHeaderSourceReductionVertex (validHeaderSourceReductionContract state p v targets))
      (Survivors (⟨v,member⟩ : ValidHeaderSourceReductionVertex state)) where
  forward := fun x =>
    ⟨⟨x.val,(List.mem_filter.mp x.property).1⟩,fun same =>
      (of_decide_eq_true (List.mem_filter.mp x.property).2) (congrArg Subtype.val same)⟩
  backward := fun x => ⟨x.val.val,List.mem_filter.mpr ⟨x.val.property,decide_eq_true
    (fun same => x.property (Subtype.ext same))⟩⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => Subtype.ext (Subtype.ext rfl)

theorem valid_header_source_reduction_contract_ENTIRE_physical_survivor_inverses {n : Nat}
    (state : ValidHeaderSourceReductionState n) (p v : Fin n) (targets : List (Fin n)) (member : v∈state.alive) :
    (∀ x, ((validHeaderSourceReductionSurvivorLabels state p v targets member).forward x).val.val=x.val) ∧
    (∀ x, ((validHeaderSourceReductionSurvivorLabels state p v targets member).backward x).val=x.val.val) := by
  exact ⟨fun _ => rfl,fun _ => rfl⟩

def validHeaderSourceReductionContractGraphIso {n : Nat}
    (state : ValidHeaderSourceReductionState n) (root p v : Fin n) (targets : List (Fin n))
    (valid : ValidHeaderSourceReductionInvariant state root) (pred : ValidHeaderSourceReductionPredecessor state p v)
    (different : p≠v) (complete : ∀ y, y∈targets ↔ state.g v y=true) :
    GraphIso (validHeaderSourceReductionEdges (validHeaderSourceReductionContract state p v targets))
      (withoutLoops (contractRelation (validHeaderSourceReductionEdges state)
        ⟨p,(valid.edge_keys p v pred.1).1⟩ ⟨v,(valid.edge_keys p v pred.1).2⟩
        (fun same => different (congrArg Subtype.val same)))) where
  forward := (validHeaderSourceReductionSurvivorLabels state p v targets (valid.edge_keys p v pred.1).2).forward
  backward := (validHeaderSourceReductionSurvivorLabels state p v targets (valid.edge_keys p v pred.1).2).backward
  left_inverse := (validHeaderSourceReductionSurvivorLabels state p v targets (valid.edge_keys p v pred.1).2).left_inverse
  right_inverse := (validHeaderSourceReductionSurvivorLabels state p v targets (valid.edge_keys p v pred.1).2).right_inverse
  edge_iff := by
    intro a b
    have unique : ∀ x : ValidHeaderSourceReductionVertex state,
        validHeaderSourceReductionEdges state x ⟨v,(valid.edge_keys p v pred.1).2⟩ →
          x=⟨p,(valid.edge_keys p v pred.1).1⟩ := by
      intro x edge
      exact Subtype.ext (pred.2 x.val edge)
    have relation := valid_header_source_reduction_contract_ENTIRE_original_T2_relation
      (validHeaderSourceReductionEdges state) ⟨p,(valid.edge_keys p v pred.1).1⟩
      ⟨v,(valid.edge_keys p v pred.1).2⟩ (fun same => different (congrArg Subtype.val same)) unique
      ((validHeaderSourceReductionSurvivorLabels state p v targets (valid.edge_keys p v pred.1).2).forward a)
      ((validHeaderSourceReductionSurvivorLabels state p v targets (valid.edge_keys p v pred.1).2).forward b)
    refine Iff.trans ?_ relation.symm
    change (validHeaderSourceReductionContract state p v targets).g a.val b.val=true ↔
      (⟨a.val,(List.mem_filter.mp a.property).1⟩ : ValidHeaderSourceReductionVertex state)≠
        ⟨b.val,(List.mem_filter.mp b.property).1⟩ ∧
      (state.g a.val b.val=true ∨
        (⟨a.val,(List.mem_filter.mp a.property).1⟩ : ValidHeaderSourceReductionVertex state)=
          ⟨p,(valid.edge_keys p v pred.1).1⟩ ∧ state.g v b.val=true)
    rw [valid_header_source_reduction_contract_ENTIRE_g_arc state root p v targets valid pred complete]
    have aSafe : a.val≠v := of_decide_eq_true (List.mem_filter.mp a.property).2
    have bSafe : b.val≠v := of_decide_eq_true (List.mem_filter.mp b.property).2
    have labelsDifferent :
        ((⟨a.val,(List.mem_filter.mp a.property).1⟩ : ValidHeaderSourceReductionVertex state)≠
          ⟨b.val,(List.mem_filter.mp b.property).1⟩) ↔ a.val≠b.val :=
      ⟨fun different same => different (Subtype.ext same),fun different same => different (congrArg (fun x : ValidHeaderSourceReductionVertex state => x.val) same)⟩
    have labelParent :
        ((⟨a.val,(List.mem_filter.mp a.property).1⟩ : ValidHeaderSourceReductionVertex state)=
          ⟨p,(valid.edge_keys p v pred.1).1⟩) ↔ a.val=p :=
      ⟨fun same => congrArg Subtype.val same,fun same => Subtype.ext same⟩
    rw [labelsDifferent,labelParent]
    constructor
    · rintro ⟨_,_,edge | ⟨parent,notParent,edge⟩⟩
      · refine ⟨?_,Or.inl edge⟩
        intro same
        rw [same,valid.loopless] at edge
        exact Bool.false_ne_true edge
      · exact ⟨fun same => notParent (same.symm.trans parent),Or.inr ⟨parent,edge⟩⟩
    · rintro ⟨nonself,edge | ⟨parent,edge⟩⟩
      · exact ⟨aSafe,bSafe,Or.inl edge⟩
      · exact ⟨aSafe,bSafe,Or.inr ⟨parent,fun same => nonself (parent.trans same.symm),edge⟩⟩

theorem valid_header_source_reduction_contract_ENTIRE_FLOW_HU_T1T2_step {n : Nat}
    (state : ValidHeaderSourceReductionState n) (root p v : Fin n) (targets : List (Fin n))
    (valid : ValidHeaderSourceReductionInvariant state root) (pred : ValidHeaderSourceReductionPredecessor state p v)
    (notEntry : v≠root) (complete : ∀ y, y∈targets ↔ state.g v y=true)
    (flow : Flow (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩) :
    let next := validHeaderSourceReductionContract state p v targets
    let preserved := valid_header_source_reduction_contract_ENTIRE_invariant state root p v targets valid pred notEntry complete
    Flow (validHeaderSourceReductionEdges next) ⟨root,preserved.entry_alive⟩ ∧
      (HUreducible (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩ ↔
        HUreducible (validHeaderSourceReductionEdges next) ⟨root,preserved.entry_alive⟩) ∧
      (T1T2Collapse (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩ ↔
        T1T2Collapse (validHeaderSourceReductionEdges next) ⟨root,preserved.entry_alive⟩) := by
  let next := validHeaderSourceReductionContract state p v targets
  let preserved := valid_header_source_reduction_contract_ENTIRE_invariant state root p v targets valid pred notEntry complete
  let oldRoot : ValidHeaderSourceReductionVertex state := ⟨root,valid.entry_alive⟩
  let newRoot : ValidHeaderSourceReductionVertex next := ⟨root,preserved.entry_alive⟩
  let oldP : ValidHeaderSourceReductionVertex state := ⟨p,(valid.edge_keys p v pred.1).1⟩
  let oldV : ValidHeaderSourceReductionVertex state := ⟨v,(valid.edge_keys p v pred.1).2⟩
  have different : p≠v := by
    intro same
    have edge := pred.1
    rw [same,valid.loopless] at edge
    exact Bool.false_ne_true edge
  have unique : UniquePredecessor (validHeaderSourceReductionEdges state) oldP oldV :=
    ⟨pred.1,fun same => different (congrArg Subtype.val same),fun x edge => Or.inl (Subtype.ext (pred.2 x.val edge))⟩
  let quotientRoot : Survivors oldV := ⟨oldRoot,fun same => notEntry (congrArg Subtype.val same).symm⟩
  let iso := validHeaderSourceReductionContractGraphIso state root p v targets valid pred different complete
  have rootForward : iso.forward newRoot=quotientRoot := Subtype.ext (Subtype.ext rfl)
  have rootBackward : iso.backward quotientRoot=newRoot := Subtype.ext rfl
  have quotientFlow : Flow (withoutLoops (contractRelation (validHeaderSourceReductionEdges state) oldP oldV unique.2.1)) quotientRoot := by
    intro w
    exact reach_withoutLoops.mpr ((contract_reach_iff unique quotientRoot w).mpr (flow w.val))
  have nextFlow : Flow (validHeaderSourceReductionEdges next) newRoot := by
    have transported := iso_flow iso.symm quotientFlow
    change Flow (validHeaderSourceReductionEdges next) (iso.backward quotientRoot) at transported
    rw [rootBackward] at transported
    exact transported
  have huSame : HUreducible (validHeaderSourceReductionEdges state) oldRoot ↔
      HUreducible (validHeaderSourceReductionEdges next) newRoot := by
    have contracted := hu_contract_iff unique quotientRoot (flow oldV)
    have erased : HUreducible (contractRelation (validHeaderSourceReductionEdges state) oldP oldV unique.2.1) quotientRoot ↔
        HUreducible (withoutLoops (contractRelation (validHeaderSourceReductionEdges state) oldP oldV unique.2.1)) quotientRoot :=
      hu_withoutLoops_iff.symm
    have transported := iso_hu_iff iso (root:=newRoot)
    rw [rootForward] at transported
    exact contracted.trans (erased.trans transported.symm)
  refine ⟨nextFlow,huSame,?_⟩
  exact (finite_collapse_iff_hu state.alive.attach (fun x => List.mem_attach _ x) flow).trans
    (huSame.trans (finite_collapse_iff_hu next.alive.attach (fun x => List.mem_attach _ x) nextFlow).symm)

theorem valid_header_source_reduction_contract_ENTIRE_exact_dictionary_size {n : Nat}
    (state : ValidHeaderSourceReductionState n) (root p v : Fin n) (targets : List (Fin n))
    (valid : ValidHeaderSourceReductionInvariant state root) (pred : ValidHeaderSourceReductionPredecessor state p v) :
    (validHeaderSourceReductionContract state p v targets).alive.length+1=state.alive.length := by
  rw [valid_header_source_reduction_contract_ENTIRE_literal_key_delete state root p v targets valid,
    List.length_erase_of_mem (valid.edge_keys p v pred.1).2]
  have positive := List.length_pos_of_mem (valid.edge_keys p v pred.1).2
  omega

theorem valid_header_source_reduction_predecessor_ENTIRE_actual_singleton {n : Nat}
    (state : ValidHeaderSourceReductionState n) (root p v : Fin n)
    (valid : ValidHeaderSourceReductionInvariant state root) (pred : ValidHeaderSourceReductionPredecessor state p v) :
    validHeaderSourceReductionPredecessors state v=[p] := by
  apply List.Perm.eq_singleton
  apply (List.perm_ext_iff_of_nodup (valid.keys_unique.filter _) (by simp)).mpr
  intro x
  rw [List.mem_singleton]
  constructor
  · intro member
    have selected := List.mem_filter.mp member
    exact pred.2 x ((valid.inverse x v) ▸ selected.2)
  · intro same
    subst x
    exact List.mem_filter.mpr ⟨(valid.edge_keys p v pred.1).1,(valid.inverse p v).symm ▸ pred.1⟩

theorem valid_header_source_reduction_FLOW_ENTIRE_no_reciprocal_nonentry_predecessors {n : Nat}
    (state : ValidHeaderSourceReductionState n) (root p v : Fin n)
    (valid : ValidHeaderSourceReductionInvariant state root)
    (first : ValidHeaderSourceReductionPredecessor state p v)
    (second : ValidHeaderSourceReductionPredecessor state v p)
    (pNonentry : p≠root) (vNonentry : v≠root)
    (flow : Flow (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩) : False := by
  let oldP : ValidHeaderSourceReductionVertex state := ⟨p,(valid.edge_keys p v first.1).1⟩
  let oldV : ValidHeaderSourceReductionVertex state := ⟨v,(valid.edge_keys p v first.1).2⟩
  have different : p≠v := by
    intro same
    have edge := first.1
    rw [same,valid.loopless] at edge
    exact Bool.false_ne_true edge
  have predV : UniquePredecessor (validHeaderSourceReductionEdges state) oldP oldV :=
    ⟨first.1,fun same => different (congrArg Subtype.val same),fun x edge => Or.inl (Subtype.ext (first.2 x.val edge))⟩
  have predP : UniquePredecessor (validHeaderSourceReductionEdges state) oldV oldP :=
    ⟨second.1,Ne.symm predV.2.1,fun x edge => Or.inl (Subtype.ext (second.2 x.val edge))⟩
  have domV := unique_predecessor_dominates predV
    (root:=⟨root,valid.entry_alive⟩) (fun same => vNonentry (congrArg Subtype.val same).symm)
  have domP := unique_predecessor_dominates predP
    (root:=⟨root,valid.entry_alive⟩) (fun same => pNonentry (congrArg Subtype.val same).symm)
  exact different (congrArg Subtype.val (dominates_antisymm (flow oldV) domV domP))

theorem valid_header_source_reduction_contract_ENTIRE_later_snapshot_eligible {n : Nat}
    (state : ValidHeaderSourceReductionState n) (root p v w : Fin n) (targets : List (Fin n))
    (valid : ValidHeaderSourceReductionInvariant state root) (pred : ValidHeaderSourceReductionPredecessor state p v)
    (notEntry : v≠root) (complete : ∀ y, y∈targets ↔ state.g v y=true)
    (flow : Flow (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩)
    (later : ValidHeaderSourceReductionEligible state root w) (different : w≠v) :
    ValidHeaderSourceReductionEligible (validHeaderSourceReductionContract state p v targets) root w := by
  let next := validHeaderSourceReductionContract state p v targets
  have nextValid := valid_header_source_reduction_contract_ENTIRE_invariant state root p v targets valid pred notEntry complete
  obtain ⟨q,_,_,_,oldPred⟩ := valid_header_source_reduction_eligible_ENTIRE_actual_singleton state root w valid later
  have pSafe : p≠v := by
    intro same
    have edge := pred.1
    rw [same,valid.loopless] at edge
    exact Bool.false_ne_true edge
  have newPred : ∃ r, ValidHeaderSourceReductionPredecessor next r w := by
    by_cases removed : q=v
    · subst q
      have wNotParent : w≠p := by
        intro same
        subst w
        exact valid_header_source_reduction_FLOW_ENTIRE_no_reciprocal_nonentry_predecessors state root p v
          valid pred oldPred later.2.1 notEntry flow
      refine ⟨p,?_,?_⟩
      · exact (valid_header_source_reduction_contract_ENTIRE_g_arc state root p v targets valid pred complete p w).mpr
          ⟨pSafe,different,Or.inr ⟨rfl,wNotParent,oldPred.1⟩⟩
      · intro x edge
        obtain ⟨xSafe,_,original⟩ := (valid_header_source_reduction_contract_ENTIRE_g_arc state root p v targets valid pred complete x w).mp edge
        rcases original with original | moved
        · exact False.elim (xSafe (oldPred.2 x original))
        · exact moved.1
    · refine ⟨q,?_,?_⟩
      · exact (valid_header_source_reduction_contract_ENTIRE_g_arc state root p v targets valid pred complete q w).mpr
          ⟨removed,different,Or.inl oldPred.1⟩
      · intro x edge
        obtain ⟨_,_,original⟩ := (valid_header_source_reduction_contract_ENTIRE_g_arc state root p v targets valid pred complete x w).mp edge
        rcases original with original | ⟨_,_,moved⟩
        · exact oldPred.2 x original
        · exact False.elim (removed (oldPred.2 v moved).symm)
  obtain ⟨r,newPred⟩ := newPred
  refine ⟨List.mem_filter.mpr ⟨later.1,decide_eq_true different⟩,later.2.1,?_⟩
  rw [valid_header_source_reduction_predecessor_ENTIRE_actual_singleton next root r w nextValid newPred]
  rfl

theorem valid_header_source_reduction_targets_ENTIRE_safe_set_iteration {n : Nat}
    (state : ValidHeaderSourceReductionState n) (root p v : Fin n) (targets : List (Fin n))
    (valid : ValidHeaderSourceReductionInvariant state root) (pred : ValidHeaderSourceReductionPredecessor state p v)
    (complete : ∀ y, y∈targets ↔ state.g v y=true) (partialTargets : List (Fin n)) :
    let current := validHeaderSourceReductionTargets (validHeaderSourceReductionWriteG state p v false) p v partialTargets
    current.alive=state.alive ∧ current.g v=state.g v ∧
      p∈current.alive ∧ v∈current.alive ∧ (∀ w, w∈targets → w∈current.alive) := by
  have different : p≠v := by
    intro same
    have edge := pred.1
    rw [same,valid.loopless] at edge
    exact Bool.false_ne_true edge
  have keys := valid_header_source_reduction_targets_ENTIRE_dictionary_keys
    (validHeaderSourceReductionWriteG state p v false) p v partialTargets
  have frozen := valid_header_source_reduction_targets_ENTIRE_iterated_row_frozen state p v partialTargets different
  refine ⟨keys,frozen,?_,?_,?_⟩
  · rw [keys]
    exact (valid.edge_keys p v pred.1).1
  · rw [keys]
    exact (valid.edge_keys p v pred.1).2
  · intro w member
    rw [keys]
    exact (valid.edge_keys v w ((complete w).mp member)).2

/-- The actual singleton next(iter(pred[v])) selection, arbitrary complete set
iteration, all dictionary mutations and deletion join the ORIGINAL rooted
T2/T1 graph operation. Flow discharges snapshot safety; it is not an assumed
reduction grammar. The whole source initializer/outer while loop is separate. -/
theorem valid_header_source_reduction_eligible_ENTIRE_actual_contraction_port {n : Nat}
    (state : ValidHeaderSourceReductionState n) (root v : Fin n)
    (valid : ValidHeaderSourceReductionInvariant state root)
    (eligible : ValidHeaderSourceReductionEligible state root v)
    (flow : Flow (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩) :
    ∃ (p : Fin n) (pMember : p∈state.alive) (different : p≠v),
      validHeaderSourceReductionPredecessors state v=[p] ∧
      ∀ targets : List (Fin n), (∀ y, y∈targets ↔ state.g v y=true) →
        let next := validHeaderSourceReductionContract state p v targets
        ∃ (nextValid : ValidHeaderSourceReductionInvariant next root)
          (iso : GraphIso (validHeaderSourceReductionEdges next)
            (withoutLoops (contractRelation (validHeaderSourceReductionEdges state)
              ⟨p,pMember⟩ ⟨v,eligible.1⟩ (fun same => different (congrArg Subtype.val same))))),
          (∀ x, (iso.forward x).val.val=x.val) ∧
          (∀ x, (iso.backward x).val=x.val.val) ∧
          Flow (validHeaderSourceReductionEdges next) ⟨root,nextValid.entry_alive⟩ ∧
          (HUreducible (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩ ↔
            HUreducible (validHeaderSourceReductionEdges next) ⟨root,nextValid.entry_alive⟩) ∧
          (T1T2Collapse (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩ ↔
            T1T2Collapse (validHeaderSourceReductionEdges next) ⟨root,nextValid.entry_alive⟩) ∧
          next.alive=state.alive.erase v ∧ next.alive.length+1=state.alive.length ∧
          (∀ partialTargets : List (Fin n),
            let current := validHeaderSourceReductionTargets (validHeaderSourceReductionWriteG state p v false) p v partialTargets
            current.alive=state.alive ∧ current.g v=state.g v ∧
              p∈current.alive ∧ v∈current.alive ∧ (∀ w, w∈targets → w∈current.alive)) ∧
          (∀ w, ValidHeaderSourceReductionEligible state root w → w≠v →
            ValidHeaderSourceReductionEligible next root w) := by
  obtain ⟨p,single,pMember,different,pred⟩ :=
    valid_header_source_reduction_eligible_ENTIRE_actual_singleton state root v valid eligible
  refine ⟨p,pMember,different,single,?_⟩
  intro targets complete
  let nextValid := valid_header_source_reduction_contract_ENTIRE_invariant state root p v targets valid pred eligible.2.1 complete
  let iso := validHeaderSourceReductionContractGraphIso state root p v targets valid pred different complete
  obtain ⟨nextFlow,hu,collapse⟩ := valid_header_source_reduction_contract_ENTIRE_FLOW_HU_T1T2_step
    state root p v targets valid pred eligible.2.1 complete flow
  exact ⟨nextValid,iso,fun _ => rfl,fun _ => rfl,nextFlow,hu,collapse,
    valid_header_source_reduction_contract_ENTIRE_literal_key_delete state root p v targets valid,
    valid_header_source_reduction_contract_ENTIRE_exact_dictionary_size state root p v targets valid pred,
    valid_header_source_reduction_targets_ENTIRE_safe_set_iteration state root p v targets valid pred complete,
    fun w later different => valid_header_source_reduction_contract_ENTIRE_later_snapshot_eligible
      state root p v w targets valid pred eligible.2.1 complete flow later different⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal

def validHeaderSourceReductionCurrentTargets {n : Nat} (state : ValidHeaderSourceReductionState n)
    (v : Fin n) : List (Fin n) := state.alive.filter (state.g v)

def validHeaderSourceReductionSnapshot {n : Nat} (state : ValidHeaderSourceReductionState n)
    (root : Fin n) : List (Fin n) :=
  state.alive.filter (fun v => decide (v≠root) && decide ((validHeaderSourceReductionPredecessors state v).length=1))

theorem valid_header_source_reduction_snapshot_ENTIRE_literal_membership {n : Nat}
    (state : ValidHeaderSourceReductionState n) (root v : Fin n) :
    v∈validHeaderSourceReductionSnapshot state root ↔ ValidHeaderSourceReductionEligible state root v := by
  simp only [validHeaderSourceReductionSnapshot,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,
    ValidHeaderSourceReductionEligible]

theorem valid_header_source_reduction_targets_ENTIRE_current_set {n : Nat}
    (state : ValidHeaderSourceReductionState n) (root v : Fin n)
    (valid : ValidHeaderSourceReductionInvariant state root) :
    (validHeaderSourceReductionCurrentTargets state v).Nodup ∧
      (∀ y, y∈validHeaderSourceReductionCurrentTargets state v ↔ state.g v y=true) := by
  refine ⟨valid.keys_unique.filter _,?_⟩
  intro y
  constructor
  · intro member
    exact (List.mem_filter.mp member).2
  · intro edge
    exact List.mem_filter.mpr ⟨(valid.edge_keys v y edge).2,edge⟩

/-- The source reads the CURRENT predecessor set and CURRENT target set.
On the actual flow/snapshot domain the first is proved to be a singleton;
the target-set order is immaterial by the literal-write theorem. -/
def validHeaderSourceReductionSelected {n : Nat} (state : ValidHeaderSourceReductionState n)
    (v : Fin n) : Option (ValidHeaderSourceReductionState n) :=
  (validHeaderSourceReductionPredecessors state v).head?.map
    (fun p => validHeaderSourceReductionContract state p v (validHeaderSourceReductionCurrentTargets state v))

def ValidHeaderSourceReductionBodyTrace {n : Nat} (state : ValidHeaderSourceReductionState n)
    (v : Fin n) (next : ValidHeaderSourceReductionState n) : Prop :=
  ∃ p targets, validHeaderSourceReductionPredecessors state v=[p] ∧ targets.Nodup ∧
    (∀ y, y∈targets ↔ state.g v y=true) ∧ next=validHeaderSourceReductionContract state p v targets

def validHeaderSourceReductionPassFrom {n : Nat} (state : ValidHeaderSourceReductionState n) :
    List (Fin n) → Option (ValidHeaderSourceReductionState n)
  | [] => some state
  | v::rest => (validHeaderSourceReductionSelected state v).bind
      (fun next => validHeaderSourceReductionPassFrom next rest)

inductive ValidHeaderSourceReductionPassTrace {n : Nat} :
    ValidHeaderSourceReductionState n → List (Fin n) → ValidHeaderSourceReductionState n → Prop
  | done (state) : ValidHeaderSourceReductionPassTrace state [] state
  | step {state next result v rest} (body : ValidHeaderSourceReductionBodyTrace state v next)
      (tail : ValidHeaderSourceReductionPassTrace next rest result) :
      ValidHeaderSourceReductionPassTrace state (v::rest) result

theorem valid_header_source_reduction_selected_ENTIRE_arbitrary_source_set_order {n : Nat}
    (state : ValidHeaderSourceReductionState n) (root v : Fin n)
    (valid : ValidHeaderSourceReductionInvariant state root)
    (eligible : ValidHeaderSourceReductionEligible state root v) :
    ∃ p, validHeaderSourceReductionPredecessors state v=[p] ∧
      validHeaderSourceReductionSelected state v=
        some (validHeaderSourceReductionContract state p v (validHeaderSourceReductionCurrentTargets state v)) ∧
      (∀ next, ValidHeaderSourceReductionBodyTrace state v next ↔
        next=validHeaderSourceReductionContract state p v (validHeaderSourceReductionCurrentTargets state v)) := by
  obtain ⟨p,single,_,_,_⟩ := valid_header_source_reduction_eligible_ENTIRE_actual_singleton state root v valid eligible
  have targets := valid_header_source_reduction_targets_ENTIRE_current_set state root v valid
  refine ⟨p,single,?_,?_⟩
  · simp only [validHeaderSourceReductionSelected,single,List.head?_cons,Option.map_some]
  · intro next
    constructor
    · rintro ⟨q,order,qSingle,_,complete,result⟩
      have same : q=p := by simpa only [single,List.cons.injEq,and_true] using qSingle.symm
      subst q
      exact result.trans (valid_header_source_reduction_contract_ENTIRE_any_set_iteration_order state p v order
        (validHeaderSourceReductionCurrentTargets state v) (fun y => (complete y).trans (targets.2 y).symm))
    · intro result
      exact ⟨p,validHeaderSourceReductionCurrentTargets state v,single,targets.1,targets.2,result⟩

theorem valid_header_source_reduction_selected_ENTIRE_actual_body_iff {n : Nat}
    (state : ValidHeaderSourceReductionState n) (root v : Fin n)
    (valid : ValidHeaderSourceReductionInvariant state root)
    (eligible : ValidHeaderSourceReductionEligible state root v) (next : ValidHeaderSourceReductionState n) :
    validHeaderSourceReductionSelected state v=some next ↔ ValidHeaderSourceReductionBodyTrace state v next := by
  obtain ⟨p,_,current,all⟩ := valid_header_source_reduction_selected_ENTIRE_arbitrary_source_set_order state root v valid eligible
  rw [current,Option.some.injEq]
  exact ⟨fun same => (all next).mpr same.symm,fun trace => ((all next).mp trace).symm⟩

/-- The complete OLD ordered snapshot is processed once. Every iteration
reads the CURRENT dictionaries, and Flow derives safety of all remaining
snapshot entries. No rescan or supplied eligible-contraction schedule. -/
theorem valid_header_source_reduction_pass_from_ENTIRE_actual_snapshot_execution {n : Nat}
    (todo : List (Fin n)) (state : ValidHeaderSourceReductionState n) (root : Fin n)
    (valid : ValidHeaderSourceReductionInvariant state root)
    (flow : Flow (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩)
    (unique : todo.Nodup)
    (selected : ∀ v, v∈todo → ValidHeaderSourceReductionEligible state root v) :
    ∃ (result : ValidHeaderSourceReductionState n) (resultValid : ValidHeaderSourceReductionInvariant result root),
      validHeaderSourceReductionPassFrom state todo=some result ∧
      ValidHeaderSourceReductionPassTrace state todo result ∧
      Flow (validHeaderSourceReductionEdges result) ⟨root,resultValid.entry_alive⟩ ∧
      (HUreducible (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩ ↔
        HUreducible (validHeaderSourceReductionEdges result) ⟨root,resultValid.entry_alive⟩) ∧
      (T1T2Collapse (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩ ↔
        T1T2Collapse (validHeaderSourceReductionEdges result) ⟨root,resultValid.entry_alive⟩) ∧
      result.alive.length+todo.length=state.alive.length ∧
      result.alive=state.alive.filter (fun x => decide (x∉todo)) ∧
      (∀ w, ValidHeaderSourceReductionEligible state root w → w∉todo →
        ValidHeaderSourceReductionEligible result root w) ∧
      (∀ other, ValidHeaderSourceReductionPassTrace state todo other → other=result) := by
  induction todo generalizing state with
  | nil =>
      refine ⟨state,valid,rfl,.done state,flow,Iff.rfl,Iff.rfl,?_,?_,?_,?_⟩
      · simp
      · symm
        apply List.filter_eq_self.mpr
        intro x _
        rfl
      · intro w eligible _
        exact eligible
      · intro other execution
        cases execution
        rfl
  | cons v rest ih =>
      have vEligible := selected v (List.mem_cons_self)
      obtain ⟨p,single,pMember,different,pred⟩ :=
        valid_header_source_reduction_eligible_ENTIRE_actual_singleton state root v valid vEligible
      let targets := validHeaderSourceReductionCurrentTargets state v
      have complete := (valid_header_source_reduction_targets_ENTIRE_current_set state root v valid).2
      let next := validHeaderSourceReductionContract state p v targets
      have nextValid := valid_header_source_reduction_contract_ENTIRE_invariant state root p v targets valid pred vEligible.2.1 complete
      obtain ⟨nextFlow,huSame,collapseSame⟩ := valid_header_source_reduction_contract_ENTIRE_FLOW_HU_T1T2_step
        state root p v targets valid pred vEligible.2.1 complete flow
      have current : validHeaderSourceReductionSelected state v=some next := by
        simp only [validHeaderSourceReductionSelected,single,List.head?_cons,Option.map_some]
        rfl
      have body : ValidHeaderSourceReductionBodyTrace state v next :=
        ⟨p,targets,single,(valid_header_source_reduction_targets_ENTIRE_current_set state root v valid).1,complete,rfl⟩
      have tailSelected : ∀ w, w∈rest → ValidHeaderSourceReductionEligible next root w := by
        intro w member
        exact valid_header_source_reduction_contract_ENTIRE_later_snapshot_eligible
          state root p v w targets valid pred vEligible.2.1 complete flow
          (selected w (List.mem_cons_of_mem v member))
          (fun same => (List.nodup_cons.mp unique).1 (same ▸ member))
      obtain ⟨result,resultValid,native,trace,resultFlow,huTail,collapseTail,count,keys,remaining,determined⟩ :=
        ih next nextValid nextFlow (List.nodup_cons.mp unique).2 tailSelected
      refine ⟨result,resultValid,?_,.step body trace,resultFlow,huSame.trans huTail,
        collapseSame.trans collapseTail,?_,?_,?_,?_⟩
      · change (validHeaderSourceReductionSelected state v).bind
          (fun moved => validHeaderSourceReductionPassFrom moved rest)=some result
        rw [current]
        exact native
      · have shrink := valid_header_source_reduction_contract_ENTIRE_exact_dictionary_size state root p v targets valid pred
        change next.alive.length+1=state.alive.length at shrink
        change result.alive.length+(rest.length+1)=state.alive.length
        omega
      · rw [keys]
        change (state.alive.filter (fun x => decide (x≠v))).filter (fun x => decide (x∉rest))=_
        rw [List.filter_filter]
        apply List.filter_congr
        intro x _
        by_cases equal : x=v <;> by_cases member : x∈rest <;> simp [equal,member]
      · intro w eligible absent
        apply remaining w
        · exact valid_header_source_reduction_contract_ENTIRE_later_snapshot_eligible
            state root p v w targets valid pred vEligible.2.1 complete flow eligible
            (fun same => absent (List.mem_cons.mpr (Or.inl same)))
        · exact fun member => absent (List.mem_cons_of_mem v member)
      · intro other execution
        cases execution with
        | step otherBody otherTail =>
            have actual := (valid_header_source_reduction_selected_ENTIRE_actual_body_iff state root v valid vEligible _).mpr otherBody
            have same := Option.some.inj (actual.symm.trans current)
            exact determined other (same ▸ otherTail)

theorem valid_header_source_reduction_pass_from_ENTIRE_source_evaluator_iff {n : Nat}
    (todo : List (Fin n)) (state : ValidHeaderSourceReductionState n) (root : Fin n)
    (valid : ValidHeaderSourceReductionInvariant state root)
    (flow : Flow (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩)
    (unique : todo.Nodup) (selected : ∀ v, v∈todo → ValidHeaderSourceReductionEligible state root v)
    (result : ValidHeaderSourceReductionState n) :
    ValidHeaderSourceReductionPassTrace state todo result ↔ validHeaderSourceReductionPassFrom state todo=some result := by
  obtain ⟨canonical,_,native,execution,_,_,_,_,_,_,determined⟩ :=
    valid_header_source_reduction_pass_from_ENTIRE_actual_snapshot_execution todo state root valid flow unique selected
  constructor
  · intro trace
    rw [determined result trace]
    exact native
  · intro actual
    have same : result=canonical := Option.some.inj (actual.symm.trans native)
    exact same.symm ▸ execution

/-- Source work=False before the snapshot; each executed body sets it True. -/
def validHeaderSourceReductionPass {n : Nat} (state : ValidHeaderSourceReductionState n) (root : Fin n) :
    Option (ValidHeaderSourceReductionState n × Bool) :=
  let todo := validHeaderSourceReductionSnapshot state root
  (validHeaderSourceReductionPassFrom state todo).map (fun result => (result,todo.foldl (fun _ _ => true) false))

theorem valid_header_source_reduction_pass_ENTIRE_literal_work_writes {n : Nat} (todo : List (Fin n)) :
    todo.foldl (fun _ _ => true) false= !todo.isEmpty := by
  cases todo with
  | nil => rfl
  | cons v rest =>
      have constant : ∀ tail : List (Fin n), tail.foldl (fun _ _ => true) true=true := by
        intro tail
        induction tail with
        | nil => rfl
        | cons w more ih => exact ih
      exact constant rest

structure ValidHeaderSourceReductionPassResult {n : Nat} (state : ValidHeaderSourceReductionState n)
    (root : Fin n) (initial : ValidHeaderSourceReductionInvariant state root)
    (output : ValidHeaderSourceReductionState n × Bool) : Prop where
  valid : ValidHeaderSourceReductionInvariant output.1 root
  flow : Flow (validHeaderSourceReductionEdges output.1) ⟨root,valid.entry_alive⟩
  hu : HUreducible (validHeaderSourceReductionEdges state) ⟨root,initial.entry_alive⟩ ↔
    HUreducible (validHeaderSourceReductionEdges output.1) ⟨root,valid.entry_alive⟩
  collapse : T1T2Collapse (validHeaderSourceReductionEdges state) ⟨root,initial.entry_alive⟩ ↔
    T1T2Collapse (validHeaderSourceReductionEdges output.1) ⟨root,valid.entry_alive⟩
  count : output.1.alive.length+(validHeaderSourceReductionSnapshot state root).length=state.alive.length
  keys : output.1.alive=state.alive.filter (fun x => decide (x∉validHeaderSourceReductionSnapshot state root))
  flag : output.2= !(validHeaderSourceReductionSnapshot state root).isEmpty
  trace : ValidHeaderSourceReductionPassTrace state (validHeaderSourceReductionSnapshot state root) output.1

theorem valid_header_source_reduction_pass_ENTIRE_actual_execution {n : Nat}
    (state : ValidHeaderSourceReductionState n) (root : Fin n)
    (valid : ValidHeaderSourceReductionInvariant state root)
    (flow : Flow (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩) :
    ∃ output, validHeaderSourceReductionPass state root=some output ∧
      ValidHeaderSourceReductionPassResult state root valid output := by
  let todo := validHeaderSourceReductionSnapshot state root
  have unique : todo.Nodup := valid.keys_unique.filter _
  have selected : ∀ v, v∈todo → ValidHeaderSourceReductionEligible state root v :=
    fun v member => (valid_header_source_reduction_snapshot_ENTIRE_literal_membership state root v).mp member
  obtain ⟨result,resultValid,native,trace,resultFlow,hu,collapse,count,keys,_,_⟩ :=
    valid_header_source_reduction_pass_from_ENTIRE_actual_snapshot_execution todo state root valid flow unique selected
  refine ⟨(result,!todo.isEmpty),?_,resultValid,resultFlow,hu,collapse,count,keys,rfl,trace⟩
  change (validHeaderSourceReductionPassFrom state todo).map
    (fun moved => (moved,todo.foldl (fun _ _ => true) false))=some (result,!todo.isEmpty)
  rw [native]
  simp only [Option.map_some,valid_header_source_reduction_pass_ENTIRE_literal_work_writes]

theorem valid_header_source_reduction_pass_ENTIRE_result {n : Nat}
    (state : ValidHeaderSourceReductionState n) (root : Fin n)
    (valid : ValidHeaderSourceReductionInvariant state root)
    (flow : Flow (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩)
    (output : ValidHeaderSourceReductionState n × Bool)
    (call : validHeaderSourceReductionPass state root=some output) :
    ValidHeaderSourceReductionPassResult state root valid output := by
  obtain ⟨actual,native,result⟩ := valid_header_source_reduction_pass_ENTIRE_actual_execution state root valid flow
  have same : output=actual := Option.some.inj (call.symm.trans native)
  exact same.symm ▸ result

theorem valid_header_source_reduction_pass_ENTIRE_continue_descent {n : Nat}
    (state next : ValidHeaderSourceReductionState n) (root : Fin n)
    (valid : ValidHeaderSourceReductionInvariant state root)
    (flow : Flow (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩)
    (call : validHeaderSourceReductionPass state root=some (next,true)) :
    next.alive.length<state.alive.length := by
  have facts := valid_header_source_reduction_pass_ENTIRE_result state root valid flow (next,true) call
  have flag := facts.flag
  have count := facts.count
  cases snapshot : validHeaderSourceReductionSnapshot state root with
  | nil => simp only [snapshot,List.isEmpty_nil,Bool.not_true,Bool.true_eq_false] at flag
  | cons v rest =>
      change next.alive.length+(validHeaderSourceReductionSnapshot state root).length=state.alive.length at count
      rw [snapshot,List.length_cons] at count
      omega

def validHeaderSourceReductionRun {n : Nat} (state : ValidHeaderSourceReductionState n) (root : Fin n)
    (valid : ValidHeaderSourceReductionInvariant state root)
    (flow : Flow (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩) :
    Option (ValidHeaderSourceReductionState n) :=
  match call : validHeaderSourceReductionPass state root with
  | none => none
  | some (next,false) => some next
  | some (next,true) => validHeaderSourceReductionRun next root
      (valid_header_source_reduction_pass_ENTIRE_result state root valid flow (next,true) call).valid
      (valid_header_source_reduction_pass_ENTIRE_result state root valid flow (next,true) call).flow
termination_by state.alive.length
decreasing_by exact valid_header_source_reduction_pass_ENTIRE_continue_descent state next root valid flow call

theorem valid_header_source_reduction_pass_ENTIRE_source_evaluator_iff {n : Nat}
    (state : ValidHeaderSourceReductionState n) (root : Fin n)
    (valid : ValidHeaderSourceReductionInvariant state root)
    (flow : Flow (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩)
    (next : ValidHeaderSourceReductionState n) (work : Bool) :
    validHeaderSourceReductionPass state root=some (next,work) ↔
      ValidHeaderSourceReductionPassTrace state (validHeaderSourceReductionSnapshot state root) next ∧
        work= !(validHeaderSourceReductionSnapshot state root).isEmpty := by
  constructor
  · intro call
    have facts := valid_header_source_reduction_pass_ENTIRE_result state root valid flow (next,work) call
    exact ⟨facts.trace,facts.flag⟩
  · rintro ⟨trace,flag⟩
    have native := (valid_header_source_reduction_pass_from_ENTIRE_source_evaluator_iff
      (validHeaderSourceReductionSnapshot state root) state root valid flow (valid.keys_unique.filter _)
      (fun v member => (valid_header_source_reduction_snapshot_ENTIRE_literal_membership state root v).mp member) next).mp trace
    simp only [validHeaderSourceReductionPass,native,Option.map_some,
      valid_header_source_reduction_pass_ENTIRE_literal_work_writes,flag]

theorem valid_header_source_reduction_pass_ENTIRE_halt_coordinates {n : Nat}
    (state next : ValidHeaderSourceReductionState n) (root : Fin n)
    (valid : ValidHeaderSourceReductionInvariant state root)
    (flow : Flow (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩)
    (call : validHeaderSourceReductionPass state root=some (next,false)) :
    validHeaderSourceReductionSnapshot state root=[] ∧ next=state := by
  have facts := valid_header_source_reduction_pass_ENTIRE_result state root valid flow (next,false) call
  have flag := facts.flag
  have empty : validHeaderSourceReductionSnapshot state root=[] := by
    cases snapshot : validHeaderSourceReductionSnapshot state root with
    | nil => rfl
    | cons v rest => simp only [snapshot,List.isEmpty_cons,Bool.not_false,Bool.false_eq_true] at flag
  have actual : validHeaderSourceReductionPass state root=some (state,false) := by
    simp only [validHeaderSourceReductionPass,empty,validHeaderSourceReductionPassFrom,
      Option.map_some,List.foldl_nil]
  exact ⟨empty,congrArg Prod.fst (Option.some.inj (call.symm.trans actual))⟩

theorem valid_header_source_reduction_run_ENTIRE_halt_equation {n : Nat}
    (state next : ValidHeaderSourceReductionState n) (root : Fin n)
    (valid : ValidHeaderSourceReductionInvariant state root)
    (flow : Flow (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩)
    (call : validHeaderSourceReductionPass state root=some (next,false)) :
    validHeaderSourceReductionRun state root valid flow=some next := by
  rw [validHeaderSourceReductionRun]
  split
  · rename_i missing
    cases missing.symm.trans call
  · rename_i actualNext actual
    exact congrArg some (congrArg Prod.fst (Option.some.inj (actual.symm.trans call)))
  · rename_i actualNext actual
    have bad : true=false := congrArg Prod.snd (Option.some.inj (actual.symm.trans call))
    cases bad

theorem valid_header_source_reduction_run_ENTIRE_step_equation {n : Nat}
    (state next : ValidHeaderSourceReductionState n) (root : Fin n)
    (valid : ValidHeaderSourceReductionInvariant state root)
    (flow : Flow (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩)
    (call : validHeaderSourceReductionPass state root=some (next,true)) :
    validHeaderSourceReductionRun state root valid flow=validHeaderSourceReductionRun next root
      (valid_header_source_reduction_pass_ENTIRE_result state root valid flow (next,true) call).valid
      (valid_header_source_reduction_pass_ENTIRE_result state root valid flow (next,true) call).flow := by
  rw [validHeaderSourceReductionRun]
  split
  · rename_i missing
    cases missing.symm.trans call
  · rename_i actualNext actual
    have bad : false=true := congrArg Prod.snd (Option.some.inj (actual.symm.trans call))
    cases bad
  · rename_i actualNext actual
    have same : actualNext=next := congrArg Prod.fst (Option.some.inj (actual.symm.trans call))
    subst actualNext
    rfl

inductive ValidHeaderSourceReductionTerminatingTrace {n : Nat} (root : Fin n) :
    ValidHeaderSourceReductionState n → ValidHeaderSourceReductionState n → Prop
  | halt (state) (empty : validHeaderSourceReductionSnapshot state root=[]) :
      ValidHeaderSourceReductionTerminatingTrace root state state
  | step {state next result} (nonempty : validHeaderSourceReductionSnapshot state root≠[])
      (pass : ValidHeaderSourceReductionPassTrace state (validHeaderSourceReductionSnapshot state root) next)
      (tail : ValidHeaderSourceReductionTerminatingTrace root next result) :
      ValidHeaderSourceReductionTerminatingTrace root state result

theorem valid_header_source_reduction_run_ENTIRE_terminating_actual_execution {n : Nat}
    (state : ValidHeaderSourceReductionState n) (root : Fin n)
    (valid : ValidHeaderSourceReductionInvariant state root)
    (flow : Flow (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩) :
    ∃ (result : ValidHeaderSourceReductionState n) (resultValid : ValidHeaderSourceReductionInvariant result root),
      validHeaderSourceReductionRun state root valid flow=some result ∧
      ValidHeaderSourceReductionTerminatingTrace root state result ∧
      Flow (validHeaderSourceReductionEdges result) ⟨root,resultValid.entry_alive⟩ ∧
      (HUreducible (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩ ↔
        HUreducible (validHeaderSourceReductionEdges result) ⟨root,resultValid.entry_alive⟩) ∧
      (T1T2Collapse (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩ ↔
        T1T2Collapse (validHeaderSourceReductionEdges result) ⟨root,resultValid.entry_alive⟩) ∧
      validHeaderSourceReductionSnapshot result root=[] := by
  obtain ⟨⟨next,work⟩,call,facts⟩ := valid_header_source_reduction_pass_ENTIRE_actual_execution state root valid flow
  cases work with
  | false =>
      obtain ⟨empty,same⟩ := valid_header_source_reduction_pass_ENTIRE_halt_coordinates state next root valid flow call
      subst next
      exact ⟨state,valid,valid_header_source_reduction_run_ENTIRE_halt_equation state state root valid flow call,
        .halt state empty,flow,Iff.rfl,Iff.rfl,empty⟩
  | true =>
      obtain ⟨result,resultValid,native,execution,resultFlow,hu,collapse,terminal⟩ :=
        valid_header_source_reduction_run_ENTIRE_terminating_actual_execution next root facts.valid facts.flow
      have nonempty : validHeaderSourceReductionSnapshot state root≠[] := by
        intro empty
        have flag := facts.flag
        simp only [empty,List.isEmpty_nil,Bool.not_true,Bool.true_eq_false] at flag
      exact ⟨result,resultValid,
        (valid_header_source_reduction_run_ENTIRE_step_equation state next root valid flow call).trans native,
        .step nonempty facts.trace execution,resultFlow,facts.hu.trans hu,facts.collapse.trans collapse,terminal⟩
termination_by state.alive.length
decreasing_by exact valid_header_source_reduction_pass_ENTIRE_continue_descent state next root valid flow call

theorem valid_header_source_reduction_run_ENTIRE_complete_source_trace_iff {n : Nat}
    (state result : ValidHeaderSourceReductionState n) (root : Fin n)
    (valid : ValidHeaderSourceReductionInvariant state root)
    (flow : Flow (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩) :
    ValidHeaderSourceReductionTerminatingTrace root state result ↔
      validHeaderSourceReductionRun state root valid flow=some result := by
  constructor
  · intro execution
    induction execution with
    | halt current empty =>
        apply valid_header_source_reduction_run_ENTIRE_halt_equation current current root valid flow
        simp only [validHeaderSourceReductionPass,empty,validHeaderSourceReductionPassFrom,
          Option.map_some,List.foldl_nil]
    | @step current next final nonempty pass tail ih =>
        have flag : !(validHeaderSourceReductionSnapshot current root).isEmpty=true := by
          cases snapshot : validHeaderSourceReductionSnapshot current root with
          | nil => exact False.elim (nonempty snapshot)
          | cons v rest => rfl
        have call := (valid_header_source_reduction_pass_ENTIRE_source_evaluator_iff current root valid flow next true).mpr
          ⟨pass,flag.symm⟩
        have facts := valid_header_source_reduction_pass_ENTIRE_result current root valid flow (next,true) call
        exact (valid_header_source_reduction_run_ENTIRE_step_equation current next root valid flow call).trans
          (ih facts.valid facts.flow)
  · intro actual
    obtain ⟨canonical,_,native,trace,_,_,_,_⟩ :=
      valid_header_source_reduction_run_ENTIRE_terminating_actual_execution state root valid flow
    have same : canonical=result := Option.some.inj (native.symm.trans actual)
    exact same ▸ trace

theorem valid_header_source_reduction_terminal_ENTIRE_acceptance_iff {n : Nat}
    (state : ValidHeaderSourceReductionState n) (root : Fin n)
    (valid : ValidHeaderSourceReductionInvariant state root)
    (flow : Flow (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩)
    (terminal : validHeaderSourceReductionSnapshot state root=[]) :
    (state.alive.length=1 ↔ HUreducible (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩) ∧
      (state.alive.length=1 ↔ T1T2Collapse (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩) := by
  classical
  have huSame : state.alive.length=1 ↔ HUreducible (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩ := by
    constructor
    · intro count
      obtain ⟨only,single⟩ := List.length_eq_one_iff.mp count
      have rootLabel : root=only := by simpa only [single,List.mem_singleton] using valid.entry_alive
      have allVertices : ∀ x : ValidHeaderSourceReductionVertex state, x=⟨root,valid.entry_alive⟩ := by
        intro x
        have xLabel : x.val=only := by simpa only [single,List.mem_singleton] using x.property
        exact Subtype.ext (xLabel.trans rootLabel.symm)
      apply collapse_hu
      apply T1T2Collapse.terminal allVertices
      intro a b edge
      rw [allVertices a,allVertices b] at edge
      change state.g root root=true at edge
      rw [valid.loopless] at edge
      exact Bool.false_ne_true edge
    · intro hu
      have allVertices : ∀ x : ValidHeaderSourceReductionVertex state, x=⟨root,valid.entry_alive⟩ := by
        intro x
        apply Classical.byContradiction
        intro nonroot
        obtain ⟨p,v,vNonroot,pred⟩ := finite_hu_eligible state.alive.attach
          (fun y => List.mem_attach _ y) flow hu ⟨x,nonroot⟩
        have strict : ValidHeaderSourceReductionPredecessor state p.val v.val := by
          refine ⟨pred.1,?_⟩
          intro y edge
          let vertex : ValidHeaderSourceReductionVertex state := ⟨y,(valid.edge_keys y v.val edge).1⟩
          rcases pred.2.2 vertex edge with same | same
          · exact congrArg Subtype.val same
          · have self : y=v.val := congrArg Subtype.val same
            rw [self,valid.loopless] at edge
            exact False.elim (Bool.false_ne_true edge)
        have single := valid_header_source_reduction_predecessor_ENTIRE_actual_singleton state root p.val v.val valid strict
        have eligible : ValidHeaderSourceReductionEligible state root v.val := by
          refine ⟨v.property,fun same => vNonroot (Subtype.ext same),?_⟩
          rw [single]
          rfl
        have member := (valid_header_source_reduction_snapshot_ENTIRE_literal_membership state root v.val).mpr eligible
        rw [terminal] at member
        exact List.not_mem_nil member
      have single : state.alive=[root] := by
        apply List.Perm.eq_singleton
        apply (List.perm_ext_iff_of_nodup valid.keys_unique (by simp)).mpr
        intro x
        rw [List.mem_singleton]
        constructor
        · intro member
          exact congrArg Subtype.val (allVertices ⟨x,member⟩)
        · intro same
          exact same.symm ▸ valid.entry_alive
      rw [single]
      rfl
  exact ⟨huSame,huSame.trans (finite_collapse_iff_hu state.alive.attach (fun x => List.mem_attach _ x) flow).symm⟩

def validHeaderSourceReductionEvaluate {n : Nat} (state : ValidHeaderSourceReductionState n) (root : Fin n)
    (valid : ValidHeaderSourceReductionInvariant state root)
    (flow : Flow (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩) : Option Bool :=
  (validHeaderSourceReductionRun state root valid flow).map (fun result => decide (result.alive.length=1))

/-- The actual complete snapshot/while driver, with literal work writes and
the source's final len(g)==1 test, is terminating and equivalent to ORIGINAL
HU and T1/T2 on its explicit native Flow input. The source initializer/mask
join is a separate remaining obligation, not a supplied graph oracle. -/
theorem valid_header_source_reduction_evaluate_ENTIRE_original_T1T2_iff_and_whole_loop {n : Nat}
    (state : ValidHeaderSourceReductionState n) (root : Fin n)
    (valid : ValidHeaderSourceReductionInvariant state root)
    (flow : Flow (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩) :
    ∃ (result : ValidHeaderSourceReductionState n) (resultValid : ValidHeaderSourceReductionInvariant result root),
      validHeaderSourceReductionRun state root valid flow=some result ∧
      ValidHeaderSourceReductionTerminatingTrace root state result ∧
      validHeaderSourceReductionSnapshot result root=[] ∧
      Flow (validHeaderSourceReductionEdges result) ⟨root,resultValid.entry_alive⟩ ∧
      validHeaderSourceReductionEvaluate state root valid flow=some (decide (result.alive.length=1)) ∧
      (validHeaderSourceReductionEvaluate state root valid flow=some true ↔
        HUreducible (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩) ∧
      (validHeaderSourceReductionEvaluate state root valid flow=some true ↔
        T1T2Collapse (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩) := by
  obtain ⟨result,resultValid,native,execution,resultFlow,hu,collapse,terminal⟩ :=
    valid_header_source_reduction_run_ENTIRE_terminating_actual_execution state root valid flow
  have accepted := valid_header_source_reduction_terminal_ENTIRE_acceptance_iff result root resultValid resultFlow terminal
  have output : validHeaderSourceReductionEvaluate state root valid flow=some (decide (result.alive.length=1)) := by
    simp only [validHeaderSourceReductionEvaluate,native,Option.map_some]
  have resultTrue : validHeaderSourceReductionEvaluate state root valid flow=some true ↔ result.alive.length=1 := by
    rw [output,Option.some.injEq,decide_eq_true_eq]
  exact ⟨result,resultValid,native,execution,terminal,resultFlow,output,
    resultTrue.trans (accepted.1.trans hu.symm),resultTrue.trans (accepted.2.trans collapse.symm)⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal

abbrev ValidHeaderSourceReductionInitRowCells (n : Nat) :=
  (Fin n → Bool) × (Fin n → Fin n → Bool)

/-- Literal s.add(y); pred[y].add(x). g is not written inside this loop. -/
def validHeaderSourceReductionInitRowWrite {n : Nat}
    (cells : ValidHeaderSourceReductionInitRowCells n) (x y : Fin n) :
    ValidHeaderSourceReductionInitRowCells n :=
  (validHeaderSourceTarjanSet cells.1 y true,
    validHeaderSourceTarjanSet cells.2 y (validHeaderSourceTarjanSet (cells.2 y) x true))

def validHeaderSourceReductionInitRowRun {n : Nat} (x : Fin n) (r : Nat)
    (cells : ValidHeaderSourceReductionInitRowCells n) : Option (ValidHeaderSourceReductionInitRowCells n) :=
  if _zero : r=0 then some cells else
    if inside : validHeaderSourceNeighborIndex r<n then
      validHeaderSourceReductionInitRowRun x (validHeaderSourceNeighborNext r)
        (validHeaderSourceReductionInitRowWrite cells x ⟨validHeaderSourceNeighborIndex r,inside⟩)
    else none
termination_by r
decreasing_by exact valid_header_source_neighbor_ENTIRE_next_decreases r _zero

inductive ValidHeaderSourceReductionInitRowTrace {n : Nat} (x : Fin n) :
    Nat → ValidHeaderSourceReductionInitRowCells n → List Nat → ValidHeaderSourceReductionInitRowCells n → Prop
  | done (cells) : ValidHeaderSourceReductionInitRowTrace x 0 cells [] cells
  | pop (r : Nat) (nonzero : r≠0) (inside : validHeaderSourceNeighborIndex r<n)
      (cells result) (visits : List Nat)
      (tail : ValidHeaderSourceReductionInitRowTrace x (validHeaderSourceNeighborNext r)
        (validHeaderSourceReductionInitRowWrite cells x ⟨validHeaderSourceNeighborIndex r,inside⟩) visits result) :
      ValidHeaderSourceReductionInitRowTrace x r cells (validHeaderSourceNeighborIndex r::visits) result

theorem valid_header_source_reduction_init_row_ENTIRE_actual_trace {n : Nat} (x : Fin n) (r : Nat)
    (width : r<2^n) (cells : ValidHeaderSourceReductionInitRowCells n) :
    ∃ result, validHeaderSourceReductionInitRowRun x r cells=some result ∧
      ValidHeaderSourceReductionInitRowTrace x r cells (validHeaderSourceNeighborScan r) result ∧
      (∀ y, result.1 y=(cells.1 y || r.testBit y.val)) ∧
      (∀ y a, result.2 y a=(cells.2 y a || (decide (a=x) && r.testBit y.val))) := by
  induction r using Nat.strongRecOn generalizing cells with
  | ind r ih =>
      by_cases zero : r=0
      · subst r
        refine ⟨cells,?_,?_,?_,?_⟩
        · rw [validHeaderSourceReductionInitRowRun]
          rfl
        · have empty : validHeaderSourceNeighborScan 0=[] := by
            rw [validHeaderSourceNeighborScan]
            rfl
          rw [empty]
          exact .done cells
        · intro y
          simp only [Nat.zero_testBit,Bool.or_false]
        · intro y a
          simp only [Nat.zero_testBit,Bool.and_false,Bool.or_false]
      · obtain ⟨_,chosen,_,clear,_⟩ := valid_header_source_neighbor_ENTIRE_actual_pop r zero
        have inside : validHeaderSourceNeighborIndex r<n := by
          by_cases bound : validHeaderSourceNeighborIndex r<n
          · exact bound
          · have powers := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_gt bound)
            have bitBound := Nat.ge_two_pow_of_testBit chosen
            omega
        let y : Fin n := ⟨validHeaderSourceNeighborIndex r,inside⟩
        let updated := validHeaderSourceReductionInitRowWrite cells x y
        have descent := valid_header_source_neighbor_ENTIRE_next_decreases r zero
        obtain ⟨result,native,trace,sCell,predCell⟩ := ih (validHeaderSourceNeighborNext r) descent
          (Nat.lt_trans descent width) updated
        have nextBits : ∀ a, (validHeaderSourceNeighborNext r).testBit a=
            (r.testBit a && decide (a≠validHeaderSourceNeighborIndex r)) := by
          intro a
          rw [valid_header_source_neighbor_ENTIRE_actual_subtraction r zero]
          exact clear a
        refine ⟨result,?_,?_,?_,?_⟩
        · rw [validHeaderSourceReductionInitRowRun]
          simp only [dite_eq_right zero,dite_eq_left inside]
          exact native
        · have word : validHeaderSourceNeighborScan r=validHeaderSourceNeighborIndex r::
              validHeaderSourceNeighborScan (validHeaderSourceNeighborNext r) := by
            rw [validHeaderSourceNeighborScan]
            simp only [dite_eq_right zero]
          rw [word]
          exact .pop r zero inside cells result _ trace
        · intro a
          rw [sCell,nextBits]
          have index : a=y ↔ a.val=validHeaderSourceNeighborIndex r :=
            ⟨fun same => congrArg Fin.val same,fun same => Fin.ext same⟩
          by_cases hit : a=y
          · subst a
            simp [updated,validHeaderSourceReductionInitRowWrite,validHeaderSourceTarjanSet,y,chosen]
          · have other := (not_congr index).mp hit
            simp [updated,validHeaderSourceReductionInitRowWrite,validHeaderSourceTarjanSet,hit,other]
        · intro a b
          rw [predCell,nextBits]
          have index : a=y ↔ a.val=validHeaderSourceNeighborIndex r :=
            ⟨fun same => congrArg Fin.val same,fun same => Fin.ext same⟩
          by_cases hit : a=y
          · subst a
            by_cases column : b=x <;>
              simp [updated,validHeaderSourceReductionInitRowWrite,validHeaderSourceTarjanSet,column,y,chosen]
          · have other := (not_congr index).mp hit
            simp [updated,validHeaderSourceReductionInitRowWrite,validHeaderSourceTarjanSet,hit,other]

theorem valid_header_source_reduction_init_row_trace_ENTIRE_native_execution {n : Nat}
    {x : Fin n} {r : Nat} {cells result : ValidHeaderSourceReductionInitRowCells n} {visits : List Nat}
    (trace : ValidHeaderSourceReductionInitRowTrace x r cells visits result) :
    validHeaderSourceReductionInitRowRun x r cells=some result ∧ ValidHeaderSourceNeighborTrace r visits := by
  induction trace with
  | done cells =>
      refine ⟨?_,.done⟩
      rw [validHeaderSourceReductionInitRowRun]
      rfl
  | pop r nonzero inside cells result visits tail ih =>
      refine ⟨?_,.pop r nonzero visits ih.2⟩
      rw [validHeaderSourceReductionInitRowRun]
      simp only [dite_eq_right nonzero,dite_eq_left inside]
      exact ih.1

/-- g initially has NO keys; pred initially has ALL physical keys. -/
structure ValidHeaderSourceReductionInitState (n : Nat) where
  gKeys : List (Fin n)
  predKeys : List (Fin n)
  g : Fin n → Fin n → Bool
  pred : Fin n → Fin n → Bool

def validHeaderSourceReductionInitStart (n : Nat) : ValidHeaderSourceReductionInitState n :=
  ⟨[],(finListing n).elements,fun _ _ => false,fun _ _ => false⟩

def validHeaderSourceReductionInitFinish {n : Nat} (state : ValidHeaderSourceReductionInitState n)
    (x : Fin n) (cells : ValidHeaderSourceReductionInitRowCells n) : ValidHeaderSourceReductionInitState n :=
  ⟨state.gKeys++[x],state.predKeys,validHeaderSourceTarjanSet state.g x cells.1,cells.2⟩

def validHeaderSourceReductionInitRow {n : Nat} (mask : Nat)
    (state : ValidHeaderSourceReductionInitState n) (x : Fin n) : Option (ValidHeaderSourceReductionInitState n) :=
  (validHeaderSourceReductionInitRowRun x (validHeaderSourceSCCRemRow mask n x.val)
    (fun _ => false,state.pred)).map (validHeaderSourceReductionInitFinish state x)

def validHeaderSourceReductionInitFrom {n : Nat} (mask : Nat) (state : ValidHeaderSourceReductionInitState n) :
    List (Fin n) → Option (ValidHeaderSourceReductionInitState n)
  | [] => some state
  | x::rest => (validHeaderSourceReductionInitRow mask state x).bind
      (fun next => validHeaderSourceReductionInitFrom mask next rest)

def validHeaderSourceReductionInitNative (mask n : Nat) : Option (ValidHeaderSourceReductionInitState n) :=
  validHeaderSourceReductionInitFrom mask (validHeaderSourceReductionInitStart n) (finListing n).elements

def validHeaderSourceReductionInitBit (mask n : Nat) (x y : Fin n) : Bool :=
  (validHeaderSourceSCCRemRow mask n x.val).testBit y.val

inductive ValidHeaderSourceReductionInitTrace {n : Nat} (mask : Nat) :
    ValidHeaderSourceReductionInitState n → List (Fin n) → ValidHeaderSourceReductionInitState n → Prop
  | done (state) : ValidHeaderSourceReductionInitTrace mask state [] state
  | row {state next x rest cells visits}
      (fresh : x∉state.gKeys) (predKeys : ∀ y, y∈state.predKeys)
      (scan : ValidHeaderSourceReductionInitRowTrace x (validHeaderSourceSCCRemRow mask n x.val)
        (fun _ => false,state.pred) visits cells)
      (tail : ValidHeaderSourceReductionInitTrace mask (validHeaderSourceReductionInitFinish state x cells) rest next) :
      ValidHeaderSourceReductionInitTrace mask state (x::rest) next

end ReducibleFlow.Formal
